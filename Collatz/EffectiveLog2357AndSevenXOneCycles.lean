module

public import Collatz.SmoothChebyshevLcm
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Zero-PNT Peak-Killed 5-Node `{1, log 2, log 3, log 5, log 7}` Smooth Rhin Integral, Effective Linear Form in `log 2` & `log 7`, & Complete Classification of Positive `1`-Cycles of `7x ± 1`

This standalone module establishes the first completely unconditional, zero-PNT effective linear
form in `log 2` and `log 7` (together with `ℚ`-linear independence of `{1, log 2, log 3, log 5, log 7}`)
and the complete classification of ALL positive `1`-cycles of `7x + 1` (`{1}` ONLY) and `7x - 1`
(`∅` — ZERO positive `1`-cycles in all of `ℕ^+`), using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`) and pure elementary algebra/calculus (zero PNT,
zero complex analysis, zero integration library):

1. **Section 1 — Elementary `atanh` 11-Digit Bounds on `log 2, log 3, log 5, log 7` & Smooth Linearization**:
   - Universal finite-prefix `atanh` bracket `log((1+x)/(1-x)) ∈ (S_N(x), S_N(x) + 2 x^(2N+1)/((2N+1)(1-x^2)))`
     for `0 < x < 1`, certifying `log 2, log 3, log 5, log 7` to 11 decimal digits.
   - 1-line `{2, 3, 5, 7}`-smooth log upper/lower linearizations via `Real.log_le_sub_one_of_pos`.
2. **Part 1 — The 6-Line Strict-Sign `5 × 5` Non-Vanishing Theorem**:
   - Peak-killed 5-node polynomial
     `Q_base(w) = (w-56)^50 (w-60)^142 (w-63)^96 (w-70)^81 (w-72)^49 (2w-135)^2 (w-57)^2 (w^2-124w+3816)^6 (w^2-125w+3870)^2`
     (`deg = 438`, `D = 227n`, `M = 227n`), centered shift basis `R_s(w) = (w - 64)^s` (`s = 0..4`),
     exact algebraic antiderivatives, and exact `SL_4(ℤ)` log-basis transformation on `[56, 60, 63, 70, 72]`.
   - Universal strict-sign `5 × 5` non-vanishing theorem (`log2357_mat5_isUnit_det`): any nontrivial
     left-kernel vector yields 4 distinct strictly positive roots `ξ_j ∈ (r_j, r_{j+1})` by strict
     lobe sign + MVT + IVT, so `(R · Q_base^n)(-w)` has strictly positive coefficients at every degree
     `≤ 438n + 4`, contradicting `coeff (227n) = 0`.
3. **Part 2 — Exact `2520`-Scale `p`-Adic Clearing, Concavity & 10-Subinterval Peak Bound (`-1.04914`), & Saddle Bound (`5.200`)**:
   - Unified `p`-adic clearing (`v_2 = 682 ≥ 681, v_3 = 454 ≥ 454, v_5 = 227 ≥ 227, v_7 = 227 ≥ 227`)
     giving `2520^(227n - k) ∣ coeff k` for all `k < 227n`, hence `lcm(1..227n) * P_{n, s, j} ∈ ℤ`
     identically for all `n ≥ 1`, `s < 5`, `j < 4`.
   - Global strict concavity `f''(w) < 0` on every zero-free sub-interval of `[56, 72]` (using
     `142/(w-60)^2 > 227/w^2` and `2(w^2-bw+c) - (2w-b)^2 = -2(w-b/2)^2 - Δ/2 < 0`), data-driven
     10-subinterval peak certificate `|Q_base(w)| / w^227 ≤ exp(-227 * 1.04914)`, and saddle bound
     at `t = 68` (`≤ 132^4 * exp(227 * 5.20 * n)`).
4. **Part 3 — Unconditional ZERO-PNT Effective Linear Form in `log 2` & `log 7` (`SmoothChebyshevLcm 1.046`)**:
   - Combining Part 1, Part 2, and `Collatz.SmoothChebyshevLcm.smooth27720_lcm_le_exp` (`c = 1.046`):
     `exp(-16100) * k^(-1990) ≤ |S * log 2 - k * log 7|` for all `k ≥ 1, S : ℕ`, giving explicit
     cutoff `K_max(7) = 56000` (`∀ k ≥ 56000, 2^(1 - k) < |S * log 2 - k * log 7|`), plus
     unconditional `ℚ`-linear independence of `{1, log 2, log 3, log 5, log 7}`.
5. **Part 4 — Single-Bracket `atanh` Farey Elimination & Complete Unconditional Classification of `7x ± 1` Positive `1`-Cycles**:
   - Pure-`ℕ` Farey bracket lemma + certified 11-digit `atanh` brackets
     `14/5 < log_2(7) < 45/16`, `123212/43889 < log_2(7) < 8321/2964`, and
     `156496/55745 < log_2(7) < 8321/2964` (covering up to `58,708 > 56,000`).
   - Exact `7x ± 1` `1`-cycle Diophantine reduction + kernel `decide` on `1 ≤ k ≤ 7`:
     * `7x + 1`: `(k, S, x_0)` is a positive `1`-cycle iff `(k, S, x_0) = (1, 3, 1)` (`{1, 4, 2}` ONLY).
     * `7x - 1`: ZERO positive `1`-cycles exist in all of `ℕ^+`!
6. **Part 5 — Master Capstone**: `effective_log2357_and_seven_x_one_cycles_master`.
-/

@[expose] public section

open scoped BigOperators
open Polynomial

/-!
## Section 1: Elementary `atanh` 11-Digit Bounds on `log 2, log 3, log 5, log 7` & Smooth Linearization
-/

section Log2357AtanhBounds

/-- Truncated `atanh` rational sum `2 * ∑_{k < N} x^(2k + 1) / (2k + 1)`. -/
def log2357AtanhSumQ (x : ℚ) (N : ℕ) : ℚ :=
  2 * ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℚ)

/-- Pure recursive `ℚ` version of `log2357AtanhSumQ` for fast rational arithmetic. -/
def log2357AtanhSumRec : ℚ → ℕ → ℚ
  | _, 0 => 0
  | x, N + 1 => log2357AtanhSumRec x N + 2 * (x ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℚ))

theorem log2357AtanhSumRec_eq (x : ℚ) (N : ℕ) :
    log2357AtanhSumRec x N = log2357AtanhSumQ x N := by
  induction N with
  | zero => simp [log2357AtanhSumRec, log2357AtanhSumQ]
  | succ N ih =>
    unfold log2357AtanhSumQ at ih ⊢
    rw [log2357AtanhSumRec, ih, Finset.sum_range_succ, mul_add]

/-- Universal elementary `atanh` bracket for `0 < x < 1` and any `N : ℕ`:
`2 ∑_{k < N} x^(2k+1)/(2k+1) < log((1+x)/(1-x)) < 2 ∑_{k < N} x^(2k+1)/(2k+1) + 2 x^(2N+1)/((2N+1)(1-x^2))`. -/
theorem log2357_atanh_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (N : ℕ) :
    2 * (∑ k ∈ Finset.range N, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) <
        Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) <
        2 * (∑ k ∈ Finset.range N, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) +
          2 * x ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2)) := by
  let F : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) -
      2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
  have hF0 : F 0 = 0 := by
    simp only [F, add_zero, sub_zero, div_one, Real.log_one, zero_pow (Nat.succ_ne_zero _),
      zero_div, Finset.sum_const_zero, mul_zero, sub_zero]
  have hF_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt F (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith
    have h1m2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hlog : HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u))) (2 / (1 - t ^ 2)) t := by
      have hd1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have hd2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hdiv : HasDerivAt (fun u : ℝ => (1 + u) / (1 - u))
          ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t := hd1.div hd2 h1m.ne'
      have hpos : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1p.ne' h1m.ne'
      have hl := hdiv.log hpos
      convert hl using 1
      field_simp [h1p.ne', h1m.ne', h1m2]
      ring
    have hsum : HasDerivAt
        (fun u : ℝ => 2 * ∑ k ∈ Finset.range N, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
        (2 * ∑ k ∈ Finset.range N, t ^ (2 * k)) t := by
      have hterm : HasDerivAt
          (fun u : ℝ => ∑ k ∈ Finset.range N, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
          (∑ k ∈ Finset.range N, t ^ (2 * k)) t := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hp := (hasDerivAt_pow (2 * k + 1) t).div_const ((2 * k + 1 : ℕ) : ℝ)
        convert hp using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hne]
      exact hterm.const_mul 2
    have hgeom : (1 - t ^ 2) * ∑ k ∈ Finset.range N, t ^ (2 * k) = 1 - t ^ (2 * N) := by
      have hpow : ∀ k : ℕ, t ^ (2 * k) = (t ^ 2) ^ k := fun k => by rw [pow_mul]
      simp only [hpow]
      have h := geom_sum_mul_neg (t ^ 2) N
      linarith
    convert hlog.sub hsum using 1
    field_simp [h1m2]
    linarith
  -- Lower bound: F(x) > F(0) = 0 via MVT on [0, x]
  have hF_pos : 0 < F x := by
    have hcont : ContinuousOn F (Set.Icc 0 x) := fun t ht =>
      (hF_deriv t ht).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) x, HasDerivAt F (2 * t ^ (2 * N) / (1 - t ^ 2)) t :=
      fun t ht => hF_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun t => 2 * t ^ (2 * N) / (1 - t ^ 2))
      hx0 hcont hdiff
    have hc_pos : 0 < c := hc.1
    have hc1 : c < 1 := lt_trans hc.2 hx1
    have hden_pos : 0 < 1 - c ^ 2 := by nlinarith
    have hderiv_pos : 0 < 2 * c ^ (2 * N) / (1 - c ^ 2) := by positivity
    rw [hF0, sub_zero, sub_zero] at hslope
    have hfx : F x = (2 * c ^ (2 * N) / (1 - c ^ 2)) * x := by
      rw [hslope]; field_simp [hx0.ne']
    rw [hfx]
    positivity
  -- Upper bound: G(t) = 2 t^(2N+1) / ((2N+1)(1 - x^2)) - F(t) has G'(t) > 0 on (0, x)
  let G : ℝ → ℝ := fun t =>
    2 * t ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2)) - F t
  have hG0 : G 0 = 0 := by
    simp only [G, hF0, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div, sub_zero]
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt G (2 * t ^ (2 * N) / (1 - x ^ 2) - 2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have hne : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hp : HasDerivAt (fun u : ℝ => 2 * u ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2)))
        (2 * t ^ (2 * N) / (1 - x ^ 2)) t := by
      have h1 := ((hasDerivAt_pow (2 * N + 1) t).const_mul 2).div_const
        (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2))
      convert h1 using 1
      simp only [Nat.add_sub_cancel]
      field_simp [hne, h1x2.ne']
    exact hp.sub (hF_deriv t ht)
  have hG_pos : 0 < G x := by
    have hcont : ContinuousOn G (Set.Icc 0 x) := fun t ht =>
      (hG_deriv t ht).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) x,
        HasDerivAt G (2 * t ^ (2 * N) / (1 - x ^ 2) - 2 * t ^ (2 * N) / (1 - t ^ 2)) t :=
      fun t ht => hG_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G
      (fun t => 2 * t ^ (2 * N) / (1 - x ^ 2) - 2 * t ^ (2 * N) / (1 - t ^ 2))
      hx0 hcont hdiff
    have hc_pos : 0 < c := hc.1
    have hcx : c < x := hc.2
    have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
    have hlt_den : 1 - x ^ 2 < 1 - c ^ 2 := by nlinarith
    have hderiv_pos : 0 < 2 * c ^ (2 * N) / (1 - x ^ 2) - 2 * c ^ (2 * N) / (1 - c ^ 2) := by
      have hnum_pos : 0 < 2 * c ^ (2 * N) := by positivity
      have hdiv : 2 * c ^ (2 * N) / (1 - c ^ 2) < 2 * c ^ (2 * N) / (1 - x ^ 2) :=
        div_lt_div_of_pos_left hnum_pos h1x2 hlt_den
      linarith
    rw [hG0, sub_zero, sub_zero] at hslope
    have hgx : G x = (2 * c ^ (2 * N) / (1 - x ^ 2) - 2 * c ^ (2 * N) / (1 - c ^ 2)) * x := by
      rw [hslope]; field_simp [hx0.ne']
    rw [hgx]
    positivity
  exact ⟨by dsimp only [F] at hF_pos; linarith, by dsimp only [G, F] at hG_pos; linarith⟩

/-- Bridge from rational `log2357AtanhSumRec` to real `atanh` bounds. -/
theorem log2357_atanh_rat_bounds {x : ℚ} (hx0 : (0 : ℚ) < x) (hx1 : x < 1) (N : ℕ)
    {lo hi : ℚ}
    (hlo : lo ≤ log2357AtanhSumRec x N)
    (hhi : log2357AtanhSumRec x N + 2 * x ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℚ) * (1 - x ^ 2)) ≤ hi) :
    (lo : ℝ) < Real.log ((1 + (x : ℝ)) / (1 - (x : ℝ))) ∧
      Real.log ((1 + (x : ℝ)) / (1 - (x : ℝ))) < (hi : ℝ) := by
  have hx0R : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
  have hx1R : (x : ℝ) < 1 := by exact_mod_cast hx1
  have hb := log2357_atanh_bounds hx0R hx1R N
  have hsum_cast :
      ((log2357AtanhSumRec x N : ℚ) : ℝ) =
        2 * ∑ k ∈ Finset.range N, (x : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
    rw [log2357AtanhSumRec_eq]
    unfold log2357AtanhSumQ
    push_cast
    rfl
  have hloR : (lo : ℝ) ≤ (log2357AtanhSumRec x N : ℝ) := by exact_mod_cast hlo
  have hhiR :
      ((log2357AtanhSumRec x N : ℚ) : ℝ) +
        2 * (x : ℝ) ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - (x : ℝ) ^ 2)) ≤ (hi : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hhi
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_sub,
      Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast] using h
  rw [hsum_cast] at hloR hhiR
  exact ⟨lt_of_le_of_lt hloR hb.1, lt_of_lt_of_le hb.2 hhiR⟩

/-- **11-Digit Elementary `atanh` Bounds on `log 2, log 3, log 5, log 7`**. -/
theorem log2357_prime_log_bounds :
    ((69314718055 : ℚ) / 10 ^ 11 : ℝ) < Real.log 2 ∧
      Real.log 2 < ((69314718056 : ℚ) / 10 ^ 11 : ℝ) ∧
    ((109861228865 : ℚ) / 10 ^ 11 : ℝ) < Real.log 3 ∧
      Real.log 3 < ((109861228867 : ℚ) / 10 ^ 11 : ℝ) ∧
    ((160943791241 : ℚ) / 10 ^ 11 : ℝ) < Real.log 5 ∧
      Real.log 5 < ((160943791244 : ℚ) / 10 ^ 11 : ℝ) ∧
    ((194591014902 : ℚ) / 10 ^ 11 : ℝ) < Real.log 7 ∧
      Real.log 7 < ((194591014906 : ℚ) / 10 ^ 11 : ℝ) := by
  have h2 := log2357_atanh_rat_bounds (x := 1 / 3) (by norm_num) (by norm_num) 12
    (lo := 69314718055 / 10 ^ 11) (hi := 69314718056 / 10 ^ 11)
    (by norm_num [log2357AtanhSumRec]) (by norm_num [log2357AtanhSumRec])
  have h2_arg : (1 + ((1 / 3 : ℚ) : ℝ)) / (1 - ((1 / 3 : ℚ) : ℝ)) = 2 := by push_cast; norm_num
  rw [h2_arg] at h2
  have h32 := log2357_atanh_rat_bounds (x := 1 / 5) (by norm_num) (by norm_num) 8
    (lo := 40546510810 / 10 ^ 11) (hi := 40546510811 / 10 ^ 11)
    (by norm_num [log2357AtanhSumRec]) (by norm_num [log2357AtanhSumRec])
  have h32_arg : (1 + ((1 / 5 : ℚ) : ℝ)) / (1 - ((1 / 5 : ℚ) : ℝ)) = 3 / 2 := by push_cast; norm_num
  rw [h32_arg, Real.log_div (by norm_num) (by norm_num)] at h32
  have h54 := log2357_atanh_rat_bounds (x := 1 / 9) (by norm_num) (by norm_num) 6
    (lo := 22314355131 / 10 ^ 11) (hi := 22314355132 / 10 ^ 11)
    (by norm_num [log2357AtanhSumRec]) (by norm_num [log2357AtanhSumRec])
  have h54_arg : (1 + ((1 / 9 : ℚ) : ℝ)) / (1 - ((1 / 9 : ℚ) : ℝ)) = 5 / 4 := by push_cast; norm_num
  rw [h54_arg, Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h54
  have h87 := log2357_atanh_rat_bounds (x := 1 / 15) (by norm_num) (by norm_num) 5
    (lo := 13353139262 / 10 ^ 11) (hi := 13353139263 / 10 ^ 11)
    (by norm_num [log2357AtanhSumRec]) (by norm_num [log2357AtanhSumRec])
  have h87_arg : (1 + ((1 / 15 : ℚ) : ℝ)) / (1 - ((1 / 15 : ℚ) : ℝ)) = 8 / 7 := by push_cast; norm_num
  rw [h87_arg, Real.log_div (by norm_num) (by norm_num),
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow] at h87
  push_cast at h2 h32 h54 h87 ⊢
  refine ⟨h2.1, h2.2, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- 1-line `{2, 3, 5, 7}`-smooth upper linearization of `Real.log x`:
`log x ≤ a log 2 + b log 3 + c log 5 + d log 7 + x / (2^a 3^b 5^c 7^d) - 1`. -/
theorem log2357_smooth_log_le {x : ℝ} (hx : 0 < x) (a b c d : ℤ) :
    Real.log x ≤
      (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 + (d : ℝ) * Real.log 7 +
        (x / ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (7 : ℝ) ^ d) - 1) := by
  set S : ℝ := (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (7 : ℝ) ^ d
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hlogS : Real.log S =
      (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 + (d : ℝ) * Real.log 7 := by
    dsimp only [S]
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_zpow, Real.log_zpow, Real.log_zpow, Real.log_zpow]
  have hsplit : Real.log x = Real.log S + Real.log (x / S) := by
    rw [Real.log_div hx.ne' hS_pos.ne']; ring
  have hsub : Real.log (x / S) ≤ x / S - 1 := Real.log_le_sub_one_of_pos (div_pos hx hS_pos)
  linarith

/-- 1-line `{2, 3, 5, 7}`-smooth lower linearization of `Real.log x`:
`a log 2 + b log 3 + c log 5 + d log 7 + 1 - (2^a 3^b 5^c 7^d) / x ≤ log x`. -/
theorem log2357_smooth_log_ge {x : ℝ} (hx : 0 < x) (a b c d : ℤ) :
    (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 + (d : ℝ) * Real.log 7 +
        (1 - ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (7 : ℝ) ^ d) / x) ≤ Real.log x := by
  set S : ℝ := (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (7 : ℝ) ^ d
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hlogS : Real.log S =
      (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 + (d : ℝ) * Real.log 7 := by
    dsimp only [S]
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_zpow, Real.log_zpow, Real.log_zpow, Real.log_zpow]
  have hsplit : Real.log (S / x) = Real.log S - Real.log x := Real.log_div hS_pos.ne' hx.ne'
  have hsub : Real.log (S / x) ≤ S / x - 1 := Real.log_le_sub_one_of_pos (div_pos hS_pos hx)
  linarith

end Log2357AtanhBounds

/-!
## Part 1: Peak-Killed 5-Node Polynomial, Antiderivatives, `SL_4(ℤ)` Log Basis, & 6-Line Strict-Sign `5 × 5` Non-Vanishing Theorem
-/

section Part1StrictSignNonVanishing

/-- The 5 `{2, 3, 5, 7}`-smooth nodes `[56, 60, 63, 70, 72]`. -/
def log2357Node : Fin 5 → ℕ
  | ⟨0, _⟩ => 56
  | ⟨1, _⟩ => 60
  | ⟨2, _⟩ => 63
  | ⟨3, _⟩ => 70
  | ⟨4, _⟩ => 72

/-- The peak-killed degree-`438` base integer polynomial for `{1, log 2, log 3, log 5, log 7}`:
`Q_base(w) = (w-56)^50 (w-60)^142 (w-63)^96 (w-70)^81 (w-72)^49 * (2w-135)^2 (w-57)^2 (w^2-124w+3816)^6 (w^2-125w+3870)^2`. -/
noncomputable def log2357QBase : ℤ[X] :=
  (X - C 56) ^ 50 * (X - C 60) ^ 142 * (X - C 63) ^ 96 * (X - C 70) ^ 81 * (X - C 72) ^ 49 *
    (C 2 * X - C 135) ^ 2 * (X - C 57) ^ 2 *
    (X ^ 2 - C 124 * X + C 3816) ^ 6 * (X ^ 2 - C 125 * X + C 3870) ^ 2

/-- Real evaluation of `log2357QBase` at `w : ℝ`. -/
noncomputable def log2357QBaseReal (w : ℝ) : ℝ :=
  (w - 56) ^ 50 * (w - 60) ^ 142 * (w - 63) ^ 96 * (w - 70) ^ 81 * (w - 72) ^ 49 *
    (2 * w - 135) ^ 2 * (w - 57) ^ 2 *
    (w ^ 2 - 124 * w + 3816) ^ 6 * (w ^ 2 - 125 * w + 3870) ^ 2

/-- Shifted Rhin polynomial `P_{n, s}(w) := (w - 64)^s * Q_base(w)^n ∈ ℤ[X]` (`s : Fin 5`). -/
noncomputable def log2357Poly (n : ℕ) (s : Fin 5) : ℤ[X] :=
  (X - C 64) ^ s.val * log2357QBase ^ n

/-- Common integer coefficient `q_{n, s} := [w^(227*n)] P_{n, s}(w)`. -/
noncomputable def log2357Q (n : ℕ) (s : Fin 5) : ℤ :=
  (log2357Poly n s).coeff (227 * n)

/-- Exact rational part `P_{n, s, j}` of the `j`-th lobe integral
`∫_{r_j}^{r_{j+1}} P_{n, s}(w) / w^(227n + 1) dw = q_{n, s} * log(r_{j+1}/r_j) + P_{n, s, j}`. -/
noncomputable def log2357RatPart (n : ℕ) (s : Fin 5) (j : Fin 4) : ℚ :=
  ∑ k ∈ (Finset.range (438 * n + 5)).erase (227 * n),
    ((log2357Poly n s).coeff k : ℚ) *
      ((log2357Node j.succ : ℚ) ^ ((k : ℤ) - (227 * n : ℤ)) -
        (log2357Node j.castSucc : ℚ) ^ ((k : ℤ) - (227 * n : ℤ))) /
      (((k : ℤ) - (227 * n : ℤ) : ℤ) : ℚ)

/-- Explicit elementary antiderivative of `P_{n, s}(w) / w^(227n + 1)` on `(0, ∞)`. -/
noncomputable def log2357Antideriv (n : ℕ) (s : Fin 5) (w : ℝ) : ℝ :=
  (log2357Q n s : ℝ) * Real.log w +
    ∑ k ∈ (Finset.range (438 * n + 5)).erase (227 * n),
      ((log2357Poly n s).coeff k : ℝ) * (w ^ ((k : ℤ) - (227 * n : ℤ))) /
        (((k : ℤ) - (227 * n : ℤ) : ℤ) : ℝ)

/-- Exact `j`-th lobe integral `I_{n, s, j} = A_{n, s}(r_{j+1}) - A_{n, s}(r_j)`. -/
noncomputable def log2357LobeInt (n : ℕ) (s : Fin 5) (j : Fin 4) : ℝ :=
  log2357Antideriv n s (log2357Node j.succ : ℝ) -
    log2357Antideriv n s (log2357Node j.castSucc : ℝ)

/-- The `5 × 5` linear-form matrix `(q_{n, s}, P_{n, s, 0}, P_{n, s, 1}, P_{n, s, 2}, P_{n, s, 3})`. -/
noncomputable def log2357Mat (n : ℕ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun s c =>
    match c with
    | ⟨0, _⟩ => (log2357Q n s : ℝ)
    | ⟨1, _⟩ => (log2357RatPart n s 0 : ℝ)
    | ⟨2, _⟩ => (log2357RatPart n s 1 : ℝ)
    | ⟨3, _⟩ => (log2357RatPart n s 2 : ℝ)
    | ⟨4, _⟩ => (log2357RatPart n s 3 : ℝ)

theorem log2357QBase_natDegree_le : log2357QBase.natDegree ≤ 438 := by
  have hlin : ∀ c : ℤ, (X - C c).natDegree ≤ 1 := fun c => natDegree_X_sub_C_le c
  have h2x : (C (2 : ℤ) * X - C 135).natDegree ≤ 1 := by
    have h1 : (C (2 : ℤ) * X).natDegree ≤ 1 := by
      calc (C (2 : ℤ) * X).natDegree ≤ (C (2 : ℤ)).natDegree + X.natDegree := natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ = 1 := zero_add 1
    exact le_trans (natDegree_sub_le _ _) (max_le h1 (by simp))
  have hq : ∀ b c : ℤ, (X ^ 2 - C b * X + C c).natDegree ≤ 2 := by
    intro b c
    have h1 : (X ^ 2 : ℤ[X]).natDegree ≤ 2 := by simp
    have h2 : (C b * X).natDegree ≤ 2 := by
      calc (C b * X).natDegree ≤ (C b).natDegree + X.natDegree := natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ ≤ 2 := by omega
    exact le_trans (natDegree_add_le _ _)
      (max_le (le_trans (natDegree_sub_le _ _) (max_le h1 h2)) (by simp))
  have hpow : ∀ (p : ℤ[X]) (d k : ℕ), p.natDegree ≤ d → (p ^ k).natDegree ≤ k * d :=
    fun p d k hd => le_trans natDegree_pow_le (Nat.mul_le_mul_left k hd)
  unfold log2357QBase
  have d1 := hpow _ 1 50 (hlin 56)
  have d2 := hpow _ 1 142 (hlin 60)
  have d3 := hpow _ 1 96 (hlin 63)
  have d4 := hpow _ 1 81 (hlin 70)
  have d5 := hpow _ 1 49 (hlin 72)
  have d6 := hpow _ 1 2 h2x
  have d7 := hpow _ 1 2 (hlin 57)
  have d8 := hpow _ 2 6 (hq 124 3816)
  have d9 := hpow _ 2 2 (hq 125 3870)
  have hm := fun {a b : ℤ[X]} {da db : ℕ} (ha : a.natDegree ≤ da) (hb : b.natDegree ≤ db) =>
    le_trans natDegree_mul_le (Nat.add_le_add ha hb)
  have hall := hm (hm (hm (hm (hm (hm (hm (hm d1 d2) d3) d4) d5) d6) d7) d8) d9
  omega

theorem log2357Poly_natDegree_le (n : ℕ) (s : Fin 5) :
    (log2357Poly n s).natDegree ≤ 438 * n + 4 := by
  unfold log2357Poly
  have h1 : ((X - C (64 : ℤ)) ^ s.val).natDegree ≤ s.val := by
    have h0 : ((X - C (64 : ℤ)) ^ s.val).natDegree ≤ s.val * 1 :=
      le_trans natDegree_pow_le (Nat.mul_le_mul_left s.val (natDegree_X_sub_C_le (64 : ℤ)))
    omega
  have h2 : (log2357QBase ^ n).natDegree ≤ 438 * n := by
    have := le_trans natDegree_pow_le (Nat.mul_le_mul_left n log2357QBase_natDegree_le)
    omega
  have := le_trans natDegree_mul_le (Nat.add_le_add h1 h2)
  have hs := s.isLt
  omega

theorem log2357QBase_eval_real (w : ℝ) :
    (log2357QBase.map (Int.castRingHom ℝ)).eval w = log2357QBaseReal w := by
  unfold log2357QBase log2357QBaseReal
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Int.coe_castRingHom, Int.cast_ofNat]

theorem log2357Poly_eval_real (n : ℕ) (s : Fin 5) (w : ℝ) :
    ∑ k ∈ Finset.range (438 * n + 5), ((log2357Poly n s).coeff k : ℝ) * w ^ k =
      (w - 64) ^ s.val * log2357QBaseReal w ^ n := by
  have hdeg : ((log2357Poly n s).map (Int.castRingHom ℝ)).natDegree < 438 * n + 5 :=
    lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_of_le (log2357Poly_natDegree_le n s))
  have hmap := Polynomial.eval_eq_sum_range' (p := (log2357Poly n s).map (Int.castRingHom ℝ))
    (n := 438 * n + 5) (x := w) hdeg
  have hlhs : ((log2357Poly n s).map (Int.castRingHom ℝ)).eval w =
      (w - 64) ^ s.val * log2357QBaseReal w ^ n := by
    unfold log2357Poly
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        log2357QBase_eval_real]
    simp only [Int.coe_castRingHom, Int.cast_ofNat]
  rw [← hlhs, hmap]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.coeff_map, Int.coe_castRingHom]

/-- Exact derivative of `log2357Antideriv n s` on `(0, ∞)`:
`((w - 64)^s * Q_base(w)^n) / w^(227*n + 1)`. -/
theorem hasDerivAt_log2357Antideriv (n : ℕ) (s : Fin 5) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (log2357Antideriv n s)
      ((w - 64) ^ s.val * log2357QBaseReal w ^ n / w ^ (227 * n + 1)) w := by
  unfold log2357Antideriv
  have hw0 : w ≠ 0 := ne_of_gt hw
  have hlog : HasDerivAt (fun x : ℝ => (log2357Q n s : ℝ) * Real.log x)
      ((log2357Q n s : ℝ) * w⁻¹) w := (Real.hasDerivAt_log hw0).const_mul _
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ k ∈ (Finset.range (438 * n + 5)).erase (227 * n),
        ((log2357Poly n s).coeff k : ℝ) * (x ^ ((k : ℤ) - (227 * n : ℤ))) /
          (((k : ℤ) - (227 * n : ℤ) : ℤ) : ℝ))
      (∑ k ∈ (Finset.range (438 * n + 5)).erase (227 * n),
        ((log2357Poly n s).coeff k : ℝ) * w ^ ((k : ℤ) - (227 * n : ℤ) - 1)) w := by
    refine HasDerivAt.fun_sum fun k hk => ?_
    have hkD : k ≠ 227 * n := (Finset.mem_erase.mp hk).1
    have hne : (((k : ℤ) - (227 * n : ℤ) : ℤ) : ℝ) ≠ 0 := by
      intro h0
      apply hkD
      have hZ : (k : ℤ) - (227 * n : ℤ) = 0 := by exact_mod_cast h0
      omega
    have hz := (hasDerivAt_zpow ((k : ℤ) - (227 * n : ℤ)) w (Or.inl hw0)).const_mul
      ((log2357Poly n s).coeff k : ℝ)
    have hd := hz.div_const (((k : ℤ) - (227 * n : ℤ) : ℤ) : ℝ)
    convert hd using 1
    field_simp [hne]
  convert hlog.add hsum using 1
  have hDmem : 227 * n ∈ Finset.range (438 * n + 5) := Finset.mem_range.mpr (by omega)
  have hrew : (log2357Q n s : ℝ) * w⁻¹ +
      ∑ k ∈ (Finset.range (438 * n + 5)).erase (227 * n),
        ((log2357Poly n s).coeff k : ℝ) * w ^ ((k : ℤ) - (227 * n : ℤ) - 1) =
      ∑ k ∈ Finset.range (438 * n + 5),
        ((log2357Poly n s).coeff k : ℝ) * w ^ ((k : ℤ) - (227 * n : ℤ) - 1) := by
    rw [← Finset.add_sum_erase _ _ hDmem]
    congr 1
    unfold log2357Q
    have : ((227 * n : ℤ) - (227 * n : ℤ) - 1) = (-1 : ℤ) := by ring
    rw [show ((227 * n : ℕ) : ℤ) = (227 * n : ℤ) by push_cast; rfl, this, zpow_neg_one]
  rw [hrew, ← log2357Poly_eval_real n s w, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hzp : w ^ ((k : ℤ) - (227 * n : ℤ) - 1) = w ^ k * (w ^ (227 * n + 1))⁻¹ := by
    rw [show (k : ℤ) - (227 * n : ℤ) - 1 = (k : ℤ) - ((227 * n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_sub₀ hw0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [hzp, mul_assoc]

/-- Exact linear-form decomposition of each lobe integral:
`I_{n, s, j} = q_{n, s} * log(r_{j+1} / r_j) + P_{n, s, j}`. -/
theorem log2357LobeInt_eq (n : ℕ) (s : Fin 5) (j : Fin 4) :
    log2357LobeInt n s j =
      (log2357Q n s : ℝ) * Real.log ((log2357Node j.succ : ℝ) / (log2357Node j.castSucc : ℝ)) +
        (log2357RatPart n s j : ℝ) := by
  have hr1 : (0 : ℝ) < (log2357Node j.succ : ℝ) := by fin_cases j <;> norm_num [log2357Node]
  have hr0 : (0 : ℝ) < (log2357Node j.castSucc : ℝ) := by fin_cases j <;> norm_num [log2357Node]
  unfold log2357LobeInt log2357Antideriv log2357RatPart
  rw [Real.log_div hr1.ne' hr0.ne']
  push_cast
  have hsum :
      (∑ k ∈ (Finset.range (438 * n + 5)).erase (227 * n),
        ((log2357Poly n s).coeff k : ℝ) *
          (log2357Node j.succ : ℝ) ^ ((k : ℤ) - (227 * n : ℤ)) / ((k : ℝ) - 227 * (n : ℝ))) -
      (∑ k ∈ (Finset.range (438 * n + 5)).erase (227 * n),
        ((log2357Poly n s).coeff k : ℝ) *
          (log2357Node j.castSucc : ℝ) ^ ((k : ℤ) - (227 * n : ℤ)) / ((k : ℝ) - 227 * (n : ℝ))) =
      ∑ k ∈ (Finset.range (438 * n + 5)).erase (227 * n),
        ((log2357Poly n s).coeff k : ℝ) *
          ((log2357Node j.succ : ℝ) ^ ((k : ℤ) - (227 * n : ℤ)) -
            (log2357Node j.castSucc : ℝ) ^ ((k : ℤ) - (227 * n : ℤ))) /
          ((k : ℝ) - 227 * (n : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- **Exact `SL_4(ℤ)` Unimodular Log-Basis Identities** on `[56, 60, 63, 70, 72]`:
with `L_j = log(r_{j+1} / r_j)`:
- `log 2 = 1 L_0 + 3 L_1 + 4 L_2 + 2 L_3`
- `log 3 = 2 L_0 + 5 L_1 + 6 L_2 + 3 L_3`
- `log 5 = 3 L_0 + 7 L_1 + 9 L_2 + 4 L_3`
- `log 7 = 3 L_0 + 9 L_1 + 11 L_2 + 5 L_3`. -/
theorem log2357_sl4_basis_identities :
    let L0 := Real.log ((60 : ℝ) / 56)
    let L1 := Real.log ((63 : ℝ) / 60)
    let L2 := Real.log ((70 : ℝ) / 63)
    let L3 := Real.log ((72 : ℝ) / 70)
    Real.log 2 = 1 * L0 + 3 * L1 + 4 * L2 + 2 * L3 ∧
      Real.log 3 = 2 * L0 + 5 * L1 + 6 * L2 + 3 * L3 ∧
      Real.log 5 = 3 * L0 + 7 * L1 + 9 * L2 + 4 * L3 ∧
      Real.log 7 = 3 * L0 + 9 * L1 + 11 * L2 + 5 * L3 := by
  have h56 : Real.log 56 = 3 * Real.log 2 + Real.log 7 := by
    rw [show (56 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 7 by norm_num,
        Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  have h60 : Real.log 60 = 2 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (60 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 3 * 5 by norm_num,
        Real.log_mul (by positivity) (by norm_num),
        Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  have h63 : Real.log 63 = 2 * Real.log 3 + Real.log 7 := by
    rw [show (63 : ℝ) = (3 : ℝ) ^ (2 : ℕ) * 7 by norm_num,
        Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  have h70 : Real.log 70 = Real.log 2 + Real.log 5 + Real.log 7 := by
    rw [show (70 : ℝ) = 2 * 5 * 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
  have h72 : Real.log 72 = 3 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (72 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (3 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hL0 : Real.log ((60 : ℝ) / 56) = -Real.log 2 + Real.log 3 + Real.log 5 - Real.log 7 := by
    rw [Real.log_div (by norm_num) (by norm_num), h60, h56]; ring
  have hL1 : Real.log ((63 : ℝ) / 60) = -2 * Real.log 2 + Real.log 3 - Real.log 5 + Real.log 7 := by
    rw [Real.log_div (by norm_num) (by norm_num), h63, h60]; ring
  have hL2 : Real.log ((70 : ℝ) / 63) = Real.log 2 - 2 * Real.log 3 + Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), h70, h63]; ring
  have hL3 : Real.log ((72 : ℝ) / 70) = 2 * Real.log 2 + 2 * Real.log 3 - Real.log 5 - Real.log 7 := by
    rw [Real.log_div (by norm_num) (by norm_num), h72, h70]; ring
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Strict-Sign Polynomial Coefficient Positivity & 6-Line `5 × 5` Non-Vanishing Theorem -/

/-- Positive-coefficient polynomial product lemma: if `f` has strictly positive coefficients on
`0..df` (and `deg f ≤ df`) and `g` has strictly positive coefficients on `0..dg` (and `deg g ≤ dg`),
then `f * g` has strictly positive coefficients on `0..(df + dg)`. -/
private theorem poly_mul_pos_coeffs {f g : ℝ[X]} {df dg : ℕ}
    (hf_deg : f.natDegree ≤ df) (hg_deg : g.natDegree ≤ dg)
    (hf_pos : ∀ k ≤ df, 0 < f.coeff k) (hg_pos : ∀ k ≤ dg, 0 < g.coeff k) :
    (f * g).natDegree ≤ df + dg ∧ ∀ k ≤ df + dg, 0 < (f * g).coeff k := by
  refine ⟨le_trans natDegree_mul_le (Nat.add_le_add hf_deg hg_deg), fun k hk => ?_⟩
  rw [Polynomial.coeff_mul]
  have hf_nn : ∀ i : ℕ, 0 ≤ f.coeff i := fun i => by
    by_cases hi : i ≤ df
    · exact le_of_lt (hf_pos i hi)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hg_nn : ∀ j : ℕ, 0 ≤ g.coeff j := fun j => by
    by_cases hj : j ≤ dg
    · exact le_of_lt (hg_pos j hj)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  let i0 : ℕ := min k df
  have hi0_df : i0 ≤ df := min_le_right k df
  have hi0_k : i0 ≤ k := min_le_left k df
  have hj0_dg : k - i0 ≤ dg := by omega
  have hmem : (i0, k - i0) ∈ Finset.antidiagonal k :=
    Finset.mem_antidiagonal.mpr (Nat.add_sub_cancel' hi0_k)
  have hterm_pos : 0 < f.coeff i0 * g.coeff (k - i0) :=
    mul_pos (hf_pos i0 hi0_df) (hg_pos (k - i0) hj0_dg)
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (fun p _ => mul_nonneg (hf_nn p.1) (hg_nn p.2)) hmem)

private theorem poly_pow_pos_coeffs {f : ℝ[X]} {df : ℕ}
    (hf_deg : f.natDegree ≤ df) (hf_pos : ∀ k ≤ df, 0 < f.coeff k) (n : ℕ) :
    (f ^ n).natDegree ≤ n * df ∧ ∀ k ≤ n * df, 0 < (f ^ n).coeff k := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_mul, natDegree_one, le_refl, true_and]
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact poly_mul_pos_coeffs ih.1 hf_deg ih.2 hf_pos

private theorem poly_linear_pos_coeffs {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (C a * X + C b).natDegree ≤ 1 ∧ ∀ k ≤ 1, 0 < (C a * X + C b).coeff k := by
  have hdeg : (C a * X + C b).natDegree ≤ 1 := by
    have h1 : (C a * X).natDegree ≤ 1 := by
      calc (C a * X).natDegree ≤ (C a).natDegree + X.natDegree := natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ = 1 := zero_add 1
    exact le_trans (natDegree_add_le _ _) (max_le h1 (by simp))
  refine ⟨hdeg, fun k hk => ?_⟩
  have hcases : k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl
  · simp [hb]
  · simp [ha]

private theorem poly_quad_pos_coeffs {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (X ^ 2 + C b * X + C c).natDegree ≤ 2 ∧ ∀ k ≤ 2, 0 < (X ^ 2 + C b * X + C c).coeff k := by
  have hdeg : (X ^ 2 + C b * X + C c).natDegree ≤ 2 := by
    have h1 : (X ^ 2 : ℝ[X]).natDegree ≤ 2 := by simp
    have h2 : (C b * X).natDegree ≤ 2 := by
      calc (C b * X).natDegree ≤ (C b).natDegree + X.natDegree := natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ ≤ 2 := by omega
    exact le_trans (natDegree_add_le _ _)
      (max_le (le_trans (natDegree_add_le _ _) (max_le h1 h2)) (by simp))
  refine ⟨hdeg, fun k hk => ?_⟩
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp [hc]
  · simp [hb]
  · simp

/-- `Q_base(-X)` equals `Q_base_pos(X)` (since `50 + 142 + 96 + 81 + 49 + 2 + 2 = 422` is EVEN!),
which has strictly positive coefficients for ALL `0 ≤ k ≤ 438`! -/
private theorem log2357QBase_comp_neg_pos_coeffs :
    let Qpos : ℝ[X] := (log2357QBase.map (Int.castRingHom ℝ)).comp (-X)
    Qpos.natDegree ≤ 438 ∧ ∀ k ≤ 438, 0 < Qpos.coeff k := by
  have heven : ∀ (p : ℝ[X]) (k : ℕ), (-p) ^ (2 * k) = p ^ (2 * k) := fun p k => by
    rw [pow_mul, neg_sq, ← pow_mul]
  have hodd : ∀ (p : ℝ[X]) (k : ℕ), (-p) ^ (2 * k + 1) = -(p ^ (2 * k + 1)) := fun p k => by
    rw [pow_succ, heven, mul_neg, ← pow_succ]
  have hcomp : (log2357QBase.map (Int.castRingHom ℝ)).comp (-X) =
      (C (1 : ℝ) * X + C 56) ^ 50 * (C (1 : ℝ) * X + C 60) ^ 142 *
      (C (1 : ℝ) * X + C 63) ^ 96 * (C (1 : ℝ) * X + C 70) ^ 81 *
      (C (1 : ℝ) * X + C 72) ^ 49 * (C (2 : ℝ) * X + C 135) ^ 2 *
      (C (1 : ℝ) * X + C 57) ^ 2 * (X ^ 2 + C 124 * X + C 3816) ^ 6 *
      (X ^ 2 + C 125 * X + C 3870) ^ 2 := by
    unfold log2357QBase
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_X, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
      Int.coe_castRingHom, Int.cast_ofNat, C_1, one_mul]
    have hneg_sub : ∀ c : ℝ, (-X - C c : ℝ[X]) = -(X + C c) := fun c => by ring
    have hneg_2x : (C (2 : ℝ) * -X - C 135 : ℝ[X]) = -(C 2 * X + C 135) := by ring
    have hq1 : ((-X : ℝ[X]) ^ 2 - C 124 * -X + C 3816) = X ^ 2 + C 124 * X + C 3816 := by ring
    have hq2 : ((-X : ℝ[X]) ^ 2 - C 125 * -X + C 3870) = X ^ 2 + C 125 * X + C 3870 := by ring
    rw [hneg_sub 56, hneg_sub 60, hneg_sub 63, hneg_sub 70, hneg_sub 72, hneg_sub 57,
        hneg_2x, hq1, hq2]
    rw [show (50 : ℕ) = 2 * 25 by decide, heven,
        show (142 : ℕ) = 2 * 71 by decide, heven,
        show (96 : ℕ) = 2 * 48 by decide, heven,
        show (81 : ℕ) = 2 * 40 + 1 by decide, hodd,
        show (49 : ℕ) = 2 * 24 + 1 by decide, hodd,
        show (2 : ℕ) = 2 * 1 by decide, heven, heven]
    simp only [mul_neg, neg_mul, neg_neg]
  dsimp only
  rw [hcomp]
  have p1 := poly_pow_pos_coeffs (poly_linear_pos_coeffs (a := 1) (b := 56) one_pos (by norm_num)).1
    (poly_linear_pos_coeffs (a := 1) (b := 56) one_pos (by norm_num)).2 50
  have p2 := poly_pow_pos_coeffs (poly_linear_pos_coeffs (a := 1) (b := 60) one_pos (by norm_num)).1
    (poly_linear_pos_coeffs (a := 1) (b := 60) one_pos (by norm_num)).2 142
  have p3 := poly_pow_pos_coeffs (poly_linear_pos_coeffs (a := 1) (b := 63) one_pos (by norm_num)).1
    (poly_linear_pos_coeffs (a := 1) (b := 63) one_pos (by norm_num)).2 96
  have p4 := poly_pow_pos_coeffs (poly_linear_pos_coeffs (a := 1) (b := 70) one_pos (by norm_num)).1
    (poly_linear_pos_coeffs (a := 1) (b := 70) one_pos (by norm_num)).2 81
  have p5 := poly_pow_pos_coeffs (poly_linear_pos_coeffs (a := 1) (b := 72) one_pos (by norm_num)).1
    (poly_linear_pos_coeffs (a := 1) (b := 72) one_pos (by norm_num)).2 49
  have p6 := poly_pow_pos_coeffs (poly_linear_pos_coeffs (a := 2) (b := 135) (by norm_num) (by norm_num)).1
    (poly_linear_pos_coeffs (a := 2) (b := 135) (by norm_num) (by norm_num)).2 2
  have p7 := poly_pow_pos_coeffs (poly_linear_pos_coeffs (a := 1) (b := 57) one_pos (by norm_num)).1
    (poly_linear_pos_coeffs (a := 1) (b := 57) one_pos (by norm_num)).2 2
  have p8 := poly_pow_pos_coeffs (poly_quad_pos_coeffs (b := 124) (c := 3816) (by norm_num) (by norm_num)).1
    (poly_quad_pos_coeffs (b := 124) (c := 3816) (by norm_num) (by norm_num)).2 6
  have p9 := poly_pow_pos_coeffs (poly_quad_pos_coeffs (b := 125) (c := 3870) (by norm_num) (by norm_num)).1
    (poly_quad_pos_coeffs (b := 125) (c := 3870) (by norm_num) (by norm_num)).2 2
  have m12 := poly_mul_pos_coeffs p1.1 p2.1 p1.2 p2.2
  have m13 := poly_mul_pos_coeffs m12.1 p3.1 m12.2 p3.2
  have m14 := poly_mul_pos_coeffs m13.1 p4.1 m13.2 p4.2
  have m15 := poly_mul_pos_coeffs m14.1 p5.1 m14.2 p5.2
  have m16 := poly_mul_pos_coeffs m15.1 p6.1 m15.2 p6.2
  have m17 := poly_mul_pos_coeffs m16.1 p7.1 m16.2 p7.2
  have m18 := poly_mul_pos_coeffs m17.1 p8.1 m17.2 p8.2
  have m19 := poly_mul_pos_coeffs m18.1 p9.1 m18.2 p9.2
  simpa only [mul_one] using m19

/-- Constant sign of `log2357QBaseReal w` on each of the 4 open lobes `(r_j, r_{j+1})`
(with strict positivity on an explicit non-empty sub-interval `(a', b') ⊂ (r_j, r_{j+1})`). -/
private theorem log2357QBaseReal_lobe_sign (j : Fin 4) :
    ∃ (sgn : ℝ) (a' b' : ℝ),
      (sgn = 1 ∨ sgn = -1) ∧
      (log2357Node j.castSucc : ℝ) < a' ∧ a' < b' ∧ b' < (log2357Node j.succ : ℝ) ∧
      (∀ w, (log2357Node j.castSucc : ℝ) < w → w < (log2357Node j.succ : ℝ) →
        0 ≤ sgn * log2357QBaseReal w) ∧
      (∀ w, a' < w → w < b' → 0 < sgn * log2357QBaseReal w) := by
  have hevenR : ∀ (a : ℝ) (k : ℕ), (-a) ^ (2 * k) = a ^ (2 * k) := fun a k => by
    rw [pow_mul, neg_sq, ← pow_mul]
  have hoddR : ∀ (a : ℝ) (k : ℕ), (-a) ^ (2 * k + 1) = -(a ^ (2 * k + 1)) := fun a k => by
    rw [pow_succ, hevenR, mul_neg, ← pow_succ]
  have hflip142 : ∀ w : ℝ, (w - 60) ^ 142 = (60 - w) ^ 142 := fun w => by
    rw [show w - 60 = -(60 - w) by ring, show (142 : ℕ) = 2 * 71 by decide, hevenR]
  have hflip96 : ∀ w : ℝ, (w - 63) ^ 96 = (63 - w) ^ 96 := fun w => by
    rw [show w - 63 = -(63 - w) by ring, show (96 : ℕ) = 2 * 48 by decide, hevenR]
  have hflip81 : ∀ w : ℝ, (w - 70) ^ 81 = -((70 - w) ^ 81) := fun w => by
    rw [show w - 70 = -(70 - w) by ring, show (81 : ℕ) = 2 * 40 + 1 by decide, hoddR]
  have hflip49 : ∀ w : ℝ, (w - 72) ^ 49 = -((72 - w) ^ 49) := fun w => by
    rw [show w - 72 = -(72 - w) by ring, show (49 : ℕ) = 2 * 24 + 1 by decide, hoddR]
  have heven_nn : ∀ w : ℝ,
      0 ≤ (2 * w - 135) ^ 2 * (w - 57) ^ 2 *
        (w ^ 2 - 124 * w + 3816) ^ 6 * (w ^ 2 - 125 * w + 3870) ^ 2 := fun w => by
    have h6 : 0 ≤ (w ^ 2 - 124 * w + 3816) ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul]; positivity
    positivity
  have hsplit : ∀ w : ℝ,
      log2357QBaseReal w =
        ((w - 56) ^ 50 * (w - 60) ^ 142 * (w - 63) ^ 96 * (w - 70) ^ 81 * (w - 72) ^ 49) *
        ((2 * w - 135) ^ 2 * (w - 57) ^ 2 *
          (w ^ 2 - 124 * w + 3816) ^ 6 * (w ^ 2 - 125 * w + 3870) ^ 2) := fun w => by
    unfold log2357QBaseReal
    simp only [mul_assoc]
  have hev_pos_of : ∀ {w : ℝ}, 2 * w - 135 ≠ 0 → w - 57 ≠ 0 →
      w ^ 2 - 124 * w + 3816 ≠ 0 → w ^ 2 - 125 * w + 3870 ≠ 0 →
      0 < (2 * w - 135) ^ 2 * (w - 57) ^ 2 *
        (w ^ 2 - 124 * w + 3816) ^ 6 * (w ^ 2 - 125 * w + 3870) ^ 2 := by
    intro w h1 h2 h3 h4
    have p1 : 0 < (2 * w - 135) ^ 2 := sq_pos_of_ne_zero h1
    have p2 : 0 < (w - 57) ^ 2 := sq_pos_of_ne_zero h2
    have p3 : 0 < (w ^ 2 - 124 * w + 3816) ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul]; exact pow_pos (sq_pos_of_ne_zero h3) 3
    have p4 : 0 < (w ^ 2 - 125 * w + 3870) ^ 2 := sq_pos_of_ne_zero h4
    positivity
  fin_cases j
  · -- Lobe 0: (56, 60), sgn = 1
    refine ⟨1, 58, 59, Or.inl rfl, by norm_num [log2357Node], by norm_num,
      by norm_num [log2357Node], ?_, ?_⟩
    · intro w hw1 hw2
      norm_num [log2357Node] at hw1 hw2
      rw [one_mul, hsplit, hflip142, hflip96, hflip81, hflip49]
      simp only [mul_neg, neg_mul, neg_neg]
      have h1 : 0 < w - 56 := by linarith
      have h2 : 0 < 60 - w := by linarith
      have h3 : 0 < 63 - w := by linarith
      have h4 : 0 < 70 - w := by linarith
      have h5 : 0 < 72 - w := by linarith
      exact mul_nonneg (by positivity) (heven_nn w)
    · intro w hw1 hw2
      rw [one_mul, hsplit, hflip142, hflip96, hflip81, hflip49]
      simp only [mul_neg, neg_mul, neg_neg]
      have h1 : 0 < w - 56 := by linarith
      have h2 : 0 < 60 - w := by linarith
      have h3 : 0 < 63 - w := by linarith
      have h4 : 0 < 70 - w := by linarith
      have h5 : 0 < 72 - w := by linarith
      exact mul_pos (by positivity) (hev_pos_of (by linarith) (by linarith)
        (ne_of_lt (by nlinarith)) (ne_of_lt (by nlinarith)))
  · -- Lobe 1: (60, 63), sgn = 1
    refine ⟨1, 61, 62, Or.inl rfl, by norm_num [log2357Node], by norm_num,
      by norm_num [log2357Node], ?_, ?_⟩
    · intro w hw1 hw2
      norm_num [log2357Node] at hw1 hw2
      rw [one_mul, hsplit, hflip96, hflip81, hflip49]
      simp only [mul_neg, neg_mul, neg_neg]
      have h1 : 0 < w - 56 := by linarith
      have h2 : 0 < w - 60 := by linarith
      have h3 : 0 < 63 - w := by linarith
      have h4 : 0 < 70 - w := by linarith
      have h5 : 0 < 72 - w := by linarith
      exact mul_nonneg (by positivity) (heven_nn w)
    · intro w hw1 hw2
      rw [one_mul, hsplit, hflip96, hflip81, hflip49]
      simp only [mul_neg, neg_mul, neg_neg]
      have h1 : 0 < w - 56 := by linarith
      have h2 : 0 < w - 60 := by linarith
      have h3 : 0 < 63 - w := by linarith
      have h4 : 0 < 70 - w := by linarith
      have h5 : 0 < 72 - w := by linarith
      exact mul_pos (by positivity) (hev_pos_of (by linarith) (by linarith)
        (ne_of_lt (by nlinarith)) (ne_of_lt (by nlinarith)))
  · -- Lobe 2: (63, 70), sgn = 1
    refine ⟨1, 64, 65, Or.inl rfl, by norm_num [log2357Node], by norm_num,
      by norm_num [log2357Node], ?_, ?_⟩
    · intro w hw1 hw2
      norm_num [log2357Node] at hw1 hw2
      rw [one_mul, hsplit, hflip81, hflip49]
      simp only [mul_neg, neg_mul, neg_neg]
      have h1 : 0 < w - 56 := by linarith
      have h2 : 0 < w - 60 := by linarith
      have h3 : 0 < w - 63 := by linarith
      have h4 : 0 < 70 - w := by linarith
      have h5 : 0 < 72 - w := by linarith
      exact mul_nonneg (by positivity) (heven_nn w)
    · intro w hw1 hw2
      rw [one_mul, hsplit, hflip81, hflip49]
      simp only [mul_neg, neg_mul, neg_neg]
      have h1 : 0 < w - 56 := by linarith
      have h2 : 0 < w - 60 := by linarith
      have h3 : 0 < w - 63 := by linarith
      have h4 : 0 < 70 - w := by linarith
      have h5 : 0 < 72 - w := by linarith
      exact mul_pos (by positivity) (hev_pos_of (by linarith) (by linarith)
        (ne_of_lt (by nlinarith)) (ne_of_lt (by nlinarith)))
  · -- Lobe 3: (70, 72), sgn = -1
    refine ⟨-1, 705 / 10, 715 / 10, Or.inr rfl, by norm_num [log2357Node], by norm_num,
      by norm_num [log2357Node], ?_, ?_⟩
    · intro w hw1 hw2
      norm_num [log2357Node] at hw1 hw2
      rw [neg_one_mul, hsplit, hflip49]
      simp only [mul_neg, neg_mul, neg_neg]
      have h1 : 0 < w - 56 := by linarith
      have h2 : 0 < w - 60 := by linarith
      have h3 : 0 < w - 63 := by linarith
      have h4 : 0 < w - 70 := by linarith
      have h5 : 0 < 72 - w := by linarith
      exact mul_nonneg (by positivity) (heven_nn w)
    · intro w hw1 hw2
      rw [neg_one_mul, hsplit, hflip49]
      simp only [mul_neg, neg_mul, neg_neg]
      have h1 : 0 < w - 56 := by linarith
      have h2 : 0 < w - 60 := by linarith
      have h3 : 0 < w - 63 := by linarith
      have h4 : 0 < w - 70 := by linarith
      have h5 : 0 < 72 - w := by linarith
      exact mul_pos (by positivity) (hev_pos_of (by linarith) (by linarith)
        (ne_of_gt (by nlinarith)) (ne_of_gt (by nlinarith)))

/-- Helper: if `F` is continuous on `[a, b]` with `F' ≥ 0` on `(a, b)` and `F' > 0` on `(a', b') ⊂ (a, b)`,
then `F a < F b`. -/
private theorem strict_inc_of_deriv_nonneg_pos_subinterval
    {F F' : ℝ → ℝ} {a a' b' b : ℝ}
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    (hcont : ContinuousOn F (Set.Icc a b))
    (hderiv : ∀ w ∈ Set.Ioo a b, HasDerivAt F (F' w) w)
    (hnn : ∀ w ∈ Set.Ioo a b, 0 ≤ F' w)
    (hpos : ∀ w ∈ Set.Ioo a' b', 0 < F' w) :
    F a < F b := by
  have hmono : MonotoneOn F (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
    · intro w hw
      rw [interior_Icc] at hw
      exact (hderiv w hw).differentiableAt.differentiableWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      rw [(hderiv w hw).deriv]
      exact hnn w hw
  have h1 : F a ≤ F a' :=
    hmono ⟨le_rfl, by linarith⟩ ⟨le_of_lt haa', by linarith⟩ (le_of_lt haa')
  have h3 : F b' ≤ F b :=
    hmono ⟨by linarith, le_of_lt hb'b⟩ ⟨by linarith, le_rfl⟩ (le_of_lt hb'b)
  have hcont' : ContinuousOn F (Set.Icc a' b') :=
    hcont.mono (fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have hdiff' : ∀ w ∈ Set.Ioo a' b', HasDerivAt F (F' w) w :=
    fun w hw => hderiv w ⟨by linarith [hw.1], by linarith [hw.2]⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' ha'b' hcont' hdiff'
  have h2 : F a' < F b' := by
    have hcp : 0 < F' c := hpos c hc
    have hEq : F b' - F a' = F' c * (b' - a') := by
      rw [hslope]; field_simp [(sub_pos.mpr ha'b').ne']
    have hgt : 0 < F' c * (b' - a') := mul_pos hcp (sub_pos.mpr ha'b')
    linarith
  linarith

/-- Helper: a nonzero polynomial `R ∈ ℝ[X]` of degree `≤ 4` with 4 distinct roots `ξ_0 < ξ_1 < ξ_2 < ξ_3`
factors as `C (R.leadingCoeff) * (X - C ξ_0) * (X - C ξ_1) * (X - C ξ_2) * (X - C ξ_3)`. -/
private theorem poly_deg4_factor_of_four_roots {R : ℝ[X]} (hR_ne : R ≠ 0) (hR_deg : R.natDegree ≤ 4)
    {ξ0 ξ1 ξ2 ξ3 : ℝ} (h01 : ξ0 < ξ1) (h12 : ξ1 < ξ2) (h23 : ξ2 < ξ3)
    (hr0 : R.eval ξ0 = 0) (hr1 : R.eval ξ1 = 0) (hr2 : R.eval ξ2 = 0) (hr3 : R.eval ξ3 = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ R = C c * (X - C ξ0) * (X - C ξ1) * (X - C ξ2) * (X - C ξ3) := by
  have hd0 : (X - C ξ0) ∣ R := Polynomial.dvd_iff_isRoot.mpr hr0
  rcases hd0 with ⟨q1, hq1⟩
  have hq1_ne : q1 ≠ 0 := by intro h; rw [h, mul_zero] at hq1; exact hR_ne hq1
  have hq1_r1 : q1.eval ξ1 = 0 := by
    have h := congrArg (Polynomial.eval ξ1) hq1
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hr1] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by linarith)
  rcases Polynomial.dvd_iff_isRoot.mpr hq1_r1 with ⟨q2, hq2⟩
  have hq2_ne : q2 ≠ 0 := by intro h; rw [h, mul_zero] at hq2; exact hq1_ne hq2
  have hq2_r2 : q2.eval ξ2 = 0 := by
    have h := congrArg (Polynomial.eval ξ2) hq1
    rw [hq2] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hr2] at h
    have h1 := (mul_eq_zero.mp h.symm).resolve_left (by linarith)
    exact (mul_eq_zero.mp h1).resolve_left (by linarith)
  rcases Polynomial.dvd_iff_isRoot.mpr hq2_r2 with ⟨q3, hq3⟩
  have hq3_ne : q3 ≠ 0 := by intro h; rw [h, mul_zero] at hq3; exact hq2_ne hq3
  have hq3_r3 : q3.eval ξ3 = 0 := by
    have h := congrArg (Polynomial.eval ξ3) hq1
    rw [hq2, hq3] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hr3] at h
    have h1 := (mul_eq_zero.mp h.symm).resolve_left (by linarith)
    have h2 := (mul_eq_zero.mp h1).resolve_left (by linarith)
    exact (mul_eq_zero.mp h2).resolve_left (by linarith)
  rcases Polynomial.dvd_iff_isRoot.mpr hq3_r3 with ⟨q4, hq4⟩
  have hR_eq : R = q4 * ((X - C ξ0) * (X - C ξ1) * (X - C ξ2) * (X - C ξ3)) := by
    rw [hq1, hq2, hq3, hq4]; ring
  have hq4_ne : q4 ≠ 0 := by intro h; rw [h, zero_mul] at hR_eq; exact hR_ne hR_eq
  have hprod_monic : ((X - C ξ0) * (X - C ξ1) * (X - C ξ2) * (X - C ξ3)).Monic :=
    (((Polynomial.monic_X_sub_C ξ0).mul (Polynomial.monic_X_sub_C ξ1)).mul
      (Polynomial.monic_X_sub_C ξ2)).mul (Polynomial.monic_X_sub_C ξ3)
  have hprod_deg : ((X - C ξ0) * (X - C ξ1) * (X - C ξ2) * (X - C ξ3)).natDegree = 4 := by
    have m0 := Polynomial.monic_X_sub_C ξ0
    have m1 := Polynomial.monic_X_sub_C ξ1
    have m2 := Polynomial.monic_X_sub_C ξ2
    have m3 := Polynomial.monic_X_sub_C ξ3
    rw [Polynomial.natDegree_mul (m0.mul m1 |>.mul m2).ne_zero m3.ne_zero,
        Polynomial.natDegree_mul (m0.mul m1).ne_zero m2.ne_zero,
        Polynomial.natDegree_mul m0.ne_zero m1.ne_zero,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hdeg_add : R.natDegree = q4.natDegree + 4 := by
    rw [hR_eq, Polynomial.natDegree_mul hq4_ne hprod_monic.ne_zero, hprod_deg]
  have hq4_deg0 : q4.natDegree = 0 := by omega
  set c : ℝ := q4.coeff 0
  have hq4_eq : q4 = C c := Polynomial.eq_C_of_natDegree_eq_zero hq4_deg0
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hq4_eq; exact hq4_ne hq4_eq
  refine ⟨c, hc_ne, ?_⟩
  rw [hR_eq, hq4_eq]; ring

private theorem poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  exact map_sum (Polynomial.lcoeff ℝ k) f s

private theorem poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (w : ℝ) :
    (∑ i ∈ s, f i).eval w = ∑ i ∈ s, (f i).eval w := by
  exact map_sum (Polynomial.evalRingHom w) f s

private theorem poly_coeff_comp_neg_X (p : ℝ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : ℝ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih1, ih2, mul_add]
  | monomial n a =>
    have hmon : (Polynomial.monomial n a).comp (-X) = C (a * (-1 : ℝ) ^ n) * X ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp,
          mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    rw [hmon, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hnk : n = k
    · subst hnk; simp [mul_comm]
    · have hkn : k ≠ n := fun h => hnk h.symm
      simp [hkn]

/-- **Part 1 Core Theorem (`log2357_mat5_left_kernel_trivial`) — The 6-Line Universal Strict-Sign
`5 × 5` Non-Vanishing Theorem**:
for EVERY `n ≥ 1`, the `5 × 5` matrix `log2357Mat n` has trivial left kernel (`u^T M = 0 ⇒ u = 0`). -/
theorem log2357_mat5_left_kernel_trivial {n : ℕ} (hn : 1 ≤ n) (u : Fin 5 → ℝ)
    (hq0 : ∑ s : Fin 5, u s * (log2357Q n s : ℝ) = 0)
    (hp0 : ∀ j : Fin 4, ∑ s : Fin 5, u s * (log2357RatPart n s j : ℝ) = 0) :
    u = 0 := by
  by_contra hu_ne
  -- Build the nonzero real polynomial R(X) = ∑_{s < 5} u s * (X - 64)^s of degree ≤ 4
  let R : ℝ[X] := ∑ s : Fin 5, C (u s) * (X - C (64 : ℝ)) ^ s.val
  have hR_deg : R.natDegree ≤ 4 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
    have h1 : (C (u s) * (X - C (64 : ℝ)) ^ s.val).natDegree ≤ s.val := by
      calc (C (u s) * (X - C (64 : ℝ)) ^ s.val).natDegree
          ≤ (C (u s)).natDegree + ((X - C (64 : ℝ)) ^ s.val).natDegree := natDegree_mul_le
        _ ≤ 0 + s.val * 1 := Nat.add_le_add (by simp)
            (le_trans natDegree_pow_le (Nat.mul_le_mul_left s.val (natDegree_X_sub_C_le (64 : ℝ))))
        _ = s.val := by omega
    have hs := s.isLt
    omega
  have hR_ne : R ≠ 0 := by
    intro hR0
    -- Substitute X ↦ X + 64 so R(X + 64) = ∑ u_s X^s = 0 ⇒ every u_s = 0!
    have hcomp : R.comp (X + C (64 : ℝ)) = ∑ s : Fin 5, C (u s) * X ^ s.val := by
      dsimp only [R]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
          Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      ring
    rw [hR0, Polynomial.zero_comp] at hcomp
    apply hu_ne
    ext s
    simp only [Pi.zero_apply]
    have hcs := congrArg (fun p : ℝ[X] => p.coeff s.val) hcomp.symm
    rw [Polynomial.coeff_zero, poly_finset_sum_coeff] at hcs
    rw [Finset.sum_eq_single s] at hcs
    · simpa only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one] using hcs
    · intro t _ hts
      have hne : s.val ≠ t.val := fun h => hts (Fin.ext h.symm)
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne, ↓reduceIte, mul_zero]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hReval_eq : ∀ w : ℝ, R.eval w = ∑ s : Fin 5, u s * (w - 64) ^ s.val := fun w => by
    dsimp only [R]
    rw [poly_eval_finset_sum]
    refine Finset.sum_congr rfl fun s _ => by simp
  have hR_cont : Continuous (fun w : ℝ => R.eval w) := by
    have heq : (fun w : ℝ => R.eval w) = fun w => ∑ s : Fin 5, u s * (w - 64) ^ s.val :=
      funext hReval_eq
    rw [heq]
    rw [show (fun w : ℝ => ∑ s : Fin 5, u s * (w - 64) ^ s.val) =
      fun w => u 0 * (w - 64) ^ 0 + u 1 * (w - 64) ^ 1 + u 2 * (w - 64) ^ 2 +
        u 3 * (w - 64) ^ 3 + u 4 * (w - 64) ^ 4 by ext w; simp [Fin.sum_univ_five]]
    fun_prop
  -- Combined antiderivative F(w) = ∑ u_s * A_{n, s}(w) vanishes on every lobe endpoint difference!
  let F : ℝ → ℝ := fun w => ∑ s : Fin 5, u s * log2357Antideriv n s w
  have hF_deriv : ∀ w : ℝ, 0 < w →
      HasDerivAt F (R.eval w * log2357QBaseReal w ^ n / w ^ (227 * n + 1)) w := by
    intro w hw
    have hd : HasDerivAt F
        (∑ s : Fin 5, u s * ((w - 64) ^ s.val * log2357QBaseReal w ^ n / w ^ (227 * n + 1))) w :=
      HasDerivAt.fun_sum fun s _ => (hasDerivAt_log2357Antideriv n s hw).const_mul (u s)
    convert hd using 1
    rw [hReval_eq w, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hF_lobe_zero : ∀ j : Fin 4,
      F (log2357Node j.succ : ℝ) - F (log2357Node j.castSucc : ℝ) = 0 := by
    intro j
    have h1 : F (log2357Node j.succ : ℝ) - F (log2357Node j.castSucc : ℝ) =
        ∑ s : Fin 5, u s * log2357LobeInt n s j := by
      dsimp only [F, log2357LobeInt]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [h1]
    have h2 : ∑ s : Fin 5, u s * log2357LobeInt n s j =
        (∑ s : Fin 5, u s * (log2357Q n s : ℝ)) *
          Real.log ((log2357Node j.succ : ℝ) / (log2357Node j.castSucc : ℝ)) +
        ∑ s : Fin 5, u s * (log2357RatPart n s j : ℝ) := by
      have hterm : ∀ s : Fin 5,
          u s * log2357LobeInt n s j =
            u s * (log2357Q n s : ℝ) *
              Real.log ((log2357Node j.succ : ℝ) / (log2357Node j.castSucc : ℝ)) +
            u s * (log2357RatPart n s j : ℝ) := fun s => by
        rw [log2357LobeInt_eq n s j]; ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [h2, hq0, hp0 j, zero_mul, add_zero]
  -- By strict lobe sign + IVT + MVT, R has a root ξ_j in EVERY open lobe (r_j, r_{j+1})!
  have hroot : ∀ j : Fin 4,
      ∃ ξ : ℝ, (log2357Node j.castSucc : ℝ) < ξ ∧ ξ < (log2357Node j.succ : ℝ) ∧ R.eval ξ = 0 := by
    intro j
    by_contra hno
    have hR_ne_on : ∀ w ∈ Set.Ioo (log2357Node j.castSucc : ℝ) (log2357Node j.succ : ℝ),
        R.eval w ≠ 0 := fun w hw h0 => hno ⟨w, hw.1, hw.2, h0⟩
    obtain ⟨sgn, a', b', _, haa', ha'b', hb'b, hq_nn, hq_pos⟩ := log2357QBaseReal_lobe_sign j
    have hmid_mem : a' ∈ Set.Ioo (log2357Node j.castSucc : ℝ) (log2357Node j.succ : ℝ) :=
      ⟨haa', lt_trans ha'b' hb'b⟩
    have hR_const_sign :
        (∀ w ∈ Set.Ioo (log2357Node j.castSucc : ℝ) (log2357Node j.succ : ℝ), 0 < R.eval w) ∨
        (∀ w ∈ Set.Ioo (log2357Node j.castSucc : ℝ) (log2357Node j.succ : ℝ), R.eval w < 0) := by
      rcases lt_or_gt_of_ne (hR_ne_on a' hmid_mem) with hneg | hpos
      · right
        intro w hw
        by_contra hge
        have hw_pos : 0 < R.eval w := lt_of_le_of_ne (not_lt.mp hge) (hR_ne_on w hw).symm
        rcases lt_or_gt_of_ne (show w ≠ a' by intro heq; rw [heq] at hw_pos; linarith) with hwa | haw
        · have h0mem : (0 : ℝ) ∈ Set.Icc (R.eval a') (R.eval w) := ⟨le_of_lt hneg, le_of_lt hw_pos⟩
          obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (le_of_lt hwa) hR_cont.continuousOn h0mem
          exact hR_ne_on c ⟨lt_of_lt_of_le hw.1 hc.1, lt_of_le_of_lt hc.2 (lt_trans ha'b' hb'b)⟩ hc0
        · have h0mem : (0 : ℝ) ∈ Set.Icc (R.eval a') (R.eval w) := ⟨le_of_lt hneg, le_of_lt hw_pos⟩
          obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (le_of_lt haw) hR_cont.continuousOn h0mem
          exact hR_ne_on c ⟨lt_of_lt_of_le haa' hc.1, lt_of_le_of_lt hc.2 hw.2⟩ hc0
      · left
        intro w hw
        by_contra hle
        have hw_neg : R.eval w < 0 := lt_of_le_of_ne (not_lt.mp hle) (hR_ne_on w hw)
        rcases lt_or_gt_of_ne (show w ≠ a' by intro heq; rw [heq] at hw_neg; linarith) with hwa | haw
        · have h0mem : (0 : ℝ) ∈ Set.Icc (R.eval w) (R.eval a') := ⟨le_of_lt hw_neg, le_of_lt hpos⟩
          obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (le_of_lt hwa) hR_cont.continuousOn h0mem
          exact hR_ne_on c ⟨lt_of_lt_of_le hw.1 hc.1, lt_of_le_of_lt hc.2 (lt_trans ha'b' hb'b)⟩ hc0
        · have h0mem : (0 : ℝ) ∈ Set.Icc (R.eval w) (R.eval a') := ⟨le_of_lt hw_neg, le_of_lt hpos⟩
          obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (le_of_lt haw) hR_cont.continuousOn h0mem
          exact hR_ne_on c ⟨lt_of_lt_of_le haa' hc.1, lt_of_le_of_lt hc.2 hw.2⟩ hc0
    have hr0_pos : (0 : ℝ) < (log2357Node j.castSucc : ℝ) := by fin_cases j <;> norm_num [log2357Node]
    have hsgn_pow : ∀ w : ℝ, (sgn ^ n) * log2357QBaseReal w ^ n = (sgn * log2357QBaseReal w) ^ n :=
      fun w => (mul_pow sgn (log2357QBaseReal w) n).symm
    rcases hR_const_sign with hRpos | hRneg
    · let G : ℝ → ℝ := fun w => sgn ^ n * F w
      have hG_deriv : ∀ w ∈ Set.Ioo (log2357Node j.castSucc : ℝ) (log2357Node j.succ : ℝ),
          HasDerivAt G (R.eval w * (sgn * log2357QBaseReal w) ^ n / w ^ (227 * n + 1)) w := by
        intro w hw
        have hd := (hF_deriv w (lt_trans hr0_pos hw.1)).const_mul (sgn ^ n)
        convert hd using 1
        rw [← hsgn_pow w]; ring
      have hG_cont : ContinuousOn G (Set.Icc (log2357Node j.castSucc : ℝ) (log2357Node j.succ : ℝ)) :=
        fun w hw => ((hF_deriv w (lt_of_lt_of_le hr0_pos hw.1)).const_mul (sgn ^ n)).continuousAt.continuousWithinAt
      have hinc := strict_inc_of_deriv_nonneg_pos_subinterval haa' ha'b' hb'b hG_cont hG_deriv
        (fun w hw => by
          have h1 := le_of_lt (hRpos w hw)
          have h2 := pow_nonneg (hq_nn w hw.1 hw.2) n
          have h3 : 0 < w ^ (227 * n + 1) := pow_pos (lt_trans hr0_pos hw.1) _
          positivity)
        (fun w hw => by
          have hw_lobe : w ∈ Set.Ioo (log2357Node j.castSucc : ℝ) (log2357Node j.succ : ℝ) :=
            ⟨lt_trans haa' hw.1, lt_trans hw.2 hb'b⟩
          have h1 := hRpos w hw_lobe
          have h2 := pow_pos (hq_pos w hw.1 hw.2) n
          have h3 : 0 < w ^ (227 * n + 1) := pow_pos (lt_trans hr0_pos hw_lobe.1) _
          positivity)
      have hzero : G (log2357Node j.succ : ℝ) - G (log2357Node j.castSucc : ℝ) = 0 := by
        dsimp only [G]; rw [← mul_sub, hF_lobe_zero j, mul_zero]
      linarith
    · let G : ℝ → ℝ := fun w => -(sgn ^ n) * F w
      have hG_deriv : ∀ w ∈ Set.Ioo (log2357Node j.castSucc : ℝ) (log2357Node j.succ : ℝ),
          HasDerivAt G ((-R.eval w) * (sgn * log2357QBaseReal w) ^ n / w ^ (227 * n + 1)) w := by
        intro w hw
        have hd := (hF_deriv w (lt_trans hr0_pos hw.1)).const_mul (-(sgn ^ n))
        convert hd using 1
        rw [← hsgn_pow w]; ring
      have hG_cont : ContinuousOn G (Set.Icc (log2357Node j.castSucc : ℝ) (log2357Node j.succ : ℝ)) :=
        fun w hw => ((hF_deriv w (lt_of_lt_of_le hr0_pos hw.1)).const_mul (-(sgn ^ n))).continuousAt.continuousWithinAt
      have hinc := strict_inc_of_deriv_nonneg_pos_subinterval haa' ha'b' hb'b hG_cont hG_deriv
        (fun w hw => by
          have h1 : 0 ≤ -R.eval w := by linarith [hRneg w hw]
          have h2 := pow_nonneg (hq_nn w hw.1 hw.2) n
          have h3 : 0 < w ^ (227 * n + 1) := pow_pos (lt_trans hr0_pos hw.1) _
          positivity)
        (fun w hw => by
          have hw_lobe : w ∈ Set.Ioo (log2357Node j.castSucc : ℝ) (log2357Node j.succ : ℝ) :=
            ⟨lt_trans haa' hw.1, lt_trans hw.2 hb'b⟩
          have h1 : 0 < -R.eval w := by linarith [hRneg w hw_lobe]
          have h2 := pow_pos (hq_pos w hw.1 hw.2) n
          have h3 : 0 < w ^ (227 * n + 1) := pow_pos (lt_trans hr0_pos hw_lobe.1) _
          positivity)
      have hzero : G (log2357Node j.succ : ℝ) - G (log2357Node j.castSucc : ℝ) = 0 := by
        dsimp only [G]; rw [← mul_sub, hF_lobe_zero j, mul_zero]
      linarith
  obtain ⟨ξ0, hξ0_lo, hξ0_hi, hRξ0⟩ := hroot 0
  obtain ⟨ξ1, hξ1_lo, hξ1_hi, hRξ1⟩ := hroot 1
  obtain ⟨ξ2, hξ2_lo, hξ2_hi, hRξ2⟩ := hroot 2
  obtain ⟨ξ3, hξ3_lo, hξ3_hi, hRξ3⟩ := hroot 3
  simp only [log2357Node] at hξ0_lo hξ0_hi hξ1_lo hξ1_hi hξ2_lo hξ2_hi hξ3_lo hξ3_hi
  obtain ⟨c0, hc0_ne, hR_fac⟩ := poly_deg4_factor_of_four_roots hR_ne hR_deg
    (lt_trans hξ0_hi hξ1_lo) (lt_trans hξ1_hi hξ2_lo) (lt_trans hξ2_hi hξ3_lo)
    hRξ0 hRξ1 hRξ2 hRξ3
  -- Now compare [w^(227n)] (R * Q_base^n) = ∑ u_s q_{n, s} = 0 against strict positivity of H(-X)!
  let Qreal : ℝ[X] := log2357QBase.map (Int.castRingHom ℝ)
  have hcoeff_zero : (R * Qreal ^ n).coeff (227 * n) = 0 := by
    have hsum_poly : R * Qreal ^ n =
        ∑ s : Fin 5, C (u s) * (log2357Poly n s).map (Int.castRingHom ℝ) := by
      dsimp only [R, Qreal, log2357Poly]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_C]
      simp only [Int.coe_castRingHom, Int.cast_ofNat]
      ring
    rw [hsum_poly, poly_finset_sum_coeff]
    have hterm : ∀ s : Fin 5,
        (C (u s) * (log2357Poly n s).map (Int.castRingHom ℝ)).coeff (227 * n) =
          u s * (log2357Q n s : ℝ) := fun s => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      rfl
    simp only [hterm]
    exact hq0
  -- Substitute X ↦ -X: ((R * Qreal^n).comp (-X)).coeff (227n) = (-1)^(227n) * 0 = 0
  have hcomp_zero : ((R * Qreal ^ n).comp (-X)).coeff (227 * n) = 0 := by
    rw [poly_coeff_comp_neg_X, hcoeff_zero, mul_zero]
  -- On the other hand, (R * Qreal^n).comp (-X) = C c0 * PosPoly with PosPoly.coeff (227n) > 0!
  have hR_comp : R.comp (-X) =
      C c0 * ((C (1 : ℝ) * X + C ξ0) * (C (1 : ℝ) * X + C ξ1) *
        (C (1 : ℝ) * X + C ξ2) * (C (1 : ℝ) * X + C ξ3)) := by
    rw [hR_fac]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp,
      C_1, one_mul]
    ring
  have hQ_pos := log2357QBase_comp_neg_pos_coeffs
  have hQn_pos := poly_pow_pos_coeffs hQ_pos.1 hQ_pos.2 n
  have hl0 := poly_linear_pos_coeffs (a := 1) (b := ξ0) one_pos (by linarith)
  have hl1 := poly_linear_pos_coeffs (a := 1) (b := ξ1) one_pos (by linarith)
  have hl2 := poly_linear_pos_coeffs (a := 1) (b := ξ2) one_pos (by linarith)
  have hl3 := poly_linear_pos_coeffs (a := 1) (b := ξ3) one_pos (by linarith)
  have m01 := poly_mul_pos_coeffs hl0.1 hl1.1 hl0.2 hl1.2
  have m02 := poly_mul_pos_coeffs m01.1 hl2.1 m01.2 hl2.2
  have m03 := poly_mul_pos_coeffs m02.1 hl3.1 m02.2 hl3.2
  have mall := poly_mul_pos_coeffs m03.1 hQn_pos.1 m03.2 hQn_pos.2
  have hpos_coeff :
      0 < (((C (1 : ℝ) * X + C ξ0) * (C (1 : ℝ) * X + C ξ1) *
            (C (1 : ℝ) * X + C ξ2) * (C (1 : ℝ) * X + C ξ3)) *
          (Qreal.comp (-X)) ^ n).coeff (227 * n) :=
    mall.2 (227 * n) (by omega)
  have hprod_eq :
      (R * Qreal ^ n).comp (-X) =
        C c0 * (((C (1 : ℝ) * X + C ξ0) * (C (1 : ℝ) * X + C ξ1) *
          (C (1 : ℝ) * X + C ξ2) * (C (1 : ℝ) * X + C ξ3)) * (Qreal.comp (-X)) ^ n) := by
    rw [Polynomial.mul_comp, Polynomial.pow_comp, hR_comp]
    ring
  rw [hprod_eq, Polynomial.coeff_C_mul] at hcomp_zero
  exact (mul_ne_zero hc0_ne hpos_coeff.ne') hcomp_zero

/-- **Exact `5 × 5` Matrix Invertibility (`det ≠ 0`) for EVERY `n ≥ 1`**. -/
theorem log2357_mat5_isUnit_det {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (log2357Mat n).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.vecMul_injective_iff_isUnit]
  intro u1 u2 heq
  dsimp only at heq
  have hdiff : Matrix.vecMul (u1 - u2) (log2357Mat n) = 0 := by
    rw [Matrix.sub_vecMul, heq, sub_self]
  have h0 : u1 - u2 = 0 := by
    apply log2357_mat5_left_kernel_trivial hn (u1 - u2)
    · have h := congrFun hdiff 0
      simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply, log2357Mat] using h
    · intro j
      fin_cases j
      · have h := congrFun hdiff 1
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, log2357Mat] at h; exact h
      · have h := congrFun hdiff 2
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, log2357Mat] at h; exact h
      · have h := congrFun hdiff 3
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, log2357Mat] at h; exact h
      · have h := congrFun hdiff 4
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, log2357Mat] at h; exact h
  exact sub_eq_zero.mp h0

/-- **Homogeneous Non-Vanishing**: for every `n ≥ 1` and every nonzero `v : Fin 4 → ℤ`,
there exists `s : Fin 5` with `∑ j : Fin 4, v j * P_{n, s, j} ≠ 0`. -/
theorem log2357_exists_nonzero_hom {n : ℕ} (hn : 1 ≤ n) (v : Fin 4 → ℤ)
    (hv : ∃ j : Fin 4, v j ≠ 0) :
    ∃ s : Fin 5, ∑ j : Fin 4, (v j : ℚ) * log2357RatPart n s j ≠ 0 := by
  by_contra hall
  have hzero : ∀ s : Fin 5, ∑ j : Fin 4, (v j : ℚ) * log2357RatPart n s j = 0 := by
    intro s; by_contra hne; exact hall ⟨s, hne⟩
  let w : Fin 5 → ℝ := fun c =>
    match c with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => (v 0 : ℝ)
    | ⟨2, _⟩ => (v 1 : ℝ)
    | ⟨3, _⟩ => (v 2 : ℝ)
    | ⟨4, _⟩ => (v 3 : ℝ)
  have hmul : Matrix.mulVec (log2357Mat n) w = 0 := by
    ext s
    have hR := congrArg (Rat.cast (K := ℝ)) (hzero s)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero] at hR
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_five, log2357Mat, w,
      mul_zero, zero_add]
    rw [Fin.sum_univ_four] at hR
    linarith
  have huM : IsUnit (log2357Mat n) := (Matrix.isUnit_iff_isUnit_det _).mpr (log2357_mat5_isUnit_det hn)
  have hinj : Function.Injective (Matrix.mulVec (log2357Mat n)) :=
    Matrix.mulVec_injective_iff_isUnit.mpr huM
  have hw0 : w = 0 := hinj (by rw [hmul, Matrix.mulVec_zero])
  rcases hv with ⟨j, hj⟩
  fin_cases j
  · have hj0 : w 1 = 0 := congrFun hw0 1
    dsimp only [w] at hj0; exact hj (by exact_mod_cast hj0)
  · have hj0 : w 2 = 0 := congrFun hw0 2
    dsimp only [w] at hj0; exact hj (by exact_mod_cast hj0)
  · have hj0 : w 3 = 0 := congrFun hw0 3
    dsimp only [w] at hj0; exact hj (by exact_mod_cast hj0)
  · have hj0 : w 4 = 0 := congrFun hw0 4
    dsimp only [w] at hj0; exact hj (by exact_mod_cast hj0)

/-- **Inhomogeneous Non-Vanishing**: for every `n ≥ 1` and every nonzero `v : Fin 5 → ℤ`,
there exists `s : Fin 5` with `v 0 * q_{n, s} + ∑ j : Fin 4, v (j + 1) * P_{n, s, j} ≠ 0`. -/
theorem log2357_exists_nonzero_inhom {n : ℕ} (hn : 1 ≤ n) (v : Fin 5 → ℤ)
    (hv : ∃ i : Fin 5, v i ≠ 0) :
    ∃ s : Fin 5,
      (v 0 : ℚ) * (log2357Q n s : ℚ) +
        ∑ j : Fin 4, (v j.succ : ℚ) * log2357RatPart n s j ≠ 0 := by
  by_contra hall
  have hzero : ∀ s : Fin 5,
      (v 0 : ℚ) * (log2357Q n s : ℚ) +
        ∑ j : Fin 4, (v j.succ : ℚ) * log2357RatPart n s j = 0 := by
    intro s; by_contra hne; exact hall ⟨s, hne⟩
  let w : Fin 5 → ℝ := fun c => (v c : ℝ)
  have hmul : Matrix.mulVec (log2357Mat n) w = 0 := by
    ext s
    have hR := congrArg (Rat.cast (K := ℝ)) (hzero s)
    simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero] at hR
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_five, log2357Mat, w]
    rw [Fin.sum_univ_four] at hR
    have h1 : (Fin.succ (0 : Fin 4) : Fin 5) = 1 := rfl
    have h2 : (Fin.succ (1 : Fin 4) : Fin 5) = 2 := rfl
    have h3 : (Fin.succ (2 : Fin 4) : Fin 5) = 3 := rfl
    have h4 : (Fin.succ (3 : Fin 4) : Fin 5) = 4 := rfl
    rw [h1, h2, h3, h4] at hR
    linarith
  have huM : IsUnit (log2357Mat n) := (Matrix.isUnit_iff_isUnit_det _).mpr (log2357_mat5_isUnit_det hn)
  have hinj : Function.Injective (Matrix.mulVec (log2357Mat n)) :=
    Matrix.mulVec_injective_iff_isUnit.mpr huM
  have hw0 : w = 0 := hinj (by rw [hmul, Matrix.mulVec_zero])
  rcases hv with ⟨i, hi⟩
  have hi0 : w i = 0 := congrFun hw0 i
  dsimp only [w] at hi0
  exact hi (by exact_mod_cast hi0)

end Part1StrictSignNonVanishing

/-!
## Part 2: Exact `2520`-Scale `p`-Adic Clearing, Concavity & 10-Subinterval Peak Bound (`-1.04914`), MVT Lobe Bound, & Saddle Bound (`5.200`)
-/

section Part2ClearingAndBounds

/-- Least common multiple `lcm(1, 2, …, N)` matching `Collatz.SmoothChebyshevLcm.smooth27720_lcm_le_exp`. -/
def log2357Lcm (N : ℕ) : ℕ := (Finset.Icc 1 N).lcm id

private theorem poly_coeff_comp_C_mul_X_Z (p : ℤ[X]) (d : ℤ) (k : ℕ) :
    (p.comp (C d * X)).coeff k = d ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih1, ih2, mul_add]
  | monomial n a =>
    have hmon : (Polynomial.monomial n a).comp (C d * X) = C (a * d ^ n) * X ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    rw [hmon, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hnk : n = k
    · subst hnk; simp [mul_comm]
    · have hkn : k ≠ n := fun h => hnk h.symm
      simp [hkn]

/-- Helper pulling out a constant power from `(C a * p) ^ m`. -/
private theorem poly_C_mul_pow_Z (a : ℤ) (p : ℤ[X]) (m : ℕ) :
    (C a * p) ^ m = C (a ^ m) * p ^ m := by
  rw [mul_pow, ← map_pow]

/-- Exact prime-power scaling of `log2357QBase(d * X)` for `d ∈ {8, 9, 5, 7}`:
`log2357QBase.comp (C d * X) = C (d ^ 227) * H_d` for an integer polynomial `H_d`.
(Valuations: `v_2 = 682 ≥ 681 = 3·227`, `v_3 = 454 = 2·227`, `v_5 = 227`, `v_7 = 227`.) -/
theorem log2357QBase_comp_scale_dvd (d : ℤ) (hd : d = 8 ∨ d = 9 ∨ d = 5 ∨ d = 7) :
    ∃ H : ℤ[X], log2357QBase.comp (C d * X) = C (d ^ 227) * H := by
  have hcomp_base : log2357QBase.comp (C d * X) =
      (C d * X - C 56) ^ 50 * (C d * X - C 60) ^ 142 * (C d * X - C 63) ^ 96 *
      (C d * X - C 70) ^ 81 * (C d * X - C 72) ^ 49 * (C 2 * (C d * X) - C 135) ^ 2 *
      (C d * X - C 57) ^ 2 *
      ((C d * X) ^ 2 - C 124 * (C d * X) + C 3816) ^ 6 *
      ((C d * X) ^ 2 - C 125 * (C d * X) + C 3870) ^ 2 := by
    unfold log2357QBase
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
  rcases hd with rfl | rfl | rfl | rfl
  · -- d = 8 = 2^3: 50*3 + 142*2 + 81*1 + 49*3 + 6*3 + 2*1 = 682 = 681 + 1
    have f1 : C (8 : ℤ) * X - C 56 = C (2 ^ 3) * (X - C 7) := by
      rw [mul_sub, ← map_mul]; norm_num
    have f2 : C (8 : ℤ) * X - C 60 = C (2 ^ 2) * (C 2 * X - C 15) := by
      rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul]; norm_num
    have f4 : C (8 : ℤ) * X - C 70 = C 2 * (C 4 * X - C 35) := by
      rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul]; norm_num
    have f5 : C (8 : ℤ) * X - C 72 = C (2 ^ 3) * (X - C 9) := by
      rw [mul_sub, ← map_mul]; norm_num
    have f8 : (C (8 : ℤ) * X) ^ 2 - C 124 * (C 8 * X) + C 3816 =
        C (2 ^ 3) * (C 8 * X ^ 2 - C 124 * X + C 477) := by
      rw [mul_pow, ← map_pow]; simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]; norm_num
    have f9 : (C (8 : ℤ) * X) ^ 2 - C 125 * (C 8 * X) + C 3870 =
        C 2 * (C 32 * X ^ 2 - C 500 * X + C 1935) := by
      rw [mul_pow, ← map_pow]; simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]; norm_num
    refine ⟨C 2 * ((X - C 7) ^ 50 * (C 2 * X - C 15) ^ 142 * (C 8 * X - C 63) ^ 96 *
      (C 4 * X - C 35) ^ 81 * (X - C 9) ^ 49 * (C 2 * (C 8 * X) - C 135) ^ 2 *
      (C 8 * X - C 57) ^ 2 * (C 8 * X ^ 2 - C 124 * X + C 477) ^ 6 *
      (C 32 * X ^ 2 - C 500 * X + C 1935) ^ 2), ?_⟩
    rw [hcomp_base, f1, f2, f4, f5, f8, f9]
    rw [poly_C_mul_pow_Z, poly_C_mul_pow_Z, poly_C_mul_pow_Z,
        poly_C_mul_pow_Z, poly_C_mul_pow_Z, poly_C_mul_pow_Z]
    have hpow2 : (2 ^ 3 : ℤ) ^ 50 * (2 ^ 2) ^ 142 * 2 ^ 81 * (2 ^ 3) ^ 49 * (2 ^ 3) ^ 6 * 2 ^ 2 =
        8 ^ 227 * 2 := by
      simp only [← pow_mul, ← pow_add]
      rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_succ]
    have hCeq : C ((2 ^ 3 : ℤ) ^ 50) * C ((2 ^ 2) ^ 142) * C (2 ^ 81) *
        C ((2 ^ 3) ^ 49) * C ((2 ^ 3) ^ 6) * C (2 ^ 2) = C (8 ^ 227) * C 2 := by
      simp only [← map_mul, hpow2]
    rw [← mul_assoc (C (8 ^ 227 : ℤ)) (C 2), ← hCeq]
    ac_rfl
  · -- d = 9 = 3^2: 142*1 + 96*2 + 49*2 + 2*2 + 2*1 + 6*2 + 2*2 = 454 = 2*227
    have f2 : C (9 : ℤ) * X - C 60 = C 3 * (C 3 * X - C 20) := by
      rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul]; norm_num
    have f3 : C (9 : ℤ) * X - C 63 = C (3 ^ 2) * (X - C 7) := by
      rw [mul_sub, ← map_mul]; norm_num
    have f5 : C (9 : ℤ) * X - C 72 = C (3 ^ 2) * (X - C 8) := by
      rw [mul_sub, ← map_mul]; norm_num
    have f6 : C 2 * (C (9 : ℤ) * X) - C 135 = C (3 ^ 2) * (C 2 * X - C 15) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul]; norm_num
    have f7 : C (9 : ℤ) * X - C 57 = C 3 * (C 3 * X - C 19) := by
      rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul]; norm_num
    have f8 : (C (9 : ℤ) * X) ^ 2 - C 124 * (C 9 * X) + C 3816 =
        C (3 ^ 2) * (C 9 * X ^ 2 - C 124 * X + C 424) := by
      rw [mul_pow, ← map_pow]; simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]; norm_num
    have f9 : (C (9 : ℤ) * X) ^ 2 - C 125 * (C 9 * X) + C 3870 =
        C (3 ^ 2) * (C 9 * X ^ 2 - C 125 * X + C 430) := by
      rw [mul_pow, ← map_pow]; simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]; norm_num
    refine ⟨(C 9 * X - C 56) ^ 50 * (C 3 * X - C 20) ^ 142 * (X - C 7) ^ 96 *
      (C 9 * X - C 70) ^ 81 * (X - C 8) ^ 49 * (C 2 * X - C 15) ^ 2 *
      (C 3 * X - C 19) ^ 2 * (C 9 * X ^ 2 - C 124 * X + C 424) ^ 6 *
      (C 9 * X ^ 2 - C 125 * X + C 430) ^ 2, ?_⟩
    rw [hcomp_base, f2, f3, f5, f6, f7, f8, f9]
    rw [poly_C_mul_pow_Z, poly_C_mul_pow_Z, poly_C_mul_pow_Z, poly_C_mul_pow_Z,
        poly_C_mul_pow_Z, poly_C_mul_pow_Z, poly_C_mul_pow_Z]
    have hpow3 : (3 : ℤ) ^ 142 * (3 ^ 2) ^ 96 * (3 ^ 2) ^ 49 * (3 ^ 2) ^ 2 * 3 ^ 2 *
        (3 ^ 2) ^ 6 * (3 ^ 2) ^ 2 = 9 ^ 227 := by
      simp only [← pow_mul, ← pow_add]
      rw [show (9 : ℤ) = 3 ^ 2 by norm_num, ← pow_mul]
    have hCeq : C ((3 : ℤ) ^ 142) * C ((3 ^ 2) ^ 96) * C ((3 ^ 2) ^ 49) *
        C ((3 ^ 2) ^ 2) * C (3 ^ 2) * C ((3 ^ 2) ^ 6) * C ((3 ^ 2) ^ 2) = C (9 ^ 227) := by
      simp only [← map_mul, hpow3]
    rw [← hCeq]
    ac_rfl
  · -- d = 5: 142 + 81 + 2 + 2 = 227
    have f2 : C (5 : ℤ) * X - C 60 = C 5 * (X - C 12) := by
      rw [mul_sub, ← map_mul]; norm_num
    have f4 : C (5 : ℤ) * X - C 70 = C 5 * (X - C 14) := by
      rw [mul_sub, ← map_mul]; norm_num
    have f6 : C 2 * (C (5 : ℤ) * X) - C 135 = C 5 * (C 2 * X - C 27) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul]; norm_num
    have f9 : (C (5 : ℤ) * X) ^ 2 - C 125 * (C 5 * X) + C 3870 =
        C 5 * (C 5 * X ^ 2 - C 125 * X + C 774) := by
      rw [mul_pow, ← map_pow]; simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]; norm_num
    refine ⟨(C 5 * X - C 56) ^ 50 * (X - C 12) ^ 142 * (C 5 * X - C 63) ^ 96 *
      (X - C 14) ^ 81 * (C 5 * X - C 72) ^ 49 * (C 2 * X - C 27) ^ 2 *
      (C 5 * X - C 57) ^ 2 * ((C 5 * X) ^ 2 - C 124 * (C 5 * X) + C 3816) ^ 6 *
      (C 5 * X ^ 2 - C 125 * X + C 774) ^ 2, ?_⟩
    rw [hcomp_base, f2, f4, f6, f9]
    rw [poly_C_mul_pow_Z 5 (X - C 12), poly_C_mul_pow_Z 5 (X - C 14),
        poly_C_mul_pow_Z 5 (C 2 * X - C 27),
        poly_C_mul_pow_Z 5 (C 5 * X ^ 2 - C 125 * X + C 774)]
    have hpow5 : (5 : ℤ) ^ 142 * 5 ^ 81 * 5 ^ 2 * 5 ^ 2 = 5 ^ 227 := by
      simp only [← pow_add]
    have hCeq : C ((5 : ℤ) ^ 142) * C (5 ^ 81) * C (5 ^ 2) * C (5 ^ 2) = C (5 ^ 227) := by
      simp only [← map_mul, hpow5]
    rw [← hCeq]
    ac_rfl
  · -- d = 7: 50 + 96 + 81 = 227
    have f1 : C (7 : ℤ) * X - C 56 = C 7 * (X - C 8) := by
      rw [mul_sub, ← map_mul]; norm_num
    have f3 : C (7 : ℤ) * X - C 63 = C 7 * (X - C 9) := by
      rw [mul_sub, ← map_mul]; norm_num
    have f4 : C (7 : ℤ) * X - C 70 = C 7 * (X - C 10) := by
      rw [mul_sub, ← map_mul]; norm_num
    refine ⟨(X - C 8) ^ 50 * (C 7 * X - C 60) ^ 142 * (X - C 9) ^ 96 *
      (X - C 10) ^ 81 * (C 7 * X - C 72) ^ 49 * (C 2 * (C 7 * X) - C 135) ^ 2 *
      (C 7 * X - C 57) ^ 2 * ((C 7 * X) ^ 2 - C 124 * (C 7 * X) + C 3816) ^ 6 *
      ((C 7 * X) ^ 2 - C 125 * (C 7 * X) + C 3870) ^ 2, ?_⟩
    rw [hcomp_base, f1, f3, f4]
    rw [poly_C_mul_pow_Z, poly_C_mul_pow_Z, poly_C_mul_pow_Z]
    have hpow7 : (7 : ℤ) ^ 50 * 7 ^ 96 * 7 ^ 81 = 7 ^ 227 := by
      simp only [← pow_add]
    have hCeq : C ((7 : ℤ) ^ 50) * C (7 ^ 96) * C (7 ^ 81) = C (7 ^ 227) := by
      simp only [← map_mul, hpow7]
    rw [← hCeq]
    ac_rfl

/-- Exact `2520^(227n - k)` divisibility of every low-degree coefficient (`k < 227n`) of `P_{n, s}(w)`. -/
theorem log2357Poly_coeff_2520_pow_dvd (n : ℕ) (s : Fin 5) {k : ℕ} (hk : k < 227 * n) :
    (2520 : ℤ) ^ (227 * n - k) ∣ (log2357Poly n s).coeff k := by
  have hdvd_scale : ∀ d : ℤ, (d = 8 ∨ d = 9 ∨ d = 5 ∨ d = 7) →
      d ^ (227 * n - k) ∣ (log2357Poly n s).coeff k := by
    intro d hd
    have hd_ne : d ≠ 0 := by rcases hd with rfl | rfl | rfl | rfl <;> norm_num
    rcases log2357QBase_comp_scale_dvd d hd with ⟨H, hH⟩
    have hP : (log2357Poly n s).comp (C d * X) =
        C (d ^ (227 * n)) * (((C d * X - C 64) ^ s.val) * H ^ n) := by
      unfold log2357Poly
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp,
          Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, hH,
          poly_C_mul_pow_Z, ← pow_mul]
      ac_rfl
    have hcoeff := congrArg (fun p : ℤ[X] => p.coeff k) hP
    rw [poly_coeff_comp_C_mul_X_Z, Polynomial.coeff_C_mul] at hcoeff
    have hsplit : d ^ (227 * n) = d ^ k * d ^ (227 * n - k) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hk)]
    rw [hsplit, mul_assoc] at hcoeff
    have hcancel : (log2357Poly n s).coeff k =
        d ^ (227 * n - k) * (((C d * X - C 64) ^ s.val * H ^ n).coeff k) :=
      mul_left_cancel₀ (pow_ne_zero k hd_ne) hcoeff
    exact ⟨_, hcancel⟩
  set m : ℕ := 227 * n - k
  have h8 : (8 : ℤ) ^ m ∣ (log2357Poly n s).coeff k := hdvd_scale 8 (Or.inl rfl)
  have h9 : (9 : ℤ) ^ m ∣ (log2357Poly n s).coeff k := hdvd_scale 9 (Or.inr (Or.inl rfl))
  have h5 : (5 : ℤ) ^ m ∣ (log2357Poly n s).coeff k := hdvd_scale 5 (Or.inr (Or.inr (Or.inl rfl)))
  have h7 : (7 : ℤ) ^ m ∣ (log2357Poly n s).coeff k := hdvd_scale 7 (Or.inr (Or.inr (Or.inr rfl)))
  have hcop : ∀ a b : ℕ, Nat.Coprime a b → IsCoprime ((a : ℤ) ^ m) ((b : ℤ) ^ m) := by
    intro a b hab
    exact (Nat.isCoprime_iff_coprime.mpr hab).pow
  have h72 : ((72 : ℤ) ^ m) ∣ (log2357Poly n s).coeff k := by
    rw [show (72 : ℤ) ^ m = 8 ^ m * 9 ^ m by rw [← mul_pow]; norm_num]
    exact (hcop 8 9 (by decide)).mul_dvd h8 h9
  have h360 : ((360 : ℤ) ^ m) ∣ (log2357Poly n s).coeff k := by
    rw [show (360 : ℤ) ^ m = 72 ^ m * 5 ^ m by rw [← mul_pow]; norm_num]
    exact (hcop 72 5 (by decide)).mul_dvd h72 h5
  rw [show (2520 : ℤ) ^ m = 360 ^ m * 7 ^ m by rw [← mul_pow]; norm_num]
  exact (hcop 360 7 (by decide)).mul_dvd h360 h7

/-- Every node `r ∈ {56, 60, 63, 70, 72}` divides `2520`. -/
theorem log2357Node_dvd_2520 (i : Fin 5) : (log2357Node i : ℤ) ∣ 2520 := by
  fin_cases i <;> decide

/-- **Part 2A Main Theorem (`log2357_lcm_mul_ratPart_int`)**:
for EVERY `n ≥ 1`, `s : Fin 5`, `j : Fin 4`, `lcm(1..227n) * P_{n, s, j} ∈ ℤ` with ZERO extra denominators! -/
theorem log2357_lcm_mul_ratPart_int {n : ℕ} (hn : 1 ≤ n) (s : Fin 5) (j : Fin 4) :
    ∃ z : ℤ, ((log2357Lcm (227 * n) : ℕ) : ℚ) * log2357RatPart n s j = (z : ℚ) := by
  unfold log2357RatPart
  rw [Finset.mul_sum]
  suffices hterm : ∀ k ∈ (Finset.range (438 * n + 5)).erase (227 * n),
      ∃ z : ℤ,
        ((log2357Lcm (227 * n) : ℕ) : ℚ) *
          (((log2357Poly n s).coeff k : ℚ) *
            ((log2357Node j.succ : ℚ) ^ ((k : ℤ) - (227 * n : ℤ)) -
              (log2357Node j.castSucc : ℚ) ^ ((k : ℤ) - (227 * n : ℤ))) /
            (((k : ℤ) - (227 * n : ℤ) : ℤ) : ℚ)) = (z : ℚ) by
    choose f hf using hterm
    refine ⟨∑ k ∈ ((Finset.range (438 * n + 5)).erase (227 * n)).attach, f k.1 k.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach (s := (Finset.range (438 * n + 5)).erase (227 * n))]
    refine Finset.sum_congr rfl fun k _ => hf k.1 k.2
  intro k hk
  have hk_ne : k ≠ 227 * n := (Finset.mem_erase.mp hk).1
  have hk_lt : k < 438 * n + 5 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
  -- First show (k - 227n) divides log2357Lcm (227n) in ℤ
  have hdvd_lcm : ((k : ℤ) - (227 * n : ℤ)) ∣ (log2357Lcm (227 * n) : ℤ) := by
    have hnat : Int.natAbs ((k : ℤ) - (227 * n : ℤ)) ∈ Finset.Icc 1 (227 * n) := by
      rw [Finset.mem_Icc]
      omega
    have hdiv_nat : Int.natAbs ((k : ℤ) - (227 * n : ℤ)) ∣ log2357Lcm (227 * n) :=
      Finset.dvd_lcm hnat
    have hdiv_int : ((Int.natAbs ((k : ℤ) - (227 * n : ℤ)) : ℕ) : ℤ) ∣ (log2357Lcm (227 * n) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hdiv_nat
    exact (Int.natAbs_dvd.mp hdiv_int)
  rcases hdvd_lcm with ⟨q_lcm, hq_lcm⟩
  -- Next show for each node r ∈ {56, 60, 63, 70, 72}, coeff k * r^(k - 227n) ∈ ℤ
  have hnode_int : ∀ i : Fin 5, ∃ a : ℤ,
      ((log2357Poly n s).coeff k : ℚ) * (log2357Node i : ℚ) ^ ((k : ℤ) - (227 * n : ℤ)) = (a : ℚ) := by
    intro i
    have hr_pos : (0 : ℚ) < (log2357Node i : ℚ) := by fin_cases i <;> norm_num [log2357Node]
    by_cases hlt : k < 227 * n
    · have h2520 := log2357Poly_coeff_2520_pow_dvd n s hlt
      have hr_dvd : (log2357Node i : ℤ) ^ (227 * n - k) ∣ (log2357Poly n s).coeff k :=
        dvd_trans (pow_dvd_pow_of_dvd (log2357Node_dvd_2520 i) _) h2520
      rcases hr_dvd with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hexp : (k : ℤ) - (227 * n : ℤ) = -((227 * n - k : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast, hc, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      field_simp [ne_of_gt hr_pos]
    · have hge : 227 * n ≤ k := Nat.le_of_not_lt hlt
      refine ⟨(log2357Poly n s).coeff k * (log2357Node i : ℤ) ^ (k - 227 * n), ?_⟩
      have hexp : (k : ℤ) - (227 * n : ℤ) = ((k - 227 * n : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
      push_cast; rfl
  rcases hnode_int j.succ with ⟨a1, ha1⟩
  rcases hnode_int j.castSucc with ⟨a0, ha0⟩
  have hdiff_ne : (((k : ℤ) - (227 * n : ℤ) : ℤ) : ℚ) ≠ 0 := by
    intro h0; apply hk_ne
    have : (k : ℤ) - (227 * n : ℤ) = 0 := by exact_mod_cast h0
    omega
  refine ⟨q_lcm * (a1 - a0), ?_⟩
  have hnum : ((log2357Poly n s).coeff k : ℚ) *
      ((log2357Node j.succ : ℚ) ^ ((k : ℤ) - (227 * n : ℤ)) -
        (log2357Node j.castSucc : ℚ) ^ ((k : ℤ) - (227 * n : ℤ))) = ((a1 - a0 : ℤ) : ℚ) := by
    rw [mul_sub, ha1, ha0]; push_cast; rfl
  rw [hnum]
  have hqlcmQ : ((log2357Lcm (227 * n) : ℕ) : ℚ) =
      (((k : ℤ) - (227 * n : ℤ) : ℤ) : ℚ) * (q_lcm : ℚ) := by
    have := congrArg (Int.cast (R := ℚ)) hq_lcm
    simpa only [Int.cast_natCast, Int.cast_mul] using this
  rw [hqlcmQ, Int.cast_mul]
  field_simp [hdiff_ne]

/-! ### Part 2B: Global Strict Concavity `f''(w) < 0`, 10-Subinterval Peak Certificate, & MVT Lobe Bound -/

/-- Non-vanishing predicate for all 9 factors of `log2357QBaseReal` plus positivity `0 < w`. -/
def log2357FactorsNZ (w : ℝ) : Prop :=
  0 < w ∧ w - 56 ≠ 0 ∧ w - 60 ≠ 0 ∧ w - 63 ≠ 0 ∧ w - 70 ≠ 0 ∧ w - 72 ≠ 0 ∧
  2 * w - 135 ≠ 0 ∧ w - 57 ≠ 0 ∧ w ^ 2 - 124 * w + 3816 ≠ 0 ∧ w ^ 2 - 125 * w + 3870 ≠ 0

/-- Logarithmic peak objective `f(w) = log(|Q_base(w)| / w^227)` away from zeros. -/
noncomputable def log2357LogObj (w : ℝ) : ℝ :=
  50 * Real.log (w - 56) + 142 * Real.log (w - 60) + 96 * Real.log (w - 63) +
  81 * Real.log (w - 70) + 49 * Real.log (w - 72) +
  2 * Real.log (2 * w - 135) + 2 * Real.log (w - 57) +
  6 * Real.log (w ^ 2 - 124 * w + 3816) + 2 * Real.log (w ^ 2 - 125 * w + 3870) -
  227 * Real.log w

/-- First derivative `f'(w)` of `log2357LogObj`. -/
noncomputable def log2357LogObjDeriv (w : ℝ) : ℝ :=
  50 / (w - 56) + 142 / (w - 60) + 96 / (w - 63) + 81 / (w - 70) + 49 / (w - 72) +
  4 / (2 * w - 135) + 2 / (w - 57) +
  6 * (2 * w - 124) / (w ^ 2 - 124 * w + 3816) +
  2 * (2 * w - 125) / (w ^ 2 - 125 * w + 3870) -
  227 / w

/-- Second derivative `f''(w)` of `log2357LogObj`. -/
noncomputable def log2357LogObjDeriv2 (w : ℝ) : ℝ :=
  -(50 / (w - 56) ^ 2) - 142 / (w - 60) ^ 2 - 96 / (w - 63) ^ 2 -
  81 / (w - 70) ^ 2 - 49 / (w - 72) ^ 2 -
  8 / (2 * w - 135) ^ 2 - 2 / (w - 57) ^ 2 +
  6 * (2 * (w ^ 2 - 124 * w + 3816) - (2 * w - 124) ^ 2) / (w ^ 2 - 124 * w + 3816) ^ 2 +
  2 * (2 * (w ^ 2 - 125 * w + 3870) - (2 * w - 125) ^ 2) / (w ^ 2 - 125 * w + 3870) ^ 2 +
  227 / w ^ 2

theorem exp_log2357LogObj {w : ℝ} (hw : log2357FactorsNZ w) :
    Real.exp (log2357LogObj w) = |log2357QBaseReal w| / w ^ 227 := by
  rcases hw with ⟨hw0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hQne : log2357QBaseReal w ≠ 0 := by
    unfold log2357QBaseReal
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3))
      (pow_ne_zero _ h4)) (pow_ne_zero _ h5)) (pow_ne_zero _ h6)) (pow_ne_zero _ h7))
      (pow_ne_zero _ h8)) (pow_ne_zero _ h9)
  have hpos : 0 < |log2357QBaseReal w| / w ^ 227 :=
    div_pos (abs_pos.mpr hQne) (pow_pos hw0 227)
  rw [← Real.exp_log hpos]
  congr 1
  rw [Real.log_div (abs_pos.mpr hQne).ne' (pow_pos hw0 227).ne', Real.log_abs, Real.log_pow]
  unfold log2357QBaseReal log2357LogObj
  have hmul : ∀ {a b : ℝ}, a ≠ 0 → b ≠ 0 → Real.log (a * b) = Real.log a + Real.log b :=
    fun ha hb => Real.log_mul ha hb
  have p1 : (w - 56) ^ 50 ≠ 0 := pow_ne_zero _ h1
  have p2 : (w - 60) ^ 142 ≠ 0 := pow_ne_zero _ h2
  have p3 : (w - 63) ^ 96 ≠ 0 := pow_ne_zero _ h3
  have p4 : (w - 70) ^ 81 ≠ 0 := pow_ne_zero _ h4
  have p5 : (w - 72) ^ 49 ≠ 0 := pow_ne_zero _ h5
  have p6 : (2 * w - 135) ^ 2 ≠ 0 := pow_ne_zero _ h6
  have p7 : (w - 57) ^ 2 ≠ 0 := pow_ne_zero _ h7
  have p8 : (w ^ 2 - 124 * w + 3816) ^ 6 ≠ 0 := pow_ne_zero _ h8
  have p9 : (w ^ 2 - 125 * w + 3870) ^ 2 ≠ 0 := pow_ne_zero _ h9
  have q12 : (w - 56) ^ 50 * (w - 60) ^ 142 ≠ 0 := mul_ne_zero p1 p2
  have q13 : (w - 56) ^ 50 * (w - 60) ^ 142 * (w - 63) ^ 96 ≠ 0 := mul_ne_zero q12 p3
  have q14 : (w - 56) ^ 50 * (w - 60) ^ 142 * (w - 63) ^ 96 * (w - 70) ^ 81 ≠ 0 := mul_ne_zero q13 p4
  have q15 : (w - 56) ^ 50 * (w - 60) ^ 142 * (w - 63) ^ 96 * (w - 70) ^ 81 * (w - 72) ^ 49 ≠ 0 :=
    mul_ne_zero q14 p5
  have q16 : (w - 56) ^ 50 * (w - 60) ^ 142 * (w - 63) ^ 96 * (w - 70) ^ 81 * (w - 72) ^ 49 *
      (2 * w - 135) ^ 2 ≠ 0 := mul_ne_zero q15 p6
  have q17 : (w - 56) ^ 50 * (w - 60) ^ 142 * (w - 63) ^ 96 * (w - 70) ^ 81 * (w - 72) ^ 49 *
      (2 * w - 135) ^ 2 * (w - 57) ^ 2 ≠ 0 := mul_ne_zero q16 p7
  have q18 : (w - 56) ^ 50 * (w - 60) ^ 142 * (w - 63) ^ 96 * (w - 70) ^ 81 * (w - 72) ^ 49 *
      (2 * w - 135) ^ 2 * (w - 57) ^ 2 * (w ^ 2 - 124 * w + 3816) ^ 6 ≠ 0 := mul_ne_zero q17 p8
  rw [hmul q18 p9, hmul q17 p8, hmul q16 p7, hmul q15 p6,
      hmul q14 p5, hmul q13 p4, hmul q12 p3, hmul p1 p2]
  simp only [Real.log_pow]
  norm_num

theorem hasDerivAt_log2357LogObj {w : ℝ} (hw : log2357FactorsNZ w) :
    HasDerivAt log2357LogObj (log2357LogObjDeriv w) w := by
  rcases hw with ⟨hw0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have dlin : ∀ (c a b : ℝ), a * w - b ≠ 0 →
      HasDerivAt (fun x : ℝ => c * Real.log (a * x - b)) (c * a / (a * w - b)) w := by
    intro c a b hne
    have harg : HasDerivAt (fun x : ℝ => a * x - b) a w := by
      simpa using ((hasDerivAt_id w).const_mul a).sub_const b
    have hlog := (harg.log hne).const_mul c
    convert hlog using 1; ring
  have dsub : ∀ (c b : ℝ), w - b ≠ 0 →
      HasDerivAt (fun x : ℝ => c * Real.log (x - b)) (c / (w - b)) w := by
    intro c b hne
    have harg : HasDerivAt (fun x : ℝ => x - b) 1 w := (hasDerivAt_id w).sub_const b
    have hlog := (harg.log hne).const_mul c
    convert hlog using 1; ring
  have dquad : ∀ (c b k : ℝ), w ^ 2 - b * w + k ≠ 0 →
      HasDerivAt (fun x : ℝ => c * Real.log (x ^ 2 - b * x + k))
        (c * (2 * w - b) / (w ^ 2 - b * w + k)) w := by
    intro c b k hne
    have harg : HasDerivAt (fun x : ℝ => x ^ 2 - b * x + k) (2 * w - b) w := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * w) w := by
        simpa using (hasDerivAt_pow 2 w)
      have hbx : HasDerivAt (fun x : ℝ => b * x) b w := by
        simpa using (hasDerivAt_id w).const_mul b
      exact (hsq.sub hbx).add_const k
    have hlog := (harg.log hne).const_mul c
    convert hlog using 1; ring
  have dw : HasDerivAt (fun x : ℝ => 227 * Real.log x) (227 / w) w := by
    have h := (Real.hasDerivAt_log hw0.ne').const_mul (227 : ℝ)
    convert h using 1; ring
  have h6' : HasDerivAt (fun x : ℝ => 2 * Real.log (2 * x - 135)) (4 / (2 * w - 135)) w := by
    convert dlin 2 2 135 h6 using 1; ring
  exact ((((((((dsub 50 56 h1).add (dsub 142 60 h2)).add (dsub 96 63 h3)).add
    (dsub 81 70 h4)).add (dsub 49 72 h5)).add h6').add (dsub 2 57 h7)).add
    (dquad 6 124 3816 h8)).add (dquad 2 125 3870 h9) |>.sub dw

theorem hasDerivAt_log2357LogObjDeriv {w : ℝ} (hw : log2357FactorsNZ w) :
    HasDerivAt log2357LogObjDeriv (log2357LogObjDeriv2 w) w := by
  rcases hw with ⟨hw0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have drecip : ∀ (c b : ℝ), w - b ≠ 0 →
      HasDerivAt (fun x : ℝ => c / (x - b)) (-(c / (w - b) ^ 2)) w := by
    intro c b hne
    have harg : HasDerivAt (fun x : ℝ => x - b) 1 w := (hasDerivAt_id w).sub_const b
    have hd := (hasDerivAt_const w c).div harg hne
    convert hd using 1; ring
  have drecip2 : HasDerivAt (fun x : ℝ => 4 / (2 * x - 135)) (-(8 / (2 * w - 135) ^ 2)) w := by
    have harg : HasDerivAt (fun x : ℝ => 2 * x - 135) 2 w := by
      simpa using ((hasDerivAt_id w).const_mul 2).sub_const 135
    have hd := (hasDerivAt_const w 4).div harg h6
    convert hd using 1; ring
  have drecipw : HasDerivAt (fun x : ℝ => 227 / x) (-(227 / w ^ 2)) w := by
    have hd := (hasDerivAt_inv hw0.ne').const_mul (227 : ℝ)
    convert hd using 1
    · ext x; simp [div_eq_mul_inv]
    · ring
  have dquad : ∀ (c b k : ℝ), w ^ 2 - b * w + k ≠ 0 →
      HasDerivAt (fun x : ℝ => c * (2 * x - b) / (x ^ 2 - b * x + k))
        (c * (2 * (w ^ 2 - b * w + k) - (2 * w - b) ^ 2) / (w ^ 2 - b * w + k) ^ 2) w := by
    intro c b k hne
    have hnum : HasDerivAt (fun x : ℝ => c * (2 * x - b)) (2 * c) w := by
      have h1' : HasDerivAt (fun x : ℝ => 2 * x - b) 2 w := by
        simpa using ((hasDerivAt_id w).const_mul 2).sub_const b
      convert h1'.const_mul c using 1; ring
    have hden : HasDerivAt (fun x : ℝ => x ^ 2 - b * x + k) (2 * w - b) w := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * w) w := by
        simpa using (hasDerivAt_pow 2 w)
      have hbx : HasDerivAt (fun x : ℝ => b * x) b w := by
        simpa using (hasDerivAt_id w).const_mul b
      exact (hsq.sub hbx).add_const k
    have hd := hnum.div hden hne
    convert hd using 1; ring
  have hall := ((((((((drecip 50 56 h1).add (drecip 142 60 h2)).add (drecip 96 63 h3)).add
    (drecip 81 70 h4)).add (drecip 49 72 h5)).add drecip2).add (drecip 2 57 h7)).add
    (dquad 6 124 3816 h8)).add (dquad 2 125 3870 h9) |>.sub drecipw
  convert hall using 1
  · ext x; unfold log2357LogObjDeriv; rfl
  · unfold log2357LogObjDeriv2; ring

/-- **Global Strict Concavity**: `f''(w) < 0` at EVERY zero-free point `w ∈ [56, 72]`. -/
theorem log2357LogObjDeriv2_neg {w : ℝ} (hw1 : 56 ≤ w) (hw2 : w ≤ 72)
    (hnz : log2357FactorsNZ w) : log2357LogObjDeriv2 w < 0 := by
  rcases hnz with ⟨hw0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  unfold log2357LogObjDeriv2
  have t1 : 0 ≤ 50 / (w - 56) ^ 2 := by positivity
  have t3 : 0 ≤ 96 / (w - 63) ^ 2 := by positivity
  have t4 : 0 ≤ 81 / (w - 70) ^ 2 := by positivity
  have t5 : 0 ≤ 49 / (w - 72) ^ 2 := by positivity
  have t6 : 0 ≤ 8 / (2 * w - 135) ^ 2 := by positivity
  have t7 : 0 ≤ 2 / (w - 57) ^ 2 := by positivity
  have t8 : 6 * (2 * (w ^ 2 - 124 * w + 3816) - (2 * w - 124) ^ 2) /
      (w ^ 2 - 124 * w + 3816) ^ 2 ≤ 0 := by
    have hnum : 6 * (2 * (w ^ 2 - 124 * w + 3816) - (2 * w - 124) ^ 2) ≤ 0 := by
      have : 2 * (w ^ 2 - 124 * w + 3816) - (2 * w - 124) ^ 2 = -2 * (w - 62) ^ 2 - 56 := by ring
      nlinarith [sq_nonneg (w - 62)]
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
  have t9 : 2 * (2 * (w ^ 2 - 125 * w + 3870) - (2 * w - 125) ^ 2) /
      (w ^ 2 - 125 * w + 3870) ^ 2 ≤ 0 := by
    have hnum : 2 * (2 * (w ^ 2 - 125 * w + 3870) - (2 * w - 125) ^ 2) ≤ 0 := by
      have : 2 * (w ^ 2 - 125 * w + 3870) - (2 * w - 125) ^ 2 = -2 * (w - 125 / 2) ^ 2 - 145 / 2 := by
        ring
      nlinarith [sq_nonneg (w - 125 / 2)]
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
  -- Single term -142/(w-60)^2 dominates +227/w^2 by >13x on [56, 72]
  have hdom : 227 / w ^ 2 < 142 / (w - 60) ^ 2 := by
    have hd1 : 0 < w ^ 2 := sq_pos_of_pos hw0
    have hd2 : 0 < (w - 60) ^ 2 := sq_pos_of_ne_zero h2
    rw [div_lt_div_iff₀ hd1 hd2]
    have hsq1 : (w - 60) ^ 2 ≤ 144 := by nlinarith
    have hsq2 : 3136 ≤ w ^ 2 := by nlinarith
    nlinarith
  linarith

/-- **Universal Concave Bracket Bound**: if `f'' < 0` on `[min w u, max w v] ⊆ [56, 72]`, `u < v`,
`f'(u) ≥ 0`, and `f'(v) ≤ 0`, then `f(w) ≤ f(u) + f'(u) * (v - u)`. -/
theorem log2357_concave_bracket_bound {w u v : ℝ} (huv : u < v)
    (h56 : ∀ t, min w u ≤ t → t ≤ max w v → 56 ≤ t)
    (h72 : ∀ t, min w u ≤ t → t ≤ max w v → t ≤ 72)
    (hnz : ∀ t, min w u ≤ t → t ≤ max w v → log2357FactorsNZ t)
    (hdu : 0 ≤ log2357LogObjDeriv u) (hdv : log2357LogObjDeriv v ≤ 0) :
    log2357LogObj w ≤ log2357LogObj u + log2357LogObjDeriv u * (v - u) := by
  -- Helper: f' is antitone on [min w u, max w v]
  have hanti : ∀ a b, min w u ≤ a → a ≤ b → b ≤ max w v →
      log2357LogObjDeriv b ≤ log2357LogObjDeriv a := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    have hcont : ContinuousOn log2357LogObjDeriv (Set.Icc a b) := fun t ht =>
      (hasDerivAt_log2357LogObjDeriv (hnz t (le_trans ha ht.1) (le_trans ht.2 hb))).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt log2357LogObjDeriv (log2357LogObjDeriv2 t) t :=
      fun t ht => hasDerivAt_log2357LogObjDeriv (hnz t (le_trans ha ht.1.le) (le_trans ht.2.le hb))
    rcases exists_hasDerivAt_eq_slope log2357LogObjDeriv log2357LogObjDeriv2 hlt hcont hdiff with
      ⟨c, hc, hslope⟩
    have hneg : log2357LogObjDeriv2 c < 0 :=
      log2357LogObjDeriv2_neg (h56 c (le_trans ha hc.1.le) (le_trans hc.2.le hb))
        (h72 c (le_trans ha hc.1.le) (le_trans hc.2.le hb))
        (hnz c (le_trans ha hc.1.le) (le_trans hc.2.le hb))
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hdiff_eq : log2357LogObjDeriv b - log2357LogObjDeriv a = log2357LogObjDeriv2 c * (b - a) := by
      rw [hslope]; field_simp [hba.ne']
    nlinarith
  -- Helper: MVT on log2357LogObj on any [a, b] ⊆ [min w u, max w v]
  have hmvt : ∀ a b, min w u ≤ a → a < b → b ≤ max w v →
      ∃ c ∈ Set.Ioo a b, log2357LogObj b - log2357LogObj a = log2357LogObjDeriv c * (b - a) := by
    intro a b ha hlt hb
    have hcont : ContinuousOn log2357LogObj (Set.Icc a b) := fun t ht =>
      (hasDerivAt_log2357LogObj (hnz t (le_trans ha ht.1) (le_trans ht.2 hb))).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt log2357LogObj (log2357LogObjDeriv t) t :=
      fun t ht => hasDerivAt_log2357LogObj (hnz t (le_trans ha ht.1.le) (le_trans ht.2.le hb))
    rcases exists_hasDerivAt_eq_slope log2357LogObj log2357LogObjDeriv hlt hcont hdiff with
      ⟨c, hc, hslope⟩
    refine ⟨c, hc, ?_⟩
    rw [hslope]; field_simp [(sub_pos.mpr hlt).ne']
  -- First prove f(v) ≤ f(u) + f'(u)*(v - u)
  have hfv : log2357LogObj v ≤ log2357LogObj u + log2357LogObjDeriv u * (v - u) := by
    rcases hmvt u v (min_le_right w u) huv (le_max_right w v) with ⟨c, hc, heq⟩
    have hdc : log2357LogObjDeriv c ≤ log2357LogObjDeriv u :=
      hanti u c (min_le_right w u) hc.1.le (le_trans hc.2.le (le_max_right w v))
    nlinarith [sub_pos.mpr huv]
  -- Now split on w ≤ u, u < w ≤ v, or v < w
  by_cases hwu : w ≤ u
  · rcases eq_or_lt_of_le hwu with rfl | hlt
    · nlinarith
    rcases hmvt w u (min_le_left w u) hlt (le_trans huv.le (le_max_right w v)) with ⟨c, hc, heq⟩
    have hdc : log2357LogObjDeriv u ≤ log2357LogObjDeriv c :=
      hanti c u (le_trans (min_le_left w u) hc.1.le) hc.2.le (le_trans huv.le (le_max_right w v))
    nlinarith [sub_pos.mpr hlt]
  · have huw : u < w := lt_of_not_ge hwu
    by_cases hwv : w ≤ v
    · rcases hmvt u w (min_le_right w u) huw (le_trans hwv (le_max_right w v)) with ⟨c, hc, heq⟩
      have hdc : log2357LogObjDeriv c ≤ log2357LogObjDeriv u :=
        hanti u c (min_le_right w u) hc.1.le (le_trans hc.2.le (le_trans hwv (le_max_right w v)))
      nlinarith
    · have hvw : v < w := lt_of_not_ge hwv
      rcases hmvt v w (le_trans (min_le_right w u) huv.le) hvw (le_max_left w v) with ⟨c, hc, heq⟩
      have hdc : log2357LogObjDeriv c ≤ log2357LogObjDeriv v :=
        hanti v c (le_trans (min_le_right w u) huv.le) hc.1.le (le_trans hc.2.le (le_max_left w v))
      nlinarith

/-- Pure rational `{2, 3, 5, 7}`-smooth number `2^a 3^b 5^c 7^d : ℚ`. -/
def log2357SmoothQ (e : ℤ × ℤ × ℤ × ℤ) : ℚ :=
  (2 : ℚ) ^ e.1 * (3 : ℚ) ^ e.2.1 * (5 : ℚ) ^ e.2.2.1 * (7 : ℚ) ^ e.2.2.2

/-- Pure rational derivative `log2357LogObjDeriv` at a rational point `w : ℚ`. -/
def log2357LogObjDerivQ (w : ℚ) : ℚ :=
  50 / (w - 56) + 142 / (w - 60) + 96 / (w - 63) + 81 / (w - 70) + 49 / (w - 72) +
  4 / (2 * w - 135) + 2 / (w - 57) +
  6 * (2 * w - 124) / (w ^ 2 - 124 * w + 3816) +
  2 * (2 * w - 125) / (w ^ 2 - 125 * w + 3870) -
  227 / w

/-- Signed box upper bound for `k * log p` given `lo < log p < hi`. -/
def log2357SignedBoxQ (k : ℤ) (lo hi : ℚ) : ℚ :=
  if 0 ≤ k then (k : ℚ) * hi else (k : ℚ) * lo

private theorem log2357_signedBox_le (k : ℤ) {lo hi x : ℝ} (hlo : lo < x) (hhi : x < hi) :
    (k : ℝ) * x ≤ if (0 : ℤ) ≤ k then (k : ℝ) * hi else (k : ℝ) * lo := by
  by_cases hk : (0 : ℤ) ≤ k
  · simp only [hk, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left hhi.le (by exact_mod_cast hk)
  · simp only [hk, ↓reduceIte]
    have hneg : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    exact mul_le_mul_of_nonpos_left hlo.le hneg

private theorem log2357_smoothQ_cast (e : ℤ × ℤ × ℤ × ℤ) :
    ((log2357SmoothQ e : ℚ) : ℝ) =
      (2 : ℝ) ^ e.1 * (3 : ℝ) ^ e.2.1 * (5 : ℝ) ^ e.2.2.1 * (7 : ℝ) ^ e.2.2.2 := by
  unfold log2357SmoothQ
  push_cast
  rfl

private theorem log2357_logObjDerivQ_cast (w : ℚ) :
    ((log2357LogObjDerivQ w : ℚ) : ℝ) = log2357LogObjDeriv (w : ℝ) := by
  unfold log2357LogObjDerivQ log2357LogObjDeriv
  push_cast
  rfl

/-- Pure rational upper bound on `log2357LogObj u + log2357LogObjDeriv u * (v - u)` from
10 `{2, 3, 5, 7}`-smooth witnesses `e0..e8` (for `|factor_k(u)|`) and `e9` (for `u`),
using the certified 11-digit `atanh` prime log boxes from Section 1. -/
def log2357SmoothPeakBoundQ (u v : ℚ)
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℤ × ℤ × ℤ × ℤ) : ℚ :=
  let A : ℤ := 50 * e0.1 + 142 * e1.1 + 96 * e2.1 + 81 * e3.1 + 49 * e4.1 +
    2 * e5.1 + 2 * e6.1 + 6 * e7.1 + 2 * e8.1 - 227 * e9.1
  let B : ℤ := 50 * e0.2.1 + 142 * e1.2.1 + 96 * e2.2.1 + 81 * e3.2.1 + 49 * e4.2.1 +
    2 * e5.2.1 + 2 * e6.2.1 + 6 * e7.2.1 + 2 * e8.2.1 - 227 * e9.2.1
  let C : ℤ := 50 * e0.2.2.1 + 142 * e1.2.2.1 + 96 * e2.2.2.1 + 81 * e3.2.2.1 + 49 * e4.2.2.1 +
    2 * e5.2.2.1 + 2 * e6.2.2.1 + 6 * e7.2.2.1 + 2 * e8.2.2.1 - 227 * e9.2.2.1
  let D : ℤ := 50 * e0.2.2.2 + 142 * e1.2.2.2 + 96 * e2.2.2.2 + 81 * e3.2.2.2 + 49 * e4.2.2.2 +
    2 * e5.2.2.2 + 2 * e6.2.2.2 + 6 * e7.2.2.2 + 2 * e8.2.2.2 - 227 * e9.2.2.2
  let rem : ℚ :=
    50 * (|u - 56| / log2357SmoothQ e0 - 1) +
    142 * (|u - 60| / log2357SmoothQ e1 - 1) +
    96 * (|u - 63| / log2357SmoothQ e2 - 1) +
    81 * (|u - 70| / log2357SmoothQ e3 - 1) +
    49 * (|u - 72| / log2357SmoothQ e4 - 1) +
    2 * (|2 * u - 135| / log2357SmoothQ e5 - 1) +
    2 * (|u - 57| / log2357SmoothQ e6 - 1) +
    6 * (|u ^ 2 - 124 * u + 3816| / log2357SmoothQ e7 - 1) +
    2 * (|u ^ 2 - 125 * u + 3870| / log2357SmoothQ e8 - 1) +
    227 * (log2357SmoothQ e9 / u - 1)
  log2357SignedBoxQ A (69314718055 / 10 ^ 11) (69314718056 / 10 ^ 11) +
  log2357SignedBoxQ B (109861228865 / 10 ^ 11) (109861228867 / 10 ^ 11) +
  log2357SignedBoxQ C (160943791241 / 10 ^ 11) (160943791244 / 10 ^ 11) +
  log2357SignedBoxQ D (194591014902 / 10 ^ 11) (194591014906 / 10 ^ 11) +
  rem + log2357LogObjDerivQ u * (v - u)

/-- Soundness of `log2357SmoothPeakBoundQ`: for any rational bracket `(u, v)` where all 9 factors
are nonzero at `u`, `log2357LogObj u + log2357LogObjDeriv u * (v - u) ≤ log2357SmoothPeakBoundQ ...`. -/
theorem log2357_smoothPeakBoundQ_sound (u v : ℚ) (hu : log2357FactorsNZ (u : ℝ))
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℤ × ℤ × ℤ × ℤ) :
    log2357LogObj (u : ℝ) + log2357LogObjDeriv (u : ℝ) * ((v : ℝ) - (u : ℝ)) ≤
      (log2357SmoothPeakBoundQ u v e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℝ) := by
  rcases hu with ⟨hu0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hstep : ∀ (x : ℝ) (e : ℤ × ℤ × ℤ × ℤ), x ≠ 0 →
      Real.log x ≤ (e.1 : ℝ) * Real.log 2 + (e.2.1 : ℝ) * Real.log 3 +
        (e.2.2.1 : ℝ) * Real.log 5 + (e.2.2.2 : ℝ) * Real.log 7 +
        (|x| / (log2357SmoothQ e : ℝ) - 1) := by
    intro x e hx
    rw [← Real.log_abs x, log2357_smoothQ_cast]
    exact log2357_smooth_log_le (abs_pos.mpr hx) e.1 e.2.1 e.2.2.1 e.2.2.2
  have s0 := hstep ((u : ℝ) - 56) e0 h1
  have s1 := hstep ((u : ℝ) - 60) e1 h2
  have s2 := hstep ((u : ℝ) - 63) e2 h3
  have s3 := hstep ((u : ℝ) - 70) e3 h4
  have s4 := hstep ((u : ℝ) - 72) e4 h5
  have s5 := hstep (2 * (u : ℝ) - 135) e5 h6
  have s6 := hstep ((u : ℝ) - 57) e6 h7
  have s7 := hstep ((u : ℝ) ^ 2 - 124 * (u : ℝ) + 3816) e7 h8
  have s8 := hstep ((u : ℝ) ^ 2 - 125 * (u : ℝ) + 3870) e8 h9
  have s9 : (e9.1 : ℝ) * Real.log 2 + (e9.2.1 : ℝ) * Real.log 3 +
      (e9.2.2.1 : ℝ) * Real.log 5 + (e9.2.2.2 : ℝ) * Real.log 7 +
      (1 - (log2357SmoothQ e9 : ℝ) / (u : ℝ)) ≤ Real.log (u : ℝ) := by
    rw [log2357_smoothQ_cast]
    exact log2357_smooth_log_ge hu0 e9.1 e9.2.1 e9.2.2.1 e9.2.2.2
  rcases log2357_prime_log_bounds with ⟨l2lo, l2hi, l3lo, l3hi, l5lo, l5hi, l7lo, l7hi⟩
  set A : ℤ := 50 * e0.1 + 142 * e1.1 + 96 * e2.1 + 81 * e3.1 + 49 * e4.1 +
    2 * e5.1 + 2 * e6.1 + 6 * e7.1 + 2 * e8.1 - 227 * e9.1
  set B : ℤ := 50 * e0.2.1 + 142 * e1.2.1 + 96 * e2.2.1 + 81 * e3.2.1 + 49 * e4.2.1 +
    2 * e5.2.1 + 2 * e6.2.1 + 6 * e7.2.1 + 2 * e8.2.1 - 227 * e9.2.1
  set C : ℤ := 50 * e0.2.2.1 + 142 * e1.2.2.1 + 96 * e2.2.2.1 + 81 * e3.2.2.1 + 49 * e4.2.2.1 +
    2 * e5.2.2.1 + 2 * e6.2.2.1 + 6 * e7.2.2.1 + 2 * e8.2.2.1 - 227 * e9.2.2.1
  set D : ℤ := 50 * e0.2.2.2 + 142 * e1.2.2.2 + 96 * e2.2.2.2 + 81 * e3.2.2.2 + 49 * e4.2.2.2 +
    2 * e5.2.2.2 + 2 * e6.2.2.2 + 6 * e7.2.2.2 + 2 * e8.2.2.2 - 227 * e9.2.2.2
  have hboxA : (A : ℝ) * Real.log 2 ≤
      (log2357SignedBoxQ A (69314718055 / 10 ^ 11) (69314718056 / 10 ^ 11) : ℝ) := by
    unfold log2357SignedBoxQ
    have := log2357_signedBox_le A l2lo l2hi
    by_cases hA : (0 : ℤ) ≤ A <;> simp only [hA, ↓reduceIte] at this ⊢ <;> push_cast at this ⊢ <;> linarith
  have hboxB : (B : ℝ) * Real.log 3 ≤
      (log2357SignedBoxQ B (109861228865 / 10 ^ 11) (109861228867 / 10 ^ 11) : ℝ) := by
    unfold log2357SignedBoxQ
    have := log2357_signedBox_le B l3lo l3hi
    by_cases hB : (0 : ℤ) ≤ B <;> simp only [hB, ↓reduceIte] at this ⊢ <;> push_cast at this ⊢ <;> linarith
  have hboxC : (C : ℝ) * Real.log 5 ≤
      (log2357SignedBoxQ C (160943791241 / 10 ^ 11) (160943791244 / 10 ^ 11) : ℝ) := by
    unfold log2357SignedBoxQ
    have := log2357_signedBox_le C l5lo l5hi
    by_cases hC : (0 : ℤ) ≤ C <;> simp only [hC, ↓reduceIte] at this ⊢ <;> push_cast at this ⊢ <;> linarith
  have hboxD : (D : ℝ) * Real.log 7 ≤
      (log2357SignedBoxQ D (194591014902 / 10 ^ 11) (194591014906 / 10 ^ 11) : ℝ) := by
    unfold log2357SignedBoxQ
    have := log2357_signedBox_le D l7lo l7hi
    by_cases hD : (0 : ℤ) ≤ D <;> simp only [hD, ↓reduceIte] at this ⊢ <;> push_cast at this ⊢ <;> linarith
  have hcomb : log2357LogObj (u : ℝ) ≤
      (A : ℝ) * Real.log 2 + (B : ℝ) * Real.log 3 + (C : ℝ) * Real.log 5 + (D : ℝ) * Real.log 7 +
      (50 * (|(u : ℝ) - 56| / (log2357SmoothQ e0 : ℝ) - 1) +
       142 * (|(u : ℝ) - 60| / (log2357SmoothQ e1 : ℝ) - 1) +
       96 * (|(u : ℝ) - 63| / (log2357SmoothQ e2 : ℝ) - 1) +
       81 * (|(u : ℝ) - 70| / (log2357SmoothQ e3 : ℝ) - 1) +
       49 * (|(u : ℝ) - 72| / (log2357SmoothQ e4 : ℝ) - 1) +
       2 * (|2 * (u : ℝ) - 135| / (log2357SmoothQ e5 : ℝ) - 1) +
       2 * (|(u : ℝ) - 57| / (log2357SmoothQ e6 : ℝ) - 1) +
       6 * (|(u : ℝ) ^ 2 - 124 * (u : ℝ) + 3816| / (log2357SmoothQ e7 : ℝ) - 1) +
       2 * (|(u : ℝ) ^ 2 - 125 * (u : ℝ) + 3870| / (log2357SmoothQ e8 : ℝ) - 1) +
       227 * ((log2357SmoothQ e9 : ℝ) / (u : ℝ) - 1)) := by
    unfold log2357LogObj
    have hA : (A : ℝ) = 50 * e0.1 + 142 * e1.1 + 96 * e2.1 + 81 * e3.1 + 49 * e4.1 +
        2 * e5.1 + 2 * e6.1 + 6 * e7.1 + 2 * e8.1 - 227 * e9.1 := by dsimp only [A]; push_cast; ring
    have hB : (B : ℝ) = 50 * e0.2.1 + 142 * e1.2.1 + 96 * e2.2.1 + 81 * e3.2.1 + 49 * e4.2.1 +
        2 * e5.2.1 + 2 * e6.2.1 + 6 * e7.2.1 + 2 * e8.2.1 - 227 * e9.2.1 := by
      dsimp only [B]; push_cast; ring
    have hC : (C : ℝ) = 50 * e0.2.2.1 + 142 * e1.2.2.1 + 96 * e2.2.2.1 + 81 * e3.2.2.1 +
        49 * e4.2.2.1 + 2 * e5.2.2.1 + 2 * e6.2.2.1 + 6 * e7.2.2.1 + 2 * e8.2.2.1 -
        227 * e9.2.2.1 := by dsimp only [C]; push_cast; ring
    have hD : (D : ℝ) = 50 * e0.2.2.2 + 142 * e1.2.2.2 + 96 * e2.2.2.2 + 81 * e3.2.2.2 +
        49 * e4.2.2.2 + 2 * e5.2.2.2 + 2 * e6.2.2.2 + 6 * e7.2.2.2 + 2 * e8.2.2.2 -
        227 * e9.2.2.2 := by dsimp only [D]; push_cast; ring
    rw [hA, hB, hC, hD]
    linarith
  have hcast : (log2357SmoothPeakBoundQ u v e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℝ) =
      (log2357SignedBoxQ A (69314718055 / 10 ^ 11) (69314718056 / 10 ^ 11) : ℝ) +
      (log2357SignedBoxQ B (109861228865 / 10 ^ 11) (109861228867 / 10 ^ 11) : ℝ) +
      (log2357SignedBoxQ C (160943791241 / 10 ^ 11) (160943791244 / 10 ^ 11) : ℝ) +
      (log2357SignedBoxQ D (194591014902 / 10 ^ 11) (194591014906 / 10 ^ 11) : ℝ) +
      (50 * (|(u : ℝ) - 56| / (log2357SmoothQ e0 : ℝ) - 1) +
       142 * (|(u : ℝ) - 60| / (log2357SmoothQ e1 : ℝ) - 1) +
       96 * (|(u : ℝ) - 63| / (log2357SmoothQ e2 : ℝ) - 1) +
       81 * (|(u : ℝ) - 70| / (log2357SmoothQ e3 : ℝ) - 1) +
       49 * (|(u : ℝ) - 72| / (log2357SmoothQ e4 : ℝ) - 1) +
       2 * (|2 * (u : ℝ) - 135| / (log2357SmoothQ e5 : ℝ) - 1) +
       2 * (|(u : ℝ) - 57| / (log2357SmoothQ e6 : ℝ) - 1) +
       6 * (|(u : ℝ) ^ 2 - 124 * (u : ℝ) + 3816| / (log2357SmoothQ e7 : ℝ) - 1) +
       2 * (|(u : ℝ) ^ 2 - 125 * (u : ℝ) + 3870| / (log2357SmoothQ e8 : ℝ) - 1) +
       227 * ((log2357SmoothQ e9 : ℝ) / (u : ℝ) - 1)) +
      log2357LogObjDeriv (u : ℝ) * ((v : ℝ) - (u : ℝ)) := by
    unfold log2357SmoothPeakBoundQ
    dsimp only
    rw [← log2357_logObjDerivQ_cast u]
    push_cast
    rfl
  rw [hcast]
  linarith

/-- One-shot helper combining `log2357_concave_bracket_bound` and `log2357_smoothPeakBoundQ_sound`. -/
private theorem log2357_subinterval_peak_cert {w : ℝ} {u v : ℚ}
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℤ × ℤ × ℤ × ℤ)
    (huv : u < v)
    (hdu : 0 ≤ log2357LogObjDerivQ u)
    (hdv : log2357LogObjDerivQ v ≤ 0)
    (hbd : log2357SmoothPeakBoundQ u v e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 ≤ -(227 * (104914 / 100000)))
    (h56 : ∀ t, min w (u : ℝ) ≤ t → t ≤ max w (v : ℝ) → 56 ≤ t)
    (h72 : ∀ t, min w (u : ℝ) ≤ t → t ≤ max w (v : ℝ) → t ≤ 72)
    (hnz : ∀ t, min w (u : ℝ) ≤ t → t ≤ max w (v : ℝ) → log2357FactorsNZ t) :
    log2357LogObj w ≤ -(227 * (104914 / 100000 : ℝ)) := by
  have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
  have hduR : 0 ≤ log2357LogObjDeriv (u : ℝ) := by
    rw [← log2357_logObjDerivQ_cast u]; exact_mod_cast hdu
  have hdvR : log2357LogObjDeriv (v : ℝ) ≤ 0 := by
    rw [← log2357_logObjDerivQ_cast v]; exact_mod_cast hdv
  have hu_nz : log2357FactorsNZ (u : ℝ) :=
    hnz (u : ℝ) (min_le_right _ _) (le_trans huvR.le (le_max_right _ _))
  have h1 := log2357_concave_bracket_bound huvR h56 h72 hnz hduR hdvR
  have h2 := log2357_smoothPeakBoundQ_sound u v hu_nz e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  have h3 : (log2357SmoothPeakBoundQ u v e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℝ) ≤
      -(227 * (104914 / 100000 : ℝ)) := by
    simpa only [Rat.cast_neg, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hbd
  linarith

private theorem log2357_peak_sub0 {w : ℝ} (hw1 : 56 < w) (hw2 : w < 57)
    (hq2p : 0 < w ^ 2 - 125 * w + 3870) :
    log2357LogObj w ≤ -(227 * (104914 / 100000 : ℝ)) :=
  log2357_subinterval_peak_cert (u := 56411 / 1000) (v := 14103 / 250)
    (3,2,-2,-1) (-5,2,4,-2) (2,1,-4,3) (4,-1,3,-2) (8,-2,-4,3)
    (-7,4,1,1) (-1,1,-3,2) (4,-2,4,-3) (-1,4,0,-2) (8,-4,3,-1)
    (by norm_num) (by norm_num [log2357LogObjDerivQ]) (by norm_num [log2357LogObjDerivQ])
    (by norm_num [log2357SmoothPeakBoundQ, log2357SmoothQ, log2357SignedBoxQ, log2357LogObjDerivQ])
    (fun t ht1 _ => by push_cast at ht1; rcases min_le_iff.mp ht1 with h | h <;> linarith)
    (fun t _ ht2 => by push_cast at ht2; rcases le_max_iff.mp ht2 with h | h <;> linarith)
    (fun t ht1 ht2 => by
      push_cast at ht1 ht2
      have ht_lo : 56 < t := by rcases min_le_iff.mp ht1 with h | h <;> linarith
      have ht_hi : t < 57 := by rcases le_max_iff.mp ht2 with h | h <;> linarith
      have hq2_t : 0 < t ^ 2 - 125 * t + 3870 := by
        rcases le_max_iff.mp ht2 with h | h <;> nlinarith
      have hq1_t : 0 < t ^ 2 - 124 * t + 3816 := by linarith
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, hq1_t.ne', hq2_t.ne'⟩)

private theorem log2357_peak_sub1 {w : ℝ} (hw1 : 56 < w) (hw2 : w < 57)
    (hq2n : w ^ 2 - 125 * w + 3870 < 0) (hq1p : 0 < w ^ 2 - 124 * w + 3816) :
    log2357LogObj w ≤ -(227 * (104914 / 100000 : ℝ)) :=
  log2357_subinterval_peak_cert (u := 28279 / 500) (v := 56559 / 1000)
    (-5,0,3,-1) (-2,3,2,-2) (6,2,-4,1) (4,1,-2,1) (-3,2,-2,3)
    (-3,0,2,1) (7,-4,-2,1) (-7,4,3,-2) (2,1,-4,2) (-7,4,4,-1)
    (by norm_num) (by norm_num [log2357LogObjDerivQ]) (by norm_num [log2357LogObjDerivQ])
    (by norm_num [log2357SmoothPeakBoundQ, log2357SmoothQ, log2357SignedBoxQ, log2357LogObjDerivQ])
    (fun t ht1 _ => by push_cast at ht1; rcases min_le_iff.mp ht1 with h | h <;> linarith)
    (fun t _ ht2 => by push_cast at ht2; rcases le_max_iff.mp ht2 with h | h <;> linarith)
    (fun t ht1 ht2 => by
      push_cast at ht1 ht2
      have ht_lo : 56 < t := by rcases min_le_iff.mp ht1 with h | h <;> linarith
      have ht_hi : t < 57 := by rcases le_max_iff.mp ht2 with h | h <;> linarith
      have hq1_t : 0 < t ^ 2 - 124 * t + 3816 := by
        rcases le_max_iff.mp ht2 with h | h <;> nlinarith
      have hq2_t : t ^ 2 - 125 * t + 3870 < 0 := by
        rcases min_le_iff.mp ht1 with h | h <;> nlinarith
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, hq1_t.ne', hq2_t.ne⟩)

private theorem log2357_peak_sub2 {w : ℝ} (hw1 : 56 < w) (hw2 : w < 57)
    (hq1n : w ^ 2 - 124 * w + 3816 < 0) :
    log2357LogObj w ≤ -(227 * (104914 / 100000 : ℝ)) :=
  log2357_subinterval_peak_cert (u := 5689 / 100) (v := 56891 / 1000)
    (3,-2,0,0) (7,-1,2,-3) (2,-2,-2,3) (2,2,3,-3) (6,4,0,-3)
    (-4,5,-1,1) (0,3,-1,-2) (3,4,0,-3) (8,-1,-3,1) (-2,-3,3,2)
    (by norm_num) (by norm_num [log2357LogObjDerivQ]) (by norm_num [log2357LogObjDerivQ])
    (by norm_num [log2357SmoothPeakBoundQ, log2357SmoothQ, log2357SignedBoxQ, log2357LogObjDerivQ])
    (fun t ht1 _ => by push_cast at ht1; rcases min_le_iff.mp ht1 with h | h <;> linarith)
    (fun t _ ht2 => by push_cast at ht2; rcases le_max_iff.mp ht2 with h | h <;> linarith)
    (fun t ht1 ht2 => by
      push_cast at ht1 ht2
      have ht_lo : 56 < t := by rcases min_le_iff.mp ht1 with h | h <;> linarith
      have ht_hi : t < 57 := by rcases le_max_iff.mp ht2 with h | h <;> linarith
      have hq1_t : t ^ 2 - 124 * t + 3816 < 0 := by
        rcases min_le_iff.mp ht1 with h | h <;> nlinarith
      have hq2_t : t ^ 2 - 125 * t + 3870 < 0 := by
        rcases min_le_iff.mp ht1 with h | h <;> nlinarith
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, hq1_t.ne, hq2_t.ne⟩)

private theorem log2357_peak_sub3 {w : ℝ} (hw1 : 57 < w) (hw2 : w < 60) :
    log2357LogObj w ≤ -(227 * (104914 / 100000 : ℝ)) :=
  log2357_subinterval_peak_cert (u := 11423 / 200) (v := 14279 / 250)
    (7,-2,-4,2) (2,-5,2,1) (0,1,-2,2) (7,2,-4,1) (-5,5,-2,2)
    (4,-3,1,1) (-8,1,-1,2) (-7,-4,3,3) (8,5,-2,-3) (4,0,2,-1)
    (by norm_num) (by norm_num [log2357LogObjDerivQ]) (by norm_num [log2357LogObjDerivQ])
    (by norm_num [log2357SmoothPeakBoundQ, log2357SmoothQ, log2357SignedBoxQ, log2357LogObjDerivQ])
    (fun t ht1 _ => by push_cast at ht1; rcases min_le_iff.mp ht1 with h | h <;> linarith)
    (fun t _ ht2 => by push_cast at ht2; rcases le_max_iff.mp ht2 with h | h <;> linarith)
    (fun t ht1 ht2 => by
      push_cast at ht1 ht2
      have ht_lo : 57 < t := by rcases min_le_iff.mp ht1 with h | h <;> linarith
      have ht_hi : t < 60 := by rcases le_max_iff.mp ht2 with h | h <;> linarith
      have hq1_t : t ^ 2 - 124 * t + 3816 < 0 := by nlinarith
      have hq2_t : t ^ 2 - 125 * t + 3870 < 0 := by nlinarith
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, hq1_t.ne, hq2_t.ne⟩)

private theorem log2357_peak_sub4 {w : ℝ} (hw1 : 60 < w) (hw2 : w < 63) :
    log2357LogObj w ≤ -(227 * (104914 / 100000 : ℝ)) :=
  log2357_subinterval_peak_cert (u := 12341 / 200) (v := 30853 / 500)
    (-8,-1,4,1) (7,-1,-2,0) (5,-2,3,-3) (6,4,-4,0) (-2,1,-2,3)
    (-5,3,-2,3) (2,1,-3,2) (7,-2,-2,2) (6,-2,1,0) (4,3,0,-1)
    (by norm_num) (by norm_num [log2357LogObjDerivQ]) (by norm_num [log2357LogObjDerivQ])
    (by norm_num [log2357SmoothPeakBoundQ, log2357SmoothQ, log2357SignedBoxQ, log2357LogObjDerivQ])
    (fun t ht1 _ => by push_cast at ht1; rcases min_le_iff.mp ht1 with h | h <;> linarith)
    (fun t _ ht2 => by push_cast at ht2; rcases le_max_iff.mp ht2 with h | h <;> linarith)
    (fun t ht1 ht2 => by
      push_cast at ht1 ht2
      have ht_lo : 60 < t := by rcases min_le_iff.mp ht1 with h | h <;> linarith
      have ht_hi : t < 63 := by rcases le_max_iff.mp ht2 with h | h <;> linarith
      have hq1_t : t ^ 2 - 124 * t + 3816 < 0 := by nlinarith
      have hq2_t : t ^ 2 - 125 * t + 3870 < 0 := by nlinarith
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, hq1_t.ne, hq2_t.ne⟩)

private theorem log2357_peak_sub5 {w : ℝ} (hw1 : 63 < w) (hw2 : 2 * w < 135)
    (hq1n : w ^ 2 - 124 * w + 3816 < 0) :
    log2357LogObj w ≤ -(227 * (104914 / 100000 : ℝ)) :=
  log2357_subinterval_peak_cert (u := 8343 / 125) (v := 13349 / 200)
    (6,1,-3,1) (-2,3,0,0) (-2,1,1,0) (-6,-1,4,0) (-2,1,0,1)
    (0,3,-3,1) (5,-2,-3,3) (1,0,-3,3) (-4,-1,3,1) (-1,5,-4,3)
    (by norm_num) (by norm_num [log2357LogObjDerivQ]) (by norm_num [log2357LogObjDerivQ])
    (by norm_num [log2357SmoothPeakBoundQ, log2357SmoothQ, log2357SignedBoxQ, log2357LogObjDerivQ])
    (fun t ht1 _ => by push_cast at ht1; rcases min_le_iff.mp ht1 with h | h <;> linarith)
    (fun t _ ht2 => by push_cast at ht2; rcases le_max_iff.mp ht2 with h | h <;> linarith)
    (fun t ht1 ht2 => by
      push_cast at ht1 ht2
      have ht_lo : 63 < t := by rcases min_le_iff.mp ht1 with h | h <;> linarith
      have ht_hi : 2 * t < 135 := by rcases le_max_iff.mp ht2 with h | h <;> linarith
      have hq1_t : t ^ 2 - 124 * t + 3816 < 0 := by
        rcases le_max_iff.mp ht2 with h | h <;> nlinarith
      have hq2_t : t ^ 2 - 125 * t + 3870 < 0 := by nlinarith
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, hq1_t.ne, hq2_t.ne⟩)

private theorem log2357_peak_sub6 {w : ℝ} (hw1 : 63 < w) (hw2 : 2 * w < 135)
    (hq1p : 0 < w ^ 2 - 124 * w + 3816) :
    log2357LogObj w ≤ -(227 * (104914 / 100000 : ℝ)) :=
  log2357_subinterval_peak_cert (u := 33723 / 500) (v := 67447 / 1000)
    (-1,-1,-1,3) (-7,-2,2,3) (3,-2,1,0) (-5,-1,1,2) (-6,-1,3,1)
    (-1,3,-3,0) (4,-1,-2,2) (5,-3,-1,1) (1,4,2,-3) (-1,3,1,0)
    (by norm_num) (by norm_num [log2357LogObjDerivQ]) (by norm_num [log2357LogObjDerivQ])
    (by norm_num [log2357SmoothPeakBoundQ, log2357SmoothQ, log2357SignedBoxQ, log2357LogObjDerivQ])
    (fun t ht1 _ => by push_cast at ht1; rcases min_le_iff.mp ht1 with h | h <;> linarith)
    (fun t _ ht2 => by push_cast at ht2; rcases le_max_iff.mp ht2 with h | h <;> linarith)
    (fun t ht1 ht2 => by
      push_cast at ht1 ht2
      have ht_lo : 63 < t := by rcases min_le_iff.mp ht1 with h | h <;> linarith
      have ht_hi : 2 * t < 135 := by rcases le_max_iff.mp ht2 with h | h <;> linarith
      have hq1_t : 0 < t ^ 2 - 124 * t + 3816 := by
        rcases min_le_iff.mp ht1 with h | h <;> nlinarith
      have hq2_t : t ^ 2 - 125 * t + 3870 < 0 := by nlinarith
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, hq1_t.ne', hq2_t.ne⟩)

private theorem log2357_peak_sub7 {w : ℝ} (hw1 : 135 < 2 * w) (hw2 : w < 70)
    (hq2n : w ^ 2 - 125 * w + 3870 < 0) :
    log2357LogObj w ≤ -(227 * (104914 / 100000 : ℝ)) :=
  log2357_subinterval_peak_cert (u := 67907 / 1000) (v := 16977 / 250)
    (-3,5,-3,2) (-8,4,2,0) (-1,0,-1,2) (-7,1,4,-1) (-2,2,4,-3)
    (-8,-1,4,0) (1,-2,0,2) (-7,-5,4,3) (0,0,0,1) (-6,5,3,-1)
    (by norm_num) (by norm_num [log2357LogObjDerivQ]) (by norm_num [log2357LogObjDerivQ])
    (by norm_num [log2357SmoothPeakBoundQ, log2357SmoothQ, log2357SignedBoxQ, log2357LogObjDerivQ])
    (fun t ht1 _ => by push_cast at ht1; rcases min_le_iff.mp ht1 with h | h <;> linarith)
    (fun t _ ht2 => by push_cast at ht2; rcases le_max_iff.mp ht2 with h | h <;> linarith)
    (fun t ht1 ht2 => by
      push_cast at ht1 ht2
      have ht_lo : 135 < 2 * t := by rcases min_le_iff.mp ht1 with h | h <;> linarith
      have ht_hi : t < 70 := by rcases le_max_iff.mp ht2 with h | h <;> linarith
      have hq1_t : 0 < t ^ 2 - 124 * t + 3816 := by nlinarith
      have hq2_t : t ^ 2 - 125 * t + 3870 < 0 := by
        rcases le_max_iff.mp ht2 with h | h <;> nlinarith
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, hq1_t.ne', hq2_t.ne⟩)

private theorem log2357_peak_sub8 {w : ℝ} (hw1 : 135 < 2 * w) (hw2 : w < 70)
    (hq2p : 0 < w ^ 2 - 125 * w + 3870) :
    log2357LogObj w ≤ -(227 * (104914 / 100000 : ℝ)) :=
  log2357_subinterval_peak_cert (u := 68587 / 1000) (v := 17147 / 250)
    (5,3,1,-3) (-3,0,-1,3) (-4,0,4,-1) (0,-5,0,3) (8,-1,-2,0)
    (6,-1,1,-2) (-5,3,-2,3) (7,1,-2,0) (2,0,-1,0) (0,0,-1,3)
    (by norm_num) (by norm_num [log2357LogObjDerivQ]) (by norm_num [log2357LogObjDerivQ])
    (by norm_num [log2357SmoothPeakBoundQ, log2357SmoothQ, log2357SignedBoxQ, log2357LogObjDerivQ])
    (fun t ht1 _ => by push_cast at ht1; rcases min_le_iff.mp ht1 with h | h <;> linarith)
    (fun t _ ht2 => by push_cast at ht2; rcases le_max_iff.mp ht2 with h | h <;> linarith)
    (fun t ht1 ht2 => by
      push_cast at ht1 ht2
      have ht_lo : 135 < 2 * t := by rcases min_le_iff.mp ht1 with h | h <;> linarith
      have ht_hi : t < 70 := by rcases le_max_iff.mp ht2 with h | h <;> linarith
      have hq1_t : 0 < t ^ 2 - 124 * t + 3816 := by nlinarith
      have hq2_t : 0 < t ^ 2 - 125 * t + 3870 := by
        rcases min_le_iff.mp ht1 with h | h <;> nlinarith
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, hq1_t.ne', hq2_t.ne'⟩)

private theorem log2357_peak_sub9 {w : ℝ} (hw1 : 70 < w) (hw2 : w < 72) :
    log2357LogObj w ≤ -(227 * (104914 / 100000 : ℝ)) :=
  log2357_subinterval_peak_cert (u := 35709 / 500) (v := 71419 / 1000)
    (2,3,0,-1) (4,0,1,-1) (1,1,-1,1) (-5,-3,2,2) (3,0,2,-3)
    (7,1,0,-2) (2,-5,3,1) (-2,5,0,0) (2,-4,3,1) (2,0,3,-1)
    (by norm_num) (by norm_num [log2357LogObjDerivQ]) (by norm_num [log2357LogObjDerivQ])
    (by norm_num [log2357SmoothPeakBoundQ, log2357SmoothQ, log2357SignedBoxQ, log2357LogObjDerivQ])
    (fun t ht1 _ => by push_cast at ht1; rcases min_le_iff.mp ht1 with h | h <;> linarith)
    (fun t _ ht2 => by push_cast at ht2; rcases le_max_iff.mp ht2 with h | h <;> linarith)
    (fun t ht1 ht2 => by
      push_cast at ht1 ht2
      have ht_lo : 70 < t := by rcases min_le_iff.mp ht1 with h | h <;> linarith
      have ht_hi : t < 72 := by rcases le_max_iff.mp ht2 with h | h <;> linarith
      have hq1_t : 0 < t ^ 2 - 124 * t + 3816 := by nlinarith
      have hq2_t : 0 < t ^ 2 - 125 * t + 3870 := by nlinarith
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, hq1_t.ne', hq2_t.ne'⟩)

/-- **Part 2B Main Theorem (`log2357_QBase_peak_bound`)**:
for ALL `w ∈ [56, 72]`, `|Q_base(w)| / w^227 ≤ exp(-227 * 1.04914)`. -/
theorem log2357_QBase_peak_bound {w : ℝ} (hw1 : 56 ≤ w) (hw2 : w ≤ 72) :
    |log2357QBaseReal w| / w ^ 227 ≤ Real.exp (-(227 * (104914 / 100000 : ℝ))) := by
  by_cases hnz_w : log2357FactorsNZ w
  · rw [← exp_log2357LogObj hnz_w]
    refine Real.exp_le_exp.mpr ?_
    rcases hnz_w with ⟨hw0, h56, h60, h63, h70, h72, h675, h57, hq1, hq2⟩
    have hw_gt56 : 56 < w := lt_of_le_of_ne hw1 (fun h => h56 (by linarith))
    have hw_lt72 : w < 72 := lt_of_le_of_ne hw2 (fun h => h72 (by linarith))
    by_cases hlt57 : w < 57
    · by_cases hq2p : 0 < w ^ 2 - 125 * w + 3870
      · exact log2357_peak_sub0 hw_gt56 hlt57 hq2p
      · have hq2n : w ^ 2 - 125 * w + 3870 < 0 := lt_of_le_of_ne (le_of_not_gt hq2p) hq2
        by_cases hq1p : 0 < w ^ 2 - 124 * w + 3816
        · exact log2357_peak_sub1 hw_gt56 hlt57 hq2n hq1p
        · exact log2357_peak_sub2 hw_gt56 hlt57 (lt_of_le_of_ne (le_of_not_gt hq1p) hq1)
    · have hw_gt57 : 57 < w := lt_of_le_of_ne (le_of_not_gt hlt57) (fun h => h57 (by linarith))
      by_cases hlt60 : w < 60
      · exact log2357_peak_sub3 hw_gt57 hlt60
      · have hw_gt60 : 60 < w := lt_of_le_of_ne (le_of_not_gt hlt60) (fun h => h60 (by linarith))
        by_cases hlt63 : w < 63
        · exact log2357_peak_sub4 hw_gt60 hlt63
        · have hw_gt63 : 63 < w := lt_of_le_of_ne (le_of_not_gt hlt63) (fun h => h63 (by linarith))
          by_cases hlt675 : 2 * w < 135
          · by_cases hq1n : w ^ 2 - 124 * w + 3816 < 0
            · exact log2357_peak_sub5 hw_gt63 hlt675 hq1n
            · exact log2357_peak_sub6 hw_gt63 hlt675 (lt_of_le_of_ne (le_of_not_gt hq1n) hq1.symm)
          · have hw_gt675 : 135 < 2 * w := lt_of_le_of_ne (le_of_not_gt hlt675) (fun h => h675 (by linarith))
            by_cases hlt70 : w < 70
            · by_cases hq2n : w ^ 2 - 125 * w + 3870 < 0
              · exact log2357_peak_sub7 hw_gt675 hlt70 hq2n
              · exact log2357_peak_sub8 hw_gt675 hlt70 (lt_of_le_of_ne (le_of_not_gt hq2n) hq2.symm)
            · exact log2357_peak_sub9 (lt_of_le_of_ne (le_of_not_gt hlt70) (fun h => h70 (by linarith))) hw_lt72
  · -- At any zero of Q_base, |Q_base(w)| / w^227 = 0 ≤ exp(...)
    have hzero : log2357QBaseReal w = 0 := by
      unfold log2357FactorsNZ at hnz_w
      unfold log2357QBaseReal
      have hw0 : 0 < w := by linarith
      by_cases h1 : w - 56 = 0; · simp [h1]
      by_cases h2 : w - 60 = 0; · simp [h2]
      by_cases h3 : w - 63 = 0; · simp [h3]
      by_cases h4 : w - 70 = 0; · simp [h4]
      by_cases h5 : w - 72 = 0; · simp [h5]
      by_cases h6 : 2 * w - 135 = 0; · simp [h6]
      by_cases h7 : w - 57 = 0; · simp [h7]
      by_cases h8 : w ^ 2 - 124 * w + 3816 = 0; · simp [h8]
      by_cases h9 : w ^ 2 - 125 * w + 3870 = 0; · simp [h9]
      exact absurd ⟨hw0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ hnz_w
    rw [hzero, abs_zero, zero_div]
    exact (Real.exp_pos _).le

/-- **Part 2B Lobe Integral Bound (`log2357_lobeInt_abs_le`)**:
for ALL `n : ℕ`, `s : Fin 5`, `j : Fin 4`,
`|I_{n, s, j}| ≤ 460 * exp(-227 * 1.04914 * n)`. -/
theorem log2357_lobeInt_abs_le (n : ℕ) (s : Fin 5) (j : Fin 4) :
    |log2357LobeInt n s j| ≤ 460 * Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ)) := by
  set a : ℝ := (log2357Node j.castSucc : ℝ)
  set b : ℝ := (log2357Node j.succ : ℝ)
  have hab : a < b := by fin_cases j <;> norm_num [a, b, log2357Node]
  have ha56 : 56 ≤ a := by fin_cases j <;> norm_num [a, log2357Node]
  have hb72 : b ≤ 72 := by fin_cases j <;> norm_num [b, log2357Node]
  have hrat : (b - a) / a ≤ 1 / 9 := by fin_cases j <;> norm_num [a, b, log2357Node]
  have hcont : ContinuousOn (log2357Antideriv n s) (Set.Icc a b) := fun w hw =>
    (hasDerivAt_log2357Antideriv n s (by linarith [hw.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ w ∈ Set.Ioo a b,
      HasDerivAt (log2357Antideriv n s)
        ((w - 64) ^ s.val * log2357QBaseReal w ^ n / w ^ (227 * n + 1)) w :=
    fun w hw => hasDerivAt_log2357Antideriv n s (by linarith [hw.1])
  rcases exists_hasDerivAt_eq_slope (log2357Antideriv n s)
      (fun w => (w - 64) ^ s.val * log2357QBaseReal w ^ n / w ^ (227 * n + 1))
      hab hcont hdiff with ⟨c, hc, hslope⟩
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hc_pos : 0 < c := by linarith [hc.1]
  have hIeq : log2357LobeInt n s j =
      ((c - 64) ^ s.val * log2357QBaseReal c ^ n / c ^ (227 * n + 1)) * (b - a) := by
    unfold log2357LobeInt
    change log2357Antideriv n s b - log2357Antideriv n s a = _
    rw [hslope]; field_simp [hba_pos.ne']
  rw [hIeq, abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_pow, abs_of_pos hc_pos,
      abs_of_pos hba_pos]
  have hsplit_pow : c ^ (227 * n + 1) = (c ^ 227) ^ n * c := by
    rw [pow_succ, ← pow_mul]
  rw [hsplit_pow]
  have hrew : |c - 64| ^ s.val * |log2357QBaseReal c| ^ n / ((c ^ 227) ^ n * c) * (b - a) =
      (|c - 64| ^ s.val * ((b - a) / c)) * (|log2357QBaseReal c| / c ^ 227) ^ n := by
    rw [div_pow]
    field_simp [(pow_pos hc_pos 227).ne', hc_pos.ne']
  rw [hrew]
  have hc8 : |c - 64| ≤ 8 := by
    rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
  have hs_le : |c - 64| ^ s.val ≤ (8 : ℝ) ^ 4 := by
    have h1 : |c - 64| ^ s.val ≤ (8 : ℝ) ^ s.val := pow_le_pow_left₀ (abs_nonneg _) hc8 s.val
    have h2 : (8 : ℝ) ^ s.val ≤ (8 : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ s.isLt)
    linarith
  have hba_c : (b - a) / c ≤ 1 / 9 := by
    have h1 : (b - a) / c ≤ (b - a) / a :=
      div_le_div_of_nonneg_left hba_pos.le (by linarith) hc.1.le
    linarith
  have hpref : |c - 64| ^ s.val * ((b - a) / c) ≤ 460 := by
    have h1 : |c - 64| ^ s.val * ((b - a) / c) ≤ (8 : ℝ) ^ 4 * (1 / 9) :=
      mul_le_mul hs_le hba_c (div_nonneg hba_pos.le hc_pos.le) (by positivity)
    linarith
  have hpeak : (|log2357QBaseReal c| / c ^ 227) ^ n ≤
      Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ)) := by
    have hbase := log2357_QBase_peak_bound (w := c) (by linarith [hc.1]) (by linarith [hc.2])
    have hpn := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (pow_nonneg hc_pos.le 227)) hbase n
    rw [← Real.exp_nat_mul] at hpn
    simpa only [mul_comm (n : ℝ)] using hpn
  exact mul_le_mul hpref hpeak (pow_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg hc_pos.le 227)) n)
    (by norm_num)

/-! ### Part 2C: Nonnegative-Coefficient Saddle Bound at `t = 68` (`≤ 132^4 * exp(227 * 5.20 * n)`) -/

/-- Exact rational saddle bound at `t = 68` on `log(Q_base(-68) / 68^227)`. -/
def log2357SmoothSaddleBoundQ
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℤ × ℤ × ℤ × ℤ) : ℚ :=
  let A : ℤ := 50 * e0.1 + 142 * e1.1 + 96 * e2.1 + 81 * e3.1 + 49 * e4.1 +
    2 * e5.1 + 2 * e6.1 + 6 * e7.1 + 2 * e8.1 - 227 * e9.1
  let B : ℤ := 50 * e0.2.1 + 142 * e1.2.1 + 96 * e2.2.1 + 81 * e3.2.1 + 49 * e4.2.1 +
    2 * e5.2.1 + 2 * e6.2.1 + 6 * e7.2.1 + 2 * e8.2.1 - 227 * e9.2.1
  let C : ℤ := 50 * e0.2.2.1 + 142 * e1.2.2.1 + 96 * e2.2.2.1 + 81 * e3.2.2.1 + 49 * e4.2.2.1 +
    2 * e5.2.2.1 + 2 * e6.2.2.1 + 6 * e7.2.2.1 + 2 * e8.2.2.1 - 227 * e9.2.2.1
  let D : ℤ := 50 * e0.2.2.2 + 142 * e1.2.2.2 + 96 * e2.2.2.2 + 81 * e3.2.2.2 + 49 * e4.2.2.2 +
    2 * e5.2.2.2 + 2 * e6.2.2.2 + 6 * e7.2.2.2 + 2 * e8.2.2.2 - 227 * e9.2.2.2
  let rem : ℚ :=
    50 * (124 / log2357SmoothQ e0 - 1) +
    142 * (128 / log2357SmoothQ e1 - 1) +
    96 * (131 / log2357SmoothQ e2 - 1) +
    81 * (138 / log2357SmoothQ e3 - 1) +
    49 * (140 / log2357SmoothQ e4 - 1) +
    2 * (271 / log2357SmoothQ e5 - 1) +
    2 * (125 / log2357SmoothQ e6 - 1) +
    6 * (16872 / log2357SmoothQ e7 - 1) +
    2 * (16994 / log2357SmoothQ e8 - 1) +
    227 * (log2357SmoothQ e9 / 68 - 1)
  log2357SignedBoxQ A (69314718055 / 10 ^ 11) (69314718056 / 10 ^ 11) +
  log2357SignedBoxQ B (109861228865 / 10 ^ 11) (109861228867 / 10 ^ 11) +
  log2357SignedBoxQ C (160943791241 / 10 ^ 11) (160943791244 / 10 ^ 11) +
  log2357SignedBoxQ D (194591014902 / 10 ^ 11) (194591014906 / 10 ^ 11) + rem

/-- Saddle evaluation bound at `t = 68`: `log2357QBaseReal (-68) / 68^227 ≤ exp(227 * 5.20)`. -/
theorem log2357_saddle_at_68 :
    log2357QBaseReal (-68) / (68 : ℝ) ^ 227 ≤ Real.exp (227 * (520 / 100 : ℝ)) := by
  have hev : log2357QBaseReal (-68) =
      (124 : ℝ) ^ 50 * 128 ^ 142 * 131 ^ 96 * 138 ^ 81 * 140 ^ 49 *
      271 ^ 2 * 125 ^ 2 * 16872 ^ 6 * 16994 ^ 2 := by
    unfold log2357QBaseReal
    have heven : ∀ (a : ℝ) (k : ℕ), (-a) ^ (2 * k) = a ^ (2 * k) := fun a k => by
      rw [pow_mul, neg_sq, ← pow_mul]
    have hodd : ∀ (a : ℝ) (k : ℕ), (-a) ^ (2 * k + 1) = -(a ^ (2 * k + 1)) := fun a k => by
      rw [pow_succ, heven]; ring
    have e1 : (-68 - 56 : ℝ) ^ 50 = (124 : ℝ) ^ 50 := by
      rw [show (-68 - 56 : ℝ) = -(124 : ℝ) by norm_num]; exact heven 124 25
    have e2 : (-68 - 60 : ℝ) ^ 142 = (128 : ℝ) ^ 142 := by
      rw [show (-68 - 60 : ℝ) = -(128 : ℝ) by norm_num]; exact heven 128 71
    have e3 : (-68 - 63 : ℝ) ^ 96 = (131 : ℝ) ^ 96 := by
      rw [show (-68 - 63 : ℝ) = -(131 : ℝ) by norm_num]; exact heven 131 48
    have e4 : (-68 - 70 : ℝ) ^ 81 = -(138 : ℝ) ^ 81 := by
      rw [show (-68 - 70 : ℝ) = -(138 : ℝ) by norm_num]; exact hodd 138 40
    have e5 : (-68 - 72 : ℝ) ^ 49 = -(140 : ℝ) ^ 49 := by
      rw [show (-68 - 72 : ℝ) = -(140 : ℝ) by norm_num]; exact hodd 140 24
    have e6 : (2 * (-68 : ℝ) - 135) ^ 2 = (271 : ℝ) ^ 2 := by norm_num
    have e7 : (-68 - 57 : ℝ) ^ 2 = (125 : ℝ) ^ 2 := by norm_num
    have e8 : ((-68 : ℝ) ^ 2 - 124 * (-68) + 3816) ^ 6 = (16872 : ℝ) ^ 6 := by
      rw [show ((-68 : ℝ) ^ 2 - 124 * (-68) + 3816) = 16872 by norm_num]
    have e9 : ((-68 : ℝ) ^ 2 - 125 * (-68) + 3870) ^ 2 = (16994 : ℝ) ^ 2 := by
      rw [show ((-68 : ℝ) ^ 2 - 125 * (-68) + 3870) = 16994 by norm_num]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
    simp only [mul_neg, neg_mul, neg_neg]
  rw [hev]
  have hpos : 0 < ((124 : ℝ) ^ 50 * 128 ^ 142 * 131 ^ 96 * 138 ^ 81 * 140 ^ 49 *
      271 ^ 2 * 125 ^ 2 * 16872 ^ 6 * 16994 ^ 2) / (68 : ℝ) ^ 227 := by positivity
  rw [← Real.exp_log hpos]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_div (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  -- Apply smooth log linearizations with the verified 10-tuple witness
  let e0 : ℤ × ℤ × ℤ × ℤ := (0, 5, 2, -2)
  let e1 : ℤ × ℤ × ℤ × ℤ := (7, 0, 0, 0)
  let e2 : ℤ × ℤ × ℤ × ℤ := (3, 2, 4, -3)
  let e3 : ℤ × ℤ × ℤ × ℤ := (-4, 2, 1, 2)
  let e4 : ℤ × ℤ × ℤ × ℤ := (2, 0, 1, 1)
  let e5 : ℤ × ℤ × ℤ × ℤ := (6, -4, 0, 3)
  let e6 : ℤ × ℤ × ℤ × ℤ := (0, 0, 3, 0)
  let e7 : ℤ × ℤ × ℤ × ℤ := (0, 3, 4, 0)
  let e8 : ℤ × ℤ × ℤ × ℤ := (1, 5, 1, 1)
  let e9 : ℤ × ℤ × ℤ × ℤ := (4, -1, 4, -2)
  have hstep : ∀ (x : ℝ) (e : ℤ × ℤ × ℤ × ℤ), 0 < x →
      Real.log x ≤ (e.1 : ℝ) * Real.log 2 + (e.2.1 : ℝ) * Real.log 3 +
        (e.2.2.1 : ℝ) * Real.log 5 + (e.2.2.2 : ℝ) * Real.log 7 +
        (x / (log2357SmoothQ e : ℝ) - 1) := by
    intro x e hx; rw [log2357_smoothQ_cast]
    exact log2357_smooth_log_le hx e.1 e.2.1 e.2.2.1 e.2.2.2
  have s0 := hstep 124 e0 (by norm_num)
  have s1 := hstep 128 e1 (by norm_num)
  have s2 := hstep 131 e2 (by norm_num)
  have s3 := hstep 138 e3 (by norm_num)
  have s4 := hstep 140 e4 (by norm_num)
  have s5 := hstep 271 e5 (by norm_num)
  have s6 := hstep 125 e6 (by norm_num)
  have s7 := hstep 16872 e7 (by norm_num)
  have s8 := hstep 16994 e8 (by norm_num)
  have s9 : (e9.1 : ℝ) * Real.log 2 + (e9.2.1 : ℝ) * Real.log 3 +
      (e9.2.2.1 : ℝ) * Real.log 5 + (e9.2.2.2 : ℝ) * Real.log 7 +
      (1 - (log2357SmoothQ e9 : ℝ) / 68) ≤ Real.log 68 := by
    rw [log2357_smoothQ_cast]
    exact log2357_smooth_log_ge (by norm_num) e9.1 e9.2.1 e9.2.2.1 e9.2.2.2
  rcases log2357_prime_log_bounds with ⟨l2lo, l2hi, l3lo, l3hi, l5lo, l5hi, l7lo, l7hi⟩
  have hQbd : log2357SmoothSaddleBoundQ e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 ≤ 227 * (520 / 100) := by
    norm_num [log2357SmoothSaddleBoundQ, log2357SmoothQ, log2357SignedBoxQ,
      e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  have hRbd : (log2357SmoothSaddleBoundQ e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℝ) ≤
      227 * (520 / 100 : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hQbd
  -- Substitute exact rational values of log2357SmoothQ e0..e9 and the signed boxes
  have hcast : (log2357SmoothSaddleBoundQ e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℝ) =
      (log2357SignedBoxQ
        (50 * e0.1 + 142 * e1.1 + 96 * e2.1 + 81 * e3.1 + 49 * e4.1 +
          2 * e5.1 + 2 * e6.1 + 6 * e7.1 + 2 * e8.1 - 227 * e9.1)
        (69314718055 / 10 ^ 11) (69314718056 / 10 ^ 11) : ℝ) +
      (log2357SignedBoxQ
        (50 * e0.2.1 + 142 * e1.2.1 + 96 * e2.2.1 + 81 * e3.2.1 + 49 * e4.2.1 +
          2 * e5.2.1 + 2 * e6.2.1 + 6 * e7.2.1 + 2 * e8.2.1 - 227 * e9.2.1)
        (109861228865 / 10 ^ 11) (109861228867 / 10 ^ 11) : ℝ) +
      (log2357SignedBoxQ
        (50 * e0.2.2.1 + 142 * e1.2.2.1 + 96 * e2.2.2.1 + 81 * e3.2.2.1 + 49 * e4.2.2.1 +
          2 * e5.2.2.1 + 2 * e6.2.2.1 + 6 * e7.2.2.1 + 2 * e8.2.2.1 - 227 * e9.2.2.1)
        (160943791241 / 10 ^ 11) (160943791244 / 10 ^ 11) : ℝ) +
      (log2357SignedBoxQ
        (50 * e0.2.2.2 + 142 * e1.2.2.2 + 96 * e2.2.2.2 + 81 * e3.2.2.2 + 49 * e4.2.2.2 +
          2 * e5.2.2.2 + 2 * e6.2.2.2 + 6 * e7.2.2.2 + 2 * e8.2.2.2 - 227 * e9.2.2.2)
        (194591014902 / 10 ^ 11) (194591014906 / 10 ^ 11) : ℝ) +
      (50 * (124 / (log2357SmoothQ e0 : ℝ) - 1) +
       142 * (128 / (log2357SmoothQ e1 : ℝ) - 1) +
       96 * (131 / (log2357SmoothQ e2 : ℝ) - 1) +
       81 * (138 / (log2357SmoothQ e3 : ℝ) - 1) +
       49 * (140 / (log2357SmoothQ e4 : ℝ) - 1) +
       2 * (271 / (log2357SmoothQ e5 : ℝ) - 1) +
       2 * (125 / (log2357SmoothQ e6 : ℝ) - 1) +
       6 * (16872 / (log2357SmoothQ e7 : ℝ) - 1) +
       2 * (16994 / (log2357SmoothQ e8 : ℝ) - 1) +
       227 * ((log2357SmoothQ e9 : ℝ) / 68 - 1)) := by
    unfold log2357SmoothSaddleBoundQ; dsimp only; push_cast; rfl
  norm_num [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, log2357SignedBoxQ] at hcast s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
  push_cast at l2lo l2hi l3lo l3hi l5lo l5hi l7lo l7hi hcast ⊢
  linarith

/-- Helper: product of two `ℤ[X]` polynomials with nonnegative coefficients has nonnegative coefficients. -/
private theorem poly_mul_nonneg_coeffs_Z {p q : ℤ[X]}
    (hp : ∀ k, 0 ≤ p.coeff k) (hq : ∀ k, 0 ≤ q.coeff k) (k : ℕ) :
    0 ≤ (p * q).coeff k := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

private theorem poly_pow_nonneg_coeffs_Z {p : ℤ[X]} (hp : ∀ k, 0 ≤ p.coeff k) (m : ℕ) :
    ∀ k, 0 ≤ (p ^ m).coeff k := by
  induction m with
  | zero =>
    intro k; rw [pow_zero, Polynomial.coeff_one]
    by_cases hk : k = 0 <;> simp [hk]
  | succ m ih =>
    intro k; rw [pow_succ]; exact poly_mul_nonneg_coeffs_Z ih hp k

/-- **Part 2C Main Theorem (`log2357_Q_abs_le`)**:
for ALL `n : ℕ`, `s : Fin 5`,
`|q_{n, s}| ≤ 132^4 * exp(227 * 5.20 * n)`. -/
theorem log2357_Q_abs_le (n : ℕ) (s : Fin 5) :
    |(log2357Q n s : ℝ)| ≤ (132 : ℝ) ^ 4 * Real.exp (227 * (520 / 100 : ℝ) * (n : ℝ)) := by
  -- Ppos := (X + 64)^s * (Q_base(-X))^n has ALL nonnegative coefficients!
  let Ppos : ℤ[X] := (X + C 64) ^ s.val * (log2357QBase.comp (-X)) ^ n
  have hQneg_deg : (log2357QBase.comp (-X)).natDegree ≤ 438 := by
    have h1 := Polynomial.natDegree_comp_le (p := log2357QBase) (q := (-X : ℤ[X]))
    have hnx : (-X : ℤ[X]).natDegree ≤ 1 := by simp
    have hqb := log2357QBase_natDegree_le
    nlinarith
  have hQbase_nn : ∀ k, 0 ≤ (log2357QBase.comp (-X)).coeff k := by
    intro k
    by_cases hk : k ≤ 438
    · have hposR : 0 < ((log2357QBase.map (Int.castRingHom ℝ)).comp (-X)).coeff k :=
        log2357QBase_comp_neg_pos_coeffs.2 k hk
      have hmap : ((log2357QBase.map (Int.castRingHom ℝ)).comp (-X)).coeff k =
          ((log2357QBase.comp (-X)).coeff k : ℝ) := by
        rw [show (-X : ℝ[X]) = (-X : ℤ[X]).map (Int.castRingHom ℝ) by simp,
            ← Polynomial.map_comp, Polynomial.coeff_map]
        rfl
      rw [hmap] at hposR
      exact le_of_lt (by exact_mod_cast hposR)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hX64_nn : ∀ k, 0 ≤ (X + C (64 : ℤ)).coeff k := by
    intro k
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    by_cases h1 : 1 = k <;> by_cases h0 : k = 0 <;> simp [h1, h0]
  have hPpos_nn : ∀ k, 0 ≤ Ppos.coeff k :=
    poly_mul_nonneg_coeffs_Z (poly_pow_nonneg_coeffs_Z hX64_nn s.val)
      (poly_pow_nonneg_coeffs_Z hQbase_nn n)
  -- |(log2357Poly n s).coeff k| = Ppos.coeff k
  have hcomp_eq : (log2357Poly n s).comp (-X) = C ((-1 : ℤ) ^ s.val) * Ppos := by
    unfold log2357Poly
    dsimp only [Ppos]
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hsub : (-X - C (64 : ℤ)) = C (-1 : ℤ) * (X + C 64) := by simp; ring
    rw [hsub, poly_C_mul_pow_Z, mul_assoc]
  have habs_Q : |(log2357Q n s : ℝ)| = (Ppos.coeff (227 * n) : ℝ) := by
    have hZ := congrArg (fun p : ℤ[X] => p.coeff (227 * n)) hcomp_eq
    have hlhs : ((log2357Poly n s).comp (-X)).coeff (227 * n) =
        (-1 : ℤ) ^ (227 * n) * (log2357Poly n s).coeff (227 * n) := by
      have := poly_coeff_comp_C_mul_X_Z (log2357Poly n s) (-1) (227 * n)
      simpa only [show C (-1 : ℤ) * X = -X by simp] using this
    rw [hlhs, Polynomial.coeff_C_mul] at hZ
    have hR := congrArg (fun z : ℤ => |(z : ℝ)|) hZ
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul] at hR
    unfold log2357Q
    rw [hR, abs_of_nonneg (by exact_mod_cast hPpos_nn (227 * n))]
  -- Evaluate Ppos at 68: Ppos.coeff(227n) * 68^(227n) ≤ Ppos.eval 68
  have hPpos_deg : Ppos.natDegree ≤ 438 * n + 4 := by
    dsimp only [Ppos]
    have h1 : ((X + C (64 : ℤ)) ^ s.val).natDegree ≤ s.val := by
      have h0 : (X + C (64 : ℤ)).natDegree ≤ 1 :=
        le_trans (natDegree_add_le _ _) (max_le (by simp) (by simp))
      have := le_trans natDegree_pow_le (Nat.mul_le_mul_left s.val h0)
      omega
    have h2 : ((log2357QBase.comp (-X)) ^ n).natDegree ≤ 438 * n := by
      have := le_trans natDegree_pow_le (Nat.mul_le_mul_left n hQneg_deg)
      omega
    have := le_trans natDegree_mul_le (Nat.add_le_add h1 h2)
    have hs := s.isLt
    omega
  have heval_sum : (Ppos.map (Int.castRingHom ℝ)).eval 68 =
      ∑ k ∈ Finset.range (438 * n + 5), (Ppos.coeff k : ℝ) * (68 : ℝ) ^ k := by
    have hdeg : (Ppos.map (Int.castRingHom ℝ)).natDegree < 438 * n + 5 :=
      lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_of_le hPpos_deg)
    rw [Polynomial.eval_eq_sum_range' hdeg]
    refine Finset.sum_congr rfl fun k _ => by simp
  have hterm_le : (Ppos.coeff (227 * n) : ℝ) * (68 : ℝ) ^ (227 * n) ≤
      (Ppos.map (Int.castRingHom ℝ)).eval 68 := by
    rw [heval_sum]
    have hmem : 227 * n ∈ Finset.range (438 * n + 5) := Finset.mem_range.mpr (by omega)
    exact Finset.single_le_sum (f := fun k => (Ppos.coeff k : ℝ) * (68 : ℝ) ^ k)
      (fun k _ => mul_nonneg (by exact_mod_cast hPpos_nn k) (by positivity)) hmem
  have heval_prod : (Ppos.map (Int.castRingHom ℝ)).eval 68 =
      (132 : ℝ) ^ s.val * log2357QBaseReal (-68) ^ n := by
    dsimp only [Ppos]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_add,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hQb : ((log2357QBase.comp (-X)).map (Int.castRingHom ℝ)).eval 68 = log2357QBaseReal (-68) := by
      rw [Polynomial.map_comp, Polynomial.eval_comp]
      simp only [Polynomial.map_neg, Polynomial.map_X, Polynomial.eval_neg, Polynomial.eval_X,
        log2357QBase_eval_real]
    rw [hQb]
    simp only [Int.coe_castRingHom, Int.cast_ofNat]
    norm_num
  rw [heval_prod] at hterm_le
  have h68_pos : (0 : ℝ) < (68 : ℝ) ^ (227 * n) := by positivity
  rw [habs_Q]
  have hdiv : (Ppos.coeff (227 * n) : ℝ) ≤
      (132 : ℝ) ^ s.val * (log2357QBaseReal (-68) / (68 : ℝ) ^ 227) ^ n := by
    have hrew : (132 : ℝ) ^ s.val * (log2357QBaseReal (-68) / (68 : ℝ) ^ 227) ^ n =
        ((132 : ℝ) ^ s.val * log2357QBaseReal (-68) ^ n) / (68 : ℝ) ^ (227 * n) := by
      rw [div_pow, ← pow_mul, mul_div_assoc]
    rw [hrew, le_div_iff₀ h68_pos]
    exact hterm_le
  have h132 : (132 : ℝ) ^ s.val ≤ (132 : ℝ) ^ 4 :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ s.isLt)
  have hQ68_nn : 0 ≤ log2357QBaseReal (-68) / (68 : ℝ) ^ 227 := by
    have hQb_ev : log2357QBaseReal (-68) =
        ∑ k ∈ Finset.range 439, ((log2357QBase.comp (-X)).coeff k : ℝ) * (68 : ℝ) ^ k := by
      have hdeg : ((log2357QBase.comp (-X)).map (Int.castRingHom ℝ)).natDegree < 439 :=
        lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_of_le hQneg_deg)
      have h1 := Polynomial.eval_eq_sum_range' (x := (68 : ℝ)) hdeg
      have hlhs : ((log2357QBase.comp (-X)).map (Int.castRingHom ℝ)).eval 68 =
          log2357QBaseReal (-68) := by
        rw [Polynomial.map_comp, Polynomial.eval_comp]
        simp only [Polynomial.map_neg, Polynomial.map_X, Polynomial.eval_neg, Polynomial.eval_X,
          log2357QBase_eval_real]
      rw [hlhs] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hQb_ev]
    exact div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast hQbase_nn k) (by positivity))
      (by positivity)
  have hpow_sad : (log2357QBaseReal (-68) / (68 : ℝ) ^ 227) ^ n ≤
      Real.exp (227 * (520 / 100 : ℝ) * (n : ℝ)) := by
    have h1 := pow_le_pow_left₀ hQ68_nn log2357_saddle_at_68 n
    rw [← Real.exp_nat_mul] at h1
    simpa only [mul_comm (n : ℝ)] using h1
  calc (Ppos.coeff (227 * n) : ℝ)
      ≤ (132 : ℝ) ^ s.val * (log2357QBaseReal (-68) / (68 : ℝ) ^ 227) ^ n := hdiv
    _ ≤ (132 : ℝ) ^ 4 * Real.exp (227 * (520 / 100 : ℝ) * (n : ℝ)) :=
        mul_le_mul h132 hpow_sad (pow_nonneg hQ68_nn n) (by positivity)

end Part2ClearingAndBounds

/-!
## Part 3: Unconditional ZERO-PNT Effective Linear Form in `log 2` & `log 7`, Explicit Cutoff `K_max = 56000`, & `ℚ`-Linear Independence of `{1, log 2, log 3, log 5, log 7}`
-/

section Part3EffectiveLinearForm

/-- `log2357Lcm N` is strictly positive for every `N : ℕ`. -/
theorem log2357Lcm_pos (N : ℕ) : 0 < log2357Lcm N := by
  unfold log2357Lcm
  apply Nat.pos_of_ne_zero
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨x, hx, hx0⟩
  rw [Finset.mem_Icc] at hx
  dsimp only [id] at hx0
  omega

/-- Direct zero-PNT exponential upper bound on `lcm(1..227n)` from committed
`Collatz.SmoothChebyshevLcm.smooth27720_lcm_le_exp` (`c = 1.046 < 1.04914`). -/
theorem log2357Lcm_le_exp {n : ℕ} (hn : 1 ≤ n) :
    (log2357Lcm (227 * n) : ℝ) ≤ Real.exp (227 * (1046 / 1000 : ℝ) * (n : ℝ)) := by
  have h := smooth27720_lcm_le_exp (227 * n) (by omega)
  unfold log2357Lcm
  convert h using 2
  push_cast
  ring

/-- Helper: integer clearing of any `ℤ`-linear combination of `log2357RatPart n s j` by `log2357Lcm (227 * n)`. -/
private theorem log2357_lcm_mul_sum_ratPart_int {n : ℕ} (hn : 1 ≤ n) (s : Fin 5) (v : Fin 4 → ℤ) :
    ∃ z : ℤ,
      ((log2357Lcm (227 * n) : ℕ) : ℚ) * (∑ j : Fin 4, (v j : ℚ) * log2357RatPart n s j) = (z : ℚ) := by
  have hterm : ∀ j : Fin 4, ∃ zj : ℤ,
      ((log2357Lcm (227 * n) : ℕ) : ℚ) * ((v j : ℚ) * log2357RatPart n s j) = (zj : ℚ) := by
    intro j
    rcases log2357_lcm_mul_ratPart_int hn s j with ⟨a, ha⟩
    refine ⟨v j * a, ?_⟩
    rw [Int.cast_mul, ← ha]; ring
  choose f hf using hterm
  refine ⟨∑ j : Fin 4, f j, ?_⟩
  rw [Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => hf j

/-- **Part 3A Main Theorem (`log2357_effective_linear_form_log2_log7`)**:
Completely unconditional, ZERO-PNT effective lower bound on `|S log 2 - k log 7|`:
for EVERY `k ≥ 1` and EVERY `S : ℕ`,
`exp(-16100) * k^(-1990) ≤ |S * log 2 - k * log 7|`. -/
theorem log2357_effective_linear_form_log2_log7 {k : ℕ} (hk : 1 ≤ k) (S : ℕ) :
    Real.exp (-16100) * (k : ℝ) ^ (-(1990 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7| := by
  set Λ : ℝ := (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  -- Case 1: |Λ| ≥ 1/100 is trivial since exp(-16100) < 1/100 and k^(-1990) ≤ 1
  by_cases hbig : (1 : ℝ) / 100 ≤ |Λ|
  · have hexp_lt : Real.exp (-16100 : ℝ) ≤ 1 / 100 := by
      rw [Real.exp_neg, inv_eq_one_div]
      have h1 : (100 : ℝ) ≤ Real.exp 16100 := by
        have := Real.add_one_le_exp (16100 : ℝ)
        linarith
      exact one_div_le_one_div_of_le (by norm_num) h1
    have hk_pow_le : (k : ℝ) ^ (-(1990 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hk_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hk_ge1 (by norm_num))
    calc Real.exp (-16100) * (k : ℝ) ^ (-(1990 : ℝ))
        ≤ (1 / 100) * 1 := mul_le_mul hexp_lt hk_pow_le (by positivity) (by norm_num)
      _ ≤ |Λ| := by linarith
  -- Case 2: |Λ| < 1/100 ⇒ tight SL_4(ℤ) coefficient bound ∑ |v_j| ≤ (165/100) * k for ALL k ≥ 1!
  have hsmall : |Λ| < (1 : ℝ) / 100 := lt_of_not_ge hbig
  rcases log2357_prime_log_bounds with ⟨l2lo, l2hi, l3lo, l3hi, _, _, l7lo, l7hi⟩
  push_cast at l2lo l2hi l3lo l3hi l7lo l7hi
  have hΛ_bounds := abs_lt.mp hsmall
  have hS_lo : (279 / 100 : ℝ) * (k : ℝ) < (S : ℝ) := by
    dsimp only [Λ] at hΛ_bounds
    nlinarith
  have hS_hi : (S : ℝ) < (2825 / 1000 : ℝ) * (k : ℝ) := by
    dsimp only [Λ] at hΛ_bounds
    nlinarith
  -- Transform S log 2 - k log 7 into the SL_4(ℤ) lobe-log basis
  let v : Fin 4 → ℤ := fun j =>
    match j with
    | ⟨0, _⟩ => (S : ℤ) - 3 * (k : ℤ)
    | ⟨1, _⟩ => 3 * (S : ℤ) - 9 * (k : ℤ)
    | ⟨2, _⟩ => 4 * (S : ℤ) - 11 * (k : ℤ)
    | ⟨3, _⟩ => 2 * (S : ℤ) - 5 * (k : ℤ)
  have hv_ne : ∃ j : Fin 4, v j ≠ 0 := by
    by_contra hall
    have h0 : v 0 = 0 := by by_contra hne; exact hall ⟨0, hne⟩
    have h2 : v 2 = 0 := by by_contra hne; exact hall ⟨2, hne⟩
    dsimp only [v] at h0 h2
    omega
  have hv_sum : ∑ j : Fin 4, |(v j : ℝ)| ≤ (165 / 100 : ℝ) * (k : ℝ) := by
    rw [Fin.sum_univ_four]
    dsimp only [v]
    push_cast
    have hv0 : (S : ℝ) - 3 * (k : ℝ) ≤ 0 := by linarith
    have hv1 : 3 * (S : ℝ) - 9 * (k : ℝ) ≤ 0 := by linarith
    have hv2 : 0 ≤ 4 * (S : ℝ) - 11 * (k : ℝ) := by linarith
    have hv3 : 0 ≤ 2 * (S : ℝ) - 5 * (k : ℝ) := by linarith
    rw [abs_of_nonpos hv0, abs_of_nonpos hv1, abs_of_nonneg hv2, abs_of_nonneg hv3]
    linarith
  have hΛ_basis : Λ = ∑ j : Fin 4, (v j : ℝ) *
      Real.log ((log2357Node j.succ : ℝ) / (log2357Node j.castSucc : ℝ)) := by
    rcases log2357_sl4_basis_identities with ⟨h2, _, _, h7⟩
    rw [Fin.sum_univ_four]
    dsimp only [v, Λ]
    norm_num [log2357Node] at h2 h7 ⊢
    rw [h2, h7]
    ring
  -- Choose integer parameter n := ⌊log(1518 * k) / α⌋ + 1 where α = 71278 / 100000
  set α : ℝ := 227 * ((104914 / 100000 : ℝ) - (1046 / 1000 : ℝ))
  set β : ℝ := 227 * ((520 / 100 : ℝ) + (1046 / 1000 : ℝ))
  have hα_pos : 0 < α := by dsimp only [α]; norm_num
  have h1518_gt1 : (1 : ℝ) < 1518 * (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (1518 * (k : ℝ)) := Real.log_pos h1518_gt1
  set n : ℕ := Nat.floor (Real.log (1518 * (k : ℝ)) / α) + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hn_gt : Real.log (1518 * (k : ℝ)) / α < (n : ℝ) := by
    dsimp only [n]; push_cast; exact Nat.lt_floor_add_one _
  have hn_le : (n : ℝ) ≤ Real.log (1518 * (k : ℝ)) / α + 1 := by
    dsimp only [n]; push_cast
    linarith [Nat.floor_le (div_nonneg hlog_pos.le hα_pos.le)]
  -- By Part 1 non-vanishing, pick s : Fin 5 with ∑ v_j P_{n, s, j} ≠ 0
  rcases log2357_exists_nonzero_hom hn1 v hv_ne with ⟨s, hs_ne⟩
  rcases log2357_lcm_mul_sum_ratPart_int hn1 s v with ⟨z, hz⟩
  have hL_pos : (0 : ℝ) < (log2357Lcm (227 * n) : ℝ) := Nat.cast_pos.mpr (log2357Lcm_pos _)
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, Int.cast_zero] at hz
    have hL_ne : ((log2357Lcm (227 * n) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (log2357Lcm_pos _).ne'
    exact hs_ne ((mul_eq_zero.mp hz).resolve_left hL_ne)
  have hz_ge1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
    exact_mod_cast h1
  -- Rewrite z = L * (∑ v_j I_{n, s, j} - q_{n, s} * Λ)
  have hz_real : (z : ℝ) =
      (log2357Lcm (227 * n) : ℝ) *
        ((∑ j : Fin 4, (v j : ℝ) * log2357LobeInt n s j) - (log2357Q n s : ℝ) * Λ) := by
    have hR := congrArg (Rat.cast (K := ℝ)) hz
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, Rat.cast_intCast] at hR
    rw [← hR]
    congr 1
    rw [hΛ_basis, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [log2357LobeInt_eq n s j]
    ring
  -- Triangle inequality: 1 ≤ L * |∑ v_j I_{n, s, j}| + L * |q_{n, s}| * |Λ|
  have htri : (1 : ℝ) ≤
      (log2357Lcm (227 * n) : ℝ) * |∑ j : Fin 4, (v j : ℝ) * log2357LobeInt n s j| +
      (log2357Lcm (227 * n) : ℝ) * |(log2357Q n s : ℝ)| * |Λ| := by
    have h1 : |(z : ℝ)| = (log2357Lcm (227 * n) : ℝ) *
        |(∑ j : Fin 4, (v j : ℝ) * log2357LobeInt n s j) - (log2357Q n s : ℝ) * Λ| := by
      rw [hz_real, abs_mul, abs_of_pos hL_pos]
    have h2 := abs_sub (∑ j : Fin 4, (v j : ℝ) * log2357LobeInt n s j) ((log2357Q n s : ℝ) * Λ)
    rw [abs_mul] at h2
    nlinarith
  -- Bound the first (integral) term strictly below 1/2!
  have hI_sum : |∑ j : Fin 4, (v j : ℝ) * log2357LobeInt n s j| ≤
      ((165 / 100 : ℝ) * (k : ℝ)) * (460 * Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ))) := by
    calc |∑ j : Fin 4, (v j : ℝ) * log2357LobeInt n s j|
        ≤ ∑ j : Fin 4, |(v j : ℝ) * log2357LobeInt n s j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 4, |(v j : ℝ)| *
            (460 * Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (log2357_lobeInt_abs_le n s j) (abs_nonneg _)
      _ = (∑ j : Fin 4, |(v j : ℝ)|) *
            (460 * Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ))) := by
          rw [← Finset.sum_mul]
      _ ≤ ((165 / 100 : ℝ) * (k : ℝ)) *
            (460 * Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hv_sum (by positivity)
  have hterm1 : (log2357Lcm (227 * n) : ℝ) * |∑ j : Fin 4, (v j : ℝ) * log2357LobeInt n s j| < 1 / 2 := by
    have hprod : (log2357Lcm (227 * n) : ℝ) * |∑ j : Fin 4, (v j : ℝ) * log2357LobeInt n s j| ≤
        Real.exp (227 * (1046 / 1000 : ℝ) * (n : ℝ)) *
          (((165 / 100 : ℝ) * (k : ℝ)) *
            (460 * Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ)))) :=
      mul_le_mul (log2357Lcm_le_exp hn1) hI_sum (abs_nonneg _) (Real.exp_pos _).le
    have hcomb : Real.exp (227 * (1046 / 1000 : ℝ) * (n : ℝ)) *
        (((165 / 100 : ℝ) * (k : ℝ)) *
          (460 * Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ)))) =
        (759 * (k : ℝ)) * Real.exp (-(α * (n : ℝ))) := by
      have hexp_mul : Real.exp (227 * (1046 / 1000 : ℝ) * (n : ℝ)) *
          Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ)) = Real.exp (-(α * (n : ℝ))) := by
        rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
      calc Real.exp (227 * (1046 / 1000 : ℝ) * (n : ℝ)) *
            (((165 / 100 : ℝ) * (k : ℝ)) *
              (460 * Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ))))
          = ((165 / 100 : ℝ) * 460 * (k : ℝ)) *
            (Real.exp (227 * (1046 / 1000 : ℝ) * (n : ℝ)) *
              Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ))) := by ring
        _ = (759 * (k : ℝ)) * Real.exp (-(α * (n : ℝ))) := by rw [hexp_mul]; ring
    have hαn : Real.log (1518 * (k : ℝ)) < α * (n : ℝ) := by
      have := (div_lt_iff₀ hα_pos).mp hn_gt
      linarith
    have hexp_lt : Real.exp (-(α * (n : ℝ))) < 1 / (1518 * (k : ℝ)) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by positivity)
        (by rw [← Real.exp_log (show 0 < 1518 * (k : ℝ) by positivity)]; exact Real.exp_lt_exp.mpr hαn)
    have hfin : (759 * (k : ℝ)) * Real.exp (-(α * (n : ℝ))) < 1 / 2 := by
      calc (759 * (k : ℝ)) * Real.exp (-(α * (n : ℝ)))
          < (759 * (k : ℝ)) * (1 / (1518 * (k : ℝ))) :=
            mul_lt_mul_of_pos_left hexp_lt (by positivity)
        _ = 1 / 2 := by field_simp [hk_pos.ne']; norm_num
    linarith
  -- Therefore 1/2 < L * |q_{n, s}| * |Λ| ≤ 132^4 * exp(β * n) * |Λ|
  have hterm2 : (1 : ℝ) / 2 < (log2357Lcm (227 * n) : ℝ) * |(log2357Q n s : ℝ)| * |Λ| := by linarith
  have hLQ_le : (log2357Lcm (227 * n) : ℝ) * |(log2357Q n s : ℝ)| ≤
      (132 : ℝ) ^ 4 * Real.exp (β * (n : ℝ)) := by
    calc (log2357Lcm (227 * n) : ℝ) * |(log2357Q n s : ℝ)|
        ≤ Real.exp (227 * (1046 / 1000 : ℝ) * (n : ℝ)) *
            ((132 : ℝ) ^ 4 * Real.exp (227 * (520 / 100 : ℝ) * (n : ℝ))) :=
          mul_le_mul (log2357Lcm_le_exp hn1) (log2357_Q_abs_le n s) (abs_nonneg _) (Real.exp_pos _).le
      _ = (132 : ℝ) ^ 4 * Real.exp (β * (n : ℝ)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp only [β]; ring
  have hdenom_le : 2 * ((132 : ℝ) ^ 4 * Real.exp (β * (n : ℝ))) ≤
      Real.exp 16100 * (k : ℝ) ^ (1990 : ℝ) := by
    have h2_132 : 2 * (132 : ℝ) ^ 4 ≤ Real.exp 21 := by
      have h1 : 2 * (132 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
      have h2 : (2 : ℝ) ^ (30 : ℕ) ≤ Real.exp 21 := by
        rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ (30 : ℕ) by positivity)]
        refine Real.exp_le_exp.mpr ?_
        rw [Real.log_pow]; push_cast; linarith
      linarith
    have hlog1518 : Real.log 1518 ≤ (7337 / 1000 : ℝ) := by
      have h1 : Real.log (1518 : ℝ) ≤ Real.log ((2 : ℝ) ^ (9 : ℕ) * 3) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h1
      push_cast at h1; linarith
    have hβ_α : β / α ≤ 1990 := by dsimp only [α, β]; norm_num
    have hβn : β * (n : ℝ) ≤ β + 1990 * (Real.log 1518 + Real.log (k : ℝ)) := by
      have h1 : β * (n : ℝ) ≤ β * (Real.log (1518 * (k : ℝ)) / α + 1) :=
        mul_le_mul_of_nonneg_left hn_le (by dsimp only [β]; norm_num)
      have h2 : β * (Real.log (1518 * (k : ℝ)) / α) = (β / α) * Real.log (1518 * (k : ℝ)) := by ring
      have h3 : (β / α) * Real.log (1518 * (k : ℝ)) ≤ 1990 * Real.log (1518 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hβ_α hlog_pos.le
      rw [mul_add, mul_one, h2] at h1
      rw [Real.log_mul (by norm_num) hk_pos.ne'] at h1 h3
      calc β * (n : ℝ)
          ≤ β / α * (Real.log 1518 + Real.log (k : ℝ)) + β := h1
        _ ≤ 1990 * (Real.log 1518 + Real.log (k : ℝ)) + β := add_le_add h3 le_rfl
        _ = β + 1990 * (Real.log 1518 + Real.log (k : ℝ)) := add_comm _ _
    have hexp_sum : 21 + β + 1990 * Real.log 1518 ≤ 16100 := by
      dsimp only [β]; linarith
    have hkrpow : Real.exp (1990 * Real.log (k : ℝ)) = (k : ℝ) ^ (1990 : ℝ) := by
      rw [Real.rpow_def_of_pos hk_pos, mul_comm]
    calc 2 * ((132 : ℝ) ^ 4 * Real.exp (β * (n : ℝ)))
        = (2 * (132 : ℝ) ^ 4) * Real.exp (β * (n : ℝ)) := by ring
      _ ≤ Real.exp 21 * Real.exp (β + 1990 * (Real.log 1518 + Real.log (k : ℝ))) :=
          mul_le_mul h2_132 (Real.exp_le_exp.mpr hβn) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (21 + β + 1990 * Real.log 1518) * Real.exp (1990 * Real.log (k : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 16100 * (k : ℝ) ^ (1990 : ℝ) := by
          rw [hkrpow]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_sum) (by positivity)
  have h1_lt : 1 < (Real.exp 16100 * (k : ℝ) ^ (1990 : ℝ)) * |Λ| := by
    have hmul1 : 1 < (2 * ((132 : ℝ) ^ 4 * Real.exp (β * (n : ℝ)))) * |Λ| := by
      have : (log2357Lcm (227 * n) : ℝ) * |(log2357Q n s : ℝ)| * |Λ| ≤
          ((132 : ℝ) ^ 4 * Real.exp (β * (n : ℝ))) * |Λ| :=
        mul_le_mul_of_nonneg_right hLQ_le (abs_nonneg _)
      linarith
    have hmul2 : (2 * ((132 : ℝ) ^ 4 * Real.exp (β * (n : ℝ)))) * |Λ| ≤
        (Real.exp 16100 * (k : ℝ) ^ (1990 : ℝ)) * |Λ| :=
      mul_le_mul_of_nonneg_right hdenom_le (abs_nonneg _)
    linarith
  have hpos_den : 0 < Real.exp 16100 * (k : ℝ) ^ (1990 : ℝ) := by positivity
  have hinv : (Real.exp 16100 * (k : ℝ) ^ (1990 : ℝ))⁻¹ =
      Real.exp (-16100) * (k : ℝ) ^ (-(1990 : ℝ)) := by
    rw [mul_inv, Real.exp_neg, Real.rpow_neg hk_pos.le]
  rw [← hinv, inv_eq_one_div, div_le_iff₀ hpos_den]
  linarith

/-- **Part 3B Explicit Diophantine Cutoff (`log2357_cutoff_56000`)**:
for EVERY `k ≥ 56000` and EVERY `S : ℕ`,
`2^(1 - k) < |S * log 2 - k * log 7|` unconditionally! -/
theorem log2357_cutoff_56000 {k : ℕ} (hk : 56000 ≤ k) (S : ℕ) :
    (2 : ℝ) ^ (1 - (k : ℤ)) < |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7| := by
  have hk1 : 1 ≤ k := by omega
  have hmain := log2357_effective_linear_form_log2_log7 hk1 S
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge : (56000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rcases log2357_prime_log_bounds with ⟨l2lo, l2hi, _, _, _, _, _, _⟩
  push_cast at l2lo l2hi
  -- Rewrite both sides as exponentials and bound log k via log(k / 2^16) ≤ k / 65536 - 1
  have hlogk : Real.log (k : ℝ) ≤ 16 * Real.log 2 + (k : ℝ) / 65536 - 1 := by
    have hsplit : Real.log (k : ℝ) = Real.log ((2 : ℝ) ^ (16 : ℕ)) + Real.log ((k : ℝ) / 65536) := by
      rw [Real.log_div hk_pos.ne' (by norm_num), show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num]
      ring
    have hsub := Real.log_le_sub_one_of_pos (div_pos hk_pos (by norm_num : (0 : ℝ) < 65536))
    rw [hsplit, Real.log_pow]
    push_cast
    linarith
  have hexp_lt : (1 - (k : ℝ)) * Real.log 2 < -16100 - 1990 * Real.log (k : ℝ) := by
    nlinarith
  have hlhs : (2 : ℝ) ^ (1 - (k : ℤ)) = Real.exp ((1 - (k : ℝ)) * Real.log 2) := by
    rw [show (2 : ℝ) ^ (1 - (k : ℤ)) = (2 : ℝ) ^ ((1 - (k : ℤ) : ℤ) : ℝ) by
          rw [Real.rpow_intCast],
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have hrhs : Real.exp (-16100) * (k : ℝ) ^ (-(1990 : ℝ)) =
      Real.exp (-16100 - 1990 * Real.log (k : ℝ)) := by
    rw [Real.rpow_def_of_pos hk_pos, ← Real.exp_add]
    congr 1; ring
  have hstrict : (2 : ℝ) ^ (1 - (k : ℤ)) < Real.exp (-16100) * (k : ℝ) ^ (-(1990 : ℝ)) := by
    rw [hlhs, hrhs]
    exact Real.exp_lt_exp.mpr hexp_lt
  linarith

/-- **Part 3C Unconditional `ℚ`-Linear Independence of `{1, log 2, log 3, log 5, log 7}`**:
no nontrivial integer linear combination `a0 + a2 log 2 + a3 log 3 + a5 log 5 + a7 log 7` vanishes. -/
theorem log2357_linear_independent_Q (a0 a2 a3 a5 a7 : ℤ)
    (hne : a0 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0 ∨ a5 ≠ 0 ∨ a7 ≠ 0) :
    (a0 : ℝ) + (a2 : ℝ) * Real.log 2 + (a3 : ℝ) * Real.log 3 +
      (a5 : ℝ) * Real.log 5 + (a7 : ℝ) * Real.log 7 ≠ 0 := by
  intro hzero
  -- Convert (a2, a3, a5, a7) via the unimodular SL_4(ℤ) basis to (b0, b1, b2, b3)
  let b0 : ℤ := a2 + 2 * a3 + 3 * a5 + 3 * a7
  let b1 : ℤ := 3 * a2 + 5 * a3 + 7 * a5 + 9 * a7
  let b2 : ℤ := 4 * a2 + 6 * a3 + 9 * a5 + 11 * a7
  let b3 : ℤ := 2 * a2 + 3 * a3 + 4 * a5 + 5 * a7
  let v : Fin 5 → ℤ := fun i =>
    match i with
    | ⟨0, _⟩ => -a0
    | ⟨1, _⟩ => b0
    | ⟨2, _⟩ => b1
    | ⟨3, _⟩ => b2
    | ⟨4, _⟩ => b3
  have hv_ne : ∃ i : Fin 5, v i ≠ 0 := by
    by_contra hall
    have h0 : v 0 = 0 := by by_contra h; exact hall ⟨0, h⟩
    have h1 : v 1 = 0 := by by_contra h; exact hall ⟨1, h⟩
    have h2 : v 2 = 0 := by by_contra h; exact hall ⟨2, h⟩
    have h3 : v 3 = 0 := by by_contra h; exact hall ⟨3, h⟩
    have h4 : v 4 = 0 := by by_contra h; exact hall ⟨4, h⟩
    dsimp only [v, b0, b1, b2, b3] at h0 h1 h2 h3 h4
    -- Unimodular SL_4(ℤ) inverse yields a0 = a2 = a3 = a5 = a7 = 0
    rcases hne with h | h | h | h | h <;> omega
  have hrel : (a0 : ℝ) +
      ∑ j : Fin 4, (v j.succ : ℝ) *
        Real.log ((log2357Node j.succ : ℝ) / (log2357Node j.castSucc : ℝ)) = 0 := by
    rcases log2357_sl4_basis_identities with ⟨h2, h3, h5, h7⟩
    rw [Fin.sum_univ_four]
    have hs0 : (Fin.succ (0 : Fin 4) : Fin 5) = 1 := rfl
    have hs1 : (Fin.succ (1 : Fin 4) : Fin 5) = 2 := rfl
    have hs2 : (Fin.succ (2 : Fin 4) : Fin 5) = 3 := rfl
    have hs3 : (Fin.succ (3 : Fin 4) : Fin 5) = 4 := rfl
    rw [hs0, hs1, hs2, hs3]
    dsimp only [v, b0, b1, b2, b3]
    norm_num [log2357Node]
    rw [h2, h3, h5, h7] at hzero
    linarith
  -- Choose n large enough that (∑ |b_j| * 460 + 1) * exp(-α * n) < 1
  set α : ℝ := 227 * ((104914 / 100000 : ℝ) - (1046 / 1000 : ℝ))
  have hα_pos : 0 < α := by dsimp only [α]; norm_num
  set M : ℝ := (∑ j : Fin 4, |(v j.succ : ℝ)|) * 460 + 1
  have hM_ge1 : (1 : ℝ) ≤ M := by
    dsimp only [M]
    have hsum_nn : 0 ≤ ∑ j : Fin 4, |(v j.succ : ℝ)| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM_ge1
  set n : ℕ := Nat.floor (Real.log M / α) + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hn_gt : Real.log M / α < (n : ℝ) := by
    dsimp only [n]; push_cast; exact Nat.lt_floor_add_one _
  -- Apply Part 1 inhomogeneous non-vanishing at n
  rcases log2357_exists_nonzero_inhom hn1 v hv_ne with ⟨s, hs_ne⟩
  rcases log2357_lcm_mul_sum_ratPart_int hn1 s (fun j => v j.succ) with ⟨z1, hz1⟩
  let z : ℤ := (log2357Lcm (227 * n) : ℤ) * (v 0 * log2357Q n s) + z1
  have hz_eq : ((log2357Lcm (227 * n) : ℕ) : ℚ) *
      ((v 0 : ℚ) * (log2357Q n s : ℚ) +
        ∑ j : Fin 4, (v j.succ : ℚ) * log2357RatPart n s j) = (z : ℚ) := by
    rw [mul_add, hz1]
    dsimp only [z]
    push_cast; ring
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, Int.cast_zero] at hz_eq
    have hL_ne : ((log2357Lcm (227 * n) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (log2357Lcm_pos _).ne'
    exact hs_ne ((mul_eq_zero.mp hz_eq).resolve_left hL_ne)
  have hz_ge1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
    exact_mod_cast h1
  -- Exact cancellation of the q_{n, s} term because a0 + ∑ b_j L_j = 0!
  have hz_real : (z : ℝ) =
      (log2357Lcm (227 * n) : ℝ) * ∑ j : Fin 4, (v j.succ : ℝ) * log2357LobeInt n s j := by
    have hR := congrArg (Rat.cast (K := ℝ)) hz_eq
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_sum, Rat.cast_intCast] at hR
    rw [← hR]
    congr 1
    have hI_expand : ∑ j : Fin 4, (v j.succ : ℝ) * log2357LobeInt n s j =
        (log2357Q n s : ℝ) *
          (∑ j : Fin 4, (v j.succ : ℝ) *
            Real.log ((log2357Node j.succ : ℝ) / (log2357Node j.castSucc : ℝ))) +
        ∑ j : Fin 4, (v j.succ : ℝ) * (log2357RatPart n s j : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [log2357LobeInt_eq n s j]
      ring
    have hv0 : (v 0 : ℝ) = -(a0 : ℝ) := by dsimp only [v]; push_cast; rfl
    rw [hI_expand, hv0]
    have hsum_eq : ∑ j : Fin 4, (v j.succ : ℝ) *
        Real.log ((log2357Node j.succ : ℝ) / (log2357Node j.castSucc : ℝ)) = -(a0 : ℝ) := by linarith
    rw [hsum_eq]; ring
  have hL_pos : (0 : ℝ) < (log2357Lcm (227 * n) : ℝ) := Nat.cast_pos.mpr (log2357Lcm_pos _)
  have habs_lt1 : |(z : ℝ)| < 1 := by
    rw [hz_real, abs_mul, abs_of_pos hL_pos]
    have hI_sum : |∑ j : Fin 4, (v j.succ : ℝ) * log2357LobeInt n s j| ≤
        (∑ j : Fin 4, |(v j.succ : ℝ)|) *
          (460 * Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ))) := by
      calc |∑ j : Fin 4, (v j.succ : ℝ) * log2357LobeInt n s j|
          ≤ ∑ j : Fin 4, |(v j.succ : ℝ) * log2357LobeInt n s j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 4, |(v j.succ : ℝ)| *
              (460 * Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (log2357_lobeInt_abs_le n s j) (abs_nonneg _)
        _ = (∑ j : Fin 4, |(v j.succ : ℝ)|) *
              (460 * Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ))) := by
            rw [← Finset.sum_mul]
    have hprod : (log2357Lcm (227 * n) : ℝ) * |∑ j : Fin 4, (v j.succ : ℝ) * log2357LobeInt n s j| ≤
        ((∑ j : Fin 4, |(v j.succ : ℝ)|) * 460) * Real.exp (-(α * (n : ℝ))) := by
      have h1 := mul_le_mul (log2357Lcm_le_exp hn1) hI_sum (abs_nonneg _) (Real.exp_pos _).le
      have hexp_mul : Real.exp (227 * (1046 / 1000 : ℝ) * (n : ℝ)) *
          Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ)) = Real.exp (-(α * (n : ℝ))) := by
        rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
      calc (log2357Lcm (227 * n) : ℝ) * |∑ j : Fin 4, (v j.succ : ℝ) * log2357LobeInt n s j|
          ≤ Real.exp (227 * (1046 / 1000 : ℝ) * (n : ℝ)) *
              ((∑ j : Fin 4, |(v j.succ : ℝ)|) *
                (460 * Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ)))) := h1
        _ = ((∑ j : Fin 4, |(v j.succ : ℝ)|) * 460) *
              (Real.exp (227 * (1046 / 1000 : ℝ) * (n : ℝ)) *
                Real.exp (-(227 * (104914 / 100000 : ℝ)) * (n : ℝ))) := by ring
        _ = ((∑ j : Fin 4, |(v j.succ : ℝ)|) * 460) * Real.exp (-(α * (n : ℝ))) := by
            rw [hexp_mul]
    have hαn : Real.log M < α * (n : ℝ) := by
      have := (div_lt_iff₀ hα_pos).mp hn_gt
      linarith
    have hexp_lt : Real.exp (-(α * (n : ℝ))) < 1 / M := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by linarith)
        (by rw [← Real.exp_log (show 0 < M by linarith)]; exact Real.exp_lt_exp.mpr hαn)
    have hle_M : ((∑ j : Fin 4, |(v j.succ : ℝ)|) * 460) * Real.exp (-(α * (n : ℝ))) <
        M * (1 / M) := by
      calc ((∑ j : Fin 4, |(v j.succ : ℝ)|) * 460) * Real.exp (-(α * (n : ℝ)))
          ≤ M * Real.exp (-(α * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (Real.exp_pos _).le
        _ < M * (1 / M) := mul_lt_mul_of_pos_left hexp_lt (by linarith)
    rw [mul_one_div_cancel (by linarith : M ≠ 0)] at hle_M
    linarith
  linarith

end Part3EffectiveLinearForm

/-!
## Part 4: Pure-`ℕ` Single-Bracket `atanh` Farey Elimination & Complete Unconditional Classification of ALL Positive `1`-Cycles of `7x + 1` (`{1}` ONLY) and `7x - 1` (`∅`)
-/

section Part4FareyAndSevenXOneCycles

/-- **3-Line Pure-`ℕ` Farey Bracket Lower Bound**:
if `a / b < log_2(7) < c / d` are unimodular Farey neighbors (`c * b = a * d + 1`, `b, d ≥ 1`),
then for EVERY `k, S : ℕ` with `1 ≤ k < b + d` (including ALL multiples of `b` and `d`),
`min (b * log 7 - a * log 2) (c * log 2 - d * log 7) ≤ |S * log 2 - k * log 7|`. -/
theorem log2357_farey_bracket_lower {a b c d : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hdet : c * b = a * d + 1)
    (hL : (a : ℝ) * Real.log 2 < (b : ℝ) * Real.log 7)
    (hR : (d : ℝ) * Real.log 7 < (c : ℝ) * Real.log 2)
    {k S : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < b + d) :
    min ((b : ℝ) * Real.log 7 - (a : ℝ) * Real.log 2)
        ((c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 7) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7| := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdetR : (c : ℝ) * (b : ℝ) - (a : ℝ) * (d : ℝ) = 1 := by
    have := congrArg (Nat.cast (R := ℝ)) hdet
    push_cast at this; linarith
  -- Pure-ℕ dichotomy: either S * b ≤ a * k or c * k ≤ S * d!
  have hdich : S * b ≤ a * k ∨ c * k ≤ S * d := by
    by_contra hnot
    have h1 : a * k + 1 ≤ S * b := by omega
    have h2 : S * d + 1 ≤ c * k := by omega
    have hmul1 : (a * k + 1) * d ≤ S * b * d := Nat.mul_le_mul_right d h1
    have hmul2 : (S * d + 1) * b ≤ c * k * b := Nat.mul_le_mul_right b h2
    have hcomb : a * d * k + d + (S * b * d + b) ≤ S * b * d + c * b * k := by
      calc a * d * k + d + (S * b * d + b)
          = (a * k + 1) * d + (S * d + 1) * b := by ring
        _ ≤ S * b * d + c * k * b := Nat.add_le_add hmul1 hmul2
        _ = S * b * d + c * b * k := by ring
    have hcb : c * b * k = a * d * k + k := by rw [hdet]; ring
    omega
  -- Compare log 2 / b > c log 2 - d log 7 and log 2 / d > b log 7 - a log 2
  have hR_lt_b : (c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 7 < Real.log 2 / (b : ℝ) := by
    rw [lt_div_iff₀ hb_pos, mul_comm]
    have h1 : (b : ℝ) * ((c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 7) =
        ((c : ℝ) * (b : ℝ) - (a : ℝ) * (d : ℝ)) * Real.log 2 -
          (d : ℝ) * ((b : ℝ) * Real.log 7 - (a : ℝ) * Real.log 2) := by ring
    rw [h1, hdetR, one_mul]
    nlinarith
  have hL_lt_d : (b : ℝ) * Real.log 7 - (a : ℝ) * Real.log 2 < Real.log 2 / (d : ℝ) := by
    rw [lt_div_iff₀ hd_pos, mul_comm]
    have h1 : (d : ℝ) * ((b : ℝ) * Real.log 7 - (a : ℝ) * Real.log 2) =
        ((c : ℝ) * (b : ℝ) - (a : ℝ) * (d : ℝ)) * Real.log 2 -
          (b : ℝ) * ((c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 7) := by ring
    rw [h1, hdetR, one_mul]
    nlinarith
  rcases hdich with hle | hge
  · -- Subcase 1: S * b ≤ a * k ⇒ k log 7 - S log 2 > 0
    have hident : (b : ℝ) * ((k : ℝ) * Real.log 7 - (S : ℝ) * Real.log 2) =
        (k : ℝ) * ((b : ℝ) * Real.log 7 - (a : ℝ) * Real.log 2) +
          (((a * k : ℕ) : ℝ) - ((S * b : ℕ) : ℝ)) * Real.log 2 := by
      push_cast; ring
    have hpos_diff : 0 < (k : ℝ) * Real.log 7 - (S : ℝ) * Real.log 2 := by
      have hnn : (0 : ℝ) ≤ ((a * k : ℕ) : ℝ) - ((S * b : ℕ) : ℝ) := by
        have : ((S * b : ℕ) : ℝ) ≤ ((a * k : ℕ) : ℝ) := Nat.cast_le.mpr hle
        linarith
      have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    have habs : |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7| =
        (k : ℝ) * Real.log 7 - (S : ℝ) * Real.log 2 := by
      rw [abs_sub_comm, abs_of_pos hpos_diff]
    rw [habs]
    rcases eq_or_lt_of_le hle with heq | hlt
    · -- S * b = a * k ⇒ b ≤ k (since c*b = a*d + 1 ⇒ k = b*(c*k - S*d))
      have hb_le_k : b ≤ k := by
        have h1 : c * b * k = a * d * k + k := by rw [hdet]; ring
        have h2 : a * d * k = S * b * d := by
          calc a * d * k = (a * k) * d := by ring
            _ = (S * b) * d := by rw [heq]
            _ = S * b * d := by ring
        have h3 : S * d < c * k := by
          have : S * d * b < c * k * b := by nlinarith
          exact Nat.lt_of_mul_lt_mul_right this
        have h4 : k = b * (c * k - S * d) := by
          have h5 : b * (c * k) = b * (S * d) + k := by nlinarith
          have h6 : b * (c * k - S * d) + b * (S * d) = b * (c * k) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt h3)]
          omega
        have hpos_q : 1 ≤ c * k - S * d := by omega
        calc b = b * 1 := (Nat.mul_one b).symm
          _ ≤ b * (c * k - S * d) := Nat.mul_le_mul_left b hpos_q
          _ = k := h4.symm
      have hbkR : (b : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hb_le_k
      have hgeL : (b : ℝ) * Real.log 7 - (a : ℝ) * Real.log 2 ≤
          (k : ℝ) * Real.log 7 - (S : ℝ) * Real.log 2 := by
        have hzero : ((a * k : ℕ) : ℝ) - ((S * b : ℕ) : ℝ) = 0 := by rw [heq]; ring
        rw [hzero, zero_mul, add_zero] at hident
        nlinarith
      exact le_trans (min_le_left _ _) hgeL
    · -- S * b + 1 ≤ a * k ⇒ k log 7 - S log 2 > log 2 / b > c log 2 - d log 7
      have hge1 : (1 : ℝ) ≤ ((a * k : ℕ) : ℝ) - ((S * b : ℕ) : ℝ) := by
        have : S * b + 1 ≤ a * k := hlt
        have hR : ((S * b + 1 : ℕ) : ℝ) ≤ ((a * k : ℕ) : ℝ) := Nat.cast_le.mpr this
        push_cast at hR ⊢; linarith
      have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hge_div : Real.log 2 / (b : ℝ) ≤ (k : ℝ) * Real.log 7 - (S : ℝ) * Real.log 2 := by
        rw [div_le_iff₀ hb_pos]
        nlinarith
      exact le_trans (min_le_right _ _) (le_trans hR_lt_b.le hge_div)
  · -- Subcase 2: c * k ≤ S * d ⇒ S log 2 - k log 7 > 0
    have hident : (d : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7) =
        (k : ℝ) * ((c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 7) +
          (((S * d : ℕ) : ℝ) - ((c * k : ℕ) : ℝ)) * Real.log 2 := by
      push_cast; ring
    have hpos_diff : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7 := by
      have hnn : (0 : ℝ) ≤ ((S * d : ℕ) : ℝ) - ((c * k : ℕ) : ℝ) := by
        have : ((c * k : ℕ) : ℝ) ≤ ((S * d : ℕ) : ℝ) := Nat.cast_le.mpr hge
        linarith
      have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    rw [abs_of_pos hpos_diff]
    rcases eq_or_lt_of_le hge with heq | hlt
    · -- c * k = S * d ⇒ d ≤ k (since c*b = a*d + 1 ⇒ k = d*(S*b - a*k))
      have hd_le_k : d ≤ k := by
        have h1 : c * b * k = a * d * k + k := by rw [hdet]; ring
        have h2 : c * b * k = S * d * b := by
          calc c * b * k = (c * k) * b := by ring
            _ = (S * d) * b := by rw [heq]
            _ = S * d * b := by ring
        have h3 : a * k < S * b := by
          have : a * k * d < S * b * d := by nlinarith
          exact Nat.lt_of_mul_lt_mul_right this
        have h4 : k = d * (S * b - a * k) := by
          have h5 : d * (S * b) = d * (a * k) + k := by nlinarith
          have h6 : d * (S * b - a * k) + d * (a * k) = d * (S * b) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt h3)]
          omega
        have hpos_q : 1 ≤ S * b - a * k := by omega
        calc d = d * 1 := (Nat.mul_one d).symm
          _ ≤ d * (S * b - a * k) := Nat.mul_le_mul_left d hpos_q
          _ = k := h4.symm
      have hdkR : (d : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hd_le_k
      have hgeR : (c : ℝ) * Real.log 2 - (d : ℝ) * Real.log 7 ≤
          (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7 := by
        have hzero : ((S * d : ℕ) : ℝ) - ((c * k : ℕ) : ℝ) = 0 := by rw [heq]; ring
        rw [hzero, zero_mul, add_zero] at hident
        nlinarith
      exact le_trans (min_le_right _ _) hgeR
    · -- c * k + 1 ≤ S * d ⇒ S log 2 - k log 7 > log 2 / d > b log 7 - a log 2
      have hge1 : (1 : ℝ) ≤ ((S * d : ℕ) : ℝ) - ((c * k : ℕ) : ℝ) := by
        have : c * k + 1 ≤ S * d := hlt
        have hR : ((c * k + 1 : ℕ) : ℝ) ≤ ((S * d : ℕ) : ℝ) := Nat.cast_le.mpr this
        push_cast at hR ⊢; linarith
      have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hge_div : Real.log 2 / (d : ℝ) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7 := by
        rw [div_le_iff₀ hd_pos]
        nlinarith
      exact le_trans (min_le_left _ _) (le_trans hL_lt_d.le hge_div)

/-- Helper: `2^(1 - k) ≤ 2^(1 - k0)` whenever `k0 ≤ k`. -/
private theorem two_zpow_one_sub_le {k0 k : ℕ} (hk : k0 ≤ k) :
    (2 : ℝ) ^ (1 - (k : ℤ)) ≤ (2 : ℝ) ^ (1 - (k0 : ℤ)) := by
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

/-- **Certified Small Farey Bracket (`14/5 < log_2(7) < 45/16`)**:
eliminates EVERY `7 ≤ k ≤ 20` in ONE shot from the Section 1 `atanh` prime log boxes. -/
theorem log2357_farey_elim_7_20 {k : ℕ} (hk1 : 7 ≤ k) (hk2 : k ≤ 20) (S : ℕ) :
    (2 : ℝ) ^ (1 - (k : ℤ)) < |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7| := by
  rcases log2357_prime_log_bounds with ⟨l2lo, l2hi, _, _, _, _, l7lo, l7hi⟩
  push_cast at l2lo l2hi l7lo l7hi
  have hL : (14 : ℝ) * Real.log 2 < (5 : ℝ) * Real.log 7 := by linarith
  have hR : (16 : ℝ) * Real.log 7 < (45 : ℝ) * Real.log 2 := by linarith
  have hbr := log2357_farey_bracket_lower (a := 14) (b := 5) (c := 45) (d := 16)
    (by decide) (by decide) (by decide) hL hR (k := k) (S := S) (by omega) (by omega)
  have hmon := two_zpow_one_sub_le hk1
  norm_num at hbr hmon
  rcases hbr with h | h <;> linarith

/-- **Certified Report BN Single-Bracket Farey Certificate (`123212/43889 < log_2(7) < 8321/2964`)**:
eliminates EVERY `19 ≤ k ≤ 46852` in ONE single bracket directly from the Section 1 `atanh` boxes! -/
theorem log2357_farey_elim_report_BN_19_46852 {k : ℕ} (hk1 : 19 ≤ k) (hk2 : k ≤ 46852) (S : ℕ) :
    (2 : ℝ) ^ (1 - (k : ℤ)) < |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7| := by
  rcases log2357_prime_log_bounds with ⟨l2lo, l2hi, _, _, _, _, l7lo, l7hi⟩
  push_cast at l2lo l2hi l7lo l7hi
  have hL : (123212 : ℝ) * Real.log 2 < (43889 : ℝ) * Real.log 7 := by linarith
  have hR : (2964 : ℝ) * Real.log 7 < (8321 : ℝ) * Real.log 2 := by linarith
  have hbr := log2357_farey_bracket_lower (a := 123212) (b := 43889) (c := 8321) (d := 2964)
    (by decide) (by decide) (by decide) hL hR (k := k) (S := S) (by omega) (by omega)
  have hmon := two_zpow_one_sub_le hk1
  norm_num at hbr hmon
  rcases hbr with h | h <;> linarith

/-- **Certified Extended Single-Bracket Farey Certificate (`156496/55745 < log_2(7) < 8321/2964`)**:
eliminates EVERY `19 ≤ k ≤ 58708` (strictly exceeding `K_max(7) = 56000` with `2,708` to spare!). -/
theorem log2357_farey_elim_19_58708 {k : ℕ} (hk1 : 19 ≤ k) (hk2 : k ≤ 58708) (S : ℕ) :
    (2 : ℝ) ^ (1 - (k : ℤ)) < |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7| := by
  rcases log2357_prime_log_bounds with ⟨l2lo, l2hi, _, _, _, _, l7lo, l7hi⟩
  push_cast at l2lo l2hi l7lo l7hi
  have hL : (156496 : ℝ) * Real.log 2 < (55745 : ℝ) * Real.log 7 := by linarith
  have hR : (2964 : ℝ) * Real.log 7 < (8321 : ℝ) * Real.log 2 := by linarith
  have hbr := log2357_farey_bracket_lower (a := 156496) (b := 55745) (c := 8321) (d := 2964)
    (by decide) (by decide) (by decide) hL hR (k := k) (S := S) (by omega) (by omega)
  have hmon := two_zpow_one_sub_le hk1
  norm_num at hbr hmon
  rcases hbr with h | h <;> linarith

/-- **Global Elimination for ALL `k ≥ 7`**:
combining `log2357_farey_elim_7_20`, `log2357_farey_elim_19_58708`, and `log2357_cutoff_56000`,
for EVERY `k ≥ 7` and EVERY `S : ℕ`, `2^(1 - k) < |S * log 2 - k * log 7|`! -/
theorem log2357_linear_form_gt_two_pow_ge7 {k : ℕ} (hk : 7 ≤ k) (S : ℕ) :
    (2 : ℝ) ^ (1 - (k : ℤ)) < |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7| := by
  by_cases h20 : k ≤ 20
  · exact log2357_farey_elim_7_20 hk h20 S
  · by_cases h58 : k ≤ 58708
    · exact log2357_farey_elim_19_58708 (by omega) h58 S
    · exact log2357_cutoff_56000 (by omega) S

/-! ### Exact `7x ± 1` `1`-Cycle Diophantine Engine & Complete Classification in `ℕ^+` -/

/-- Compressed `7x + ε` map (`ε ∈ {1, -1}`):
- on odd `n`: `(7 * n + ε) / 2`,
- on even `n`: `n / 2`. -/
def sevenStepPM (eps : ℤ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (7 * (n : ℤ) + eps).toNat / 2

/-- Positive `1`-cycle (Steiner circuit) of `7x + ε` (`ε ∈ {1, -1}`):
a positive starting integer `x0 ≥ 1` undergoing `k ≥ 1` consecutive odd ascending steps followed by
`S - k` consecutive even descending steps and returning to `x0` at step `S`. -/
def IsSevenOneCycle (eps : ℤ) (k S x0 : ℕ) : Prop :=
  1 ≤ x0 ∧ 1 ≤ k ∧ k ≤ S ∧
    (∀ j < k, Odd ((sevenStepPM eps)^[j] x0)) ∧
    (∀ j, k ≤ j → j < S → Even ((sevenStepPM eps)^[j] x0)) ∧
    (sevenStepPM eps)^[S] x0 = x0

/-- Exact integer odd-step identity for `sevenStepPM eps` (`eps = 1 ∨ eps = -1`). -/
theorem sevenStepPM_odd_eq {eps : ℤ} (heps : eps = 1 ∨ eps = -1) {n : ℕ} (hn : Odd n) :
    2 * (sevenStepPM eps n : ℤ) = 7 * (n : ℤ) + eps := by
  have hmod : n % 2 ≠ 0 := by rcases hn with ⟨m, rfl⟩; omega
  have hpos : 0 ≤ 7 * (n : ℤ) + eps := by
    rcases hn with ⟨m, rfl⟩; rcases heps with rfl | rfl <;> omega
  have heven_num : (7 * (n : ℤ) + eps).toNat % 2 = 0 := by
    rcases hn with ⟨m, rfl⟩; rcases heps with rfl | rfl <;> omega
  unfold sevenStepPM
  simp only [hmod, ↓reduceIte]
  have hdiv : 2 * ((7 * (n : ℤ) + eps).toNat / 2) = (7 * (n : ℤ) + eps).toNat := by omega
  have hcast : ((2 * ((7 * (n : ℤ) + eps).toNat / 2) : ℕ) : ℤ) = ((7 * (n : ℤ) + eps).toNat : ℤ) :=
    congrArg (Nat.cast (R := ℤ)) hdiv
  rw [Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg hpos] at hcast
  exact hcast

/-- Exact integer even-step identity for `sevenStepPM eps`. -/
theorem sevenStepPM_even_eq (eps : ℤ) {n : ℕ} (hn : Even n) :
    2 * (sevenStepPM eps n : ℤ) = (n : ℤ) := by
  have hmod : n % 2 = 0 := by rcases hn with ⟨m, rfl⟩; omega
  unfold sevenStepPM
  simp only [hmod, ↓reduceIte]
  rcases hn with ⟨m, rfl⟩
  omega

/-- Exact ascending orbit invariant along `k` consecutive odd steps of `7x + ε`:
`2^j * (5 * T^[j](x0) + ε) = 7^j * (5 * x0 + ε)` for every `j ≤ k`. -/
theorem sevenStepPM_ascending_invariant {eps : ℤ} (heps : eps = 1 ∨ eps = -1)
    {k x0 : ℕ} (hodd : ∀ j < k, Odd ((sevenStepPM eps)^[j] x0)) :
    ∀ j ≤ k, (2 : ℤ) ^ j * (5 * (((sevenStepPM eps)^[j] x0 : ℕ) : ℤ) + eps) =
      (7 : ℤ) ^ j * (5 * (x0 : ℤ) + eps) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hjk
    have hstep := sevenStepPM_odd_eq heps (hodd j (by omega))
    rw [Function.iterate_succ_apply']
    have hmul : 2 * (5 * (sevenStepPM eps ((sevenStepPM eps)^[j] x0) : ℤ) + eps) =
        7 * (5 * (((sevenStepPM eps)^[j] x0 : ℕ) : ℤ) + eps) := by
      linarith
    calc (2 : ℤ) ^ (j + 1) * (5 * (sevenStepPM eps ((sevenStepPM eps)^[j] x0) : ℤ) + eps)
        = (2 : ℤ) ^ j * (2 * (5 * (sevenStepPM eps ((sevenStepPM eps)^[j] x0) : ℤ) + eps)) := by
          rw [pow_succ]; ring
      _ = (2 : ℤ) ^ j * (7 * (5 * (((sevenStepPM eps)^[j] x0 : ℕ) : ℤ) + eps)) := by rw [hmul]
      _ = 7 * ((2 : ℤ) ^ j * (5 * (((sevenStepPM eps)^[j] x0 : ℕ) : ℤ) + eps)) := by ring
      _ = 7 * ((7 : ℤ) ^ j * (5 * (x0 : ℤ) + eps)) := by rw [ih (by omega)]
      _ = (7 : ℤ) ^ (j + 1) * (5 * (x0 : ℤ) + eps) := by rw [pow_succ]; ring

/-- Exact descending orbit invariant along `S - k` consecutive even steps of `7x + ε`:
`2^t * T^[k + t](x0) = T^[k](x0)` for every `t ≤ S - k`. -/
theorem sevenStepPM_descending_invariant (eps : ℤ) {k S x0 : ℕ}
    (heven : ∀ j, k ≤ j → j < S → Even ((sevenStepPM eps)^[j] x0)) :
    ∀ t ≤ S - k, (2 : ℤ) ^ t * (((sevenStepPM eps)^[k + t] x0 : ℕ) : ℤ) =
      (((sevenStepPM eps)^[k] x0 : ℕ) : ℤ) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have hstep := sevenStepPM_even_eq eps (heven (k + t) (by omega) (by omega))
    have hiter : (sevenStepPM eps)^[k + (t + 1)] x0 =
        sevenStepPM eps ((sevenStepPM eps)^[k + t] x0) := by
      rw [show k + (t + 1) = (k + t) + 1 by omega, Function.iterate_succ_apply']
    rw [hiter]
    calc (2 : ℤ) ^ (t + 1) * (sevenStepPM eps ((sevenStepPM eps)^[k + t] x0) : ℤ)
        = (2 : ℤ) ^ t * (2 * (sevenStepPM eps ((sevenStepPM eps)^[k + t] x0) : ℤ)) := by
          rw [pow_succ]; ring
      _ = (2 : ℤ) ^ t * (((sevenStepPM eps)^[k + t] x0 : ℕ) : ℤ) := by rw [hstep]
      _ = (((sevenStepPM eps)^[k] x0 : ℕ) : ℤ) := ih (by omega)

/-- **Exact `7x ± 1` `1`-Cycle Diophantine Equation & `2^k`-Divisibility**:
for every `IsSevenOneCycle eps k S x0` (`eps ∈ {1, -1}`):
1. `5 * (2^S - 7^k) * x0 = eps * (7^k - 2^k)` in `ℤ`,
2. `(2 : ℤ)^k ∣ (5 * x0 + eps)`,
3. `0 < 5 * x0 + eps`, hence `2^k ≤ 5 * x0 + eps`. -/
theorem sevenOneCycle_diophantine {eps : ℤ} (heps : eps = 1 ∨ eps = -1)
    {k S x0 : ℕ} (hcyc : IsSevenOneCycle eps k S x0) :
    5 * ((2 : ℤ) ^ S - (7 : ℤ) ^ k) * (x0 : ℤ) = eps * ((7 : ℤ) ^ k - (2 : ℤ) ^ k) ∧
      (2 : ℤ) ^ k ∣ (5 * (x0 : ℤ) + eps) ∧
      (2 : ℤ) ^ k ≤ 5 * (x0 : ℤ) + eps := by
  rcases hcyc with ⟨hx0, hk1, hkS, hodd, heven, hret⟩
  have hasc := sevenStepPM_ascending_invariant heps hodd k le_rfl
  have hdesc := sevenStepPM_descending_invariant eps heven (S - k) le_rfl
  rw [Nat.add_sub_of_le hkS, hret] at hdesc
  have h2pow : (2 : ℤ) ^ k * (2 : ℤ) ^ (S - k) = (2 : ℤ) ^ S := by
    rw [← pow_add, Nat.add_sub_of_le hkS]
  have hdioph : 5 * ((2 : ℤ) ^ S - (7 : ℤ) ^ k) * (x0 : ℤ) = eps * ((7 : ℤ) ^ k - (2 : ℤ) ^ k) := by
    have h1 : (2 : ℤ) ^ k * (5 * ((2 : ℤ) ^ (S - k) * (x0 : ℤ)) + eps) =
        (7 : ℤ) ^ k * (5 * (x0 : ℤ) + eps) := by
      rw [hdesc]; exact hasc
    calc 5 * ((2 : ℤ) ^ S - (7 : ℤ) ^ k) * (x0 : ℤ)
        = 5 * ((2 : ℤ) ^ k * (2 : ℤ) ^ (S - k) - (7 : ℤ) ^ k) * (x0 : ℤ) := by rw [h2pow]
      _ = (2 : ℤ) ^ k * (5 * ((2 : ℤ) ^ (S - k) * (x0 : ℤ)) + eps) -
            (7 : ℤ) ^ k * (5 * (x0 : ℤ) + eps) + eps * ((7 : ℤ) ^ k - (2 : ℤ) ^ k) := by ring
      _ = eps * ((7 : ℤ) ^ k - (2 : ℤ) ^ k) := by rw [h1]; ring
  have hdvd : (2 : ℤ) ^ k ∣ (5 * (x0 : ℤ) + eps) := by
    have hd1 : (2 : ℤ) ^ k ∣ (7 : ℤ) ^ k * (5 * (x0 : ℤ) + eps) :=
      ⟨5 * (((sevenStepPM eps)^[k] x0 : ℕ) : ℤ) + eps, hasc.symm⟩
    have hcop : IsCoprime ((2 : ℤ) ^ k) ((7 : ℤ) ^ k) :=
      (Nat.isCoprime_iff_coprime.mpr (by decide : Nat.Coprime 2 7)).pow
    exact hcop.dvd_of_dvd_mul_left hd1
  have hpos : 0 < 5 * (x0 : ℤ) + eps := by rcases heps with rfl | rfl <;> omega
  have hle : (2 : ℤ) ^ k ≤ 5 * (x0 : ℤ) + eps := Int.le_of_dvd hpos hdvd
  exact ⟨hdioph, hdvd, hle⟩

/-- **Exponential Linear-Form Upper Bound for `7x + 1` (`k ≥ 2`) and `7x - 1` (`k ≥ 1`)**:
- if `IsSevenOneCycle 1 k S x0` and `2 ≤ k`, then `|S log 2 - k log 7| < 2^(1 - k)`,
- if `IsSevenOneCycle (-1) k S x0`, then `|S log 2 - k log 7| < 2^(1 - k)`. -/
theorem sevenOneCycle_abs_linear_form_lt {eps : ℤ} (heps : eps = 1 ∨ eps = -1)
    {k S x0 : ℕ} (hcyc : IsSevenOneCycle eps k S x0) (hk_cond : eps = -1 ∨ 2 ≤ k) :
    |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7| < (2 : ℝ) ^ (1 - (k : ℤ)) := by
  rcases sevenOneCycle_diophantine heps hcyc with ⟨hdioph, _, hle⟩
  have hk1 : 1 ≤ k := hcyc.2.1
  have hx0_1 : 1 ≤ x0 := hcyc.1
  have hx0_pos : (0 : ℝ) < (x0 : ℝ) := Nat.cast_pos.mpr (by omega : 0 < x0)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h7k_pos : (0 : ℝ) < (7 : ℝ) ^ k := by positivity
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hdiophR : 5 * ((2 : ℝ) ^ S - (7 : ℝ) ^ k) * (x0 : ℝ) =
      (eps : ℝ) * ((7 : ℝ) ^ k - (2 : ℝ) ^ k) := by
    have := congrArg (Int.cast (R := ℝ)) hdioph
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using this
  have hleR : (2 : ℝ) ^ k ≤ 5 * (x0 : ℝ) + (eps : ℝ) := by
    have := (Int.cast_le (R := ℝ)).mpr hle
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using this
  have h7gt2 : (2 : ℝ) ^ k < (7 : ℝ) ^ k := by
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  rcases heps with rfl | rfl
  · -- eps = 1, k ≥ 2
    have hk2 : 2 ≤ k := hk_cond.resolve_left (by decide)
    have h2S_gt : (7 : ℝ) ^ k < (2 : ℝ) ^ S := by
      have : 0 < 5 * ((2 : ℝ) ^ S - (7 : ℝ) ^ k) * (x0 : ℝ) := by
        rw [hdiophR]; simp; linarith
      nlinarith
    have hdiff_pos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7 := by
      have hlog := Real.log_lt_log h7k_pos h2S_gt
      rw [Real.log_pow, Real.log_pow] at hlog
      linarith
    rw [abs_of_pos hdiff_pos]
    have hlog_eq : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7 =
        Real.log ((2 : ℝ) ^ S / (7 : ℝ) ^ k) := by
      rw [Real.log_div h2S_pos.ne' h7k_pos.ne', Real.log_pow, Real.log_pow]
    rw [hlog_eq]
    have hlog_le : Real.log ((2 : ℝ) ^ S / (7 : ℝ) ^ k) ≤ (2 : ℝ) ^ S / (7 : ℝ) ^ k - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h2S_pos h7k_pos)
    have hratio : (2 : ℝ) ^ S / (7 : ℝ) ^ k - 1 < 1 / (5 * (x0 : ℝ)) := by
      have heq : (2 : ℝ) ^ S / (7 : ℝ) ^ k - 1 =
          ((7 : ℝ) ^ k - (2 : ℝ) ^ k) / (5 * (x0 : ℝ) * (7 : ℝ) ^ k) := by
        field_simp [h7k_pos.ne', hx0_pos.ne']
        simp only [Int.cast_one, one_mul] at hdiophR
        linarith
      rw [heq, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h5x : (2 : ℝ) ^ (k - 1) ≤ 5 * (x0 : ℝ) := by
      have h2k_split : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
        have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (k - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using this
      simp only [Int.cast_one] at hleR
      linarith
    have hinv_le : 1 / (5 * (x0 : ℝ)) ≤ (2 : ℝ) ^ (1 - (k : ℤ)) := by
      have hzpow : (2 : ℝ) ^ (1 - (k : ℤ)) = 1 / (2 : ℝ) ^ (k - 1) := by
        rw [show (1 - (k : ℤ)) = -((k - 1 : ℕ) : ℤ) by omega,
            zpow_neg, zpow_natCast, one_div]
      rw [hzpow]
      exact one_div_le_one_div_of_le (by positivity) h5x
    linarith
  · -- eps = -1, all k ≥ 1
    have h2S_lt : (2 : ℝ) ^ S < (7 : ℝ) ^ k := by
      have : 5 * ((2 : ℝ) ^ S - (7 : ℝ) ^ k) * (x0 : ℝ) < 0 := by
        rw [hdiophR]; simp; linarith
      nlinarith
    have hdiff_pos : 0 < (k : ℝ) * Real.log 7 - (S : ℝ) * Real.log 2 := by
      have hlog := Real.log_lt_log h2S_pos h2S_lt
      rw [Real.log_pow, Real.log_pow] at hlog
      linarith
    rw [abs_sub_comm, abs_of_pos hdiff_pos]
    have hlog_eq : (k : ℝ) * Real.log 7 - (S : ℝ) * Real.log 2 =
        Real.log ((7 : ℝ) ^ k / (2 : ℝ) ^ S) := by
      rw [Real.log_div h7k_pos.ne' h2S_pos.ne', Real.log_pow, Real.log_pow]
    rw [hlog_eq]
    have hlog_le : Real.log ((7 : ℝ) ^ k / (2 : ℝ) ^ S) ≤ (7 : ℝ) ^ k / (2 : ℝ) ^ S - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h7k_pos h2S_pos)
    -- 5*x0 ≥ 2^k + 1 ⇒ 2^S / 7^k > 2^k / (2^k + 1) ⇒ 7^k / 2^S - 1 < 1 / 2^k < 2^(1 - k)
    have h5x_ge : (2 : ℝ) ^ k + 1 ≤ 5 * (x0 : ℝ) := by
      simp only [Int.cast_neg, Int.cast_one] at hleR; linarith
    have hratio_gt : (2 : ℝ) ^ k / ((2 : ℝ) ^ k + 1) < (2 : ℝ) ^ S / (7 : ℝ) ^ k := by
      have heq : 1 - (2 : ℝ) ^ S / (7 : ℝ) ^ k =
          ((7 : ℝ) ^ k - (2 : ℝ) ^ k) / (5 * (x0 : ℝ) * (7 : ℝ) ^ k) := by
        field_simp [h7k_pos.ne', hx0_pos.ne']
        simp only [Int.cast_neg, Int.cast_one] at hdiophR
        linarith
      have hlt : ((7 : ℝ) ^ k - (2 : ℝ) ^ k) / (5 * (x0 : ℝ) * (7 : ℝ) ^ k) <
          1 / ((2 : ℝ) ^ k + 1) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h1 : 1 - 1 / ((2 : ℝ) ^ k + 1) = (2 : ℝ) ^ k / ((2 : ℝ) ^ k + 1) := by
        field_simp [(show (2 : ℝ) ^ k + 1 ≠ 0 by positivity)]
        ring
      linarith
    have hinv_lt : (7 : ℝ) ^ k / (2 : ℝ) ^ S - 1 < 1 / (2 : ℝ) ^ k := by
      have h1 : (7 : ℝ) ^ k / (2 : ℝ) ^ S < ((2 : ℝ) ^ k + 1) / (2 : ℝ) ^ k := by
        rw [div_lt_div_iff₀ h2S_pos h2k_pos]
        rw [div_lt_div_iff₀ (by positivity) h7k_pos] at hratio_gt
        linarith
      have h2 : ((2 : ℝ) ^ k + 1) / (2 : ℝ) ^ k - 1 = 1 / (2 : ℝ) ^ k := by
        field_simp [h2k_pos.ne']; ring
      linarith
    have hpow_lt : 1 / (2 : ℝ) ^ k < (2 : ℝ) ^ (1 - (k : ℤ)) := by
      rw [show (1 : ℝ) / (2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℤ)) by rw [zpow_neg, zpow_natCast, one_div]]
      exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    linarith

/-- Pure-kernel `decide` certificate eliminating ALL `2 ≤ k ≤ 7` for `7x + 1` (and isolating `(1, 3)`). -/
private theorem sevenX_small_k_plus_check :
    ∀ k : Fin 8, 1 ≤ k.val → ∀ S : Fin 23,
      7 ^ k.val < 2 ^ S.val →
      (7 ^ k.val - 2 ^ k.val) % (5 * (2 ^ S.val - 7 ^ k.val)) = 0 →
      k.val = 1 ∧ S.val = 3 := by
  decide

/-- Pure-kernel `decide` certificate eliminating ALL `1 ≤ k ≤ 7` for `7x - 1` (ZERO solutions!). -/
private theorem sevenX_small_k_minus_check :
    ∀ k : Fin 8, 1 ≤ k.val → ∀ S : Fin 23,
      2 ^ S.val < 7 ^ k.val →
      (7 ^ k.val - 2 ^ k.val) % (5 * (7 ^ k.val - 2 ^ S.val)) ≠ 0 := by
  decide

/-- **Part 4A Main Theorem (`sevenPlusOne_complete_one_cycle_classification`)**:
Complete unconditional classification of ALL positive `1`-cycles of `7x + 1`:
`(k, S, x0)` is a positive `1`-cycle of `7x + 1` if and only if `(k, S, x0) = (1, 3, 1)` (`{1, 4, 2}` ONLY). -/
theorem sevenPlusOne_complete_one_cycle_classification (k S x0 : ℕ) :
    IsSevenOneCycle 1 k S x0 ↔ k = 1 ∧ S = 3 ∧ x0 = 1 := by
  constructor
  · intro hcyc
    have hk1 : 1 ≤ k := hcyc.2.1
    have hx0 : 1 ≤ x0 := hcyc.1
    -- Eliminate all k ≥ 7 immediately via Part 3 + Farey brackets!
    have hk_le6 : k ≤ 6 := by
      by_contra hge7
      have hk7 : 7 ≤ k := by omega
      have hlt := sevenOneCycle_abs_linear_form_lt (Or.inl rfl) hcyc (Or.inr (by omega))
      have hgt := log2357_linear_form_gt_two_pow_ge7 hk7 S
      linarith
    -- For 1 ≤ k ≤ 6, deduce 7^k < 2^S, S ≤ 22, and apply pure-kernel `decide`!
    rcases sevenOneCycle_diophantine (Or.inl rfl) hcyc with ⟨hdioph, _, _⟩
    simp only [one_mul] at hdioph
    have h7lt2k : 2 ^ k < 7 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
    have h7lt2S : 7 ^ k < 2 ^ S := by
      have hZ : (0 : ℤ) < 5 * ((2 : ℤ) ^ S - (7 : ℤ) ^ k) * (x0 : ℤ) := by
        rw [hdioph]
        have : ((2 ^ k : ℕ) : ℤ) < ((7 ^ k : ℕ) : ℤ) := Int.ofNat_lt.mpr h7lt2k
        push_cast at this; linarith
      have hdiff : (0 : ℤ) < (2 : ℤ) ^ S - (7 : ℤ) ^ k := by nlinarith
      have hZ2 : ((7 ^ k : ℕ) : ℤ) < ((2 ^ S : ℕ) : ℤ) := by push_cast; linarith
      exact Int.ofNat_lt.mp hZ2
    have hdiophN : 5 * (2 ^ S - 7 ^ k) * x0 = 7 ^ k - 2 ^ k := by
      have hZ : ((5 * (2 ^ S - 7 ^ k) * x0 : ℕ) : ℤ) = ((7 ^ k - 2 ^ k : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt h7lt2S),
            Nat.cast_sub (le_of_lt h7lt2k)]
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdioph
      exact Int.ofNat.inj hZ
    have hS_lt23 : S < 23 := by
      by_contra hS23
      have hS_ge : 23 ≤ S := by omega
      have h2_23 : 2 ^ 23 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS_ge
      have h7_le : 7 ^ k ≤ 7 ^ 6 := Nat.pow_le_pow_right (by decide) hk_le6
      have h5le : 5 * (2 ^ S - 7 ^ k) ≤ 7 ^ k - 2 ^ k := by
        calc 5 * (2 ^ S - 7 ^ k) = 5 * (2 ^ S - 7 ^ k) * 1 := (Nat.mul_one _).symm
          _ ≤ 5 * (2 ^ S - 7 ^ k) * x0 := Nat.mul_le_mul_left _ hx0
          _ = 7 ^ k - 2 ^ k := hdiophN
      have hsub1 : 2 ^ 23 - 7 ^ 6 ≤ 2 ^ S - 7 ^ k := by
        calc 2 ^ 23 - 7 ^ 6 ≤ 2 ^ S - 7 ^ 6 := Nat.sub_le_sub_right h2_23 _
          _ ≤ 2 ^ S - 7 ^ k := Nat.sub_le_sub_left h7_le _
      have hsub2 : 7 ^ k - 2 ^ k ≤ 7 ^ 6 := le_trans (Nat.sub_le _ _) h7_le
      omega
    have hmod0 : (7 ^ k - 2 ^ k) % (5 * (2 ^ S - 7 ^ k)) = 0 := by
      rw [← hdiophN, Nat.mul_mod_right]
    have ⟨hk_eq, hS_eq⟩ := sevenX_small_k_plus_check ⟨k, by omega⟩ hk1 ⟨S, hS_lt23⟩ h7lt2S hmod0
    subst hk_eq; subst hS_eq
    norm_num at hdiophN
    exact ⟨rfl, rfl, by omega⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨0, by decide⟩
    · intro j hj1 hj2
      have hcases : j = 1 ∨ j = 2 := by omega
      rcases hcases with rfl | rfl
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
    · decide

/-- **Part 4B Main Theorem (`sevenMinusOne_no_positive_one_cycle`)**:
Complete unconditional classification of ALL positive `1`-cycles of `7x - 1`:
THERE ARE ZERO POSITIVE `1`-CYCLES OF `7x - 1` IN ALL OF `ℕ^+`! -/
theorem sevenMinusOne_no_positive_one_cycle (k S x0 : ℕ) :
    ¬ IsSevenOneCycle (-1) k S x0 := by
  intro hcyc
  have hk1 : 1 ≤ k := hcyc.2.1
  -- Eliminate all k ≥ 7 immediately via Part 3 + Farey brackets!
  have hk_le6 : k ≤ 6 := by
    by_contra hge7
    have hk7 : 7 ≤ k := by omega
    have hlt := sevenOneCycle_abs_linear_form_lt (Or.inr rfl) hcyc (Or.inl rfl)
    have hgt := log2357_linear_form_gt_two_pow_ge7 hk7 S
    linarith
  -- For 1 ≤ k ≤ 6, deduce 2^S < 7^k, S < 23, and apply pure-kernel `decide`!
  rcases sevenOneCycle_diophantine (Or.inr rfl) hcyc with ⟨hdioph, _, _⟩
  have h7lt2k : 2 ^ k < 7 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
  have h2Slt7 : 2 ^ S < 7 ^ k := by
    have hZ : 5 * ((7 : ℤ) ^ k - (2 : ℤ) ^ S) * (x0 : ℤ) = (7 : ℤ) ^ k - (2 : ℤ) ^ k := by linarith
    have hpos : (0 : ℤ) < 5 * ((7 : ℤ) ^ k - (2 : ℤ) ^ S) * (x0 : ℤ) := by
      rw [hZ]
      have : ((2 ^ k : ℕ) : ℤ) < ((7 ^ k : ℕ) : ℤ) := Int.ofNat_lt.mpr h7lt2k
      push_cast at this; linarith
    have hx0 : 1 ≤ x0 := hcyc.1
    have hdiff : (0 : ℤ) < (7 : ℤ) ^ k - (2 : ℤ) ^ S := by nlinarith
    have hZ2 : ((2 ^ S : ℕ) : ℤ) < ((7 ^ k : ℕ) : ℤ) := by push_cast; linarith
    exact Int.ofNat_lt.mp hZ2
  have hdiophN : 5 * (7 ^ k - 2 ^ S) * x0 = 7 ^ k - 2 ^ k := by
    have hZ : ((5 * (7 ^ k - 2 ^ S) * x0 : ℕ) : ℤ) = ((7 ^ k - 2 ^ k : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt h2Slt7),
          Nat.cast_sub (le_of_lt h7lt2k)]
      push_cast; linarith
    exact Int.ofNat.inj hZ
  have hS_lt23 : S < 23 := by
    by_contra hS23
    have hS_ge : 23 ≤ S := by omega
    have h2_23 : 2 ^ 23 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS_ge
    have h7_le : 7 ^ k ≤ 7 ^ 6 := Nat.pow_le_pow_right (by decide) hk_le6
    omega
  have hmod0 : (7 ^ k - 2 ^ k) % (5 * (7 ^ k - 2 ^ S)) = 0 := by
    rw [← hdiophN, Nat.mul_mod_right]
  exact sevenX_small_k_minus_check ⟨k, by omega⟩ hk1 ⟨S, hS_lt23⟩ h2Slt7 hmod0

end Part4FareyAndSevenXOneCycles

/-!
## Part 5: Master Capstone — Zero-PNT `{1, log 2, log 3, log 5, log 7}` Smooth Rhin Integral & Complete `7x ± 1` `1`-Cycle Classification
-/

section Part5MasterCapstone

/-- **Master Capstone (`effective_log2357_and_seven_x_one_cycles_master`)**:
Unifies the entire zero-PNT 5-node smooth Rhin theory and complete `7x ± 1` positive `1`-cycle classification:
1. Exact `5 × 5` non-vanishing `IsUnit (log2357Mat n).det` for all `n ≥ 1`,
2. Exact zero-extra-denominator `2520`-scale `p`-adic clearing `lcm(1..227n) * P_{n, s, j} ∈ ℤ`,
3. Global peak bound `|Q_base(w)| / w^227 ≤ exp(-227 * 1.04914)` on `[56, 72]`,
4. Unconditional ZERO-PNT effective linear form `exp(-16100) * k^(-1990) ≤ |S log 2 - k log 7|`,
5. Explicit Diophantine cutoff `K_max(7) = 56000`: `∀ k ≥ 56000, 2^(1 - k) < |S log 2 - k log 7|`,
6. Unconditional `ℚ`-linear independence of `{1, log 2, log 3, log 5, log 7}`,
7. Certified Report BN Farey bracket (`19 ≤ k ≤ 46852`) & extended Farey bracket (`19 ≤ k ≤ 58708`),
8. Complete unconditional classification of ALL positive `1`-cycles of `7x + 1` (`{1, 4, 2}` ONLY),
9. Complete unconditional non-existence of positive `1`-cycles of `7x - 1` (`∅` in all of `ℕ^+`). -/
theorem effective_log2357_and_seven_x_one_cycles_master :
    (∀ n : ℕ, 1 ≤ n → IsUnit (log2357Mat n).det) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ (s : Fin 5) (j : Fin 4),
      ∃ z : ℤ, ((log2357Lcm (227 * n) : ℕ) : ℚ) * log2357RatPart n s j = (z : ℚ)) ∧
    (∀ w : ℝ, 56 ≤ w → w ≤ 72 →
      |log2357QBaseReal w| / w ^ 227 ≤ Real.exp (-(227 * (104914 / 100000 : ℝ)))) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ S : ℕ,
      Real.exp (-16100) * (k : ℝ) ^ (-(1990 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7|) ∧
    (∀ k : ℕ, 56000 ≤ k → ∀ S : ℕ,
      (2 : ℝ) ^ (1 - (k : ℤ)) < |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7|) ∧
    (∀ a0 a2 a3 a5 a7 : ℤ, (a0 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0 ∨ a5 ≠ 0 ∨ a7 ≠ 0) →
      (a0 : ℝ) + (a2 : ℝ) * Real.log 2 + (a3 : ℝ) * Real.log 3 +
        (a5 : ℝ) * Real.log 5 + (a7 : ℝ) * Real.log 7 ≠ 0) ∧
    (∀ k : ℕ, 19 ≤ k → k ≤ 46852 → ∀ S : ℕ,
      (2 : ℝ) ^ (1 - (k : ℤ)) < |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7|) ∧
    (∀ k : ℕ, 19 ≤ k → k ≤ 58708 → ∀ S : ℕ,
      (2 : ℝ) ^ (1 - (k : ℤ)) < |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 7|) ∧
    (∀ k S x0 : ℕ, IsSevenOneCycle 1 k S x0 ↔ k = 1 ∧ S = 3 ∧ x0 = 1) ∧
    (∀ k S x0 : ℕ, ¬ IsSevenOneCycle (-1) k S x0) :=
  ⟨fun _ hn => log2357_mat5_isUnit_det hn,
   fun _ hn s j => log2357_lcm_mul_ratPart_int hn s j,
   fun _ hw1 hw2 => log2357_QBase_peak_bound hw1 hw2,
   fun _ hk S => log2357_effective_linear_form_log2_log7 hk S,
   fun _ hk S => log2357_cutoff_56000 hk S,
   fun a0 a2 a3 a5 a7 hne => log2357_linear_independent_Q a0 a2 a3 a5 a7 hne,
   fun _ hk1 hk2 S => log2357_farey_elim_report_BN_19_46852 hk1 hk2 S,
   fun _ hk1 hk2 S => log2357_farey_elim_19_58708 hk1 hk2 S,
   sevenPlusOne_complete_one_cycle_classification,
   sevenMinusOne_no_positive_one_cycle⟩

end Part5MasterCapstone

end
