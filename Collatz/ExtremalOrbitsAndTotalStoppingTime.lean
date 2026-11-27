module

public import Collatz.Basic
public import Collatz.Coalescence
public import Collatz.PredecessorTree
public import Collatz.KrasikovCert13
public import Collatz.StoppingTimePowerSaving

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Collatz Orbits, Quantitative Total Stopping-Time Lower Bounds, and Dense Arbitrary Stopping Times

This standalone module formalizes four quantitative families of unconditional theorems on
Collatz orbit growth, total stopping times, and finite stopping-time tail densities:

1. **Unconditional Quantitative Applegate–Lagarias Lower Bounds on `totalStoppingTime`**:
   Combining the `mod 54` predecessor-tree upper bound `|stdPredSet k| ≤ 43 · (9/7)^k` from
   `Collatz.PredecessorTree` with the `X^{43/50}` (`γ = 0.86`) `ReachesOne` lower bound from
   `Collatz.KrasikovCert13`, since `(17/5) · log(9/7) < 43/50`, we prove that at least
   `c · X^{43/50}` integers `n ∈ [1, X]` satisfy BOTH `ReachesOne n` AND
   `(17/5) · log n ≤ totalStoppingTime n`.
   - **Arbitrary Arithmetic Progression Upgrade**: Using `CycleFree 8`,
     `piStarNoThree_lower_bound_cycleFree_086`, and `monks_odd_modulus_affine_family`, we first
     establish `#{n ∈ [1, X] | ReachesOne (A + B * n)} ≥ c · X^{43/50}` for EVERY `A : ℕ` and
     EVERY `B ≥ 1` (zero coprimality hypotheses), and then lift the `(17/5) · log(A + B * n)`
     total-stopping-time lower bound to every AP `A + B ℕ`.
   - **Compressed Counterpart**: Using `|compPredSet k| ≤ 8 · (7/5)^k` and
     `(5/2) · log(7/5) < 43/50`, we define `compTotalStoppingTime` and prove that at least
     `c · X^{43/50}` integers `n ∈ [1, X]` satisfy `ReachesOne n` and
     `(5/2) · log n ≤ compTotalStoppingTime n` (both globally and on every AP `A + B ℕ`).

2. **Exact Universal Lower Bounds on `totalStoppingTime` and Exact Extremal Equalities**:
   - For every `n ≥ 1` with `ReachesOne n`: `Nat.log 2 n ≤ totalStoppingTime n` and
     `Real.log n / Real.log 2 ≤ totalStoppingTime n`, with **exact equality**
     `(1 ≤ n ∧ ReachesOne n ∧ totalStoppingTime n = Nat.log 2 n) ↔ ∃ k, n = 2 ^ k`.
   - For every odd `n ≥ 3` with `ReachesOne n`:
     `1 + Nat.log 2 (3 * n + 1) ≤ totalStoppingTime n` and
     `1 + Real.log (3 * n + 1) / Real.log 2 ≤ totalStoppingTime n`, with **exact equality**
     `(3 ≤ n ∧ Odd n ∧ ReachesOne n ∧ totalStoppingTime n = 1 + Nat.log 2 (3 * n + 1)) ↔
       ∃ r ≥ 2, 3 * n + 1 = 4 ^ r` (`5, 21, 85, 341, ...`).
   - **Exact `(o, e)` Parity-Count Lower Bound**: tracking `stdOddCount L n` and `stdEvenCount L n`,
     we prove `3 ^ o * n < 2 ^ e` whenever `collatzIter L n = 1` and `1 ≤ o`, yielding the sharp
     strict bound `o · (1 + log 3 / log 2) + log n / log 2 < L` (and for `totalStoppingTime n`
     for every non-power-of-two `ReachesOne` integer `n`).

3. **Exact Mersenne `2^k · m - 1` Maximum-Ascent, Global `k`-Step Extremality, and
   Super-Linear `n^{log₂ 3}` Peak Excursion**:
   - Exact closed forms `compIter k (2^k * m - 1) = 3^k * m - 1` and
     `collatzIter (2 * k) (2^k * m - 1) = 3^k * m - 1` for all `k : ℕ`, `m ≥ 1`.
   - Exact global `k`-step upper bound `(compIter k n : ℝ) ≤ (3/2)^k · (n + 1) - 1` with
     **exact equality characterization** `↔ n % 2^k = 2^k - 1`.
   - Exact Mersenne power identity `(collatzIter (2*k) (2^k - 1) : ℝ) + 1 = ((2^k - 1 : ℝ) + 1)^{log₂ 3}`,
     yielding super-linear peak excursion `C · n^{log₂ 3 - ε} ≤ collatzIter t n` for every
     `C : ℝ`, `ε > 0`, and unbounded multiplicative peak ratio `C · n ≤ collatzIter t n`.

4. **Arbitrarily Large Verified Finite Stopping Times With Exact Positive Natural Density `2^{-K}`**:
   - Every `n ≥ 2` with `n % 2^K = 2^K - 1` and `HasFiniteStoppingTime n` satisfies
     `K < stoppingTime n`.
   - Combining exact arithmetic-progression counting with the `O(X^{19/20})` exceptional-set
     power-saving bound `card_not_hasFiniteStoppingTime_le` from `Collatz.StoppingTimePowerSaving`,
     we prove that `{n | 2 ≤ n ∧ n % 2^K = 2^K - 1 ∧ HasFiniteStoppingTime n}` has **exact
     natural density `2^{-K}`** (`Tendsto` of `natRatio`, plus quantitative `O(N^{-1/20})` rate).
   - Consequently, `{n | 2 ≤ n ∧ HasFiniteStoppingTime n ∧ K < stoppingTime n}` has
     `lowerNatDensity ≥ 2^{-K} > 0` and is infinite for every `K ≥ 1`.
-/

@[expose] public section

/-!
## 1. Unconditional Quantitative Applegate–Lagarias Lower Bounds on `totalStoppingTime`
-/

section QuantitativeTotalStoppingTime

open scoped Classical

/-- Elementary Taylor bound `Real.log (9 / 7) < 43 / 170` via `1 + x + x^2/2 + x^3/6 ≤ exp x`. -/
theorem log_nine_div_seven_lt : Real.log ((9 : ℝ) / 7) < (43 : ℝ) / 170 := by
  have hsum : ∑ i ∈ Finset.range 4, ((43 : ℝ) / 170) ^ i / (i.factorial : ℝ) ≤
      Real.exp ((43 : ℝ) / 170) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hlt : ((9 : ℝ) / 7) < ∑ i ∈ Finset.range 4, ((43 : ℝ) / 170) ^ i / (i.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hexp : ((9 : ℝ) / 7) < Real.exp ((43 : ℝ) / 170) := lt_of_lt_of_le hlt hsum
  calc Real.log ((9 : ℝ) / 7)
      < Real.log (Real.exp ((43 : ℝ) / 170)) := Real.log_lt_log (by norm_num) hexp
    _ = (43 : ℝ) / 170 := Real.log_exp _

/-- Sharp exponent separation `(17 / 5) * log (9 / 7) < 43 / 50`. -/
theorem mul_log_nine_div_seven_lt :
    ((17 : ℝ) / 5) * Real.log ((9 : ℝ) / 7) < (43 : ℝ) / 50 := by
  have h := log_nine_div_seven_lt
  linarith

/-- Elementary Taylor bound `Real.log (7 / 5) < 43 / 125` via `1 + x + x^2/2 ≤ exp x`. -/
theorem log_seven_div_five_lt : Real.log ((7 : ℝ) / 5) < (43 : ℝ) / 125 := by
  have hsum : ∑ i ∈ Finset.range 3, ((43 : ℝ) / 125) ^ i / (i.factorial : ℝ) ≤
      Real.exp ((43 : ℝ) / 125) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 3
  have hlt : ((7 : ℝ) / 5) < ∑ i ∈ Finset.range 3, ((43 : ℝ) / 125) ^ i / (i.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hexp : ((7 : ℝ) / 5) < Real.exp ((43 : ℝ) / 125) := lt_of_lt_of_le hlt hsum
  calc Real.log ((7 : ℝ) / 5)
      < Real.log (Real.exp ((43 : ℝ) / 125)) := Real.log_lt_log (by norm_num) hexp
    _ = (43 : ℝ) / 125 := Real.log_exp _

/-- Sharp compressed exponent separation `(5 / 2) * log (7 / 5) < 43 / 50`. -/
theorem mul_log_seven_div_five_lt :
    ((5 : ℝ) / 2) * Real.log ((7 : ℝ) / 5) < (43 : ℝ) / 50 := by
  have h := log_seven_div_five_lt
  linarith

private theorem geom_sum_mul_sub_one (r : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, r ^ k) * (r - 1) = r ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

private theorem geom_sum_le_of_one_lt {r : ℝ} (hr : 1 < r) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), r ^ k ≤ (r / (r - 1)) * r ^ K := by
  have hr1 : 0 < r - 1 := by linarith
  have hgs := geom_sum_mul_sub_one r (K + 1)
  have hle : (∑ k ∈ Finset.range (K + 1), r ^ k) * (r - 1) ≤ r ^ (K + 1) := by
    rw [hgs]; linarith
  rw [show (r / (r - 1)) * r ^ K = r ^ (K + 1) / (r - 1) by rw [pow_succ']; ring]
  exact (le_div_iff₀ hr1).mpr hle

/-- Cumulative standard predecessor-tree upper bound:
`|(stdPredCumulative K)| ≤ 200 * (9 / 7) ^ K` for every `K : ℕ`. -/
theorem stdPredCumulative_card_upper (K : ℕ) :
    ((stdPredCumulative K).card : ℝ) ≤ 200 * ((9 : ℝ) / 7) ^ K := by
  rw [stdPredCumulative_card_eq_sum]
  push_cast
  calc ∑ k ∈ Finset.range (K + 1), ((stdPredSet k).card : ℝ)
      ≤ ∑ k ∈ Finset.range (K + 1), 43 * ((9 : ℝ) / 7) ^ k :=
        Finset.sum_le_sum fun k _ => stdPredSet_card_upper_mod54 k
    _ = 43 * ∑ k ∈ Finset.range (K + 1), ((9 : ℝ) / 7) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ 43 * ((((9 : ℝ) / 7) / ((9 : ℝ) / 7 - 1)) * ((9 : ℝ) / 7) ^ K) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_of_one_lt (by norm_num) K) (by norm_num)
    _ = ((387 : ℝ) / 2) * ((9 : ℝ) / 7) ^ K := by ring
    _ ≤ 200 * ((9 : ℝ) / 7) ^ K :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Cumulative compressed predecessor-tree upper bound:
`|(compPredCumulative K)| ≤ 28 * (7 / 5) ^ K` for every `K : ℕ`. -/
theorem compPredCumulative_card_upper (K : ℕ) :
    ((compPredCumulative K).card : ℝ) ≤ 28 * ((7 : ℝ) / 5) ^ K := by
  rw [compPredCumulative_card_eq_sum]
  push_cast
  calc ∑ k ∈ Finset.range (K + 1), ((compPredSet k).card : ℝ)
      ≤ ∑ k ∈ Finset.range (K + 1), 8 * ((7 : ℝ) / 5) ^ k :=
        Finset.sum_le_sum fun k _ => compPredSet_card_upper_mod27 k
    _ = 8 * ∑ k ∈ Finset.range (K + 1), ((7 : ℝ) / 5) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ 8 * ((((7 : ℝ) / 5) / ((7 : ℝ) / 5 - 1)) * ((7 : ℝ) / 5) ^ K) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_of_one_lt (by norm_num) K) (by norm_num)
    _ = 28 * ((7 : ℝ) / 5) ^ K := by ring

private theorem pow_floor_mul_log_le_rpow {r α Y : ℝ}
    (hr : 1 < r) (hα : 0 ≤ α) (hY : 1 ≤ Y) :
    r ^ (Nat.floor (α * Real.log Y)) ≤ Y ^ (α * Real.log r) := by
  have hr_pos : 0 < r := by linarith
  have hY_pos : 0 < Y := by linarith
  have hlogr_nn : 0 ≤ Real.log r := Real.log_nonneg hr.le
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hfl : ((Nat.floor (α * Real.log Y) : ℕ) : ℝ) ≤ α * Real.log Y :=
    Nat.floor_le (mul_nonneg hα hlogY_nn)
  rw [← Real.rpow_natCast r (Nat.floor (α * Real.log Y)),
      Real.rpow_def_of_pos hr_pos, Real.rpow_def_of_pos hY_pos]
  apply Real.exp_le_exp.mpr
  calc Real.log r * ((Nat.floor (α * Real.log Y) : ℕ) : ℝ)
      ≤ Real.log r * (α * Real.log Y) := mul_le_mul_of_nonneg_left hfl hlogr_nn
    _ = Real.log Y * (α * Real.log r) := by ring

private theorem exists_rpow_le_rpow_of_lt {A c β γ : ℝ}
    (hc : 0 < c) (hβγ : β < γ) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → A * (X : ℝ) ^ β ≤ c * (X : ℝ) ^ γ := by
  have hδ : 0 < γ - β := sub_pos.mpr hβγ
  let M : ℝ := max 1 (A / c)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let X₀ : ℕ := max 1 (Nat.ceil (M ^ (1 / (γ - β))))
  refine ⟨X₀, le_max_left _ _, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge : M ^ (1 / (γ - β)) ≤ (X : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hX)
  have hM_le_Xδ : M ≤ (X : ℝ) ^ (γ - β) := by
    have hpow := Real.rpow_le_rpow (by positivity) hX_ge hδ.le
    rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
    exact hpow
  have hAc_le : A / c ≤ (X : ℝ) ^ (γ - β) := le_trans (le_max_right _ _) hM_le_Xδ
  have hA_le : A ≤ c * (X : ℝ) ^ (γ - β) := by
    have h := (div_le_iff₀ hc).mp hAc_le
    linarith
  have hXβ_pos : 0 ≤ (X : ℝ) ^ β := Real.rpow_nonneg hX_pos.le β
  have hmul := mul_le_mul_of_nonneg_right hA_le hXβ_pos
  have hadd : (X : ℝ) ^ (γ - β) * (X : ℝ) ^ β = (X : ℝ) ^ γ := by
    rw [← Real.rpow_add hX_pos, sub_add_cancel]
  calc A * (X : ℝ) ^ β
      ≤ c * (X : ℝ) ^ (γ - β) * (X : ℝ) ^ β := hmul
    _ = c * ((X : ℝ) ^ (γ - β) * (X : ℝ) ^ β) := by ring
    _ = c * (X : ℝ) ^ γ := by rw [hadd]

/-- **Unconditional Quantitative Applegate–Lagarias Lower Bound on `totalStoppingTime`**:
there exist `c > 0` and `X₀ : ℕ` such that for all `X ≥ X₀`, at least `c · X^{43/50}`
integers `n ∈ [1, X]` satisfy BOTH `ReachesOne n` AND `(17 / 5) · log n ≤ totalStoppingTime n`. -/
theorem exists_many_reachesOne_large_totalStoppingTime :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter
          (fun n : ℕ => ReachesOne n ∧
            ((17 : ℝ) / 5) * Real.log (n : ℝ) ≤ (totalStoppingTime n : ℝ))).card : ℝ) := by
  let c₀ : ℝ := (1000 : ℝ) / (32 * 217621)
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; norm_num
  have hlt_exp : ((17 : ℝ) / 5) * Real.log ((9 : ℝ) / 7) < (43 : ℝ) / 50 :=
    mul_log_nine_div_seven_lt
  rcases exists_rpow_le_rpow_of_lt (A := 200) (c := c₀ / 2)
      (β := ((17 : ℝ) / 5) * Real.log ((9 : ℝ) / 7)) (γ := (43 : ℝ) / 50)
      (by positivity) hlt_exp with ⟨X₀, hX₀1, hsmall⟩
  refine ⟨c₀ / 2, by positivity, X₀, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans hX₀1 hX
  let K : ℕ := Nat.floor (((17 : ℝ) / 5) * Real.log (X : ℝ))
  have hsub : (Finset.Icc 1 X).filter ReachesOne ⊆
      (Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne n ∧
        ((17 : ℝ) / 5) * Real.log (n : ℝ) ≤ (totalStoppingTime n : ℝ)) ∪
      stdPredCumulative K := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnX⟩, hreach⟩
    rw [Finset.mem_union]
    by_cases hle : totalStoppingTime n ≤ K
    · right
      rw [mem_stdPredCumulative_iff]
      refine ⟨totalStoppingTime n, hle, ?_⟩
      unfold totalStoppingTime
      rw [dite_eq_left hreach]
      exact Nat.find_spec hreach
    · left
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hn1, hnX⟩, hreach, ?_⟩
      have hK_lt : ((17 : ℝ) / 5) * Real.log (X : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hn1) (by exact_mod_cast hnX)
      have hK1_le : (K : ℝ) + 1 ≤ (totalStoppingTime n : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ totalStoppingTime n)
      linarith
  have hcard : reachesOneCount X ≤
      ((Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne n ∧
        ((17 : ℝ) / 5) * Real.log (n : ℝ) ≤ (totalStoppingTime n : ℝ))).card +
      (stdPredCumulative K).card := by
    unfold reachesOneCount
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcardR : (reachesOneCount X : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne n ∧
        ((17 : ℝ) / 5) * Real.log (n : ℝ) ≤ (totalStoppingTime n : ℝ))).card : ℝ) +
      ((stdPredCumulative K).card : ℝ) := by exact_mod_cast hcard
  have hlb : c₀ * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachesOneCount X : ℝ) :=
    reachesOneCount_crisp_lower_bound_086 X hX1
  have hub : ((stdPredCumulative K).card : ℝ) ≤
      200 * (X : ℝ) ^ (((17 : ℝ) / 5) * Real.log ((9 : ℝ) / 7)) := by
    calc ((stdPredCumulative K).card : ℝ)
        ≤ 200 * ((9 : ℝ) / 7) ^ K := stdPredCumulative_card_upper K
      _ ≤ 200 * (X : ℝ) ^ (((17 : ℝ) / 5) * Real.log ((9 : ℝ) / 7)) :=
          mul_le_mul_of_nonneg_left
            (pow_floor_mul_log_le_rpow (by norm_num) (by norm_num) (by exact_mod_cast hX1))
            (by norm_num)
  have hub2 : ((stdPredCumulative K).card : ℝ) ≤ (c₀ / 2) * (X : ℝ) ^ ((43 : ℝ) / 50) :=
    le_trans hub (hsmall X hX)
  linarith

/-- Filter-atTop formulation of `exists_many_reachesOne_large_totalStoppingTime`. -/
theorem exists_many_reachesOne_large_totalStoppingTime_atTop :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter
          (fun n : ℕ => ReachesOne n ∧
            ((17 : ℝ) / 5) * Real.log (n : ℝ) ≤ (totalStoppingTime n : ℝ))).card : ℝ) := by
  rcases exists_many_reachesOne_large_totalStoppingTime with ⟨c, hc, X₀, hX₀⟩
  exact ⟨c, hc, Filter.eventually_atTop.mpr ⟨X₀, hX₀⟩⟩

private theorem exists_pow_two_mul_odd_ext {B : ℕ} (hB : 1 ≤ B) :
    ∃ e m : ℕ, 2 ^ e * m = B ∧ m % 2 = 1 := by
  induction B using Nat.strongRecOn with
  | ind n ih =>
    by_cases hpar : n % 2 = 0
    · rcases ih (n / 2) (by omega) (by omega) with ⟨e, m, hmul, hm⟩
      exact ⟨e + 1, m, by rw [pow_succ', mul_assoc, hmul]; omega, hm⟩
    · exact ⟨0, n, by simp, by omega⟩

/-- The convergent seed `8` is cycle-free (its orbit reaches `1` without revisiting `8`). -/
theorem cycleFree_eight : CycleFree 8 := fun j hj =>
  compIter_ne_self_of_reachesOne (by decide) (by simpa using reachesOne_pow_two 3) hj

/-- **Unconditional `X^{43/50}` (`γ = 0.86`) `ReachesOne` Lower Bound on EVERY Arithmetic
Progression `A + B ℕ`**: for every `A : ℕ` and every `B ≥ 1` (zero coprimality conditions),
there exist `c > 0` and `X₀ : ℕ` such that for all `X ≥ X₀`,
`c · X^{43/50} ≤ #{n ∈ [1, X] | ReachesOne (A + B * n)}`. -/
theorem reachesOneCount_ap_lower_bound_086 (A B : ℕ) (hB : 1 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne (A + B * n))).card : ℝ) := by
  have hReaches8 : ReachesOne 8 := by simpa using reachesOne_pow_two 3
  rcases exists_pow_two_mul_odd_ext hB with ⟨e, B_odd, hB_eq, hB_odd_m2⟩
  set A₁ := compIter e A
  set M := 3 ^ compOddCount e A * B_odd
  have hM_odd : M % 2 = 1 := by
    have h3 : 3 ^ compOddCount e A % 2 = 1 := by
      induction compOddCount e A with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    dsimp only [M]; rw [Nat.mul_mod, h3, hB_odd_m2]
  set g := M.factorization 3
  set Q := M / 3 ^ g
  set E_Q := Q.totient
  set v := E_Q.factorization 3
  set s := (v + 1 + Q) * E_Q
  set M_tot := 3 ^ s * M
  have hM_tot_pos : 1 ≤ M_tot := by
    have hM1 : 1 ≤ M := by omega
    exact Nat.mul_pos (Nat.pow_pos (by decide)) hM1
  let U : Finset ℕ := (Finset.range M_tot).filter (fun z₀ : ℕ => z₀ % 3 ≠ 0)
  have hU_le : U.card ≤ M_tot :=
    le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
  have hfam_raw := monks_odd_modulus_affine_family A₁ M hM_odd
  let N_fn : ℕ → ℕ := fun z₀ =>
    if hz : z₀ % 3 ≠ 0 then Classical.choose (hfam_raw z₀ hz) else 0
  let cv_fn : ℕ → ℕ := fun z₀ =>
    if hz : z₀ % 3 ≠ 0 then Classical.choose (Classical.choose_spec (hfam_raw z₀ hz)) else 0
  have hfam_spec : ∀ z₀ : ℕ, z₀ % 3 ≠ 0 →
      cv_fn z₀ + 3 ^ s * A₁ < 2 ^ N_fn z₀ ∧
      ∀ z : ℕ, 1 ≤ z → z % M_tot = z₀ % M_tot →
        let t := (2 ^ N_fn z₀ * z - (cv_fn z₀ + 3 ^ s * A₁)) / M_tot
        1 ≤ t ∧ t ≤ 2 ^ N_fn z₀ * z ∧
        M_tot * t + (cv_fn z₀ + 3 ^ s * A₁) = 2 ^ N_fn z₀ * z ∧
        compIter (N_fn z₀) (A₁ + M * t) = z := by
    intro z₀ hz₀
    have hsp := Classical.choose_spec (Classical.choose_spec (hfam_raw z₀ hz₀))
    simpa [N_fn, cv_fn, hz₀] using hsp
  let C_max : ℕ := U.sup (fun z₀ => 2 ^ N_fn z₀) + 1
  have hCmax_pos : 1 ≤ C_max := Nat.succ_pos _
  have hpow_le_Cmax : ∀ z₀ ∈ U, 2 ^ N_fn z₀ ≤ C_max := fun z₀ hz₀ =>
    le_trans (Finset.le_sup (f := fun z₀ => 2 ^ N_fn z₀) hz₀) (Nat.le_succ _)
  let X₀ : ℕ := max (2 * C_max) (C_max * 8 + C_max)
  let c : ℝ := ((1000 : ℝ) / (4 * 217621)) /
    ((M_tot : ℝ) * (2 * (C_max : ℝ) * (8 : ℝ)) ^ ((43 : ℝ) / 50))
  have hc_pos : 0 < c := by
    have hMtotR : (0 : ℝ) < (M_tot : ℝ) := Nat.cast_pos.mpr hM_tot_pos
    have hCmaxR : (0 : ℝ) < (C_max : ℝ) := Nat.cast_pos.mpr hCmax_pos
    dsimp only [c]; positivity
  refine ⟨c, hc_pos, X₀, fun X hX => ?_⟩
  have hX_2C : 2 * C_max ≤ X := le_trans (le_max_left _ _) hX
  have hX_C8 : C_max * 8 + C_max ≤ X := le_trans (le_max_right _ _) hX
  set Y : ℕ := X / C_max
  have h8_le_Y : 8 ≤ Y := Nat.le_div_iff_mul_le hCmax_pos |>.mpr (by rw [mul_comm]; omega)
  have hY_ge2 : 2 ≤ Y := Nat.le_div_iff_mul_le hCmax_pos |>.mpr hX_2C
  have hCY_le_X : C_max * Y ≤ X := Nat.mul_div_le X C_max
  have hX_le_2CY : X ≤ 2 * C_max * Y := by
    have hdm : C_max * Y + X % C_max = X := Nat.div_add_mod X C_max
    have hml : X % C_max < C_max := Nat.mod_lt X hCmax_pos
    have h1 : C_max ≤ C_max * Y := Nat.le_mul_of_pos_right C_max (by omega)
    have h2 : C_max * Y + C_max * Y = 2 * C_max * Y := by ring
    omega
  have hpi_lb := piStarNoThree_lower_bound_cycleFree_086 8 (by decide) (by decide)
    cycleFree_eight (Y : ℝ) (by exact_mod_cast h8_le_Y)
  have hmaps_U : ∀ z ∈ piStarNoThreeSet 8 Y, z % M_tot ∈ U := by
    intro z hz
    simp only [piStarNoThreeSet, Finset.mem_filter] at hz
    simp only [U, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt z hM_tot_pos, ?_⟩
    have h3dvd : 3 ∣ M_tot := by
      have hs1 : 1 ≤ s := by
        have hM1 : 1 ≤ M := by omega
        have hMQ : 3 ^ g * Q = M := Nat.mul_div_cancel' (Nat.ordProj_dvd M 3)
        have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun hQ0 => by rw [hQ0, mul_zero] at hMQ; omega
        have hEQ1 : 1 ≤ E_Q := Nat.totient_pos.mpr hQ_pos
        exact Nat.mul_pos (by omega : 0 < v + 1 + Q) hEQ1
      exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) M
    rw [Nat.mod_mod_of_dvd z h3dvd]
    exact hz.2
  have hU_nonempty : U.Nonempty := by
    have hpos : 0 < (piStarNoThreeSet 8 Y).card := by
      have h0 : (0 : ℝ) < (piStarNoThree 8 Y : ℝ) := by
        have hlb_pos : (0 : ℝ) < (1000 : ℝ) / (4 * 217621) * ((Y : ℝ) / (8 : ℝ)) ^ ((43 : ℝ) / 50) := by
          have hYR : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        linarith
      exact Nat.cast_pos.mp h0
    rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
    exact ⟨z % M_tot, hmaps_U z hz⟩
  have hsum_fib : (piStarNoThreeSet 8 Y).card =
      ∑ z₀ ∈ U, ((piStarNoThreeSet 8 Y).filter (fun z : ℕ => z % M_tot = z₀)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps_U
  have hex_fib : ∃ z₀ ∈ U,
      (piStarNoThreeSet 8 Y).card ≤
        M_tot * ((piStarNoThreeSet 8 Y).filter (fun z : ℕ => z % M_tot = z₀)).card := by
    by_contra hlt_all
    push Not at hlt_all
    have hsum_lt :
        ∑ z₀ ∈ U, M_tot * ((piStarNoThreeSet 8 Y).filter (fun z : ℕ => z % M_tot = z₀)).card <
        ∑ _z₀ ∈ U, (piStarNoThreeSet 8 Y).card :=
      Finset.sum_lt_sum_of_nonempty hU_nonempty fun z₀ hz₀ => hlt_all z₀ hz₀
    rw [← Finset.mul_sum, ← hsum_fib, Finset.sum_const, smul_eq_mul] at hsum_lt
    have hle_mul : U.card * (piStarNoThreeSet 8 Y).card ≤ M_tot * (piStarNoThreeSet 8 Y).card :=
      Nat.mul_le_mul_right _ hU_le
    omega
  rcases hex_fib with ⟨z₀, hz₀U, hfib_ge⟩
  have hz₀_lt : z₀ < M_tot := Finset.mem_range.mp (Finset.mem_filter.mp hz₀U).1
  have hz₀_m3 : z₀ % 3 ≠ 0 := (Finset.mem_filter.mp hz₀U).2
  set F := (piStarNoThreeSet 8 Y).filter (fun z : ℕ => z % M_tot = z₀)
  let tMap : ℕ → ℕ := fun z => (2 ^ N_fn z₀ * z - (cv_fn z₀ + 3 ^ s * A₁)) / M_tot
  have hcard_le : F.card ≤ ((Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne (A + B * n))).card := by
    refine Finset.card_le_card_of_injOn tMap ?_ ?_
    · intro z hz
      simp only [F, piStarNoThreeSet, Finset.mem_coe, Finset.mem_filter] at hz
      have hz_pi := hz.1.1
      unfold piStarSet at hz_pi
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.floor_natCast] at hz_pi
      have hz1 : 1 ≤ z := hz_pi.1.1
      have hzY : z ≤ Y := hz_pi.1.2
      have hz_mod : z % M_tot = z₀ % M_tot := by rw [hz.2, Nat.mod_eq_of_lt hz₀_lt]
      rcases (hfam_spec z₀ hz₀_m3).2 z hz1 hz_mod with ⟨ht1, ht_le, _, hcompN⟩
      have ht_leX : tMap z ≤ X :=
        le_trans ht_le (le_trans (Nat.mul_le_mul (hpow_le_Cmax z₀ hz₀U) hzY) hCY_le_X)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨ht1, ht_leX⟩, ?_⟩
      have hcomp_e : compIter e (A + B * tMap z) = A₁ + M * tMap z := by
        have hBt : A + B * tMap z = A + 2 ^ e * (B_odd * tMap z) := by rw [← hB_eq]; ring
        rw [hBt]
        change (compStep^[e]) (A + 2 ^ e * (B_odd * tMap z)) = A₁ + M * tMap z
        rw [compIter_add_pow_two]
        dsimp only [A₁, M, compIter]; ring
      have hcomp_tot : compIter (N_fn z₀ + e) (A + B * tMap z) = z := by
        rw [compIter_add, hcomp_e, hcompN]
      rcases hz_pi.2 with ⟨j, hj, _⟩
      have hcomp_8 : compIter (j + (N_fn z₀ + e)) (A + B * tMap z) = 8 := by
        rw [compIter_add, hcomp_tot, hj]
      have hpos_val : 0 < A + B * tMap z := by
        have h1 : 1 ≤ B * tMap z := Nat.mul_pos hB ht1
        omega
      exact reachesOne_of_compIter hpos_val (hcomp_8.symm ▸ hReaches8)
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [F, piStarNoThreeSet, Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      have hz₁1 : 1 ≤ z₁ := by
        have h := hz₁.1.1; unfold piStarSet at h; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
      have hz₂1 : 1 ≤ z₂ := by
        have h := hz₂.1.1; unfold piStarSet at h; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
      have hm1 : z₁ % M_tot = z₀ % M_tot := by rw [hz₁.2, Nat.mod_eq_of_lt hz₀_lt]
      have hm2 : z₂ % M_tot = z₀ % M_tot := by rw [hz₂.2, Nat.mod_eq_of_lt hz₀_lt]
      have heq1 := ((hfam_spec z₀ hz₀_m3).2 z₁ hz₁1 hm1).2.2.1
      have heq2 := ((hfam_spec z₀ hz₀_m3).2 z₂ hz₂1 hm2).2.2.1
      dsimp only [tMap] at heq
      have h2N_eq : 2 ^ N_fn z₀ * z₁ = 2 ^ N_fn z₀ * z₂ := by
        rw [← heq1, ← heq2, heq]
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (N_fn z₀)) h2N_eq
  have hMtot_posR : (0 : ℝ) < (M_tot : ℝ) := Nat.cast_pos.mpr hM_tot_pos
  have hCmax_posR : (0 : ℝ) < (C_max : ℝ) := Nat.cast_pos.mpr hCmax_pos
  have hratio_ge : (X : ℝ) / (2 * (C_max : ℝ) * (8 : ℝ)) ≤ (Y : ℝ) / (8 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hXR : (X : ℝ) ≤ 2 * (C_max : ℝ) * (Y : ℝ) := by exact_mod_cast hX_le_2CY
    nlinarith only [hXR]
  have hrpow_ge : ((X : ℝ) / (2 * (C_max : ℝ) * (8 : ℝ))) ^ ((43 : ℝ) / 50) ≤
      ((Y : ℝ) / (8 : ℝ)) ^ ((43 : ℝ) / 50) :=
    Real.rpow_le_rpow (by positivity) hratio_ge (by norm_num)
  have hfib_geR : (piStarNoThree 8 (Y : ℝ) : ℝ) / (M_tot : ℝ) ≤ (F.card : ℝ) := by
    rw [div_le_iff₀ hMtot_posR, mul_comm]
    exact_mod_cast hfib_ge
  have hcard_leR : (F.card : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne (A + B * n))).card : ℝ) :=
    Nat.cast_le.mpr hcard_le
  have hstep1 : c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
      (1000 : ℝ) / (4 * 217621) * ((Y : ℝ) / (8 : ℝ)) ^ ((43 : ℝ) / 50) / (M_tot : ℝ) := by
    have hrew : c * (X : ℝ) ^ ((43 : ℝ) / 50) =
        (1000 : ℝ) / (4 * 217621) *
          ((X : ℝ) / (2 * (C_max : ℝ) * (8 : ℝ))) ^ ((43 : ℝ) / 50) / (M_tot : ℝ) := by
      dsimp only [c]
      rw [Real.div_rpow (Nat.cast_nonneg X) (by positivity)]
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_ge (by norm_num)) hMtot_posR.le
  exact le_trans hstep1 (le_trans (div_le_div_of_nonneg_right hpi_lb hMtot_posR.le)
    (le_trans hfib_geR hcard_leR))

/-- **Arithmetic Progression Upgrade of the Quantitative Applegate–Lagarias Lower Bound**:
for EVERY `A : ℕ` and EVERY `B ≥ 1`, there exist `c > 0` and `X₀ : ℕ` such that for all `X ≥ X₀`,
at least `c · X^{43/50}` indices `n ∈ [1, X]` satisfy BOTH `ReachesOne (A + B * n)` AND
`(17 / 5) · log (A + B * n) ≤ totalStoppingTime (A + B * n)`. -/
theorem exists_many_reachesOne_ap_large_totalStoppingTime (A B : ℕ) (hB : 1 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter
          (fun n : ℕ => ReachesOne (A + B * n) ∧
            ((17 : ℝ) / 5) * Real.log ((A + B * n : ℕ) : ℝ) ≤
              (totalStoppingTime (A + B * n) : ℝ))).card : ℝ) := by
  rcases reachesOneCount_ap_lower_bound_086 A B hB with ⟨c₁, hc₁, X₁, hX₁⟩
  let β : ℝ := ((17 : ℝ) / 5) * Real.log ((9 : ℝ) / 7)
  have hβ_lt : β < (43 : ℝ) / 50 := mul_log_nine_div_seven_lt
  have hAB1 : 1 ≤ A + B := by omega
  have hABR_pos : (0 : ℝ) < ((A + B : ℕ) : ℝ) := Nat.cast_pos.mpr hAB1
  let A_const : ℝ := 200 * (((A + B : ℕ) : ℝ) ^ β)
  rcases exists_rpow_le_rpow_of_lt (A := A_const) (c := c₁ / 2) (β := β) (γ := (43 : ℝ) / 50)
      (by positivity) hβ_lt with ⟨X₂, hX₂1, hsmall⟩
  refine ⟨c₁ / 2, by positivity, max X₁ X₂, fun X hX => ?_⟩
  have hX_ge1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge2 : X₂ ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : 1 ≤ X := le_trans hX₂1 hX_ge2
  let Y : ℕ := (A + B) * X
  have hY1 : 1 ≤ Y := Nat.mul_pos hAB1 hX_pos
  let K : ℕ := Nat.floor (((17 : ℝ) / 5) * Real.log (Y : ℝ))
  let S_all := (Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne (A + B * n))
  let S_big := (Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne (A + B * n) ∧
    ((17 : ℝ) / 5) * Real.log ((A + B * n : ℕ) : ℝ) ≤ (totalStoppingTime (A + B * n) : ℝ))
  let S_small := (Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne (A + B * n) ∧
    totalStoppingTime (A + B * n) ≤ K)
  have hsub : S_all ⊆ S_big ∪ S_small := by
    intro n hn
    simp only [S_all, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnX⟩, hreach⟩
    rw [Finset.mem_union]
    by_cases hle : totalStoppingTime (A + B * n) ≤ K
    · right
      simp only [S_small, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn1, hnX⟩, hreach, hle⟩
    · left
      simp only [S_big, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hn1, hnX⟩, hreach, ?_⟩
      have hpos_val : 1 ≤ A + B * n := by
        have h1 : 1 ≤ B * n := Nat.mul_pos hB hn1
        omega
      have hle_Y : A + B * n ≤ Y := by
        dsimp only [Y]
        have h1 : A ≤ A * X := Nat.le_mul_of_pos_right A hX_pos
        have h2 : B * n ≤ B * X := Nat.mul_le_mul_left B hnX
        have h3 : A * X + B * X = (A + B) * X := by ring
        omega
      have hlog_le : Real.log ((A + B * n : ℕ) : ℝ) ≤ Real.log (Y : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hpos_val) (by exact_mod_cast hle_Y)
      have hK_lt : ((17 : ℝ) / 5) * Real.log (Y : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have hK1_le : (K : ℝ) + 1 ≤ (totalStoppingTime (A + B * n) : ℝ) := by
        exact_mod_cast (by omega : K + 1 ≤ totalStoppingTime (A + B * n))
      linarith
  have hsmall_le : S_small.card ≤ (stdPredCumulative K).card := by
    refine Finset.card_le_card_of_injOn (fun n => A + B * n) ?_ ?_
    · intro n hn
      simp only [S_small, Finset.mem_coe, Finset.mem_filter] at hn
      rw [Finset.mem_coe, mem_stdPredCumulative_iff]
      refine ⟨totalStoppingTime (A + B * n), hn.2.2, ?_⟩
      unfold totalStoppingTime
      rw [dite_eq_left hn.2.1]
      exact Nat.find_spec hn.2.1
    · intro n₁ _ n₂ _ heq
      have hBmul : B * n₁ = B * n₂ := Nat.add_left_cancel heq
      exact Nat.eq_of_mul_eq_mul_left hB hBmul
  have hcard : S_all.card ≤ S_big.card + (stdPredCumulative K).card :=
    le_trans (le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _))
      (Nat.add_le_add_left hsmall_le _)
  have hcardR : (S_all.card : ℝ) ≤ (S_big.card : ℝ) + ((stdPredCumulative K).card : ℝ) := by
    exact_mod_cast hcard
  have hlb : c₁ * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (S_all.card : ℝ) := hX₁ X hX_ge1
  have hub : ((stdPredCumulative K).card : ℝ) ≤ A_const * (X : ℝ) ^ β := by
    calc ((stdPredCumulative K).card : ℝ)
        ≤ 200 * ((9 : ℝ) / 7) ^ K := stdPredCumulative_card_upper K
      _ ≤ 200 * (Y : ℝ) ^ β :=
          mul_le_mul_of_nonneg_left
            (pow_floor_mul_log_le_rpow (by norm_num) (by norm_num) (by exact_mod_cast hY1))
            (by norm_num)
      _ = 200 * (((A + B : ℕ) : ℝ) * (X : ℝ)) ^ β := by
          dsimp only [Y]; push_cast; rfl
      _ = A_const * (X : ℝ) ^ β := by
          dsimp only [A_const]
          rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          ring
  have hub2 : ((stdPredCumulative K).card : ℝ) ≤ (c₁ / 2) * (X : ℝ) ^ ((43 : ℝ) / 50) :=
    le_trans hub (hsmall X hX_ge2)
  linarith

/-- Filter-atTop formulation of `exists_many_reachesOne_ap_large_totalStoppingTime`. -/
theorem exists_many_reachesOne_ap_large_totalStoppingTime_atTop (A B : ℕ) (hB : 1 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter
          (fun n : ℕ => ReachesOne (A + B * n) ∧
            ((17 : ℝ) / 5) * Real.log ((A + B * n : ℕ) : ℝ) ≤
              (totalStoppingTime (A + B * n) : ℝ))).card : ℝ) := by
  rcases exists_many_reachesOne_ap_large_totalStoppingTime A B hB with ⟨c, hc, X₀, hX₀⟩
  exact ⟨c, hc, Filter.eventually_atTop.mpr ⟨X₀, hX₀⟩⟩

/-- Compressed Collatz reachability coincides with standard `ReachesOne`. -/
theorem reachesOne_iff_exists_compIter_eq_one (n : ℕ) :
    ReachesOne n ↔ ∃ k : ℕ, compIter k n = 1 := by
  constructor
  · rintro ⟨m, hm⟩
    induction m using Nat.strongRecOn generalizing n with
    | ind m ih =>
      cases m with
      | zero =>
        rw [collatzIter_zero] at hm
        exact ⟨0, by simpa [compIter_zero] using hm⟩
      | succ m' =>
        by_cases hpar : n % 2 = 0
        · rw [collatzIter_succ, collatzStep_even hpar] at hm
          rcases ih m' (by omega) (n / 2) hm with ⟨k, hk⟩
          exact ⟨k + 1, by rw [compIter_succ, compStep_even hpar, hk]⟩
        · have hodd : n % 2 = 1 := by omega
          by_cases hn1 : n = 1
          · exact ⟨0, by simp [compIter_zero, hn1]⟩
          · rw [collatzIter_succ, collatzStep_odd hodd] at hm
            cases m' with
            | zero =>
              rw [collatzIter_zero] at hm
              omega
            | succ m'' =>
              have h3even : (3 * n + 1) % 2 = 0 := by omega
              rw [collatzIter_succ, collatzStep_even h3even] at hm
              rcases ih m'' (by omega) ((3 * n + 1) / 2) hm with ⟨k, hk⟩
              exact ⟨k + 1, by rw [compIter_succ, compStep_odd hodd, hk]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + compOddCount k n, by rw [collatzIter_compIter, hk]⟩

/-- Compressed Collatz total stopping time: least `k` with `compIter k n = 1`
(or `0` if `¬ ReachesOne n`). -/
noncomputable def compTotalStoppingTime (n : ℕ) : ℕ :=
  if h : ∃ k : ℕ, compIter k n = 1 then Nat.find h else 0

theorem mem_compPredSet_iff_compTotalStoppingTime (k n : ℕ) :
    n ∈ compPredSet k ↔ ReachesOne n ∧ compTotalStoppingTime n = k := by
  rw [mem_compPredSet_iff]
  constructor
  · rintro ⟨hk, hmin⟩
    have hex : ∃ j : ℕ, compIter j n = 1 := ⟨k, hk⟩
    refine ⟨(reachesOne_iff_exists_compIter_eq_one n).mpr hex, ?_⟩
    unfold compTotalStoppingTime
    rw [dite_eq_left hex]
    exact le_antisymm (Nat.find_min' hex hk) (le_of_not_gt fun hlt => hmin _ hlt (Nat.find_spec hex))
  · rintro ⟨hreach, hts⟩
    have hex : ∃ j : ℕ, compIter j n = 1 := (reachesOne_iff_exists_compIter_eq_one n).mp hreach
    unfold compTotalStoppingTime at hts
    rw [dite_eq_left hex] at hts
    refine ⟨hts ▸ Nat.find_spec hex, fun j hj => ?_⟩
    rw [← hts] at hj
    exact Nat.find_min hex hj

theorem mem_compPredCumulative_iff (K n : ℕ) :
    n ∈ compPredCumulative K ↔ ReachesOne n ∧ compTotalStoppingTime n ≤ K := by
  simp only [compPredCumulative, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, hk, hmem⟩
    rcases (mem_compPredSet_iff_compTotalStoppingTime k n).mp hmem with ⟨hr, heq⟩
    exact ⟨hr, heq ▸ hk⟩
  · rintro ⟨hr, hle⟩
    exact ⟨compTotalStoppingTime n, hle,
      (mem_compPredSet_iff_compTotalStoppingTime _ _).mpr ⟨hr, rfl⟩⟩

/-- **Compressed Applegate–Lagarias Lower Bound (`≥ (5 / 2) · log n`)**:
there exist `c > 0` and `X₀ : ℕ` such that for all `X ≥ X₀`, at least `c · X^{43/50}`
integers `n ∈ [1, X]` satisfy BOTH `ReachesOne n` AND
`(5 / 2) · log n ≤ compTotalStoppingTime n`. -/
theorem exists_many_reachesOne_large_compTotalStoppingTime :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter
          (fun n : ℕ => ReachesOne n ∧
            ((5 : ℝ) / 2) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ))).card : ℝ) := by
  let c₀ : ℝ := (1000 : ℝ) / (32 * 217621)
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; norm_num
  have hlt_exp : ((5 : ℝ) / 2) * Real.log ((7 : ℝ) / 5) < (43 : ℝ) / 50 :=
    mul_log_seven_div_five_lt
  rcases exists_rpow_le_rpow_of_lt (A := 28) (c := c₀ / 2)
      (β := ((5 : ℝ) / 2) * Real.log ((7 : ℝ) / 5)) (γ := (43 : ℝ) / 50)
      (by positivity) hlt_exp with ⟨X₀, hX₀1, hsmall⟩
  refine ⟨c₀ / 2, by positivity, X₀, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans hX₀1 hX
  let K : ℕ := Nat.floor (((5 : ℝ) / 2) * Real.log (X : ℝ))
  have hsub : (Finset.Icc 1 X).filter ReachesOne ⊆
      (Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne n ∧
        ((5 : ℝ) / 2) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ)) ∪
      compPredCumulative K := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnX⟩, hreach⟩
    rw [Finset.mem_union]
    by_cases hle : compTotalStoppingTime n ≤ K
    · right
      exact (mem_compPredCumulative_iff K n).mpr ⟨hreach, hle⟩
    · left
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hn1, hnX⟩, hreach, ?_⟩
      have hK_lt : ((5 : ℝ) / 2) * Real.log (X : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hn1) (by exact_mod_cast hnX)
      have hK1_le : (K : ℝ) + 1 ≤ (compTotalStoppingTime n : ℝ) := by
        exact_mod_cast (by omega : K + 1 ≤ compTotalStoppingTime n)
      linarith
  have hcard : reachesOneCount X ≤
      ((Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne n ∧
        ((5 : ℝ) / 2) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ))).card +
      (compPredCumulative K).card := by
    unfold reachesOneCount
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcardR : (reachesOneCount X : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne n ∧
        ((5 : ℝ) / 2) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ))).card : ℝ) +
      ((compPredCumulative K).card : ℝ) := by exact_mod_cast hcard
  have hlb : c₀ * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachesOneCount X : ℝ) :=
    reachesOneCount_crisp_lower_bound_086 X hX1
  have hub : ((compPredCumulative K).card : ℝ) ≤
      28 * (X : ℝ) ^ (((5 : ℝ) / 2) * Real.log ((7 : ℝ) / 5)) := by
    calc ((compPredCumulative K).card : ℝ)
        ≤ 28 * ((7 : ℝ) / 5) ^ K := compPredCumulative_card_upper K
      _ ≤ 28 * (X : ℝ) ^ (((5 : ℝ) / 2) * Real.log ((7 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left
            (pow_floor_mul_log_le_rpow (by norm_num) (by norm_num) (by exact_mod_cast hX1))
            (by norm_num)
  have hub2 : ((compPredCumulative K).card : ℝ) ≤ (c₀ / 2) * (X : ℝ) ^ ((43 : ℝ) / 50) :=
    le_trans hub (hsmall X hX)
  linarith

/-- Filter-atTop formulation of `exists_many_reachesOne_large_compTotalStoppingTime`. -/
theorem exists_many_reachesOne_large_compTotalStoppingTime_atTop :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter
          (fun n : ℕ => ReachesOne n ∧
            ((5 : ℝ) / 2) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ))).card : ℝ) := by
  rcases exists_many_reachesOne_large_compTotalStoppingTime with ⟨c, hc, X₀, hX₀⟩
  exact ⟨c, hc, Filter.eventually_atTop.mpr ⟨X₀, hX₀⟩⟩

/-- **Arithmetic Progression Upgrade of the Compressed Applegate–Lagarias Lower Bound**:
for EVERY `A : ℕ` and EVERY `B ≥ 1`, there exist `c > 0` and `X₀ : ℕ` such that for all `X ≥ X₀`,
at least `c · X^{43/50}` indices `n ∈ [1, X]` satisfy BOTH `ReachesOne (A + B * n)` AND
`(5 / 2) · log (A + B * n) ≤ compTotalStoppingTime (A + B * n)`. -/
theorem exists_many_reachesOne_ap_large_compTotalStoppingTime (A B : ℕ) (hB : 1 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter
          (fun n : ℕ => ReachesOne (A + B * n) ∧
            ((5 : ℝ) / 2) * Real.log ((A + B * n : ℕ) : ℝ) ≤
              (compTotalStoppingTime (A + B * n) : ℝ))).card : ℝ) := by
  rcases reachesOneCount_ap_lower_bound_086 A B hB with ⟨c₁, hc₁, X₁, hX₁⟩
  let β : ℝ := ((5 : ℝ) / 2) * Real.log ((7 : ℝ) / 5)
  have hβ_lt : β < (43 : ℝ) / 50 := mul_log_seven_div_five_lt
  have hAB1 : 1 ≤ A + B := by omega
  let A_const : ℝ := 28 * (((A + B : ℕ) : ℝ) ^ β)
  rcases exists_rpow_le_rpow_of_lt (A := A_const) (c := c₁ / 2) (β := β) (γ := (43 : ℝ) / 50)
      (by positivity) hβ_lt with ⟨X₂, hX₂1, hsmall⟩
  refine ⟨c₁ / 2, by positivity, max X₁ X₂, fun X hX => ?_⟩
  have hX_ge1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge2 : X₂ ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : 1 ≤ X := le_trans hX₂1 hX_ge2
  let Y : ℕ := (A + B) * X
  have hY1 : 1 ≤ Y := Nat.mul_pos hAB1 hX_pos
  let K : ℕ := Nat.floor (((5 : ℝ) / 2) * Real.log (Y : ℝ))
  let S_all := (Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne (A + B * n))
  let S_big := (Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne (A + B * n) ∧
    ((5 : ℝ) / 2) * Real.log ((A + B * n : ℕ) : ℝ) ≤ (compTotalStoppingTime (A + B * n) : ℝ))
  let S_small := (Finset.Icc 1 X).filter (fun n : ℕ => ReachesOne (A + B * n) ∧
    compTotalStoppingTime (A + B * n) ≤ K)
  have hsub : S_all ⊆ S_big ∪ S_small := by
    intro n hn
    simp only [S_all, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnX⟩, hreach⟩
    rw [Finset.mem_union]
    by_cases hle : compTotalStoppingTime (A + B * n) ≤ K
    · right
      simp only [S_small, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn1, hnX⟩, hreach, hle⟩
    · left
      simp only [S_big, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hn1, hnX⟩, hreach, ?_⟩
      have hpos_val : 1 ≤ A + B * n := by
        have h1 : 1 ≤ B * n := Nat.mul_pos hB hn1
        omega
      have hle_Y : A + B * n ≤ Y := by
        dsimp only [Y]
        have h1 : A ≤ A * X := Nat.le_mul_of_pos_right A hX_pos
        have h2 : B * n ≤ B * X := Nat.mul_le_mul_left B hnX
        have h3 : A * X + B * X = (A + B) * X := by ring
        omega
      have hlog_le : Real.log ((A + B * n : ℕ) : ℝ) ≤ Real.log (Y : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hpos_val) (by exact_mod_cast hle_Y)
      have hK_lt : ((5 : ℝ) / 2) * Real.log (Y : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have hK1_le : (K : ℝ) + 1 ≤ (compTotalStoppingTime (A + B * n) : ℝ) := by
        exact_mod_cast (by omega : K + 1 ≤ compTotalStoppingTime (A + B * n))
      linarith
  have hsmall_le : S_small.card ≤ (compPredCumulative K).card := by
    refine Finset.card_le_card_of_injOn (fun n => A + B * n) ?_ ?_
    · intro n hn
      simp only [S_small, Finset.mem_coe, Finset.mem_filter] at hn
      rw [Finset.mem_coe, mem_compPredCumulative_iff]
      exact hn.2
    · intro n₁ _ n₂ _ heq
      have hBmul : B * n₁ = B * n₂ := Nat.add_left_cancel heq
      exact Nat.eq_of_mul_eq_mul_left hB hBmul
  have hcard : S_all.card ≤ S_big.card + (compPredCumulative K).card :=
    le_trans (le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _))
      (Nat.add_le_add_left hsmall_le _)
  have hcardR : (S_all.card : ℝ) ≤ (S_big.card : ℝ) + ((compPredCumulative K).card : ℝ) := by
    exact_mod_cast hcard
  have hlb : c₁ * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (S_all.card : ℝ) := hX₁ X hX_ge1
  have hub : ((compPredCumulative K).card : ℝ) ≤ A_const * (X : ℝ) ^ β := by
    calc ((compPredCumulative K).card : ℝ)
        ≤ 28 * ((7 : ℝ) / 5) ^ K := compPredCumulative_card_upper K
      _ ≤ 28 * (Y : ℝ) ^ β :=
          mul_le_mul_of_nonneg_left
            (pow_floor_mul_log_le_rpow (by norm_num) (by norm_num) (by exact_mod_cast hY1))
            (by norm_num)
      _ = 28 * (((A + B : ℕ) : ℝ) * (X : ℝ)) ^ β := by
          dsimp only [Y]; push_cast; rfl
      _ = A_const * (X : ℝ) ^ β := by
          dsimp only [A_const]
          rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          ring
  have hub2 : ((compPredCumulative K).card : ℝ) ≤ (c₁ / 2) * (X : ℝ) ^ ((43 : ℝ) / 50) :=
    le_trans hub (hsmall X hX_ge2)
  linarith

/-- Filter-atTop formulation of `exists_many_reachesOne_ap_large_compTotalStoppingTime`. -/
theorem exists_many_reachesOne_ap_large_compTotalStoppingTime_atTop (A B : ℕ) (hB : 1 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter
          (fun n : ℕ => ReachesOne (A + B * n) ∧
            ((5 : ℝ) / 2) * Real.log ((A + B * n : ℕ) : ℝ) ≤
              (compTotalStoppingTime (A + B * n) : ℝ))).card : ℝ) := by
  rcases exists_many_reachesOne_ap_large_compTotalStoppingTime A B hB with ⟨c, hc, X₀, hX₀⟩
  exact ⟨c, hc, Filter.eventually_atTop.mpr ⟨X₀, hX₀⟩⟩

end QuantitativeTotalStoppingTime

/-!
## 2. Exact Universal Lower Bounds on `totalStoppingTime` and Exact Extremal Equalities
-/

section UniversalLowerBounds

open scoped Classical

theorem collatzIter_totalStoppingTime {n : ℕ} (hr : ReachesOne n) :
    collatzIter (totalStoppingTime n) n = 1 := by
  unfold totalStoppingTime
  rw [dite_eq_left hr]
  exact Nat.find_spec hr

theorem totalStoppingTime_le_of_eq_one {n k : ℕ} (hk : collatzIter k n = 1) :
    totalStoppingTime n ≤ k := by
  have hr : ReachesOne n := ⟨k, hk⟩
  unfold totalStoppingTime
  rw [dite_eq_left hr]
  exact Nat.find_min' hr hk

theorem totalStoppingTime_one : totalStoppingTime 1 = 0 :=
  Nat.eq_zero_of_le_zero (totalStoppingTime_le_of_eq_one (k := 0) rfl)

theorem totalStoppingTime_step_eq_add_one {n : ℕ} (hn : 2 ≤ n) (hr : ReachesOne n) :
    totalStoppingTime n = totalStoppingTime (collatzStep n) + 1 := by
  have hne0 : totalStoppingTime n ≠ 0 := by
    intro h0
    have h1 := collatzIter_totalStoppingTime hr
    rw [h0, collatzIter_zero] at h1
    omega
  set m := totalStoppingTime n - 1
  have hm : totalStoppingTime n = m + 1 := by omega
  have hhit_step : collatzIter m (collatzStep n) = 1 := by
    have h1 := collatzIter_totalStoppingTime hr
    rwa [hm, collatzIter_succ] at h1
  have hr_step : ReachesOne (collatzStep n) := ⟨m, hhit_step⟩
  have hle1 : totalStoppingTime (collatzStep n) ≤ m := totalStoppingTime_le_of_eq_one hhit_step
  have hle2 : totalStoppingTime n ≤ totalStoppingTime (collatzStep n) + 1 := by
    apply totalStoppingTime_le_of_eq_one
    rw [collatzIter_succ, collatzIter_totalStoppingTime hr_step]
  omega

/-- Exact `k`-step halving of powers of two: `collatzIter k (2^k) = 1`. -/
theorem collatzIter_pow_two_eq_one (k : ℕ) : collatzIter k (2 ^ k) = 1 := by
  induction k with
  | zero => simp [collatzIter_zero]
  | succ k ih =>
    have heven : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
    rw [collatzIter_succ, collatzStep_even heven, pow_succ, Nat.mul_div_cancel _ (by decide)]
    exact ih

/-- Every `n ≥ 1` with `ReachesOne n` satisfies `n ≤ 2 ^ (totalStoppingTime n)`. -/
theorem le_two_pow_totalStoppingTime {n : ℕ} (hr : ReachesOne n) :
    n ≤ 2 ^ totalStoppingTime n := by
  have h := le_two_pow_mul_collatzIter (totalStoppingTime n) n
  rw [collatzIter_totalStoppingTime hr, mul_one] at h
  exact h

/-- **Exact Universal Binary-Logarithm Lower Bound**:
for every `n ≥ 1` with `ReachesOne n`, `Nat.log 2 n ≤ totalStoppingTime n`. -/
theorem natLog_two_le_totalStoppingTime {n : ℕ} (hr : ReachesOne n) :
    Nat.log 2 n ≤ totalStoppingTime n := by
  calc Nat.log 2 n
      ≤ Nat.log 2 (2 ^ totalStoppingTime n) := Nat.log_mono_right (le_two_pow_totalStoppingTime hr)
    _ = totalStoppingTime n := Nat.log_pow (by decide) _

/-- **Real-Logarithm Universal Lower Bound**:
for every `n ≥ 1` with `ReachesOne n`, `Real.log n / Real.log 2 ≤ totalStoppingTime n`. -/
theorem realLog_div_log_two_le_totalStoppingTime {n : ℕ} (hn : 1 ≤ n) (hr : ReachesOne n) :
    Real.log (n : ℝ) / Real.log 2 ≤ (totalStoppingTime n : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2_pos]
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ totalStoppingTime n := by
    exact_mod_cast le_two_pow_totalStoppingTime hr
  calc Real.log (n : ℝ)
      ≤ Real.log ((2 : ℝ) ^ totalStoppingTime n) :=
        Real.log_le_log (Nat.cast_pos.mpr hn) hpow
    _ = (totalStoppingTime n : ℝ) * Real.log 2 := Real.log_pow 2 _

/-- Exact `totalStoppingTime (2^k) = k` for every `k : ℕ`. -/
theorem totalStoppingTime_pow_two (k : ℕ) : totalStoppingTime (2 ^ k) = k := by
  have hr : ReachesOne (2 ^ k) := ⟨k, collatzIter_pow_two_eq_one k⟩
  apply le_antisymm
  · exact totalStoppingTime_le_of_eq_one (collatzIter_pow_two_eq_one k)
  · have h := natLog_two_le_totalStoppingTime hr
    rwa [Nat.log_pow (by decide) k] at h

/-- **Exact Extremal-Equality Characterization (Powers of Two)**:
`1 ≤ n ∧ ReachesOne n ∧ totalStoppingTime n = Nat.log 2 n` holds **if and only if** `n = 2^k`. -/
theorem totalStoppingTime_eq_natLog_two_iff (n : ℕ) :
    (1 ≤ n ∧ ReachesOne n ∧ totalStoppingTime n = Nat.log 2 n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · rintro ⟨hn1, hr, heq⟩
    refine ⟨Nat.log 2 n, le_antisymm ?_ (Nat.pow_log_le_self 2 (by omega))⟩
    have h := le_two_pow_totalStoppingTime hr
    rwa [heq] at h
  · rintro ⟨k, rfl⟩
    refine ⟨Nat.one_le_two_pow, ⟨k, collatzIter_pow_two_eq_one k⟩, ?_⟩
    rw [totalStoppingTime_pow_two, Nat.log_pow (by decide) k]

/-- **Exact Universal Lower Bound for Odd `n ≥ 3`**:
for every odd `n ≥ 3` with `ReachesOne n`, `1 + Nat.log 2 (3 * n + 1) ≤ totalStoppingTime n`. -/
theorem odd_ge_three_natLog_le_totalStoppingTime {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hr : ReachesOne n) :
    1 + Nat.log 2 (3 * n + 1) ≤ totalStoppingTime n := by
  have hm2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hstep := totalStoppingTime_step_eq_add_one (by omega : 2 ≤ n) hr
  rw [collatzStep_odd hm2] at hstep
  have hr_next : ReachesOne (3 * n + 1) := by
    rcases hr with ⟨k, hk⟩
    cases k with
    | zero => rw [collatzIter_zero] at hk; omega
    | succ k' =>
      rw [collatzIter_succ, collatzStep_odd hm2] at hk
      exact ⟨k', hk⟩
  have hlog := natLog_two_le_totalStoppingTime hr_next
  omega

/-- Real-logarithm universal lower bound for odd `n ≥ 3` with `ReachesOne n`:
`1 + Real.log (3 * n + 1) / Real.log 2 ≤ totalStoppingTime n`. -/
theorem odd_ge_three_realLog_le_totalStoppingTime {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hr : ReachesOne n) :
    1 + Real.log ((3 * n + 1 : ℕ) : ℝ) / Real.log 2 ≤ (totalStoppingTime n : ℝ) := by
  have hm2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hstep := totalStoppingTime_step_eq_add_one (by omega : 2 ≤ n) hr
  rw [collatzStep_odd hm2] at hstep
  have hr_next : ReachesOne (3 * n + 1) := by
    rcases hr with ⟨k, hk⟩
    cases k with
    | zero => rw [collatzIter_zero] at hk; omega
    | succ k' =>
      rw [collatzIter_succ, collatzStep_odd hm2] at hk
      exact ⟨k', hk⟩
  have hlog := realLog_div_log_two_le_totalStoppingTime (by omega : 1 ≤ 3 * n + 1) hr_next
  have hcast : (totalStoppingTime n : ℝ) = (totalStoppingTime (3 * n + 1) : ℝ) + 1 := by
    exact_mod_cast hstep
  linarith

private theorem two_pow_mod_three_eq_one_iff_even (m : ℕ) :
    2 ^ m % 3 = 1 ↔ Even m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod, Nat.even_add_one]
    have hlt : 2 ^ m % 3 < 3 := Nat.mod_lt _ (by decide)
    have hne0 : 2 ^ m % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ 2 ^ m := Nat.dvd_of_mod_eq_zero h0
      have hcop : Nat.Coprime 3 (2 ^ m) := Nat.Coprime.pow_right m (by decide)
      have h31 : 3 ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd (dvd_refl 3) hdvd
      omega
    constructor
    · intro h1 hev
      have hm1 : 2 ^ m % 3 = 1 := ih.mpr hev
      rw [hm1] at h1; omega
    · intro hnot
      have hm2 : 2 ^ m % 3 = 2 := by
        have : 2 ^ m % 3 ≠ 1 := fun h1 => hnot (ih.mp h1)
        omega
      rw [hm2]

/-- **Exact Extremal-Equality Characterization for Odd `n ≥ 3`**:
`3 ≤ n ∧ Odd n ∧ ReachesOne n ∧ totalStoppingTime n = 1 + Nat.log 2 (3 * n + 1)`
holds **if and only if** `∃ r ≥ 2, 3 * n + 1 = 4 ^ r` (`n = 5, 21, 85, 341, ...`). -/
theorem odd_ge_three_totalStoppingTime_eq_iff (n : ℕ) :
    (3 ≤ n ∧ Odd n ∧ ReachesOne n ∧
      totalStoppingTime n = 1 + Nat.log 2 (3 * n + 1)) ↔
    ∃ r : ℕ, 2 ≤ r ∧ 3 * n + 1 = 4 ^ r := by
  constructor
  · rintro ⟨hn, hodd, hr, heq⟩
    have hm2 : n % 2 = 1 := Nat.odd_iff.mp hodd
    have hstep := totalStoppingTime_step_eq_add_one (by omega : 2 ≤ n) hr
    rw [collatzStep_odd hm2] at hstep
    have hr_next : ReachesOne (3 * n + 1) := by
      rcases hr with ⟨k, hk⟩
      cases k with
      | zero => rw [collatzIter_zero] at hk; omega
      | succ k' =>
        rw [collatzIter_succ, collatzStep_odd hm2] at hk
        exact ⟨k', hk⟩
    have hts_next : totalStoppingTime (3 * n + 1) = Nat.log 2 (3 * n + 1) := by omega
    rcases (totalStoppingTime_eq_natLog_two_iff (3 * n + 1)).mp
      ⟨by omega, hr_next, hts_next⟩ with ⟨m, hm⟩
    have hmod3 : 2 ^ m % 3 = 1 := by rw [← hm]; omega
    rcases (two_pow_mod_three_eq_one_iff_even m).mp hmod3 with ⟨r, hr_eq⟩
    have hm_eq : m = 2 * r := by omega
    have h4eq : 3 * n + 1 = 4 ^ r := by
      rw [hm, hm_eq, pow_mul]; norm_num
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hcases : r = 0 ∨ r = 1 := by omega
      rcases hcases with rfl | rfl <;> norm_num at h4eq <;> omega
    exact ⟨r, hr2, h4eq⟩
  · rintro ⟨r, hr2, h4eq⟩
    have h4ge16 : 16 ≤ 4 ^ r := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ r := Nat.pow_le_pow_right (by decide) hr2
    have hn3 : 3 ≤ n := by omega
    have h4even : 4 ^ r % 2 = 0 := by
      have : r = (r - 1) + 1 := by omega
      rw [this, pow_succ]; omega
    have hm2 : n % 2 = 1 := by omega
    have hodd : Odd n := Nat.odd_iff.mpr hm2
    have h2eq : 3 * n + 1 = 2 ^ (2 * r) := by
      rw [h4eq, pow_mul]; norm_num
    have hr_next : ReachesOne (3 * n + 1) := by
      rw [h2eq]; exact ⟨2 * r, collatzIter_pow_two_eq_one (2 * r)⟩
    have hr : ReachesOne n := reachesOne_of_collatzStep (by rw [collatzStep_odd hm2]; exact hr_next)
    have hstep := totalStoppingTime_step_eq_add_one (by omega : 2 ≤ n) hr
    rw [collatzStep_odd hm2, h2eq, totalStoppingTime_pow_two] at hstep
    refine ⟨hn3, hodd, hr, ?_⟩
    rw [hstep, h2eq, Nat.log_pow (by decide)]
    omega

/-- Number of odd steps among the first `L` standard Collatz steps starting at `n`. -/
def stdOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, n => (if n % 2 = 1 then 1 else 0) + stdOddCount L (collatzStep n)

/-- Number of even steps among the first `L` standard Collatz steps starting at `n`. -/
def stdEvenCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, n => (if n % 2 = 0 then 1 else 0) + stdEvenCount L (collatzStep n)

/-- Partition of `L` standard Collatz steps into odd steps and even steps. -/
theorem stdOddCount_add_stdEvenCount (L n : ℕ) :
    stdOddCount L n + stdEvenCount L n = L := by
  induction L generalizing n with
  | zero => rfl
  | succ L ih =>
    simp only [stdOddCount, stdEvenCount]
    have hpar : (if n % 2 = 1 then 1 else 0) + (if n % 2 = 0 then 1 else 0) = 1 := by
      by_cases h : n % 2 = 0
      · have hne : n % 2 ≠ 1 := by omega
        rw [ite_eq_right hne, ite_eq_left h]
      · have hodd : n % 2 = 1 := by omega
        rw [ite_eq_left hodd, ite_eq_right h]
    have hih := ih (collatzStep n)
    omega

/-- Trajectory product inequality `3^(stdOddCount L n) * n ≤ 2^(stdEvenCount L n) * collatzIter L n`. -/
theorem pow_three_mul_le_pow_two_mul_collatzIter (L n : ℕ) :
    3 ^ stdOddCount L n * n ≤ 2 ^ stdEvenCount L n * collatzIter L n := by
  induction L generalizing n with
  | zero => simp [stdOddCount, stdEvenCount, collatzIter_zero]
  | succ L ih =>
    rw [collatzIter_succ]
    by_cases hpar : n % 2 = 0
    · have hne1 : n % 2 ≠ 1 := by omega
      rw [stdOddCount, stdEvenCount, ite_eq_right hne1, ite_eq_left hpar, zero_add, collatzStep_even hpar]
      have hih := ih (n / 2)
      rw [pow_add, pow_one, mul_assoc]
      have h2n : n = 2 * (n / 2) := by omega
      calc 3 ^ stdOddCount L (n / 2) * n
          = 3 ^ stdOddCount L (n / 2) * (2 * (n / 2)) := congrArg (3 ^ stdOddCount L (n / 2) * ·) h2n
        _ = 2 * (3 ^ stdOddCount L (n / 2) * (n / 2)) := by ring
        _ ≤ 2 * (2 ^ stdEvenCount L (n / 2) * collatzIter L (n / 2)) :=
            Nat.mul_le_mul_left 2 hih
    · have hodd : n % 2 = 1 := by omega
      rw [stdOddCount, stdEvenCount, ite_eq_left hodd, ite_eq_right hpar, zero_add, collatzStep_odd hodd]
      have hih := ih (3 * n + 1)
      rw [pow_add, pow_one]
      calc 3 * 3 ^ stdOddCount L (3 * n + 1) * n
          = 3 ^ stdOddCount L (3 * n + 1) * (3 * n) := by ring
        _ ≤ 3 ^ stdOddCount L (3 * n + 1) * (3 * n + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ ≤ 2 ^ stdEvenCount L (3 * n + 1) * collatzIter L (3 * n + 1) := hih

/-- Strict trajectory product inequality whenever at least one odd step occurs:
`1 ≤ stdOddCount L n → 3^(stdOddCount L n) * n < 2^(stdEvenCount L n) * collatzIter L n`. -/
theorem pow_three_mul_lt_pow_two_mul_collatzIter {L n : ℕ} (ho : 1 ≤ stdOddCount L n) :
    3 ^ stdOddCount L n * n < 2 ^ stdEvenCount L n * collatzIter L n := by
  induction L generalizing n with
  | zero => simp [stdOddCount] at ho
  | succ L ih =>
    rw [collatzIter_succ]
    by_cases hpar : n % 2 = 0
    · have hne1 : n % 2 ≠ 1 := by omega
      rw [stdOddCount, ite_eq_right hne1, zero_add, collatzStep_even hpar] at ho
      rw [stdOddCount, stdEvenCount, ite_eq_right hne1, ite_eq_left hpar, zero_add, collatzStep_even hpar]
      have hih := ih ho
      rw [pow_add, pow_one, mul_assoc]
      have h2n : n = 2 * (n / 2) := by omega
      calc 3 ^ stdOddCount L (n / 2) * n
          = 3 ^ stdOddCount L (n / 2) * (2 * (n / 2)) := congrArg (3 ^ stdOddCount L (n / 2) * ·) h2n
        _ = 2 * (3 ^ stdOddCount L (n / 2) * (n / 2)) := by ring
        _ < 2 * (2 ^ stdEvenCount L (n / 2) * collatzIter L (n / 2)) :=
            Nat.mul_lt_mul_of_pos_left hih (by decide)
    · have hodd : n % 2 = 1 := by omega
      rw [stdOddCount, stdEvenCount, ite_eq_left hodd, ite_eq_right hpar, zero_add, collatzStep_odd hodd]
      have hle := pow_three_mul_le_pow_two_mul_collatzIter L (3 * n + 1)
      rw [pow_add, pow_one]
      have h3pos : 0 < 3 ^ stdOddCount L (3 * n + 1) := Nat.pow_pos (by decide)
      calc 3 * 3 ^ stdOddCount L (3 * n + 1) * n
          = 3 ^ stdOddCount L (3 * n + 1) * (3 * n) := by ring
        _ < 3 ^ stdOddCount L (3 * n + 1) * (3 * n + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) h3pos
        _ ≤ 2 ^ stdEvenCount L (3 * n + 1) * collatzIter L (3 * n + 1) := hle

/-- If `collatzIter L n = 1` with `o := stdOddCount L n ≥ 1` and `e := stdEvenCount L n`,
then `3 ^ o * n < 2 ^ e`. -/
theorem pow_three_mul_lt_pow_two_of_collatzIter_eq_one {L n : ℕ}
    (h1 : collatzIter L n = 1) (ho : 1 ≤ stdOddCount L n) :
    3 ^ stdOddCount L n * n < 2 ^ stdEvenCount L n := by
  have h := pow_three_mul_lt_pow_two_mul_collatzIter ho
  rwa [h1, mul_one] at h

/-- **Exact `(o, e)` Parity-Count Lower Bound**:
if `n ≥ 1` reaches `1` in `L` steps with `o := stdOddCount L n ≥ 1` odd steps, then
`o * (1 + log 3 / log 2) + log n / log 2 < L`. -/
theorem odd_even_count_lower_bound {L n : ℕ} (hn : 1 ≤ n)
    (h1 : collatzIter L n = 1) (ho : 1 ≤ stdOddCount L n) :
    (stdOddCount L n : ℝ) * (1 + Real.log 3 / Real.log 2) +
      Real.log (n : ℝ) / Real.log 2 < (L : ℝ) := by
  set o := stdOddCount L n
  set e := stdEvenCount L n
  have hsum : o + e = L := stdOddCount_add_stdEvenCount L n
  have hlt_nat : 3 ^ o * n < 2 ^ e := pow_three_mul_lt_pow_two_of_collatzIter_eq_one h1 ho
  have hltR : (3 : ℝ) ^ o * (n : ℝ) < (2 : ℝ) ^ e := by exact_mod_cast hlt_nat
  have hposL : (0 : ℝ) < (3 : ℝ) ^ o * (n : ℝ) := by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hlog_lt : Real.log ((3 : ℝ) ^ o * (n : ℝ)) < Real.log ((2 : ℝ) ^ e) :=
    Real.log_lt_log hposL hltR
  rw [Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (by omega)),
      Real.log_pow, Real.log_pow] at hlog_lt
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : ((o : ℝ) * Real.log 3 + Real.log (n : ℝ)) / Real.log 2 < (e : ℝ) :=
    (div_lt_iff₀ hlog2_pos).mpr (by linarith)
  have hL : (L : ℝ) = (o : ℝ) + (e : ℝ) := by exact_mod_cast hsum.symm
  rw [hL]
  have hrew : ((o : ℝ) * Real.log 3 + Real.log (n : ℝ)) / Real.log 2 =
      (o : ℝ) * (Real.log 3 / Real.log 2) + Real.log (n : ℝ) / Real.log 2 := by ring
  rw [hrew] at hdiv
  linarith

/-- If `stdOddCount L n = 0` and `collatzIter L n = 1`, then `n = 2 ^ L`. -/
theorem eq_two_pow_of_stdOddCount_zero {L n : ℕ}
    (ho : stdOddCount L n = 0) (h1 : collatzIter L n = 1) :
    n = 2 ^ L := by
  induction L generalizing n with
  | zero =>
    rw [collatzIter_zero] at h1
    simpa using h1
  | succ L ih =>
    rw [collatzIter_succ] at h1
    simp only [stdOddCount] at ho
    have hpar : n % 2 = 0 := by
      by_contra h
      have hodd : n % 2 = 1 := by omega
      simp [hodd] at ho
    have hne1 : n % 2 ≠ 1 := by omega
    rw [ite_eq_right hne1, zero_add] at ho
    rw [collatzStep_even hpar] at ho h1
    have hih := ih ho h1
    rw [pow_succ']
    omega

/-- **Exact `(o, e)` Lower Bound on `totalStoppingTime n`** for every non-power-of-two `n ≥ 1`
with `ReachesOne n`: letting `o := stdOddCount (totalStoppingTime n) n`, we have `1 ≤ o` and
`o * (1 + log 3 / log 2) + log n / log 2 < totalStoppingTime n`. -/
theorem totalStoppingTime_odd_even_lower_bound {n : ℕ} (hn : 1 ≤ n) (hr : ReachesOne n)
    (hnotpow : ∀ k : ℕ, n ≠ 2 ^ k) :
    1 ≤ stdOddCount (totalStoppingTime n) n ∧
    (stdOddCount (totalStoppingTime n) n : ℝ) * (1 + Real.log 3 / Real.log 2) +
      Real.log (n : ℝ) / Real.log 2 < (totalStoppingTime n : ℝ) := by
  have ho : 1 ≤ stdOddCount (totalStoppingTime n) n := by
    by_contra h0
    have hzero : stdOddCount (totalStoppingTime n) n = 0 := by omega
    exact hnotpow (totalStoppingTime n)
      (eq_two_pow_of_stdOddCount_zero hzero (collatzIter_totalStoppingTime hr))
  exact ⟨ho, odd_even_count_lower_bound hn (collatzIter_totalStoppingTime hr) ho⟩

end UniversalLowerBounds

/-!
## 3. Exact Mersenne `2^k · m - 1` Maximum-Ascent and Super-Linear `n^{log₂ 3}` Peak Excursion
-/

section MersenneMaximumAscent

/-- **Exact Compressed Maximum-Ascent Formula**:
for all `k : ℕ` and `m ≥ 1`, `compIter k (2^k * m - 1) = 3^k * m - 1`. -/
theorem compIter_mersenne_ascent (k m : ℕ) (hm : 1 ≤ m) :
    compIter k (2 ^ k * m - 1) = 3 ^ k * m - 1 := by
  induction k generalizing m with
  | zero => simp [compIter_zero]
  | succ k ih =>
    have h2km : 1 ≤ 2 ^ k * m := Nat.mul_pos (Nat.two_pow_pos k) hm
    have hodd : (2 ^ (k + 1) * m - 1) % 2 = 1 := by
      rw [pow_succ', mul_assoc]; omega
    have hstep : compStep (2 ^ (k + 1) * m - 1) = 2 ^ k * (3 * m) - 1 := by
      rw [compStep_odd hodd, pow_succ']
      have h1 : 2 * (2 ^ k * m) = 2 * 2 ^ k * m := by ring
      have h2 : 2 ^ k * (3 * m) = 3 * (2 ^ k * m) := by ring
      omega
    rw [compIter_succ, hstep, ih (3 * m) (by omega), pow_succ']
    ring_nf

/-- **Exact Standard Maximum-Ascent Formula**:
for all `k : ℕ` and `m ≥ 1`, `collatzIter (2 * k) (2^k * m - 1) = 3^k * m - 1`. -/
theorem collatzIter_mersenne_ascent (k m : ℕ) (hm : 1 ≤ m) :
    collatzIter (2 * k) (2 ^ k * m - 1) = 3 ^ k * m - 1 := by
  induction k generalizing m with
  | zero => simp [collatzIter_zero]
  | succ k ih =>
    have h2km : 1 ≤ 2 ^ k * m := Nat.mul_pos (Nat.two_pow_pos k) hm
    have hodd : (2 ^ (k + 1) * m - 1) % 2 = 1 := by
      rw [pow_succ', mul_assoc]; omega
    have hstep1 : collatzStep (2 ^ (k + 1) * m - 1) = 2 * (2 ^ k * (3 * m) - 1) := by
      rw [collatzStep_odd hodd, pow_succ']
      have h1 : 2 * (2 ^ k * m) = 2 * 2 ^ k * m := by ring
      have h2 : 2 ^ k * (3 * m) = 3 * (2 ^ k * m) := by ring
      omega
    have heven : (2 * (2 ^ k * (3 * m) - 1)) % 2 = 0 := by omega
    have hstep2 : collatzStep (2 * (2 ^ k * (3 * m) - 1)) = 2 ^ k * (3 * m) - 1 := by
      rw [collatzStep_even heven]; omega
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, collatzIter_succ, hstep1,
        collatzIter_succ, hstep2, ih (3 * m) (by omega), pow_succ']
    ring_nf

/-- Specialization `m = 1`: `compIter k (2^k - 1) = 3^k - 1`. -/
theorem compIter_mersenne (k : ℕ) : compIter k (2 ^ k - 1) = 3 ^ k - 1 := by
  simpa using compIter_mersenne_ascent k 1 le_rfl

/-- Specialization `m = 1`: `collatzIter (2 * k) (2^k - 1) = 3^k - 1`. -/
theorem collatzIter_mersenne (k : ℕ) : collatzIter (2 * k) (2 ^ k - 1) = 3 ^ k - 1 := by
  simpa using collatzIter_mersenne_ascent k 1 le_rfl

/-- Single-step real bound `(compStep n : ℝ) + 1 ≤ (3 / 2) * ((n : ℝ) + 1)`, with equality iff
`n` is odd. -/
theorem compStep_add_one_le (n : ℕ) :
    (compStep n : ℝ) + 1 ≤ ((3 : ℝ) / 2) * ((n : ℝ) + 1) := by
  by_cases hpar : n % 2 = 0
  · rw [compStep_even hpar]
    have h2 : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n = 2 * (n / 2))
    linarith [Nat.cast_nonneg (α := ℝ) (n / 2)]
  · have hodd : n % 2 = 1 := by omega
    rw [compStep_odd hodd]
    have h2 : 2 * (((3 * n + 1) / 2 : ℕ) : ℝ) = 3 * (n : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * ((3 * n + 1) / 2) = 3 * n + 1)
    linarith

/-- Single-step strict inequality for even `n`: `(compStep n : ℝ) + 1 < (3 / 2) * ((n : ℝ) + 1)`. -/
theorem compStep_add_one_lt_of_even {n : ℕ} (hpar : n % 2 = 0) :
    (compStep n : ℝ) + 1 < ((3 : ℝ) / 2) * ((n : ℝ) + 1) := by
  rw [compStep_even hpar]
  have h2 : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n = 2 * (n / 2))
  linarith [Nat.cast_nonneg (α := ℝ) (n / 2)]

/-- **Exact Global `k`-Step Upper Bound**:
for ALL `k, n : ℕ`, `(compIter k n : ℝ) ≤ (3 / 2)^k * (n + 1) - 1`. -/
theorem compIter_global_upper_bound (k n : ℕ) :
    (compIter k n : ℝ) ≤ ((3 : ℝ) / 2) ^ k * ((n : ℝ) + 1) - 1 := by
  suffices h : (compIter k n : ℝ) + 1 ≤ ((3 : ℝ) / 2) ^ k * ((n : ℝ) + 1) by linarith
  induction k generalizing n with
  | zero => simp [compIter_zero]
  | succ k ih =>
    rw [compIter_succ, pow_succ', mul_assoc]
    calc (compIter k (compStep n) : ℝ) + 1
        ≤ ((3 : ℝ) / 2) ^ k * ((compStep n : ℝ) + 1) := ih (compStep n)
      _ ≤ ((3 : ℝ) / 2) ^ k * (((3 : ℝ) / 2) * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (compStep_add_one_le n) (by positivity)
      _ = ((3 : ℝ) / 2) * (((3 : ℝ) / 2) ^ k * ((n : ℝ) + 1)) := by ring

/-- **Exact Extremality Characterization of `2^k · m - 1`**:
for ALL `k, n : ℕ`, `(compIter k n : ℝ) = (3 / 2)^k * (n + 1) - 1` holds **if and only if**
`n % 2^k = 2^k - 1`. -/
theorem compIter_global_upper_bound_eq_iff (k n : ℕ) :
    (compIter k n : ℝ) = ((3 : ℝ) / 2) ^ k * ((n : ℝ) + 1) - 1 ↔
      n % 2 ^ k = 2 ^ k - 1 := by
  induction k generalizing n with
  | zero => simp [compIter_zero, Nat.mod_one]
  | succ k ih =>
    constructor
    · intro heq
      have hodd : n % 2 = 1 := by
        by_contra hne
        have hpar : n % 2 = 0 := by omega
        have hlt1 : (compStep n : ℝ) + 1 < ((3 : ℝ) / 2) * ((n : ℝ) + 1) :=
          compStep_add_one_lt_of_even hpar
        have hle2 : (compIter k (compStep n) : ℝ) + 1 ≤ ((3 : ℝ) / 2) ^ k * ((compStep n : ℝ) + 1) := by
          linarith [compIter_global_upper_bound k (compStep n)]
        have hlt3 : ((3 : ℝ) / 2) ^ k * ((compStep n : ℝ) + 1) <
            ((3 : ℝ) / 2) ^ k * (((3 : ℝ) / 2) * ((n : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hlt1 (by positivity)
        rw [compIter_succ] at heq
        have hpow : ((3 : ℝ) / 2) ^ (k + 1) * ((n : ℝ) + 1) =
            ((3 : ℝ) / 2) ^ k * (((3 : ℝ) / 2) * ((n : ℝ) + 1)) := by rw [pow_succ]; ring
        linarith
      have hstep_eq : (compStep n : ℝ) + 1 = ((3 : ℝ) / 2) * ((n : ℝ) + 1) := by
        rw [compStep_odd hodd]
        have h2 : 2 * (((3 * n + 1) / 2 : ℕ) : ℝ) = 3 * (n : ℝ) + 1 := by
          exact_mod_cast (by omega : 2 * ((3 * n + 1) / 2) = 3 * n + 1)
        linarith
      have hnext_eq : (compIter k (compStep n) : ℝ) =
          ((3 : ℝ) / 2) ^ k * ((compStep n : ℝ) + 1) - 1 := by
        rw [compIter_succ] at heq
        rw [hstep_eq]
        rw [pow_succ] at heq
        linarith
      have hmod_next : compStep n % 2 ^ k = 2 ^ k - 1 := (ih (compStep n)).mp hnext_eq
      have hdvd_next : 2 ^ k ∣ compStep n + 1 := by
        have hdm := Nat.div_add_mod (compStep n) (2 ^ k)
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        refine ⟨compStep n / 2 ^ k + 1, ?_⟩
        rw [mul_add, mul_one]; omega
      have h2mul : 2 * (compStep n + 1) = 3 * (n + 1) := by
        rw [compStep_odd hodd]; omega
      have hdvd_3 : 2 ^ (k + 1) ∣ 3 * (n + 1) := by
        rcases hdvd_next with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [← h2mul, hq, pow_succ']; ring
      have hcop : Nat.Coprime (2 ^ (k + 1)) 3 := Nat.Coprime.pow_left (k + 1) (by decide)
      have hdvd_n1 : 2 ^ (k + 1) ∣ n + 1 := hcop.dvd_of_dvd_mul_left hdvd_3
      rcases hdvd_n1 with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        by_contra h0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq; omega
      have hpos_p : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hneq : n = 2 ^ (k + 1) * (q - 1) + (2 ^ (k + 1) - 1) := by
        have : 2 ^ (k + 1) * q = 2 ^ (k + 1) * (q - 1) + 2 ^ (k + 1) := by
          cases q with
          | zero => omega
          | succ q' => simp [Nat.mul_succ]
        omega
      rw [hneq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · intro hmod
      have hpos_p : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      let m : ℕ := n / 2 ^ (k + 1) + 1
      have hnm : n = 2 ^ (k + 1) * m - 1 := by
        have hdm := Nat.div_add_mod n (2 ^ (k + 1))
        dsimp only [m]
        rw [mul_add, mul_one]
        omega
      rw [hnm, compIter_mersenne_ascent (k + 1) m (Nat.succ_pos _)]
      have h2km1 : 1 ≤ 2 ^ (k + 1) * m := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
      have h3km1 : 1 ≤ 3 ^ (k + 1) * m := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
      rw [Nat.cast_sub h3km1, Nat.cast_sub h2km1]
      push_cast
      rw [div_pow]
      field_simp
      ring

/-- **Exact Mersenne Power-Law Identity**:
`((collatzIter (2 * k) (2^k - 1) : ℝ) + 1) = (((2^k - 1 : ℕ) : ℝ) + 1) ^ (log 3 / log 2)`. -/
theorem collatzIter_mersenne_exact_rpow (k : ℕ) :
    ((collatzIter (2 * k) (2 ^ k - 1) : ℝ) + 1) =
      (((2 ^ k - 1 : ℕ) : ℝ) + 1) ^ (Real.log 3 / Real.log 2) := by
  rw [collatzIter_mersenne k]
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  rw [Nat.cast_sub h3k, Nat.cast_sub h2k]
  push_cast
  have hsub1 : (3 : ℝ) ^ k - 1 + 1 = (3 : ℝ) ^ k := by ring
  have hsub2 : (2 : ℝ) ^ k - 1 + 1 = (2 : ℝ) ^ k := by ring
  rw [hsub1, hsub2]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      show Real.log 2 * ((k : ℝ) * (Real.log 3 / Real.log 2)) = (k : ℝ) * Real.log 3 by
        field_simp,
      mul_comm (k : ℝ) (Real.log 3),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      Real.rpow_natCast]

/-- **Sharp `n^{log₂ 3}` Peak Lower Bound Along `n_k = 2^k - 1`**:
for every `k ≥ 2`, `(1 / 2) * (2^k - 1) ^ (log 3 / log 2) ≤ collatzIter (2 * k) (2^k - 1)`. -/
theorem collatzIter_mersenne_rpow_lower (k : ℕ) (hk : 2 ≤ k) :
    ((1 : ℝ) / 2) * (((2 ^ k - 1 : ℕ) : ℝ) ^ (Real.log 3 / Real.log 2)) ≤
      (collatzIter (2 * k) (2 ^ k - 1) : ℝ) := by
  have hlog_pos : 0 < Real.log 3 / Real.log 2 :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h3k : 9 ≤ 3 ^ k := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hlt : (((2 ^ k - 1 : ℕ) : ℝ)) ≤ (((2 ^ k - 1 : ℕ) : ℝ) + 1) := by linarith
  have hrpow_le := Real.rpow_le_rpow (Nat.cast_nonneg _) hlt hlog_pos.le
  rw [← collatzIter_mersenne_exact_rpow k] at hrpow_le
  have hval : (8 : ℝ) ≤ (collatzIter (2 * k) (2 ^ k - 1) : ℝ) := by
    rw [collatzIter_mersenne k]
    exact_mod_cast (by omega : 8 ≤ 3 ^ k - 1)
  linarith

/-- **Super-Linear `n^{log₂ 3 - ε}` Peak Excursion**:
for EVERY constant `C : ℝ` and EVERY `ε > 0`, there exist `n ≥ 1` and `t : ℕ` with
`C * n ^ (log 3 / log 2 - ε) ≤ collatzIter t n`. -/
theorem exists_superlinear_peak_excursion (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ t : ℕ,
      C * (n : ℝ) ^ (Real.log 3 / Real.log 2 - ε) ≤ (collatzIter t n : ℝ) := by
  let α : ℝ := Real.log 3 / Real.log 2
  have h2ε_gt1 : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have h2ε_pos : (0 : ℝ) < (2 : ℝ) ^ ε - 1 := sub_pos.mpr h2ε_gt1
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((2 * max C 1) / ((2 : ℝ) ^ ε - 1))
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (2 * max C 1)
  let k : ℕ := max (max 2 k₀) k₁
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hkk₀ : k₀ ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hkk₁ : k₁ ≤ k := le_max_right _ _
  have h2k_ge4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
  have h3k_ge9 : 9 ≤ 3 ^ k := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk2
  let n : ℕ := 2 ^ k - 1
  have hn1 : 1 ≤ n := by dsimp only [n]; omega
  refine ⟨n, hn1, 2 * k, ?_⟩
  have hbern : (1 : ℝ) + (k : ℝ) * ((2 : ℝ) ^ ε - 1) ≤ ((2 : ℝ) ^ ε) ^ k := by
    have h := one_add_mul_le_pow (a := (2 : ℝ) ^ ε - 1) (by linarith) k
    simpa [add_sub_cancel] using h
  have h2εk_ge : 2 * max C 1 ≤ ((2 : ℝ) ^ ε) ^ k := by
    have hk_gt : (2 * max C 1) / ((2 : ℝ) ^ ε - 1) < (k : ℝ) :=
      lt_of_lt_of_le hk₀ (by exact_mod_cast hkk₀)
    have hmul : 2 * max C 1 < (k : ℝ) * ((2 : ℝ) ^ ε - 1) :=
      (div_lt_iff₀ h2ε_pos).mp hk_gt
    linarith
  have h3k_ge_max : 2 * max C 1 ≤ (3 : ℝ) ^ k := by
    have hbern3 : (1 : ℝ) + (k : ℝ) * 2 ≤ (3 : ℝ) ^ k := by
      have h := one_add_mul_le_pow (a := (2 : ℝ)) (by norm_num) k
      norm_num at h
      linarith
    have hk_gt1 : 2 * max C 1 < (k : ℝ) := lt_of_lt_of_le hk₁ (by exact_mod_cast hkk₁)
    linarith
  have hval : (collatzIter (2 * k) n : ℝ) = (3 : ℝ) ^ k - 1 := by
    dsimp only [n]
    rw [collatzIter_mersenne k, Nat.cast_sub (by omega : 1 ≤ 3 ^ k)]
    push_cast; rfl
  have hhalf3k : ((1 : ℝ) / 2) * (3 : ℝ) ^ k ≤ (collatzIter (2 * k) n : ℝ) := by
    rw [hval]
    have h9 : (9 : ℝ) ≤ (3 : ℝ) ^ k := by exact_mod_cast h3k_ge9
    linarith
  by_cases hneg : α - ε ≤ 0
  · have hnrpow_le1 : (n : ℝ) ^ (α - ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) hneg
    have hC_le_max : C ≤ max C 1 := le_max_left _ _
    have hmax_pos : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right C 1)
    calc C * (n : ℝ) ^ (α - ε)
        ≤ max C 1 * (n : ℝ) ^ (α - ε) :=
          mul_le_mul_of_nonneg_right hC_le_max (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ ≤ max C 1 * 1 := mul_le_mul_of_nonneg_left hnrpow_le1 hmax_pos
      _ ≤ ((1 : ℝ) / 2) * (3 : ℝ) ^ k := by linarith
      _ ≤ (collatzIter (2 * k) n : ℝ) := hhalf3k
  · have hpos_exp : 0 < α - ε := lt_of_not_ge hneg
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ k := by
      dsimp only [n]
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ k)]
      push_cast; linarith
    have hrpow_le : (n : ℝ) ^ (α - ε) ≤ ((2 : ℝ) ^ k) ^ (α - ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le hpos_exp.le
    have hpow_eq : ((2 : ℝ) ^ k) ^ (α - ε) = (3 : ℝ) ^ k / ((2 : ℝ) ^ ε) ^ k := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_sub, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1
      · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        dsimp only [α]
        rw [show Real.log 2 * ((k : ℝ) * (Real.log 3 / Real.log 2)) = Real.log 3 * (k : ℝ) by
              field_simp,
            ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast]
      · rw [← Real.rpow_natCast ((2 : ℝ) ^ ε) k,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    have hC_le_max : C ≤ max C 1 := le_max_left _ _
    have h2εk_pos : (0 : ℝ) < ((2 : ℝ) ^ ε) ^ k := by positivity
    have hdiv_le : max C 1 / ((2 : ℝ) ^ ε) ^ k ≤ (1 : ℝ) / 2 := by
      rw [div_le_iff₀ h2εk_pos]
      linarith
    calc C * (n : ℝ) ^ (α - ε)
        ≤ max C 1 * (n : ℝ) ^ (α - ε) :=
          mul_le_mul_of_nonneg_right hC_le_max (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ ≤ max C 1 * ((2 : ℝ) ^ k) ^ (α - ε) :=
          mul_le_mul_of_nonneg_left hrpow_le (le_trans zero_le_one (le_max_right C 1))
      _ = (max C 1 / ((2 : ℝ) ^ ε) ^ k) * (3 : ℝ) ^ k := by rw [hpow_eq]; ring
      _ ≤ ((1 : ℝ) / 2) * (3 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ ≤ (collatzIter (2 * k) n : ℝ) := hhalf3k

/-- **Unbounded Multiplicative Peak Ratio**:
for every `C : ℝ`, there exist `n ≥ 1` and `t : ℕ` with `C * n ≤ collatzIter t n`. -/
theorem exists_unbounded_peak_ratio (C : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ t : ℕ, C * (n : ℝ) ≤ (collatzIter t n : ℝ) := by
  have hlog_gt1 : (1 : ℝ) < Real.log 3 / Real.log 2 := by
    rw [one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hε : 0 < Real.log 3 / Real.log 2 - 1 := sub_pos.mpr hlog_gt1
  rcases exists_superlinear_peak_excursion C hε with ⟨n, hn, t, ht⟩
  refine ⟨n, hn, t, ?_⟩
  have hsub : Real.log 3 / Real.log 2 - (Real.log 3 / Real.log 2 - 1) = 1 := by ring
  rw [hsub, Real.rpow_one] at ht
  exact ht

end MersenneMaximumAscent

/-!
## 4. Arbitrarily Large Finite Stopping Times With Exact Positive Natural Density `2^{-K}`
-/

section DenseLargeStoppingTimes

open scoped Classical

/-- **Deterministic Stopping-Time Lower Bound on `2^K - 1 (mod 2^K)`**:
every `n ≥ 2` with `n % 2^K = 2^K - 1` and `HasFiniteStoppingTime n` satisfies `K < stoppingTime n`. -/
theorem stoppingTime_gt_of_mod_two_pow_sub_one {K n : ℕ} (hn : 2 ≤ n)
    (hmod : n % 2 ^ K = 2 ^ K - 1) (hfin : HasFiniteStoppingTime n) :
    K < stoppingTime n := by
  by_contra hle
  push Not at hle
  set k := stoppingTime n
  have hk1 : 1 ≤ k := stoppingTime_pos hfin
  have hlt : compIter k n < n := compIter_stoppingTime_lt hfin
  have hdvd_pow : 2 ^ k ∣ 2 ^ K := Nat.pow_dvd_pow 2 hle
  have hposK : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hdvdK : 2 ^ K ∣ n + 1 := by
    have hdm := Nat.div_add_mod n (2 ^ K)
    refine ⟨n / 2 ^ K + 1, ?_⟩
    rw [mul_add, mul_one]; omega
  have hdvdk : 2 ^ k ∣ n + 1 := dvd_trans hdvd_pow hdvdK
  rcases hdvdk with ⟨m, hm⟩
  have hm1 : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, mul_zero] at hm; omega
  have hneq : n = 2 ^ k * m - 1 := by omega
  have hasc : compIter k n = 3 ^ k * m - 1 := by
    rw [hneq]; exact compIter_mersenne_ascent k m hm1
  have hpow_lt : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
  have hmul_lt : 2 ^ k * m < 3 ^ k * m := Nat.mul_lt_mul_of_pos_right hpow_lt hm1
  omega

/-- Exact count of integers `n ∈ [1, N]` with `n % M = M - 1` (`M ≥ 2`): equals `(N + 1) / M`. -/
theorem card_Icc_mod_eq_sub_one {M : ℕ} (hM : 2 ≤ M) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n : ℕ => n % M = M - 1)).card = (N + 1) / M := by
  have hbij : ((Finset.Icc 1 N).filter (fun n : ℕ => n % M = M - 1)) =
      (Finset.range ((N + 1) / M)).image (fun q : ℕ => M * q + (M - 1)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hmod⟩
      refine ⟨n / M, ?_, ?_⟩
      · have hdm := Nat.div_add_mod n M
        have hmul : M * (n / M + 1) ≤ N + 1 := by rw [mul_add, mul_one]; omega
        have hlt_le : n / M + 1 ≤ (N + 1) / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)
        omega
      · have hdm := Nat.div_add_mod n M
        omega
    · rintro ⟨q, hq, rfl⟩
      have hmul : M * (q + 1) ≤ N + 1 := by
        have h1 : q + 1 ≤ (N + 1) / M := by omega
        have h2 := Nat.mul_le_mul_left M h1
        exact le_trans h2 (Nat.mul_div_le (N + 1) M)
      refine ⟨⟨by omega, by rw [mul_add, mul_one] at hmul; omega⟩, ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hbij, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro q₁ q₂ heq
    have hmul : M * q₁ = M * q₂ := Nat.add_right_cancel heq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) hmul

private theorem tendsto_rpow_neg_one_div_twenty :
    Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 20)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  let N₀ : ℕ := max 1 (M ^ 20)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNM : M ^ 20 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
  have hM_le : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := by
    have hMN : ((M : ℝ) ^ (20 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hNM
    have h := Real.rpow_le_rpow (by positivity) hMN (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast (M : ℝ) 20, ← Real.rpow_mul (Nat.cast_nonneg M),
        show ((20 : ℕ) : ℝ) * ((1 : ℝ) / 20) = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hinv_eq : (N : ℝ) ^ (-(1 : ℝ) / 20) = ((N : ℝ) ^ ((1 : ℝ) / 20))⁻¹ := by
    rw [show -(1 : ℝ) / 20 = -((1 : ℝ) / 20) by ring, Real.rpow_neg hN_pos.le]
  rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hN_pos _), hinv_eq]
  have hlt1 : ((N : ℝ) ^ ((1 : ℝ) / 20))⁻¹ ≤ (M : ℝ)⁻¹ := inv_anti₀ hM_pos hM_le
  have hlt2 : (M : ℝ)⁻¹ < ε := by
    rw [inv_lt_comm₀ hM_pos hε]
    exact one_div ε ▸ hM
  exact lt_of_le_of_lt hlt1 hlt2

/-- **Quantitative `O(N^{-1/20})` Density Error Bound on `2^K - 1 (mod 2^K)` With Finite
Stopping Time**: for every `K ≥ 1`, there exists `C > 0` such that for all `N ≥ 2`,
`|natRatio (fun n => 2 ≤ n ∧ n % 2^K = 2^K - 1 ∧ HasFiniteStoppingTime n) N - 2^(-K)| ≤ C * N^(-1/20)`. -/
theorem mersenne_finite_stoppingTime_density_error_le (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |natRatio (fun n => 2 ≤ n ∧ n % 2 ^ K = 2 ^ K - 1 ∧ HasFiniteStoppingTime n) N -
        (2 : ℝ) ^ (-(K : ℤ))| ≤ C * (N : ℝ) ^ (-(1 : ℝ) / 20) := by
  rcases card_not_hasFiniteStoppingTime_le with ⟨C₀, hC₀, hbd⟩
  refine ⟨C₀ + 2, by linarith, fun N hN => ?_⟩
  have hM2 : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hzpow : (2 : ℝ) ^ (-(K : ℤ)) = ((2 : ℝ) ^ K)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hN1_le : (N : ℝ) ^ (-(1 : ℝ) / 20) ≥ (N : ℝ)⁻¹ := by
    rw [show -(1 : ℝ) / 20 = -((1 : ℝ) / 20) by ring, Real.rpow_neg hN_pos.le]
    have hle : (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((1 : ℝ) / 20)
          ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _) hle
  have hpow_div : (N : ℝ) ^ ((19 : ℝ) / 20) / (N : ℝ) = (N : ℝ) ^ (-(1 : ℝ) / 20) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]
    congr 1; norm_num
  set P := fun n : ℕ => 2 ≤ n ∧ n % 2 ^ K = 2 ^ K - 1 ∧ HasFiniteStoppingTime n
  have hnatP : natRatio P N = (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) := by
    unfold natRatio
    congr 3
    ext n; simp
  set S_mod := (Finset.Icc 1 N).filter (fun n : ℕ => n % 2 ^ K = 2 ^ K - 1)
  have hS_mod_card : S_mod.card = (N + 1) / 2 ^ K := card_Icc_mod_eq_sub_one hM2 N
  -- Upper bound on `natRatio P N`
  have hupper_card : ((Finset.Icc 1 N).filter P).card ≤ (N + 1) / 2 ^ K := by
    rw [← hS_mod_card]
    refine Finset.card_le_card fun n hn => ?_
    simp only [S_mod, P, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2.1⟩
  have hdiv_leR : (((N + 1) / 2 ^ K : ℕ) : ℝ) ≤ ((N : ℝ) + 1) / (2 : ℝ) ^ K := by
    rw [le_div_iff₀ h2K_pos]
    have hmul : (N + 1) / 2 ^ K * 2 ^ K ≤ N + 1 := Nat.div_mul_le_self (N + 1) (2 ^ K)
    exact_mod_cast hmul
  have hupper_ratio : natRatio P N - (2 : ℝ) ^ (-(K : ℤ)) ≤ (C₀ + 2) * (N : ℝ) ^ (-(1 : ℝ) / 20) := by
    rw [hnatP]
    have h1 : (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) ≤
        (((N : ℝ) + 1) / (2 : ℝ) ^ K) / (N : ℝ) :=
      div_le_div_of_nonneg_right (le_trans (Nat.cast_le.mpr hupper_card) hdiv_leR) hN_pos.le
    have h2 : (((N : ℝ) + 1) / (2 : ℝ) ^ K) / (N : ℝ) =
        (2 : ℝ) ^ (-(K : ℤ)) + ((2 : ℝ) ^ K)⁻¹ * (N : ℝ)⁻¹ := by
      rw [hzpow]; field_simp
    have hinv2K_le1 : ((2 : ℝ) ^ K)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ h2K_pos]; exact_mod_cast (by omega : 1 ≤ 2 ^ K)
    have h3 : ((2 : ℝ) ^ K)⁻¹ * (N : ℝ)⁻¹ ≤ 1 * (N : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hinv2K_le1 (inv_nonneg.mpr hN_pos.le)
    have h4 : (N : ℝ)⁻¹ ≤ (C₀ + 2) * (N : ℝ) ^ (-(1 : ℝ) / 20) := by
      have hpos_rpow : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 20) := (Real.rpow_pos_of_pos hN_pos _).le
      nlinarith
    linarith
  -- Lower bound on `natRatio P N`
  have hsub_mod : S_mod ⊆
      (Finset.Icc 1 N).filter P ∪
      ({1} ∪ (Finset.Icc 2 N).filter (fun n => ¬ HasFiniteStoppingTime n)) := by
    intro n hn
    simp only [S_mod, Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, P]
    by_cases h1 : n = 1
    · exact Or.inr (Or.inl h1)
    · by_cases hfin : HasFiniteStoppingTime n
      · exact Or.inl ⟨hn.1, by omega, hn.2, hfin⟩
      · exact Or.inr (Or.inr ⟨⟨by omega, hn.1.2⟩, hfin⟩)
  have hlower_card : (N + 1) / 2 ^ K ≤
      ((Finset.Icc 1 N).filter P).card + 1 +
      ((Finset.Icc 2 N).filter (fun n => ¬ HasFiniteStoppingTime n)).card := by
    rw [← hS_mod_card]
    have h1 : S_mod.card ≤ ((Finset.Icc 1 N).filter P).card +
        (1 + ((Finset.Icc 2 N).filter (fun n => ¬ HasFiniteStoppingTime n)).card) := by
      calc S_mod.card
          ≤ ((Finset.Icc 1 N).filter P ∪
              ({1} ∪ (Finset.Icc 2 N).filter (fun n => ¬ HasFiniteStoppingTime n))).card :=
            Finset.card_le_card hsub_mod
        _ ≤ ((Finset.Icc 1 N).filter P).card +
              ({1} ∪ (Finset.Icc 2 N).filter (fun n => ¬ HasFiniteStoppingTime n)).card :=
            Finset.card_union_le _ _
        _ ≤ ((Finset.Icc 1 N).filter P).card +
              (({1} : Finset ℕ).card + ((Finset.Icc 2 N).filter (fun n => ¬ HasFiniteStoppingTime n)).card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = ((Finset.Icc 1 N).filter P).card +
              (1 + ((Finset.Icc 2 N).filter (fun n => ¬ HasFiniteStoppingTime n)).card) := by simp
    omega
  have hdiv_geR : (N : ℝ) / (2 : ℝ) ^ K - 1 ≤ (((N + 1) / 2 ^ K : ℕ) : ℝ) := by
    have hdm := Nat.div_add_mod (N + 1) (2 ^ K)
    have hml : (N + 1) % 2 ^ K < 2 ^ K := Nat.mod_lt _ (Nat.two_pow_pos K)
    have hineq : N ≤ 2 ^ K * ((N + 1) / 2 ^ K) + 2 ^ K := by omega
    have hineqR : (N : ℝ) ≤ (2 : ℝ) ^ K * (((N + 1) / 2 ^ K : ℕ) : ℝ) + (2 : ℝ) ^ K := by
      exact_mod_cast hineq
    have hdiv : (N : ℝ) / (2 : ℝ) ^ K ≤ (((N + 1) / 2 ^ K : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ h2K_pos]; linarith
    linarith
  have hlower_cardR : (N : ℝ) / (2 : ℝ) ^ K - 1 ≤
      (((Finset.Icc 1 N).filter P).card : ℝ) + 1 + C₀ * (N : ℝ) ^ ((19 : ℝ) / 20) := by
    have h1 : (((N + 1) / 2 ^ K : ℕ) : ℝ) ≤
        (((Finset.Icc 1 N).filter P).card : ℝ) + 1 +
          (((Finset.Icc 2 N).filter (fun n => ¬ HasFiniteStoppingTime n)).card : ℝ) := by
      exact_mod_cast hlower_card
    have h2 := hbd N hN
    linarith
  have hlower_ratio : (2 : ℝ) ^ (-(K : ℤ)) - natRatio P N ≤ (C₀ + 2) * (N : ℝ) ^ (-(1 : ℝ) / 20) := by
    rw [hnatP]
    have hdiv := div_le_div_of_nonneg_right hlower_cardR hN_pos.le
    have hL : ((N : ℝ) / (2 : ℝ) ^ K - 1) / (N : ℝ) = (2 : ℝ) ^ (-(K : ℤ)) - (N : ℝ)⁻¹ := by
      rw [hzpow]; field_simp
    have hR : ((((Finset.Icc 1 N).filter P).card : ℝ) + 1 + C₀ * (N : ℝ) ^ ((19 : ℝ) / 20)) / (N : ℝ) =
        (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ +
          C₀ * ((N : ℝ) ^ ((19 : ℝ) / 20) / (N : ℝ)) := by ring
    rw [hL, hR, hpow_div] at hdiv
    linarith
  rw [abs_le]
  exact ⟨by linarith, hupper_ratio⟩

/-- **Exact Natural Density `2^{-K}` of `{n | 2 ≤ n ∧ n % 2^K = 2^K - 1 ∧ HasFiniteStoppingTime n}`**:
the natural-density counting ratio converges to `2^{-K}` as `N → ∞`. -/
theorem tendsto_natRatio_mersenne_finite_stoppingTime (K : ℕ) (hK : 1 ≤ K) :
    Filter.Tendsto
      (natRatio (fun n => 2 ≤ n ∧ n % 2 ^ K = 2 ^ K - 1 ∧ HasFiniteStoppingTime n))
      Filter.atTop (nhds ((2 : ℝ) ^ (-(K : ℤ)))) := by
  rcases mersenne_finite_stoppingTime_density_error_le K hK with ⟨C, _, herr⟩
  have hzero : Filter.Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(1 : ℝ) / 20)) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using tendsto_rpow_neg_one_div_twenty.const_mul C
  have hlo : Filter.Tendsto
      (fun N : ℕ => (2 : ℝ) ^ (-(K : ℤ)) - C * (N : ℝ) ^ (-(1 : ℝ) / 20))
      Filter.atTop (nhds ((2 : ℝ) ^ (-(K : ℤ)))) := by
    simpa [sub_zero] using hzero.const_sub ((2 : ℝ) ^ (-(K : ℤ)))
  have hhi : Filter.Tendsto
      (fun N : ℕ => (2 : ℝ) ^ (-(K : ℤ)) + C * (N : ℝ) ^ (-(1 : ℝ) / 20))
      Filter.atTop (nhds ((2 : ℝ) ^ (-(K : ℤ)))) := by
    simpa [add_zero] using hzero.const_add ((2 : ℝ) ^ (-(K : ℤ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2, fun N hN => ?_⟩
    have h := (abs_le.mp (herr N hN)).1
    linarith
  · refine Filter.eventually_atTop.mpr ⟨2, fun N hN => ?_⟩
    have h := (abs_le.mp (herr N hN)).2
    linarith

/-- Exact lower natural density `2^{-K}` of `{n | 2 ≤ n ∧ n % 2^K = 2^K - 1 ∧ HasFiniteStoppingTime n}`. -/
theorem lowerNatDensity_mersenne_finite_stoppingTime (K : ℕ) (hK : 1 ≤ K) :
    lowerNatDensity (fun n => 2 ≤ n ∧ n % 2 ^ K = 2 ^ K - 1 ∧ HasFiniteStoppingTime n) =
      (2 : ℝ) ^ (-(K : ℤ)) :=
  (tendsto_natRatio_mersenne_finite_stoppingTime K hK).liminf_eq

/-- Exact upper natural density `2^{-K}` of `{n | 2 ≤ n ∧ n % 2^K = 2^K - 1 ∧ HasFiniteStoppingTime n}`. -/
theorem upperNatDensity_mersenne_finite_stoppingTime (K : ℕ) (hK : 1 ≤ K) :
    upperNatDensity (fun n => 2 ≤ n ∧ n % 2 ^ K = 2 ^ K - 1 ∧ HasFiniteStoppingTime n) =
      (2 : ℝ) ^ (-(K : ℤ)) :=
  (tendsto_natRatio_mersenne_finite_stoppingTime K hK).limsup_eq

/-- **Arbitrarily Large Finite Stopping Times With Positive Natural Density `≥ 2^{-K}`**:
for EVERY `K ≥ 1`, `{n | 2 ≤ n ∧ HasFiniteStoppingTime n ∧ K < stoppingTime n}` has lower
natural density at least `2^{-K} > 0`. -/
theorem lowerNatDensity_large_finite_stoppingTime (K : ℕ) (hK : 1 ≤ K) :
    (2 : ℝ) ^ (-(K : ℤ)) ≤
      lowerNatDensity (fun n => 2 ≤ n ∧ HasFiniteStoppingTime n ∧ K < stoppingTime n) := by
  rw [← lowerNatDensity_mersenne_finite_stoppingTime K hK]
  exact lowerNatDensity_mono_imp fun n ⟨hn2, hmod, hfin⟩ =>
    ⟨hn2, hfin, stoppingTime_gt_of_mod_two_pow_sub_one hn2 hmod hfin⟩

/-- For EVERY `K : ℕ`, there are infinitely many integers `n ≥ 2` with verified finite stopping
time strictly exceeding `K`. -/
theorem infinite_large_finite_stoppingTime (K : ℕ) :
    Set.Infinite {n : ℕ | 2 ≤ n ∧ HasFiniteStoppingTime n ∧ K < stoppingTime n} := by
  let K' : ℕ := max 1 K
  have hK' : 1 ≤ K' := le_max_left _ _
  have hKK' : K ≤ K' := le_max_right _ _
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(K' : ℤ)) := by positivity
  have htend := tendsto_natRatio_mersenne_finite_stoppingTime K' hK'
  have hev := (tendsto_order.mp htend).1 ((2 : ℝ) ^ (-(K' : ℤ)) / 2) (by linarith)
  rcases Filter.eventually_atTop.mp hev with ⟨N₀, hN₀⟩
  rw [Set.infinite_iff_exists_gt]
  intro M
  let N : ℕ := max (max N₀ 2) (Nat.ceil ((2 * (M : ℝ) + 2) / ((2 : ℝ) ^ (-(K' : ℤ)) / 2)) + 1)
  have hN_ge : N₀ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let Q := fun n : ℕ => 2 ≤ n ∧ n % 2 ^ K' = 2 ^ K' - 1 ∧ HasFiniteStoppingTime n
  have hratio_gt : (2 : ℝ) ^ (-(K' : ℤ)) / 2 < natRatio Q N := hN₀ N hN_ge
  have hnatQ : natRatio Q N = (((Finset.Icc 1 N).filter Q).card : ℝ) / (N : ℝ) := by
    unfold natRatio
    congr 3
    ext n; simp
  rw [hnatQ] at hratio_gt
  have hcard_gt : ((2 : ℝ) ^ (-(K' : ℤ)) / 2) * (N : ℝ) < (((Finset.Icc 1 N).filter Q).card : ℝ) :=
    (lt_div_iff₀ hN_pos).mp hratio_gt
  have hN_big : (2 * (M : ℝ) + 2) / ((2 : ℝ) ^ (-(K' : ℤ)) / 2) < (N : ℝ) := by
    have h1 : (2 * (M : ℝ) + 2) / ((2 : ℝ) ^ (-(K' : ℤ)) / 2) ≤
        ((Nat.ceil ((2 * (M : ℝ) + 2) / ((2 : ℝ) ^ (-(K' : ℤ)) / 2)) : ℕ) : ℝ) :=
      Nat.le_ceil _
    have h2 : Nat.ceil ((2 * (M : ℝ) + 2) / ((2 : ℝ) ^ (-(K' : ℤ)) / 2)) + 1 ≤ N :=
      le_max_right _ _
    have h2R : ((Nat.ceil ((2 * (M : ℝ) + 2) / ((2 : ℝ) ^ (-(K' : ℤ)) / 2)) : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast h2
    linarith
  have hcard_gtM : (M : ℝ) < (((Finset.Icc 1 N).filter Q).card : ℝ) := by
    have hmul : 2 * (M : ℝ) + 2 < ((2 : ℝ) ^ (-(K' : ℤ)) / 2) * (N : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(K' : ℤ)) / 2)).mp hN_big
      linarith
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hcard_nat : M < ((Finset.Icc 1 N).filter Q).card := Nat.cast_lt.mp hcard_gtM
  by_contra hall
  push Not at hall
  have hsub : (Finset.Icc 1 N).filter Q ⊆ Finset.Icc 1 M := by
    intro n hn
    simp only [Q, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨hn.1.1, hall n ?_⟩
    have hgt := stoppingTime_gt_of_mod_two_pow_sub_one hn.2.1 hn.2.2.1 hn.2.2.2
    exact ⟨hn.2.1, hn.2.2.2, lt_of_le_of_lt hKK' hgt⟩
  have hleM := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hleM
  omega

end DenseLargeStoppingTimes

end
