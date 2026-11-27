module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.KrasikovLagarias
public import Collatz.ExtremalOrbitsAndTotalStoppingTime
public import Collatz.ApplegateLagariasTreeGrowth
public import Collatz.Log23CF

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Unconditional Applegate–Lagarias Total Stopping Time Lower Bounds Across All Three Collatz Maps

This module proves constructive, unconditional lower bounds for the total stopping time of
Collatz iterates simultaneously across all three standard formulations of the `3n + 1` dynamics —
**Compressed Collatz (`T`)**, **Standard Collatz (`C`)**, and **Accelerated Syracuse (`S`)** —
with **zero `-ε` loss**, **explicit `ReachesOne n` witnesses**, and **pure-kernel `rfl`**
certificates (default compiler options, purely finite sums, and elementary single-variable calculus).

1. **§1 (`TropicalBackwardEngine`) — Exact `2×`-Compressed Tropical Max-Min Potential Game**:
   - Exact total stopping times `compTotalStoppingTime` (reused from
     `Collatz.ExtremalOrbitsAndTotalStoppingTime`), `stdTotalStoppingTime`, and
     `syrTotalStoppingTime`.
   - The `2×`-compressed `3^{m-1}`-state Tropical certificate predicate `IsTropicalCert m p q v`
     on residue classes `a = 3 * i + 2 (mod 3^m)`.
   - **Constructive Infinite-Family Theorem (`tropicalCert_construct_sequence`)**: starting at
     `x₀ = 8`, constructs an explicit computable sequence `(x_t, d_t, k₁(t))` with
     `5 ≤ x_t`, `x_t % 3 = 2`, `ReachesOne x_t`, exact stopping times
     `compTotalStoppingTime x_t = d_t + 3`, `stdTotalStoppingTime x_t = d_t + k₁(t) + 3`,
     `syrTotalStoppingTime (stripTwos x_t) = k₁(t)`, exact growth bound
     `3^{k₁(t)} * x_t ≤ 8 * 2^{d_t}`, potential invariant
     `p * d_t + v 2 ≤ q * k₁(t) + v (tropIdx m x_t)`, and unboundedness of both `x_t` and
     `stripTwos x_t`.
   - **Universal Simultaneous All-Three-Map Lower Bounds (`tropicalCert_stopping_time_lower_bounds`,
     `tropicalCert_ratio_lower_bounds`)**: zero `-ε` loss simultaneous lower bounds
     `q / (q log 2 - p log 3)`, `(p + q) / (q log 2 - p log 3)`, and `p / (q log 2 - p log 3)`.

2. **§2 (`TropicalCertLadder`) — Pure-Kernel `TriTree` Soundness & Certified Ladder (`m = 5, 7, 9, 10`)**:
   - Pure-kernel `TriTree` verifier `checkTropRow` / `checkTropSub` with full soundness bridge
     `isTropicalCert_of_triTree` directly onto `IsTropicalCert`.
   - Pure-kernel `rfl` certificates at `m = 5` (`81` states, `p/q = 2/5`, `c_T > 3.94, c_C > 5.51, c_S > 1.57`),
     `m = 7` (`729` states, `p/q = 5/12`, `c_T > 4.24, c_C > 6.01, c_S > 1.77`),
     `m = 9` (`6,561` states, `p/q = 4/9`, `c_T > 4.88, c_C > 7.05, c_S > 2.16`), and
     `m = 10` (`19,683` states, `p/q = 9/20`, `c_T > 5.03, c_C > 7.29, c_S > 2.26`).

3. **§3 (`BaselinesAndWeightedTreeBridge`) — Elementary `2^k` / `2^k - 1` Baselines & `W_k^{(γ)}` Integral-Test Theorem**:
   - Exact `2^k` stopping times (`compTotalStoppingTime_pow_two`, `stdTotalStoppingTime_pow_two`,
     `syrTotalStoppingTime_pow_two`) and `2^k - 1` climbing lower bounds
     (`compTotalStoppingTime_mersenne_lower`, `stdTotalStoppingTime_mersenne_lower`), proving our
     Tropical certificates strictly beat `2^k - 1` already at `m = 5` and by `> +1.30` (on `T`) /
     `> +2.10` (on `C`) at `m = 10`.
   - General elementary MVT telescoping **Weighted-Tree `W_k^{(γ)}` Integral-Test Theorem**
     (`weightedPredSum_integral_test_bound`) and exact `γ → +∞` Tropical limit identity
     (`tropical_limit_of_weighted_exponent`).

4. **§4 (`MasterStoppingTimeTheorem`) — Master Unconditional Total-Stopping-Time Theorem**:
   - Bundles the record certified bounds (`c_T > 503/100`, `c_C > 729/100`, `c_S > 226/100`),
     zero-`-ε`-loss simultaneous witnesses, ladder progression, `2^k - 1` superiority, and
     `W_k^{(γ)}` integral-test bridge in `applegate_lagarias_stopping_time_master`.
-/

@[expose] public section

/-! ## §1. Exact Tropical Max-Min Potential Game & Constructive Backward-Orbit Engine -/

section TropicalBackwardEngine

open scoped Classical

/-! ### 1.1 Exact Total Stopping Times Across `T`, `C`, and `S` -/

/-- Standard Collatz total stopping time: least `k` with `collatzIter k n = 1`
(or `0` if `¬ ReachesOne n`). Matches `totalStoppingTime` identically. -/
noncomputable def stdTotalStoppingTime (n : ℕ) : ℕ :=
  totalStoppingTime n

/-- Accelerated Syracuse total stopping time: least `k` with `syracuseIter k n = 1`
(or `0` if `¬ SyracuseReachesOne n`). -/
noncomputable def syrTotalStoppingTime (n : ℕ) : ℕ :=
  if h : ∃ k : ℕ, syracuseIter k n = 1 then Nat.find h else 0

theorem stdTotalStoppingTime_eq_totalStoppingTime (n : ℕ) :
    stdTotalStoppingTime n = totalStoppingTime n := rfl

theorem compIter_compTotalStoppingTime {n : ℕ} (hr : ReachesOne n) :
    compIter (compTotalStoppingTime n) n = 1 := by
  have hex : ∃ k : ℕ, compIter k n = 1 := (reachesOne_iff_exists_compIter_eq_one n).mp hr
  unfold compTotalStoppingTime
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

theorem compTotalStoppingTime_le_of_eq_one {n k : ℕ} (hk : compIter k n = 1) :
    compTotalStoppingTime n ≤ k := by
  have hex : ∃ j : ℕ, compIter j n = 1 := ⟨k, hk⟩
  unfold compTotalStoppingTime
  rw [dite_eq_left hex]
  exact Nat.find_min' hex hk

theorem compTotalStoppingTime_one : compTotalStoppingTime 1 = 0 := by
  exact Nat.eq_zero_of_le_zero (compTotalStoppingTime_le_of_eq_one (k := 0) (by simp [compIter_zero]))

theorem compTotalStoppingTime_step_eq_add_one {n : ℕ} (hn : 2 ≤ n) (hr : ReachesOne n) :
    compTotalStoppingTime n = compTotalStoppingTime (compStep n) + 1 := by
  have hk_eq : compIter (compTotalStoppingTime n) n = 1 := compIter_compTotalStoppingTime hr
  have hk_pos : 1 ≤ compTotalStoppingTime n := by
    by_contra h0
    have hzero : compTotalStoppingTime n = 0 := by omega
    rw [hzero, compIter_zero] at hk_eq
    omega
  have hr_step : ReachesOne (compStep n) := by
    rw [reachesOne_iff_exists_compIter_eq_one]
    refine ⟨compTotalStoppingTime n - 1, ?_⟩
    have h1 : compTotalStoppingTime n = (compTotalStoppingTime n - 1) + 1 := by omega
    rw [h1, compIter_succ] at hk_eq
    exact hk_eq
  have hle1 : compTotalStoppingTime (compStep n) ≤ compTotalStoppingTime n - 1 := by
    apply compTotalStoppingTime_le_of_eq_one
    have h1 : compTotalStoppingTime n = (compTotalStoppingTime n - 1) + 1 := by omega
    rw [h1, compIter_succ] at hk_eq
    exact hk_eq
  have hle2 : compTotalStoppingTime n ≤ compTotalStoppingTime (compStep n) + 1 := by
    apply compTotalStoppingTime_le_of_eq_one
    rw [compIter_succ]
    exact compIter_compTotalStoppingTime hr_step
  omega

theorem stdTotalStoppingTime_step_eq_add_one {n : ℕ} (hn : 2 ≤ n) (hr : ReachesOne n) :
    stdTotalStoppingTime n = stdTotalStoppingTime (collatzStep n) + 1 :=
  totalStoppingTime_step_eq_add_one hn hr

theorem syracuseIter_syrTotalStoppingTime {n : ℕ} (hr : SyracuseReachesOne n) :
    syracuseIter (syrTotalStoppingTime n) n = 1 := by
  have hex : ∃ k : ℕ, syracuseIter k n = 1 := hr
  unfold syrTotalStoppingTime
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

theorem syrTotalStoppingTime_le_of_eq_one {n k : ℕ} (hk : syracuseIter k n = 1) :
    syrTotalStoppingTime n ≤ k := by
  have hex : ∃ j : ℕ, syracuseIter j n = 1 := ⟨k, hk⟩
  unfold syrTotalStoppingTime
  rw [dite_eq_left hex]
  exact Nat.find_min' hex hk

theorem syrTotalStoppingTime_one : syrTotalStoppingTime 1 = 0 := by
  exact Nat.eq_zero_of_le_zero (syrTotalStoppingTime_le_of_eq_one (k := 0) rfl)

theorem syrTotalStoppingTime_step_eq_add_one {n : ℕ} (hn : 2 ≤ n)
    (hr : SyracuseReachesOne (syracuseStep n)) :
    syrTotalStoppingTime n = syrTotalStoppingTime (syracuseStep n) + 1 := by
  have hr_n : SyracuseReachesOne n := by
    rcases hr with ⟨k, hk⟩
    exact ⟨k + 1, by simpa [syracuseIter, Function.iterate_succ_apply] using hk⟩
  have hk_eq : syracuseIter (syrTotalStoppingTime n) n = 1 := syracuseIter_syrTotalStoppingTime hr_n
  have hk_pos : 1 ≤ syrTotalStoppingTime n := by
    by_contra h0
    have hzero : syrTotalStoppingTime n = 0 := by omega
    rw [hzero] at hk_eq
    simp only [syracuseIter, Function.iterate_zero, id_eq] at hk_eq
    omega
  have hle1 : syrTotalStoppingTime (syracuseStep n) ≤ syrTotalStoppingTime n - 1 := by
    apply syrTotalStoppingTime_le_of_eq_one
    have h1 : syrTotalStoppingTime n = (syrTotalStoppingTime n - 1) + 1 := by omega
    rw [h1] at hk_eq
    simpa [syracuseIter, Function.iterate_succ_apply] using hk_eq
  have hle2 : syrTotalStoppingTime n ≤ syrTotalStoppingTime (syracuseStep n) + 1 := by
    apply syrTotalStoppingTime_le_of_eq_one
    simpa [syracuseIter, Function.iterate_succ_apply] using syracuseIter_syrTotalStoppingTime hr
  omega

theorem compTotalStoppingTime_eight : compTotalStoppingTime 8 = 3 := by
  have h4 : ReachesOne 4 := ⟨2, by decide⟩
  have h2 : ReachesOne 2 := ⟨1, by decide⟩
  have h8 : ReachesOne 8 := ⟨3, by decide⟩
  rw [compTotalStoppingTime_step_eq_add_one (by omega) h8]
  have hc8 : compStep 8 = 4 := by decide
  rw [hc8, compTotalStoppingTime_step_eq_add_one (by omega) h4]
  have hc4 : compStep 4 = 2 := by decide
  rw [hc4, compTotalStoppingTime_step_eq_add_one (by omega) h2]
  have hc2 : compStep 2 = 1 := by decide
  rw [hc2, compTotalStoppingTime_one]

theorem stdTotalStoppingTime_eight : stdTotalStoppingTime 8 = 3 := by
  have h : (8 : ℕ) = 2 ^ 3 := by norm_num
  rw [stdTotalStoppingTime_eq_totalStoppingTime, h, totalStoppingTime_pow_two]

/-! ### 1.2 `2×`-Compressed Tropical Max-Min Potential Certificate & Constructive Orbit -/

/-- Minimum over the three `3^{m-2}`-lifted preimage indices `{b, b + 3^{m-2}, b + 2 * 3^{m-2}}`. -/
def tropMin3 (m : ℕ) (v : ℕ → ℕ) (b : ℕ) : ℕ :=
  min (v b) (min (v (b + 3 ^ (m - 2))) (v (b + 2 * 3 ^ (m - 2))))

/-- Compressed `3^{m-1}`-state index for `x ≡ 2 (mod 3)`: `tropIdx m x = (x % 3^m) / 3`. -/
def tropIdx (m x : ℕ) : ℕ :=
  (x % 3 ^ m) / 3

/-- The `2×`-compressed `3^{m-1}`-state Tropical Max-Min Potential certificate predicate
on residue classes `a = 3 * i + 2 (mod 3^m)` for rational slope `p / q`. -/
def IsTropicalCert (m p q : ℕ) (v : ℕ → ℕ) : Prop :=
  2 ≤ m ∧ 1 ≤ p ∧ 1 ≤ q ∧
  ∀ i < 3 ^ (m - 1),
    v i + 2 * p ≤ v ((4 * i + 2) % 3 ^ (m - 1)) ∨
    (i % 3 = 0 ∧ v i + 2 * p ≤ tropMin3 m v ((4 * (i / 3)) % 3 ^ (m - 2)) + q) ∨
    (i % 3 = 2 ∧ v i + p ≤ tropMin3 m v ((2 * (i / 3) + 1) % 3 ^ (m - 2)) + q)

/-- Explicit computable backward step of the Tropical policy on `(x, d, k₁)`. -/
def tropStep (m p q : ℕ) (v : ℕ → ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let x := st.1
  let d := st.2.1
  let k1 := st.2.2
  let i := tropIdx m x
  let M3 := 3 ^ (m - 2)
  if i % 3 = 2 ∧ v i + p ≤ tropMin3 m v ((2 * (i / 3) + 1) % M3) + q then
    ((2 * x - 1) / 3, d + 1, k1 + 1)
  else if i % 3 = 0 ∧ v i + 2 * p ≤ tropMin3 m v ((4 * (i / 3)) % M3) + q then
    ((4 * x - 2) / 3, d + 2, k1 + 1)
  else
    (4 * x, d + 2, k1)

/-- Constructive infinite Tropical backward sequence starting at `(x₀, d₀, k₁(0)) = (8, 0, 0)`. -/
def tropSeq (m p q : ℕ) (v : ℕ → ℕ) (t : ℕ) : ℕ × ℕ × ℕ :=
  (tropStep m p q v)^[t] (8, 0, 0)

private theorem pow_three_decomp {m : ℕ} (hm : 2 ≤ m) :
    3 ^ m = 3 * 3 ^ (m - 1) ∧ 3 ^ (m - 1) = 3 * 3 ^ (m - 2) ∧ 3 ^ m = 9 * 3 ^ (m - 2) := by
  have h1 : m = (m - 1) + 1 := by omega
  have h2 : m - 1 = (m - 2) + 1 := by omega
  have hp1 : 3 ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [h1]
    rw [pow_succ, mul_comm]
  have hp2 : 3 ^ (m - 1) = 3 * 3 ^ (m - 2) := by
    conv_lhs => rw [h2]
    rw [pow_succ, mul_comm]
  exact ⟨hp1, hp2, by omega⟩

private theorem tropIdx_lt {m x : ℕ} (hm : 2 ≤ m) : tropIdx m x < 3 ^ (m - 1) := by
  have ⟨hp1, _, _⟩ := pow_three_decomp hm
  have hpos : 0 < 3 ^ m := pow_pos (by decide) m
  have hmod : x % 3 ^ m < 3 ^ m := Nat.mod_lt x hpos
  unfold tropIdx
  omega

private theorem mod_pow_three_eq_three_mul_tropIdx {m x : ℕ} (hm : 2 ≤ m) (hx3 : x % 3 = 2) :
    x % 3 ^ m = 3 * tropIdx m x + 2 := by
  have ⟨hp1, _, _⟩ := pow_three_decomp hm
  have h3dvd : 3 ∣ 3 ^ m := ⟨3 ^ (m - 1), hp1⟩
  have hmod3 : (x % 3 ^ m) % 3 = 2 := by
    rw [Nat.mod_mod_of_dvd x h3dvd, hx3]
  unfold tropIdx
  omega

private theorem tropIdx_eight {m : ℕ} (hm : 2 ≤ m) : tropIdx m 8 = 2 := by
  have h9 : 9 ≤ 3 ^ m := by
    have ⟨_, _, hp9⟩ := pow_three_decomp hm
    have hpos : 1 ≤ 3 ^ (m - 2) := Nat.one_le_pow _ _ (by decide)
    omega
  unfold tropIdx
  rw [Nat.mod_eq_of_lt (by omega : 8 < 3 ^ m)]

private theorem tropMin3_le_of_mod_eq {m : ℕ} (hm : 2 ≤ m) (v : ℕ → ℕ) {j b : ℕ}
    (hj : j < 3 ^ (m - 1)) (hmod : j % 3 ^ (m - 2) = b) :
    tropMin3 m v b ≤ v j := by
  have ⟨_, hp2, _⟩ := pow_three_decomp hm
  have hdiv : j / 3 ^ (m - 2) < 3 := by
    apply Nat.div_lt_of_lt_mul
    rw [mul_comm, ← hp2]
    exact hj
  have hj_eq : 3 ^ (m - 2) * (j / 3 ^ (m - 2)) + b = j := by
    rw [← hmod]
    exact Nat.div_add_mod j (3 ^ (m - 2))
  unfold tropMin3
  match hq : j / 3 ^ (m - 2) with
  | 0 =>
    rw [hq, mul_zero, zero_add] at hj_eq
    rw [← hj_eq]; exact min_le_left _ _
  | 1 =>
    rw [hq, mul_one, add_comm] at hj_eq
    rw [← hj_eq]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  | 2 =>
    rw [hq, mul_comm, add_comm] at hj_eq
    rw [← hj_eq]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  | n + 3 =>
    rw [hq] at hdiv
    omega

private theorem stripTwos_two_mul {n : ℕ} (hn : 0 < n) : stripTwos (2 * n) = stripTwos n := by
  rw [stripTwos_even (by omega) (by omega), Nat.mul_div_right _ (by decide)]

private theorem stripTwos_le (n : ℕ) : stripTwos n ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp [stripTwos, stripTwosAux]
  · have hmul := twoVal_mul_stripTwos n
    have hp : 1 ≤ 2 ^ twoVal n := Nat.one_le_pow _ _ (by decide)
    calc stripTwos n = 1 * stripTwos n := (one_mul _).symm
      _ ≤ 2 ^ twoVal n * stripTwos n := Nat.mul_le_mul_right _ hp
      _ = n := hmul

private theorem tropIdx_four_mul {m x : ℕ} (hm : 2 ≤ m) (hx3 : x % 3 = 2) :
    tropIdx m (4 * x) = (4 * tropIdx m x + 2) % 3 ^ (m - 1) := by
  have ⟨hp1, _, _⟩ := pow_three_decomp hm
  have hxmod := mod_pow_three_eq_three_mul_tropIdx hm hx3
  have hN : 0 < 3 ^ (m - 1) := pow_pos (by decide) (m - 1)
  have hdiv : 3 ^ m * (x / 3 ^ m) + (3 * tropIdx m x + 2) = x := by
    rw [← hxmod]; exact Nat.div_add_mod x (3 ^ m)
  set A := 4 * tropIdx m x + 2
  have hAdiv : 3 ^ (m - 1) * (A / 3 ^ (m - 1)) + A % 3 ^ (m - 1) = A :=
    Nat.div_add_mod A (3 ^ (m - 1))
  have h4x_eq : 4 * x = 3 ^ m * (4 * (x / 3 ^ m) + A / 3 ^ (m - 1)) + (3 * (A % 3 ^ (m - 1)) + 2) := by
    have h1 : 4 * x = 4 * (3 ^ m * (x / 3 ^ m)) + (3 * A + 2) := by
      have : 4 * (3 * tropIdx m x + 2) = 3 * A + 2 := by dsimp only [A]; ring
      linarith
    have h2 : 3 * A + 2 = 3 ^ m * (A / 3 ^ (m - 1)) + (3 * (A % 3 ^ (m - 1)) + 2) := by
      rw [hp1]
      linarith
    linarith
  have hlt : 3 * (A % 3 ^ (m - 1)) + 2 < 3 ^ m := by
    have := Nat.mod_lt A hN
    omega
  unfold tropIdx
  rw [h4x_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  omega

private theorem tropIdx_o2_mod {m x : ℕ} (hm : 2 ≤ m) (hx3 : x % 3 = 2)
    (hi2 : tropIdx m x % 3 = 2) :
    tropIdx m ((2 * x - 1) / 3) % 3 ^ (m - 2) =
      (2 * (tropIdx m x / 3) + 1) % 3 ^ (m - 2) ∧
    ((2 * x - 1) / 3) % 3 = 2 ∧
    3 * ((2 * x - 1) / 3) = 2 * x - 1 := by
  have ⟨_, _, hp9⟩ := pow_three_decomp hm
  have hxmod := mod_pow_three_eq_three_mul_tropIdx hm hx3
  have hM3_pos : 0 < 3 ^ (m - 2) := pow_pos (by decide) (m - 2)
  set qx := x / 3 ^ m
  set r := tropIdx m x / 3
  have hx_eq : x = 9 * 3 ^ (m - 2) * qx + 9 * r + 8 := by
    have hdiv : 3 ^ m * qx + (3 * tropIdx m x + 2) = x := by
      rw [← hxmod]; exact Nat.div_add_mod x (3 ^ m)
    have hid : tropIdx m x = 3 * r + 2 := by omega
    rw [hid, hp9] at hdiv
    linarith
  have h2x : 2 * x = 3 * (6 * 3 ^ (m - 2) * qx + 6 * r + 5) + 1 := by rw [hx_eq]; ring
  have h2x1 : 2 * x - 1 = 3 * (6 * 3 ^ (m - 2) * qx + 6 * r + 5) := by omega
  have hx'_eq : (2 * x - 1) / 3 = 6 * 3 ^ (m - 2) * qx + 6 * r + 5 := by
    rw [h2x1, Nat.mul_div_right _ (by decide)]
  have hmul3 : 3 * ((2 * x - 1) / 3) = 2 * x - 1 := by rw [hx'_eq, h2x1]
  have hx'3 : ((2 * x - 1) / 3) % 3 = 2 := by
    rw [hx'_eq, show 6 * 3 ^ (m - 2) * qx + 6 * r + 5 = 3 * (2 * 3 ^ (m - 2) * qx + 2 * r + 1) + 2 by ring]
    omega
  refine ⟨?_, hx'3, hmul3⟩
  have hmodM : ((2 * x - 1) / 3) % 3 ^ m = 3 * tropIdx m ((2 * x - 1) / 3) + 2 :=
    mod_pow_three_eq_three_mul_tropIdx hm hx'3
  have h3M3_dvd : 3 * 3 ^ (m - 2) ∣ 3 ^ m := ⟨3, by omega⟩
  have hmod3M3 : ((2 * x - 1) / 3) % (3 * 3 ^ (m - 2)) =
      (3 * tropIdx m ((2 * x - 1) / 3) + 2) % (3 * 3 ^ (m - 2)) := by
    rw [← hmodM, Nat.mod_mod_of_dvd _ h3M3_dvd]
  have hL : ((2 * x - 1) / 3) % (3 * 3 ^ (m - 2)) = 3 * ((2 * r + 1) % 3 ^ (m - 2)) + 2 := by
    rw [hx'_eq]
    have hdiv := Nat.div_add_mod (2 * r + 1) (3 ^ (m - 2))
    have h1 : 6 * 3 ^ (m - 2) * qx + 6 * r + 5 =
        (3 * 3 ^ (m - 2)) * (2 * qx + (2 * r + 1) / 3 ^ (m - 2)) +
          (3 * ((2 * r + 1) % 3 ^ (m - 2)) + 2) := by linarith
    have hlt : 3 * ((2 * r + 1) % 3 ^ (m - 2)) + 2 < 3 * 3 ^ (m - 2) := by
      have := Nat.mod_lt (2 * r + 1) hM3_pos; omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hR : (3 * tropIdx m ((2 * x - 1) / 3) + 2) % (3 * 3 ^ (m - 2)) =
      3 * (tropIdx m ((2 * x - 1) / 3) % 3 ^ (m - 2)) + 2 := by
    set J := tropIdx m ((2 * x - 1) / 3)
    have hdiv := Nat.div_add_mod J (3 ^ (m - 2))
    have h1 : 3 * J + 2 = (3 * 3 ^ (m - 2)) * (J / 3 ^ (m - 2)) +
        (3 * (J % 3 ^ (m - 2)) + 2) := by linarith
    have hlt : 3 * (J % 3 ^ (m - 2)) + 2 < 3 * 3 ^ (m - 2) := by
      have := Nat.mod_lt J hM3_pos; omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hL, hR] at hmod3M3
  omega

private theorem tropIdx_o0_mod {m x : ℕ} (hm : 2 ≤ m) (hx3 : x % 3 = 2)
    (hi0 : tropIdx m x % 3 = 0) :
    tropIdx m ((4 * x - 2) / 3) % 3 ^ (m - 2) =
      (4 * (tropIdx m x / 3)) % 3 ^ (m - 2) ∧
    ((4 * x - 2) / 3) % 3 = 2 ∧
    3 * ((4 * x - 2) / 3) = 4 * x - 2 ∧
    (4 * x - 2) / 3 = 2 * ((2 * x - 1) / 3) ∧
    3 * ((2 * x - 1) / 3) = 2 * x - 1 := by
  have ⟨_, _, hp9⟩ := pow_three_decomp hm
  have hxmod := mod_pow_three_eq_three_mul_tropIdx hm hx3
  have hM3_pos : 0 < 3 ^ (m - 2) := pow_pos (by decide) (m - 2)
  set qx := x / 3 ^ m
  set r := tropIdx m x / 3
  have hx_eq : x = 9 * 3 ^ (m - 2) * qx + 9 * r + 2 := by
    have hdiv : 3 ^ m * qx + (3 * tropIdx m x + 2) = x := by
      rw [← hxmod]; exact Nat.div_add_mod x (3 ^ m)
    have hid : tropIdx m x = 3 * r := by omega
    rw [hid, hp9] at hdiv
    linarith
  have h2x : 2 * x = 3 * (6 * 3 ^ (m - 2) * qx + 6 * r + 1) + 1 := by rw [hx_eq]; ring
  have h4x : 4 * x = 3 * (12 * 3 ^ (m - 2) * qx + 12 * r + 2) + 2 := by rw [hx_eq]; ring
  have h2x1 : 2 * x - 1 = 3 * (6 * 3 ^ (m - 2) * qx + 6 * r + 1) := by omega
  have h4x2 : 4 * x - 2 = 3 * (12 * 3 ^ (m - 2) * qx + 12 * r + 2) := by omega
  have hmid_eq : (2 * x - 1) / 3 = 6 * 3 ^ (m - 2) * qx + 6 * r + 1 := by
    rw [h2x1, Nat.mul_div_right _ (by decide)]
  have hx'_eq : (4 * x - 2) / 3 = 12 * 3 ^ (m - 2) * qx + 12 * r + 2 := by
    rw [h4x2, Nat.mul_div_right _ (by decide)]
  have hmul3 : 3 * ((4 * x - 2) / 3) = 4 * x - 2 := by rw [hx'_eq, h4x2]
  have hx'3 : ((4 * x - 2) / 3) % 3 = 2 := by
    rw [hx'_eq, show 12 * 3 ^ (m - 2) * qx + 12 * r + 2 = 3 * (4 * 3 ^ (m - 2) * qx + 4 * r) + 2 by ring]
    omega
  have htwice : (4 * x - 2) / 3 = 2 * ((2 * x - 1) / 3) := by rw [hx'_eq, hmid_eq]; ring
  have hmid3 : 3 * ((2 * x - 1) / 3) = 2 * x - 1 := by rw [hmid_eq, h2x1]
  refine ⟨?_, hx'3, hmul3, htwice, hmid3⟩
  have hmodM : ((4 * x - 2) / 3) % 3 ^ m = 3 * tropIdx m ((4 * x - 2) / 3) + 2 :=
    mod_pow_three_eq_three_mul_tropIdx hm hx'3
  have h3M3_dvd : 3 * 3 ^ (m - 2) ∣ 3 ^ m := ⟨3, by omega⟩
  have hmod3M3 : ((4 * x - 2) / 3) % (3 * 3 ^ (m - 2)) =
      (3 * tropIdx m ((4 * x - 2) / 3) + 2) % (3 * 3 ^ (m - 2)) := by
    rw [← hmodM, Nat.mod_mod_of_dvd _ h3M3_dvd]
  have hL : ((4 * x - 2) / 3) % (3 * 3 ^ (m - 2)) = 3 * ((4 * r) % 3 ^ (m - 2)) + 2 := by
    rw [hx'_eq]
    have hdiv := Nat.div_add_mod (4 * r) (3 ^ (m - 2))
    have h1 : 12 * 3 ^ (m - 2) * qx + 12 * r + 2 =
        (3 * 3 ^ (m - 2)) * (4 * qx + (4 * r) / 3 ^ (m - 2)) +
          (3 * ((4 * r) % 3 ^ (m - 2)) + 2) := by linarith
    have hlt : 3 * ((4 * r) % 3 ^ (m - 2)) + 2 < 3 * 3 ^ (m - 2) := by
      have := Nat.mod_lt (4 * r) hM3_pos; omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hR : (3 * tropIdx m ((4 * x - 2) / 3) + 2) % (3 * 3 ^ (m - 2)) =
      3 * (tropIdx m ((4 * x - 2) / 3) % 3 ^ (m - 2)) + 2 := by
    set J := tropIdx m ((4 * x - 2) / 3)
    have hdiv := Nat.div_add_mod J (3 ^ (m - 2))
    have h1 : 3 * J + 2 = (3 * 3 ^ (m - 2)) * (J / 3 ^ (m - 2)) +
        (3 * (J % 3 ^ (m - 2)) + 2) := by linarith
    have hlt : 3 * (J % 3 ^ (m - 2)) + 2 < 3 * 3 ^ (m - 2) := by
      have := Nat.mod_lt J hM3_pos; omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hL, hR] at hmod3M3
  omega

/-- **Constructive Infinite-Family Theorem (`tropicalCert_construct_sequence`)**:
From ANY valid `2×`-compressed Tropical certificate `IsTropicalCert m p q v`, the explicit
computable sequence `(x, d, k₁) = tropSeq m p q v t` starting at `(8, 0, 0)` satisfies ALL
exact stopping-time, growth, potential, and unboundedness invariants simultaneously across
`T`, `C`, and `S`. -/
theorem tropicalCert_construct_sequence {m p q : ℕ} {v : ℕ → ℕ}
    (hcert : IsTropicalCert m p q v) :
    (∀ t : ℕ,
      let st := tropSeq m p q v t
      let x := st.1
      let d := st.2.1
      let k1 := st.2.2
      5 ≤ x ∧ x % 3 = 2 ∧ t ≤ d ∧
      compIter d x = 8 ∧
      collatzIter (d + k1) x = 8 ∧
      syracuseIter k1 (stripTwos x) = 1 ∧
      ReachesOne x ∧ ReachesOne (stripTwos x) ∧ Odd (stripTwos x) ∧
      compTotalStoppingTime x = d + 3 ∧
      stdTotalStoppingTime x = d + k1 + 3 ∧
      syrTotalStoppingTime (stripTwos x) = k1 ∧
      3 ^ k1 * x ≤ 8 * 2 ^ d ∧
      p * d + v 2 ≤ q * k1 + v (tropIdx m x)) ∧
    (∀ B : ℕ, ∃ t : ℕ, B ≤ (tropSeq m p q v t).1) ∧
    (∀ B : ℕ, ∃ t : ℕ, B ≤ stripTwos (tropSeq m p q v t).1) := by
  rcases hcert with ⟨hm, hp, hq, hstep⟩
  have hinv : ∀ t : ℕ,
      let st := tropSeq m p q v t
      let x := st.1
      let d := st.2.1
      let k1 := st.2.2
      5 ≤ x ∧ x % 3 = 2 ∧ t ≤ d ∧
      compIter d x = 8 ∧
      collatzIter (d + k1) x = 8 ∧
      syracuseIter k1 (stripTwos x) = 1 ∧
      ReachesOne x ∧ ReachesOne (stripTwos x) ∧ Odd (stripTwos x) ∧
      compTotalStoppingTime x = d + 3 ∧
      stdTotalStoppingTime x = d + k1 + 3 ∧
      syrTotalStoppingTime (stripTwos x) = k1 ∧
      3 ^ k1 * x ≤ 8 * 2 ^ d ∧
      p * d + v 2 ≤ q * k1 + v (tropIdx m x) := by
    intro t
    induction t with
    | zero =>
      simp only [tropSeq, Function.iterate_zero, id_eq]
      have hstrip8 : stripTwos 8 = 1 := by decide
      have hr8 : ReachesOne 8 := ⟨3, by decide⟩
      have hr1 : ReachesOne 1 := ⟨0, by decide⟩
      refine ⟨by omega, by decide, by omega, rfl, rfl, ?_, hr8, ?_, ?_,
        compTotalStoppingTime_eight, stdTotalStoppingTime_eight, ?_, by norm_num, ?_⟩
      · rw [hstrip8]; rfl
      · rw [hstrip8]; exact hr1
      · rw [hstrip8]; exact ⟨0, by norm_num⟩
      · rw [hstrip8, syrTotalStoppingTime_one]
      · rw [tropIdx_eight hm]; omega
    | succ t ih =>
      rcases ih with ⟨hx5, hx3, htd, hTd, hCd, hSk, hrX, hrS, hoddS, hcompT, hstdT, hsyrT, hgrow, hpot⟩
      set st := tropSeq m p q v t
      set x := st.1
      set d := st.2.1
      set k1 := st.2.2
      have hsucc : tropSeq m p q v (t + 1) = tropStep m p q v (x, d, k1) := by
        simp [tropSeq, Function.iterate_succ_apply', st, x, d, k1]
      rw [hsucc]
      unfold tropStep
      dsimp only
      set i := tropIdx m x
      set M3 := 3 ^ (m - 2)
      have hi_lt : i < 3 ^ (m - 1) := tropIdx_lt hm
      by_cases hO2 : i % 3 = 2 ∧ v i + p ≤ tropMin3 m v ((2 * (i / 3) + 1) % M3) + q
      · -- Case O2: `x' = (2 * x - 1) / 3`, `d' = d + 1`, `k1' = k1 + 1`
        rw [ite_eq_left_of_eq_true _ _ (eq_true hO2)]
        dsimp only
        have ⟨hidx', hx'3, hmul3⟩ := tropIdx_o2_mod hm hx3 hO2.1
        set x' := (2 * x - 1) / 3
        have hx8 : 8 ≤ x := by
          have hxmod := mod_pow_three_eq_three_mul_tropIdx hm hx3
          have ⟨_, _, hp9⟩ := pow_three_decomp hm
          have h9dvd : 9 ∣ 3 ^ m := ⟨M3, hp9⟩
          have hx9 : x % 9 = 8 := by
            rw [← Nat.mod_mod_of_dvd x h9dvd, hxmod]
            omega
          omega
        have hx'5 : 5 ≤ x' := by omega
        have hx'odd : x' % 2 = 1 := by omega
        have hcomp_step : compStep x' = x := by
          rw [compStep_odd hx'odd]; omega
        have hcol1 : collatzStep x' = 2 * x := by
          rw [collatzStep_odd hx'odd]; omega
        have hcol2 : collatzStep (2 * x) = x := by
          rw [collatzStep_even (by omega)]; omega
        have hstrip' : stripTwos x' = x' := stripTwos_odd_self hx'odd
        have hsyr_step : syracuseStep x' = stripTwos x := by
          unfold syracuseStep
          have h31 : 3 * x' + 1 = 2 * x := by omega
          rw [h31, stripTwos_two_mul (by omega)]
        have hTd' : compIter (d + 1) x' = 8 := by
          rw [compIter_succ, hcomp_step, hTd]
        have hCd' : collatzIter (d + 1 + (k1 + 1)) x' = 8 := by
          have heq : d + 1 + (k1 + 1) = (d + k1) + 2 := by omega
          rw [heq, collatzIter_succ, hcol1, collatzIter_succ, hcol2, hCd]
        have hSk' : syracuseIter (k1 + 1) (stripTwos x') = 1 := by
          rw [hstrip']
          simpa [syracuseIter, Function.iterate_succ_apply, hsyr_step] using hSk
        have hrX' : ReachesOne x' :=
          (reachesOne_iff_exists_compIter_eq_one x').mpr
            ⟨d + 1 + 3, by rw [Nat.add_comm (d + 1) 3, compIter_add, hTd']; decide⟩
        have hrS' : ReachesOne (stripTwos x') := by
          rw [hstrip']; exact hrX'
        have hoddS' : Odd (stripTwos x') := by
          rw [hstrip']; exact Nat.odd_iff.mpr hx'odd
        have hcompT' : compTotalStoppingTime x' = d + 1 + 3 := by
          rw [compTotalStoppingTime_step_eq_add_one (by omega) hrX', hcomp_step, hcompT]
        have hr2x : ReachesOne (2 * x) := by
          rcases hrX with ⟨u, hu⟩
          exact ⟨u + 1, by rw [collatzIter_succ, hcol2, hu]⟩
        have hstdT' : stdTotalStoppingTime x' = d + 1 + (k1 + 1) + 3 := by
          rw [stdTotalStoppingTime_step_eq_add_one (by omega) hrX', hcol1,
              stdTotalStoppingTime_step_eq_add_one (by omega) hr2x, hcol2, hstdT]
          omega
        have hsyrT' : syrTotalStoppingTime (stripTwos x') = k1 + 1 := by
          rw [hstrip', syrTotalStoppingTime_step_eq_add_one (by omega) ⟨k1, by rw [hsyr_step]; exact hSk⟩,
              hsyr_step, hsyrT]
        have hgrow' : 3 ^ (k1 + 1) * x' ≤ 8 * 2 ^ (d + 1) := by
          calc 3 ^ (k1 + 1) * x' = 3 ^ k1 * (3 * x') := by rw [pow_succ]; ring
            _ ≤ 3 ^ k1 * (2 * x) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * (3 ^ k1 * x) := by ring
            _ ≤ 2 * (8 * 2 ^ d) := Nat.mul_le_mul_left 2 hgrow
            _ = 8 * 2 ^ (d + 1) := by rw [pow_succ]; ring
        have hmin_le : tropMin3 m v ((2 * (i / 3) + 1) % M3) ≤ v (tropIdx m x') :=
          tropMin3_le_of_mod_eq hm v (tropIdx_lt hm) hidx'
        have hpot' : p * (d + 1) + v 2 ≤ q * (k1 + 1) + v (tropIdx m x') := by
          have := hO2.2
          have h1 : p * (d + 1) = p * d + p := by ring
          have h2 : q * (k1 + 1) = q * k1 + q := by ring
          omega
        exact ⟨hx'5, hx'3, by omega, hTd', hCd', hSk', hrX', hrS', hoddS',
          hcompT', hstdT', hsyrT', hgrow', hpot'⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hO2)]
        by_cases hO0 : i % 3 = 0 ∧ v i + 2 * p ≤ tropMin3 m v ((4 * (i / 3)) % M3) + q
        · -- Case O0: `x' = (4 * x - 2) / 3 = 2 * mid`, `d' = d + 2`, `k1' = k1 + 1`
          rw [ite_eq_left_of_eq_true _ _ (eq_true hO0)]
          dsimp only
          have ⟨hidx', hx'3, hmul3, htwice, hmid3⟩ := tropIdx_o0_mod hm hx3 hO0.1
          set x' := (4 * x - 2) / 3
          set mid := (2 * x - 1) / 3
          have hx11 : 11 ≤ x := by
            have hxmod := mod_pow_three_eq_three_mul_tropIdx hm hx3
            have ⟨_, _, hp9⟩ := pow_three_decomp hm
            have h9dvd : 9 ∣ 3 ^ m := ⟨M3, hp9⟩
            have hx9 : x % 9 = 2 := by
              rw [← Nat.mod_mod_of_dvd x h9dvd, hxmod]
              omega
            omega
          have hmid7 : 7 ≤ mid := by omega
          have hx'5 : 5 ≤ x' := by omega
          have hx'even : x' % 2 = 0 := by omega
          have hmidodd : mid % 2 = 1 := by omega
          have hcomp1 : compStep x' = mid := by
            rw [compStep_even hx'even]; omega
          have hcomp2 : compStep mid = x := by
            rw [compStep_odd hmidodd]; omega
          have hcol1 : collatzStep x' = mid := by
            rw [collatzStep_even hx'even]; omega
          have hcol2 : collatzStep mid = 2 * x := by
            rw [collatzStep_odd hmidodd]; omega
          have hcol3 : collatzStep (2 * x) = x := by
            rw [collatzStep_even (by omega)]; omega
          have hstrip' : stripTwos x' = mid := by
            rw [htwice, stripTwos_two_mul (by omega), stripTwos_odd_self hmidodd]
          have hsyr_step : syracuseStep mid = stripTwos x := by
            unfold syracuseStep
            have h31 : 3 * mid + 1 = 2 * x := by omega
            rw [h31, stripTwos_two_mul (by omega)]
          have hTd' : compIter (d + 2) x' = 8 := by
            rw [compIter_succ, hcomp1, compIter_succ, hcomp2, hTd]
          have hCd' : collatzIter (d + 2 + (k1 + 1)) x' = 8 := by
            have heq : d + 2 + (k1 + 1) = (d + k1) + 3 := by omega
            rw [heq, collatzIter_succ, hcol1, collatzIter_succ, hcol2, collatzIter_succ, hcol3, hCd]
          have hSk' : syracuseIter (k1 + 1) (stripTwos x') = 1 := by
            rw [hstrip']
            simpa [syracuseIter, Function.iterate_succ_apply, hsyr_step] using hSk
          have hrX' : ReachesOne x' :=
            (reachesOne_iff_exists_compIter_eq_one x').mpr
              ⟨d + 2 + 3, by rw [Nat.add_comm (d + 2) 3, compIter_add, hTd']; decide⟩
          have hrMid : ReachesOne mid := by
            rcases hrX with ⟨u, hu⟩
            exact ⟨u + 2, by rw [collatzIter_succ, hcol2, collatzIter_succ, hcol3, hu]⟩
          have hr2x : ReachesOne (2 * x) := by
            rcases hrX with ⟨u, hu⟩
            exact ⟨u + 1, by rw [collatzIter_succ, hcol3, hu]⟩
          have hrS' : ReachesOne (stripTwos x') := by
            rw [hstrip']; exact hrMid
          have hoddS' : Odd (stripTwos x') := by
            rw [hstrip']; exact Nat.odd_iff.mpr hmidodd
          have hcompT' : compTotalStoppingTime x' = d + 2 + 3 := by
            rw [compTotalStoppingTime_step_eq_add_one (by omega) hrX', hcomp1,
                compTotalStoppingTime_step_eq_add_one (by omega) hrMid, hcomp2, hcompT]
          have hstdT' : stdTotalStoppingTime x' = d + 2 + (k1 + 1) + 3 := by
            rw [stdTotalStoppingTime_step_eq_add_one (by omega) hrX', hcol1,
                stdTotalStoppingTime_step_eq_add_one (by omega) hrMid, hcol2,
                stdTotalStoppingTime_step_eq_add_one (by omega) hr2x, hcol3, hstdT]
            omega
          have hsyrT' : syrTotalStoppingTime (stripTwos x') = k1 + 1 := by
            rw [hstrip', syrTotalStoppingTime_step_eq_add_one (by omega) ⟨k1, by rw [hsyr_step]; exact hSk⟩,
                hsyr_step, hsyrT]
          have hgrow' : 3 ^ (k1 + 1) * x' ≤ 8 * 2 ^ (d + 2) := by
            calc 3 ^ (k1 + 1) * x' = 3 ^ k1 * (3 * x') := by rw [pow_succ]; ring
              _ ≤ 3 ^ k1 * (4 * x) := Nat.mul_le_mul_left _ (by omega)
              _ = 4 * (3 ^ k1 * x) := by ring
              _ ≤ 4 * (8 * 2 ^ d) := Nat.mul_le_mul_left 4 hgrow
              _ = 8 * 2 ^ (d + 2) := by rw [pow_add]; ring
          have hmin_le : tropMin3 m v ((4 * (i / 3)) % M3) ≤ v (tropIdx m x') :=
            tropMin3_le_of_mod_eq hm v (tropIdx_lt hm) hidx'
          have hpot' : p * (d + 2) + v 2 ≤ q * (k1 + 1) + v (tropIdx m x') := by
            have := hO0.2
            have h1 : p * (d + 2) = p * d + 2 * p := by ring
            have h2 : q * (k1 + 1) = q * k1 + q := by ring
            omega
          exact ⟨hx'5, hx'3, by omega, hTd', hCd', hSk', hrX', hrS', hoddS',
            hcompT', hstdT', hsyrT', hgrow', hpot'⟩
        · -- Case E: `x' = 4 * x`, `d' = d + 2`, `k1' = k1`
          rw [ite_eq_right_of_eq_false _ _ (eq_false hO0)]
          dsimp only
          have hE : v i + 2 * p ≤ v ((4 * i + 2) % 3 ^ (m - 1)) := by
            rcases hstep i hi_lt with h1 | h2 | h3
            · exact h1
            · exact absurd h2 hO0
            · exact absurd h3 hO2
          have hx'5 : 5 ≤ 4 * x := by omega
          have hx'3 : (4 * x) % 3 = 2 := by omega
          have hcomp1 : compStep (4 * x) = 2 * x := by rw [compStep_even (by omega)]; omega
          have hcomp2 : compStep (2 * x) = x := by rw [compStep_even (by omega)]; omega
          have hcol1 : collatzStep (4 * x) = 2 * x := by rw [collatzStep_even (by omega)]; omega
          have hcol2 : collatzStep (2 * x) = x := by rw [collatzStep_even (by omega)]; omega
          have hstrip' : stripTwos (4 * x) = stripTwos x := by
            rw [show 4 * x = 2 * (2 * x) by ring, stripTwos_two_mul (by omega),
                stripTwos_two_mul (by omega)]
          have hTd' : compIter (d + 2) (4 * x) = 8 := by
            rw [compIter_succ, hcomp1, compIter_succ, hcomp2, hTd]
          have hCd' : collatzIter (d + 2 + k1) (4 * x) = 8 := by
            have heq : d + 2 + k1 = (d + k1) + 2 := by omega
            rw [heq, collatzIter_succ, hcol1, collatzIter_succ, hcol2, hCd]
          have hSk' : syracuseIter k1 (stripTwos (4 * x)) = 1 := by
            rw [hstrip']; exact hSk
          have hr2x : ReachesOne (2 * x) := by
            rcases hrX with ⟨u, hu⟩
            exact ⟨u + 1, by rw [collatzIter_succ, hcol2, hu]⟩
          have hrX' : ReachesOne (4 * x) := by
            rcases hr2x with ⟨u, hu⟩
            exact ⟨u + 1, by rw [collatzIter_succ, hcol1, hu]⟩
          have hrS' : ReachesOne (stripTwos (4 * x)) := by rw [hstrip']; exact hrS
          have hoddS' : Odd (stripTwos (4 * x)) := by rw [hstrip']; exact hoddS
          have hcompT' : compTotalStoppingTime (4 * x) = d + 2 + 3 := by
            rw [compTotalStoppingTime_step_eq_add_one (by omega) hrX', hcomp1,
                compTotalStoppingTime_step_eq_add_one (by omega) hr2x, hcomp2, hcompT]
          have hstdT' : stdTotalStoppingTime (4 * x) = d + 2 + k1 + 3 := by
            rw [stdTotalStoppingTime_step_eq_add_one (by omega) hrX', hcol1,
                stdTotalStoppingTime_step_eq_add_one (by omega) hr2x, hcol2, hstdT]
            omega
          have hsyrT' : syrTotalStoppingTime (stripTwos (4 * x)) = k1 := by
            rw [hstrip']; exact hsyrT
          have hgrow' : 3 ^ k1 * (4 * x) ≤ 8 * 2 ^ (d + 2) := by
            calc 3 ^ k1 * (4 * x) = 4 * (3 ^ k1 * x) := by ring
              _ ≤ 4 * (8 * 2 ^ d) := Nat.mul_le_mul_left 4 hgrow
              _ = 8 * 2 ^ (d + 2) := by rw [pow_add]; ring
          have hidx_eq : tropIdx m (4 * x) = (4 * i + 2) % 3 ^ (m - 1) :=
            tropIdx_four_mul hm hx3
          have hpot' : p * (d + 2) + v 2 ≤ q * k1 + v (tropIdx m (4 * x)) := by
            rw [hidx_eq]
            have h1 : p * (d + 2) = p * d + 2 * p := by ring
            omega
          exact ⟨hx'5, hx'3, by omega, hTd', hCd', hSk', hrX', hrS', hoddS',
            hcompT', hstdT', hsyrT', hgrow', hpot'⟩
  -- Unboundedness of `x_t` and `stripTwos x_t` via finiteness of `Finset.range B`
  refine ⟨hinv, ?_, ?_⟩
  · intro B
    set M := (Finset.range B).sup compTotalStoppingTime
    refine ⟨M + 1, ?_⟩
    by_contra hlt
    have hmem : (tropSeq m p q v (M + 1)).1 ∈ Finset.range B :=
      Finset.mem_range.mpr (by omega)
    have hle : compTotalStoppingTime (tropSeq m p q v (M + 1)).1 ≤ M :=
      Finset.le_sup (f := compTotalStoppingTime) hmem
    have hspec := hinv (M + 1)
    omega
  · intro B
    set M := (Finset.range B).sup syrTotalStoppingTime
    set Vmax := (Finset.range (3 ^ (m - 1))).sup v
    refine ⟨q * (M + 1) + Vmax + 1, ?_⟩
    by_contra hlt
    have hmem : stripTwos (tropSeq m p q v (q * (M + 1) + Vmax + 1)).1 ∈ Finset.range B :=
      Finset.mem_range.mpr (by omega)
    have hle : syrTotalStoppingTime (stripTwos (tropSeq m p q v (q * (M + 1) + Vmax + 1)).1) ≤ M :=
      Finset.le_sup (f := syrTotalStoppingTime) hmem
    have hspec := hinv (q * (M + 1) + Vmax + 1)
    have hv_le : v (tropIdx m (tropSeq m p q v (q * (M + 1) + Vmax + 1)).1) ≤ Vmax :=
      Finset.le_sup (f := v) (Finset.mem_range.mpr (tropIdx_lt hm))
    have htd := hspec.2.2.1
    have hsyr := hspec.2.2.2.2.2.2.2.2.2.2.2.1
    have hpot := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hpd : q * (M + 1) + Vmax + 1 ≤ p * (tropSeq m p q v (q * (M + 1) + Vmax + 1)).2.1 := by
      calc q * (M + 1) + Vmax + 1 ≤ 1 * (tropSeq m p q v (q * (M + 1) + Vmax + 1)).2.1 := by omega
        _ ≤ p * (tropSeq m p q v (q * (M + 1) + Vmax + 1)).2.1 := Nat.mul_le_mul_right _ hp
    have hqk : q * (tropSeq m p q v (q * (M + 1) + Vmax + 1)).2.2 ≤ q * M :=
      Nat.mul_le_mul_left q (by omega)
    have hq_exp : q * (M + 1) = q * M + q := by ring
    omega

/-- **Universal Simultaneous All-Three-Map Lower Bound (`tropicalCert_stopping_time_lower_bounds`)**:
From ANY valid Tropical certificate `IsTropicalCert m p q v` with `p * log 3 < q * log 2`,
obtains unconditional lower bounds simultaneously for Compressed `T`, Standard `C`, and
Syracuse `S` with **ZERO `-ε` loss** and explicit `ReachesOne n` witnesses. -/
theorem tropicalCert_stopping_time_lower_bounds {m p q : ℕ} {v : ℕ → ℕ}
    (hcert : IsTropicalCert m p q v)
    (hlog : (p : ℝ) * Real.log 3 < (q : ℝ) * Real.log 2) :
    ∃ C_T C_C C_S : ℝ,
      (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧
        ((q : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3)) * Real.log (n : ℝ) - C_T ≤
          (compTotalStoppingTime n : ℝ)) ∧
      (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧
        (((p + q : ℕ) : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3)) * Real.log (n : ℝ) - C_C ≤
          (stdTotalStoppingTime n : ℝ)) ∧
      (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ReachesOne n ∧
        ((p : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3)) * Real.log (n : ℝ) - C_S ≤
          (syrTotalStoppingTime n : ℝ)) := by
  have ⟨hm, hp, hq, _⟩ := hcert
  have ⟨hinv, hunbX, hunbS⟩ := tropicalCert_construct_sequence hcert
  set Vmax : ℕ := (Finset.range (3 ^ (m - 1))).sup v
  set Δ : ℝ := (q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3
  have hΔ : 0 < Δ := sub_pos.mpr hlog
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set A : ℝ := (q : ℝ) * Real.log 8 + (Vmax : ℝ) * Real.log 3
  set C_T : ℝ := A / Δ
  set C_C : ℝ := ((p + q : ℕ) : ℝ) / (q : ℝ) * (A / Δ) + (Vmax : ℝ) / (q : ℝ)
  set C_S : ℝ := (p : ℝ) / (q : ℝ) * (A / Δ) + (Vmax : ℝ) / (q : ℝ)
  have hstep_ineqs : ∀ t : ℕ,
      let st := tropSeq m p q v t
      let x := st.1
      let d := st.2.1
      let k1 := st.2.2
      ((q : ℝ) / Δ) * Real.log (x : ℝ) - C_T ≤ (d : ℝ) ∧
      ((p : ℝ) / (q : ℝ)) * (d : ℝ) - (Vmax : ℝ) / (q : ℝ) ≤ (k1 : ℝ) := by
    intro t
    have hs := hinv t
    set st := tropSeq m p q v t
    set x := st.1
    set d := st.2.1
    set k1 := st.2.2
    have hx5 : 5 ≤ x := hs.1
    have hgrow : 3 ^ k1 * x ≤ 8 * 2 ^ d := hs.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpot : p * d + v 2 ≤ q * k1 + v (tropIdx m x) := hs.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hv_le : v (tropIdx m x) ≤ Vmax :=
      Finset.le_sup (f := v) (Finset.mem_range.mpr (tropIdx_lt hm))
    have hpotR : (p : ℝ) * (d : ℝ) ≤ (q : ℝ) * (k1 : ℝ) + (Vmax : ℝ) := by
      have hnat : p * d ≤ q * k1 + Vmax := by omega
      exact_mod_cast hnat
    have hgrowR : (3 : ℝ) ^ k1 * (x : ℝ) ≤ 8 * (2 : ℝ) ^ d := by
      exact_mod_cast hgrow
    have hlog_le : (k1 : ℝ) * Real.log 3 + Real.log (x : ℝ) ≤ Real.log 8 + (d : ℝ) * Real.log 2 := by
      have h1 : Real.log ((3 : ℝ) ^ k1 * (x : ℝ)) ≤ Real.log (8 * (2 : ℝ) ^ d) :=
        Real.log_le_log (by positivity) hgrowR
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      exact h1
    have hqlog : (q : ℝ) * Real.log (x : ℝ) ≤ Δ * (d : ℝ) + A := by
      have h1 : (q : ℝ) * ((k1 : ℝ) * Real.log 3 + Real.log (x : ℝ)) ≤
          (q : ℝ) * (Real.log 8 + (d : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_le (le_of_lt hqR)
      have h2 : (p : ℝ) * (d : ℝ) * Real.log 3 ≤
          ((q : ℝ) * (k1 : ℝ) + (Vmax : ℝ)) * Real.log 3 :=
        mul_le_mul_of_nonneg_right hpotR (le_of_lt hlog3)
      dsimp only [Δ, A]
      linarith
    have hd_lb : ((q : ℝ) / Δ) * Real.log (x : ℝ) - C_T ≤ (d : ℝ) := by
      dsimp only [C_T]
      rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hΔ]
      linarith
    have hk_lb : ((p : ℝ) / (q : ℝ)) * (d : ℝ) - (Vmax : ℝ) / (q : ℝ) ≤ (k1 : ℝ) := by
      rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hqR]
      linarith
    exact ⟨hd_lb, hk_lb⟩
  refine ⟨C_T, C_C, C_S, ?_, ?_, ?_⟩
  · -- Compressed T
    intro B
    rcases hunbX B with ⟨t, htB⟩
    have hs := hinv t
    have ⟨hd_lb, _⟩ := hstep_ineqs t
    refine ⟨(tropSeq m p q v t).1, htB, hs.2.2.2.2.2.2.1, ?_⟩
    have hct : (compTotalStoppingTime (tropSeq m p q v t).1 : ℝ) =
        ((tropSeq m p q v t).2.1 : ℝ) + 3 := by exact_mod_cast hs.2.2.2.2.2.2.2.2.2.1
    linarith
  · -- Standard C
    intro B
    rcases hunbX B with ⟨t, htB⟩
    have hs := hinv t
    have ⟨hd_lb, hk_lb⟩ := hstep_ineqs t
    refine ⟨(tropSeq m p q v t).1, htB, hs.2.2.2.2.2.2.1, ?_⟩
    have hst : (stdTotalStoppingTime (tropSeq m p q v t).1 : ℝ) =
        ((tropSeq m p q v t).2.1 : ℝ) + ((tropSeq m p q v t).2.2 : ℝ) + 3 := by
      have := hs.2.2.2.2.2.2.2.2.2.2.1
      push_cast [this]; ring
    have hpq_nonneg : (0 : ℝ) ≤ ((p + q : ℕ) : ℝ) / (q : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hd_lb hpq_nonneg
    have hcoef : (((p + q : ℕ) : ℝ) / (q : ℝ)) * ((q : ℝ) / Δ) =
        ((p + q : ℕ) : ℝ) / Δ := by
      field_simp
    have hcoef2 : (((p + q : ℕ) : ℝ) / (q : ℝ)) * ((tropSeq m p q v t).2.1 : ℝ) =
        ((tropSeq m p q v t).2.1 : ℝ) + ((p : ℝ) / (q : ℝ)) * ((tropSeq m p q v t).2.1 : ℝ) := by
      push_cast; field_simp; ring
    dsimp only [C_C] at *
    rw [mul_sub, ← mul_assoc, hcoef] at hmul
    linarith
  · -- Syracuse S
    intro B
    rcases hunbS B with ⟨t, htB⟩
    have hs := hinv t
    have ⟨hd_lb, hk_lb⟩ := hstep_ineqs t
    set x := (tropSeq m p q v t).1
    set y := stripTwos x
    refine ⟨y, htB, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, ?_⟩
    have hsyr : (syrTotalStoppingTime y : ℝ) = ((tropSeq m p q v t).2.2 : ℝ) := by
      exact_mod_cast hs.2.2.2.2.2.2.2.2.2.2.2.1
    have hy_pos : 0 < y := stripTwos_pos (by have := hs.1; omega)
    have hlog_yx : Real.log (y : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hy_pos) (Nat.cast_le.mpr (stripTwos_le x))
    have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) / (q : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hd_lb hp_nonneg
    have hcoef : ((p : ℝ) / (q : ℝ)) * ((q : ℝ) / Δ) = (p : ℝ) / Δ := by field_simp
    have hpΔ_nonneg : (0 : ℝ) ≤ (p : ℝ) / Δ := by positivity
    have hlog_step : ((p : ℝ) / Δ) * Real.log (y : ℝ) ≤ ((p : ℝ) / Δ) * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_yx hpΔ_nonneg
    dsimp only [C_S] at *
    rw [mul_sub, ← mul_assoc, hcoef] at hmul
    linarith

/-- Constant-free rational ratio corollary of `tropicalCert_stopping_time_lower_bounds`:
any strict rational lower brackets `c_T < q / Δ`, `c_C < (p + q) / Δ`, `c_S < p / Δ`
hold WITHOUT any `- C` additive loss for arbitrarily large `ReachesOne` integers. -/
theorem tropicalCert_ratio_lower_bounds {m p q : ℕ} {v : ℕ → ℕ}
    (hcert : IsTropicalCert m p q v)
    (hlog : (p : ℝ) * Real.log 3 < (q : ℝ) * Real.log 2)
    {c_T c_C c_S : ℝ}
    (hcT : c_T < (q : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3))
    (hcC : c_C < ((p + q : ℕ) : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3))
    (hcS : c_S < (p : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3)) :
    (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ c_T * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ)) ∧
    (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ c_C * Real.log (n : ℝ) ≤ (stdTotalStoppingTime n : ℝ)) ∧
    (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ReachesOne n ∧ c_S * Real.log (n : ℝ) ≤ (syrTotalStoppingTime n : ℝ)) := by
  rcases tropicalCert_stopping_time_lower_bounds hcert hlog with ⟨C_T, C_C, C_S, hT, hC, hS⟩
  have lift : ∀ {α c C : ℝ}, c < α → ∀ B : ℕ, ∃ B' ≥ B, ∀ n ≥ B',
      c * Real.log (n : ℝ) ≤ α * Real.log (n : ℝ) - C := by
    intro α c C hlt B
    have hgap : 0 < α - c := sub_pos.mpr hlt
    obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp (max C 0 / (α - c)))
    refine ⟨max B (max K 2), le_max_left _ _, fun n hn => ?_⟩
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right K 2) (le_trans (le_max_right B _) hn)
    have hnK : Real.exp (max C 0 / (α - c)) < (n : ℝ) :=
      lt_of_lt_of_le hK (by exact_mod_cast le_trans (le_max_left K 2) (le_trans (le_max_right B _) hn))
    have hlog_ge : max C 0 / (α - c) ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp (max C 0 / (α - c))]
      exact Real.log_le_log (Real.exp_pos _) (le_of_lt hnK)
    have hmul : max C 0 ≤ (α - c) * Real.log (n : ℝ) := by
      rwa [div_le_iff₀ hgap, mul_comm] at hlog_ge
    have hC_le : C ≤ max C 0 := le_max_left C 0
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro B
    rcases lift hcT B with ⟨B', hB', hdom⟩
    rcases hT B' with ⟨n, hn, hr, hlb⟩
    exact ⟨n, le_trans hB' hn, hr, le_trans (hdom n hn) hlb⟩
  · intro B
    rcases lift hcC B with ⟨B', hB', hdom⟩
    rcases hC B' with ⟨n, hn, hr, hlb⟩
    exact ⟨n, le_trans hB' hn, hr, le_trans (hdom n hn) hlb⟩
  · intro B
    rcases lift hcS B with ⟨B', hB', hdom⟩
    rcases hS B' with ⟨n, hn, hodd, hr, hlb⟩
    exact ⟨n, le_trans hB' hn, hodd, hr, le_trans (hdom n hn) hlb⟩

end TropicalBackwardEngine

/-! ## §2. Pure-Kernel `TriTree` Soundness & Certified Tropical Ladder (`m = 5, 7, 9, 10`) -/

section TropicalCertLadder

/-- Pure-kernel row verifier for the `2×`-compressed Tropical certificate, checking the
high-hit odd branches (`O2` on `i % 3 = 2`, `O0` on `i % 3 = 0`) before falling back to `E`. -/
def checkTropRow (N M strideN strideM p q : ℕ) (vTree wTree : TriTree) (dN dM i v : ℕ) : Bool :=
  match i % 3 with
  | 2 =>
    if Nat.ble (v + p) (TriTree.getAux dM strideM wTree ((2 * (i / 3) + 1) % M) + q) then true
    else Nat.ble (v + 2 * p) (TriTree.getAux dN strideN vTree ((4 * i + 2) % N))
  | 0 =>
    if Nat.ble (v + 2 * p) (TriTree.getAux dM strideM wTree ((4 * (i / 3)) % M) + q) then true
    else Nat.ble (v + 2 * p) (TriTree.getAux dN strideN vTree ((4 * i + 2) % N))
  | _ =>
    Nat.ble (v + 2 * p) (TriTree.getAux dN strideN vTree ((4 * i + 2) % N))

/-- Pure-kernel structural subtree verifier walking a depth-`subD` subtree of `vTree` at `base`. -/
def checkTropSub (N M strideN strideM p q : ℕ) (vTree wTree : TriTree) (dN dM : ℕ) :
    ℕ → ℕ → ℕ → TriTree → Bool
  | 0, _, base, TriTree.leaf v =>
      checkTropRow N M strideN strideM p q vTree wTree dN dM base v
  | subD + 1, subStride, base, TriTree.node s0 s1 s2 =>
      let ns := subStride / 3
      checkTropSub N M strideN strideM p q vTree wTree dN dM subD ns base s0 &&
      checkTropSub N M strideN strideM p q vTree wTree dN dM subD ns (base + subStride) s1 &&
      checkTropSub N M strideN strideM p q vTree wTree dN dM subD ns (base + 2 * subStride) s2
  | _, _, _, _ => false

theorem checkTropSub_node {N M strideN strideM p q dN dM subD subStride base : ℕ}
    {vTree wTree s0 s1 s2 : TriTree}
    (h0 : checkTropSub N M strideN strideM p q vTree wTree dN dM subD (subStride / 3) base s0 = true)
    (h1 : checkTropSub N M strideN strideM p q vTree wTree dN dM subD (subStride / 3) (base + subStride) s1 = true)
    (h2 : checkTropSub N M strideN strideM p q vTree wTree dN dM subD (subStride / 3) (base + 2 * subStride) s2 = true) :
    checkTropSub N M strideN strideM p q vTree wTree dN dM (subD + 1) subStride base
      (TriTree.node s0 s1 s2) = true := by
  simp [checkTropSub, h0, h1, h2]

theorem checkTropSub_sound {N M strideN strideM p q dN dM : ℕ} {vTree wTree : TriTree} :
    ∀ (subD subStride base : ℕ) (sub : TriTree),
      (1 ≤ subD → subStride = 3 ^ (subD - 1)) →
      checkTropSub N M strideN strideM p q vTree wTree dN dM
        subD subStride base sub = true →
      ∀ j < 3 ^ subD,
        checkTropRow N M strideN strideM p q vTree wTree dN dM
          (base + j) (TriTree.get subD sub j) = true := by
  intro subD
  induction subD with
  | zero =>
    intro subStride base sub _ h j hj
    cases sub with
    | node _ _ _ => cases h
    | leaf v =>
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [checkTropSub, TriTree.get, TriTree.getAux] using h
  | succ d' ih =>
    intro subStride base sub hstr h j hj
    have hsub : subStride = 3 ^ d' := by simpa using hstr (by omega)
    subst hsub
    cases sub with
    | leaf _ => cases h
    | node s0 s1 s2 =>
      simp only [checkTropSub, Bool.and_eq_true] at h
      rcases h with ⟨⟨h0, h1⟩, h2⟩
      have hstr' : 1 ≤ d' → 3 ^ d' / 3 = 3 ^ (d' - 1) := by
        intro hd'
        have hd_eq : d' = (d' - 1) + 1 := by omega
        conv_lhs => rw [hd_eq, pow_succ]
        exact Nat.mul_div_cancel _ (by decide)
      rw [TriTree.get_succ_node]
      by_cases hj1 : j < 3 ^ d'
      · simp only [hj1, ↓reduceIte]
        exact ih (3 ^ d' / 3) base s0 hstr' h0 j hj1
      · by_cases hj2 : j < 2 * 3 ^ d'
        · simp only [hj1, hj2, ↓reduceIte]
          have hadd : base + 3 ^ d' + (j - 3 ^ d') = base + j := by omega
          rw [← hadd]
          exact ih (3 ^ d' / 3) (base + 3 ^ d') s1 hstr' h1 (j - 3 ^ d') (by omega)
        · simp only [hj1, hj2, ↓reduceIte]
          have hpow : 3 ^ (d' + 1) = 3 * 3 ^ d' := by rw [pow_succ, mul_comm]
          have hadd : base + 2 * 3 ^ d' + (j - 2 * 3 ^ d') = base + j := by omega
          rw [← hadd]
          exact ih (3 ^ d' / 3) (base + 2 * 3 ^ d') s2 hstr' h2 (j - 2 * 3 ^ d') (by omega)

/-- Pure-kernel soundness bridge: a verified `TriTree` + `checkZipMin3` + `checkTropSub`
yields `IsTropicalCert m p q (TriTree.get (m - 1) (.node t0 t1 t2))`. -/
theorem isTropicalCert_of_triTree {m p q : ℕ} (hm : 2 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {t0 t1 t2 wTree : TriTree}
    (hzip : TriTree.checkZipMin3 (m - 2) t0 t1 t2 wTree = true)
    (hchk : checkTropSub (3 ^ (m - 1)) (3 ^ (m - 2))
        (3 ^ (m - 1 - 1)) (3 ^ (m - 2 - 1)) p q
        (TriTree.node t0 t1 t2) wTree (m - 1) (m - 2)
        (m - 1) (3 ^ (m - 1 - 1)) 0 (TriTree.node t0 t1 t2) = true) :
    IsTropicalCert m p q (TriTree.get (m - 1) (TriTree.node t0 t1 t2)) := by
  refine ⟨hm, hp, hq, fun i hi => ?_⟩
  have hrow := checkTropSub_sound (m - 1) (3 ^ (m - 1 - 1)) 0 (TriTree.node t0 t1 t2) (fun _ => rfl) hchk i hi
  simp only [Nat.zero_add] at hrow
  have hw_eq : ∀ r < 3 ^ (m - 2),
      TriTree.getAux (m - 2) (3 ^ (m - 2 - 1)) wTree r =
        tropMin3 m (TriTree.get (m - 1) (TriTree.node t0 t1 t2)) r := by
    intro r hr
    have hz := TriTree.checkZipMin3_sound (m - 2) t0 t1 t2 wTree hzip r hr
    have hmin := TriTree.min3_eq_min_get (m - 2) t0 t1 t2 hr
    have hm1 : m - 2 + 1 = m - 1 := by omega
    rw [hm1] at hz hmin
    simpa [TriTree.get, tropMin3] using hz.trans hmin
  have hv_eq : ∀ idx,
      TriTree.getAux (m - 1) (3 ^ (m - 1 - 1)) (TriTree.node t0 t1 t2) idx =
        TriTree.get (m - 1) (TriTree.node t0 t1 t2) idx := fun _ => rfl
  have hMpos : 0 < 3 ^ (m - 2) := pow_pos (by decide) (m - 2)
  unfold checkTropRow at hrow
  split at hrow
  · -- i % 3 = 2
    rename_i hmod2
    split at hrow
    · rename_i hble
      right; right
      refine ⟨hmod2, ?_⟩
      have hle := Nat.ble_eq.mp hble
      rwa [hw_eq _ (Nat.mod_lt _ hMpos)] at hle
    · left
      have hle := Nat.ble_eq.mp hrow
      rwa [hv_eq] at hle
  · -- i % 3 = 0
    rename_i hmod0
    split at hrow
    · rename_i hble
      right; left
      refine ⟨hmod0, ?_⟩
      have hle := Nat.ble_eq.mp hble
      rwa [hw_eq _ (Nat.mod_lt _ hMpos)] at hle
    · left
      have hle := Nat.ble_eq.mp hrow
      rwa [hv_eq] at hle
  · -- i % 3 = 1
    left
    have hle := Nat.ble_eq.mp hrow
    rwa [hv_eq] at hle

/-! ### 2.1 Compact Certified Brackets on `Real.log 2` and `Real.log 3` -/

private theorem log2_gt_693147 : (693147 : ℝ) / 1000000 < Real.log 2 := by
  have h := log2_gt_lo
  have hnum : (693147 : ℝ) / 1000000 ≤ (log2NumLo : ℝ) / ((10 : ℝ) ^ 50) := by
    unfold log2NumLo; norm_num
  linarith

private theorem log2_lt_693148 : Real.log 2 < (693148 : ℝ) / 1000000 := by
  have h := log2_lt_hi
  have hnum : (log2NumHi : ℝ) / ((10 : ℝ) ^ 50) ≤ (693148 : ℝ) / 1000000 := by
    unfold log2NumHi; norm_num
  linarith

private theorem log3_gt_1098612 : (1098612 : ℝ) / 1000000 < Real.log 3 := by
  have h := log3_gt_lo
  have hnum : (1098612 : ℝ) / 1000000 ≤ (log3NumLo : ℝ) / ((10 : ℝ) ^ 50) := by
    unfold log3NumLo; norm_num
  linarith

private theorem log3_lt_1098613 : Real.log 3 < (1098613 : ℝ) / 1000000 := by
  have h := log3_lt_hi
  have hnum : (log3NumHi : ℝ) / ((10 : ℝ) ^ 50) ≤ (1098613 : ℝ) / 1000000 := by
    unfold log3NumHi; norm_num
  linarith

/-! ### 2.2 Pure-Kernel `rfl` Tropical Certificate at `m = 5` (`81` States, `p/q = 2/5`) -/

def tropV5_0 : TriTree := .node (.node (.node (.leaf 7) (.leaf 7) (.leaf 6)) (.node (.leaf 5) (.leaf 5) (.leaf 8)) (.node (.leaf 11) (.leaf 1) (.leaf 10))) (.node (.node (.leaf 7) (.leaf 3) (.leaf 4)) (.node (.leaf 6) (.leaf 5) (.leaf 8)) (.node (.leaf 7) (.leaf 2) (.leaf 6))) (.node (.node (.leaf 9) (.leaf 7) (.leaf 5)) (.node (.leaf 4) (.leaf 3) (.leaf 10)) (.node (.leaf 8) (.leaf 0) (.leaf 9)))
def tropV5_1 : TriTree := .node (.node (.node (.leaf 6) (.leaf 3) (.leaf 7)) (.node (.leaf 5) (.leaf 4) (.leaf 7)) (.node (.leaf 7) (.leaf 3) (.leaf 11))) (.node (.node (.leaf 5) (.leaf 3) (.leaf 3)) (.node (.leaf 7) (.leaf 3) (.leaf 9)) (.node (.leaf 7) (.leaf 2) (.leaf 9))) (.node (.node (.leaf 8) (.leaf 4) (.leaf 7)) (.node (.leaf 4) (.leaf 1) (.leaf 10)) (.node (.leaf 9) (.leaf 0) (.leaf 11)))
def tropV5_2 : TriTree := .node (.node (.node (.leaf 9) (.leaf 6) (.leaf 6)) (.node (.leaf 7) (.leaf 4) (.leaf 9)) (.node (.leaf 10) (.leaf 1) (.leaf 11))) (.node (.node (.leaf 6) (.leaf 3) (.leaf 5)) (.node (.leaf 6) (.leaf 2) (.leaf 11)) (.node (.leaf 7) (.leaf 3) (.leaf 7))) (.node (.node (.leaf 8) (.leaf 5) (.leaf 4)) (.node (.leaf 5) (.leaf 2) (.leaf 11)) (.node (.leaf 11) (.leaf 1) (.leaf 11)))
private def tropW5_0 : TriTree := .node (.node (.node (.leaf 6) (.leaf 3) (.leaf 6)) (.node (.leaf 5) (.leaf 4) (.leaf 7)) (.node (.leaf 7) (.leaf 1) (.leaf 10))) (.node (.node (.leaf 5) (.leaf 3) (.leaf 3)) (.node (.leaf 6) (.leaf 2) (.leaf 8)) (.node (.leaf 7) (.leaf 2) (.leaf 6))) (.node (.node (.leaf 8) (.leaf 4) (.leaf 4)) (.node (.leaf 4) (.leaf 1) (.leaf 10)) (.node (.leaf 8) (.leaf 0) (.leaf 9)))

/-- Certified `m = 5` (`81`-state, `4`-bit) Tropical potential tree for `p/q = 2/5`. -/
def tropTree_m5 : TriTree := TriTree.node tropV5_0 tropV5_1 tropV5_2

private theorem tropW5_zip : TriTree.checkZipMin3 3 tropV5_0 tropV5_1 tropV5_2 tropW5_0 = true := rfl
private theorem tropV5_sub_0 : checkTropSub 81 27 27 9 2 5 tropTree_m5 tropW5_0 4 3 3 9 0 tropV5_0 = true := rfl
private theorem tropV5_sub_1 : checkTropSub 81 27 27 9 2 5 tropTree_m5 tropW5_0 4 3 3 9 27 tropV5_1 = true := rfl
private theorem tropV5_sub_2 : checkTropSub 81 27 27 9 2 5 tropTree_m5 tropW5_0 4 3 3 9 54 tropV5_2 = true := rfl

/-- Pure-kernel certified `m = 5` Tropical certificate (`p/q = 2/5`, `81` states). -/
theorem isTropicalCert_m5 : IsTropicalCert 5 2 5 (TriTree.get 4 tropTree_m5) :=
  isTropicalCert_of_triTree (by omega) (by omega) (by omega) tropW5_zip
    (checkTropSub_node tropV5_sub_0 tropV5_sub_1 tropV5_sub_2)

theorem tropical_m5_slope_bounds :
    (2 : ℝ) * Real.log 3 < (5 : ℝ) * Real.log 2 ∧
    (394 : ℝ) / 100 < (5 : ℝ) / ((5 : ℝ) * Real.log 2 - (2 : ℝ) * Real.log 3) ∧
    (551 : ℝ) / 100 < ((2 + 5 : ℕ) : ℝ) / ((5 : ℝ) * Real.log 2 - (2 : ℝ) * Real.log 3) ∧
    (157 : ℝ) / 100 < (2 : ℝ) / ((5 : ℝ) * Real.log 2 - (2 : ℝ) * Real.log 3) := by
  have hl2_lo := log2_gt_693147; have hl2_hi := log2_lt_693148
  have hl3_lo := log3_gt_1098612; have hl3_hi := log3_lt_1098613
  have hden : 0 < (5 : ℝ) * Real.log 2 - (2 : ℝ) * Real.log 3 := by linarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden]; linarith
  · push_cast; rw [lt_div_iff₀ hden]; linarith
  · rw [lt_div_iff₀ hden]; linarith

/-- **Certified `m = 5` (`81`-State) Simultaneous Lower Bounds** (`c_T > 3.94, c_C > 5.51, c_S > 1.57`),
already strictly beating the elementary `2^k - 1` climbing bound (`3.729 / 5.172`). -/
theorem tropical_m5_stopping_time_bounds :
    (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (394 / 100 : ℝ) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ)) ∧
    (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (551 / 100 : ℝ) * Real.log (n : ℝ) ≤ (stdTotalStoppingTime n : ℝ)) ∧
    (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ReachesOne n ∧ (157 / 100 : ℝ) * Real.log (n : ℝ) ≤ (syrTotalStoppingTime n : ℝ)) := by
  rcases tropical_m5_slope_bounds with ⟨hlog, hT, hC, hS⟩
  exact tropicalCert_ratio_lower_bounds isTropicalCert_m5 hlog hT hC hS

/-! ### 2.3 Pure-Kernel `rfl` Tropical Certificate at `m = 7` (`729` States, `p/q = 5/12`) -/

def tropV7_0 : TriTree :=
  .node
    (.node
      (.node (.node (.node (.leaf 21) (.leaf 18) (.leaf 23)) (.node (.leaf 14) (.leaf 11) (.leaf 21)) (.node (.leaf 28) (.leaf 5) (.leaf 26))) (.node (.node (.leaf 17) (.leaf 7) (.leaf 12)) (.node (.leaf 18) (.leaf 12) (.leaf 24)) (.node (.leaf 20) (.leaf 5) (.leaf 17))) (.node (.node (.leaf 21) (.leaf 17) (.leaf 18)) (.node (.leaf 13) (.leaf 10) (.leaf 25)) (.node (.leaf 22) (.leaf 10) (.leaf 23))))
      (.node (.node (.node (.leaf 15) (.leaf 11) (.leaf 23)) (.node (.leaf 15) (.leaf 18) (.leaf 20)) (.node (.leaf 25) (.leaf 8) (.leaf 28))) (.node (.node (.leaf 12) (.leaf 8) (.leaf 13)) (.node (.leaf 18) (.leaf 14) (.leaf 22)) (.node (.leaf 17) (.leaf 8) (.leaf 28))) (.node (.node (.leaf 28) (.leaf 11) (.leaf 25)) (.node (.leaf 10) (.leaf 5) (.leaf 28)) (.node (.leaf 28) (.leaf 5) (.leaf 28))))
      (.node (.node (.node (.leaf 22) (.leaf 18) (.leaf 15)) (.node (.leaf 16) (.leaf 10) (.leaf 23)) (.node (.leaf 28) (.leaf 5) (.leaf 28))) (.node (.node (.leaf 17) (.leaf 8) (.leaf 15)) (.node (.leaf 15) (.leaf 6) (.leaf 28)) (.node (.leaf 18) (.leaf 6) (.leaf 24))) (.node (.node (.leaf 20) (.leaf 18) (.leaf 12)) (.node (.leaf 19) (.leaf 4) (.leaf 28)) (.node (.leaf 27) (.leaf 10) (.leaf 28)))))
    (.node
      (.node (.node (.node (.leaf 18) (.leaf 18) (.leaf 25)) (.node (.leaf 15) (.leaf 16) (.leaf 23)) (.node (.leaf 28) (.leaf 8) (.leaf 28))) (.node (.node (.leaf 20) (.leaf 15) (.leaf 11)) (.node (.leaf 18) (.leaf 13) (.leaf 21)) (.node (.leaf 20) (.leaf 5) (.leaf 19))) (.node (.node (.leaf 23) (.leaf 17) (.leaf 12)) (.node (.leaf 20) (.leaf 7) (.leaf 25)) (.node (.leaf 24) (.leaf 10) (.leaf 28))))
      (.node (.node (.node (.leaf 17) (.leaf 10) (.leaf 25)) (.node (.leaf 18) (.leaf 10) (.leaf 25)) (.node (.leaf 21) (.leaf 8) (.leaf 28))) (.node (.node (.leaf 14) (.leaf 8) (.leaf 15)) (.node (.leaf 18) (.leaf 15) (.leaf 24)) (.node (.leaf 18) (.leaf 5) (.leaf 28))) (.node (.node (.leaf 28) (.leaf 9) (.leaf 20)) (.node (.leaf 13) (.leaf 2) (.leaf 28)) (.node (.leaf 21) (.leaf 0) (.leaf 28))))
      (.node (.node (.node (.leaf 28) (.leaf 18) (.leaf 15)) (.node (.leaf 18) (.leaf 10) (.leaf 25)) (.node (.leaf 28) (.leaf 10) (.leaf 28))) (.node (.node (.leaf 15) (.leaf 9) (.leaf 12)) (.node (.leaf 15) (.leaf 6) (.leaf 28)) (.node (.leaf 18) (.leaf 8) (.leaf 19))) (.node (.node (.leaf 20) (.leaf 13) (.leaf 13)) (.node (.leaf 15) (.leaf 10) (.leaf 28)) (.node (.leaf 28) (.leaf 2) (.leaf 28)))))
    (.node
      (.node (.node (.node (.leaf 24) (.leaf 18) (.leaf 15)) (.node (.leaf 12) (.leaf 18) (.leaf 25)) (.node (.leaf 28) (.leaf 4) (.leaf 26))) (.node (.node (.leaf 16) (.leaf 8) (.leaf 15)) (.node (.leaf 18) (.leaf 12) (.leaf 21)) (.node (.leaf 18) (.leaf 5) (.leaf 16))) (.node (.node (.leaf 28) (.leaf 18) (.leaf 16)) (.node (.leaf 18) (.leaf 7) (.leaf 25)) (.node (.leaf 21) (.leaf 3) (.leaf 28))))
      (.node (.node (.node (.leaf 19) (.leaf 15) (.leaf 16)) (.node (.leaf 13) (.leaf 18) (.leaf 17)) (.node (.leaf 18) (.leaf 6) (.leaf 28))) (.node (.node (.leaf 15) (.leaf 8) (.leaf 8)) (.node (.leaf 18) (.leaf 8) (.leaf 28)) (.node (.leaf 25) (.leaf 8) (.leaf 21))) (.node (.node (.leaf 25) (.leaf 14) (.leaf 17)) (.node (.leaf 15) (.leaf 4) (.leaf 28)) (.node (.leaf 24) (.leaf 3) (.leaf 28))))
      (.node (.node (.node (.leaf 28) (.leaf 18) (.leaf 15)) (.node (.leaf 18) (.leaf 10) (.leaf 22)) (.node (.leaf 28) (.leaf 2) (.leaf 28))) (.node (.node (.leaf 18) (.leaf 8) (.leaf 15)) (.node (.leaf 15) (.leaf 9) (.leaf 26)) (.node (.leaf 18) (.leaf 8) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 14) (.leaf 12)) (.node (.leaf 20) (.leaf 8) (.leaf 28)) (.node (.leaf 28) (.leaf 10) (.leaf 28)))))
def tropV7_1 : TriTree :=
  .node
    (.node
      (.node (.node (.node (.leaf 19) (.leaf 18) (.leaf 25)) (.node (.leaf 15) (.leaf 15) (.leaf 19)) (.node (.leaf 28) (.leaf 6) (.leaf 27))) (.node (.node (.leaf 20) (.leaf 7) (.leaf 10)) (.node (.leaf 15) (.leaf 11) (.leaf 23)) (.node (.leaf 18) (.leaf 5) (.leaf 20))) (.node (.node (.leaf 25) (.leaf 16) (.leaf 19)) (.node (.leaf 15) (.leaf 10) (.leaf 25)) (.node (.leaf 21) (.leaf 6) (.leaf 22))))
      (.node (.node (.node (.leaf 16) (.leaf 8) (.leaf 25)) (.node (.leaf 16) (.leaf 18) (.leaf 25)) (.node (.leaf 24) (.leaf 8) (.leaf 28))) (.node (.node (.leaf 12) (.leaf 8) (.leaf 10)) (.node (.leaf 16) (.leaf 13) (.leaf 25)) (.node (.leaf 17) (.leaf 8) (.leaf 23))) (.node (.node (.leaf 26) (.leaf 15) (.leaf 23)) (.node (.leaf 10) (.leaf 8) (.leaf 25)) (.node (.leaf 28) (.leaf 0) (.leaf 28))))
      (.node (.node (.node (.leaf 21) (.leaf 18) (.leaf 15)) (.node (.leaf 17) (.leaf 10) (.leaf 25)) (.node (.leaf 28) (.leaf 10) (.leaf 28))) (.node (.node (.leaf 14) (.leaf 8) (.leaf 15)) (.node (.leaf 15) (.leaf 7) (.leaf 27)) (.node (.leaf 18) (.leaf 8) (.leaf 23))) (.node (.node (.leaf 20) (.leaf 18) (.leaf 11)) (.node (.leaf 20) (.leaf 6) (.leaf 28)) (.node (.leaf 26) (.leaf 8) (.leaf 28)))))
    (.node
      (.node (.node (.node (.leaf 20) (.leaf 18) (.leaf 21)) (.node (.leaf 18) (.leaf 18) (.leaf 25)) (.node (.leaf 28) (.leaf 8) (.leaf 28))) (.node (.node (.leaf 20) (.leaf 13) (.leaf 9)) (.node (.leaf 18) (.leaf 15) (.leaf 25)) (.node (.leaf 18) (.leaf 5) (.leaf 20))) (.node (.node (.leaf 26) (.leaf 18) (.leaf 15)) (.node (.leaf 16) (.leaf 7) (.leaf 25)) (.node (.leaf 23) (.leaf 10) (.leaf 23))))
      (.node (.node (.node (.leaf 20) (.leaf 8) (.leaf 21)) (.node (.leaf 18) (.leaf 10) (.leaf 20)) (.node (.leaf 18) (.leaf 8) (.leaf 28))) (.node (.node (.leaf 15) (.leaf 8) (.leaf 10)) (.node (.leaf 18) (.leaf 11) (.leaf 26)) (.node (.leaf 25) (.leaf 8) (.leaf 28))) (.node (.node (.leaf 28) (.leaf 12) (.leaf 18)) (.node (.leaf 10) (.leaf 2) (.leaf 28)) (.node (.leaf 25) (.leaf 0) (.leaf 28))))
      (.node (.node (.node (.leaf 23) (.leaf 18) (.leaf 14)) (.node (.leaf 18) (.leaf 10) (.leaf 22)) (.node (.leaf 24) (.leaf 5) (.leaf 28))) (.node (.node (.leaf 17) (.leaf 10) (.leaf 12)) (.node (.leaf 15) (.leaf 7) (.leaf 28)) (.node (.leaf 18) (.leaf 8) (.leaf 25))) (.node (.node (.leaf 19) (.leaf 11) (.leaf 15)) (.node (.leaf 15) (.leaf 5) (.leaf 26)) (.node (.leaf 27) (.leaf 5) (.leaf 28)))))
    (.node
      (.node (.node (.node (.leaf 23) (.leaf 18) (.leaf 15)) (.node (.leaf 12) (.leaf 18) (.leaf 22)) (.node (.leaf 28) (.leaf 3) (.leaf 27))) (.node (.node (.leaf 17) (.leaf 15) (.leaf 14)) (.node (.leaf 18) (.leaf 18) (.leaf 19)) (.node (.leaf 18) (.leaf 5) (.leaf 17))) (.node (.node (.leaf 28) (.leaf 18) (.leaf 20)) (.node (.leaf 20) (.leaf 10) (.leaf 24)) (.node (.leaf 25) (.leaf 5) (.leaf 28))))
      (.node (.node (.node (.leaf 20) (.leaf 14) (.leaf 18)) (.node (.leaf 15) (.leaf 16) (.leaf 17)) (.node (.leaf 20) (.leaf 7) (.leaf 28))) (.node (.node (.leaf 18) (.leaf 8) (.leaf 8)) (.node (.leaf 18) (.leaf 10) (.leaf 28)) (.node (.leaf 20) (.leaf 8) (.leaf 22))) (.node (.node (.leaf 20) (.leaf 13) (.leaf 17)) (.node (.leaf 10) (.leaf 5) (.leaf 28)) (.node (.leaf 26) (.leaf 0) (.leaf 28))))
      (.node (.node (.node (.leaf 28) (.leaf 14) (.leaf 15)) (.node (.leaf 18) (.leaf 9) (.leaf 22)) (.node (.leaf 28) (.leaf 2) (.leaf 28))) (.node (.node (.leaf 19) (.leaf 8) (.leaf 13)) (.node (.leaf 14) (.leaf 10) (.leaf 27)) (.node (.leaf 18) (.leaf 8) (.leaf 16))) (.node (.node (.leaf 20) (.leaf 16) (.leaf 11)) (.node (.leaf 13) (.leaf 9) (.leaf 28)) (.node (.leaf 28) (.leaf 3) (.leaf 28)))))
def tropV7_2 : TriTree :=
  .node
    (.node
      (.node (.node (.node (.leaf 25) (.leaf 16) (.leaf 25)) (.node (.leaf 20) (.leaf 13) (.leaf 22)) (.node (.leaf 26) (.leaf 8) (.leaf 28))) (.node (.node (.leaf 20) (.leaf 7) (.leaf 15)) (.node (.leaf 15) (.leaf 12) (.leaf 25)) (.node (.leaf 18) (.leaf 5) (.leaf 16))) (.node (.node (.leaf 23) (.leaf 17) (.leaf 20)) (.node (.leaf 15) (.leaf 8) (.leaf 25)) (.node (.leaf 19) (.leaf 10) (.leaf 25))))
      (.node (.node (.node (.leaf 17) (.leaf 15) (.leaf 24)) (.node (.leaf 18) (.leaf 18) (.leaf 23)) (.node (.leaf 23) (.leaf 7) (.leaf 28))) (.node (.node (.leaf 12) (.leaf 8) (.leaf 15)) (.node (.leaf 18) (.leaf 15) (.leaf 23)) (.node (.leaf 17) (.leaf 8) (.leaf 25))) (.node (.node (.leaf 28) (.leaf 12) (.leaf 17)) (.node (.leaf 10) (.leaf 10) (.leaf 25)) (.node (.leaf 28) (.leaf 0) (.leaf 28))))
      (.node (.node (.node (.leaf 22) (.leaf 18) (.leaf 15)) (.node (.leaf 17) (.leaf 10) (.leaf 25)) (.node (.leaf 28) (.leaf 4) (.leaf 28))) (.node (.node (.leaf 16) (.leaf 10) (.leaf 12)) (.node (.leaf 15) (.leaf 5) (.leaf 28)) (.node (.leaf 18) (.leaf 8) (.leaf 25))) (.node (.node (.leaf 20) (.leaf 18) (.leaf 9)) (.node (.leaf 18) (.leaf 7) (.leaf 28)) (.node (.leaf 27) (.leaf 9) (.leaf 28)))))
    (.node
      (.node (.node (.node (.leaf 17) (.leaf 18) (.leaf 25)) (.node (.leaf 20) (.leaf 13) (.leaf 24)) (.node (.leaf 28) (.leaf 8) (.leaf 28))) (.node (.node (.leaf 18) (.leaf 8) (.leaf 12)) (.node (.leaf 18) (.leaf 18) (.leaf 22)) (.node (.leaf 19) (.leaf 5) (.leaf 18))) (.node (.node (.leaf 28) (.leaf 18) (.leaf 13)) (.node (.leaf 20) (.leaf 6) (.leaf 25)) (.node (.leaf 25) (.leaf 8) (.leaf 26))))
      (.node (.node (.node (.leaf 16) (.leaf 8) (.leaf 18)) (.node (.leaf 18) (.leaf 15) (.leaf 19)) (.node (.leaf 25) (.leaf 8) (.leaf 28))) (.node (.node (.leaf 20) (.leaf 8) (.leaf 9)) (.node (.leaf 18) (.leaf 9) (.leaf 28)) (.node (.leaf 23) (.leaf 5) (.leaf 22))) (.node (.node (.leaf 28) (.leaf 11) (.leaf 25)) (.node (.leaf 15) (.leaf 2) (.leaf 28)) (.node (.leaf 23) (.leaf 0) (.leaf 28))))
      (.node (.node (.node (.leaf 25) (.leaf 18) (.leaf 15)) (.node (.leaf 17) (.leaf 10) (.leaf 25)) (.node (.leaf 25) (.leaf 8) (.leaf 26))) (.node (.node (.leaf 20) (.leaf 8) (.leaf 11)) (.node (.leaf 15) (.leaf 10) (.leaf 28)) (.node (.leaf 18) (.leaf 8) (.leaf 21))) (.node (.node (.leaf 20) (.leaf 15) (.leaf 14)) (.node (.leaf 12) (.leaf 7) (.leaf 28)) (.node (.leaf 28) (.leaf 5) (.leaf 28)))))
    (.node
      (.node (.node (.node (.leaf 25) (.leaf 18) (.leaf 20)) (.node (.leaf 12) (.leaf 18) (.leaf 20)) (.node (.leaf 28) (.leaf 5) (.leaf 24))) (.node (.node (.leaf 17) (.leaf 10) (.leaf 13)) (.node (.leaf 18) (.leaf 18) (.leaf 22)) (.node (.leaf 18) (.leaf 4) (.leaf 15))) (.node (.node (.leaf 28) (.leaf 18) (.leaf 14)) (.node (.leaf 20) (.leaf 10) (.leaf 25)) (.node (.leaf 22) (.leaf 5) (.leaf 28))))
      (.node (.node (.node (.leaf 18) (.leaf 13) (.leaf 20)) (.node (.leaf 14) (.leaf 18) (.leaf 17)) (.node (.leaf 18) (.leaf 7) (.leaf 28))) (.node (.node (.leaf 20) (.leaf 8) (.leaf 8)) (.node (.leaf 18) (.leaf 7) (.leaf 28)) (.node (.leaf 18) (.leaf 8) (.leaf 22))) (.node (.node (.leaf 20) (.leaf 15) (.leaf 16)) (.node (.leaf 10) (.leaf 10) (.leaf 28)) (.node (.leaf 28) (.leaf 5) (.leaf 28))))
      (.node (.node (.node (.leaf 22) (.leaf 15) (.leaf 15)) (.node (.leaf 18) (.leaf 10) (.leaf 21)) (.node (.leaf 28) (.leaf 2) (.leaf 28))) (.node (.node (.leaf 20) (.leaf 8) (.leaf 15)) (.node (.leaf 15) (.leaf 8) (.leaf 27)) (.node (.leaf 18) (.leaf 8) (.leaf 18))) (.node (.node (.leaf 20) (.leaf 18) (.leaf 15)) (.node (.leaf 16) (.leaf 10) (.leaf 28)) (.node (.leaf 28) (.leaf 6) (.leaf 28)))))
/-- Certified `m = 7` (`729`-state) Tropical potential tree for `p/q = 5/12`. -/
def tropTree_m7 : TriTree := TriTree.node tropV7_0 tropV7_1 tropV7_2
private def tropW7_0 : TriTree :=
  .node
    (.node
      (.node (.node (.node (.leaf 19) (.leaf 16) (.leaf 23)) (.node (.leaf 14) (.leaf 11) (.leaf 19)) (.node (.leaf 26) (.leaf 5) (.leaf 26))) (.node (.node (.leaf 17) (.leaf 7) (.leaf 10)) (.node (.leaf 15) (.leaf 11) (.leaf 23)) (.node (.leaf 18) (.leaf 5) (.leaf 16))) (.node (.node (.leaf 21) (.leaf 16) (.leaf 18)) (.node (.leaf 13) (.leaf 8) (.leaf 25)) (.node (.leaf 19) (.leaf 6) (.leaf 22))))
      (.node (.node (.node (.leaf 15) (.leaf 8) (.leaf 23)) (.node (.leaf 15) (.leaf 18) (.leaf 20)) (.node (.leaf 23) (.leaf 7) (.leaf 28))) (.node (.node (.leaf 12) (.leaf 8) (.leaf 10)) (.node (.leaf 16) (.leaf 13) (.leaf 22)) (.node (.leaf 17) (.leaf 8) (.leaf 23))) (.node (.node (.leaf 26) (.leaf 11) (.leaf 17)) (.node (.leaf 10) (.leaf 5) (.leaf 25)) (.node (.leaf 28) (.leaf 0) (.leaf 28))))
      (.node (.node (.node (.leaf 21) (.leaf 18) (.leaf 15)) (.node (.leaf 16) (.leaf 10) (.leaf 23)) (.node (.leaf 28) (.leaf 4) (.leaf 28))) (.node (.node (.leaf 14) (.leaf 8) (.leaf 12)) (.node (.leaf 15) (.leaf 5) (.leaf 27)) (.node (.leaf 18) (.leaf 6) (.leaf 23))) (.node (.node (.leaf 20) (.leaf 18) (.leaf 9)) (.node (.leaf 18) (.leaf 4) (.leaf 28)) (.node (.leaf 26) (.leaf 8) (.leaf 28)))))
    (.node
      (.node (.node (.node (.leaf 17) (.leaf 18) (.leaf 21)) (.node (.leaf 15) (.leaf 13) (.leaf 23)) (.node (.leaf 28) (.leaf 8) (.leaf 28))) (.node (.node (.leaf 18) (.leaf 8) (.leaf 9)) (.node (.leaf 18) (.leaf 13) (.leaf 21)) (.node (.leaf 18) (.leaf 5) (.leaf 18))) (.node (.node (.leaf 23) (.leaf 17) (.leaf 12)) (.node (.leaf 16) (.leaf 6) (.leaf 25)) (.node (.leaf 23) (.leaf 8) (.leaf 23))))
      (.node (.node (.node (.leaf 16) (.leaf 8) (.leaf 18)) (.node (.leaf 18) (.leaf 10) (.leaf 19)) (.node (.leaf 18) (.leaf 8) (.leaf 28))) (.node (.node (.leaf 14) (.leaf 8) (.leaf 9)) (.node (.leaf 18) (.leaf 9) (.leaf 24)) (.node (.leaf 18) (.leaf 5) (.leaf 22))) (.node (.node (.leaf 28) (.leaf 9) (.leaf 18)) (.node (.leaf 10) (.leaf 2) (.leaf 28)) (.node (.leaf 21) (.leaf 0) (.leaf 28))))
      (.node (.node (.node (.leaf 23) (.leaf 18) (.leaf 14)) (.node (.leaf 17) (.leaf 10) (.leaf 22)) (.node (.leaf 24) (.leaf 5) (.leaf 26))) (.node (.node (.leaf 15) (.leaf 8) (.leaf 11)) (.node (.leaf 15) (.leaf 6) (.leaf 28)) (.node (.leaf 18) (.leaf 8) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 11) (.leaf 13)) (.node (.leaf 12) (.leaf 5) (.leaf 26)) (.node (.leaf 27) (.leaf 2) (.leaf 28)))))
    (.node
      (.node (.node (.node (.leaf 23) (.leaf 18) (.leaf 15)) (.node (.leaf 12) (.leaf 18) (.leaf 20)) (.node (.leaf 28) (.leaf 3) (.leaf 24))) (.node (.node (.leaf 16) (.leaf 8) (.leaf 13)) (.node (.leaf 18) (.leaf 12) (.leaf 19)) (.node (.leaf 18) (.leaf 4) (.leaf 15))) (.node (.node (.leaf 28) (.leaf 18) (.leaf 14)) (.node (.leaf 18) (.leaf 7) (.leaf 24)) (.node (.leaf 21) (.leaf 3) (.leaf 28))))
      (.node (.node (.node (.leaf 18) (.leaf 13) (.leaf 16)) (.node (.leaf 13) (.leaf 16) (.leaf 17)) (.node (.leaf 18) (.leaf 6) (.leaf 28))) (.node (.node (.leaf 15) (.leaf 8) (.leaf 8)) (.node (.leaf 18) (.leaf 7) (.leaf 28)) (.node (.leaf 18) (.leaf 8) (.leaf 21))) (.node (.node (.leaf 20) (.leaf 13) (.leaf 16)) (.node (.leaf 10) (.leaf 4) (.leaf 28)) (.node (.leaf 24) (.leaf 0) (.leaf 28))))
      (.node (.node (.node (.leaf 22) (.leaf 14) (.leaf 15)) (.node (.leaf 18) (.leaf 9) (.leaf 21)) (.node (.leaf 28) (.leaf 2) (.leaf 28))) (.node (.node (.leaf 18) (.leaf 8) (.leaf 13)) (.node (.leaf 14) (.leaf 8) (.leaf 26)) (.node (.leaf 18) (.leaf 8) (.leaf 16))) (.node (.node (.leaf 20) (.leaf 14) (.leaf 11)) (.node (.leaf 13) (.leaf 8) (.leaf 28)) (.node (.leaf 28) (.leaf 3) (.leaf 28)))))
private theorem tropW7_zip : TriTree.checkZipMin3 5 tropV7_0 tropV7_1 tropV7_2 tropW7_0 = true := rfl
private theorem tropV7_sub_0 : checkTropSub 729 243 243 81 5 12 tropTree_m7 tropW7_0 6 5 5 81 0 tropV7_0 = true := rfl
private theorem tropV7_sub_1 : checkTropSub 729 243 243 81 5 12 tropTree_m7 tropW7_0 6 5 5 81 243 tropV7_1 = true := rfl
private theorem tropV7_sub_2 : checkTropSub 729 243 243 81 5 12 tropTree_m7 tropW7_0 6 5 5 81 486 tropV7_2 = true := rfl

/-- Pure-kernel certified `m = 7` Tropical certificate (`p/q = 5/12`, `729` states). -/
theorem isTropicalCert_m7 : IsTropicalCert 7 5 12 (TriTree.get 6 tropTree_m7) :=
  isTropicalCert_of_triTree (by omega) (by omega) (by omega)
    (tropW7_zip)
    (checkTropSub_node tropV7_sub_0 tropV7_sub_1 tropV7_sub_2)

theorem tropical_m7_slope_bounds :
    (5 : ℝ) * Real.log 3 < (12 : ℝ) * Real.log 2 ∧
    (424 : ℝ) / 100 < (12 : ℝ) / ((12 : ℝ) * Real.log 2 - (5 : ℝ) * Real.log 3) ∧
    (601 : ℝ) / 100 < ((5 + 12 : ℕ) : ℝ) / ((12 : ℝ) * Real.log 2 - (5 : ℝ) * Real.log 3) ∧
    (177 : ℝ) / 100 < (5 : ℝ) / ((12 : ℝ) * Real.log 2 - (5 : ℝ) * Real.log 3) := by
  have hl2_lo := log2_gt_693147; have hl2_hi := log2_lt_693148
  have hl3_lo := log3_gt_1098612; have hl3_hi := log3_lt_1098613
  have hden : 0 < (12 : ℝ) * Real.log 2 - (5 : ℝ) * Real.log 3 := by linarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden]; linarith
  · push_cast; rw [lt_div_iff₀ hden]; linarith
  · rw [lt_div_iff₀ hden]; linarith

/-- **Certified `m = 7` (`729`-State) Simultaneous Lower Bounds** (`c_T > 4.24, c_C > 6.01, c_S > 1.77`). -/
theorem tropical_m7_stopping_time_bounds :
    (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (424 / 100 : ℝ) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ)) ∧
    (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (601 / 100 : ℝ) * Real.log (n : ℝ) ≤ (stdTotalStoppingTime n : ℝ)) ∧
    (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ReachesOne n ∧ (177 / 100 : ℝ) * Real.log (n : ℝ) ≤ (syrTotalStoppingTime n : ℝ)) := by
  rcases tropical_m7_slope_bounds with ⟨hlog, hT, hC, hS⟩
  exact tropicalCert_ratio_lower_bounds isTropicalCert_m7 hlog hT hC hS

/-! ### 2.4 Pure-Kernel `rfl` Tropical Certificate at `m = 9` (`6,561` States, `p/q = 4/9`) -/

def tropV9_0 : TriTree :=
  .node
    (.node
      (.node
        (.node (.node (.node (.leaf 17) (.leaf 13) (.leaf 17)) (.node (.leaf 12) (.leaf 11) (.leaf 17)) (.node (.leaf 21) (.leaf 10) (.leaf 22))) (.node (.node (.leaf 17) (.leaf 12) (.leaf 10)) (.node (.leaf 19) (.leaf 9) (.leaf 20)) (.node (.leaf 16) (.leaf 7) (.leaf 14))) (.node (.node (.leaf 19) (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 9) (.leaf 21)) (.node (.leaf 18) (.leaf 17) (.leaf 19))))
        (.node (.node (.node (.leaf 11) (.leaf 15) (.leaf 18)) (.node (.leaf 18) (.leaf 19) (.leaf 18)) (.node (.leaf 22) (.leaf 9) (.leaf 26))) (.node (.node (.leaf 12) (.leaf 9) (.leaf 18)) (.node (.leaf 19) (.leaf 17) (.leaf 17)) (.node (.leaf 20) (.leaf 13) (.leaf 23))) (.node (.node (.leaf 35) (.leaf 8) (.leaf 23)) (.node (.leaf 14) (.leaf 9) (.leaf 27)) (.node (.leaf 33) (.leaf 7) (.leaf 31))))
        (.node (.node (.node (.leaf 17) (.leaf 27) (.leaf 13)) (.node (.leaf 15) (.leaf 10) (.leaf 22)) (.node (.leaf 34) (.leaf 7) (.leaf 22))) (.node (.node (.leaf 14) (.leaf 15) (.leaf 18)) (.node (.leaf 15) (.leaf 3) (.leaf 35)) (.node (.leaf 19) (.leaf 7) (.leaf 24))) (.node (.node (.leaf 16) (.leaf 15) (.leaf 12)) (.node (.leaf 18) (.leaf 6) (.leaf 34)) (.node (.leaf 21) (.leaf 11) (.leaf 34)))))
      (.node
        (.node (.node (.node (.leaf 13) (.leaf 23) (.leaf 30)) (.node (.leaf 13) (.leaf 15) (.leaf 17)) (.node (.leaf 31) (.leaf 15) (.leaf 23))) (.node (.node (.leaf 17) (.leaf 14) (.leaf 11)) (.node (.leaf 18) (.leaf 10) (.leaf 19)) (.node (.leaf 17) (.leaf 7) (.leaf 23))) (.node (.node (.leaf 17) (.leaf 19) (.leaf 11)) (.node (.leaf 25) (.leaf 6) (.leaf 24)) (.node (.leaf 22) (.leaf 12) (.leaf 27))))
        (.node (.node (.node (.leaf 12) (.leaf 16) (.leaf 18)) (.node (.leaf 12) (.leaf 14) (.leaf 23)) (.node (.leaf 23) (.leaf 5) (.leaf 34))) (.node (.node (.leaf 17) (.leaf 14) (.leaf 12)) (.node (.leaf 16) (.leaf 15) (.leaf 18)) (.node (.leaf 22) (.leaf 8) (.leaf 31))) (.node (.node (.leaf 27) (.leaf 12) (.leaf 17)) (.node (.leaf 15) (.leaf 5) (.leaf 32)) (.node (.leaf 20) (.leaf 5) (.leaf 26))))
        (.node (.node (.node (.leaf 24) (.leaf 28) (.leaf 19)) (.node (.leaf 17) (.leaf 10) (.leaf 23)) (.node (.leaf 30) (.leaf 8) (.leaf 24))) (.node (.node (.leaf 12) (.leaf 15) (.leaf 12)) (.node (.leaf 17) (.leaf 10) (.leaf 22)) (.node (.leaf 17) (.leaf 19) (.leaf 16))) (.node (.node (.leaf 21) (.leaf 9) (.leaf 12)) (.node (.leaf 19) (.leaf 7) (.leaf 27)) (.node (.leaf 28) (.leaf 6) (.leaf 30)))))
      (.node
        (.node (.node (.node (.leaf 25) (.leaf 14) (.leaf 21)) (.node (.leaf 15) (.leaf 25) (.leaf 17)) (.node (.leaf 28) (.leaf 6) (.leaf 28))) (.node (.node (.leaf 18) (.leaf 10) (.leaf 10)) (.node (.leaf 21) (.leaf 11) (.leaf 22)) (.node (.leaf 19) (.leaf 5) (.leaf 17))) (.node (.node (.leaf 25) (.leaf 23) (.leaf 15)) (.node (.leaf 18) (.leaf 14) (.leaf 23)) (.node (.leaf 16) (.leaf 10) (.leaf 31))))
        (.node (.node (.node (.leaf 20) (.leaf 18) (.leaf 14)) (.node (.leaf 12) (.leaf 19) (.leaf 17)) (.node (.leaf 26) (.leaf 10) (.leaf 35))) (.node (.node (.leaf 17) (.leaf 10) (.leaf 14)) (.node (.leaf 19) (.leaf 7) (.leaf 27)) (.node (.leaf 23) (.leaf 9) (.leaf 19))) (.node (.node (.leaf 23) (.leaf 12) (.leaf 14)) (.node (.leaf 15) (.leaf 6) (.leaf 30)) (.node (.leaf 23) (.leaf 10) (.leaf 25))))
        (.node (.node (.node (.leaf 27) (.leaf 19) (.leaf 15)) (.node (.leaf 22) (.leaf 11) (.leaf 20)) (.node (.leaf 35) (.leaf 4) (.leaf 27))) (.node (.node (.leaf 14) (.leaf 9) (.leaf 22)) (.node (.leaf 19) (.leaf 15) (.leaf 23)) (.node (.leaf 24) (.leaf 10) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 10) (.leaf 10)) (.node (.leaf 15) (.leaf 7) (.leaf 33)) (.node (.leaf 24) (.leaf 9) (.leaf 31))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 19) (.leaf 18)) (.node (.leaf 15) (.leaf 12) (.leaf 18)) (.node (.leaf 23) (.leaf 7) (.leaf 22))) (.node (.node (.leaf 23) (.leaf 9) (.leaf 11)) (.node (.leaf 23) (.leaf 11) (.leaf 20)) (.node (.leaf 23) (.leaf 7) (.leaf 14))) (.node (.node (.leaf 18) (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 6) (.leaf 23)) (.node (.leaf 20) (.leaf 11) (.leaf 19))))
        (.node (.node (.node (.leaf 11) (.leaf 15) (.leaf 26)) (.node (.leaf 12) (.leaf 15) (.leaf 19)) (.node (.leaf 24) (.leaf 16) (.leaf 27))) (.node (.node (.leaf 11) (.leaf 14) (.leaf 11)) (.node (.leaf 15) (.leaf 11) (.leaf 23)) (.node (.leaf 14) (.leaf 13) (.leaf 16))) (.node (.node (.leaf 29) (.leaf 11) (.leaf 24)) (.node (.leaf 11) (.leaf 12) (.leaf 27)) (.node (.leaf 23) (.leaf 6) (.leaf 36))))
        (.node (.node (.node (.leaf 15) (.leaf 18) (.leaf 13)) (.node (.leaf 13) (.leaf 10) (.leaf 22)) (.node (.leaf 28) (.leaf 11) (.leaf 31))) (.node (.node (.leaf 14) (.leaf 9) (.leaf 14)) (.node (.leaf 14) (.leaf 7) (.leaf 28)) (.node (.leaf 18) (.leaf 6) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 12) (.leaf 11)) (.node (.leaf 19) (.leaf 5) (.leaf 26)) (.node (.leaf 20) (.leaf 4) (.leaf 30)))))
      (.node
        (.node (.node (.node (.leaf 17) (.leaf 16) (.leaf 21)) (.node (.leaf 16) (.leaf 16) (.leaf 23)) (.node (.leaf 31) (.leaf 9) (.leaf 23))) (.node (.node (.leaf 17) (.leaf 15) (.leaf 7)) (.node (.leaf 26) (.leaf 12) (.leaf 19)) (.node (.leaf 15) (.leaf 13) (.leaf 22))) (.node (.node (.leaf 23) (.leaf 17) (.leaf 18)) (.node (.leaf 19) (.leaf 6) (.leaf 28)) (.node (.leaf 17) (.leaf 14) (.leaf 20))))
        (.node (.node (.node (.leaf 17) (.leaf 17) (.leaf 15)) (.node (.leaf 23) (.leaf 21) (.leaf 20)) (.node (.leaf 27) (.leaf 15) (.leaf 36))) (.node (.node (.leaf 12) (.leaf 19) (.leaf 14)) (.node (.leaf 19) (.leaf 12) (.leaf 23)) (.node (.leaf 22) (.leaf 14) (.leaf 23))) (.node (.node (.leaf 20) (.leaf 15) (.leaf 15)) (.node (.leaf 10) (.leaf 4) (.leaf 26)) (.node (.leaf 20) (.leaf 2) (.leaf 27))))
        (.node (.node (.node (.leaf 18) (.leaf 21) (.leaf 14)) (.node (.leaf 20) (.leaf 11) (.leaf 23)) (.node (.leaf 28) (.leaf 10) (.leaf 21))) (.node (.node (.leaf 15) (.leaf 10) (.leaf 14)) (.node (.leaf 15) (.leaf 7) (.leaf 22)) (.node (.leaf 23) (.leaf 9) (.leaf 21))) (.node (.node (.leaf 17) (.leaf 11) (.leaf 18)) (.node (.leaf 15) (.leaf 7) (.leaf 20)) (.node (.leaf 27) (.leaf 14) (.leaf 23)))))
      (.node
        (.node (.node (.node (.leaf 22) (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 19) (.leaf 17)) (.node (.leaf 25) (.leaf 2) (.leaf 22))) (.node (.node (.leaf 14) (.leaf 11) (.leaf 21)) (.node (.leaf 22) (.leaf 23) (.leaf 15)) (.node (.leaf 18) (.leaf 7) (.leaf 14))) (.node (.node (.leaf 23) (.leaf 22) (.leaf 15)) (.node (.leaf 20) (.leaf 11) (.leaf 19)) (.node (.leaf 26) (.leaf 9) (.leaf 21))))
        (.node (.node (.node (.leaf 15) (.leaf 19) (.leaf 14)) (.node (.leaf 15) (.leaf 18) (.leaf 13)) (.node (.leaf 24) (.leaf 8) (.leaf 30))) (.node (.node (.leaf 23) (.leaf 15) (.leaf 11)) (.node (.leaf 16) (.leaf 11) (.leaf 20)) (.node (.leaf 15) (.leaf 13) (.leaf 17))) (.node (.node (.leaf 22) (.leaf 11) (.leaf 14)) (.node (.leaf 16) (.leaf 8) (.leaf 33)) (.node (.leaf 22) (.leaf 2) (.leaf 31))))
        (.node (.node (.node (.leaf 27) (.leaf 20) (.leaf 13)) (.node (.leaf 13) (.leaf 7) (.leaf 17)) (.node (.leaf 28) (.leaf 8) (.leaf 28))) (.node (.node (.leaf 16) (.leaf 14) (.leaf 11)) (.node (.leaf 10) (.leaf 9) (.leaf 24)) (.node (.leaf 22) (.leaf 11) (.leaf 16))) (.node (.node (.leaf 26) (.leaf 12) (.leaf 11)) (.node (.leaf 11) (.leaf 13) (.leaf 24)) (.node (.leaf 23) (.leaf 6) (.leaf 35))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 23) (.leaf 15) (.leaf 21)) (.node (.leaf 14) (.leaf 14) (.leaf 21)) (.node (.leaf 19) (.leaf 11) (.leaf 24))) (.node (.node (.leaf 24) (.leaf 6) (.leaf 12)) (.node (.leaf 16) (.leaf 15) (.leaf 21)) (.node (.leaf 22) (.leaf 6) (.leaf 12))) (.node (.node (.leaf 19) (.leaf 12) (.leaf 17)) (.node (.leaf 15) (.leaf 6) (.leaf 20)) (.node (.leaf 20) (.leaf 15) (.leaf 24))))
        (.node (.node (.node (.leaf 14) (.leaf 14) (.leaf 22)) (.node (.leaf 14) (.leaf 18) (.leaf 23)) (.node (.leaf 19) (.leaf 10) (.leaf 31))) (.node (.node (.leaf 13) (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 11) (.leaf 22)) (.node (.leaf 16) (.leaf 17) (.leaf 20))) (.node (.node (.leaf 27) (.leaf 10) (.leaf 22)) (.node (.leaf 13) (.leaf 7) (.leaf 27)) (.node (.leaf 23) (.leaf 3) (.leaf 36))))
        (.node (.node (.node (.leaf 23) (.leaf 26) (.leaf 21)) (.node (.leaf 17) (.leaf 21) (.leaf 24)) (.node (.leaf 36) (.leaf 6) (.leaf 24))) (.node (.node (.leaf 18) (.leaf 10) (.leaf 16)) (.node (.leaf 14) (.leaf 4) (.leaf 25)) (.node (.leaf 19) (.leaf 14) (.leaf 19))) (.node (.node (.leaf 18) (.leaf 23) (.leaf 20)) (.node (.leaf 18) (.leaf 7) (.leaf 23)) (.node (.leaf 22) (.leaf 10) (.leaf 30)))))
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 19) (.leaf 26)) (.node (.leaf 16) (.leaf 9) (.leaf 25)) (.node (.leaf 25) (.leaf 5) (.leaf 27))) (.node (.node (.leaf 15) (.leaf 10) (.leaf 10)) (.node (.leaf 22) (.leaf 14) (.leaf 19)) (.node (.leaf 23) (.leaf 7) (.leaf 15))) (.node (.node (.leaf 25) (.leaf 20) (.leaf 11)) (.node (.leaf 23) (.leaf 7) (.leaf 25)) (.node (.leaf 18) (.leaf 7) (.leaf 26))))
        (.node (.node (.node (.leaf 18) (.leaf 15) (.leaf 16)) (.node (.leaf 22) (.leaf 15) (.leaf 20)) (.node (.leaf 21) (.leaf 10) (.leaf 25))) (.node (.node (.leaf 19) (.leaf 15) (.leaf 17)) (.node (.leaf 27) (.leaf 10) (.leaf 23)) (.node (.leaf 24) (.leaf 10) (.leaf 23))) (.node (.node (.leaf 31) (.leaf 9) (.leaf 23)) (.node (.leaf 10) (.leaf 2) (.leaf 29)) (.node (.leaf 17) (.leaf 0) (.leaf 27))))
        (.node (.node (.node (.leaf 20) (.leaf 20) (.leaf 14)) (.node (.leaf 17) (.leaf 12) (.leaf 27)) (.node (.leaf 23) (.leaf 11) (.leaf 20))) (.node (.node (.leaf 15) (.leaf 8) (.leaf 11)) (.node (.leaf 23) (.leaf 11) (.leaf 26)) (.node (.leaf 25) (.leaf 13) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 6) (.leaf 26)) (.node (.leaf 30) (.leaf 11) (.leaf 26)))))
      (.node
        (.node (.node (.node (.leaf 22) (.leaf 16) (.leaf 22)) (.node (.leaf 11) (.leaf 15) (.leaf 19)) (.node (.leaf 22) (.leaf 6) (.leaf 18))) (.node (.node (.leaf 14) (.leaf 6) (.leaf 11)) (.node (.leaf 24) (.leaf 22) (.leaf 23)) (.node (.leaf 22) (.leaf 5) (.leaf 16))) (.node (.node (.leaf 33) (.leaf 13) (.leaf 16)) (.node (.leaf 17) (.leaf 19) (.leaf 19)) (.node (.leaf 19) (.leaf 4) (.leaf 22))))
        (.node (.node (.node (.leaf 19) (.leaf 9) (.leaf 15)) (.node (.leaf 14) (.leaf 20) (.leaf 19)) (.node (.leaf 26) (.leaf 11) (.leaf 36))) (.node (.node (.leaf 13) (.leaf 10) (.leaf 13)) (.node (.leaf 15) (.leaf 11) (.leaf 31)) (.node (.leaf 18) (.leaf 19) (.leaf 18))) (.node (.node (.leaf 21) (.leaf 9) (.leaf 12)) (.node (.leaf 15) (.leaf 14) (.leaf 29)) (.node (.leaf 24) (.leaf 4) (.leaf 33))))
        (.node (.node (.node (.leaf 19) (.leaf 14) (.leaf 19)) (.node (.leaf 17) (.leaf 10) (.leaf 15)) (.node (.leaf 26) (.leaf 2) (.leaf 27))) (.node (.node (.leaf 17) (.leaf 15) (.leaf 15)) (.node (.leaf 13) (.leaf 8) (.leaf 27)) (.node (.leaf 28) (.leaf 10) (.leaf 15))) (.node (.node (.leaf 22) (.leaf 14) (.leaf 18)) (.node (.leaf 13) (.leaf 7) (.leaf 26)) (.node (.leaf 31) (.leaf 6) (.leaf 36))))))
def tropV9_1 : TriTree :=
  .node
    (.node
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 15) (.leaf 20)) (.node (.leaf 17) (.leaf 11) (.leaf 18)) (.node (.leaf 21) (.leaf 5) (.leaf 26))) (.node (.node (.leaf 22) (.leaf 10) (.leaf 14)) (.node (.leaf 16) (.leaf 10) (.leaf 29)) (.node (.leaf 19) (.leaf 14) (.leaf 15))) (.node (.node (.leaf 20) (.leaf 17) (.leaf 20)) (.node (.leaf 18) (.leaf 10) (.leaf 23)) (.node (.leaf 20) (.leaf 16) (.leaf 17))))
        (.node (.node (.node (.leaf 15) (.leaf 13) (.leaf 17)) (.node (.leaf 12) (.leaf 19) (.leaf 17)) (.node (.leaf 26) (.leaf 11) (.leaf 24))) (.node (.node (.leaf 10) (.leaf 10) (.leaf 16)) (.node (.leaf 19) (.leaf 14) (.leaf 19)) (.node (.leaf 15) (.leaf 18) (.leaf 27))) (.node (.node (.leaf 27) (.leaf 11) (.leaf 22)) (.node (.leaf 11) (.leaf 8) (.leaf 22)) (.node (.leaf 27) (.leaf 7) (.leaf 34))))
        (.node (.node (.node (.leaf 22) (.leaf 22) (.leaf 18)) (.node (.leaf 18) (.leaf 11) (.leaf 18)) (.node (.leaf 35) (.leaf 2) (.leaf 23))) (.node (.node (.leaf 19) (.leaf 11) (.leaf 22)) (.node (.leaf 19) (.leaf 6) (.leaf 32)) (.node (.leaf 18) (.leaf 3) (.leaf 23))) (.node (.node (.leaf 16) (.leaf 22) (.leaf 12)) (.node (.leaf 20) (.leaf 5) (.leaf 27)) (.node (.leaf 30) (.leaf 9) (.leaf 36)))))
      (.node
        (.node (.node (.node (.leaf 15) (.leaf 27) (.leaf 27)) (.node (.leaf 15) (.leaf 18) (.leaf 22)) (.node (.leaf 31) (.leaf 11) (.leaf 27))) (.node (.node (.leaf 23) (.leaf 10) (.leaf 9)) (.node (.leaf 17) (.leaf 12) (.leaf 18)) (.node (.leaf 17) (.leaf 8) (.leaf 16))) (.node (.node (.leaf 22) (.leaf 17) (.leaf 12)) (.node (.leaf 27) (.leaf 6) (.leaf 23)) (.node (.leaf 20) (.leaf 13) (.leaf 22))))
        (.node (.node (.node (.leaf 14) (.leaf 20) (.leaf 26)) (.node (.leaf 14) (.leaf 15) (.leaf 19)) (.node (.leaf 21) (.leaf 6) (.leaf 28))) (.node (.node (.leaf 14) (.leaf 14) (.leaf 15)) (.node (.leaf 18) (.leaf 18) (.leaf 23)) (.node (.leaf 18) (.leaf 11) (.leaf 31))) (.node (.node (.leaf 23) (.leaf 10) (.leaf 14)) (.node (.leaf 18) (.leaf 4) (.leaf 30)) (.node (.leaf 16) (.leaf 3) (.leaf 29))))
        (.node (.node (.node (.leaf 23) (.leaf 21) (.leaf 15)) (.node (.leaf 23) (.leaf 14) (.leaf 27)) (.node (.leaf 27) (.leaf 6) (.leaf 23))) (.node (.node (.leaf 14) (.leaf 17) (.leaf 19)) (.node (.leaf 13) (.leaf 5) (.leaf 30)) (.node (.leaf 22) (.leaf 19) (.leaf 14))) (.node (.node (.leaf 19) (.leaf 10) (.leaf 14)) (.node (.leaf 18) (.leaf 14) (.leaf 22)) (.node (.leaf 35) (.leaf 6) (.leaf 29)))))
      (.node
        (.node (.node (.node (.leaf 24) (.leaf 14) (.leaf 19)) (.node (.leaf 12) (.leaf 18) (.leaf 23)) (.node (.leaf 34) (.leaf 13) (.leaf 23))) (.node (.node (.leaf 12) (.leaf 15) (.leaf 15)) (.node (.leaf 28) (.leaf 13) (.leaf 24)) (.node (.leaf 17) (.leaf 10) (.leaf 18))) (.node (.node (.leaf 23) (.leaf 17) (.leaf 15)) (.node (.leaf 12) (.leaf 9) (.leaf 27)) (.node (.leaf 19) (.leaf 5) (.leaf 26))))
        (.node (.node (.node (.leaf 23) (.leaf 13) (.leaf 12)) (.node (.leaf 14) (.leaf 25) (.leaf 15)) (.node (.leaf 24) (.leaf 5) (.leaf 32))) (.node (.node (.leaf 18) (.leaf 9) (.leaf 7)) (.node (.leaf 18) (.leaf 9) (.leaf 23)) (.node (.leaf 21) (.leaf 9) (.leaf 19))) (.node (.node (.leaf 20) (.leaf 17) (.leaf 16)) (.node (.leaf 18) (.leaf 7) (.leaf 27)) (.node (.leaf 18) (.leaf 6) (.leaf 25))))
        (.node (.node (.node (.leaf 31) (.leaf 15) (.leaf 12)) (.node (.leaf 17) (.leaf 9) (.leaf 23)) (.node (.leaf 32) (.leaf 7) (.leaf 30))) (.node (.node (.leaf 15) (.leaf 10) (.leaf 16)) (.node (.leaf 19) (.leaf 11) (.leaf 23)) (.node (.leaf 23) (.leaf 15) (.leaf 19))) (.node (.node (.leaf 17) (.leaf 12) (.leaf 11)) (.node (.leaf 17) (.leaf 8) (.leaf 35)) (.node (.leaf 22) (.leaf 11) (.leaf 31))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 17) (.leaf 19) (.leaf 21)) (.node (.leaf 12) (.leaf 13) (.leaf 15)) (.node (.leaf 27) (.leaf 6) (.leaf 22))) (.node (.node (.leaf 22) (.leaf 11) (.leaf 11)) (.node (.leaf 21) (.leaf 8) (.leaf 19)) (.node (.leaf 17) (.leaf 3) (.leaf 15))) (.node (.node (.leaf 20) (.leaf 18) (.leaf 23)) (.node (.leaf 13) (.leaf 11) (.leaf 25)) (.node (.leaf 22) (.leaf 7) (.leaf 18))))
        (.node (.node (.node (.leaf 17) (.leaf 19) (.leaf 18)) (.node (.leaf 15) (.leaf 18) (.leaf 19)) (.node (.leaf 23) (.leaf 14) (.leaf 24))) (.node (.node (.leaf 14) (.leaf 10) (.leaf 9)) (.node (.leaf 14) (.leaf 12) (.leaf 21)) (.node (.leaf 17) (.leaf 14) (.leaf 18))) (.node (.node (.leaf 27) (.leaf 15) (.leaf 24)) (.node (.leaf 10) (.leaf 8) (.leaf 31)) (.node (.leaf 27) (.leaf 11) (.leaf 36))))
        (.node (.node (.node (.leaf 19) (.leaf 17) (.leaf 15)) (.node (.leaf 14) (.leaf 15) (.leaf 20)) (.node (.leaf 30) (.leaf 8) (.leaf 31))) (.node (.node (.leaf 10) (.leaf 10) (.leaf 19)) (.node (.leaf 15) (.leaf 13) (.leaf 26)) (.node (.leaf 20) (.leaf 4) (.leaf 16))) (.node (.node (.leaf 26) (.leaf 14) (.leaf 16)) (.node (.leaf 22) (.leaf 10) (.leaf 27)) (.node (.leaf 23) (.leaf 7) (.leaf 36)))))
      (.node
        (.node (.node (.node (.leaf 17) (.leaf 18) (.leaf 19)) (.node (.leaf 23) (.leaf 13) (.leaf 22)) (.node (.leaf 33) (.leaf 6) (.leaf 20))) (.node (.node (.leaf 14) (.leaf 18) (.leaf 7)) (.node (.leaf 18) (.leaf 15) (.leaf 20)) (.node (.leaf 18) (.leaf 10) (.leaf 17))) (.node (.node (.leaf 22) (.leaf 23) (.leaf 14)) (.node (.leaf 19) (.leaf 14) (.leaf 33)) (.node (.leaf 20) (.leaf 7) (.leaf 20))))
        (.node (.node (.node (.leaf 14) (.leaf 13) (.leaf 19)) (.node (.leaf 16) (.leaf 16) (.leaf 16)) (.node (.leaf 23) (.leaf 18) (.leaf 30))) (.node (.node (.leaf 13) (.leaf 18) (.leaf 14)) (.node (.leaf 26) (.leaf 12) (.leaf 20)) (.node (.leaf 19) (.leaf 10) (.leaf 21))) (.node (.node (.leaf 23) (.leaf 11) (.leaf 13)) (.node (.leaf 11) (.leaf 2) (.leaf 26)) (.node (.leaf 23) (.leaf 5) (.leaf 28))))
        (.node (.node (.node (.leaf 16) (.leaf 28) (.leaf 12)) (.node (.leaf 24) (.leaf 11) (.leaf 19)) (.node (.leaf 27) (.leaf 7) (.leaf 30))) (.node (.node (.leaf 15) (.leaf 11) (.leaf 14)) (.node (.leaf 15) (.leaf 8) (.leaf 21)) (.node (.leaf 22) (.leaf 9) (.leaf 22))) (.node (.node (.leaf 18) (.leaf 8) (.leaf 20)) (.node (.leaf 14) (.leaf 3) (.leaf 23)) (.node (.leaf 28) (.leaf 8) (.leaf 22)))))
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 18) (.leaf 18)) (.node (.leaf 11) (.leaf 19) (.leaf 17)) (.node (.leaf 25) (.leaf 3) (.leaf 22))) (.node (.node (.leaf 16) (.leaf 12) (.leaf 16)) (.node (.leaf 21) (.leaf 16) (.leaf 15)) (.node (.leaf 23) (.leaf 9) (.leaf 19))) (.node (.node (.leaf 23) (.leaf 17) (.leaf 19)) (.node (.leaf 23) (.leaf 12) (.leaf 20)) (.node (.leaf 19) (.leaf 11) (.leaf 30))))
        (.node (.node (.node (.leaf 22) (.leaf 19) (.leaf 16)) (.node (.leaf 18) (.leaf 19) (.leaf 14)) (.node (.leaf 28) (.leaf 8) (.leaf 27))) (.node (.node (.leaf 20) (.leaf 11) (.leaf 11)) (.node (.leaf 15) (.leaf 15) (.leaf 23)) (.node (.leaf 18) (.leaf 14) (.leaf 23))) (.node (.node (.leaf 21) (.leaf 11) (.leaf 14)) (.node (.leaf 14) (.leaf 3) (.leaf 36)) (.node (.leaf 23) (.leaf 6) (.leaf 26))))
        (.node (.node (.node (.leaf 23) (.leaf 20) (.leaf 14)) (.node (.leaf 15) (.leaf 7) (.leaf 22)) (.node (.leaf 26) (.leaf 5) (.leaf 35))) (.node (.node (.leaf 23) (.leaf 10) (.leaf 11)) (.node (.leaf 14) (.leaf 6) (.leaf 21)) (.node (.leaf 23) (.leaf 9) (.leaf 15))) (.node (.node (.leaf 18) (.leaf 15) (.leaf 12)) (.node (.leaf 12) (.leaf 10) (.leaf 30)) (.node (.leaf 22) (.leaf 3) (.leaf 36))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 21) (.leaf 14) (.leaf 30)) (.node (.leaf 19) (.leaf 9) (.leaf 19)) (.node (.leaf 20) (.leaf 8) (.leaf 23))) (.node (.node (.leaf 24) (.leaf 10) (.leaf 13)) (.node (.leaf 18) (.leaf 18) (.leaf 23)) (.node (.leaf 17) (.leaf 5) (.leaf 14))) (.node (.node (.leaf 17) (.leaf 14) (.leaf 15)) (.node (.leaf 21) (.leaf 10) (.leaf 22)) (.node (.leaf 15) (.leaf 18) (.leaf 21))))
        (.node (.node (.node (.leaf 15) (.leaf 15) (.leaf 20)) (.node (.leaf 15) (.leaf 20) (.leaf 27)) (.node (.leaf 19) (.leaf 12) (.leaf 26))) (.node (.node (.leaf 16) (.leaf 20) (.leaf 18)) (.node (.leaf 14) (.leaf 15) (.leaf 19)) (.node (.leaf 13) (.leaf 17) (.leaf 26))) (.node (.node (.leaf 30) (.leaf 10) (.leaf 18)) (.node (.leaf 11) (.leaf 7) (.leaf 26)) (.node (.leaf 20) (.leaf 4) (.leaf 31))))
        (.node (.node (.node (.leaf 17) (.leaf 18) (.leaf 19)) (.node (.leaf 14) (.leaf 16) (.leaf 23)) (.node (.leaf 28) (.leaf 13) (.leaf 25))) (.node (.node (.leaf 13) (.leaf 9) (.leaf 15)) (.node (.leaf 13) (.leaf 10) (.leaf 28)) (.node (.leaf 17) (.leaf 6) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 16) (.leaf 16)) (.node (.leaf 12) (.leaf 9) (.leaf 21)) (.node (.leaf 24) (.leaf 10) (.leaf 34)))))
      (.node
        (.node (.node (.node (.leaf 16) (.leaf 26) (.leaf 25)) (.node (.leaf 13) (.leaf 11) (.leaf 24)) (.node (.leaf 24) (.leaf 7) (.leaf 31))) (.node (.node (.leaf 13) (.leaf 11) (.leaf 10)) (.node (.leaf 21) (.leaf 14) (.leaf 18)) (.node (.leaf 21) (.leaf 7) (.leaf 21))) (.node (.node (.leaf 24) (.leaf 24) (.leaf 8)) (.node (.leaf 17) (.leaf 3) (.leaf 23)) (.node (.leaf 21) (.leaf 8) (.leaf 18))))
        (.node (.node (.node (.leaf 12) (.leaf 13) (.leaf 15)) (.node (.leaf 17) (.leaf 10) (.leaf 23)) (.node (.leaf 19) (.leaf 11) (.leaf 27))) (.node (.node (.leaf 19) (.leaf 14) (.leaf 10)) (.node (.leaf 22) (.leaf 11) (.leaf 27)) (.node (.leaf 23) (.leaf 15) (.leaf 22))) (.node (.node (.leaf 31) (.leaf 11) (.leaf 21)) (.node (.leaf 15) (.leaf 3) (.leaf 34)) (.node (.leaf 22) (.leaf 0) (.leaf 28))))
        (.node (.node (.node (.leaf 20) (.leaf 19) (.leaf 15)) (.node (.leaf 22) (.leaf 13) (.leaf 31)) (.node (.leaf 27) (.leaf 12) (.leaf 23))) (.node (.node (.leaf 19) (.leaf 7) (.leaf 12)) (.node (.leaf 21) (.leaf 8) (.leaf 26)) (.node (.leaf 24) (.leaf 14) (.leaf 16))) (.node (.node (.leaf 20) (.leaf 18) (.leaf 19)) (.node (.leaf 16) (.leaf 5) (.leaf 24)) (.node (.leaf 25) (.leaf 5) (.leaf 29)))))
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 14) (.leaf 16)) (.node (.leaf 9) (.leaf 18) (.leaf 16)) (.node (.leaf 23) (.leaf 5) (.leaf 20))) (.node (.node (.leaf 14) (.leaf 14) (.leaf 8)) (.node (.leaf 26) (.leaf 16) (.leaf 18)) (.node (.leaf 25) (.leaf 4) (.leaf 12))) (.node (.node (.leaf 27) (.leaf 15) (.leaf 11)) (.node (.leaf 22) (.leaf 19) (.leaf 26)) (.node (.leaf 19) (.leaf 11) (.leaf 21))))
        (.node (.node (.node (.leaf 15) (.leaf 14) (.leaf 22)) (.node (.leaf 19) (.leaf 23) (.leaf 19)) (.node (.leaf 25) (.leaf 8) (.leaf 32))) (.node (.node (.leaf 18) (.leaf 12) (.leaf 11)) (.node (.leaf 16) (.leaf 8) (.leaf 31)) (.node (.leaf 20) (.leaf 15) (.leaf 16))) (.node (.node (.leaf 29) (.leaf 11) (.leaf 14)) (.node (.leaf 17) (.leaf 10) (.leaf 35)) (.node (.leaf 23) (.leaf 9) (.leaf 35))))
        (.node (.node (.node (.leaf 23) (.leaf 18) (.leaf 15)) (.node (.leaf 23) (.leaf 10) (.leaf 19)) (.node (.leaf 29) (.leaf 1) (.leaf 28))) (.node (.node (.leaf 13) (.leaf 20) (.leaf 18)) (.node (.leaf 14) (.leaf 7) (.leaf 22)) (.node (.leaf 27) (.leaf 5) (.leaf 16))) (.node (.node (.leaf 20) (.leaf 15) (.leaf 12)) (.node (.leaf 12) (.leaf 7) (.leaf 27)) (.node (.leaf 26) (.leaf 7) (.leaf 35))))))
def tropV9_2 : TriTree :=
  .node
    (.node
      (.node
        (.node (.node (.node (.leaf 20) (.leaf 14) (.leaf 19)) (.node (.leaf 14) (.leaf 8) (.leaf 15)) (.node (.leaf 26) (.leaf 7) (.leaf 19))) (.node (.node (.leaf 18) (.leaf 9) (.leaf 11)) (.node (.leaf 22) (.leaf 11) (.leaf 27)) (.node (.leaf 19) (.leaf 7) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14) (.leaf 16)) (.node (.leaf 12) (.leaf 15) (.leaf 22)) (.node (.leaf 23) (.leaf 11) (.leaf 18))))
        (.node (.node (.node (.leaf 16) (.leaf 13) (.leaf 20)) (.node (.leaf 16) (.leaf 15) (.leaf 18)) (.node (.leaf 19) (.leaf 15) (.leaf 30))) (.node (.node (.leaf 12) (.leaf 11) (.leaf 12)) (.node (.leaf 15) (.leaf 14) (.leaf 19)) (.node (.leaf 19) (.leaf 15) (.leaf 22))) (.node (.node (.leaf 35) (.leaf 8) (.leaf 19)) (.node (.leaf 10) (.leaf 7) (.leaf 27)) (.node (.leaf 31) (.leaf 7) (.leaf 29))))
        (.node (.node (.node (.leaf 18) (.leaf 21) (.leaf 15)) (.node (.leaf 12) (.leaf 8) (.leaf 16)) (.node (.leaf 29) (.leaf 4) (.leaf 25))) (.node (.node (.leaf 19) (.leaf 12) (.leaf 16)) (.node (.leaf 19) (.leaf 7) (.leaf 28)) (.node (.leaf 15) (.leaf 8) (.leaf 27))) (.node (.node (.leaf 19) (.leaf 17) (.leaf 13)) (.node (.leaf 23) (.leaf 4) (.leaf 31)) (.node (.leaf 27) (.leaf 11) (.leaf 36)))))
      (.node
        (.node (.node (.node (.leaf 14) (.leaf 22) (.leaf 22)) (.node (.leaf 18) (.leaf 13) (.leaf 19)) (.node (.leaf 26) (.leaf 12) (.leaf 23))) (.node (.node (.leaf 21) (.leaf 15) (.leaf 13)) (.node (.leaf 20) (.leaf 14) (.leaf 15)) (.node (.leaf 18) (.leaf 5) (.leaf 23))) (.node (.node (.leaf 18) (.leaf 22) (.leaf 14)) (.node (.leaf 20) (.leaf 4) (.leaf 23)) (.node (.leaf 29) (.leaf 10) (.leaf 21))))
        (.node (.node (.node (.leaf 15) (.leaf 20) (.leaf 19)) (.node (.leaf 15) (.leaf 18) (.leaf 22)) (.node (.leaf 23) (.leaf 4) (.leaf 31))) (.node (.node (.leaf 14) (.leaf 16) (.leaf 10)) (.node (.leaf 17) (.leaf 11) (.leaf 22)) (.node (.leaf 17) (.leaf 9) (.leaf 24))) (.node (.node (.leaf 22) (.leaf 9) (.leaf 18)) (.node (.leaf 16) (.leaf 10) (.leaf 36)) (.node (.leaf 19) (.leaf 4) (.leaf 25))))
        (.node (.node (.node (.leaf 27) (.leaf 26) (.leaf 21)) (.node (.leaf 22) (.leaf 10) (.leaf 23)) (.node (.leaf 22) (.leaf 14) (.leaf 23))) (.node (.node (.leaf 15) (.leaf 10) (.leaf 19)) (.node (.leaf 18) (.leaf 7) (.leaf 27)) (.node (.leaf 18) (.leaf 15) (.leaf 17))) (.node (.node (.leaf 22) (.leaf 11) (.leaf 14)) (.node (.leaf 22) (.leaf 6) (.leaf 21)) (.node (.leaf 32) (.leaf 6) (.leaf 25)))))
      (.node
        (.node (.node (.node (.leaf 23) (.leaf 16) (.leaf 18)) (.node (.leaf 14) (.leaf 20) (.leaf 21)) (.node (.leaf 27) (.leaf 6) (.leaf 21))) (.node (.node (.leaf 14) (.leaf 17) (.leaf 18)) (.node (.leaf 27) (.leaf 15) (.leaf 17)) (.node (.leaf 22) (.leaf 10) (.leaf 16))) (.node (.node (.leaf 27) (.leaf 23) (.leaf 13)) (.node (.leaf 13) (.leaf 9) (.leaf 22)) (.node (.leaf 18) (.leaf 7) (.leaf 26))))
        (.node (.node (.node (.leaf 16) (.leaf 14) (.leaf 15)) (.node (.leaf 10) (.leaf 27) (.leaf 14)) (.node (.leaf 23) (.leaf 7) (.leaf 30))) (.node (.node (.leaf 14) (.leaf 11) (.leaf 8)) (.node (.leaf 26) (.leaf 5) (.leaf 21)) (.node (.leaf 19) (.leaf 10) (.leaf 17))) (.node (.node (.leaf 23) (.leaf 14) (.leaf 13)) (.node (.leaf 15) (.leaf 9) (.leaf 30)) (.node (.leaf 23) (.leaf 7) (.leaf 30))))
        (.node (.node (.node (.leaf 31) (.leaf 22) (.leaf 12)) (.node (.leaf 14) (.leaf 13) (.leaf 17)) (.node (.leaf 30) (.leaf 7) (.leaf 25))) (.node (.node (.leaf 13) (.leaf 11) (.leaf 15)) (.node (.leaf 15) (.leaf 12) (.leaf 21)) (.node (.leaf 27) (.leaf 11) (.leaf 23))) (.node (.node (.leaf 20) (.leaf 15) (.leaf 11)) (.node (.leaf 14) (.leaf 6) (.leaf 28)) (.node (.leaf 30) (.leaf 7) (.leaf 27))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 14) (.leaf 15) (.leaf 23)) (.node (.leaf 13) (.leaf 10) (.leaf 16)) (.node (.leaf 22) (.leaf 4) (.leaf 22))) (.node (.node (.leaf 19) (.leaf 6) (.leaf 8)) (.node (.leaf 19) (.leaf 7) (.leaf 19)) (.node (.leaf 23) (.leaf 6) (.leaf 19))) (.node (.node (.leaf 23) (.leaf 12) (.leaf 21)) (.node (.leaf 17) (.leaf 9) (.leaf 24)) (.node (.leaf 24) (.leaf 11) (.leaf 22))))
        (.node (.node (.node (.leaf 18) (.leaf 19) (.leaf 21)) (.node (.leaf 15) (.leaf 12) (.leaf 26)) (.node (.leaf 27) (.leaf 12) (.leaf 25))) (.node (.node (.leaf 13) (.leaf 15) (.leaf 13)) (.node (.leaf 12) (.leaf 14) (.leaf 23)) (.node (.leaf 15) (.leaf 14) (.leaf 17))) (.node (.node (.leaf 26) (.leaf 18) (.leaf 23)) (.node (.leaf 11) (.leaf 15) (.leaf 31)) (.node (.leaf 23) (.leaf 8) (.leaf 32))))
        (.node (.node (.node (.leaf 19) (.leaf 20) (.leaf 14)) (.node (.leaf 16) (.leaf 18) (.leaf 20)) (.node (.leaf 27) (.leaf 6) (.leaf 27))) (.node (.node (.leaf 14) (.leaf 14) (.leaf 19)) (.node (.leaf 12) (.leaf 6) (.leaf 26)) (.node (.leaf 23) (.leaf 7) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 15) (.leaf 18)) (.node (.leaf 22) (.leaf 10) (.leaf 24)) (.node (.leaf 23) (.leaf 10) (.leaf 31)))))
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 17) (.leaf 25)) (.node (.leaf 20) (.leaf 17) (.leaf 19)) (.node (.leaf 35) (.leaf 14) (.leaf 23))) (.node (.node (.leaf 18) (.leaf 16) (.leaf 10)) (.node (.leaf 21) (.leaf 12) (.leaf 23)) (.node (.leaf 15) (.leaf 15) (.leaf 15))) (.node (.node (.leaf 22) (.leaf 22) (.leaf 11)) (.node (.leaf 17) (.leaf 6) (.leaf 27)) (.node (.leaf 19) (.leaf 9) (.leaf 20))))
        (.node (.node (.node (.leaf 15) (.leaf 18) (.leaf 19)) (.node (.leaf 23) (.leaf 13) (.leaf 14)) (.node (.leaf 25) (.leaf 9) (.leaf 31))) (.node (.node (.leaf 16) (.leaf 20) (.leaf 8)) (.node (.leaf 18) (.leaf 10) (.leaf 26)) (.node (.leaf 19) (.leaf 8) (.leaf 30))) (.node (.node (.leaf 22) (.leaf 12) (.leaf 14)) (.node (.leaf 10) (.leaf 2) (.leaf 25)) (.node (.leaf 19) (.leaf 3) (.leaf 26))))
        (.node (.node (.node (.leaf 18) (.leaf 27) (.leaf 13)) (.node (.leaf 24) (.leaf 8) (.leaf 23)) (.node (.leaf 28) (.leaf 7) (.leaf 27))) (.node (.node (.leaf 13) (.leaf 9) (.leaf 10)) (.node (.leaf 17) (.leaf 6) (.leaf 21)) (.node (.leaf 20) (.leaf 10) (.leaf 19))) (.node (.node (.leaf 15) (.leaf 8) (.leaf 13)) (.node (.leaf 19) (.leaf 6) (.leaf 20)) (.node (.leaf 26) (.leaf 10) (.leaf 26)))))
      (.node
        (.node (.node (.node (.leaf 16) (.leaf 26) (.leaf 18)) (.node (.leaf 16) (.leaf 15) (.leaf 18)) (.node (.leaf 27) (.leaf 6) (.leaf 29))) (.node (.node (.leaf 13) (.leaf 13) (.leaf 12)) (.node (.leaf 19) (.leaf 23) (.leaf 17)) (.node (.leaf 22) (.leaf 11) (.leaf 19))) (.node (.node (.leaf 20) (.leaf 14) (.leaf 19)) (.node (.leaf 17) (.leaf 14) (.leaf 18)) (.node (.leaf 20) (.leaf 5) (.leaf 27))))
        (.node (.node (.node (.leaf 17) (.leaf 15) (.leaf 15)) (.node (.leaf 13) (.leaf 19) (.leaf 16)) (.node (.leaf 28) (.leaf 6) (.leaf 30))) (.node (.node (.leaf 19) (.leaf 12) (.leaf 9)) (.node (.leaf 19) (.leaf 9) (.leaf 22)) (.node (.leaf 16) (.leaf 10) (.leaf 21))) (.node (.node (.leaf 23) (.leaf 12) (.leaf 19)) (.node (.leaf 17) (.leaf 5) (.leaf 33)) (.node (.leaf 20) (.leaf 3) (.leaf 28))))
        (.node (.node (.node (.leaf 21) (.leaf 19) (.leaf 14)) (.node (.leaf 13) (.leaf 10) (.leaf 18)) (.node (.leaf 26) (.leaf 3) (.leaf 32))) (.node (.node (.leaf 21) (.leaf 15) (.leaf 11)) (.node (.leaf 12) (.leaf 14) (.leaf 23)) (.node (.leaf 19) (.leaf 7) (.leaf 19))) (.node (.node (.leaf 21) (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 15) (.leaf 27)) (.node (.leaf 21) (.leaf 4) (.leaf 35))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 22) (.leaf 12) (.leaf 27)) (.node (.leaf 19) (.leaf 9) (.leaf 18)) (.node (.leaf 23) (.leaf 7) (.leaf 27))) (.node (.node (.leaf 23) (.leaf 5) (.leaf 11)) (.node (.leaf 18) (.leaf 9) (.leaf 17)) (.node (.leaf 17) (.leaf 5) (.leaf 15))) (.node (.node (.leaf 22) (.leaf 16) (.leaf 18)) (.node (.leaf 18) (.leaf 5) (.leaf 26)) (.node (.leaf 14) (.leaf 9) (.leaf 22))))
        (.node (.node (.node (.leaf 19) (.leaf 11) (.leaf 29)) (.node (.leaf 19) (.leaf 23) (.leaf 22)) (.node (.leaf 20) (.leaf 14) (.leaf 26))) (.node (.node (.leaf 15) (.leaf 16) (.leaf 10)) (.node (.leaf 16) (.leaf 11) (.leaf 16)) (.node (.leaf 14) (.leaf 18) (.leaf 18))) (.node (.node (.leaf 25) (.leaf 11) (.leaf 15)) (.node (.leaf 15) (.leaf 10) (.leaf 24)) (.node (.leaf 23) (.leaf 9) (.leaf 31))))
        (.node (.node (.node (.leaf 23) (.leaf 21) (.leaf 18)) (.node (.leaf 14) (.leaf 12) (.leaf 27)) (.node (.leaf 36) (.leaf 6) (.leaf 30))) (.node (.node (.leaf 14) (.leaf 11) (.leaf 18)) (.node (.leaf 14) (.leaf 8) (.leaf 34)) (.node (.leaf 22) (.leaf 7) (.leaf 26))) (.node (.node (.leaf 19) (.leaf 23) (.leaf 13)) (.node (.leaf 13) (.leaf 11) (.leaf 23)) (.node (.leaf 20) (.leaf 15) (.leaf 29)))))
      (.node
        (.node (.node (.node (.leaf 15) (.leaf 18) (.leaf 23)) (.node (.leaf 18) (.leaf 10) (.leaf 23)) (.node (.leaf 30) (.leaf 7) (.leaf 31))) (.node (.node (.leaf 14) (.leaf 9) (.leaf 15)) (.node (.leaf 28) (.leaf 19) (.leaf 22)) (.node (.leaf 19) (.leaf 10) (.leaf 16))) (.node (.node (.leaf 23) (.leaf 24) (.leaf 11)) (.node (.leaf 23) (.leaf 6) (.leaf 27)) (.node (.leaf 23) (.leaf 5) (.leaf 21))))
        (.node (.node (.node (.leaf 14) (.leaf 15) (.leaf 18)) (.node (.leaf 13) (.leaf 15) (.leaf 18)) (.node (.leaf 22) (.leaf 6) (.leaf 25))) (.node (.node (.leaf 15) (.leaf 19) (.leaf 10)) (.node (.leaf 20) (.leaf 6) (.leaf 22)) (.node (.leaf 27) (.leaf 11) (.leaf 21))) (.node (.node (.leaf 26) (.leaf 16) (.leaf 19)) (.node (.leaf 18) (.leaf 5) (.leaf 27)) (.node (.leaf 19) (.leaf 3) (.leaf 24))))
        (.node (.node (.node (.leaf 26) (.leaf 19) (.leaf 15)) (.node (.leaf 18) (.leaf 11) (.leaf 31)) (.node (.leaf 25) (.leaf 12) (.leaf 23))) (.node (.node (.leaf 19) (.leaf 7) (.leaf 14)) (.node (.leaf 19) (.leaf 7) (.leaf 29)) (.node (.leaf 23) (.leaf 10) (.leaf 15))) (.node (.node (.leaf 23) (.leaf 11) (.leaf 19)) (.node (.leaf 15) (.leaf 5) (.leaf 23)) (.node (.leaf 28) (.leaf 11) (.leaf 25)))))
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 19) (.leaf 16)) (.node (.leaf 12) (.leaf 12) (.leaf 22)) (.node (.leaf 21) (.leaf 5) (.leaf 21))) (.node (.node (.leaf 19) (.leaf 8) (.leaf 11)) (.node (.leaf 25) (.leaf 13) (.leaf 23)) (.node (.leaf 24) (.leaf 4) (.leaf 16))) (.node (.node (.leaf 31) (.leaf 13) (.leaf 13)) (.node (.leaf 17) (.leaf 15) (.leaf 23)) (.node (.leaf 18) (.leaf 10) (.leaf 21))))
        (.node (.node (.node (.leaf 21) (.leaf 12) (.leaf 16)) (.node (.leaf 19) (.leaf 17) (.leaf 18)) (.node (.leaf 23) (.leaf 6) (.leaf 36))) (.node (.node (.leaf 15) (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 7) (.leaf 26)) (.node (.leaf 23) (.leaf 20) (.leaf 18))) (.node (.node (.leaf 27) (.leaf 15) (.leaf 15)) (.node (.leaf 11) (.leaf 7) (.leaf 32)) (.node (.leaf 27) (.leaf 10) (.leaf 29))))
        (.node (.node (.node (.leaf 22) (.leaf 17) (.leaf 22)) (.node (.leaf 21) (.leaf 15) (.leaf 19)) (.node (.leaf 34) (.leaf 4) (.leaf 26))) (.node (.node (.leaf 18) (.leaf 16) (.leaf 10)) (.node (.leaf 15) (.leaf 13) (.leaf 25)) (.node (.leaf 28) (.leaf 7) (.leaf 16))) (.node (.node (.leaf 29) (.leaf 19) (.leaf 10)) (.node (.leaf 15) (.leaf 10) (.leaf 30)) (.node (.leaf 26) (.leaf 7) (.leaf 36))))))
def tropV9_3 : TriTree :=
  .node
    (.node
      (.node
        (.node (.node (.node (.leaf 16) (.leaf 16) (.leaf 19)) (.node (.leaf 14) (.leaf 11) (.leaf 19)) (.node (.leaf 24) (.leaf 7) (.leaf 20))) (.node (.node (.leaf 15) (.leaf 11) (.leaf 11)) (.node (.leaf 16) (.leaf 9) (.leaf 22)) (.node (.leaf 18) (.leaf 7) (.leaf 14))) (.node (.node (.leaf 19) (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 11) (.leaf 22)) (.node (.leaf 18) (.leaf 13) (.leaf 17))))
        (.node (.node (.node (.leaf 12) (.leaf 14) (.leaf 19)) (.node (.leaf 15) (.leaf 22) (.leaf 17)) (.node (.leaf 26) (.leaf 11) (.leaf 27))) (.node (.node (.leaf 10) (.leaf 8) (.leaf 16)) (.node (.leaf 22) (.leaf 19) (.leaf 18)) (.node (.leaf 19) (.leaf 14) (.leaf 21))) (.node (.node (.leaf 32) (.leaf 7) (.leaf 19)) (.node (.leaf 11) (.leaf 7) (.leaf 24)) (.node (.leaf 31) (.leaf 3) (.leaf 31))))
        (.node (.node (.node (.leaf 17) (.leaf 28) (.leaf 14)) (.node (.leaf 14) (.leaf 11) (.leaf 18)) (.node (.leaf 35) (.leaf 6) (.leaf 21))) (.node (.node (.leaf 15) (.leaf 13) (.leaf 20)) (.node (.leaf 15) (.leaf 6) (.leaf 34)) (.node (.leaf 19) (.leaf 7) (.leaf 22))) (.node (.node (.leaf 19) (.leaf 13) (.leaf 11)) (.node (.leaf 18) (.leaf 4) (.leaf 31)) (.node (.leaf 22) (.leaf 9) (.leaf 33)))))
      (.node
        (.node (.node (.node (.leaf 15) (.leaf 20) (.leaf 26)) (.node (.leaf 14) (.leaf 12) (.leaf 16)) (.node (.leaf 27) (.leaf 13) (.leaf 21))) (.node (.node (.leaf 19) (.leaf 18) (.leaf 9)) (.node (.leaf 19) (.leaf 9) (.leaf 19)) (.node (.leaf 15) (.leaf 6) (.leaf 21))) (.node (.node (.leaf 17) (.leaf 18) (.leaf 12)) (.node (.leaf 21) (.leaf 6) (.leaf 20)) (.node (.leaf 27) (.leaf 15) (.leaf 30))))
        (.node (.node (.node (.leaf 14) (.leaf 19) (.leaf 20)) (.node (.leaf 13) (.leaf 12) (.leaf 26)) (.node (.leaf 22) (.leaf 6) (.leaf 31))) (.node (.node (.leaf 19) (.leaf 15) (.leaf 15)) (.node (.leaf 20) (.leaf 10) (.leaf 19)) (.node (.leaf 18) (.leaf 10) (.leaf 26))) (.node (.node (.leaf 30) (.leaf 9) (.leaf 16)) (.node (.leaf 12) (.leaf 6) (.leaf 30)) (.node (.leaf 19) (.leaf 10) (.leaf 28))))
        (.node (.node (.node (.leaf 22) (.leaf 24) (.leaf 16)) (.node (.leaf 19) (.leaf 10) (.leaf 21)) (.node (.leaf 25) (.leaf 7) (.leaf 20))) (.node (.node (.leaf 12) (.leaf 10) (.leaf 15)) (.node (.leaf 15) (.leaf 7) (.leaf 22)) (.node (.leaf 16) (.leaf 20) (.leaf 19))) (.node (.node (.leaf 22) (.leaf 8) (.leaf 12)) (.node (.leaf 18) (.leaf 7) (.leaf 30)) (.node (.leaf 28) (.leaf 10) (.leaf 26)))))
      (.node
        (.node (.node (.node (.leaf 27) (.leaf 15) (.leaf 25)) (.node (.leaf 13) (.leaf 23) (.leaf 19)) (.node (.leaf 31) (.leaf 7) (.leaf 25))) (.node (.node (.leaf 15) (.leaf 8) (.leaf 9)) (.node (.leaf 22) (.leaf 13) (.leaf 19)) (.node (.leaf 19) (.leaf 7) (.leaf 14))) (.node (.node (.leaf 23) (.leaf 21) (.leaf 16)) (.node (.leaf 15) (.leaf 10) (.leaf 22)) (.node (.leaf 15) (.leaf 7) (.leaf 29))))
        (.node (.node (.node (.leaf 23) (.leaf 15) (.leaf 11)) (.node (.leaf 14) (.leaf 20) (.leaf 19)) (.node (.leaf 23) (.leaf 7) (.leaf 36))) (.node (.node (.leaf 15) (.leaf 11) (.leaf 10)) (.node (.leaf 19) (.leaf 7) (.leaf 30)) (.node (.leaf 22) (.leaf 11) (.leaf 22))) (.node (.node (.leaf 23) (.leaf 14) (.leaf 14)) (.node (.leaf 11) (.leaf 11) (.leaf 27)) (.node (.leaf 21) (.leaf 8) (.leaf 27))))
        (.node (.node (.node (.leaf 24) (.leaf 16) (.leaf 15)) (.node (.leaf 18) (.leaf 9) (.leaf 23)) (.node (.leaf 36) (.leaf 3) (.leaf 29))) (.node (.node (.leaf 15) (.leaf 8) (.leaf 17)) (.node (.leaf 21) (.leaf 13) (.leaf 22)) (.node (.leaf 23) (.leaf 12) (.leaf 16))) (.node (.node (.leaf 19) (.leaf 11) (.leaf 11)) (.node (.leaf 15) (.leaf 6) (.leaf 35)) (.node (.leaf 27) (.leaf 11) (.leaf 30))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 22) (.leaf 18)) (.node (.leaf 14) (.leaf 15) (.leaf 16)) (.node (.leaf 21) (.leaf 8) (.leaf 26))) (.node (.node (.leaf 19) (.leaf 11) (.leaf 11)) (.node (.leaf 18) (.leaf 14) (.leaf 17)) (.node (.leaf 21) (.leaf 7) (.leaf 19))) (.node (.node (.leaf 17) (.leaf 14) (.leaf 19)) (.node (.leaf 18) (.leaf 6) (.leaf 23)) (.node (.leaf 17) (.leaf 10) (.leaf 18))))
        (.node (.node (.node (.leaf 14) (.leaf 15) (.leaf 23)) (.node (.leaf 13) (.leaf 13) (.leaf 18)) (.node (.leaf 22) (.leaf 19) (.leaf 27))) (.node (.node (.leaf 10) (.leaf 18) (.leaf 10)) (.node (.leaf 15) (.leaf 10) (.leaf 21)) (.node (.leaf 14) (.leaf 14) (.leaf 20))) (.node (.node (.leaf 26) (.leaf 9) (.leaf 27)) (.node (.leaf 8) (.leaf 14) (.leaf 26)) (.node (.leaf 21) (.leaf 6) (.leaf 34))))
        (.node (.node (.node (.leaf 17) (.leaf 19) (.leaf 16)) (.node (.leaf 13) (.leaf 9) (.leaf 26)) (.node (.leaf 28) (.leaf 14) (.leaf 26))) (.node (.node (.leaf 12) (.leaf 8) (.leaf 15)) (.node (.leaf 12) (.leaf 8) (.leaf 25)) (.node (.leaf 17) (.leaf 10) (.leaf 18))) (.node (.node (.leaf 20) (.leaf 13) (.leaf 14)) (.node (.leaf 17) (.leaf 7) (.leaf 25)) (.node (.leaf 21) (.leaf 5) (.leaf 31)))))
      (.node
        (.node (.node (.node (.leaf 21) (.leaf 20) (.leaf 22)) (.node (.leaf 19) (.leaf 14) (.leaf 19)) (.node (.leaf 28) (.leaf 7) (.leaf 22))) (.node (.node (.leaf 16) (.leaf 12) (.leaf 10)) (.node (.leaf 23) (.leaf 13) (.leaf 17)) (.node (.leaf 16) (.leaf 17) (.leaf 19))) (.node (.node (.leaf 20) (.leaf 19) (.leaf 15)) (.node (.leaf 21) (.leaf 7) (.leaf 31)) (.node (.leaf 19) (.leaf 10) (.leaf 22))))
        (.node (.node (.node (.leaf 19) (.leaf 15) (.leaf 18)) (.node (.leaf 21) (.leaf 17) (.leaf 19)) (.node (.leaf 24) (.leaf 10) (.leaf 33))) (.node (.node (.leaf 10) (.leaf 16) (.leaf 12)) (.node (.leaf 21) (.leaf 11) (.leaf 19)) (.node (.leaf 26) (.leaf 11) (.leaf 27))) (.node (.node (.leaf 21) (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 6) (.leaf 27)) (.node (.leaf 23) (.leaf 1) (.leaf 27))))
        (.node (.node (.node (.leaf 17) (.leaf 22) (.leaf 11)) (.node (.leaf 23) (.leaf 11) (.leaf 22)) (.node (.leaf 28) (.leaf 8) (.leaf 22))) (.node (.node (.leaf 14) (.leaf 11) (.leaf 10)) (.node (.leaf 14) (.leaf 6) (.leaf 26)) (.node (.leaf 20) (.leaf 11) (.leaf 26))) (.node (.node (.leaf 14) (.leaf 14) (.leaf 20)) (.node (.leaf 19) (.leaf 7) (.leaf 23)) (.node (.leaf 26) (.leaf 15) (.leaf 24)))))
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 19) (.leaf 19)) (.node (.leaf 15) (.leaf 22) (.leaf 19)) (.node (.leaf 24) (.leaf 3) (.leaf 27))) (.node (.node (.leaf 14) (.leaf 10) (.leaf 17)) (.node (.leaf 25) (.leaf 20) (.leaf 18)) (.node (.leaf 19) (.leaf 6) (.leaf 15))) (.node (.node (.leaf 23) (.leaf 18) (.leaf 15)) (.node (.leaf 23) (.leaf 10) (.leaf 20)) (.node (.leaf 23) (.leaf 11) (.leaf 22))))
        (.node (.node (.node (.leaf 15) (.leaf 21) (.leaf 18)) (.node (.leaf 14) (.leaf 17) (.leaf 16)) (.node (.leaf 27) (.leaf 6) (.leaf 34))) (.node (.node (.leaf 18) (.leaf 13) (.leaf 11)) (.node (.leaf 19) (.leaf 14) (.leaf 21)) (.node (.leaf 14) (.leaf 15) (.leaf 19))) (.node (.node (.leaf 20) (.leaf 14) (.leaf 19)) (.node (.leaf 14) (.leaf 10) (.leaf 32)) (.node (.leaf 26) (.leaf 4) (.leaf 30))))
        (.node (.node (.node (.leaf 30) (.leaf 18) (.leaf 15)) (.node (.leaf 14) (.leaf 10) (.leaf 16)) (.node (.leaf 25) (.leaf 4) (.leaf 30))) (.node (.node (.leaf 19) (.leaf 18) (.leaf 10)) (.node (.leaf 13) (.leaf 7) (.leaf 22)) (.node (.leaf 23) (.leaf 14) (.leaf 19))) (.node (.node (.leaf 23) (.leaf 13) (.leaf 10)) (.node (.leaf 14) (.leaf 17) (.leaf 28)) (.node (.leaf 21) (.leaf 2) (.leaf 36))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 15) (.leaf 22)) (.node (.leaf 15) (.leaf 10) (.leaf 25)) (.node (.leaf 20) (.leaf 14) (.leaf 22))) (.node (.node (.leaf 27) (.leaf 7) (.leaf 15)) (.node (.leaf 18) (.leaf 10) (.leaf 23)) (.node (.leaf 18) (.leaf 10) (.leaf 13))) (.node (.node (.leaf 19) (.leaf 13) (.leaf 15)) (.node (.leaf 12) (.leaf 7) (.leaf 19)) (.node (.leaf 17) (.leaf 11) (.leaf 19))))
        (.node (.node (.node (.leaf 19) (.leaf 12) (.leaf 27)) (.node (.leaf 19) (.leaf 17) (.leaf 20)) (.node (.leaf 17) (.leaf 9) (.leaf 29))) (.node (.node (.leaf 14) (.leaf 13) (.leaf 11)) (.node (.leaf 15) (.leaf 13) (.leaf 18)) (.node (.leaf 16) (.leaf 20) (.leaf 21))) (.node (.node (.leaf 28) (.leaf 8) (.leaf 18)) (.node (.leaf 18) (.leaf 11) (.leaf 30)) (.node (.leaf 22) (.leaf 3) (.leaf 34))))
        (.node (.node (.node (.leaf 21) (.leaf 23) (.leaf 25)) (.node (.leaf 19) (.leaf 17) (.leaf 22)) (.node (.leaf 32) (.leaf 7) (.leaf 28))) (.node (.node (.leaf 15) (.leaf 9) (.leaf 11)) (.node (.leaf 14) (.leaf 7) (.leaf 27)) (.node (.leaf 18) (.leaf 9) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 21) (.leaf 17)) (.node (.leaf 15) (.leaf 6) (.leaf 23)) (.node (.leaf 23) (.leaf 11) (.leaf 31)))))
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 21) (.leaf 28)) (.node (.leaf 15) (.leaf 12) (.leaf 27)) (.node (.leaf 27) (.leaf 8) (.leaf 26))) (.node (.node (.leaf 14) (.leaf 11) (.leaf 11)) (.node (.leaf 27) (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 11) (.leaf 15))) (.node (.node (.leaf 27) (.leaf 23) (.leaf 11)) (.node (.leaf 22) (.leaf 7) (.leaf 23)) (.node (.leaf 17) (.leaf 6) (.leaf 24))))
        (.node (.node (.node (.leaf 15) (.leaf 14) (.leaf 13)) (.node (.leaf 18) (.leaf 18) (.leaf 23)) (.node (.leaf 26) (.leaf 11) (.leaf 24))) (.node (.node (.leaf 22) (.leaf 19) (.leaf 15)) (.node (.leaf 28) (.leaf 12) (.leaf 21)) (.node (.leaf 22) (.leaf 12) (.leaf 21))) (.node (.node (.leaf 26) (.leaf 7) (.leaf 18)) (.node (.leaf 12) (.leaf 3) (.leaf 31)) (.node (.leaf 16) (.leaf 2) (.leaf 30))))
        (.node (.node (.node (.leaf 18) (.leaf 20) (.leaf 18)) (.node (.leaf 15) (.leaf 15) (.leaf 24)) (.node (.leaf 22) (.leaf 8) (.leaf 22))) (.node (.node (.leaf 15) (.leaf 10) (.leaf 11)) (.node (.leaf 18) (.leaf 14) (.leaf 25)) (.node (.leaf 27) (.leaf 15) (.leaf 19))) (.node (.node (.leaf 18) (.leaf 10) (.leaf 19)) (.node (.leaf 18) (.leaf 10) (.leaf 23)) (.node (.leaf 34) (.leaf 8) (.leaf 28)))))
      (.node
        (.node (.node (.node (.leaf 26) (.leaf 19) (.leaf 19)) (.node (.leaf 10) (.leaf 13) (.leaf 17)) (.node (.leaf 23) (.leaf 10) (.leaf 21))) (.node (.node (.leaf 19) (.leaf 8) (.leaf 11)) (.node (.leaf 23) (.leaf 18) (.leaf 21)) (.node (.leaf 23) (.leaf 5) (.leaf 13))) (.node (.node (.leaf 31) (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 18) (.leaf 21)) (.node (.leaf 22) (.leaf 6) (.leaf 26))))
        (.node (.node (.node (.leaf 16) (.leaf 11) (.leaf 13)) (.node (.leaf 15) (.leaf 23) (.leaf 22)) (.node (.leaf 27) (.leaf 14) (.leaf 36))) (.node (.node (.leaf 14) (.leaf 10) (.leaf 17)) (.node (.leaf 18) (.leaf 14) (.leaf 26)) (.node (.leaf 16) (.leaf 16) (.leaf 18))) (.node (.node (.leaf 22) (.leaf 11) (.leaf 13)) (.node (.leaf 12) (.leaf 11) (.leaf 30)) (.node (.leaf 22) (.leaf 7) (.leaf 35))))
        (.node (.node (.node (.leaf 21) (.leaf 18) (.leaf 16)) (.node (.leaf 19) (.leaf 11) (.leaf 17)) (.node (.leaf 27) (.leaf 2) (.leaf 27))) (.node (.node (.leaf 15) (.leaf 12) (.leaf 12)) (.node (.leaf 15) (.leaf 8) (.leaf 24)) (.node (.leaf 28) (.leaf 7) (.leaf 17))) (.node (.node (.leaf 27) (.leaf 19) (.leaf 15)) (.node (.leaf 14) (.leaf 11) (.leaf 25)) (.node (.leaf 29) (.leaf 3) (.leaf 36))))))
def tropV9_4 : TriTree :=
  .node
    (.node
      (.node
        (.node (.node (.node (.leaf 15) (.leaf 15) (.leaf 17)) (.node (.leaf 19) (.leaf 8) (.leaf 21)) (.node (.leaf 23) (.leaf 7) (.leaf 23))) (.node (.node (.leaf 18) (.leaf 7) (.leaf 10)) (.node (.leaf 16) (.leaf 12) (.leaf 25)) (.node (.leaf 22) (.leaf 9) (.leaf 14))) (.node (.node (.leaf 19) (.leaf 19) (.leaf 17)) (.node (.leaf 15) (.leaf 12) (.leaf 22)) (.node (.leaf 23) (.leaf 14) (.leaf 20))))
        (.node (.node (.node (.leaf 14) (.leaf 14) (.leaf 19)) (.node (.leaf 13) (.leaf 17) (.leaf 20)) (.node (.leaf 23) (.leaf 12) (.leaf 28))) (.node (.node (.leaf 12) (.leaf 11) (.leaf 14)) (.node (.leaf 16) (.leaf 19) (.leaf 22)) (.node (.leaf 18) (.leaf 19) (.leaf 30))) (.node (.node (.leaf 28) (.leaf 14) (.leaf 26)) (.node (.leaf 11) (.leaf 5) (.leaf 24)) (.node (.leaf 26) (.leaf 6) (.leaf 31))))
        (.node (.node (.node (.leaf 18) (.leaf 27) (.leaf 19)) (.node (.leaf 15) (.leaf 11) (.leaf 17)) (.node (.leaf 32) (.leaf 3) (.leaf 21))) (.node (.node (.leaf 21) (.leaf 11) (.leaf 23)) (.node (.leaf 22) (.leaf 12) (.leaf 30)) (.node (.leaf 19) (.leaf 4) (.leaf 20))) (.node (.node (.leaf 19) (.leaf 18) (.leaf 15)) (.node (.leaf 23) (.leaf 3) (.leaf 27)) (.node (.leaf 25) (.leaf 11) (.leaf 34)))))
      (.node
        (.node (.node (.node (.leaf 15) (.leaf 28) (.leaf 24)) (.node (.leaf 14) (.leaf 15) (.leaf 18)) (.node (.leaf 30) (.leaf 10) (.leaf 30))) (.node (.node (.leaf 18) (.leaf 9) (.leaf 11)) (.node (.leaf 19) (.leaf 9) (.leaf 19)) (.node (.leaf 19) (.leaf 4) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 15) (.leaf 15)) (.node (.leaf 24) (.leaf 10) (.leaf 23)) (.node (.leaf 22) (.leaf 18) (.leaf 27))))
        (.node (.node (.node (.leaf 14) (.leaf 18) (.leaf 23)) (.node (.leaf 15) (.leaf 14) (.leaf 18)) (.node (.leaf 21) (.leaf 10) (.leaf 26))) (.node (.node (.leaf 19) (.leaf 18) (.leaf 18)) (.node (.leaf 19) (.leaf 15) (.leaf 20)) (.node (.leaf 17) (.leaf 14) (.leaf 28))) (.node (.node (.leaf 27) (.leaf 8) (.leaf 14)) (.node (.leaf 16) (.leaf 7) (.leaf 31)) (.node (.leaf 18) (.leaf 6) (.leaf 34))))
        (.node (.node (.node (.leaf 21) (.leaf 23) (.leaf 14)) (.node (.leaf 19) (.leaf 10) (.leaf 30)) (.node (.leaf 24) (.leaf 7) (.leaf 23))) (.node (.node (.leaf 13) (.leaf 15) (.leaf 18)) (.node (.leaf 14) (.leaf 3) (.leaf 26)) (.node (.leaf 18) (.leaf 16) (.leaf 15))) (.node (.node (.leaf 17) (.leaf 11) (.leaf 10)) (.node (.leaf 20) (.leaf 9) (.leaf 27)) (.node (.leaf 34) (.leaf 5) (.leaf 25)))))
      (.node
        (.node (.node (.node (.leaf 22) (.leaf 18) (.leaf 18)) (.node (.leaf 11) (.leaf 16) (.leaf 18)) (.node (.leaf 31) (.leaf 9) (.leaf 23))) (.node (.node (.leaf 13) (.leaf 10) (.leaf 11)) (.node (.leaf 26) (.leaf 14) (.leaf 18)) (.node (.leaf 16) (.leaf 9) (.leaf 15))) (.node (.node (.leaf 21) (.leaf 19) (.leaf 11)) (.node (.leaf 13) (.leaf 11) (.leaf 29)) (.node (.leaf 19) (.leaf 6) (.leaf 24))))
        (.node (.node (.node (.leaf 21) (.leaf 15) (.leaf 15)) (.node (.leaf 12) (.leaf 21) (.leaf 19)) (.node (.leaf 20) (.leaf 3) (.leaf 31))) (.node (.node (.leaf 16) (.leaf 8) (.leaf 11)) (.node (.leaf 20) (.leaf 7) (.leaf 27)) (.node (.leaf 26) (.leaf 8) (.leaf 16))) (.node (.node (.leaf 20) (.leaf 19) (.leaf 14)) (.node (.leaf 15) (.leaf 6) (.leaf 30)) (.node (.leaf 19) (.leaf 11) (.leaf 28))))
        (.node (.node (.node (.leaf 26) (.leaf 16) (.leaf 11)) (.node (.leaf 16) (.leaf 11) (.leaf 21)) (.node (.leaf 30) (.leaf 3) (.leaf 34))) (.node (.node (.leaf 14) (.leaf 11) (.leaf 14)) (.node (.leaf 16) (.leaf 10) (.leaf 26)) (.node (.leaf 21) (.leaf 13) (.leaf 22))) (.node (.node (.leaf 19) (.leaf 12) (.leaf 11)) (.node (.leaf 19) (.leaf 4) (.leaf 32)) (.node (.leaf 22) (.leaf 8) (.leaf 30))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 16) (.leaf 23)) (.node (.leaf 10) (.leaf 18) (.leaf 17)) (.node (.leaf 30) (.leaf 6) (.leaf 24))) (.node (.node (.leaf 26) (.leaf 10) (.leaf 9)) (.node (.leaf 25) (.leaf 10) (.leaf 22)) (.node (.leaf 19) (.leaf 4) (.leaf 15))) (.node (.node (.leaf 23) (.leaf 15) (.leaf 18)) (.node (.leaf 14) (.leaf 14) (.leaf 27)) (.node (.leaf 19) (.leaf 10) (.leaf 20))))
        (.node (.node (.node (.leaf 14) (.leaf 20) (.leaf 17)) (.node (.leaf 16) (.leaf 15) (.leaf 20)) (.node (.leaf 22) (.leaf 19) (.leaf 26))) (.node (.node (.leaf 15) (.leaf 10) (.leaf 12)) (.node (.leaf 11) (.leaf 9) (.leaf 22)) (.node (.leaf 19) (.leaf 15) (.leaf 19))) (.node (.node (.leaf 26) (.leaf 10) (.leaf 22)) (.node (.leaf 8) (.leaf 8) (.leaf 26)) (.node (.leaf 30) (.leaf 13) (.leaf 36))))
        (.node (.node (.node (.leaf 22) (.leaf 19) (.leaf 15)) (.node (.leaf 14) (.leaf 11) (.leaf 18)) (.node (.leaf 26) (.leaf 10) (.leaf 29))) (.node (.node (.leaf 13) (.leaf 11) (.leaf 22)) (.node (.leaf 15) (.leaf 9) (.leaf 27)) (.node (.leaf 23) (.leaf 5) (.leaf 20))) (.node (.node (.leaf 23) (.leaf 15) (.leaf 11)) (.node (.leaf 17) (.leaf 9) (.leaf 30)) (.node (.leaf 22) (.leaf 7) (.leaf 34)))))
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 19) (.leaf 22)) (.node (.leaf 18) (.leaf 15) (.leaf 26)) (.node (.leaf 35) (.leaf 7) (.leaf 21))) (.node (.node (.leaf 14) (.leaf 16) (.leaf 9)) (.node (.leaf 18) (.leaf 14) (.leaf 23)) (.node (.leaf 16) (.leaf 8) (.leaf 15))) (.node (.node (.leaf 26) (.leaf 19) (.leaf 14)) (.node (.leaf 18) (.leaf 9) (.leaf 31)) (.node (.leaf 17) (.leaf 11) (.leaf 20))))
        (.node (.node (.node (.leaf 19) (.leaf 14) (.leaf 22)) (.node (.leaf 19) (.leaf 14) (.leaf 19)) (.node (.leaf 23) (.leaf 15) (.leaf 35))) (.node (.node (.leaf 15) (.leaf 20) (.leaf 11)) (.node (.leaf 23) (.leaf 9) (.leaf 21)) (.node (.leaf 18) (.leaf 11) (.leaf 22))) (.node (.node (.leaf 21) (.leaf 10) (.leaf 16)) (.node (.leaf 10) (.leaf 4) (.leaf 25)) (.node (.leaf 21) (.leaf 6) (.leaf 25))))
        (.node (.node (.node (.leaf 20) (.leaf 26) (.leaf 13)) (.node (.leaf 27) (.leaf 8) (.leaf 21)) (.node (.leaf 26) (.leaf 5) (.leaf 25))) (.node (.node (.leaf 14) (.leaf 9) (.leaf 11)) (.node (.leaf 16) (.leaf 4) (.leaf 24)) (.node (.leaf 26) (.leaf 8) (.leaf 20))) (.node (.node (.leaf 17) (.leaf 12) (.leaf 20)) (.node (.leaf 15) (.leaf 4) (.leaf 23)) (.node (.leaf 25) (.leaf 11) (.leaf 22)))))
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 20) (.leaf 19)) (.node (.leaf 14) (.leaf 17) (.leaf 18)) (.node (.leaf 23) (.leaf 4) (.leaf 22))) (.node (.node (.leaf 14) (.leaf 15) (.leaf 14)) (.node (.leaf 22) (.leaf 19) (.leaf 15)) (.node (.leaf 19) (.leaf 11) (.leaf 21))) (.node (.node (.leaf 22) (.leaf 16) (.leaf 22)) (.node (.leaf 21) (.leaf 15) (.leaf 21)) (.node (.leaf 17) (.leaf 8) (.leaf 26))))
        (.node (.node (.node (.leaf 18) (.leaf 16) (.leaf 12)) (.node (.leaf 15) (.leaf 21) (.leaf 16)) (.node (.leaf 28) (.leaf 5) (.leaf 29))) (.node (.node (.leaf 22) (.leaf 10) (.leaf 8)) (.node (.leaf 18) (.leaf 9) (.leaf 22)) (.node (.leaf 19) (.leaf 18) (.leaf 18))) (.node (.node (.leaf 23) (.leaf 9) (.leaf 15)) (.node (.leaf 14) (.leaf 4) (.leaf 36)) (.node (.leaf 19) (.leaf 2) (.leaf 26))))
        (.node (.node (.node (.leaf 27) (.leaf 20) (.leaf 18)) (.node (.leaf 14) (.leaf 9) (.leaf 18)) (.node (.leaf 27) (.leaf 10) (.leaf 36))) (.node (.node (.leaf 18) (.leaf 10) (.leaf 14)) (.node (.leaf 11) (.leaf 7) (.leaf 21)) (.node (.leaf 22) (.leaf 8) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 14) (.leaf 12)) (.node (.leaf 9) (.leaf 8) (.leaf 26)) (.node (.leaf 26) (.leaf 3) (.leaf 36))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 26) (.leaf 11) (.leaf 25)) (.node (.leaf 22) (.leaf 11) (.leaf 18)) (.node (.leaf 23) (.leaf 6) (.leaf 21))) (.node (.node (.leaf 22) (.leaf 8) (.leaf 18)) (.node (.leaf 19) (.leaf 15) (.leaf 22)) (.node (.leaf 16) (.leaf 6) (.leaf 14))) (.node (.node (.leaf 16) (.leaf 14) (.leaf 14)) (.node (.leaf 17) (.leaf 7) (.leaf 20)) (.node (.leaf 18) (.leaf 15) (.leaf 26))))
        (.node (.node (.node (.leaf 16) (.leaf 13) (.leaf 22)) (.node (.leaf 15) (.leaf 23) (.leaf 26)) (.node (.leaf 20) (.leaf 9) (.leaf 25))) (.node (.node (.leaf 12) (.leaf 17) (.leaf 15)) (.node (.leaf 18) (.leaf 14) (.leaf 17)) (.node (.leaf 16) (.leaf 16) (.leaf 23))) (.node (.node (.leaf 34) (.leaf 11) (.leaf 17)) (.node (.leaf 11) (.leaf 5) (.leaf 27)) (.node (.leaf 21) (.leaf 7) (.leaf 35))))
        (.node (.node (.node (.leaf 19) (.leaf 18) (.leaf 18)) (.node (.leaf 19) (.leaf 14) (.leaf 21)) (.node (.leaf 29) (.leaf 9) (.leaf 23))) (.node (.node (.leaf 15) (.leaf 11) (.leaf 13)) (.node (.leaf 15) (.leaf 7) (.leaf 31)) (.node (.leaf 16) (.leaf 11) (.leaf 21))) (.node (.node (.leaf 22) (.leaf 19) (.leaf 14)) (.node (.leaf 13) (.leaf 11) (.leaf 21)) (.node (.leaf 22) (.leaf 12) (.leaf 31)))))
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 23) (.leaf 29)) (.node (.leaf 14) (.leaf 14) (.leaf 22)) (.node (.leaf 28) (.leaf 6) (.leaf 26))) (.node (.node (.leaf 16) (.leaf 10) (.leaf 12)) (.node (.leaf 22) (.leaf 15) (.leaf 16)) (.node (.leaf 25) (.leaf 5) (.leaf 17))) (.node (.node (.leaf 22) (.leaf 27) (.leaf 12)) (.node (.leaf 19) (.leaf 4) (.leaf 21)) (.node (.leaf 23) (.leaf 4) (.leaf 21))))
        (.node (.node (.node (.leaf 13) (.leaf 16) (.leaf 13)) (.node (.leaf 15) (.leaf 12) (.leaf 21)) (.node (.leaf 19) (.leaf 9) (.leaf 30))) (.node (.node (.leaf 16) (.leaf 15) (.leaf 11)) (.node (.leaf 27) (.leaf 9) (.leaf 30)) (.node (.leaf 20) (.leaf 13) (.leaf 26))) (.node (.node (.leaf 29) (.leaf 14) (.leaf 26)) (.node (.leaf 13) (.leaf 6) (.leaf 31)) (.node (.leaf 18) (.leaf 2) (.leaf 27))))
        (.node (.node (.node (.leaf 21) (.leaf 22) (.leaf 13)) (.node (.leaf 18) (.leaf 18) (.leaf 26)) (.node (.leaf 28) (.leaf 15) (.leaf 24))) (.node (.node (.leaf 22) (.leaf 10) (.leaf 15)) (.node (.leaf 25) (.leaf 6) (.leaf 28)) (.node (.leaf 22) (.leaf 18) (.leaf 20))) (.node (.node (.leaf 23) (.leaf 15) (.leaf 20)) (.node (.leaf 14) (.leaf 7) (.leaf 20)) (.node (.leaf 27) (.leaf 6) (.leaf 34)))))
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 17) (.leaf 18)) (.node (.leaf 12) (.leaf 15) (.leaf 16)) (.node (.leaf 22) (.leaf 10) (.leaf 22))) (.node (.node (.leaf 15) (.leaf 10) (.leaf 12)) (.node (.leaf 28) (.leaf 15) (.leaf 20)) (.node (.leaf 27) (.leaf 6) (.leaf 15))) (.node (.node (.leaf 26) (.leaf 14) (.leaf 12)) (.node (.leaf 18) (.leaf 16) (.leaf 25)) (.node (.leaf 18) (.leaf 13) (.leaf 24))))
        (.node (.node (.node (.leaf 15) (.leaf 11) (.leaf 17)) (.node (.leaf 21) (.leaf 22) (.leaf 16)) (.node (.leaf 23) (.leaf 6) (.leaf 32))) (.node (.node (.leaf 19) (.leaf 9) (.leaf 13)) (.node (.leaf 13) (.leaf 8) (.leaf 29)) (.node (.leaf 23) (.leaf 13) (.leaf 20))) (.node (.node (.leaf 25) (.leaf 13) (.leaf 12)) (.node (.leaf 15) (.leaf 11) (.leaf 36)) (.node (.leaf 21) (.leaf 7) (.leaf 32))))
        (.node (.node (.node (.leaf 21) (.leaf 19) (.leaf 13)) (.node (.leaf 18) (.leaf 12) (.leaf 22)) (.node (.leaf 31) (.leaf 1) (.leaf 25))) (.node (.node (.leaf 14) (.leaf 17) (.leaf 15)) (.node (.leaf 18) (.leaf 7) (.leaf 23)) (.node (.leaf 24) (.leaf 8) (.leaf 15))) (.node (.node (.leaf 22) (.leaf 15) (.leaf 11)) (.node (.leaf 13) (.leaf 5) (.leaf 29)) (.node (.leaf 25) (.leaf 4) (.leaf 33))))))
def tropV9_5 : TriTree :=
  .node
    (.node
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 18) (.leaf 22)) (.node (.leaf 19) (.leaf 7) (.leaf 19)) (.node (.leaf 23) (.leaf 8) (.leaf 20))) (.node (.node (.leaf 17) (.leaf 11) (.leaf 12)) (.node (.leaf 19) (.leaf 10) (.leaf 24)) (.node (.leaf 17) (.leaf 11) (.leaf 16))) (.node (.node (.leaf 18) (.leaf 19) (.leaf 16)) (.node (.leaf 13) (.leaf 13) (.leaf 26)) (.node (.leaf 21) (.leaf 12) (.leaf 19))))
        (.node (.node (.node (.leaf 13) (.leaf 15) (.leaf 17)) (.node (.leaf 14) (.leaf 14) (.leaf 21)) (.node (.leaf 21) (.leaf 14) (.leaf 26))) (.node (.node (.leaf 14) (.leaf 10) (.leaf 12)) (.node (.leaf 13) (.leaf 15) (.leaf 16)) (.node (.leaf 22) (.leaf 19) (.leaf 27))) (.node (.node (.leaf 33) (.leaf 10) (.leaf 18)) (.node (.leaf 9) (.leaf 6) (.leaf 27)) (.node (.leaf 26) (.leaf 7) (.leaf 32))))
        (.node (.node (.node (.leaf 18) (.leaf 22) (.leaf 19)) (.node (.leaf 13) (.leaf 12) (.leaf 20)) (.node (.leaf 30) (.leaf 5) (.leaf 26))) (.node (.node (.leaf 16) (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 10) (.leaf 31)) (.node (.leaf 17) (.leaf 4) (.leaf 29))) (.node (.node (.leaf 19) (.leaf 15) (.leaf 17)) (.node (.leaf 21) (.leaf 6) (.leaf 26)) (.node (.leaf 24) (.leaf 14) (.leaf 36)))))
      (.node
        (.node (.node (.node (.leaf 17) (.leaf 27) (.leaf 23)) (.node (.leaf 16) (.leaf 14) (.leaf 18)) (.node (.leaf 25) (.leaf 15) (.leaf 27))) (.node (.node (.leaf 26) (.leaf 11) (.leaf 14)) (.node (.leaf 17) (.leaf 10) (.leaf 17)) (.node (.leaf 19) (.leaf 9) (.leaf 18))) (.node (.node (.leaf 17) (.leaf 18) (.leaf 18)) (.node (.leaf 21) (.leaf 5) (.leaf 22)) (.node (.leaf 25) (.leaf 9) (.leaf 23))))
        (.node (.node (.node (.leaf 14) (.leaf 20) (.leaf 17)) (.node (.leaf 14) (.leaf 15) (.leaf 20)) (.node (.leaf 20) (.leaf 5) (.leaf 28))) (.node (.node (.leaf 15) (.leaf 11) (.leaf 9)) (.node (.leaf 19) (.leaf 14) (.leaf 22)) (.node (.leaf 20) (.leaf 10) (.leaf 24))) (.node (.node (.leaf 22) (.leaf 6) (.leaf 19)) (.node (.leaf 14) (.leaf 7) (.leaf 33)) (.node (.leaf 22) (.leaf 7) (.leaf 27))))
        (.node (.node (.node (.leaf 30) (.leaf 28) (.leaf 17)) (.node (.leaf 26) (.leaf 11) (.leaf 27)) (.node (.leaf 23) (.leaf 10) (.leaf 22))) (.node (.node (.leaf 15) (.leaf 11) (.leaf 18)) (.node (.leaf 19) (.leaf 6) (.leaf 25)) (.node (.leaf 17) (.leaf 12) (.leaf 18))) (.node (.node (.leaf 17) (.leaf 11) (.leaf 11)) (.node (.leaf 23) (.leaf 11) (.leaf 22)) (.node (.leaf 30) (.leaf 7) (.leaf 25)))))
      (.node
        (.node (.node (.node (.leaf 20) (.leaf 13) (.leaf 20)) (.node (.leaf 15) (.leaf 23) (.leaf 26)) (.node (.leaf 27) (.leaf 11) (.leaf 24))) (.node (.node (.leaf 12) (.leaf 15) (.leaf 15)) (.node (.leaf 24) (.leaf 14) (.leaf 15)) (.node (.leaf 18) (.leaf 7) (.leaf 16))) (.node (.node (.leaf 30) (.leaf 18) (.leaf 16)) (.node (.leaf 14) (.leaf 7) (.leaf 27)) (.node (.leaf 19) (.leaf 6) (.leaf 28))))
        (.node (.node (.node (.leaf 19) (.leaf 18) (.leaf 18)) (.node (.leaf 11) (.leaf 24) (.leaf 15)) (.node (.leaf 23) (.leaf 6) (.leaf 31))) (.node (.node (.leaf 15) (.leaf 11) (.leaf 6)) (.node (.leaf 23) (.leaf 7) (.leaf 22)) (.node (.leaf 18) (.leaf 11) (.leaf 16))) (.node (.node (.leaf 22) (.leaf 19) (.leaf 16)) (.node (.leaf 18) (.leaf 11) (.leaf 33)) (.node (.leaf 20) (.leaf 4) (.leaf 26))))
        (.node (.node (.node (.leaf 28) (.leaf 17) (.leaf 15)) (.node (.leaf 14) (.leaf 14) (.leaf 19)) (.node (.leaf 31) (.leaf 5) (.leaf 27))) (.node (.node (.leaf 16) (.leaf 11) (.leaf 14)) (.node (.leaf 14) (.leaf 15) (.leaf 19)) (.node (.leaf 28) (.leaf 11) (.leaf 23))) (.node (.node (.leaf 17) (.leaf 13) (.leaf 12)) (.node (.leaf 19) (.leaf 7) (.leaf 30)) (.node (.leaf 26) (.leaf 7) (.leaf 26))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 16) (.leaf 13) (.leaf 22)) (.node (.leaf 15) (.leaf 9) (.leaf 18)) (.node (.leaf 27) (.leaf 5) (.leaf 22))) (.node (.node (.leaf 18) (.leaf 6) (.leaf 7)) (.node (.leaf 18) (.leaf 9) (.leaf 19)) (.node (.leaf 18) (.leaf 4) (.leaf 22))) (.node (.node (.leaf 21) (.leaf 13) (.leaf 25)) (.node (.leaf 19) (.leaf 8) (.leaf 23)) (.node (.leaf 18) (.leaf 13) (.leaf 19))))
        (.node (.node (.node (.leaf 15) (.leaf 16) (.leaf 23)) (.node (.leaf 14) (.leaf 13) (.leaf 23)) (.node (.leaf 29) (.leaf 15) (.leaf 24))) (.node (.node (.leaf 17) (.leaf 12) (.leaf 14)) (.node (.leaf 15) (.leaf 10) (.leaf 19)) (.node (.leaf 19) (.leaf 17) (.leaf 19))) (.node (.node (.leaf 25) (.leaf 15) (.leaf 20)) (.node (.leaf 14) (.leaf 10) (.leaf 29)) (.node (.leaf 27) (.leaf 6) (.leaf 35))))
        (.node (.node (.node (.leaf 16) (.leaf 17) (.leaf 18)) (.node (.leaf 14) (.leaf 15) (.leaf 21)) (.node (.leaf 28) (.leaf 7) (.leaf 25))) (.node (.node (.leaf 11) (.leaf 10) (.leaf 16)) (.node (.leaf 11) (.leaf 11) (.leaf 25)) (.node (.leaf 21) (.leaf 7) (.leaf 19))) (.node (.node (.leaf 17) (.leaf 14) (.leaf 15)) (.node (.leaf 18) (.leaf 7) (.leaf 27)) (.node (.leaf 26) (.leaf 7) (.leaf 35)))))
      (.node
        (.node (.node (.node (.leaf 22) (.leaf 19) (.leaf 23)) (.node (.leaf 22) (.leaf 19) (.leaf 18)) (.node (.leaf 32) (.leaf 10) (.leaf 21))) (.node (.node (.leaf 19) (.leaf 14) (.leaf 9)) (.node (.leaf 23) (.leaf 10) (.leaf 21)) (.node (.leaf 15) (.leaf 10) (.leaf 14))) (.node (.node (.leaf 19) (.leaf 26) (.leaf 12)) (.node (.leaf 15) (.leaf 11) (.leaf 26)) (.node (.leaf 22) (.leaf 7) (.leaf 21))))
        (.node (.node (.node (.leaf 15) (.leaf 19) (.leaf 17)) (.node (.leaf 18) (.leaf 14) (.leaf 16)) (.node (.leaf 27) (.leaf 11) (.leaf 29))) (.node (.node (.leaf 18) (.leaf 20) (.leaf 11)) (.node (.leaf 17) (.leaf 7) (.leaf 23)) (.node (.leaf 20) (.leaf 8) (.leaf 26))) (.node (.node (.leaf 26) (.leaf 15) (.leaf 15)) (.node (.leaf 12) (.leaf 4) (.leaf 24)) (.node (.leaf 22) (.leaf 3) (.leaf 27))))
        (.node (.node (.node (.leaf 19) (.leaf 24) (.leaf 11)) (.node (.leaf 22) (.leaf 11) (.leaf 21)) (.node (.leaf 26) (.leaf 6) (.leaf 24))) (.node (.node (.leaf 16) (.leaf 11) (.leaf 11)) (.node (.leaf 15) (.leaf 6) (.leaf 22)) (.node (.leaf 18) (.leaf 11) (.leaf 20))) (.node (.node (.leaf 18) (.leaf 10) (.leaf 15)) (.node (.leaf 22) (.leaf 5) (.leaf 22)) (.node (.leaf 27) (.leaf 12) (.leaf 24)))))
      (.node
        (.node (.node (.node (.leaf 20) (.leaf 23) (.leaf 17)) (.node (.leaf 12) (.leaf 13) (.leaf 19)) (.node (.leaf 30) (.leaf 4) (.leaf 25))) (.node (.node (.leaf 16) (.leaf 18) (.leaf 14)) (.node (.leaf 22) (.leaf 18) (.leaf 17)) (.node (.leaf 26) (.leaf 8) (.leaf 16))) (.node (.node (.leaf 21) (.leaf 14) (.leaf 16)) (.node (.leaf 19) (.leaf 18) (.leaf 21)) (.node (.leaf 23) (.leaf 6) (.leaf 25))))
        (.node (.node (.node (.leaf 15) (.leaf 14) (.leaf 13)) (.node (.leaf 15) (.leaf 18) (.leaf 18)) (.node (.leaf 28) (.leaf 6) (.leaf 31))) (.node (.node (.leaf 16) (.leaf 15) (.leaf 8)) (.node (.leaf 22) (.leaf 10) (.leaf 26)) (.node (.leaf 19) (.leaf 10) (.leaf 26))) (.node (.node (.leaf 22) (.leaf 9) (.leaf 22)) (.node (.leaf 19) (.leaf 7) (.leaf 36)) (.node (.leaf 21) (.leaf 2) (.leaf 29))))
        (.node (.node (.node (.leaf 22) (.leaf 18) (.leaf 13)) (.node (.leaf 16) (.leaf 9) (.leaf 18)) (.node (.leaf 25) (.leaf 6) (.leaf 30))) (.node (.node (.leaf 25) (.leaf 11) (.leaf 14)) (.node (.leaf 13) (.leaf 10) (.leaf 22)) (.node (.leaf 21) (.leaf 10) (.leaf 22))) (.node (.node (.leaf 23) (.leaf 11) (.leaf 12)) (.node (.leaf 10) (.leaf 10) (.leaf 27)) (.node (.leaf 24) (.leaf 1) (.leaf 34))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 15) (.leaf 24)) (.node (.leaf 16) (.leaf 8) (.leaf 20)) (.node (.leaf 23) (.leaf 7) (.leaf 30))) (.node (.node (.leaf 20) (.leaf 8) (.leaf 9)) (.node (.leaf 19) (.leaf 11) (.leaf 19)) (.node (.leaf 18) (.leaf 7) (.leaf 15))) (.node (.node (.leaf 18) (.leaf 14) (.leaf 19)) (.node (.leaf 15) (.leaf 8) (.leaf 23)) (.node (.leaf 15) (.leaf 11) (.leaf 20))))
        (.node (.node (.node (.leaf 21) (.leaf 11) (.leaf 25)) (.node (.leaf 22) (.leaf 21) (.leaf 27)) (.node (.leaf 19) (.leaf 10) (.leaf 28))) (.node (.node (.leaf 15) (.leaf 14) (.leaf 11)) (.node (.leaf 12) (.leaf 10) (.leaf 20)) (.node (.leaf 15) (.leaf 20) (.leaf 18))) (.node (.node (.leaf 27) (.leaf 10) (.leaf 20)) (.node (.leaf 11) (.leaf 11) (.leaf 26)) (.node (.leaf 22) (.leaf 7) (.leaf 29))))
        (.node (.node (.node (.leaf 18) (.leaf 23) (.leaf 20)) (.node (.leaf 15) (.leaf 14) (.leaf 30)) (.node (.leaf 36) (.leaf 11) (.leaf 26))) (.node (.node (.leaf 18) (.leaf 9) (.leaf 15)) (.node (.leaf 18) (.leaf 5) (.leaf 31)) (.node (.leaf 18) (.leaf 5) (.leaf 23))) (.node (.node (.leaf 17) (.leaf 18) (.leaf 14)) (.node (.leaf 15) (.leaf 8) (.leaf 21)) (.node (.leaf 21) (.leaf 13) (.leaf 32)))))
      (.node
        (.node (.node (.node (.leaf 15) (.leaf 17) (.leaf 25)) (.node (.leaf 19) (.leaf 9) (.leaf 20)) (.node (.leaf 26) (.leaf 6) (.leaf 29))) (.node (.node (.leaf 15) (.leaf 12) (.leaf 13)) (.node (.leaf 25) (.leaf 22) (.leaf 18)) (.node (.leaf 18) (.leaf 11) (.leaf 16))) (.node (.node (.leaf 21) (.leaf 22) (.leaf 14)) (.node (.leaf 19) (.leaf 4) (.leaf 30)) (.node (.leaf 22) (.leaf 6) (.leaf 23))))
        (.node (.node (.node (.leaf 12) (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14) (.leaf 19)) (.node (.leaf 20) (.leaf 6) (.leaf 27))) (.node (.node (.leaf 13) (.leaf 20) (.leaf 12)) (.node (.leaf 22) (.leaf 8) (.leaf 27)) (.node (.leaf 26) (.leaf 10) (.leaf 24))) (.node (.node (.leaf 25) (.leaf 10) (.leaf 18)) (.node (.leaf 15) (.leaf 9) (.leaf 26)) (.node (.leaf 17) (.leaf 6) (.leaf 23))))
        (.node (.node (.node (.leaf 23) (.leaf 20) (.leaf 11)) (.node (.leaf 17) (.leaf 9) (.leaf 28)) (.node (.leaf 27) (.leaf 14) (.leaf 26))) (.node (.node (.leaf 16) (.leaf 7) (.leaf 18)) (.node (.leaf 18) (.leaf 7) (.leaf 34)) (.node (.leaf 21) (.leaf 9) (.leaf 19))) (.node (.node (.leaf 21) (.leaf 14) (.leaf 21)) (.node (.leaf 13) (.leaf 8) (.leaf 23)) (.node (.leaf 31) (.leaf 14) (.leaf 27)))))
      (.node
        (.node (.node (.node (.leaf 21) (.leaf 22) (.leaf 14)) (.node (.leaf 14) (.leaf 13) (.leaf 19)) (.node (.leaf 21) (.leaf 7) (.leaf 24))) (.node (.node (.leaf 22) (.leaf 11) (.leaf 14)) (.node (.leaf 28) (.leaf 14) (.leaf 18)) (.node (.leaf 22) (.leaf 5) (.leaf 18))) (.node (.node (.leaf 26) (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 12) (.leaf 21)) (.node (.leaf 16) (.leaf 7) (.leaf 23))))
        (.node (.node (.node (.leaf 17) (.leaf 11) (.leaf 14)) (.node (.leaf 16) (.leaf 19) (.leaf 17)) (.node (.leaf 21) (.leaf 7) (.leaf 34))) (.node (.node (.leaf 19) (.leaf 10) (.leaf 10)) (.node (.leaf 13) (.leaf 7) (.leaf 24)) (.node (.leaf 21) (.leaf 17) (.leaf 20))) (.node (.node (.leaf 24) (.leaf 14) (.leaf 15)) (.node (.leaf 11) (.leaf 5) (.leaf 31)) (.node (.leaf 30) (.leaf 7) (.leaf 31))))
        (.node (.node (.node (.leaf 26) (.leaf 19) (.leaf 17)) (.node (.leaf 26) (.leaf 13) (.leaf 16)) (.node (.leaf 31) (.leaf 6) (.leaf 27))) (.node (.node (.leaf 19) (.leaf 14) (.leaf 12)) (.node (.leaf 13) (.leaf 9) (.leaf 27)) (.node (.leaf 26) (.leaf 5) (.leaf 18))) (.node (.node (.leaf 25) (.leaf 22) (.leaf 12)) (.node (.leaf 14) (.leaf 11) (.leaf 34)) (.node (.leaf 28) (.leaf 6) (.leaf 36))))))
def tropV9_6 : TriTree :=
  .node
    (.node
      (.node
        (.node (.node (.node (.leaf 20) (.leaf 12) (.leaf 18)) (.node (.leaf 15) (.leaf 14) (.leaf 22)) (.node (.leaf 20) (.leaf 5) (.leaf 23))) (.node (.node (.leaf 20) (.leaf 8) (.leaf 9)) (.node (.leaf 18) (.leaf 12) (.leaf 23)) (.node (.leaf 17) (.leaf 5) (.leaf 15))) (.node (.node (.leaf 22) (.leaf 15) (.leaf 15)) (.node (.leaf 13) (.leaf 10) (.leaf 22)) (.node (.leaf 19) (.leaf 19) (.leaf 19))))
        (.node (.node (.node (.leaf 15) (.leaf 18) (.leaf 22)) (.node (.leaf 13) (.leaf 18) (.leaf 19)) (.node (.leaf 23) (.leaf 10) (.leaf 26))) (.node (.node (.leaf 10) (.leaf 12) (.leaf 19)) (.node (.leaf 17) (.leaf 21) (.leaf 19)) (.node (.leaf 16) (.leaf 15) (.leaf 22))) (.node (.node (.leaf 30) (.leaf 9) (.leaf 20)) (.node (.leaf 13) (.leaf 10) (.leaf 26)) (.node (.leaf 29) (.leaf 5) (.leaf 29))))
        (.node (.node (.node (.leaf 20) (.leaf 25) (.leaf 15)) (.node (.leaf 12) (.leaf 14) (.leaf 19)) (.node (.leaf 36) (.leaf 10) (.leaf 24))) (.node (.node (.leaf 14) (.leaf 18) (.leaf 23)) (.node (.leaf 13) (.leaf 8) (.leaf 32)) (.node (.leaf 22) (.leaf 10) (.leaf 27))) (.node (.node (.leaf 19) (.leaf 14) (.leaf 14)) (.node (.leaf 19) (.leaf 5) (.leaf 29)) (.node (.leaf 23) (.leaf 7) (.leaf 35)))))
      (.node
        (.node (.node (.node (.leaf 15) (.leaf 22) (.leaf 27)) (.node (.leaf 15) (.leaf 13) (.leaf 20)) (.node (.leaf 29) (.leaf 17) (.leaf 22))) (.node (.node (.leaf 18) (.leaf 15) (.leaf 9)) (.node (.leaf 22) (.leaf 11) (.leaf 22)) (.node (.leaf 19) (.leaf 10) (.leaf 25))) (.node (.node (.leaf 20) (.leaf 17) (.leaf 11)) (.node (.leaf 27) (.leaf 7) (.leaf 21)) (.node (.leaf 24) (.leaf 10) (.leaf 25))))
        (.node (.node (.node (.leaf 16) (.leaf 18) (.leaf 23)) (.node (.leaf 16) (.leaf 13) (.leaf 23)) (.node (.leaf 26) (.leaf 7) (.leaf 30))) (.node (.node (.leaf 21) (.leaf 13) (.leaf 14)) (.node (.leaf 17) (.leaf 12) (.leaf 20)) (.node (.leaf 19) (.leaf 9) (.leaf 28))) (.node (.node (.leaf 26) (.leaf 9) (.leaf 19)) (.node (.leaf 14) (.leaf 4) (.leaf 35)) (.node (.leaf 16) (.leaf 7) (.leaf 31))))
        (.node (.node (.node (.leaf 27) (.leaf 28) (.leaf 14)) (.node (.leaf 18) (.leaf 9) (.leaf 22)) (.node (.leaf 27) (.leaf 11) (.leaf 21))) (.node (.node (.leaf 11) (.leaf 12) (.leaf 12)) (.node (.leaf 19) (.leaf 7) (.leaf 24)) (.node (.leaf 20) (.leaf 17) (.leaf 16))) (.node (.node (.leaf 18) (.leaf 12) (.leaf 12)) (.node (.leaf 16) (.leaf 5) (.leaf 25)) (.node (.leaf 31) (.leaf 7) (.leaf 27)))))
      (.node
        (.node (.node (.node (.leaf 29) (.leaf 13) (.leaf 23)) (.node (.leaf 17) (.leaf 21) (.leaf 19)) (.node (.leaf 26) (.leaf 6) (.leaf 22))) (.node (.node (.leaf 15) (.leaf 11) (.leaf 11)) (.node (.leaf 23) (.leaf 16) (.leaf 19)) (.node (.leaf 18) (.leaf 3) (.leaf 20))) (.node (.node (.leaf 27) (.leaf 26) (.leaf 18)) (.node (.leaf 14) (.leaf 11) (.leaf 22)) (.node (.leaf 17) (.leaf 6) (.leaf 33))))
        (.node (.node (.node (.leaf 18) (.leaf 13) (.leaf 12)) (.node (.leaf 11) (.leaf 21) (.leaf 21)) (.node (.leaf 22) (.leaf 7) (.leaf 34))) (.node (.node (.leaf 18) (.leaf 8) (.leaf 11)) (.node (.leaf 17) (.leaf 10) (.leaf 26)) (.node (.leaf 20) (.leaf 10) (.leaf 19))) (.node (.node (.leaf 26) (.leaf 15) (.leaf 15)) (.node (.leaf 13) (.leaf 8) (.leaf 29)) (.node (.leaf 22) (.leaf 11) (.leaf 26))))
        (.node (.node (.node (.leaf 24) (.leaf 18) (.leaf 18)) (.node (.leaf 19) (.leaf 7) (.leaf 18)) (.node (.leaf 33) (.leaf 2) (.leaf 31))) (.node (.node (.leaf 15) (.leaf 12) (.leaf 19)) (.node (.leaf 17) (.leaf 17) (.leaf 20)) (.node (.leaf 27) (.leaf 15) (.leaf 15))) (.node (.node (.leaf 22) (.leaf 11) (.leaf 14)) (.node (.leaf 18) (.leaf 10) (.leaf 36)) (.node (.leaf 25) (.leaf 14) (.leaf 28))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 20) (.leaf 17) (.leaf 19)) (.node (.leaf 18) (.leaf 10) (.leaf 15)) (.node (.leaf 22) (.leaf 10) (.leaf 23))) (.node (.node (.leaf 20) (.leaf 13) (.leaf 14)) (.node (.leaf 20) (.leaf 11) (.leaf 16)) (.node (.leaf 26) (.leaf 10) (.leaf 16))) (.node (.node (.leaf 19) (.leaf 12) (.leaf 18)) (.node (.leaf 19) (.leaf 8) (.leaf 21)) (.node (.leaf 15) (.leaf 7) (.leaf 20))))
        (.node (.node (.node (.leaf 16) (.leaf 13) (.leaf 22)) (.node (.leaf 16) (.leaf 14) (.leaf 17)) (.node (.leaf 27) (.leaf 18) (.leaf 30))) (.node (.node (.leaf 11) (.leaf 15) (.leaf 9)) (.node (.leaf 18) (.leaf 11) (.leaf 26)) (.node (.leaf 15) (.leaf 11) (.leaf 17))) (.node (.node (.leaf 27) (.leaf 11) (.leaf 26)) (.node (.leaf 10) (.leaf 15) (.leaf 25)) (.node (.leaf 22) (.leaf 7) (.leaf 36))))
        (.node (.node (.node (.leaf 16) (.leaf 22) (.leaf 12)) (.node (.leaf 16) (.leaf 11) (.leaf 23)) (.node (.leaf 28) (.leaf 9) (.leaf 28))) (.node (.node (.leaf 13) (.leaf 12) (.leaf 13)) (.node (.leaf 15) (.leaf 6) (.leaf 23)) (.node (.leaf 19) (.leaf 7) (.leaf 19))) (.node (.node (.leaf 23) (.leaf 16) (.leaf 11)) (.node (.leaf 15) (.leaf 3) (.leaf 23)) (.node (.leaf 19) (.leaf 8) (.leaf 30)))))
      (.node
        (.node (.node (.node (.leaf 23) (.leaf 17) (.leaf 19)) (.node (.leaf 16) (.leaf 19) (.leaf 21)) (.node (.leaf 30) (.leaf 11) (.leaf 26))) (.node (.node (.leaf 19) (.leaf 12) (.leaf 8)) (.node (.leaf 22) (.leaf 15) (.leaf 19)) (.node (.leaf 18) (.leaf 15) (.leaf 19))) (.node (.node (.leaf 21) (.leaf 18) (.leaf 13)) (.node (.leaf 18) (.leaf 5) (.leaf 26)) (.node (.leaf 19) (.leaf 11) (.leaf 24))))
        (.node (.node (.node (.leaf 22) (.leaf 19) (.leaf 17)) (.node (.leaf 25) (.leaf 19) (.leaf 22)) (.node (.leaf 22) (.leaf 12) (.leaf 35))) (.node (.node (.leaf 11) (.leaf 16) (.leaf 11)) (.node (.leaf 23) (.leaf 14) (.leaf 22)) (.node (.leaf 23) (.leaf 11) (.leaf 24))) (.node (.node (.leaf 24) (.leaf 17) (.leaf 18)) (.node (.leaf 14) (.leaf 4) (.leaf 30)) (.node (.leaf 18) (.leaf 2) (.leaf 25))))
        (.node (.node (.node (.leaf 19) (.leaf 23) (.leaf 12)) (.node (.leaf 20) (.leaf 14) (.leaf 26)) (.node (.leaf 28) (.leaf 5) (.leaf 23))) (.node (.node (.leaf 18) (.leaf 14) (.leaf 11)) (.node (.leaf 18) (.leaf 10) (.leaf 23)) (.node (.leaf 21) (.leaf 11) (.leaf 23))) (.node (.node (.leaf 15) (.leaf 11) (.leaf 20)) (.node (.leaf 16) (.leaf 10) (.leaf 24)) (.node (.leaf 25) (.leaf 12) (.leaf 21)))))
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 17) (.leaf 22)) (.node (.leaf 13) (.leaf 18) (.leaf 20)) (.node (.leaf 27) (.leaf 3) (.leaf 24))) (.node (.node (.leaf 15) (.leaf 9) (.leaf 19)) (.node (.leaf 23) (.leaf 22) (.leaf 16)) (.node (.leaf 18) (.leaf 6) (.leaf 14))) (.node (.node (.leaf 21) (.leaf 19) (.leaf 13)) (.node (.leaf 18) (.leaf 9) (.leaf 22)) (.node (.leaf 21) (.leaf 13) (.leaf 23))))
        (.node (.node (.node (.leaf 14) (.leaf 17) (.leaf 15)) (.node (.leaf 18) (.leaf 15) (.leaf 13)) (.node (.leaf 26) (.leaf 10) (.leaf 31))) (.node (.node (.leaf 20) (.leaf 18) (.leaf 14)) (.node (.leaf 17) (.leaf 15) (.leaf 24)) (.node (.leaf 16) (.leaf 11) (.leaf 18))) (.node (.node (.leaf 21) (.leaf 10) (.leaf 16)) (.node (.leaf 19) (.leaf 7) (.leaf 31)) (.node (.leaf 23) (.leaf 6) (.leaf 34))))
        (.node (.node (.node (.leaf 26) (.leaf 20) (.leaf 14)) (.node (.leaf 15) (.leaf 8) (.leaf 20)) (.node (.leaf 24) (.leaf 7) (.leaf 31))) (.node (.node (.leaf 18) (.leaf 15) (.leaf 9)) (.node (.leaf 13) (.leaf 11) (.leaf 26)) (.node (.leaf 21) (.leaf 10) (.leaf 16))) (.node (.node (.leaf 22) (.leaf 16) (.leaf 11)) (.node (.leaf 11) (.leaf 15) (.leaf 25)) (.node (.leaf 22) (.leaf 4) (.leaf 36))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 20) (.leaf 18) (.leaf 23)) (.node (.leaf 13) (.leaf 11) (.leaf 23)) (.node (.leaf 22) (.leaf 9) (.leaf 27))) (.node (.node (.leaf 26) (.leaf 6) (.leaf 10)) (.node (.leaf 17) (.leaf 12) (.leaf 19)) (.node (.leaf 19) (.leaf 7) (.leaf 12))) (.node (.node (.leaf 17) (.leaf 16) (.leaf 19)) (.node (.leaf 14) (.leaf 5) (.leaf 20)) (.node (.leaf 17) (.leaf 12) (.leaf 20))))
        (.node (.node (.node (.leaf 16) (.leaf 15) (.leaf 24)) (.node (.leaf 16) (.leaf 19) (.leaf 20)) (.node (.leaf 19) (.leaf 11) (.leaf 34))) (.node (.node (.leaf 12) (.leaf 14) (.leaf 12)) (.node (.leaf 13) (.leaf 15) (.leaf 19)) (.node (.leaf 18) (.leaf 20) (.leaf 23))) (.node (.node (.leaf 31) (.leaf 12) (.leaf 19)) (.node (.leaf 15) (.leaf 8) (.leaf 26)) (.node (.leaf 26) (.leaf 3) (.leaf 35))))
        (.node (.node (.node (.leaf 26) (.leaf 22) (.leaf 23)) (.node (.leaf 22) (.leaf 19) (.leaf 27)) (.node (.leaf 36) (.leaf 4) (.leaf 25))) (.node (.node (.leaf 13) (.leaf 8) (.leaf 13)) (.node (.leaf 13) (.leaf 3) (.leaf 26)) (.node (.leaf 18) (.leaf 11) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 25) (.leaf 19)) (.node (.leaf 14) (.leaf 6) (.leaf 26)) (.node (.leaf 22) (.leaf 10) (.leaf 29)))))
      (.node
        (.node (.node (.node (.leaf 22) (.leaf 23) (.leaf 31)) (.node (.leaf 19) (.leaf 9) (.leaf 29)) (.node (.leaf 27) (.leaf 4) (.leaf 24))) (.node (.node (.leaf 18) (.leaf 14) (.leaf 10)) (.node (.leaf 24) (.leaf 16) (.leaf 18)) (.node (.leaf 20) (.leaf 9) (.leaf 16))) (.node (.node (.leaf 30) (.leaf 20) (.leaf 9)) (.node (.leaf 26) (.leaf 10) (.leaf 27)) (.node (.leaf 19) (.leaf 10) (.leaf 25))))
        (.node (.node (.node (.leaf 15) (.leaf 18) (.leaf 13)) (.node (.leaf 19) (.leaf 15) (.leaf 18)) (.node (.leaf 23) (.leaf 14) (.leaf 28))) (.node (.node (.leaf 19) (.leaf 16) (.leaf 13)) (.node (.leaf 25) (.leaf 10) (.leaf 23)) (.node (.leaf 27) (.leaf 15) (.leaf 22))) (.node (.node (.leaf 28) (.leaf 12) (.leaf 20)) (.node (.leaf 15) (.leaf 3) (.leaf 27)) (.node (.leaf 20) (.leaf 3) (.leaf 27))))
        (.node (.node (.node (.leaf 18) (.leaf 20) (.leaf 17)) (.node (.leaf 20) (.leaf 11) (.leaf 24)) (.node (.leaf 26) (.leaf 8) (.leaf 20))) (.node (.node (.leaf 13) (.leaf 7) (.leaf 14)) (.node (.leaf 20) (.leaf 9) (.leaf 27)) (.node (.leaf 28) (.leaf 11) (.leaf 22))) (.node (.node (.leaf 19) (.leaf 12) (.leaf 16)) (.node (.leaf 15) (.leaf 7) (.leaf 22)) (.node (.leaf 31) (.leaf 7) (.leaf 31)))))
      (.node
        (.node (.node (.node (.leaf 23) (.leaf 17) (.leaf 19)) (.node (.leaf 10) (.leaf 15) (.leaf 18)) (.node (.leaf 21) (.leaf 7) (.leaf 19))) (.node (.node (.leaf 16) (.leaf 7) (.leaf 10)) (.node (.leaf 25) (.leaf 19) (.leaf 25)) (.node (.leaf 20) (.leaf 2) (.leaf 13))) (.node (.node (.leaf 29) (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 16) (.leaf 23)) (.node (.leaf 18) (.leaf 7) (.leaf 23))))
        (.node (.node (.node (.leaf 16) (.leaf 11) (.leaf 14)) (.node (.leaf 14) (.leaf 19) (.leaf 19)) (.node (.leaf 28) (.leaf 9) (.leaf 36))) (.node (.node (.leaf 15) (.leaf 11) (.leaf 15)) (.node (.leaf 15) (.leaf 10) (.leaf 28)) (.node (.leaf 19) (.leaf 14) (.leaf 19))) (.node (.node (.leaf 23) (.leaf 10) (.leaf 11)) (.node (.leaf 12) (.leaf 11) (.leaf 31)) (.node (.leaf 27) (.leaf 2) (.leaf 36))))
        (.node (.node (.node (.leaf 24) (.leaf 15) (.leaf 15)) (.node (.leaf 18) (.leaf 10) (.leaf 16)) (.node (.leaf 26) (.leaf 3) (.leaf 26))) (.node (.node (.leaf 19) (.leaf 14) (.leaf 13)) (.node (.leaf 11) (.leaf 11) (.leaf 22)) (.node (.leaf 28) (.leaf 7) (.leaf 15))) (.node (.node (.leaf 24) (.leaf 16) (.leaf 13)) (.node (.leaf 11) (.leaf 9) (.leaf 27)) (.node (.leaf 34) (.leaf 5) (.leaf 36))))))
def tropV9_7 : TriTree :=
  .node
    (.node
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 13) (.leaf 16)) (.node (.leaf 21) (.leaf 12) (.leaf 22)) (.node (.leaf 23) (.leaf 4) (.leaf 23))) (.node (.node (.leaf 19) (.leaf 7) (.leaf 11)) (.node (.leaf 14) (.leaf 14) (.leaf 27)) (.node (.leaf 17) (.leaf 11) (.leaf 18))) (.node (.node (.leaf 16) (.leaf 22) (.leaf 19)) (.node (.leaf 14) (.leaf 15) (.leaf 21)) (.node (.leaf 18) (.leaf 19) (.leaf 19))))
        (.node (.node (.node (.leaf 18) (.leaf 13) (.leaf 19)) (.node (.leaf 15) (.leaf 15) (.leaf 22)) (.node (.leaf 21) (.leaf 15) (.leaf 25))) (.node (.node (.leaf 11) (.leaf 14) (.leaf 19)) (.node (.leaf 14) (.leaf 16) (.leaf 19)) (.node (.leaf 15) (.leaf 20) (.leaf 25))) (.node (.node (.leaf 29) (.leaf 11) (.leaf 23)) (.node (.leaf 9) (.leaf 10) (.leaf 24)) (.node (.leaf 24) (.leaf 10) (.leaf 30))))
        (.node (.node (.node (.leaf 20) (.leaf 24) (.leaf 22)) (.node (.leaf 15) (.leaf 9) (.leaf 19)) (.node (.leaf 31) (.leaf 4) (.leaf 22))) (.node (.node (.leaf 17) (.leaf 9) (.leaf 20)) (.node (.leaf 17) (.leaf 9) (.leaf 35)) (.node (.leaf 16) (.leaf 6) (.leaf 22))) (.node (.node (.leaf 16) (.leaf 19) (.leaf 10)) (.node (.leaf 18) (.leaf 2) (.leaf 25)) (.node (.leaf 27) (.leaf 14) (.leaf 36)))))
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 25) (.leaf 23)) (.node (.leaf 18) (.leaf 14) (.leaf 19)) (.node (.leaf 34) (.leaf 8) (.leaf 26))) (.node (.node (.leaf 20) (.leaf 11) (.leaf 14)) (.node (.leaf 18) (.leaf 8) (.leaf 16)) (.node (.leaf 22) (.leaf 7) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 20) (.leaf 11)) (.node (.leaf 22) (.leaf 8) (.leaf 21)) (.node (.leaf 23) (.leaf 15) (.leaf 24))))
        (.node (.node (.node (.leaf 15) (.leaf 20) (.leaf 21)) (.node (.leaf 15) (.leaf 13) (.leaf 17)) (.node (.leaf 22) (.leaf 7) (.leaf 26))) (.node (.node (.leaf 16) (.leaf 15) (.leaf 15)) (.node (.leaf 22) (.leaf 13) (.leaf 21)) (.node (.leaf 19) (.leaf 10) (.leaf 30))) (.node (.node (.leaf 25) (.leaf 7) (.leaf 16)) (.node (.leaf 19) (.leaf 8) (.leaf 29)) (.node (.leaf 18) (.leaf 3) (.leaf 31))))
        (.node (.node (.node (.leaf 22) (.leaf 20) (.leaf 14)) (.node (.leaf 20) (.leaf 11) (.leaf 26)) (.node (.leaf 26) (.leaf 5) (.leaf 21))) (.node (.node (.leaf 15) (.leaf 13) (.leaf 16)) (.node (.leaf 15) (.leaf 4) (.leaf 27)) (.node (.leaf 19) (.leaf 14) (.leaf 13))) (.node (.node (.leaf 15) (.leaf 14) (.leaf 11)) (.node (.leaf 23) (.leaf 11) (.leaf 24)) (.node (.leaf 32) (.leaf 8) (.leaf 23)))))
      (.node
        (.node (.node (.node (.leaf 27) (.leaf 15) (.leaf 17)) (.node (.leaf 10) (.leaf 19) (.leaf 20)) (.node (.leaf 29) (.leaf 11) (.leaf 26))) (.node (.node (.leaf 11) (.leaf 12) (.leaf 13)) (.node (.leaf 27) (.leaf 15) (.leaf 21)) (.node (.leaf 20) (.leaf 6) (.leaf 15))) (.node (.node (.leaf 22) (.leaf 18) (.leaf 14)) (.node (.leaf 16) (.leaf 10) (.leaf 25)) (.node (.leaf 22) (.leaf 4) (.leaf 27))))
        (.node (.node (.node (.leaf 25) (.leaf 11) (.leaf 16)) (.node (.leaf 11) (.leaf 27) (.leaf 18)) (.node (.leaf 21) (.leaf 4) (.leaf 35))) (.node (.node (.leaf 13) (.leaf 7) (.leaf 9)) (.node (.leaf 23) (.leaf 6) (.leaf 25)) (.node (.leaf 23) (.leaf 12) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 21) (.leaf 18)) (.node (.leaf 14) (.leaf 6) (.leaf 31)) (.node (.leaf 19) (.leaf 8) (.leaf 25))))
        (.node (.node (.node (.leaf 28) (.leaf 14) (.leaf 12)) (.node (.leaf 19) (.leaf 14) (.leaf 26)) (.node (.leaf 35) (.leaf 6) (.leaf 31))) (.node (.node (.leaf 18) (.leaf 14) (.leaf 19)) (.node (.leaf 14) (.leaf 8) (.leaf 23)) (.node (.leaf 22) (.leaf 18) (.leaf 23))) (.node (.node (.leaf 19) (.leaf 15) (.leaf 14)) (.node (.leaf 22) (.leaf 5) (.leaf 30)) (.node (.leaf 24) (.leaf 6) (.leaf 34))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 14) (.leaf 19)) (.node (.leaf 11) (.leaf 15) (.leaf 14)) (.node (.leaf 25) (.leaf 7) (.leaf 20))) (.node (.node (.leaf 23) (.leaf 7) (.leaf 10)) (.node (.leaf 23) (.leaf 11) (.leaf 18)) (.node (.leaf 19) (.leaf 4) (.leaf 13))) (.node (.node (.leaf 18) (.leaf 15) (.leaf 20)) (.node (.leaf 15) (.leaf 10) (.leaf 30)) (.node (.leaf 19) (.leaf 9) (.leaf 16))))
        (.node (.node (.node (.leaf 20) (.leaf 17) (.leaf 19)) (.node (.leaf 18) (.leaf 14) (.leaf 23)) (.node (.leaf 22) (.leaf 16) (.leaf 27))) (.node (.node (.leaf 11) (.leaf 12) (.leaf 14)) (.node (.leaf 12) (.leaf 8) (.leaf 20)) (.node (.leaf 21) (.leaf 11) (.leaf 22))) (.node (.node (.leaf 23) (.leaf 12) (.leaf 27)) (.node (.leaf 8) (.leaf 11) (.leaf 28)) (.node (.leaf 26) (.leaf 9) (.leaf 36))))
        (.node (.node (.node (.leaf 19) (.leaf 18) (.leaf 13)) (.node (.leaf 15) (.leaf 13) (.leaf 18)) (.node (.leaf 27) (.leaf 11) (.leaf 34))) (.node (.node (.leaf 11) (.leaf 9) (.leaf 18)) (.node (.leaf 18) (.leaf 11) (.leaf 30)) (.node (.leaf 18) (.leaf 8) (.leaf 17))) (.node (.node (.leaf 21) (.leaf 15) (.leaf 13)) (.node (.leaf 19) (.leaf 6) (.leaf 26)) (.node (.leaf 20) (.leaf 5) (.leaf 35)))))
      (.node
        (.node (.node (.node (.leaf 17) (.leaf 22) (.leaf 23)) (.node (.leaf 20) (.leaf 15) (.leaf 23)) (.node (.leaf 36) (.leaf 5) (.leaf 24))) (.node (.node (.leaf 16) (.leaf 19) (.leaf 8)) (.node (.leaf 19) (.leaf 18) (.leaf 18)) (.node (.leaf 15) (.leaf 11) (.leaf 19))) (.node (.node (.leaf 23) (.leaf 20) (.leaf 12)) (.node (.leaf 15) (.leaf 11) (.leaf 29)) (.node (.leaf 16) (.leaf 9) (.leaf 20))))
        (.node (.node (.node (.leaf 16) (.leaf 15) (.leaf 18)) (.node (.leaf 18) (.leaf 19) (.leaf 17)) (.node (.leaf 21) (.leaf 13) (.leaf 32))) (.node (.node (.leaf 12) (.leaf 20) (.leaf 11)) (.node (.leaf 22) (.leaf 8) (.leaf 24)) (.node (.leaf 17) (.leaf 8) (.leaf 23))) (.node (.node (.leaf 22) (.leaf 10) (.leaf 12)) (.node (.leaf 9) (.leaf 2) (.leaf 27)) (.node (.leaf 26) (.leaf 3) (.leaf 24))))
        (.node (.node (.node (.leaf 17) (.leaf 27) (.leaf 14)) (.node (.leaf 26) (.leaf 11) (.leaf 24)) (.node (.leaf 25) (.leaf 6) (.leaf 27))) (.node (.node (.leaf 13) (.leaf 7) (.leaf 12)) (.node (.leaf 12) (.leaf 6) (.leaf 20)) (.node (.leaf 23) (.leaf 12) (.leaf 21))) (.node (.node (.leaf 16) (.leaf 11) (.leaf 18)) (.node (.leaf 13) (.leaf 4) (.leaf 26)) (.node (.leaf 23) (.leaf 10) (.leaf 23)))))
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 23) (.leaf 17)) (.node (.leaf 11) (.leaf 15) (.leaf 19)) (.node (.leaf 22) (.leaf 6) (.leaf 23))) (.node (.node (.leaf 18) (.leaf 14) (.leaf 19)) (.node (.leaf 19) (.leaf 16) (.leaf 17)) (.node (.leaf 21) (.leaf 13) (.leaf 17))) (.node (.node (.leaf 26) (.leaf 19) (.leaf 17)) (.node (.leaf 26) (.leaf 11) (.leaf 22)) (.node (.leaf 19) (.leaf 10) (.leaf 27))))
        (.node (.node (.node (.leaf 19) (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 18) (.leaf 14)) (.node (.leaf 26) (.leaf 5) (.leaf 32))) (.node (.node (.leaf 23) (.leaf 9) (.leaf 12)) (.node (.leaf 17) (.leaf 13) (.leaf 23)) (.node (.leaf 22) (.leaf 15) (.leaf 20))) (.node (.node (.leaf 22) (.leaf 11) (.leaf 13)) (.node (.leaf 15) (.leaf 2) (.leaf 34)) (.node (.leaf 21) (.leaf 5) (.leaf 29))))
        (.node (.node (.node (.leaf 24) (.leaf 20) (.leaf 15)) (.node (.leaf 18) (.leaf 6) (.leaf 20)) (.node (.leaf 30) (.leaf 7) (.leaf 33))) (.node (.node (.leaf 20) (.leaf 11) (.leaf 10)) (.node (.leaf 12) (.leaf 7) (.leaf 24)) (.node (.leaf 26) (.leaf 11) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18) (.leaf 10)) (.node (.leaf 11) (.leaf 11) (.leaf 27)) (.node (.leaf 23) (.leaf 6) (.leaf 36))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 23) (.leaf 12) (.leaf 27)) (.node (.leaf 17) (.leaf 11) (.leaf 18)) (.node (.leaf 24) (.leaf 11) (.leaf 23))) (.node (.node (.leaf 27) (.leaf 8) (.leaf 15)) (.node (.leaf 22) (.leaf 13) (.leaf 26)) (.node (.leaf 20) (.leaf 6) (.leaf 15))) (.node (.node (.leaf 20) (.leaf 15) (.leaf 15)) (.node (.leaf 19) (.leaf 6) (.leaf 23)) (.node (.leaf 16) (.leaf 14) (.leaf 23))))
        (.node (.node (.node (.leaf 14) (.leaf 18) (.leaf 23)) (.node (.leaf 13) (.leaf 18) (.leaf 24)) (.node (.leaf 22) (.leaf 7) (.leaf 27))) (.node (.node (.leaf 15) (.leaf 19) (.leaf 14)) (.node (.leaf 15) (.leaf 18) (.leaf 19)) (.node (.leaf 13) (.leaf 15) (.leaf 22))) (.node (.node (.leaf 31) (.leaf 14) (.leaf 19)) (.node (.leaf 14) (.leaf 6) (.leaf 25)) (.node (.leaf 24) (.leaf 4) (.leaf 33))))
        (.node (.node (.node (.leaf 18) (.leaf 19) (.leaf 16)) (.node (.leaf 16) (.leaf 19) (.leaf 22)) (.node (.leaf 31) (.leaf 11) (.leaf 27))) (.node (.node (.leaf 11) (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 6) (.leaf 27)) (.node (.leaf 20) (.leaf 8) (.leaf 23))) (.node (.node (.leaf 18) (.leaf 18) (.leaf 19)) (.node (.leaf 16) (.leaf 13) (.leaf 24)) (.node (.leaf 26) (.leaf 15) (.leaf 30)))))
      (.node
        (.node (.node (.node (.leaf 16) (.leaf 22) (.leaf 31)) (.node (.leaf 15) (.leaf 11) (.leaf 27)) (.node (.leaf 25) (.leaf 7) (.leaf 28))) (.node (.node (.leaf 12) (.leaf 9) (.leaf 15)) (.node (.leaf 23) (.leaf 13) (.leaf 20)) (.node (.leaf 23) (.leaf 6) (.leaf 20))) (.node (.node (.leaf 27) (.leaf 26) (.leaf 10)) (.node (.leaf 18) (.leaf 5) (.leaf 22)) (.node (.leaf 19) (.leaf 5) (.leaf 21))))
        (.node (.node (.node (.leaf 11) (.leaf 12) (.leaf 14)) (.node (.leaf 19) (.leaf 12) (.leaf 25)) (.node (.leaf 20) (.leaf 8) (.leaf 26))) (.node (.node (.leaf 18) (.leaf 13) (.leaf 10)) (.node (.leaf 24) (.leaf 10) (.leaf 25)) (.node (.leaf 20) (.leaf 17) (.leaf 23))) (.node (.node (.leaf 34) (.leaf 11) (.leaf 23)) (.node (.leaf 17) (.leaf 7) (.leaf 30)) (.node (.leaf 19) (.leaf 0) (.leaf 24))))
        (.node (.node (.node (.leaf 23) (.leaf 18) (.leaf 18)) (.node (.leaf 19) (.leaf 15) (.leaf 28)) (.node (.leaf 26) (.leaf 10) (.leaf 20))) (.node (.node (.leaf 17) (.leaf 8) (.leaf 11)) (.node (.leaf 23) (.leaf 11) (.leaf 31)) (.node (.leaf 27) (.leaf 15) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 13) (.leaf 18)) (.node (.leaf 13) (.leaf 6) (.leaf 21)) (.node (.leaf 26) (.leaf 7) (.leaf 31)))))
      (.node
        (.node (.node (.node (.leaf 17) (.leaf 15) (.leaf 19)) (.node (.leaf 9) (.leaf 14) (.leaf 15)) (.node (.leaf 26) (.leaf 7) (.leaf 19))) (.node (.node (.leaf 13) (.leaf 11) (.leaf 9)) (.node (.leaf 28) (.leaf 19) (.leaf 19)) (.node (.leaf 28) (.leaf 3) (.leaf 11))) (.node (.node (.leaf 24) (.leaf 18) (.leaf 10)) (.node (.leaf 19) (.leaf 14) (.leaf 22)) (.node (.leaf 18) (.leaf 9) (.leaf 20))))
        (.node (.node (.node (.leaf 15) (.leaf 12) (.leaf 19)) (.node (.leaf 17) (.leaf 26) (.leaf 20)) (.node (.leaf 27) (.leaf 11) (.leaf 35))) (.node (.node (.leaf 22) (.leaf 8) (.leaf 11)) (.node (.leaf 13) (.leaf 11) (.leaf 33)) (.node (.leaf 18) (.leaf 14) (.leaf 17))) (.node (.node (.leaf 27) (.leaf 15) (.leaf 15)) (.node (.leaf 13) (.leaf 8) (.leaf 34)) (.node (.leaf 23) (.leaf 5) (.leaf 30))))
        (.node (.node (.node (.leaf 22) (.leaf 20) (.leaf 15)) (.node (.leaf 20) (.leaf 15) (.leaf 19)) (.node (.leaf 27) (.leaf 4) (.leaf 24))) (.node (.node (.leaf 15) (.leaf 19) (.leaf 14)) (.node (.leaf 17) (.leaf 7) (.leaf 21)) (.node (.leaf 24) (.leaf 5) (.leaf 15))) (.node (.node (.leaf 23) (.leaf 13) (.leaf 11)) (.node (.leaf 15) (.leaf 6) (.leaf 31)) (.node (.leaf 27) (.leaf 5) (.leaf 31))))))
def tropV9_8 : TriTree :=
  .node
    (.node
      (.node
        (.node (.node (.node (.leaf 22) (.leaf 15) (.leaf 18)) (.node (.leaf 16) (.leaf 10) (.leaf 17)) (.node (.leaf 22) (.leaf 6) (.leaf 21))) (.node (.node (.leaf 19) (.leaf 14) (.leaf 9)) (.node (.leaf 19) (.leaf 10) (.leaf 22)) (.node (.leaf 18) (.leaf 8) (.leaf 12))) (.node (.node (.leaf 16) (.leaf 16) (.leaf 19)) (.node (.leaf 14) (.leaf 18) (.leaf 23)) (.node (.leaf 25) (.leaf 13) (.leaf 22))))
        (.node (.node (.node (.leaf 13) (.leaf 12) (.leaf 16)) (.node (.leaf 15) (.leaf 14) (.leaf 22)) (.node (.leaf 23) (.leaf 18) (.leaf 28))) (.node (.node (.leaf 12) (.leaf 9) (.leaf 15)) (.node (.leaf 14) (.leaf 12) (.leaf 20)) (.node (.leaf 17) (.leaf 16) (.leaf 24))) (.node (.node (.leaf 29) (.leaf 11) (.leaf 17)) (.node (.leaf 10) (.leaf 7) (.leaf 30)) (.node (.leaf 28) (.leaf 10) (.leaf 28))))
        (.node (.node (.node (.leaf 19) (.leaf 23) (.leaf 17)) (.node (.leaf 11) (.leaf 9) (.leaf 17)) (.node (.leaf 31) (.leaf 7) (.leaf 24))) (.node (.node (.leaf 14) (.leaf 10) (.leaf 19)) (.node (.leaf 15) (.leaf 7) (.leaf 28)) (.node (.leaf 16) (.leaf 7) (.leaf 25))) (.node (.node (.leaf 22) (.leaf 19) (.leaf 15)) (.node (.leaf 25) (.leaf 3) (.leaf 28)) (.node (.leaf 22) (.leaf 10) (.leaf 36)))))
      (.node
        (.node (.node (.node (.leaf 15) (.leaf 24) (.leaf 21)) (.node (.leaf 13) (.leaf 11) (.leaf 19)) (.node (.leaf 27) (.leaf 10) (.leaf 25))) (.node (.node (.leaf 23) (.leaf 12) (.leaf 10)) (.node (.leaf 16) (.leaf 11) (.leaf 16)) (.node (.leaf 22) (.leaf 7) (.leaf 20))) (.node (.node (.leaf 19) (.leaf 19) (.leaf 15)) (.node (.leaf 19) (.leaf 8) (.leaf 26)) (.node (.leaf 27) (.leaf 11) (.leaf 23))))
        (.node (.node (.node (.leaf 18) (.leaf 20) (.leaf 19)) (.node (.leaf 18) (.leaf 14) (.leaf 23)) (.node (.leaf 21) (.leaf 8) (.leaf 29))) (.node (.node (.leaf 14) (.leaf 13) (.leaf 11)) (.node (.leaf 19) (.leaf 11) (.leaf 24)) (.node (.leaf 22) (.leaf 11) (.leaf 27))) (.node (.node (.leaf 23) (.leaf 7) (.leaf 22)) (.node (.leaf 19) (.leaf 7) (.leaf 35)) (.node (.leaf 19) (.leaf 3) (.leaf 26))))
        (.node (.node (.node (.leaf 25) (.leaf 28) (.leaf 19)) (.node (.leaf 23) (.leaf 9) (.leaf 24)) (.node (.leaf 24) (.leaf 11) (.leaf 26))) (.node (.node (.leaf 18) (.leaf 10) (.leaf 15)) (.node (.leaf 22) (.leaf 4) (.leaf 24)) (.node (.leaf 19) (.leaf 14) (.leaf 16))) (.node (.node (.leaf 19) (.leaf 9) (.leaf 12)) (.node (.leaf 20) (.leaf 8) (.leaf 23)) (.node (.leaf 35) (.leaf 5) (.leaf 25)))))
      (.node
        (.node (.node (.node (.leaf 22) (.leaf 13) (.leaf 23)) (.node (.leaf 11) (.leaf 18) (.leaf 23)) (.node (.leaf 25) (.leaf 8) (.leaf 19))) (.node (.node (.leaf 15) (.leaf 13) (.leaf 14)) (.node (.leaf 23) (.leaf 18) (.leaf 20)) (.node (.leaf 19) (.leaf 5) (.leaf 13))) (.node (.node (.leaf 26) (.leaf 20) (.leaf 12)) (.node (.leaf 15) (.leaf 12) (.leaf 24)) (.node (.leaf 16) (.leaf 5) (.leaf 31))))
        (.node (.node (.node (.leaf 18) (.leaf 15) (.leaf 15)) (.node (.leaf 11) (.leaf 22) (.leaf 15)) (.node (.leaf 21) (.leaf 4) (.leaf 29))) (.node (.node (.leaf 15) (.leaf 14) (.leaf 6)) (.node (.leaf 21) (.leaf 7) (.leaf 23)) (.node (.leaf 17) (.leaf 14) (.leaf 15))) (.node (.node (.leaf 20) (.leaf 16) (.leaf 13)) (.node (.leaf 15) (.leaf 13) (.leaf 31)) (.node (.leaf 20) (.leaf 6) (.leaf 27))))
        (.node (.node (.node (.leaf 30) (.leaf 19) (.leaf 14)) (.node (.leaf 16) (.leaf 10) (.leaf 18)) (.node (.leaf 29) (.leaf 9) (.leaf 26))) (.node (.node (.leaf 12) (.leaf 10) (.leaf 18)) (.node (.leaf 14) (.leaf 10) (.leaf 20)) (.node (.leaf 26) (.leaf 9) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 14) (.leaf 10)) (.node (.leaf 16) (.leaf 7) (.leaf 31)) (.node (.leaf 27) (.leaf 10) (.leaf 29))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 15) (.leaf 14) (.leaf 26)) (.node (.leaf 12) (.leaf 11) (.leaf 17)) (.node (.leaf 24) (.leaf 8) (.leaf 23))) (.node (.node (.leaf 17) (.leaf 7) (.leaf 8)) (.node (.leaf 17) (.leaf 8) (.leaf 17)) (.node (.leaf 20) (.leaf 7) (.leaf 17))) (.node (.node (.leaf 26) (.leaf 11) (.leaf 23)) (.node (.leaf 21) (.leaf 11) (.leaf 27)) (.node (.leaf 21) (.leaf 10) (.leaf 20))))
        (.node (.node (.node (.leaf 15) (.leaf 14) (.leaf 19)) (.node (.leaf 14) (.leaf 16) (.leaf 22)) (.node (.leaf 25) (.leaf 12) (.leaf 23))) (.node (.node (.leaf 15) (.leaf 13) (.leaf 10)) (.node (.leaf 16) (.leaf 11) (.leaf 20)) (.node (.leaf 18) (.leaf 15) (.leaf 18))) (.node (.node (.leaf 23) (.leaf 13) (.leaf 20)) (.node (.leaf 11) (.leaf 12) (.leaf 33)) (.node (.leaf 25) (.leaf 11) (.leaf 34))))
        (.node (.node (.node (.leaf 18) (.leaf 16) (.leaf 15)) (.node (.leaf 18) (.leaf 14) (.leaf 23)) (.node (.leaf 28) (.leaf 5) (.leaf 27))) (.node (.node (.leaf 12) (.leaf 11) (.leaf 15)) (.node (.leaf 12) (.leaf 8) (.leaf 27)) (.node (.leaf 26) (.leaf 5) (.leaf 22))) (.node (.node (.leaf 19) (.leaf 18) (.leaf 14)) (.node (.leaf 19) (.leaf 5) (.leaf 25)) (.node (.leaf 23) (.leaf 6) (.leaf 33)))))
      (.node
        (.node (.node (.node (.leaf 23) (.leaf 19) (.leaf 22)) (.node (.leaf 23) (.leaf 22) (.leaf 17)) (.node (.leaf 30) (.leaf 11) (.leaf 23))) (.node (.node (.leaf 22) (.leaf 19) (.leaf 8)) (.node (.leaf 19) (.leaf 10) (.leaf 26)) (.node (.leaf 14) (.leaf 12) (.leaf 16))) (.node (.node (.leaf 21) (.leaf 23) (.leaf 15)) (.node (.leaf 18) (.leaf 8) (.leaf 24)) (.node (.leaf 18) (.leaf 6) (.leaf 23))))
        (.node (.node (.node (.leaf 13) (.leaf 20) (.leaf 16)) (.node (.leaf 20) (.leaf 15) (.leaf 15)) (.node (.leaf 28) (.leaf 10) (.leaf 30))) (.node (.node (.leaf 15) (.leaf 20) (.leaf 8)) (.node (.leaf 19) (.leaf 11) (.leaf 24)) (.node (.leaf 23) (.leaf 6) (.leaf 27))) (.node (.node (.leaf 23) (.leaf 10) (.leaf 13)) (.node (.leaf 14) (.leaf 3) (.leaf 28)) (.node (.leaf 18) (.leaf 1) (.leaf 30))))
        (.node (.node (.node (.leaf 22) (.leaf 23) (.leaf 10)) (.node (.leaf 27) (.leaf 8) (.leaf 22)) (.node (.leaf 28) (.leaf 10) (.leaf 22))) (.node (.node (.leaf 15) (.leaf 14) (.leaf 12)) (.node (.leaf 13) (.leaf 7) (.leaf 23)) (.node (.leaf 18) (.leaf 14) (.leaf 23))) (.node (.node (.leaf 16) (.leaf 10) (.leaf 12)) (.node (.leaf 18) (.leaf 7) (.leaf 19)) (.node (.leaf 30) (.leaf 15) (.leaf 25)))))
      (.node
        (.node (.node (.node (.leaf 17) (.leaf 21) (.leaf 16)) (.node (.leaf 15) (.leaf 14) (.leaf 22)) (.node (.leaf 26) (.leaf 3) (.leaf 27))) (.node (.node (.leaf 12) (.leaf 15) (.leaf 15)) (.node (.leaf 23) (.leaf 20) (.leaf 20)) (.node (.leaf 23) (.leaf 6) (.leaf 15))) (.node (.node (.leaf 24) (.leaf 16) (.leaf 14)) (.node (.leaf 18) (.leaf 15) (.leaf 19)) (.node (.leaf 18) (.leaf 7) (.leaf 23))))
        (.node (.node (.node (.leaf 19) (.leaf 14) (.leaf 15)) (.node (.leaf 12) (.leaf 15) (.leaf 16)) (.node (.leaf 28) (.leaf 7) (.leaf 29))) (.node (.node (.leaf 16) (.leaf 10) (.leaf 10)) (.node (.leaf 18) (.leaf 9) (.leaf 23)) (.node (.leaf 17) (.leaf 11) (.leaf 23))) (.node (.node (.leaf 26) (.leaf 8) (.leaf 17)) (.node (.leaf 21) (.leaf 4) (.leaf 36)) (.node (.leaf 24) (.leaf 1) (.leaf 31))))
        (.node (.node (.node (.leaf 23) (.leaf 17) (.leaf 14)) (.node (.leaf 12) (.leaf 8) (.leaf 19)) (.node (.leaf 27) (.leaf 3) (.leaf 35))) (.node (.node (.leaf 23) (.leaf 13) (.leaf 11)) (.node (.leaf 14) (.leaf 11) (.leaf 22)) (.node (.leaf 24) (.leaf 9) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12) (.leaf 25)) (.node (.leaf 20) (.leaf 3) (.leaf 33))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 16) (.leaf 22)) (.node (.leaf 18) (.leaf 12) (.leaf 23)) (.node (.leaf 26) (.leaf 5) (.leaf 25))) (.node (.node (.leaf 20) (.leaf 5) (.leaf 11)) (.node (.leaf 17) (.leaf 10) (.leaf 18)) (.node (.leaf 19) (.leaf 6) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18) (.leaf 22)) (.node (.leaf 19) (.leaf 4) (.leaf 23)) (.node (.leaf 17) (.leaf 10) (.leaf 21))))
        (.node (.node (.node (.leaf 17) (.leaf 12) (.leaf 27)) (.node (.leaf 17) (.leaf 26) (.leaf 24)) (.node (.leaf 22) (.leaf 11) (.leaf 31))) (.node (.node (.leaf 18) (.leaf 19) (.leaf 10)) (.node (.leaf 13) (.leaf 9) (.leaf 17)) (.node (.leaf 14) (.leaf 20) (.leaf 20))) (.node (.node (.leaf 26) (.leaf 10) (.leaf 17)) (.node (.leaf 12) (.leaf 14) (.leaf 25)) (.node (.leaf 23) (.leaf 5) (.leaf 30))))
        (.node (.node (.node (.leaf 20) (.leaf 19) (.leaf 23)) (.node (.leaf 13) (.leaf 15) (.leaf 25)) (.node (.leaf 34) (.leaf 8) (.leaf 27))) (.node (.node (.leaf 17) (.leaf 10) (.leaf 14)) (.node (.leaf 15) (.leaf 5) (.leaf 30)) (.node (.leaf 20) (.leaf 6) (.leaf 22))) (.node (.node (.leaf 18) (.leaf 20) (.leaf 15)) (.node (.leaf 15) (.leaf 6) (.leaf 22)) (.node (.leaf 24) (.leaf 17) (.leaf 28)))))
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 19) (.leaf 24)) (.node (.leaf 22) (.leaf 11) (.leaf 22)) (.node (.leaf 27) (.leaf 10) (.leaf 33))) (.node (.node (.leaf 13) (.leaf 14) (.leaf 17)) (.node (.leaf 27) (.leaf 17) (.leaf 19)) (.node (.leaf 18) (.leaf 14) (.leaf 19))) (.node (.node (.leaf 23) (.leaf 27) (.leaf 10)) (.node (.leaf 20) (.leaf 7) (.leaf 26)) (.node (.leaf 26) (.leaf 7) (.leaf 20))))
        (.node (.node (.node (.leaf 15) (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 12) (.leaf 18)) (.node (.leaf 23) (.leaf 8) (.leaf 26))) (.node (.node (.leaf 14) (.leaf 18) (.leaf 15)) (.node (.leaf 23) (.leaf 7) (.leaf 24)) (.node (.leaf 24) (.leaf 9) (.leaf 19))) (.node (.node (.leaf 27) (.leaf 13) (.leaf 17)) (.node (.leaf 14) (.leaf 7) (.leaf 26)) (.node (.leaf 19) (.leaf 3) (.leaf 26))))
        (.node (.node (.node (.leaf 22) (.leaf 20) (.leaf 13)) (.node (.leaf 19) (.leaf 11) (.leaf 30)) (.node (.leaf 25) (.leaf 15) (.leaf 23))) (.node (.node (.leaf 14) (.leaf 6) (.leaf 15)) (.node (.leaf 16) (.leaf 5) (.leaf 31)) (.node (.leaf 22) (.leaf 11) (.leaf 17))) (.node (.node (.leaf 25) (.leaf 10) (.leaf 17)) (.node (.leaf 14) (.leaf 7) (.leaf 21)) (.node (.leaf 27) (.leaf 10) (.leaf 26)))))
      (.node
        (.node (.node (.node (.leaf 23) (.leaf 18) (.leaf 16)) (.node (.leaf 12) (.leaf 16) (.leaf 19)) (.node (.leaf 24) (.leaf 4) (.leaf 21))) (.node (.node (.leaf 17) (.leaf 9) (.leaf 10)) (.node (.leaf 28) (.leaf 15) (.leaf 20)) (.node (.leaf 27) (.leaf 6) (.leaf 15))) (.node (.node (.leaf 28) (.leaf 12) (.leaf 12)) (.node (.leaf 19) (.leaf 12) (.leaf 26)) (.node (.leaf 20) (.leaf 11) (.leaf 23))))
        (.node (.node (.node (.leaf 19) (.leaf 14) (.leaf 19)) (.node (.leaf 14) (.leaf 18) (.leaf 16)) (.node (.leaf 22) (.leaf 5) (.leaf 36))) (.node (.node (.leaf 16) (.leaf 12) (.leaf 12)) (.node (.leaf 14) (.leaf 10) (.leaf 27)) (.node (.leaf 25) (.leaf 19) (.leaf 22))) (.node (.node (.leaf 22) (.leaf 18) (.leaf 18)) (.node (.leaf 11) (.leaf 6) (.leaf 35)) (.node (.leaf 25) (.leaf 6) (.leaf 31))))
        (.node (.node (.node (.leaf 23) (.leaf 17) (.leaf 19)) (.node (.leaf 23) (.leaf 17) (.leaf 18)) (.node (.leaf 30) (.leaf 4) (.leaf 30))) (.node (.node (.leaf 22) (.leaf 19) (.leaf 10)) (.node (.leaf 18) (.leaf 11) (.leaf 30)) (.node (.leaf 28) (.leaf 6) (.leaf 15))) (.node (.node (.leaf 27) (.leaf 17) (.leaf 15)) (.node (.leaf 18) (.leaf 14) (.leaf 31)) (.node (.leaf 31) (.leaf 10) (.leaf 36))))))
def tropV9_t0 : TriTree := TriTree.node tropV9_0 tropV9_1 tropV9_2
def tropV9_t1 : TriTree := TriTree.node tropV9_3 tropV9_4 tropV9_5
def tropV9_t2 : TriTree := TriTree.node tropV9_6 tropV9_7 tropV9_8
/-- Certified `m = 9` (`6,561`-state) Tropical potential tree for `p/q = 4/9`. -/
def tropTree_m9 : TriTree := TriTree.node tropV9_t0 tropV9_t1 tropV9_t2
private def tropW9_0 : TriTree :=
  .node
    (.node
      (.node
        (.node (.node (.node (.leaf 16) (.leaf 12) (.leaf 17)) (.node (.leaf 12) (.leaf 11) (.leaf 17)) (.node (.leaf 20) (.leaf 5) (.leaf 20))) (.node (.node (.leaf 15) (.leaf 8) (.leaf 9)) (.node (.leaf 16) (.leaf 9) (.leaf 20)) (.node (.leaf 16) (.leaf 5) (.leaf 14))) (.node (.node (.leaf 19) (.leaf 13) (.leaf 15)) (.node (.leaf 13) (.leaf 9) (.leaf 21)) (.node (.leaf 18) (.leaf 13) (.leaf 17))))
        (.node (.node (.node (.leaf 11) (.leaf 14) (.leaf 18)) (.node (.leaf 13) (.leaf 18) (.leaf 17)) (.node (.leaf 22) (.leaf 9) (.leaf 26))) (.node (.node (.leaf 10) (.leaf 8) (.leaf 16)) (.node (.leaf 17) (.leaf 17) (.leaf 17)) (.node (.leaf 16) (.leaf 13) (.leaf 21))) (.node (.node (.leaf 30) (.leaf 7) (.leaf 19)) (.node (.leaf 11) (.leaf 7) (.leaf 24)) (.node (.leaf 29) (.leaf 3) (.leaf 29))))
        (.node (.node (.node (.leaf 17) (.leaf 25) (.leaf 13)) (.node (.leaf 12) (.leaf 10) (.leaf 18)) (.node (.leaf 34) (.leaf 6) (.leaf 21))) (.node (.node (.leaf 14) (.leaf 13) (.leaf 18)) (.node (.leaf 13) (.leaf 3) (.leaf 32)) (.node (.leaf 19) (.leaf 7) (.leaf 22))) (.node (.node (.leaf 16) (.leaf 13) (.leaf 11)) (.node (.leaf 18) (.leaf 4) (.leaf 29)) (.node (.leaf 21) (.leaf 7) (.leaf 33)))))
      (.node
        (.node (.node (.node (.leaf 13) (.leaf 20) (.leaf 26)) (.node (.leaf 13) (.leaf 12) (.leaf 16)) (.node (.leaf 27) (.leaf 13) (.leaf 21))) (.node (.node (.leaf 17) (.leaf 14) (.leaf 9)) (.node (.leaf 18) (.leaf 9) (.leaf 19)) (.node (.leaf 15) (.leaf 6) (.leaf 21))) (.node (.node (.leaf 17) (.leaf 17) (.leaf 11)) (.node (.leaf 21) (.leaf 6) (.leaf 20)) (.node (.leaf 22) (.leaf 10) (.leaf 25))))
        (.node (.node (.node (.leaf 12) (.leaf 16) (.leaf 18)) (.node (.leaf 12) (.leaf 12) (.leaf 23)) (.node (.leaf 22) (.leaf 5) (.leaf 30))) (.node (.node (.leaf 17) (.leaf 13) (.leaf 12)) (.node (.leaf 16) (.leaf 10) (.leaf 18)) (.node (.leaf 18) (.leaf 8) (.leaf 26))) (.node (.node (.leaf 26) (.leaf 9) (.leaf 16)) (.node (.leaf 12) (.leaf 4) (.leaf 30)) (.node (.leaf 16) (.leaf 5) (.leaf 26))))
        (.node (.node (.node (.leaf 22) (.leaf 24) (.leaf 14)) (.node (.leaf 17) (.leaf 9) (.leaf 21)) (.node (.leaf 25) (.leaf 7) (.leaf 20))) (.node (.node (.leaf 11) (.leaf 10) (.leaf 12)) (.node (.leaf 15) (.leaf 7) (.leaf 22)) (.node (.leaf 16) (.leaf 17) (.leaf 16))) (.node (.node (.leaf 18) (.leaf 8) (.leaf 12)) (.node (.leaf 16) (.leaf 5) (.leaf 25)) (.node (.leaf 28) (.leaf 6) (.leaf 26)))))
      (.node
        (.node (.node (.node (.leaf 25) (.leaf 13) (.leaf 21)) (.node (.leaf 13) (.leaf 21) (.leaf 17)) (.node (.leaf 26) (.leaf 6) (.leaf 22))) (.node (.node (.leaf 15) (.leaf 8) (.leaf 9)) (.node (.leaf 21) (.leaf 11) (.leaf 19)) (.node (.leaf 18) (.leaf 3) (.leaf 14))) (.node (.node (.leaf 23) (.leaf 21) (.leaf 15)) (.node (.leaf 14) (.leaf 10) (.leaf 22)) (.node (.leaf 15) (.leaf 6) (.leaf 29))))
        (.node (.node (.node (.leaf 18) (.leaf 13) (.leaf 11)) (.node (.leaf 11) (.leaf 19) (.leaf 17)) (.node (.leaf 22) (.leaf 7) (.leaf 34))) (.node (.node (.leaf 15) (.leaf 8) (.leaf 10)) (.node (.leaf 17) (.leaf 7) (.leaf 26)) (.node (.leaf 20) (.leaf 9) (.leaf 19))) (.node (.node (.leaf 23) (.leaf 12) (.leaf 14)) (.node (.leaf 11) (.leaf 6) (.leaf 27)) (.node (.leaf 21) (.leaf 8) (.leaf 25))))
        (.node (.node (.node (.leaf 24) (.leaf 16) (.leaf 15)) (.node (.leaf 18) (.leaf 7) (.leaf 18)) (.node (.leaf 33) (.leaf 2) (.leaf 27))) (.node (.node (.leaf 14) (.leaf 8) (.leaf 17)) (.node (.leaf 17) (.leaf 13) (.leaf 20)) (.node (.leaf 23) (.leaf 10) (.leaf 15))) (.node (.node (.leaf 18) (.leaf 10) (.leaf 10)) (.node (.leaf 15) (.leaf 6) (.leaf 33)) (.node (.leaf 24) (.leaf 9) (.leaf 28))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 17) (.leaf 18)) (.node (.leaf 14) (.leaf 10) (.leaf 15)) (.node (.leaf 21) (.leaf 7) (.leaf 22))) (.node (.node (.leaf 19) (.leaf 9) (.leaf 11)) (.node (.leaf 18) (.leaf 11) (.leaf 16)) (.node (.leaf 21) (.leaf 7) (.leaf 14))) (.node (.node (.leaf 17) (.leaf 12) (.leaf 16)) (.node (.leaf 16) (.leaf 6) (.leaf 21)) (.node (.leaf 15) (.leaf 7) (.leaf 18))))
        (.node (.node (.node (.leaf 11) (.leaf 13) (.leaf 22)) (.node (.leaf 12) (.leaf 13) (.leaf 17)) (.node (.leaf 22) (.leaf 16) (.leaf 27))) (.node (.node (.leaf 10) (.leaf 14) (.leaf 9)) (.node (.leaf 15) (.leaf 10) (.leaf 21)) (.node (.leaf 14) (.leaf 11) (.leaf 16))) (.node (.node (.leaf 26) (.leaf 9) (.leaf 24)) (.node (.leaf 8) (.leaf 12) (.leaf 25)) (.node (.leaf 21) (.leaf 6) (.leaf 34))))
        (.node (.node (.node (.leaf 15) (.leaf 18) (.leaf 12)) (.node (.leaf 13) (.leaf 9) (.leaf 22)) (.node (.leaf 28) (.leaf 9) (.leaf 26))) (.node (.node (.leaf 12) (.leaf 8) (.leaf 13)) (.node (.leaf 12) (.leaf 6) (.leaf 23)) (.node (.leaf 17) (.leaf 6) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 12) (.leaf 11)) (.node (.leaf 15) (.leaf 3) (.leaf 23)) (.node (.leaf 19) (.leaf 4) (.leaf 30)))))
      (.node
        (.node (.node (.node (.leaf 17) (.leaf 16) (.leaf 19)) (.node (.leaf 16) (.leaf 14) (.leaf 19)) (.node (.leaf 28) (.leaf 7) (.leaf 22))) (.node (.node (.leaf 16) (.leaf 12) (.leaf 7)) (.node (.leaf 22) (.leaf 12) (.leaf 17)) (.node (.leaf 15) (.leaf 13) (.leaf 19))) (.node (.node (.leaf 20) (.leaf 17) (.leaf 13)) (.node (.leaf 18) (.leaf 5) (.leaf 26)) (.node (.leaf 17) (.leaf 10) (.leaf 20))))
        (.node (.node (.node (.leaf 17) (.leaf 15) (.leaf 15)) (.node (.leaf 21) (.leaf 17) (.leaf 19)) (.node (.leaf 22) (.leaf 10) (.leaf 33))) (.node (.node (.leaf 10) (.leaf 16) (.leaf 11)) (.node (.leaf 19) (.leaf 11) (.leaf 19)) (.node (.leaf 22) (.leaf 11) (.leaf 23))) (.node (.node (.leaf 20) (.leaf 13) (.leaf 14)) (.node (.leaf 10) (.leaf 4) (.leaf 26)) (.node (.leaf 18) (.leaf 1) (.leaf 25))))
        (.node (.node (.node (.leaf 17) (.leaf 21) (.leaf 11)) (.node (.leaf 20) (.leaf 11) (.leaf 22)) (.node (.leaf 28) (.leaf 5) (.leaf 21))) (.node (.node (.leaf 14) (.leaf 10) (.leaf 10)) (.node (.leaf 14) (.leaf 6) (.leaf 22)) (.node (.leaf 20) (.leaf 9) (.leaf 21))) (.node (.node (.leaf 14) (.leaf 11) (.leaf 18)) (.node (.leaf 15) (.leaf 7) (.leaf 20)) (.node (.leaf 25) (.leaf 12) (.leaf 21)))))
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 17) (.leaf 18)) (.node (.leaf 13) (.leaf 18) (.leaf 17)) (.node (.leaf 24) (.leaf 2) (.leaf 22))) (.node (.node (.leaf 14) (.leaf 9) (.leaf 17)) (.node (.leaf 22) (.leaf 20) (.leaf 15)) (.node (.leaf 18) (.leaf 6) (.leaf 14))) (.node (.node (.leaf 21) (.leaf 18) (.leaf 13)) (.node (.leaf 18) (.leaf 9) (.leaf 19)) (.node (.leaf 21) (.leaf 9) (.leaf 21))))
        (.node (.node (.node (.leaf 14) (.leaf 17) (.leaf 14)) (.node (.leaf 14) (.leaf 15) (.leaf 13)) (.node (.leaf 24) (.leaf 6) (.leaf 30))) (.node (.node (.leaf 18) (.leaf 13) (.leaf 11)) (.node (.leaf 16) (.leaf 11) (.leaf 20)) (.node (.leaf 14) (.leaf 11) (.leaf 17))) (.node (.node (.leaf 20) (.leaf 10) (.leaf 14)) (.node (.leaf 14) (.leaf 7) (.leaf 31)) (.node (.leaf 22) (.leaf 2) (.leaf 30))))
        (.node (.node (.node (.leaf 26) (.leaf 18) (.leaf 13)) (.node (.leaf 13) (.leaf 7) (.leaf 16)) (.node (.leaf 24) (.leaf 4) (.leaf 28))) (.node (.node (.leaf 16) (.leaf 14) (.leaf 9)) (.node (.leaf 10) (.leaf 7) (.leaf 22)) (.node (.leaf 21) (.leaf 10) (.leaf 16))) (.node (.node (.leaf 22) (.leaf 12) (.leaf 10)) (.node (.leaf 11) (.leaf 13) (.leaf 24)) (.node (.leaf 21) (.leaf 2) (.leaf 35))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 15) (.leaf 21)) (.node (.leaf 13) (.leaf 10) (.leaf 21)) (.node (.leaf 19) (.leaf 9) (.leaf 22))) (.node (.node (.leaf 24) (.leaf 6) (.leaf 10)) (.node (.leaf 16) (.leaf 10) (.leaf 19)) (.node (.leaf 18) (.leaf 6) (.leaf 12))) (.node (.node (.leaf 17) (.leaf 12) (.leaf 15)) (.node (.leaf 12) (.leaf 5) (.leaf 19)) (.node (.leaf 17) (.leaf 11) (.leaf 19))))
        (.node (.node (.node (.leaf 14) (.leaf 12) (.leaf 22)) (.node (.leaf 14) (.leaf 17) (.leaf 20)) (.node (.leaf 17) (.leaf 9) (.leaf 29))) (.node (.node (.leaf 12) (.leaf 13) (.leaf 11)) (.node (.leaf 13) (.leaf 11) (.leaf 18)) (.node (.leaf 16) (.leaf 17) (.leaf 20))) (.node (.node (.leaf 27) (.leaf 8) (.leaf 18)) (.node (.leaf 13) (.leaf 7) (.leaf 26)) (.node (.leaf 22) (.leaf 3) (.leaf 34))))
        (.node (.node (.node (.leaf 21) (.leaf 22) (.leaf 21)) (.node (.leaf 17) (.leaf 17) (.leaf 22)) (.node (.leaf 32) (.leaf 4) (.leaf 24))) (.node (.node (.leaf 13) (.leaf 8) (.leaf 11)) (.node (.leaf 13) (.leaf 3) (.leaf 25)) (.node (.leaf 18) (.leaf 9) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 21) (.leaf 17)) (.node (.leaf 14) (.leaf 6) (.leaf 23)) (.node (.leaf 22) (.leaf 10) (.leaf 29)))))
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 19) (.leaf 26)) (.node (.leaf 15) (.leaf 9) (.leaf 25)) (.node (.leaf 25) (.leaf 4) (.leaf 24))) (.node (.node (.leaf 14) (.leaf 10) (.leaf 10)) (.node (.leaf 22) (.leaf 14) (.leaf 18)) (.node (.leaf 18) (.leaf 7) (.leaf 15))) (.node (.node (.leaf 25) (.leaf 20) (.leaf 9)) (.node (.leaf 22) (.leaf 7) (.leaf 23)) (.node (.leaf 17) (.leaf 6) (.leaf 24))))
        (.node (.node (.node (.leaf 15) (.leaf 14) (.leaf 13)) (.node (.leaf 18) (.leaf 15) (.leaf 18)) (.node (.leaf 21) (.leaf 10) (.leaf 24))) (.node (.node (.leaf 19) (.leaf 15) (.leaf 13)) (.node (.leaf 25) (.leaf 10) (.leaf 21)) (.node (.leaf 22) (.leaf 10) (.leaf 21))) (.node (.node (.leaf 26) (.leaf 7) (.leaf 18)) (.node (.leaf 10) (.leaf 2) (.leaf 27)) (.node (.leaf 16) (.leaf 0) (.leaf 27))))
        (.node (.node (.node (.leaf 18) (.leaf 20) (.leaf 14)) (.node (.leaf 15) (.leaf 11) (.leaf 24)) (.node (.leaf 22) (.leaf 8) (.leaf 20))) (.node (.node (.leaf 13) (.leaf 7) (.leaf 11)) (.node (.leaf 18) (.leaf 9) (.leaf 25)) (.node (.leaf 25) (.leaf 11) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 10) (.leaf 14)) (.node (.leaf 14) (.leaf 6) (.leaf 22)) (.node (.leaf 30) (.leaf 7) (.leaf 26)))))
      (.node
        (.node (.node (.node (.leaf 22) (.leaf 16) (.leaf 19)) (.node (.leaf 10) (.leaf 13) (.leaf 17)) (.node (.leaf 21) (.leaf 6) (.leaf 18))) (.node (.node (.leaf 14) (.leaf 6) (.leaf 10)) (.node (.leaf 23) (.leaf 18) (.leaf 21)) (.node (.leaf 20) (.leaf 2) (.leaf 13))) (.node (.node (.leaf 29) (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 16) (.leaf 19)) (.node (.leaf 18) (.leaf 4) (.leaf 22))))
        (.node (.node (.node (.leaf 16) (.leaf 9) (.leaf 13)) (.node (.leaf 14) (.leaf 19) (.leaf 19)) (.node (.leaf 26) (.leaf 9) (.leaf 36))) (.node (.node (.leaf 13) (.leaf 10) (.leaf 13)) (.node (.leaf 15) (.leaf 10) (.leaf 26)) (.node (.leaf 16) (.leaf 14) (.leaf 18))) (.node (.node (.leaf 21) (.leaf 9) (.leaf 11)) (.node (.leaf 12) (.leaf 11) (.leaf 29)) (.node (.leaf 22) (.leaf 2) (.leaf 33))))
        (.node (.node (.node (.leaf 19) (.leaf 14) (.leaf 15)) (.node (.leaf 17) (.leaf 10) (.leaf 15)) (.node (.leaf 26) (.leaf 2) (.leaf 26))) (.node (.node (.leaf 15) (.leaf 12) (.leaf 12)) (.node (.leaf 11) (.leaf 8) (.leaf 22)) (.node (.leaf 28) (.leaf 7) (.leaf 15))) (.node (.node (.leaf 22) (.leaf 14) (.leaf 13)) (.node (.leaf 11) (.leaf 7) (.leaf 25)) (.node (.leaf 29) (.leaf 3) (.leaf 36))))))
private def tropW9_1 : TriTree :=
  .node
    (.node
      (.node
        (.node (.node (.node (.leaf 15) (.leaf 13) (.leaf 16)) (.node (.leaf 17) (.leaf 8) (.leaf 18)) (.node (.leaf 21) (.leaf 4) (.leaf 23))) (.node (.node (.leaf 18) (.leaf 7) (.leaf 10)) (.node (.leaf 14) (.leaf 10) (.leaf 25)) (.node (.leaf 17) (.leaf 9) (.leaf 14))) (.node (.node (.leaf 16) (.leaf 17) (.leaf 17)) (.node (.leaf 14) (.leaf 10) (.leaf 21)) (.node (.leaf 18) (.leaf 14) (.leaf 17))))
        (.node (.node (.node (.leaf 14) (.leaf 13) (.leaf 17)) (.node (.leaf 12) (.leaf 15) (.leaf 17)) (.node (.leaf 21) (.leaf 11) (.leaf 24))) (.node (.node (.leaf 10) (.leaf 10) (.leaf 14)) (.node (.leaf 14) (.leaf 14) (.leaf 19)) (.node (.leaf 15) (.leaf 18) (.leaf 25))) (.node (.node (.leaf 27) (.leaf 11) (.leaf 22)) (.node (.leaf 9) (.leaf 5) (.leaf 22)) (.node (.leaf 24) (.leaf 6) (.leaf 30))))
        (.node (.node (.node (.leaf 18) (.leaf 22) (.leaf 18)) (.node (.leaf 15) (.leaf 9) (.leaf 17)) (.node (.leaf 31) (.leaf 2) (.leaf 21))) (.node (.node (.leaf 17) (.leaf 9) (.leaf 20)) (.node (.leaf 17) (.leaf 6) (.leaf 30)) (.node (.leaf 16) (.leaf 3) (.leaf 20))) (.node (.node (.leaf 16) (.leaf 18) (.leaf 10)) (.node (.leaf 18) (.leaf 2) (.leaf 25)) (.node (.leaf 25) (.leaf 9) (.leaf 34)))))
      (.node
        (.node (.node (.node (.leaf 15) (.leaf 25) (.leaf 23)) (.node (.leaf 14) (.leaf 14) (.leaf 18)) (.node (.leaf 30) (.leaf 8) (.leaf 26))) (.node (.node (.leaf 18) (.leaf 9) (.leaf 9)) (.node (.leaf 17) (.leaf 8) (.leaf 16)) (.node (.leaf 17) (.leaf 4) (.leaf 16))) (.node (.node (.leaf 19) (.leaf 15) (.leaf 11)) (.node (.leaf 22) (.leaf 6) (.leaf 21)) (.node (.leaf 20) (.leaf 13) (.leaf 22))))
        (.node (.node (.node (.leaf 14) (.leaf 18) (.leaf 21)) (.node (.leaf 14) (.leaf 13) (.leaf 17)) (.node (.leaf 21) (.leaf 6) (.leaf 26))) (.node (.node (.leaf 14) (.leaf 14) (.leaf 15)) (.node (.leaf 18) (.leaf 13) (.leaf 20)) (.node (.leaf 17) (.leaf 10) (.leaf 28))) (.node (.node (.leaf 23) (.leaf 7) (.leaf 14)) (.node (.leaf 16) (.leaf 4) (.leaf 29)) (.node (.leaf 16) (.leaf 3) (.leaf 29))))
        (.node (.node (.node (.leaf 21) (.leaf 20) (.leaf 14)) (.node (.leaf 19) (.leaf 10) (.leaf 26)) (.node (.leaf 24) (.leaf 5) (.leaf 21))) (.node (.node (.leaf 13) (.leaf 13) (.leaf 16)) (.node (.leaf 13) (.leaf 3) (.leaf 26)) (.node (.leaf 18) (.leaf 14) (.leaf 13))) (.node (.node (.leaf 15) (.leaf 10) (.leaf 10)) (.node (.leaf 18) (.leaf 9) (.leaf 22)) (.node (.leaf 32) (.leaf 5) (.leaf 23)))))
      (.node
        (.node (.node (.node (.leaf 22) (.leaf 14) (.leaf 17)) (.node (.leaf 10) (.leaf 16) (.leaf 18)) (.node (.leaf 29) (.leaf 9) (.leaf 23))) (.node (.node (.leaf 11) (.leaf 10) (.leaf 11)) (.node (.leaf 26) (.leaf 13) (.leaf 18)) (.node (.leaf 16) (.leaf 6) (.leaf 15))) (.node (.node (.leaf 21) (.leaf 17) (.leaf 11)) (.node (.leaf 12) (.leaf 9) (.leaf 25)) (.node (.leaf 19) (.leaf 4) (.leaf 24))))
        (.node (.node (.node (.leaf 21) (.leaf 11) (.leaf 12)) (.node (.leaf 11) (.leaf 21) (.leaf 15)) (.node (.leaf 20) (.leaf 3) (.leaf 31))) (.node (.node (.leaf 13) (.leaf 7) (.leaf 7)) (.node (.leaf 18) (.leaf 6) (.leaf 23)) (.node (.leaf 21) (.leaf 8) (.leaf 16))) (.node (.node (.leaf 18) (.leaf 17) (.leaf 14)) (.node (.leaf 14) (.leaf 6) (.leaf 27)) (.node (.leaf 18) (.leaf 6) (.leaf 25))))
        (.node (.node (.node (.leaf 26) (.leaf 14) (.leaf 11)) (.node (.leaf 16) (.leaf 9) (.leaf 21)) (.node (.leaf 30) (.leaf 3) (.leaf 30))) (.node (.node (.leaf 14) (.leaf 10) (.leaf 14)) (.node (.leaf 14) (.leaf 8) (.leaf 23)) (.node (.leaf 21) (.leaf 13) (.leaf 19))) (.node (.node (.leaf 17) (.leaf 12) (.leaf 11)) (.node (.leaf 17) (.leaf 4) (.leaf 30)) (.node (.leaf 22) (.leaf 6) (.leaf 30))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 17) (.leaf 14) (.leaf 19)) (.node (.leaf 10) (.leaf 13) (.leaf 14)) (.node (.leaf 25) (.leaf 6) (.leaf 20))) (.node (.node (.leaf 22) (.leaf 7) (.leaf 9)) (.node (.leaf 21) (.leaf 8) (.leaf 18)) (.node (.leaf 17) (.leaf 3) (.leaf 13))) (.node (.node (.leaf 18) (.leaf 15) (.leaf 18)) (.node (.leaf 13) (.leaf 10) (.leaf 25)) (.node (.leaf 19) (.leaf 7) (.leaf 16))))
        (.node (.node (.node (.leaf 14) (.leaf 17) (.leaf 17)) (.node (.leaf 15) (.leaf 14) (.leaf 19)) (.node (.leaf 22) (.leaf 14) (.leaf 24))) (.node (.node (.leaf 11) (.leaf 10) (.leaf 9)) (.node (.leaf 11) (.leaf 8) (.leaf 20)) (.node (.leaf 17) (.leaf 11) (.leaf 18))) (.node (.node (.leaf 23) (.leaf 10) (.leaf 22)) (.node (.leaf 8) (.leaf 8) (.leaf 26)) (.node (.leaf 26) (.leaf 9) (.leaf 36))))
        (.node (.node (.node (.leaf 19) (.leaf 17) (.leaf 13)) (.node (.leaf 14) (.leaf 11) (.leaf 18)) (.node (.leaf 26) (.leaf 8) (.leaf 29))) (.node (.node (.leaf 10) (.leaf 9) (.leaf 18)) (.node (.leaf 15) (.leaf 9) (.leaf 26)) (.node (.leaf 18) (.leaf 4) (.leaf 16))) (.node (.node (.leaf 21) (.leaf 14) (.leaf 11)) (.node (.leaf 17) (.leaf 6) (.leaf 26)) (.node (.leaf 20) (.leaf 5) (.leaf 34)))))
      (.node
        (.node (.node (.node (.leaf 17) (.leaf 18) (.leaf 19)) (.node (.leaf 18) (.leaf 13) (.leaf 22)) (.node (.leaf 33) (.leaf 5) (.leaf 20))) (.node (.node (.leaf 14) (.leaf 16) (.leaf 7)) (.node (.leaf 18) (.leaf 14) (.leaf 18)) (.node (.leaf 15) (.leaf 8) (.leaf 15))) (.node (.node (.leaf 22) (.leaf 19) (.leaf 12)) (.node (.leaf 15) (.leaf 9) (.leaf 29)) (.node (.leaf 16) (.leaf 7) (.leaf 20))))
        (.node (.node (.node (.leaf 14) (.leaf 13) (.leaf 18)) (.node (.leaf 16) (.leaf 14) (.leaf 16)) (.node (.leaf 21) (.leaf 13) (.leaf 30))) (.node (.node (.leaf 12) (.leaf 18) (.leaf 11)) (.node (.leaf 22) (.leaf 8) (.leaf 20)) (.node (.leaf 17) (.leaf 8) (.leaf 21))) (.node (.node (.leaf 21) (.leaf 10) (.leaf 12)) (.node (.leaf 9) (.leaf 2) (.leaf 25)) (.node (.leaf 21) (.leaf 3) (.leaf 24))))
        (.node (.node (.node (.leaf 16) (.leaf 26) (.leaf 12)) (.node (.leaf 24) (.leaf 8) (.leaf 19)) (.node (.leaf 25) (.leaf 5) (.leaf 25))) (.node (.node (.leaf 13) (.leaf 7) (.leaf 11)) (.node (.leaf 12) (.leaf 4) (.leaf 20)) (.node (.leaf 22) (.leaf 8) (.leaf 20))) (.node (.node (.leaf 16) (.leaf 8) (.leaf 18)) (.node (.leaf 13) (.leaf 3) (.leaf 23)) (.node (.leaf 23) (.leaf 8) (.leaf 22)))))
      (.node
        (.node (.node (.node (.leaf 18) (.leaf 18) (.leaf 17)) (.node (.leaf 11) (.leaf 15) (.leaf 17)) (.node (.leaf 22) (.leaf 3) (.leaf 22))) (.node (.node (.leaf 14) (.leaf 12) (.leaf 14)) (.node (.leaf 19) (.leaf 16) (.leaf 15)) (.node (.leaf 19) (.leaf 9) (.leaf 17))) (.node (.node (.leaf 22) (.leaf 16) (.leaf 17)) (.node (.leaf 21) (.leaf 11) (.leaf 20)) (.node (.leaf 17) (.leaf 8) (.leaf 26))))
        (.node (.node (.node (.leaf 18) (.leaf 14) (.leaf 12)) (.node (.leaf 13) (.leaf 18) (.leaf 14)) (.node (.leaf 26) (.leaf 5) (.leaf 27))) (.node (.node (.leaf 20) (.leaf 9) (.leaf 8)) (.node (.leaf 15) (.leaf 9) (.leaf 22)) (.node (.leaf 18) (.leaf 14) (.leaf 18))) (.node (.node (.leaf 21) (.leaf 9) (.leaf 13)) (.node (.leaf 14) (.leaf 2) (.leaf 34)) (.node (.leaf 19) (.leaf 2) (.leaf 26))))
        (.node (.node (.node (.leaf 23) (.leaf 20) (.leaf 14)) (.node (.leaf 14) (.leaf 6) (.leaf 18)) (.node (.leaf 26) (.leaf 5) (.leaf 33))) (.node (.node (.leaf 18) (.leaf 10) (.leaf 10)) (.node (.leaf 11) (.leaf 6) (.leaf 21)) (.node (.leaf 22) (.leaf 8) (.leaf 15))) (.node (.node (.leaf 17) (.leaf 14) (.leaf 10)) (.node (.leaf 9) (.leaf 8) (.leaf 26)) (.node (.leaf 22) (.leaf 3) (.leaf 36))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 21) (.leaf 11) (.leaf 25)) (.node (.leaf 17) (.leaf 9) (.leaf 18)) (.node (.leaf 20) (.leaf 6) (.leaf 21))) (.node (.node (.leaf 22) (.leaf 8) (.leaf 13)) (.node (.leaf 18) (.leaf 13) (.leaf 22)) (.node (.leaf 16) (.leaf 5) (.leaf 14))) (.node (.node (.leaf 16) (.leaf 14) (.leaf 14)) (.node (.leaf 17) (.leaf 6) (.leaf 20)) (.node (.leaf 15) (.leaf 14) (.leaf 21))))
        (.node (.node (.node (.leaf 14) (.leaf 13) (.leaf 20)) (.node (.leaf 13) (.leaf 18) (.leaf 24)) (.node (.leaf 19) (.leaf 7) (.leaf 25))) (.node (.node (.leaf 12) (.leaf 17) (.leaf 14)) (.node (.leaf 14) (.leaf 14) (.leaf 17)) (.node (.leaf 13) (.leaf 15) (.leaf 22))) (.node (.node (.leaf 30) (.leaf 10) (.leaf 17)) (.node (.leaf 11) (.leaf 5) (.leaf 25)) (.node (.leaf 20) (.leaf 4) (.leaf 31))))
        (.node (.node (.node (.leaf 17) (.leaf 18) (.leaf 16)) (.node (.leaf 14) (.leaf 14) (.leaf 21)) (.node (.leaf 28) (.leaf 9) (.leaf 23))) (.node (.node (.leaf 11) (.leaf 9) (.leaf 13)) (.node (.leaf 13) (.leaf 6) (.leaf 27)) (.node (.leaf 16) (.leaf 6) (.leaf 19))) (.node (.node (.leaf 18) (.leaf 16) (.leaf 14)) (.node (.leaf 12) (.leaf 9) (.leaf 21)) (.node (.leaf 22) (.leaf 10) (.leaf 30)))))
      (.node
        (.node (.node (.node (.leaf 16) (.leaf 22) (.leaf 25)) (.node (.leaf 13) (.leaf 11) (.leaf 22)) (.node (.leaf 24) (.leaf 6) (.leaf 26))) (.node (.node (.leaf 12) (.leaf 9) (.leaf 10)) (.node (.leaf 21) (.leaf 13) (.leaf 16)) (.node (.leaf 21) (.leaf 5) (.leaf 17))) (.node (.node (.leaf 22) (.leaf 24) (.leaf 8)) (.node (.leaf 17) (.leaf 3) (.leaf 21)) (.node (.leaf 19) (.leaf 4) (.leaf 18))))
        (.node (.node (.node (.leaf 11) (.leaf 12) (.leaf 13)) (.node (.leaf 15) (.leaf 10) (.leaf 21)) (.node (.leaf 19) (.leaf 8) (.leaf 26))) (.node (.node (.leaf 16) (.leaf 13) (.leaf 10)) (.node (.leaf 22) (.leaf 9) (.leaf 25)) (.node (.leaf 20) (.leaf 13) (.leaf 22))) (.node (.node (.leaf 29) (.leaf 11) (.leaf 21)) (.node (.leaf 13) (.leaf 3) (.leaf 30)) (.node (.leaf 18) (.leaf 0) (.leaf 24))))
        (.node (.node (.node (.leaf 20) (.leaf 18) (.leaf 13)) (.node (.leaf 18) (.leaf 13) (.leaf 26)) (.node (.leaf 26) (.leaf 10) (.leaf 20))) (.node (.node (.leaf 17) (.leaf 7) (.leaf 11)) (.node (.leaf 21) (.leaf 6) (.leaf 26)) (.node (.leaf 22) (.leaf 14) (.leaf 16))) (.node (.node (.leaf 18) (.leaf 13) (.leaf 18)) (.node (.leaf 13) (.leaf 5) (.leaf 20)) (.node (.leaf 25) (.leaf 5) (.leaf 29)))))
      (.node
        (.node (.node (.node (.leaf 17) (.leaf 14) (.leaf 16)) (.node (.leaf 9) (.leaf 14) (.leaf 15)) (.node (.leaf 22) (.leaf 5) (.leaf 19))) (.node (.node (.leaf 13) (.leaf 10) (.leaf 8)) (.node (.leaf 26) (.leaf 15) (.leaf 18)) (.node (.leaf 25) (.leaf 3) (.leaf 11))) (.node (.node (.leaf 24) (.leaf 14) (.leaf 10)) (.node (.leaf 18) (.leaf 14) (.leaf 22)) (.node (.leaf 18) (.leaf 9) (.leaf 20))))
        (.node (.node (.node (.leaf 15) (.leaf 11) (.leaf 17)) (.node (.leaf 17) (.leaf 22) (.leaf 16)) (.node (.leaf 23) (.leaf 6) (.leaf 32))) (.node (.node (.leaf 18) (.leaf 8) (.leaf 11)) (.node (.leaf 13) (.leaf 8) (.leaf 29)) (.node (.leaf 18) (.leaf 13) (.leaf 16))) (.node (.node (.leaf 25) (.leaf 11) (.leaf 12)) (.node (.leaf 13) (.leaf 8) (.leaf 34)) (.node (.leaf 21) (.leaf 5) (.leaf 30))))
        (.node (.node (.node (.leaf 21) (.leaf 18) (.leaf 13)) (.node (.leaf 18) (.leaf 10) (.leaf 19)) (.node (.leaf 27) (.leaf 1) (.leaf 24))) (.node (.node (.leaf 13) (.leaf 17) (.leaf 14)) (.node (.leaf 14) (.leaf 7) (.leaf 21)) (.node (.leaf 24) (.leaf 5) (.leaf 15))) (.node (.node (.leaf 20) (.leaf 13) (.leaf 11)) (.node (.leaf 12) (.leaf 5) (.leaf 27)) (.node (.leaf 25) (.leaf 4) (.leaf 31))))))
private def tropW9_2 : TriTree :=
  .node
    (.node
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 14) (.leaf 18)) (.node (.leaf 14) (.leaf 7) (.leaf 15)) (.node (.leaf 22) (.leaf 6) (.leaf 19))) (.node (.node (.leaf 17) (.leaf 9) (.leaf 9)) (.node (.leaf 19) (.leaf 10) (.leaf 22)) (.node (.leaf 17) (.leaf 7) (.leaf 12))) (.node (.node (.leaf 15) (.leaf 14) (.leaf 16)) (.node (.leaf 12) (.leaf 13) (.leaf 22)) (.node (.leaf 21) (.leaf 11) (.leaf 18))))
        (.node (.node (.node (.leaf 13) (.leaf 12) (.leaf 16)) (.node (.leaf 14) (.leaf 14) (.leaf 18)) (.node (.leaf 19) (.leaf 14) (.leaf 26))) (.node (.node (.leaf 12) (.leaf 9) (.leaf 12)) (.node (.leaf 13) (.leaf 12) (.leaf 16)) (.node (.leaf 17) (.leaf 15) (.leaf 22))) (.node (.node (.leaf 29) (.leaf 8) (.leaf 17)) (.node (.leaf 9) (.leaf 6) (.leaf 27)) (.node (.leaf 26) (.leaf 7) (.leaf 28))))
        (.node (.node (.node (.leaf 18) (.leaf 21) (.leaf 15)) (.node (.leaf 11) (.leaf 8) (.leaf 16)) (.node (.leaf 29) (.leaf 4) (.leaf 24))) (.node (.node (.leaf 14) (.leaf 10) (.leaf 16)) (.node (.leaf 15) (.leaf 7) (.leaf 28)) (.node (.leaf 15) (.leaf 4) (.leaf 25))) (.node (.node (.leaf 19) (.leaf 15) (.leaf 13)) (.node (.leaf 21) (.leaf 3) (.leaf 26)) (.node (.leaf 22) (.leaf 10) (.leaf 36)))))
      (.node
        (.node (.node (.node (.leaf 14) (.leaf 22) (.leaf 21)) (.node (.leaf 13) (.leaf 11) (.leaf 18)) (.node (.leaf 25) (.leaf 10) (.leaf 23))) (.node (.node (.leaf 21) (.leaf 11) (.leaf 10)) (.node (.leaf 16) (.leaf 10) (.leaf 15)) (.node (.leaf 18) (.leaf 5) (.leaf 18))) (.node (.node (.leaf 17) (.leaf 18) (.leaf 14)) (.node (.leaf 19) (.leaf 4) (.leaf 22)) (.node (.leaf 25) (.leaf 9) (.leaf 21))))
        (.node (.node (.node (.leaf 14) (.leaf 20) (.leaf 17)) (.node (.leaf 14) (.leaf 14) (.leaf 20)) (.node (.leaf 20) (.leaf 4) (.leaf 28))) (.node (.node (.leaf 14) (.leaf 11) (.leaf 9)) (.node (.leaf 17) (.leaf 11) (.leaf 22)) (.node (.leaf 17) (.leaf 9) (.leaf 24))) (.node (.node (.leaf 22) (.leaf 6) (.leaf 18)) (.node (.leaf 14) (.leaf 7) (.leaf 33)) (.node (.leaf 19) (.leaf 3) (.leaf 25))))
        (.node (.node (.node (.leaf 25) (.leaf 26) (.leaf 17)) (.node (.leaf 22) (.leaf 9) (.leaf 23)) (.node (.leaf 22) (.leaf 10) (.leaf 22))) (.node (.node (.leaf 15) (.leaf 10) (.leaf 15)) (.node (.leaf 18) (.leaf 4) (.leaf 24)) (.node (.leaf 17) (.leaf 12) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 9) (.leaf 11)) (.node (.leaf 20) (.leaf 6) (.leaf 21)) (.node (.leaf 30) (.leaf 5) (.leaf 25)))))
      (.node
        (.node (.node (.node (.leaf 20) (.leaf 13) (.leaf 18)) (.node (.leaf 11) (.leaf 18) (.leaf 21)) (.node (.leaf 25) (.leaf 6) (.leaf 19))) (.node (.node (.leaf 12) (.leaf 13) (.leaf 14)) (.node (.leaf 23) (.leaf 14) (.leaf 15)) (.node (.leaf 18) (.leaf 5) (.leaf 13))) (.node (.node (.leaf 26) (.leaf 18) (.leaf 12)) (.node (.leaf 13) (.leaf 7) (.leaf 22)) (.node (.leaf 16) (.leaf 5) (.leaf 26))))
        (.node (.node (.node (.leaf 16) (.leaf 14) (.leaf 15)) (.node (.leaf 10) (.leaf 22) (.leaf 14)) (.node (.leaf 21) (.leaf 4) (.leaf 29))) (.node (.node (.leaf 14) (.leaf 11) (.leaf 6)) (.node (.leaf 21) (.leaf 5) (.leaf 21)) (.node (.leaf 17) (.leaf 10) (.leaf 15))) (.node (.node (.leaf 20) (.leaf 14) (.leaf 13)) (.node (.leaf 15) (.leaf 9) (.leaf 30)) (.node (.leaf 20) (.leaf 4) (.leaf 26))))
        (.node (.node (.node (.leaf 28) (.leaf 17) (.leaf 12)) (.node (.leaf 14) (.leaf 10) (.leaf 17)) (.node (.leaf 29) (.leaf 5) (.leaf 25))) (.node (.node (.leaf 12) (.leaf 10) (.leaf 14)) (.node (.leaf 14) (.leaf 10) (.leaf 19)) (.node (.leaf 26) (.leaf 9) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 13) (.leaf 10)) (.node (.leaf 14) (.leaf 6) (.leaf 28)) (.node (.leaf 26) (.leaf 7) (.leaf 26))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 14) (.leaf 13) (.leaf 22)) (.node (.leaf 12) (.leaf 9) (.leaf 16)) (.node (.leaf 22) (.leaf 4) (.leaf 22))) (.node (.node (.leaf 17) (.leaf 6) (.leaf 7)) (.node (.leaf 17) (.leaf 7) (.leaf 17)) (.node (.leaf 18) (.leaf 4) (.leaf 17))) (.node (.node (.leaf 21) (.leaf 11) (.leaf 21)) (.node (.leaf 17) (.leaf 8) (.leaf 23)) (.node (.leaf 18) (.leaf 10) (.leaf 19))))
        (.node (.node (.node (.leaf 15) (.leaf 14) (.leaf 19)) (.node (.leaf 14) (.leaf 12) (.leaf 22)) (.node (.leaf 25) (.leaf 12) (.leaf 23))) (.node (.node (.leaf 13) (.leaf 12) (.leaf 10)) (.node (.leaf 12) (.leaf 10) (.leaf 19)) (.node (.leaf 15) (.leaf 14) (.leaf 17))) (.node (.node (.leaf 23) (.leaf 13) (.leaf 20)) (.node (.leaf 11) (.leaf 10) (.leaf 29)) (.node (.leaf 23) (.leaf 6) (.leaf 32))))
        (.node (.node (.node (.leaf 16) (.leaf 16) (.leaf 14)) (.node (.leaf 14) (.leaf 14) (.leaf 20)) (.node (.leaf 27) (.leaf 5) (.leaf 25))) (.node (.node (.leaf 11) (.leaf 10) (.leaf 15)) (.node (.leaf 11) (.leaf 6) (.leaf 25)) (.node (.leaf 21) (.leaf 5) (.leaf 18))) (.node (.node (.leaf 17) (.leaf 14) (.leaf 14)) (.node (.leaf 18) (.leaf 5) (.leaf 24)) (.node (.leaf 23) (.leaf 6) (.leaf 31)))))
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 17) (.leaf 22)) (.node (.leaf 20) (.leaf 17) (.leaf 17)) (.node (.leaf 30) (.leaf 10) (.leaf 21))) (.node (.node (.leaf 18) (.leaf 14) (.leaf 8)) (.node (.leaf 19) (.leaf 10) (.leaf 21)) (.node (.leaf 14) (.leaf 10) (.leaf 14))) (.node (.node (.leaf 19) (.leaf 22) (.leaf 11)) (.node (.leaf 15) (.leaf 6) (.leaf 24)) (.node (.leaf 18) (.leaf 6) (.leaf 20))))
        (.node (.node (.node (.leaf 13) (.leaf 18) (.leaf 16)) (.node (.leaf 18) (.leaf 13) (.leaf 14)) (.node (.leaf 25) (.leaf 9) (.leaf 29))) (.node (.node (.leaf 15) (.leaf 20) (.leaf 8)) (.node (.leaf 17) (.leaf 7) (.leaf 23)) (.node (.leaf 19) (.leaf 6) (.leaf 26))) (.node (.node (.leaf 22) (.leaf 10) (.leaf 13)) (.node (.leaf 10) (.leaf 2) (.leaf 24)) (.node (.leaf 18) (.leaf 1) (.leaf 26))))
        (.node (.node (.node (.leaf 18) (.leaf 23) (.leaf 10)) (.node (.leaf 22) (.leaf 8) (.leaf 21)) (.node (.leaf 26) (.leaf 6) (.leaf 22))) (.node (.node (.leaf 13) (.leaf 9) (.leaf 10)) (.node (.leaf 13) (.leaf 6) (.leaf 21)) (.node (.leaf 18) (.leaf 10) (.leaf 19))) (.node (.node (.leaf 15) (.leaf 8) (.leaf 12)) (.node (.leaf 18) (.leaf 5) (.leaf 19)) (.node (.leaf 26) (.leaf 10) (.leaf 24)))))
      (.node
        (.node (.node (.node (.leaf 16) (.leaf 21) (.leaf 16)) (.node (.leaf 12) (.leaf 13) (.leaf 18)) (.node (.leaf 26) (.leaf 3) (.leaf 25))) (.node (.node (.leaf 12) (.leaf 13) (.leaf 12)) (.node (.leaf 19) (.leaf 18) (.leaf 17)) (.node (.leaf 22) (.leaf 6) (.leaf 15))) (.node (.node (.leaf 20) (.leaf 14) (.leaf 14)) (.node (.leaf 17) (.leaf 14) (.leaf 18)) (.node (.leaf 18) (.leaf 5) (.leaf 23))))
        (.node (.node (.node (.leaf 15) (.leaf 14) (.leaf 13)) (.node (.leaf 12) (.leaf 15) (.leaf 16)) (.node (.leaf 28) (.leaf 6) (.leaf 29))) (.node (.node (.leaf 16) (.leaf 10) (.leaf 8)) (.node (.leaf 18) (.leaf 9) (.leaf 22)) (.node (.leaf 16) (.leaf 10) (.leaf 21))) (.node (.node (.leaf 22) (.leaf 8) (.leaf 17)) (.node (.leaf 17) (.leaf 4) (.leaf 33)) (.node (.leaf 20) (.leaf 1) (.leaf 28))))
        (.node (.node (.node (.leaf 21) (.leaf 17) (.leaf 13)) (.node (.leaf 12) (.leaf 8) (.leaf 18)) (.node (.leaf 25) (.leaf 3) (.leaf 30))) (.node (.node (.leaf 21) (.leaf 11) (.leaf 11)) (.node (.leaf 12) (.leaf 10) (.leaf 22)) (.node (.leaf 19) (.leaf 7) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 11) (.leaf 12)) (.node (.leaf 10) (.leaf 10) (.leaf 25)) (.node (.leaf 20) (.leaf 1) (.leaf 33))))))
    (.node
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 12) (.leaf 22)) (.node (.leaf 16) (.leaf 8) (.leaf 18)) (.node (.leaf 23) (.leaf 5) (.leaf 25))) (.node (.node (.leaf 20) (.leaf 5) (.leaf 9)) (.node (.leaf 17) (.leaf 9) (.leaf 17)) (.node (.leaf 17) (.leaf 5) (.leaf 15))) (.node (.node (.leaf 18) (.leaf 14) (.leaf 18)) (.node (.leaf 15) (.leaf 4) (.leaf 23)) (.node (.leaf 14) (.leaf 9) (.leaf 20))))
        (.node (.node (.node (.leaf 17) (.leaf 11) (.leaf 25)) (.node (.leaf 17) (.leaf 21) (.leaf 22)) (.node (.leaf 19) (.leaf 10) (.leaf 26))) (.node (.node (.leaf 15) (.leaf 14) (.leaf 10)) (.node (.leaf 12) (.leaf 9) (.leaf 16)) (.node (.leaf 14) (.leaf 18) (.leaf 18))) (.node (.node (.leaf 25) (.leaf 10) (.leaf 15)) (.node (.leaf 11) (.leaf 10) (.leaf 24)) (.node (.leaf 22) (.leaf 5) (.leaf 29))))
        (.node (.node (.node (.leaf 18) (.leaf 19) (.leaf 18)) (.node (.leaf 13) (.leaf 12) (.leaf 25)) (.node (.leaf 34) (.leaf 6) (.leaf 26))) (.node (.node (.leaf 14) (.leaf 9) (.leaf 14)) (.node (.leaf 14) (.leaf 5) (.leaf 30)) (.node (.leaf 18) (.leaf 5) (.leaf 22))) (.node (.node (.leaf 17) (.leaf 18) (.leaf 13)) (.node (.leaf 13) (.leaf 6) (.leaf 21)) (.node (.leaf 20) (.leaf 13) (.leaf 28)))))
      (.node
        (.node (.node (.node (.leaf 15) (.leaf 17) (.leaf 23)) (.node (.leaf 18) (.leaf 9) (.leaf 20)) (.node (.leaf 26) (.leaf 6) (.leaf 29))) (.node (.node (.leaf 13) (.leaf 9) (.leaf 13)) (.node (.leaf 25) (.leaf 17) (.leaf 18)) (.node (.leaf 18) (.leaf 10) (.leaf 16))) (.node (.node (.leaf 21) (.leaf 22) (.leaf 10)) (.node (.leaf 19) (.leaf 4) (.leaf 26)) (.node (.leaf 22) (.leaf 5) (.leaf 20))))
        (.node (.node (.node (.leaf 12) (.leaf 13) (.leaf 15)) (.node (.leaf 13) (.leaf 12) (.leaf 18)) (.node (.leaf 20) (.leaf 6) (.leaf 25))) (.node (.node (.leaf 13) (.leaf 18) (.leaf 10)) (.node (.leaf 20) (.leaf 6) (.leaf 22)) (.node (.leaf 24) (.leaf 9) (.leaf 19))) (.node (.node (.leaf 25) (.leaf 10) (.leaf 17)) (.node (.leaf 14) (.leaf 5) (.leaf 26)) (.node (.leaf 17) (.leaf 3) (.leaf 23))))
        (.node (.node (.node (.leaf 22) (.leaf 19) (.leaf 11)) (.node (.leaf 17) (.leaf 9) (.leaf 28)) (.node (.leaf 25) (.leaf 12) (.leaf 23))) (.node (.node (.leaf 14) (.leaf 6) (.leaf 14)) (.node (.leaf 16) (.leaf 5) (.leaf 29)) (.node (.leaf 21) (.leaf 9) (.leaf 15))) (.node (.node (.leaf 21) (.leaf 10) (.leaf 17)) (.node (.leaf 13) (.leaf 5) (.leaf 21)) (.node (.leaf 27) (.leaf 10) (.leaf 25)))))
      (.node
        (.node (.node (.node (.leaf 19) (.leaf 18) (.leaf 14)) (.node (.leaf 12) (.leaf 12) (.leaf 19)) (.node (.leaf 21) (.leaf 4) (.leaf 21))) (.node (.node (.leaf 17) (.leaf 8) (.leaf 10)) (.node (.leaf 25) (.leaf 13) (.leaf 18)) (.node (.leaf 22) (.leaf 4) (.leaf 15))) (.node (.node (.leaf 26) (.leaf 12) (.leaf 12)) (.node (.leaf 15) (.leaf 12) (.leaf 21)) (.node (.leaf 16) (.leaf 7) (.leaf 21))))
        (.node (.node (.node (.leaf 17) (.leaf 11) (.leaf 14)) (.node (.leaf 14) (.leaf 17) (.leaf 16)) (.node (.leaf 21) (.leaf 5) (.leaf 34))) (.node (.node (.leaf 15) (.leaf 10) (.leaf 10)) (.node (.leaf 13) (.leaf 7) (.leaf 24)) (.node (.leaf 21) (.leaf 17) (.leaf 18))) (.node (.node (.leaf 22) (.leaf 14) (.leaf 15)) (.node (.leaf 11) (.leaf 5) (.leaf 31)) (.node (.leaf 25) (.leaf 6) (.leaf 29))))
        (.node (.node (.node (.leaf 22) (.leaf 17) (.leaf 17)) (.node (.leaf 21) (.leaf 13) (.leaf 16)) (.node (.leaf 30) (.leaf 4) (.leaf 26))) (.node (.node (.leaf 18) (.leaf 14) (.leaf 10)) (.node (.leaf 13) (.leaf 9) (.leaf 25)) (.node (.leaf 26) (.leaf 5) (.leaf 15))) (.node (.node (.leaf 25) (.leaf 17) (.leaf 10)) (.node (.leaf 14) (.leaf 10) (.leaf 30)) (.node (.leaf 26) (.leaf 6) (.leaf 36))))))
private def tropW9Tree : TriTree := TriTree.node tropW9_0 tropW9_1 tropW9_2
private theorem tropW9_zip_0 : TriTree.checkZipMin3 6 tropV9_0 tropV9_3 tropV9_6 tropW9_0 = true := rfl
private theorem tropW9_zip_1 : TriTree.checkZipMin3 6 tropV9_1 tropV9_4 tropV9_7 tropW9_1 = true := rfl
private theorem tropW9_zip_2 : TriTree.checkZipMin3 6 tropV9_2 tropV9_5 tropV9_8 tropW9_2 = true := rfl
private theorem tropV9_sub_0 : checkTropSub 6561 2187 2187 729 4 9 tropTree_m9 tropW9Tree 8 7 6 243 0 tropV9_0 = true := rfl
private theorem tropV9_sub_1 : checkTropSub 6561 2187 2187 729 4 9 tropTree_m9 tropW9Tree 8 7 6 243 729 tropV9_1 = true := rfl
private theorem tropV9_sub_2 : checkTropSub 6561 2187 2187 729 4 9 tropTree_m9 tropW9Tree 8 7 6 243 1458 tropV9_2 = true := rfl
private theorem tropV9_sub_3 : checkTropSub 6561 2187 2187 729 4 9 tropTree_m9 tropW9Tree 8 7 6 243 2187 tropV9_3 = true := rfl
private theorem tropV9_sub_4 : checkTropSub 6561 2187 2187 729 4 9 tropTree_m9 tropW9Tree 8 7 6 243 2916 tropV9_4 = true := rfl
private theorem tropV9_sub_5 : checkTropSub 6561 2187 2187 729 4 9 tropTree_m9 tropW9Tree 8 7 6 243 3645 tropV9_5 = true := rfl
private theorem tropV9_sub_6 : checkTropSub 6561 2187 2187 729 4 9 tropTree_m9 tropW9Tree 8 7 6 243 4374 tropV9_6 = true := rfl
private theorem tropV9_sub_7 : checkTropSub 6561 2187 2187 729 4 9 tropTree_m9 tropW9Tree 8 7 6 243 5103 tropV9_7 = true := rfl
private theorem tropV9_sub_8 : checkTropSub 6561 2187 2187 729 4 9 tropTree_m9 tropW9Tree 8 7 6 243 5832 tropV9_8 = true := rfl

/-- Pure-kernel certified `m = 9` Tropical certificate (`p/q = 4/9`, `6,561` states). -/
theorem isTropicalCert_m9 : IsTropicalCert 9 4 9 (TriTree.get 8 tropTree_m9) :=
  isTropicalCert_of_triTree (by omega) (by omega) (by omega)
    (TriTree.checkZipMin3_node tropW9_zip_0 tropW9_zip_1 tropW9_zip_2)
    (checkTropSub_node
      (checkTropSub_node tropV9_sub_0 tropV9_sub_1 tropV9_sub_2)
      (checkTropSub_node tropV9_sub_3 tropV9_sub_4 tropV9_sub_5)
      (checkTropSub_node tropV9_sub_6 tropV9_sub_7 tropV9_sub_8))

theorem tropical_m9_slope_bounds :
    (4 : ℝ) * Real.log 3 < (9 : ℝ) * Real.log 2 ∧
    (488 : ℝ) / 100 < (9 : ℝ) / ((9 : ℝ) * Real.log 2 - (4 : ℝ) * Real.log 3) ∧
    (705 : ℝ) / 100 < ((4 + 9 : ℕ) : ℝ) / ((9 : ℝ) * Real.log 2 - (4 : ℝ) * Real.log 3) ∧
    (216 : ℝ) / 100 < (4 : ℝ) / ((9 : ℝ) * Real.log 2 - (4 : ℝ) * Real.log 3) := by
  have hl2_lo := log2_gt_693147; have hl2_hi := log2_lt_693148
  have hl3_lo := log3_gt_1098612; have hl3_hi := log3_lt_1098613
  have hden : 0 < (9 : ℝ) * Real.log 2 - (4 : ℝ) * Real.log 3 := by linarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden]; linarith
  · push_cast; rw [lt_div_iff₀ hden]; linarith
  · rw [lt_div_iff₀ hden]; linarith

/-- **Certified `m = 9` (`6,561`-State) Simultaneous Lower Bounds** (`c_T > 4.88, c_C > 7.05, c_S > 2.16`). -/
theorem tropical_m9_stopping_time_bounds :
    (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (488 / 100 : ℝ) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ)) ∧
    (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (705 / 100 : ℝ) * Real.log (n : ℝ) ≤ (stdTotalStoppingTime n : ℝ)) ∧
    (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ReachesOne n ∧ (216 / 100 : ℝ) * Real.log (n : ℝ) ≤ (syrTotalStoppingTime n : ℝ)) := by
  rcases tropical_m9_slope_bounds with ⟨hlog, hT, hC, hS⟩
  exact tropicalCert_ratio_lower_bounds isTropicalCert_m9 hlog hT hC hS

/-! ### 2.5 Pure-Kernel `rfl` Tropical Certificate at `m = 10` (`19,683` States, `p/q = 9/20`) -/

def tropV10_0 : TriTree :=
  .node
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 42) (.leaf 36) (.leaf 40)) (.node (.leaf 31) (.leaf 27) (.leaf 42)) (.node (.leaf 54) (.leaf 21) (.leaf 53))) (.node (.node (.leaf 43) (.leaf 26) (.leaf 32)) (.node (.leaf 41) (.leaf 23) (.leaf 49)) (.node (.leaf 36) (.leaf 16) (.leaf 36))) (.node (.node (.leaf 45) (.leaf 37) (.leaf 34)) (.node (.leaf 36) (.leaf 19) (.leaf 47)) (.node (.leaf 43) (.leaf 46) (.leaf 43))))
          (.node (.node (.node (.leaf 27) (.leaf 43) (.leaf 39)) (.node (.leaf 39) (.leaf 45) (.leaf 43)) (.node (.leaf 52) (.leaf 19) (.leaf 58))) (.node (.node (.leaf 34) (.leaf 22) (.leaf 47)) (.node (.leaf 41) (.leaf 43) (.leaf 43)) (.node (.leaf 44) (.leaf 37) (.leaf 50))) (.node (.node (.leaf 77) (.leaf 23) (.leaf 54)) (.node (.leaf 34) (.leaf 19) (.leaf 59)) (.node (.leaf 79) (.leaf 16) (.leaf 69))))
          (.node (.node (.node (.leaf 41) (.leaf 62) (.leaf 33)) (.node (.leaf 39) (.leaf 24) (.leaf 52)) (.node (.leaf 78) (.leaf 18) (.leaf 49))) (.node (.node (.leaf 31) (.leaf 43) (.leaf 39)) (.node (.leaf 34) (.leaf 13) (.leaf 80)) (.node (.leaf 43) (.leaf 22) (.leaf 61))) (.node (.node (.leaf 41) (.leaf 32) (.leaf 30)) (.node (.leaf 43) (.leaf 23) (.leaf 80)) (.node (.leaf 55) (.leaf 34) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 34) (.leaf 50) (.leaf 70)) (.node (.leaf 36) (.leaf 36) (.leaf 43)) (.node (.leaf 79) (.leaf 43) (.leaf 61))) (.node (.node (.leaf 37) (.leaf 30) (.leaf 27)) (.node (.leaf 44) (.leaf 25) (.leaf 42)) (.node (.leaf 42) (.leaf 18) (.leaf 50))) (.node (.node (.leaf 46) (.leaf 47) (.leaf 23)) (.node (.leaf 64) (.leaf 13) (.leaf 53)) (.node (.leaf 52) (.leaf 25) (.leaf 63))))
          (.node (.node (.node (.leaf 30) (.leaf 37) (.leaf 43)) (.node (.leaf 26) (.leaf 35) (.leaf 51)) (.node (.leaf 61) (.leaf 13) (.leaf 80))) (.node (.node (.leaf 43) (.leaf 32) (.leaf 36)) (.node (.leaf 38) (.leaf 34) (.leaf 45)) (.node (.leaf 50) (.leaf 20) (.leaf 79))) (.node (.node (.leaf 63) (.leaf 25) (.leaf 47)) (.node (.leaf 36) (.leaf 16) (.leaf 79)) (.node (.leaf 53) (.leaf 16) (.leaf 61))))
          (.node (.node (.node (.leaf 59) (.leaf 62) (.leaf 41)) (.node (.leaf 37) (.leaf 25) (.leaf 50)) (.node (.leaf 70) (.leaf 25) (.leaf 53))) (.node (.node (.leaf 28) (.leaf 32) (.leaf 34)) (.node (.leaf 43) (.leaf 25) (.leaf 51)) (.node (.leaf 40) (.leaf 44) (.leaf 34))) (.node (.node (.leaf 52) (.leaf 27) (.leaf 26)) (.node (.leaf 41) (.leaf 16) (.leaf 59)) (.node (.leaf 72) (.leaf 16) (.leaf 70)))))
        (.node
          (.node (.node (.node (.leaf 61) (.leaf 36) (.leaf 48)) (.node (.leaf 43) (.leaf 61) (.leaf 37)) (.node (.leaf 61) (.leaf 13) (.leaf 62))) (.node (.node (.leaf 43) (.leaf 25) (.leaf 23)) (.node (.leaf 55) (.leaf 29) (.leaf 51)) (.node (.leaf 47) (.leaf 12) (.leaf 38))) (.node (.node (.leaf 57) (.leaf 61) (.leaf 45)) (.node (.leaf 43) (.leaf 32) (.leaf 61)) (.node (.leaf 41) (.leaf 25) (.leaf 79))))
          (.node (.node (.node (.leaf 52) (.leaf 43) (.leaf 36)) (.node (.leaf 26) (.leaf 52) (.leaf 43)) (.node (.leaf 61) (.leaf 25) (.leaf 80))) (.node (.node (.leaf 37) (.leaf 25) (.leaf 41)) (.node (.leaf 45) (.leaf 16) (.leaf 63)) (.node (.leaf 61) (.leaf 28) (.leaf 52))) (.node (.node (.leaf 54) (.leaf 28) (.leaf 36)) (.node (.leaf 34) (.leaf 16) (.leaf 77)) (.node (.leaf 52) (.leaf 21) (.leaf 64))))
          (.node (.node (.node (.leaf 66) (.leaf 52) (.leaf 43)) (.node (.leaf 50) (.leaf 27) (.leaf 50)) (.node (.leaf 80) (.leaf 7) (.leaf 59))) (.node (.node (.leaf 32) (.leaf 27) (.leaf 52)) (.node (.leaf 45) (.leaf 36) (.leaf 57)) (.node (.leaf 60) (.leaf 25) (.leaf 37))) (.node (.node (.leaf 42) (.leaf 27) (.leaf 27)) (.node (.leaf 43) (.leaf 16) (.leaf 73)) (.node (.leaf 61) (.leaf 21) (.leaf 79))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 52) (.leaf 44)) (.node (.leaf 36) (.leaf 32) (.leaf 43)) (.node (.leaf 54) (.leaf 18) (.leaf 48))) (.node (.node (.leaf 61) (.leaf 19) (.leaf 24)) (.node (.leaf 50) (.leaf 29) (.leaf 50)) (.node (.leaf 61) (.leaf 14) (.leaf 34))) (.node (.node (.leaf 40) (.leaf 45) (.leaf 37)) (.node (.leaf 41) (.leaf 19) (.leaf 52)) (.node (.leaf 47) (.leaf 23) (.leaf 49))))
          (.node (.node (.node (.leaf 31) (.leaf 35) (.leaf 61)) (.node (.leaf 33) (.leaf 43) (.leaf 52)) (.node (.leaf 52) (.leaf 36) (.leaf 61))) (.node (.node (.leaf 23) (.leaf 36) (.leaf 34)) (.node (.leaf 40) (.leaf 26) (.leaf 56)) (.node (.leaf 35) (.leaf 27) (.leaf 40))) (.node (.node (.leaf 64) (.leaf 26) (.leaf 55)) (.node (.leaf 23) (.leaf 27) (.leaf 70)) (.node (.leaf 50) (.leaf 18) (.leaf 80))))
          (.node (.node (.node (.leaf 38) (.leaf 39) (.leaf 36)) (.node (.leaf 30) (.leaf 26) (.leaf 52)) (.node (.leaf 62) (.leaf 27) (.leaf 72))) (.node (.node (.leaf 41) (.leaf 24) (.leaf 32)) (.node (.leaf 32) (.leaf 16) (.leaf 61)) (.node (.leaf 49) (.leaf 12) (.leaf 42))) (.node (.node (.leaf 43) (.leaf 31) (.leaf 27)) (.node (.leaf 52) (.leaf 15) (.leaf 63)) (.node (.leaf 45) (.leaf 16) (.leaf 68)))))
        (.node
          (.node (.node (.node (.leaf 40) (.leaf 40) (.leaf 52)) (.node (.leaf 45) (.leaf 34) (.leaf 61)) (.node (.leaf 68) (.leaf 24) (.leaf 54))) (.node (.node (.leaf 40) (.leaf 39) (.leaf 18)) (.node (.leaf 62) (.leaf 34) (.leaf 43)) (.node (.leaf 45) (.leaf 31) (.leaf 59))) (.node (.node (.leaf 54) (.leaf 42) (.leaf 43)) (.node (.leaf 46) (.leaf 22) (.leaf 67)) (.node (.leaf 40) (.leaf 41) (.leaf 48))))
          (.node (.node (.node (.leaf 39) (.leaf 39) (.leaf 35)) (.node (.leaf 61) (.leaf 46) (.leaf 48)) (.node (.leaf 59) (.leaf 43) (.leaf 80))) (.node (.node (.leaf 29) (.leaf 44) (.leaf 32)) (.node (.leaf 41) (.leaf 32) (.leaf 50)) (.node (.leaf 48) (.leaf 40) (.leaf 52))) (.node (.node (.leaf 44) (.leaf 32) (.leaf 36)) (.node (.leaf 21) (.leaf 18) (.leaf 62)) (.node (.leaf 50) (.leaf 11) (.leaf 59))))
          (.node (.node (.node (.leaf 43) (.leaf 51) (.leaf 30)) (.node (.leaf 52) (.leaf 25) (.leaf 61)) (.node (.leaf 62) (.leaf 31) (.leaf 55))) (.node (.node (.leaf 36) (.leaf 25) (.leaf 34)) (.node (.leaf 36) (.leaf 25) (.leaf 51)) (.node (.leaf 54) (.leaf 22) (.leaf 48))) (.node (.node (.leaf 38) (.leaf 34) (.leaf 43)) (.node (.leaf 34) (.leaf 25) (.leaf 58)) (.node (.leaf 65) (.leaf 37) (.leaf 53)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 41) (.leaf 45)) (.node (.leaf 48) (.leaf 43) (.leaf 44)) (.node (.leaf 58) (.leaf 7) (.leaf 56))) (.node (.node (.leaf 31) (.leaf 27) (.leaf 47)) (.node (.leaf 52) (.leaf 54) (.leaf 34)) (.node (.leaf 46) (.leaf 20) (.leaf 38))) (.node (.node (.leaf 53) (.leaf 52) (.leaf 35)) (.node (.leaf 43) (.leaf 27) (.leaf 46)) (.node (.leaf 57) (.leaf 25) (.leaf 48))))
          (.node (.node (.node (.leaf 36) (.leaf 41) (.leaf 36)) (.node (.leaf 43) (.leaf 44) (.leaf 34)) (.node (.leaf 55) (.leaf 25) (.leaf 70))) (.node (.node (.leaf 54) (.leaf 32) (.leaf 25)) (.node (.leaf 43) (.leaf 34) (.leaf 44)) (.node (.leaf 43) (.leaf 36) (.leaf 40))) (.node (.node (.leaf 53) (.leaf 34) (.leaf 34)) (.node (.leaf 36) (.leaf 18) (.leaf 73)) (.node (.leaf 59) (.leaf 7) (.leaf 79))))
          (.node (.node (.node (.leaf 70) (.leaf 44) (.leaf 33)) (.node (.leaf 31) (.leaf 17) (.leaf 43)) (.node (.leaf 62) (.leaf 17) (.leaf 72))) (.node (.node (.leaf 40) (.leaf 34) (.leaf 23)) (.node (.leaf 25) (.leaf 21) (.leaf 54)) (.node (.leaf 50) (.leaf 34) (.leaf 38))) (.node (.node (.leaf 59) (.leaf 29) (.leaf 26)) (.node (.leaf 36) (.leaf 34) (.leaf 56)) (.node (.leaf 61) (.leaf 14) (.leaf 79))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 43) (.leaf 46)) (.node (.leaf 34) (.leaf 34) (.leaf 46)) (.node (.leaf 42) (.leaf 34) (.leaf 61))) (.node (.node (.leaf 54) (.leaf 16) (.leaf 32)) (.node (.leaf 38) (.leaf 36) (.leaf 51)) (.node (.leaf 52) (.leaf 18) (.leaf 29))) (.node (.node (.leaf 45) (.leaf 34) (.leaf 39)) (.node (.leaf 43) (.leaf 16) (.leaf 47)) (.node (.leaf 43) (.leaf 36) (.leaf 61))))
          (.node (.node (.node (.leaf 32) (.leaf 34) (.leaf 48)) (.node (.leaf 34) (.leaf 43) (.leaf 54)) (.node (.leaf 44) (.leaf 23) (.leaf 74))) (.node (.node (.leaf 34) (.leaf 36) (.leaf 43)) (.node (.leaf 34) (.leaf 25) (.leaf 50)) (.node (.leaf 43) (.leaf 43) (.leaf 46))) (.node (.node (.leaf 59) (.leaf 20) (.leaf 57)) (.node (.leaf 34) (.leaf 20) (.leaf 70)) (.node (.leaf 61) (.leaf 6) (.leaf 80))))
          (.node (.node (.node (.leaf 50) (.leaf 61) (.leaf 52)) (.node (.leaf 39) (.leaf 46) (.leaf 52)) (.node (.leaf 80) (.leaf 16) (.leaf 61))) (.node (.node (.leaf 39) (.leaf 21) (.leaf 41)) (.node (.leaf 38) (.leaf 16) (.leaf 55)) (.node (.leaf 41) (.leaf 34) (.leaf 45))) (.node (.node (.leaf 43) (.leaf 50) (.leaf 44)) (.node (.leaf 41) (.leaf 14) (.leaf 54)) (.node (.leaf 52) (.leaf 23) (.leaf 70)))))
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 43) (.leaf 57)) (.node (.leaf 43) (.leaf 22) (.leaf 58)) (.node (.leaf 56) (.leaf 18) (.leaf 63))) (.node (.node (.leaf 43) (.leaf 24) (.leaf 32)) (.node (.leaf 52) (.leaf 32) (.leaf 47)) (.node (.leaf 50) (.leaf 14) (.leaf 43))) (.node (.node (.leaf 61) (.leaf 52) (.leaf 27)) (.node (.leaf 52) (.leaf 20) (.leaf 61)) (.node (.leaf 44) (.leaf 18) (.leaf 59))))
          (.node (.node (.node (.leaf 43) (.leaf 43) (.leaf 35)) (.node (.leaf 52) (.leaf 34) (.leaf 45)) (.node (.leaf 52) (.leaf 27) (.leaf 58))) (.node (.node (.leaf 45) (.leaf 34) (.leaf 41)) (.node (.leaf 62) (.leaf 23) (.leaf 61)) (.node (.leaf 61) (.leaf 25) (.leaf 50))) (.node (.node (.leaf 72) (.leaf 25) (.leaf 54)) (.node (.leaf 25) (.leaf 7) (.leaf 69)) (.node (.leaf 45) (.leaf 7) (.leaf 60))))
          (.node (.node (.node (.leaf 52) (.leaf 44) (.leaf 36)) (.node (.leaf 43) (.leaf 25) (.leaf 59)) (.node (.leaf 61) (.leaf 30) (.leaf 45))) (.node (.node (.leaf 34) (.leaf 26) (.leaf 25)) (.node (.leaf 54) (.leaf 23) (.leaf 62)) (.node (.leaf 57) (.leaf 30) (.leaf 45))) (.node (.node (.leaf 43) (.leaf 34) (.leaf 35)) (.node (.leaf 34) (.leaf 16) (.leaf 68)) (.node (.leaf 69) (.leaf 34) (.leaf 59)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 38) (.leaf 52)) (.node (.leaf 34) (.leaf 32) (.leaf 47)) (.node (.leaf 54) (.leaf 16) (.leaf 45))) (.node (.node (.leaf 32) (.leaf 14) (.leaf 29)) (.node (.leaf 52) (.leaf 50) (.leaf 61)) (.node (.leaf 52) (.leaf 16) (.leaf 36))) (.node (.node (.leaf 79) (.leaf 30) (.leaf 36)) (.node (.leaf 38) (.leaf 45) (.leaf 44)) (.node (.leaf 52) (.leaf 13) (.leaf 48))))
          (.node (.node (.node (.leaf 41) (.leaf 27) (.leaf 36)) (.node (.leaf 31) (.leaf 52) (.leaf 47)) (.node (.leaf 61) (.leaf 23) (.leaf 80))) (.node (.node (.leaf 29) (.leaf 25) (.leaf 31)) (.node (.leaf 38) (.leaf 25) (.leaf 72)) (.node (.leaf 43) (.leaf 44) (.leaf 44))) (.node (.node (.leaf 55) (.leaf 28) (.leaf 27)) (.node (.leaf 36) (.leaf 30) (.leaf 73)) (.node (.leaf 52) (.leaf 9) (.leaf 75))))
          (.node (.node (.node (.leaf 47) (.leaf 36) (.leaf 41)) (.node (.leaf 37) (.leaf 27) (.leaf 33)) (.node (.leaf 57) (.leaf 7) (.leaf 65))) (.node (.node (.leaf 42) (.leaf 32) (.leaf 36)) (.node (.leaf 30) (.leaf 25) (.leaf 70)) (.node (.leaf 62) (.leaf 25) (.leaf 34))) (.node (.node (.leaf 52) (.leaf 34) (.leaf 39)) (.node (.leaf 29) (.leaf 16) (.leaf 61)) (.node (.leaf 79) (.leaf 14) (.leaf 80)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 40) (.leaf 37) (.leaf 44)) (.node (.leaf 43) (.leaf 24) (.leaf 44)) (.node (.leaf 49) (.leaf 11) (.leaf 57))) (.node (.node (.leaf 50) (.leaf 25) (.leaf 34)) (.node (.leaf 37) (.leaf 21) (.leaf 65)) (.node (.leaf 52) (.leaf 30) (.leaf 36))) (.node (.node (.leaf 53) (.leaf 42) (.leaf 44)) (.node (.leaf 43) (.leaf 23) (.leaf 61)) (.node (.leaf 47) (.leaf 38) (.leaf 40))))
          (.node (.node (.node (.leaf 43) (.leaf 29) (.leaf 41)) (.node (.leaf 28) (.leaf 52) (.leaf 43)) (.node (.leaf 61) (.leaf 25) (.leaf 57))) (.node (.node (.leaf 26) (.leaf 21) (.leaf 43)) (.node (.leaf 45) (.leaf 34) (.leaf 43)) (.node (.leaf 35) (.leaf 42) (.leaf 59))) (.node (.node (.leaf 70) (.leaf 29) (.leaf 51)) (.node (.leaf 34) (.leaf 18) (.leaf 53)) (.node (.leaf 59) (.leaf 25) (.leaf 79))))
          (.node (.node (.node (.leaf 59) (.leaf 50) (.leaf 43)) (.node (.leaf 43) (.leaf 23) (.leaf 45)) (.node (.leaf 80) (.leaf 5) (.leaf 61))) (.node (.node (.leaf 52) (.leaf 23) (.leaf 48)) (.node (.leaf 45) (.leaf 13) (.leaf 70)) (.node (.leaf 43) (.leaf 11) (.leaf 61))) (.node (.node (.leaf 41) (.leaf 59) (.leaf 29)) (.node (.leaf 52) (.leaf 16) (.leaf 63)) (.node (.leaf 75) (.leaf 21) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 34) (.leaf 59) (.leaf 70)) (.node (.leaf 36) (.leaf 50) (.leaf 50)) (.node (.leaf 70) (.leaf 23) (.leaf 63))) (.node (.node (.leaf 61) (.leaf 26) (.leaf 24)) (.node (.leaf 46) (.leaf 32) (.leaf 50)) (.node (.leaf 42) (.leaf 17) (.leaf 45))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 34)) (.node (.leaf 64) (.leaf 12) (.leaf 52)) (.node (.leaf 46) (.leaf 33) (.leaf 52))))
          (.node (.node (.node (.leaf 34) (.leaf 44) (.leaf 61)) (.node (.leaf 32) (.leaf 43) (.leaf 52)) (.node (.leaf 50) (.leaf 12) (.leaf 65))) (.node (.node (.leaf 34) (.leaf 33) (.leaf 34)) (.node (.leaf 42) (.leaf 49) (.leaf 50)) (.node (.leaf 41) (.leaf 27) (.leaf 68))) (.node (.node (.leaf 58) (.leaf 32) (.leaf 30)) (.node (.leaf 39) (.leaf 14) (.leaf 67)) (.node (.leaf 38) (.leaf 10) (.leaf 70))))
          (.node (.node (.node (.leaf 54) (.leaf 47) (.leaf 32)) (.node (.leaf 61) (.leaf 41) (.leaf 61)) (.node (.leaf 70) (.leaf 17) (.leaf 52))) (.node (.node (.leaf 41) (.leaf 41) (.leaf 41)) (.node (.leaf 30) (.leaf 12) (.leaf 68)) (.node (.leaf 59) (.leaf 44) (.leaf 34))) (.node (.node (.leaf 45) (.leaf 26) (.leaf 34)) (.node (.leaf 43) (.leaf 40) (.leaf 52)) (.node (.leaf 80) (.leaf 22) (.leaf 70)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 41) (.leaf 45)) (.node (.leaf 25) (.leaf 40) (.leaf 61)) (.node (.leaf 79) (.leaf 32) (.leaf 56))) (.node (.node (.leaf 32) (.leaf 43) (.leaf 32)) (.node (.leaf 62) (.leaf 29) (.leaf 52)) (.node (.leaf 45) (.leaf 32) (.leaf 49))) (.node (.node (.leaf 50) (.leaf 40) (.leaf 32)) (.node (.leaf 31) (.leaf 20) (.leaf 63)) (.node (.leaf 43) (.leaf 16) (.leaf 61))))
          (.node (.node (.node (.leaf 54) (.leaf 34) (.leaf 32)) (.node (.leaf 41) (.leaf 62) (.leaf 36)) (.node (.leaf 53) (.leaf 12) (.leaf 78))) (.node (.node (.leaf 49) (.leaf 21) (.leaf 16)) (.node (.leaf 43) (.leaf 19) (.leaf 58)) (.node (.leaf 52) (.leaf 26) (.leaf 41))) (.node (.node (.leaf 45) (.leaf 37) (.leaf 36)) (.node (.leaf 46) (.leaf 18) (.leaf 65)) (.node (.leaf 45) (.leaf 18) (.leaf 56))))
          (.node (.node (.node (.leaf 68) (.leaf 36) (.leaf 28)) (.node (.leaf 40) (.leaf 25) (.leaf 61)) (.node (.leaf 70) (.leaf 18) (.leaf 71))) (.node (.node (.leaf 34) (.leaf 26) (.leaf 41)) (.node (.leaf 52) (.leaf 27) (.leaf 51)) (.node (.leaf 54) (.leaf 32) (.leaf 45))) (.node (.node (.leaf 40) (.leaf 29) (.leaf 24)) (.node (.leaf 39) (.leaf 17) (.leaf 77)) (.node (.leaf 48) (.leaf 27) (.leaf 70))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 38) (.leaf 41) (.leaf 49)) (.node (.leaf 29) (.leaf 34) (.leaf 38)) (.node (.leaf 70) (.leaf 14) (.leaf 52))) (.node (.node (.leaf 48) (.leaf 27) (.leaf 23)) (.node (.leaf 52) (.leaf 18) (.leaf 43)) (.node (.leaf 40) (.leaf 11) (.leaf 34))) (.node (.node (.leaf 50) (.leaf 39) (.leaf 61)) (.node (.leaf 31) (.leaf 34) (.leaf 60)) (.node (.leaf 52) (.leaf 15) (.leaf 45))))
          (.node (.node (.node (.leaf 43) (.leaf 41) (.leaf 41)) (.node (.leaf 36) (.leaf 41) (.leaf 49)) (.node (.leaf 50) (.leaf 34) (.leaf 54))) (.node (.node (.leaf 38) (.leaf 23) (.leaf 24)) (.node (.leaf 31) (.leaf 26) (.leaf 52)) (.node (.leaf 37) (.leaf 34) (.leaf 44))) (.node (.node (.leaf 63) (.leaf 36) (.leaf 56)) (.node (.leaf 32) (.leaf 20) (.leaf 68)) (.node (.leaf 61) (.leaf 28) (.leaf 80))))
          (.node (.node (.node (.leaf 47) (.leaf 39) (.leaf 35)) (.node (.leaf 31) (.leaf 36) (.leaf 47)) (.node (.leaf 68) (.leaf 17) (.leaf 79))) (.node (.node (.leaf 25) (.leaf 23) (.leaf 52)) (.node (.leaf 32) (.leaf 34) (.leaf 57)) (.node (.leaf 43) (.leaf 13) (.leaf 38))) (.node (.node (.leaf 57) (.leaf 36) (.leaf 41)) (.node (.leaf 55) (.leaf 26) (.leaf 63)) (.node (.leaf 63) (.leaf 18) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 37) (.leaf 44) (.leaf 45)) (.node (.leaf 54) (.leaf 37) (.leaf 48)) (.node (.leaf 76) (.leaf 16) (.leaf 44))) (.node (.node (.leaf 37) (.leaf 52) (.leaf 18)) (.node (.leaf 43) (.leaf 43) (.leaf 50)) (.node (.leaf 39) (.leaf 22) (.leaf 43))) (.node (.node (.leaf 52) (.leaf 50) (.leaf 32)) (.node (.leaf 41) (.leaf 34) (.leaf 73)) (.node (.leaf 44) (.leaf 20) (.leaf 45))))
          (.node (.node (.node (.leaf 32) (.leaf 37) (.leaf 43)) (.node (.leaf 40) (.leaf 43) (.leaf 40)) (.node (.leaf 53) (.leaf 39) (.leaf 70))) (.node (.node (.leaf 31) (.leaf 43) (.leaf 30)) (.node (.leaf 59) (.leaf 34) (.leaf 51)) (.node (.leaf 45) (.leaf 23) (.leaf 55))) (.node (.node (.leaf 61) (.leaf 36) (.leaf 35)) (.node (.leaf 29) (.leaf 9) (.leaf 60)) (.node (.leaf 61) (.leaf 16) (.leaf 68))))
          (.node (.node (.node (.leaf 37) (.leaf 62) (.leaf 35)) (.node (.leaf 54) (.leaf 34) (.leaf 48)) (.node (.leaf 62) (.leaf 16) (.leaf 76))) (.node (.node (.leaf 38) (.leaf 34) (.leaf 41)) (.node (.leaf 36) (.leaf 23) (.leaf 55)) (.node (.leaf 54) (.leaf 20) (.leaf 55))) (.node (.node (.leaf 43) (.leaf 31) (.leaf 44)) (.node (.leaf 34) (.leaf 10) (.leaf 58)) (.node (.leaf 62) (.leaf 20) (.leaf 48)))))
        (.node
          (.node (.node (.node (.leaf 44) (.leaf 43) (.leaf 40)) (.node (.leaf 34) (.leaf 45) (.leaf 39)) (.node (.leaf 56) (.leaf 10) (.leaf 53))) (.node (.node (.leaf 43) (.leaf 26) (.leaf 36)) (.node (.leaf 45) (.leaf 35) (.leaf 36)) (.node (.leaf 50) (.leaf 22) (.leaf 47))) (.node (.node (.leaf 61) (.leaf 42) (.leaf 41)) (.node (.leaf 50) (.leaf 29) (.leaf 45)) (.node (.leaf 44) (.leaf 28) (.leaf 70))))
          (.node (.node (.node (.leaf 50) (.leaf 45) (.leaf 35)) (.node (.leaf 39) (.leaf 45) (.leaf 36)) (.node (.leaf 61) (.leaf 23) (.leaf 62))) (.node (.node (.leaf 45) (.leaf 34) (.leaf 29)) (.node (.leaf 37) (.leaf 37) (.leaf 61)) (.node (.leaf 45) (.leaf 30) (.leaf 50))) (.node (.node (.leaf 52) (.leaf 25) (.leaf 34)) (.node (.leaf 36) (.leaf 11) (.leaf 80)) (.node (.leaf 50) (.leaf 21) (.leaf 61))))
          (.node (.node (.node (.leaf 50) (.leaf 44) (.leaf 34)) (.node (.leaf 43) (.leaf 23) (.leaf 52)) (.node (.leaf 57) (.leaf 16) (.leaf 80))) (.node (.node (.leaf 50) (.leaf 25) (.leaf 27)) (.node (.leaf 34) (.leaf 14) (.leaf 48)) (.node (.leaf 52) (.leaf 31) (.leaf 40))) (.node (.node (.leaf 44) (.leaf 36) (.leaf 26)) (.node (.leaf 26) (.leaf 25) (.leaf 77)) (.node (.leaf 48) (.leaf 9) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 29) (.leaf 70)) (.node (.leaf 45) (.leaf 27) (.leaf 47)) (.node (.leaf 50) (.leaf 25) (.leaf 61))) (.node (.node (.leaf 61) (.leaf 25) (.leaf 34)) (.node (.leaf 43) (.leaf 43) (.leaf 61)) (.node (.leaf 42) (.leaf 11) (.leaf 35))) (.node (.node (.leaf 45) (.leaf 31) (.leaf 43)) (.node (.leaf 52) (.leaf 25) (.leaf 50)) (.node (.leaf 35) (.leaf 43) (.leaf 48))))
          (.node (.node (.node (.leaf 34) (.leaf 36) (.leaf 49)) (.node (.leaf 34) (.leaf 52) (.leaf 70)) (.node (.leaf 44) (.leaf 25) (.leaf 62))) (.node (.node (.leaf 35) (.leaf 44) (.leaf 41)) (.node (.leaf 30) (.leaf 36) (.leaf 43)) (.node (.leaf 29) (.leaf 37) (.leaf 68))) (.node (.node (.leaf 69) (.leaf 21) (.leaf 43)) (.node (.leaf 25) (.leaf 25) (.leaf 57)) (.node (.leaf 49) (.leaf 9) (.leaf 76))))
          (.node (.node (.node (.leaf 46) (.leaf 41) (.leaf 41)) (.node (.leaf 32) (.leaf 40) (.leaf 50)) (.node (.leaf 62) (.leaf 29) (.leaf 61))) (.node (.node (.leaf 33) (.leaf 25) (.leaf 39)) (.node (.leaf 35) (.leaf 25) (.leaf 65)) (.node (.leaf 38) (.leaf 16) (.leaf 41))) (.node (.node (.leaf 52) (.leaf 45) (.leaf 34)) (.node (.leaf 34) (.leaf 19) (.leaf 46)) (.node (.leaf 54) (.leaf 21) (.leaf 77)))))
        (.node
          (.node (.node (.node (.leaf 44) (.leaf 62) (.leaf 58)) (.node (.leaf 29) (.leaf 27) (.leaf 61)) (.node (.leaf 58) (.leaf 25) (.leaf 72))) (.node (.node (.leaf 31) (.leaf 25) (.leaf 25)) (.node (.leaf 55) (.leaf 35) (.leaf 43)) (.node (.leaf 52) (.leaf 25) (.leaf 52))) (.node (.node (.leaf 52) (.leaf 57) (.leaf 25)) (.node (.leaf 46) (.leaf 6) (.leaf 61)) (.node (.leaf 48) (.leaf 17) (.leaf 44))))
          (.node (.node (.node (.leaf 32) (.leaf 29) (.leaf 32)) (.node (.leaf 42) (.leaf 26) (.leaf 50)) (.node (.leaf 46) (.leaf 23) (.leaf 61))) (.node (.node (.leaf 52) (.leaf 35) (.leaf 23)) (.node (.leaf 52) (.leaf 23) (.leaf 63)) (.node (.leaf 57) (.leaf 36) (.leaf 52))) (.node (.node (.leaf 79) (.leaf 29) (.leaf 51)) (.node (.leaf 36) (.leaf 9) (.leaf 80)) (.node (.leaf 52) (.leaf 1) (.leaf 65))))
          (.node (.node (.node (.leaf 52) (.leaf 44) (.leaf 43)) (.node (.leaf 50) (.leaf 33) (.leaf 73)) (.node (.leaf 62) (.leaf 29) (.leaf 63))) (.node (.node (.leaf 52) (.leaf 19) (.leaf 36)) (.node (.leaf 49) (.leaf 23) (.leaf 61)) (.node (.leaf 59) (.leaf 35) (.leaf 43))) (.node (.node (.leaf 45) (.leaf 49) (.leaf 43)) (.node (.leaf 35) (.leaf 12) (.leaf 53)) (.node (.leaf 60) (.leaf 19) (.leaf 69)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 34) (.leaf 41)) (.node (.leaf 25) (.leaf 50) (.leaf 43)) (.node (.leaf 61) (.leaf 12) (.leaf 47))) (.node (.node (.leaf 40) (.leaf 41) (.leaf 22)) (.node (.leaf 61) (.leaf 38) (.leaf 50)) (.node (.leaf 61) (.leaf 9) (.leaf 27))) (.node (.node (.leaf 59) (.leaf 34) (.leaf 30)) (.node (.leaf 59) (.leaf 46) (.leaf 62)) (.node (.leaf 41) (.leaf 27) (.leaf 52))))
          (.node (.node (.node (.leaf 32) (.leaf 40) (.leaf 48)) (.node (.leaf 52) (.leaf 54) (.leaf 52)) (.node (.leaf 57) (.leaf 23) (.leaf 74))) (.node (.node (.leaf 39) (.leaf 32) (.leaf 23)) (.node (.leaf 41) (.leaf 24) (.leaf 79)) (.node (.leaf 52) (.leaf 43) (.leaf 39))) (.node (.node (.leaf 64) (.leaf 31) (.leaf 35)) (.node (.leaf 43) (.leaf 32) (.leaf 80)) (.node (.leaf 50) (.leaf 23) (.leaf 77))))
          (.node (.node (.node (.leaf 56) (.leaf 39) (.leaf 32)) (.node (.leaf 61) (.leaf 29) (.leaf 52)) (.node (.leaf 67) (.leaf 7) (.leaf 62))) (.node (.node (.leaf 33) (.leaf 44) (.leaf 43)) (.node (.leaf 35) (.leaf 20) (.leaf 49)) (.node (.leaf 62) (.leaf 17) (.leaf 35))) (.node (.node (.leaf 46) (.leaf 34) (.leaf 28)) (.node (.leaf 34) (.leaf 18) (.leaf 59)) (.node (.leaf 61) (.leaf 22) (.leaf 80)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 35) (.leaf 52)) (.node (.leaf 34) (.leaf 18) (.leaf 40)) (.node (.leaf 61) (.leaf 27) (.leaf 44))) (.node (.node (.leaf 41) (.leaf 25) (.leaf 25)) (.node (.leaf 58) (.leaf 27) (.leaf 59)) (.node (.leaf 45) (.leaf 16) (.leaf 34))) (.node (.node (.leaf 38) (.leaf 34) (.leaf 43)) (.node (.leaf 29) (.leaf 32) (.leaf 48)) (.node (.leaf 50) (.leaf 28) (.leaf 45))))
          (.node (.node (.node (.leaf 34) (.leaf 40) (.leaf 50)) (.node (.leaf 41) (.leaf 37) (.leaf 39)) (.node (.leaf 43) (.leaf 34) (.leaf 68))) (.node (.node (.leaf 36) (.leaf 27) (.leaf 26)) (.node (.leaf 43) (.leaf 34) (.leaf 49)) (.node (.leaf 41) (.leaf 36) (.leaf 52))) (.node (.node (.leaf 80) (.leaf 18) (.leaf 52)) (.node (.leaf 29) (.leaf 18) (.leaf 61)) (.node (.leaf 79) (.leaf 25) (.leaf 65))))
          (.node (.node (.node (.leaf 43) (.leaf 49) (.leaf 34)) (.node (.leaf 32) (.leaf 17) (.leaf 40)) (.node (.leaf 69) (.leaf 13) (.leaf 57))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 43)) (.node (.leaf 52) (.leaf 15) (.leaf 70)) (.node (.leaf 38) (.leaf 17) (.leaf 63))) (.node (.node (.leaf 43) (.leaf 43) (.leaf 31)) (.node (.leaf 54) (.leaf 14) (.leaf 72)) (.node (.leaf 63) (.leaf 34) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 52) (.leaf 50)) (.node (.leaf 49) (.leaf 34) (.leaf 42)) (.node (.leaf 59) (.leaf 34) (.leaf 58))) (.node (.node (.leaf 48) (.leaf 36) (.leaf 28)) (.node (.leaf 45) (.leaf 34) (.leaf 36)) (.node (.leaf 43) (.leaf 13) (.leaf 54))) (.node (.node (.leaf 45) (.leaf 52) (.leaf 40)) (.node (.leaf 43) (.leaf 12) (.leaf 54)) (.node (.leaf 70) (.leaf 22) (.leaf 46))))
          (.node (.node (.node (.leaf 43) (.leaf 44) (.leaf 43)) (.node (.leaf 34) (.leaf 41) (.leaf 59)) (.node (.leaf 50) (.leaf 13) (.leaf 72))) (.node (.node (.leaf 34) (.leaf 34) (.leaf 26)) (.node (.leaf 40) (.leaf 34) (.leaf 48)) (.node (.leaf 39) (.leaf 24) (.leaf 56))) (.node (.node (.leaf 48) (.leaf 20) (.leaf 39)) (.node (.leaf 36) (.leaf 21) (.leaf 80)) (.node (.leaf 52) (.leaf 16) (.leaf 55))))
          (.node (.node (.node (.leaf 70) (.leaf 61) (.leaf 50)) (.node (.leaf 48) (.leaf 22) (.leaf 52)) (.node (.leaf 49) (.leaf 34) (.leaf 54))) (.node (.node (.leaf 43) (.leaf 23) (.leaf 44)) (.node (.leaf 39) (.leaf 14) (.leaf 59)) (.node (.leaf 43) (.leaf 36) (.leaf 43))) (.node (.node (.leaf 52) (.leaf 34) (.leaf 41)) (.node (.leaf 55) (.leaf 14) (.leaf 55)) (.node (.leaf 74) (.leaf 18) (.leaf 56)))))
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 38) (.leaf 41)) (.node (.leaf 34) (.leaf 49) (.leaf 48)) (.node (.leaf 59) (.leaf 12) (.leaf 48))) (.node (.node (.leaf 34) (.leaf 38) (.leaf 50)) (.node (.leaf 62) (.leaf 43) (.leaf 42)) (.node (.leaf 52) (.leaf 21) (.leaf 41))) (.node (.node (.leaf 61) (.leaf 50) (.leaf 40)) (.node (.leaf 37) (.leaf 20) (.leaf 56)) (.node (.leaf 43) (.leaf 14) (.leaf 57))))
          (.node (.node (.node (.leaf 37) (.leaf 30) (.leaf 36)) (.node (.leaf 25) (.leaf 62) (.leaf 40)) (.node (.leaf 53) (.leaf 14) (.leaf 71))) (.node (.node (.leaf 32) (.leaf 24) (.leaf 25)) (.node (.leaf 57) (.leaf 16) (.leaf 48)) (.node (.leaf 45) (.leaf 24) (.leaf 38))) (.node (.node (.leaf 61) (.leaf 30) (.leaf 34)) (.node (.leaf 34) (.leaf 23) (.leaf 70)) (.node (.leaf 54) (.leaf 14) (.leaf 77))))
          (.node (.node (.node (.leaf 72) (.leaf 48) (.leaf 36)) (.node (.leaf 37) (.leaf 34) (.leaf 47)) (.node (.leaf 70) (.leaf 20) (.leaf 60))) (.node (.node (.leaf 36) (.leaf 34) (.leaf 36)) (.node (.leaf 38) (.leaf 27) (.leaf 54)) (.node (.leaf 62) (.leaf 34) (.leaf 55))) (.node (.node (.leaf 44) (.leaf 43) (.leaf 23)) (.node (.leaf 34) (.leaf 16) (.leaf 72)) (.node (.leaf 70) (.leaf 20) (.leaf 59))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 37) (.leaf 33) (.leaf 52)) (.node (.leaf 31) (.leaf 25) (.leaf 39)) (.node (.leaf 50) (.leaf 16) (.leaf 50))) (.node (.node (.leaf 45) (.leaf 23) (.leaf 20)) (.node (.leaf 41) (.leaf 15) (.leaf 47)) (.node (.leaf 50) (.leaf 23) (.leaf 47))) (.node (.node (.leaf 61) (.leaf 29) (.leaf 46)) (.node (.leaf 43) (.leaf 29) (.leaf 61)) (.node (.leaf 59) (.leaf 25) (.leaf 52))))
          (.node (.node (.node (.leaf 43) (.leaf 44) (.leaf 51)) (.node (.leaf 38) (.leaf 29) (.leaf 61)) (.node (.leaf 59) (.leaf 29) (.leaf 56))) (.node (.node (.leaf 31) (.leaf 32) (.leaf 34)) (.node (.leaf 29) (.leaf 32) (.leaf 61)) (.node (.leaf 38) (.leaf 30) (.leaf 46))) (.node (.node (.leaf 62) (.leaf 43) (.leaf 54)) (.node (.leaf 23) (.leaf 32) (.leaf 72)) (.node (.leaf 52) (.leaf 25) (.leaf 73))))
          (.node (.node (.node (.leaf 54) (.leaf 50) (.leaf 35)) (.node (.leaf 43) (.leaf 43) (.leaf 46)) (.node (.leaf 59) (.leaf 15) (.leaf 61))) (.node (.node (.leaf 30) (.leaf 32) (.leaf 41)) (.node (.leaf 34) (.leaf 16) (.leaf 62)) (.node (.leaf 50) (.leaf 16) (.leaf 42))) (.node (.node (.leaf 44) (.leaf 36) (.leaf 44)) (.node (.leaf 50) (.leaf 25) (.leaf 61)) (.node (.leaf 52) (.leaf 25) (.leaf 70)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 45) (.leaf 55)) (.node (.leaf 45) (.leaf 42) (.leaf 45)) (.node (.leaf 80) (.leaf 32) (.leaf 61))) (.node (.node (.leaf 45) (.leaf 38) (.leaf 26)) (.node (.leaf 54) (.leaf 29) (.leaf 61)) (.node (.leaf 35) (.leaf 32) (.leaf 36))) (.node (.node (.leaf 50) (.leaf 52) (.leaf 25)) (.node (.leaf 36) (.leaf 16) (.leaf 63)) (.node (.leaf 52) (.leaf 25) (.leaf 44))))
          (.node (.node (.node (.leaf 35) (.leaf 44) (.leaf 45)) (.node (.leaf 50) (.leaf 28) (.leaf 37)) (.node (.leaf 61) (.leaf 28) (.leaf 79))) (.node (.node (.leaf 36) (.leaf 44) (.leaf 20)) (.node (.leaf 44) (.leaf 25) (.leaf 59)) (.node (.leaf 43) (.leaf 25) (.leaf 77))) (.node (.node (.leaf 48) (.leaf 31) (.leaf 33)) (.node (.leaf 25) (.leaf 7) (.leaf 58)) (.node (.leaf 45) (.leaf 7) (.leaf 62))))
          (.node (.node (.node (.leaf 39) (.leaf 59) (.leaf 34)) (.node (.leaf 61) (.leaf 19) (.leaf 50)) (.node (.leaf 62) (.leaf 25) (.leaf 63))) (.node (.node (.leaf 33) (.leaf 21) (.leaf 25)) (.node (.leaf 43) (.leaf 18) (.leaf 49)) (.node (.leaf 52) (.leaf 21) (.leaf 44))) (.node (.node (.leaf 35) (.leaf 17) (.leaf 34)) (.node (.leaf 45) (.leaf 16) (.leaf 45)) (.node (.leaf 60) (.leaf 21) (.leaf 59)))))
        (.node
          (.node (.node (.node (.leaf 40) (.leaf 62) (.leaf 43)) (.node (.leaf 35) (.leaf 43) (.leaf 45)) (.node (.leaf 61) (.leaf 16) (.leaf 70))) (.node (.node (.leaf 29) (.leaf 33) (.leaf 36)) (.node (.leaf 52) (.leaf 61) (.leaf 45)) (.node (.leaf 52) (.leaf 23) (.leaf 52))) (.node (.node (.leaf 49) (.leaf 33) (.leaf 45)) (.node (.leaf 46) (.leaf 33) (.leaf 40)) (.node (.leaf 43) (.leaf 19) (.leaf 70))))
          (.node (.node (.node (.leaf 39) (.leaf 43) (.leaf 32)) (.node (.leaf 33) (.leaf 46) (.leaf 36)) (.node (.leaf 62) (.leaf 18) (.leaf 68))) (.node (.node (.leaf 48) (.leaf 32) (.leaf 20)) (.node (.leaf 52) (.leaf 19) (.leaf 48)) (.node (.leaf 43) (.leaf 26) (.leaf 52))) (.node (.node (.leaf 54) (.leaf 32) (.leaf 47)) (.node (.leaf 40) (.leaf 17) (.leaf 73)) (.node (.leaf 47) (.leaf 16) (.leaf 67))))
          (.node (.node (.node (.leaf 51) (.leaf 44) (.leaf 35)) (.node (.leaf 31) (.leaf 32) (.leaf 44)) (.node (.leaf 63) (.leaf 10) (.leaf 76))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 25)) (.node (.leaf 30) (.leaf 41) (.leaf 54)) (.node (.leaf 47) (.leaf 17) (.leaf 45))) (.node (.node (.leaf 48) (.leaf 32) (.leaf 30)) (.node (.leaf 32) (.leaf 43) (.leaf 65)) (.node (.leaf 53) (.leaf 9) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 48) (.leaf 40) (.leaf 70)) (.node (.leaf 52) (.leaf 25) (.leaf 40)) (.node (.leaf 61) (.leaf 17) (.leaf 65))) (.node (.node (.leaf 57) (.leaf 16) (.leaf 25)) (.node (.leaf 43) (.leaf 22) (.leaf 42)) (.node (.leaf 40) (.leaf 15) (.leaf 33))) (.node (.node (.leaf 52) (.leaf 36) (.leaf 44)) (.node (.leaf 49) (.leaf 17) (.leaf 57)) (.node (.leaf 36) (.leaf 24) (.leaf 58))))
          (.node (.node (.node (.leaf 41) (.leaf 27) (.leaf 65)) (.node (.leaf 52) (.leaf 54) (.leaf 48)) (.node (.leaf 53) (.leaf 39) (.leaf 61))) (.node (.node (.leaf 32) (.leaf 34) (.leaf 28)) (.node (.leaf 41) (.leaf 27) (.leaf 40)) (.node (.leaf 34) (.leaf 39) (.leaf 43))) (.node (.node (.leaf 60) (.leaf 29) (.leaf 35)) (.node (.leaf 43) (.leaf 25) (.leaf 56)) (.node (.leaf 50) (.leaf 23) (.leaf 72))))
          (.node (.node (.node (.leaf 54) (.leaf 51) (.leaf 43)) (.node (.leaf 40) (.leaf 31) (.leaf 59)) (.node (.leaf 80) (.leaf 16) (.leaf 70))) (.node (.node (.leaf 36) (.leaf 29) (.leaf 43)) (.node (.leaf 36) (.leaf 17) (.leaf 79)) (.node (.leaf 59) (.leaf 18) (.leaf 59))) (.node (.node (.leaf 41) (.leaf 54) (.leaf 37)) (.node (.leaf 31) (.leaf 27) (.leaf 61)) (.node (.leaf 52) (.leaf 32) (.leaf 73)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 43) (.leaf 55)) (.node (.leaf 39) (.leaf 24) (.leaf 61)) (.node (.leaf 68) (.leaf 25) (.leaf 79))) (.node (.node (.leaf 34) (.leaf 25) (.leaf 36)) (.node (.leaf 62) (.leaf 41) (.leaf 52)) (.node (.leaf 41) (.leaf 25) (.leaf 40))) (.node (.node (.leaf 50) (.leaf 52) (.leaf 27)) (.node (.leaf 54) (.leaf 17) (.leaf 63)) (.node (.leaf 52) (.leaf 12) (.leaf 49))))
          (.node (.node (.node (.leaf 34) (.leaf 34) (.leaf 50)) (.node (.leaf 33) (.leaf 38) (.leaf 45)) (.node (.leaf 52) (.leaf 12) (.leaf 64))) (.node (.node (.leaf 36) (.leaf 43) (.leaf 25)) (.node (.leaf 46) (.leaf 16) (.leaf 52)) (.node (.leaf 63) (.leaf 27) (.leaf 47))) (.node (.node (.leaf 61) (.leaf 34) (.leaf 52)) (.node (.leaf 50) (.leaf 14) (.leaf 64)) (.node (.leaf 46) (.leaf 9) (.leaf 58))))
          (.node (.node (.node (.leaf 61) (.leaf 45) (.leaf 43)) (.node (.leaf 41) (.leaf 25) (.leaf 68)) (.node (.leaf 58) (.leaf 30) (.leaf 55))) (.node (.node (.leaf 41) (.leaf 20) (.leaf 30)) (.node (.leaf 52) (.leaf 16) (.leaf 70)) (.node (.leaf 54) (.leaf 23) (.leaf 38))) (.node (.node (.leaf 50) (.leaf 34) (.leaf 52)) (.node (.leaf 43) (.leaf 22) (.leaf 52)) (.node (.leaf 70) (.leaf 34) (.leaf 58)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 45) (.leaf 41)) (.node (.leaf 34) (.leaf 26) (.leaf 52)) (.node (.leaf 49) (.leaf 16) (.leaf 56))) (.node (.node (.leaf 41) (.leaf 22) (.leaf 27)) (.node (.leaf 61) (.leaf 37) (.leaf 50)) (.node (.leaf 52) (.leaf 17) (.leaf 34))) (.node (.node (.leaf 79) (.leaf 37) (.leaf 29)) (.node (.leaf 45) (.leaf 36) (.leaf 56)) (.node (.leaf 38) (.leaf 21) (.leaf 47))))
          (.node (.node (.node (.leaf 50) (.leaf 26) (.leaf 34)) (.node (.leaf 41) (.leaf 37) (.leaf 49)) (.node (.leaf 50) (.leaf 16) (.leaf 80))) (.node (.node (.leaf 38) (.leaf 34) (.leaf 32)) (.node (.leaf 36) (.leaf 22) (.leaf 61)) (.node (.leaf 54) (.leaf 44) (.leaf 43))) (.node (.node (.leaf 63) (.leaf 43) (.leaf 33)) (.node (.leaf 24) (.leaf 17) (.leaf 78)) (.node (.leaf 59) (.leaf 23) (.leaf 73))))
          (.node (.node (.node (.leaf 51) (.leaf 39) (.leaf 55)) (.node (.leaf 48) (.leaf 43) (.leaf 41)) (.node (.leaf 79) (.leaf 9) (.leaf 60))) (.node (.node (.leaf 43) (.leaf 43) (.leaf 24)) (.node (.leaf 32) (.leaf 34) (.leaf 57)) (.node (.leaf 62) (.leaf 14) (.leaf 37))) (.node (.node (.leaf 64) (.leaf 45) (.leaf 25)) (.node (.leaf 43) (.leaf 26) (.leaf 71)) (.node (.leaf 59) (.leaf 18) (.leaf 80)))))))
def tropV10_1 : TriTree :=
  .node
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 38) (.leaf 35) (.leaf 41)) (.node (.leaf 34) (.leaf 24) (.leaf 41)) (.node (.leaf 53) (.leaf 18) (.leaf 45))) (.node (.node (.leaf 38) (.leaf 34) (.leaf 25)) (.node (.leaf 45) (.leaf 21) (.leaf 52)) (.node (.leaf 39) (.leaf 14) (.leaf 36))) (.node (.node (.leaf 52) (.leaf 31) (.leaf 38)) (.node (.leaf 34) (.leaf 34) (.leaf 56)) (.node (.leaf 47) (.leaf 28) (.leaf 40))))
          (.node (.node (.node (.leaf 34) (.leaf 30) (.leaf 43)) (.node (.leaf 43) (.leaf 50) (.leaf 40)) (.node (.leaf 68) (.leaf 34) (.leaf 59))) (.node (.node (.leaf 31) (.leaf 22) (.leaf 37)) (.node (.leaf 52) (.leaf 45) (.leaf 45)) (.node (.leaf 45) (.leaf 32) (.leaf 55))) (.node (.node (.leaf 74) (.leaf 18) (.leaf 46)) (.node (.leaf 34) (.leaf 18) (.leaf 54)) (.node (.leaf 68) (.leaf 13) (.leaf 79))))
          (.node (.node (.node (.leaf 43) (.leaf 62) (.leaf 34)) (.node (.leaf 34) (.leaf 25) (.leaf 44)) (.node (.leaf 79) (.leaf 23) (.leaf 53))) (.node (.node (.leaf 32) (.leaf 30) (.leaf 43)) (.node (.leaf 36) (.leaf 23) (.leaf 80)) (.node (.leaf 47) (.leaf 18) (.leaf 52))) (.node (.node (.leaf 43) (.leaf 30) (.leaf 27)) (.node (.leaf 41) (.leaf 13) (.leaf 79)) (.node (.leaf 52) (.leaf 25) (.leaf 76)))))
        (.node
          (.node (.node (.node (.leaf 37) (.leaf 54) (.leaf 57)) (.node (.leaf 32) (.leaf 33) (.leaf 38)) (.node (.leaf 61) (.leaf 28) (.leaf 48))) (.node (.node (.leaf 45) (.leaf 43) (.leaf 21)) (.node (.leaf 45) (.leaf 28) (.leaf 52)) (.node (.leaf 34) (.leaf 17) (.leaf 49))) (.node (.node (.leaf 40) (.leaf 44) (.leaf 26)) (.node (.leaf 52) (.leaf 15) (.leaf 44)) (.node (.leaf 70) (.leaf 32) (.leaf 70))))
          (.node (.node (.node (.leaf 29) (.leaf 44) (.leaf 50)) (.node (.leaf 36) (.leaf 30) (.leaf 61)) (.node (.leaf 52) (.leaf 15) (.leaf 79))) (.node (.node (.leaf 45) (.leaf 32) (.leaf 38)) (.node (.leaf 44) (.leaf 25) (.leaf 45)) (.node (.leaf 42) (.leaf 25) (.leaf 61))) (.node (.node (.leaf 70) (.leaf 27) (.leaf 40)) (.node (.leaf 36) (.leaf 15) (.leaf 70)) (.node (.leaf 42) (.leaf 25) (.leaf 61))))
          (.node (.node (.node (.leaf 50) (.leaf 52) (.leaf 43)) (.node (.leaf 45) (.leaf 25) (.leaf 55)) (.node (.leaf 61) (.leaf 16) (.leaf 46))) (.node (.node (.leaf 28) (.leaf 21) (.leaf 39)) (.node (.leaf 32) (.leaf 15) (.leaf 53)) (.node (.leaf 37) (.leaf 44) (.leaf 45))) (.node (.node (.leaf 59) (.leaf 22) (.leaf 26)) (.node (.leaf 43) (.leaf 25) (.leaf 76)) (.node (.leaf 70) (.leaf 25) (.leaf 57)))))
        (.node
          (.node (.node (.node (.leaf 59) (.leaf 43) (.leaf 55)) (.node (.leaf 28) (.leaf 61) (.leaf 45)) (.node (.leaf 79) (.leaf 25) (.leaf 61))) (.node (.node (.leaf 38) (.leaf 27) (.leaf 21)) (.node (.leaf 52) (.leaf 29) (.leaf 42)) (.node (.leaf 44) (.leaf 25) (.leaf 35))) (.node (.node (.leaf 52) (.leaf 52) (.leaf 38)) (.node (.leaf 36) (.leaf 21) (.leaf 50)) (.node (.leaf 38) (.leaf 18) (.leaf 67))))
          (.node (.node (.node (.leaf 61) (.leaf 38) (.leaf 31)) (.node (.leaf 30) (.leaf 46) (.leaf 47)) (.node (.leaf 61) (.leaf 15) (.leaf 80))) (.node (.node (.leaf 37) (.leaf 23) (.leaf 25)) (.node (.leaf 44) (.leaf 19) (.leaf 70)) (.node (.leaf 50) (.leaf 23) (.leaf 58))) (.node (.node (.leaf 52) (.leaf 34) (.leaf 33)) (.node (.leaf 25) (.leaf 23) (.leaf 60)) (.node (.leaf 50) (.leaf 19) (.leaf 63))))
          (.node (.node (.node (.leaf 61) (.leaf 34) (.leaf 34)) (.node (.leaf 45) (.leaf 24) (.leaf 50)) (.node (.leaf 80) (.leaf 7) (.leaf 70))) (.node (.node (.leaf 35) (.leaf 20) (.leaf 43)) (.node (.leaf 47) (.leaf 31) (.leaf 59)) (.node (.leaf 52) (.leaf 32) (.leaf 43))) (.node (.node (.leaf 52) (.leaf 26) (.leaf 25)) (.node (.leaf 35) (.leaf 13) (.leaf 80)) (.node (.leaf 70) (.leaf 27) (.leaf 65))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 58) (.leaf 46)) (.node (.leaf 36) (.leaf 43) (.leaf 41)) (.node (.leaf 49) (.leaf 20) (.leaf 59))) (.node (.node (.leaf 43) (.leaf 29) (.leaf 23)) (.node (.leaf 43) (.leaf 40) (.leaf 45)) (.node (.leaf 52) (.leaf 16) (.leaf 52))) (.node (.node (.leaf 40) (.leaf 41) (.leaf 45)) (.node (.leaf 43) (.leaf 17) (.leaf 61)) (.node (.leaf 43) (.leaf 24) (.leaf 46))))
          (.node (.node (.node (.leaf 34) (.leaf 43) (.leaf 61)) (.node (.leaf 33) (.leaf 31) (.leaf 41)) (.node (.leaf 52) (.leaf 44) (.leaf 60))) (.node (.node (.leaf 25) (.leaf 44) (.leaf 25)) (.node (.leaf 36) (.leaf 25) (.leaf 48)) (.node (.leaf 34) (.leaf 41) (.leaf 47))) (.node (.node (.leaf 60) (.leaf 22) (.leaf 70)) (.node (.leaf 25) (.leaf 38) (.leaf 62)) (.node (.leaf 55) (.leaf 16) (.leaf 79))))
          (.node (.node (.node (.leaf 39) (.leaf 43) (.leaf 35)) (.node (.leaf 32) (.leaf 24) (.leaf 68)) (.node (.leaf 62) (.leaf 40) (.leaf 59))) (.node (.node (.leaf 35) (.leaf 25) (.leaf 32)) (.node (.leaf 32) (.leaf 21) (.leaf 61)) (.node (.leaf 46) (.leaf 32) (.leaf 43))) (.node (.node (.leaf 43) (.leaf 34) (.leaf 33)) (.node (.leaf 39) (.leaf 18) (.leaf 61)) (.node (.leaf 48) (.leaf 16) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 55) (.leaf 44) (.leaf 59)) (.node (.leaf 48) (.leaf 34) (.leaf 41)) (.node (.leaf 67) (.leaf 22) (.leaf 49))) (.node (.node (.leaf 43) (.leaf 29) (.leaf 25)) (.node (.leaf 54) (.leaf 38) (.leaf 40)) (.node (.leaf 44) (.leaf 37) (.leaf 47))) (.node (.node (.leaf 47) (.leaf 41) (.leaf 38)) (.node (.leaf 46) (.leaf 18) (.leaf 72)) (.node (.leaf 41) (.leaf 25) (.leaf 63))))
          (.node (.node (.node (.leaf 41) (.leaf 40) (.leaf 45)) (.node (.leaf 52) (.leaf 39) (.leaf 45)) (.node (.leaf 52) (.leaf 25) (.leaf 75))) (.node (.node (.leaf 27) (.leaf 38) (.leaf 30)) (.node (.leaf 48) (.leaf 36) (.leaf 45)) (.node (.leaf 59) (.leaf 25) (.leaf 63))) (.node (.node (.leaf 53) (.leaf 34) (.leaf 33)) (.node (.leaf 28) (.leaf 14) (.leaf 61)) (.node (.leaf 52) (.leaf 5) (.leaf 61))))
          (.node (.node (.node (.leaf 39) (.leaf 53) (.leaf 28)) (.node (.leaf 57) (.leaf 34) (.leaf 52)) (.node (.leaf 62) (.leaf 25) (.leaf 52))) (.node (.node (.leaf 34) (.leaf 34) (.leaf 25)) (.node (.leaf 33) (.leaf 18) (.leaf 61)) (.node (.leaf 52) (.leaf 29) (.leaf 57))) (.node (.node (.leaf 36) (.leaf 34) (.leaf 44)) (.node (.leaf 52) (.leaf 15) (.leaf 63)) (.node (.leaf 61) (.leaf 32) (.leaf 59)))))
        (.node
          (.node (.node (.node (.leaf 44) (.leaf 43) (.leaf 52)) (.node (.leaf 32) (.leaf 52) (.leaf 43)) (.node (.leaf 56) (.leaf 9) (.leaf 70))) (.node (.node (.leaf 34) (.leaf 24) (.leaf 40)) (.node (.leaf 55) (.leaf 46) (.leaf 42)) (.node (.leaf 41) (.leaf 14) (.leaf 39))) (.node (.node (.leaf 50) (.leaf 43) (.leaf 43)) (.node (.leaf 54) (.leaf 23) (.leaf 45)) (.node (.leaf 50) (.leaf 28) (.leaf 50))))
          (.node (.node (.node (.leaf 43) (.leaf 52) (.leaf 50)) (.node (.leaf 34) (.leaf 43) (.leaf 34)) (.node (.leaf 59) (.leaf 18) (.leaf 79))) (.node (.node (.leaf 45) (.leaf 34) (.leaf 29)) (.node (.leaf 45) (.leaf 34) (.leaf 52)) (.node (.leaf 32) (.leaf 36) (.leaf 42))) (.node (.node (.leaf 45) (.leaf 34) (.leaf 52)) (.node (.leaf 34) (.leaf 23) (.leaf 70)) (.node (.leaf 68) (.leaf 14) (.leaf 72))))
          (.node (.node (.node (.leaf 68) (.leaf 43) (.leaf 43)) (.node (.leaf 34) (.leaf 21) (.leaf 39)) (.node (.leaf 62) (.leaf 16) (.leaf 70))) (.node (.node (.leaf 41) (.leaf 41) (.leaf 27)) (.node (.leaf 34) (.leaf 14) (.leaf 54)) (.node (.leaf 56) (.leaf 34) (.leaf 52))) (.node (.node (.leaf 52) (.leaf 31) (.leaf 32)) (.node (.leaf 34) (.leaf 38) (.leaf 62)) (.node (.leaf 48) (.leaf 7) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 37) (.leaf 49)) (.node (.leaf 36) (.leaf 27) (.leaf 56)) (.node (.leaf 53) (.leaf 34) (.leaf 52))) (.node (.node (.leaf 63) (.leaf 16) (.leaf 43)) (.node (.leaf 44) (.leaf 25) (.leaf 50)) (.node (.leaf 43) (.leaf 23) (.leaf 36))) (.node (.node (.leaf 46) (.leaf 34) (.leaf 40)) (.node (.leaf 31) (.leaf 14) (.leaf 44)) (.node (.leaf 38) (.leaf 25) (.leaf 47))))
          (.node (.node (.node (.leaf 45) (.leaf 25) (.leaf 59)) (.node (.leaf 41) (.leaf 37) (.leaf 47)) (.node (.leaf 45) (.leaf 20) (.leaf 70))) (.node (.node (.leaf 36) (.leaf 37) (.leaf 31)) (.node (.leaf 36) (.leaf 30) (.leaf 45)) (.node (.leaf 34) (.leaf 44) (.leaf 56))) (.node (.node (.leaf 70) (.leaf 21) (.leaf 39)) (.node (.leaf 39) (.leaf 34) (.leaf 68)) (.node (.leaf 53) (.leaf 16) (.leaf 79))))
          (.node (.node (.node (.leaf 51) (.leaf 61) (.leaf 55)) (.node (.leaf 41) (.leaf 43) (.leaf 52)) (.node (.leaf 76) (.leaf 14) (.leaf 70))) (.node (.node (.leaf 43) (.leaf 23) (.leaf 30)) (.node (.leaf 34) (.leaf 14) (.leaf 59)) (.node (.leaf 43) (.leaf 24) (.leaf 44))) (.node (.node (.leaf 38) (.leaf 49) (.leaf 42)) (.node (.leaf 43) (.leaf 23) (.leaf 56)) (.node (.leaf 61) (.leaf 34) (.leaf 68)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 52) (.leaf 70)) (.node (.leaf 34) (.leaf 26) (.leaf 63)) (.node (.leaf 59) (.leaf 23) (.leaf 61))) (.node (.node (.leaf 30) (.leaf 34) (.leaf 29)) (.node (.leaf 62) (.leaf 45) (.leaf 44)) (.node (.leaf 43) (.leaf 34) (.leaf 36))) (.node (.node (.leaf 59) (.leaf 50) (.leaf 25)) (.node (.leaf 51) (.leaf 16) (.leaf 58)) (.node (.leaf 46) (.leaf 23) (.leaf 54))))
          (.node (.node (.node (.leaf 38) (.leaf 30) (.leaf 28)) (.node (.leaf 43) (.leaf 43) (.leaf 54)) (.node (.leaf 67) (.leaf 25) (.leaf 56))) (.node (.node (.leaf 48) (.leaf 44) (.leaf 32)) (.node (.leaf 62) (.leaf 27) (.leaf 46)) (.node (.leaf 52) (.leaf 25) (.leaf 54))) (.node (.node (.leaf 59) (.leaf 18) (.leaf 43)) (.node (.leaf 27) (.leaf 9) (.leaf 72)) (.node (.leaf 41) (.leaf 5) (.leaf 76))))
          (.node (.node (.node (.leaf 41) (.leaf 44) (.leaf 44)) (.node (.leaf 38) (.leaf 32) (.leaf 56)) (.node (.leaf 54) (.leaf 25) (.leaf 49))) (.node (.node (.leaf 32) (.leaf 25) (.leaf 34)) (.node (.leaf 43) (.leaf 30) (.leaf 55)) (.node (.leaf 62) (.leaf 32) (.leaf 52))) (.node (.node (.leaf 45) (.leaf 25) (.leaf 43)) (.node (.leaf 41) (.leaf 25) (.leaf 54)) (.node (.leaf 77) (.leaf 25) (.leaf 70)))))
        (.node
          (.node (.node (.node (.leaf 68) (.leaf 52) (.leaf 43)) (.node (.leaf 25) (.leaf 32) (.leaf 44)) (.node (.leaf 50) (.leaf 25) (.leaf 47))) (.node (.node (.leaf 45) (.leaf 25) (.leaf 24)) (.node (.leaf 61) (.leaf 42) (.leaf 52)) (.node (.leaf 50) (.leaf 11) (.leaf 30))) (.node (.node (.leaf 68) (.leaf 36) (.leaf 31)) (.node (.leaf 43) (.leaf 39) (.leaf 48)) (.node (.leaf 59) (.leaf 13) (.leaf 59))))
          (.node (.node (.node (.leaf 43) (.leaf 27) (.leaf 37)) (.node (.leaf 32) (.leaf 61) (.leaf 48)) (.node (.leaf 61) (.leaf 30) (.leaf 80))) (.node (.node (.leaf 36) (.leaf 27) (.leaf 41)) (.node (.leaf 43) (.leaf 32) (.leaf 57)) (.node (.leaf 41) (.leaf 41) (.leaf 45))) (.node (.node (.leaf 52) (.leaf 23) (.leaf 36)) (.node (.leaf 26) (.leaf 25) (.leaf 71)) (.node (.leaf 52) (.leaf 25) (.leaf 80))))
          (.node (.node (.node (.leaf 52) (.leaf 50) (.leaf 43)) (.node (.leaf 45) (.leaf 23) (.leaf 38)) (.node (.leaf 61) (.leaf 4) (.leaf 65))) (.node (.node (.leaf 34) (.leaf 28) (.leaf 28)) (.node (.leaf 36) (.leaf 17) (.leaf 59)) (.node (.leaf 62) (.leaf 18) (.leaf 41))) (.node (.node (.leaf 64) (.leaf 52) (.leaf 43)) (.node (.leaf 32) (.leaf 23) (.leaf 60)) (.node (.leaf 69) (.leaf 10) (.leaf 80)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 38) (.leaf 43) (.leaf 40)) (.node (.leaf 45) (.leaf 23) (.leaf 52)) (.node (.leaf 55) (.leaf 25) (.leaf 51))) (.node (.node (.leaf 42) (.leaf 19) (.leaf 27)) (.node (.leaf 36) (.leaf 27) (.leaf 61)) (.node (.leaf 58) (.leaf 21) (.leaf 36))) (.node (.node (.leaf 42) (.leaf 52) (.leaf 37)) (.node (.leaf 36) (.leaf 32) (.leaf 49)) (.node (.leaf 54) (.leaf 34) (.leaf 44))))
          (.node (.node (.node (.leaf 41) (.leaf 41) (.leaf 47)) (.node (.leaf 29) (.leaf 40) (.leaf 50)) (.node (.leaf 61) (.leaf 33) (.leaf 68))) (.node (.node (.leaf 32) (.leaf 27) (.leaf 30)) (.node (.leaf 41) (.leaf 52) (.leaf 52)) (.node (.leaf 43) (.leaf 44) (.leaf 76))) (.node (.node (.leaf 64) (.leaf 40) (.leaf 61)) (.node (.leaf 29) (.leaf 15) (.leaf 55)) (.node (.leaf 58) (.leaf 16) (.leaf 70))))
          (.node (.node (.node (.leaf 39) (.leaf 59) (.leaf 45)) (.node (.leaf 38) (.leaf 26) (.leaf 46)) (.node (.leaf 79) (.leaf 16) (.leaf 48))) (.node (.node (.leaf 50) (.leaf 26) (.leaf 50)) (.node (.leaf 48) (.leaf 32) (.leaf 66)) (.node (.leaf 54) (.leaf 13) (.leaf 46))) (.node (.node (.leaf 45) (.leaf 39) (.leaf 32)) (.node (.leaf 61) (.leaf 9) (.leaf 61)) (.node (.leaf 60) (.leaf 27) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 35) (.leaf 62) (.leaf 60)) (.node (.leaf 33) (.leaf 34) (.leaf 42)) (.node (.leaf 66) (.leaf 25) (.leaf 70))) (.node (.node (.leaf 41) (.leaf 24) (.leaf 23)) (.node (.leaf 52) (.leaf 26) (.leaf 41)) (.node (.leaf 52) (.leaf 13) (.leaf 52))) (.node (.node (.leaf 50) (.leaf 39) (.leaf 36)) (.node (.leaf 56) (.leaf 32) (.leaf 61)) (.node (.leaf 49) (.leaf 46) (.leaf 70))))
          (.node (.node (.node (.leaf 40) (.leaf 39) (.leaf 61)) (.node (.leaf 35) (.leaf 31) (.leaf 42)) (.node (.leaf 47) (.leaf 32) (.leaf 61))) (.node (.node (.leaf 52) (.leaf 44) (.leaf 43)) (.node (.leaf 52) (.leaf 32) (.leaf 45)) (.node (.leaf 38) (.leaf 37) (.leaf 64))) (.node (.node (.leaf 70) (.leaf 25) (.leaf 35)) (.node (.leaf 41) (.leaf 20) (.leaf 79)) (.node (.leaf 38) (.leaf 21) (.leaf 79))))
          (.node (.node (.node (.leaf 49) (.leaf 50) (.leaf 32)) (.node (.leaf 43) (.leaf 32) (.leaf 73)) (.node (.leaf 59) (.leaf 18) (.leaf 61))) (.node (.node (.leaf 38) (.leaf 32) (.leaf 44)) (.node (.leaf 35) (.leaf 11) (.leaf 61)) (.node (.leaf 39) (.leaf 34) (.leaf 36))) (.node (.node (.leaf 43) (.leaf 34) (.leaf 27)) (.node (.leaf 52) (.leaf 25) (.leaf 63)) (.node (.leaf 80) (.leaf 16) (.leaf 60)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 41) (.leaf 44)) (.node (.leaf 25) (.leaf 40) (.leaf 41)) (.node (.leaf 68) (.leaf 25) (.leaf 51))) (.node (.node (.leaf 30) (.leaf 25) (.leaf 23)) (.node (.leaf 60) (.leaf 34) (.leaf 46)) (.node (.leaf 40) (.leaf 25) (.leaf 36))) (.node (.node (.leaf 55) (.leaf 41) (.leaf 27)) (.node (.leaf 35) (.leaf 29) (.leaf 70)) (.node (.leaf 47) (.leaf 17) (.leaf 58))))
          (.node (.node (.node (.leaf 46) (.leaf 36) (.leaf 45)) (.node (.leaf 35) (.leaf 49) (.leaf 52)) (.node (.leaf 49) (.leaf 11) (.leaf 73))) (.node (.node (.leaf 36) (.leaf 18) (.leaf 34)) (.node (.leaf 43) (.leaf 19) (.leaf 70)) (.node (.leaf 57) (.leaf 17) (.leaf 47))) (.node (.node (.leaf 47) (.leaf 41) (.leaf 36)) (.node (.leaf 43) (.leaf 14) (.leaf 68)) (.node (.leaf 48) (.leaf 27) (.leaf 65))))
          (.node (.node (.node (.leaf 61) (.leaf 37) (.leaf 26)) (.node (.leaf 43) (.leaf 34) (.leaf 52)) (.node (.leaf 68) (.leaf 11) (.leaf 77))) (.node (.node (.leaf 35) (.leaf 34) (.leaf 34)) (.node (.leaf 36) (.leaf 22) (.leaf 61)) (.node (.leaf 51) (.leaf 34) (.leaf 55))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 26)) (.node (.leaf 41) (.leaf 13) (.leaf 76)) (.node (.leaf 50) (.leaf 16) (.leaf 66))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 43) (.leaf 54)) (.node (.leaf 23) (.leaf 39) (.leaf 38)) (.node (.leaf 66) (.leaf 14) (.leaf 59))) (.node (.node (.leaf 59) (.leaf 21) (.leaf 26)) (.node (.leaf 55) (.leaf 26) (.leaf 52)) (.node (.leaf 41) (.leaf 14) (.leaf 36))) (.node (.node (.leaf 50) (.leaf 43) (.leaf 39)) (.node (.leaf 34) (.leaf 34) (.leaf 63)) (.node (.leaf 43) (.leaf 26) (.leaf 45))))
          (.node (.node (.node (.leaf 31) (.leaf 44) (.leaf 42)) (.node (.leaf 41) (.leaf 43) (.leaf 51)) (.node (.leaf 54) (.leaf 41) (.leaf 61))) (.node (.node (.leaf 36) (.leaf 21) (.leaf 32)) (.node (.leaf 29) (.leaf 20) (.leaf 58)) (.node (.leaf 41) (.leaf 36) (.leaf 45))) (.node (.node (.leaf 61) (.leaf 25) (.leaf 48)) (.node (.leaf 27) (.leaf 17) (.leaf 61)) (.node (.leaf 77) (.leaf 28) (.leaf 80))))
          (.node (.node (.node (.leaf 48) (.leaf 45) (.leaf 43)) (.node (.leaf 34) (.leaf 25) (.leaf 43)) (.node (.leaf 61) (.leaf 23) (.leaf 69))) (.node (.node (.leaf 34) (.leaf 23) (.leaf 55)) (.node (.leaf 34) (.leaf 22) (.leaf 70)) (.node (.leaf 54) (.leaf 18) (.leaf 44))) (.node (.node (.leaf 50) (.leaf 33) (.leaf 28)) (.node (.leaf 39) (.leaf 19) (.leaf 70)) (.node (.leaf 53) (.leaf 14) (.leaf 75)))))
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 45) (.leaf 50)) (.node (.leaf 43) (.leaf 34) (.leaf 59)) (.node (.leaf 77) (.leaf 14) (.leaf 52))) (.node (.node (.leaf 32) (.leaf 39) (.leaf 20)) (.node (.leaf 41) (.leaf 30) (.leaf 50)) (.node (.leaf 43) (.leaf 19) (.leaf 32))) (.node (.node (.leaf 68) (.leaf 43) (.leaf 40)) (.node (.leaf 43) (.leaf 24) (.leaf 73)) (.node (.leaf 38) (.leaf 34) (.leaf 48))))
          (.node (.node (.node (.leaf 45) (.leaf 32) (.leaf 52)) (.node (.leaf 41) (.leaf 32) (.leaf 45)) (.node (.leaf 50) (.leaf 43) (.leaf 77))) (.node (.node (.leaf 32) (.leaf 44) (.leaf 27)) (.node (.leaf 52) (.leaf 31) (.leaf 49)) (.node (.leaf 44) (.leaf 34) (.leaf 52))) (.node (.node (.leaf 48) (.leaf 29) (.leaf 35)) (.node (.leaf 23) (.leaf 14) (.leaf 64)) (.node (.leaf 52) (.leaf 23) (.leaf 56))))
          (.node (.node (.node (.leaf 50) (.leaf 61) (.leaf 36)) (.node (.leaf 62) (.leaf 27) (.leaf 47)) (.node (.leaf 61) (.leaf 11) (.leaf 60))) (.node (.node (.leaf 35) (.leaf 25) (.leaf 25)) (.node (.leaf 35) (.leaf 11) (.leaf 53)) (.node (.leaf 61) (.leaf 22) (.leaf 44))) (.node (.node (.leaf 37) (.leaf 29) (.leaf 44)) (.node (.leaf 36) (.leaf 11) (.leaf 55)) (.node (.leaf 61) (.leaf 30) (.leaf 51)))))
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 52) (.leaf 41)) (.node (.leaf 34) (.leaf 42) (.leaf 43)) (.node (.leaf 56) (.leaf 16) (.leaf 51))) (.node (.node (.leaf 30) (.leaf 32) (.leaf 34)) (.node (.leaf 53) (.leaf 45) (.leaf 37)) (.node (.leaf 43) (.leaf 23) (.leaf 47))) (.node (.node (.leaf 53) (.leaf 37) (.leaf 52)) (.node (.leaf 51) (.leaf 32) (.leaf 54)) (.node (.leaf 46) (.leaf 25) (.leaf 57))))
          (.node (.node (.node (.leaf 44) (.leaf 40) (.leaf 28)) (.node (.leaf 43) (.leaf 46) (.leaf 34)) (.node (.leaf 62) (.leaf 16) (.leaf 65))) (.node (.node (.leaf 61) (.leaf 25) (.leaf 18)) (.node (.leaf 41) (.leaf 25) (.leaf 50)) (.node (.leaf 52) (.leaf 43) (.leaf 43))) (.node (.node (.leaf 61) (.leaf 27) (.leaf 36)) (.node (.leaf 31) (.leaf 11) (.leaf 80)) (.node (.leaf 47) (.leaf 6) (.leaf 60))))
          (.node (.node (.node (.leaf 59) (.leaf 44) (.leaf 41)) (.node (.leaf 30) (.leaf 25) (.leaf 43)) (.node (.leaf 70) (.leaf 25) (.leaf 80))) (.node (.node (.leaf 43) (.leaf 28) (.leaf 41)) (.node (.leaf 26) (.leaf 25) (.leaf 54)) (.node (.leaf 51) (.leaf 20) (.leaf 36))) (.node (.node (.leaf 46) (.leaf 36) (.leaf 26)) (.node (.leaf 28) (.leaf 27) (.leaf 60)) (.node (.leaf 59) (.leaf 9) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 67) (.leaf 26) (.leaf 57)) (.node (.leaf 48) (.leaf 23) (.leaf 43)) (.node (.leaf 51) (.leaf 16) (.leaf 46))) (.node (.node (.leaf 52) (.leaf 18) (.leaf 39)) (.node (.leaf 45) (.leaf 38) (.leaf 52)) (.node (.leaf 43) (.leaf 11) (.leaf 32))) (.node (.node (.leaf 40) (.leaf 35) (.leaf 32)) (.node (.leaf 43) (.leaf 16) (.leaf 45)) (.node (.leaf 50) (.leaf 36) (.leaf 57))))
          (.node (.node (.node (.leaf 45) (.leaf 33) (.leaf 52)) (.node (.leaf 32) (.leaf 61) (.leaf 57)) (.node (.leaf 52) (.leaf 25) (.leaf 55))) (.node (.node (.leaf 32) (.leaf 42) (.leaf 43)) (.node (.leaf 43) (.leaf 35) (.leaf 40)) (.node (.leaf 41) (.leaf 37) (.leaf 54))) (.node (.node (.leaf 77) (.leaf 27) (.leaf 38)) (.node (.leaf 28) (.leaf 19) (.leaf 59)) (.node (.leaf 47) (.leaf 25) (.leaf 80))))
          (.node (.node (.node (.leaf 52) (.leaf 42) (.leaf 43)) (.node (.leaf 45) (.leaf 34) (.leaf 55)) (.node (.leaf 65) (.leaf 19) (.leaf 56))) (.node (.node (.leaf 43) (.leaf 27) (.leaf 36)) (.node (.leaf 32) (.leaf 14) (.leaf 79)) (.node (.leaf 36) (.leaf 23) (.leaf 48))) (.node (.node (.leaf 59) (.leaf 52) (.leaf 34)) (.node (.leaf 29) (.leaf 27) (.leaf 53)) (.node (.leaf 48) (.leaf 31) (.leaf 72)))))
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 54) (.leaf 63)) (.node (.leaf 35) (.leaf 41) (.leaf 52)) (.node (.leaf 68) (.leaf 18) (.leaf 57))) (.node (.node (.leaf 41) (.leaf 26) (.leaf 27)) (.node (.leaf 52) (.leaf 43) (.leaf 39)) (.node (.leaf 59) (.leaf 19) (.leaf 43))) (.node (.node (.leaf 52) (.leaf 59) (.leaf 26)) (.node (.leaf 52) (.leaf 11) (.leaf 48)) (.node (.leaf 56) (.leaf 16) (.leaf 54))))
          (.node (.node (.node (.leaf 30) (.leaf 41) (.leaf 30)) (.node (.leaf 34) (.leaf 32) (.leaf 50)) (.node (.leaf 43) (.leaf 24) (.leaf 77))) (.node (.node (.leaf 36) (.leaf 43) (.leaf 34)) (.node (.leaf 62) (.leaf 20) (.leaf 70)) (.node (.leaf 44) (.leaf 33) (.leaf 66))) (.node (.node (.leaf 69) (.leaf 40) (.leaf 61)) (.node (.leaf 31) (.leaf 22) (.leaf 79)) (.node (.leaf 44) (.leaf 7) (.leaf 67))))
          (.node (.node (.node (.leaf 51) (.leaf 52) (.leaf 33)) (.node (.leaf 42) (.leaf 46) (.leaf 61)) (.node (.leaf 62) (.leaf 43) (.leaf 53))) (.node (.node (.leaf 58) (.leaf 31) (.leaf 36)) (.node (.leaf 55) (.leaf 16) (.leaf 61)) (.node (.leaf 50) (.leaf 44) (.leaf 47))) (.node (.node (.leaf 54) (.leaf 32) (.leaf 44)) (.node (.leaf 40) (.leaf 16) (.leaf 46)) (.node (.leaf 70) (.leaf 17) (.leaf 75)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 41) (.leaf 43)) (.node (.leaf 32) (.leaf 34) (.leaf 41)) (.node (.leaf 59) (.leaf 31) (.leaf 52))) (.node (.node (.leaf 43) (.leaf 32) (.leaf 26)) (.node (.leaf 62) (.leaf 37) (.leaf 43)) (.node (.leaf 59) (.leaf 22) (.leaf 36))) (.node (.node (.leaf 58) (.leaf 35) (.leaf 28)) (.node (.leaf 39) (.leaf 34) (.leaf 61)) (.node (.leaf 49) (.leaf 32) (.leaf 59))))
          (.node (.node (.node (.leaf 34) (.leaf 25) (.leaf 42)) (.node (.leaf 50) (.leaf 48) (.leaf 36)) (.node (.leaf 52) (.leaf 16) (.leaf 71))) (.node (.node (.leaf 43) (.leaf 25) (.leaf 30)) (.node (.leaf 31) (.leaf 18) (.leaf 67)) (.node (.leaf 61) (.leaf 31) (.leaf 44))) (.node (.node (.leaf 60) (.leaf 34) (.leaf 35)) (.node (.leaf 41) (.leaf 29) (.leaf 80)) (.node (.leaf 55) (.leaf 25) (.leaf 77))))
          (.node (.node (.node (.leaf 47) (.leaf 43) (.leaf 28)) (.node (.leaf 41) (.leaf 34) (.leaf 58)) (.node (.leaf 79) (.leaf 5) (.leaf 63))) (.node (.node (.leaf 34) (.leaf 37) (.leaf 36)) (.node (.leaf 50) (.leaf 18) (.leaf 54)) (.node (.leaf 61) (.leaf 20) (.leaf 36))) (.node (.node (.leaf 49) (.leaf 36) (.leaf 26)) (.node (.leaf 40) (.leaf 12) (.leaf 70)) (.node (.leaf 58) (.leaf 15) (.leaf 76)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 41) (.leaf 59)) (.node (.leaf 52) (.leaf 22) (.leaf 45)) (.node (.leaf 61) (.leaf 25) (.leaf 47))) (.node (.node (.leaf 38) (.leaf 34) (.leaf 29)) (.node (.leaf 43) (.leaf 24) (.leaf 54)) (.node (.leaf 43) (.leaf 27) (.leaf 34))) (.node (.node (.leaf 38) (.leaf 41) (.leaf 41)) (.node (.leaf 34) (.leaf 34) (.leaf 59)) (.node (.leaf 49) (.leaf 28) (.leaf 52))))
          (.node (.node (.node (.leaf 27) (.leaf 36) (.leaf 45)) (.node (.leaf 34) (.leaf 37) (.leaf 52)) (.node (.leaf 52) (.leaf 34) (.leaf 61))) (.node (.node (.leaf 34) (.leaf 24) (.leaf 34)) (.node (.leaf 31) (.leaf 36) (.leaf 45)) (.node (.leaf 52) (.leaf 41) (.leaf 63))) (.node (.node (.leaf 80) (.leaf 26) (.leaf 41)) (.node (.leaf 20) (.leaf 16) (.leaf 59)) (.node (.leaf 61) (.leaf 15) (.leaf 71))))
          (.node (.node (.node (.leaf 40) (.leaf 53) (.leaf 52)) (.node (.leaf 30) (.leaf 26) (.leaf 47)) (.node (.leaf 68) (.leaf 20) (.leaf 59))) (.node (.node (.leaf 43) (.leaf 36) (.leaf 45)) (.node (.leaf 34) (.leaf 24) (.leaf 68)) (.node (.leaf 39) (.leaf 22) (.leaf 70))) (.node (.node (.leaf 45) (.leaf 32) (.leaf 41)) (.node (.leaf 46) (.leaf 16) (.leaf 59)) (.node (.leaf 61) (.leaf 34) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 37) (.leaf 62) (.leaf 54)) (.node (.leaf 34) (.leaf 36) (.leaf 43)) (.node (.leaf 64) (.leaf 36) (.leaf 70))) (.node (.node (.leaf 57) (.leaf 25) (.leaf 41)) (.node (.leaf 44) (.leaf 24) (.leaf 41)) (.node (.leaf 45) (.leaf 20) (.leaf 43))) (.node (.node (.leaf 46) (.leaf 43) (.leaf 43)) (.node (.leaf 46) (.leaf 16) (.leaf 49)) (.node (.leaf 55) (.leaf 19) (.leaf 52))))
          (.node (.node (.node (.leaf 30) (.leaf 44) (.leaf 40)) (.node (.leaf 35) (.leaf 43) (.leaf 50)) (.node (.leaf 52) (.leaf 19) (.leaf 67))) (.node (.node (.leaf 36) (.leaf 26) (.leaf 22)) (.node (.leaf 41) (.leaf 34) (.leaf 63)) (.node (.leaf 43) (.leaf 21) (.leaf 63))) (.node (.node (.leaf 50) (.leaf 18) (.leaf 43)) (.node (.leaf 36) (.leaf 20) (.leaf 75)) (.node (.leaf 58) (.leaf 16) (.leaf 60))))
          (.node (.node (.node (.leaf 66) (.leaf 61) (.leaf 37)) (.node (.leaf 59) (.leaf 34) (.leaf 63)) (.node (.leaf 54) (.leaf 24) (.leaf 48))) (.node (.node (.leaf 34) (.leaf 34) (.leaf 48)) (.node (.leaf 43) (.leaf 23) (.leaf 58)) (.node (.leaf 39) (.leaf 36) (.leaf 43))) (.node (.node (.leaf 43) (.leaf 25) (.leaf 26)) (.node (.leaf 54) (.leaf 34) (.leaf 52)) (.node (.leaf 70) (.leaf 14) (.leaf 59)))))
        (.node
          (.node (.node (.node (.leaf 54) (.leaf 34) (.leaf 43)) (.node (.leaf 36) (.leaf 50) (.leaf 57)) (.node (.leaf 61) (.leaf 34) (.leaf 56))) (.node (.node (.leaf 27) (.leaf 43) (.leaf 34)) (.node (.leaf 61) (.leaf 30) (.leaf 36)) (.node (.leaf 44) (.leaf 20) (.leaf 38))) (.node (.node (.leaf 77) (.leaf 43) (.leaf 38)) (.node (.leaf 34) (.leaf 21) (.leaf 70)) (.node (.leaf 54) (.leaf 13) (.leaf 70))))
          (.node (.node (.node (.leaf 45) (.leaf 43) (.leaf 39)) (.node (.leaf 34) (.leaf 61) (.leaf 39)) (.node (.leaf 50) (.leaf 23) (.leaf 72))) (.node (.node (.leaf 36) (.leaf 24) (.leaf 19)) (.node (.leaf 50) (.leaf 23) (.leaf 50)) (.node (.leaf 44) (.leaf 25) (.leaf 36))) (.node (.node (.leaf 50) (.leaf 45) (.leaf 34)) (.node (.leaf 39) (.leaf 23) (.leaf 73)) (.node (.leaf 47) (.leaf 16) (.leaf 60))))
          (.node (.node (.node (.leaf 66) (.leaf 42) (.leaf 38)) (.node (.leaf 32) (.leaf 35) (.leaf 42)) (.node (.leaf 68) (.leaf 16) (.leaf 70))) (.node (.node (.leaf 35) (.leaf 29) (.leaf 34)) (.node (.leaf 36) (.leaf 32) (.leaf 42)) (.node (.leaf 62) (.leaf 25) (.leaf 54))) (.node (.node (.leaf 38) (.leaf 30) (.leaf 26)) (.node (.leaf 45) (.leaf 15) (.leaf 70)) (.node (.leaf 57) (.leaf 16) (.leaf 65))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 28) (.leaf 54)) (.node (.leaf 32) (.leaf 28) (.leaf 43)) (.node (.leaf 59) (.leaf 13) (.leaf 54))) (.node (.node (.leaf 44) (.leaf 15) (.leaf 20)) (.node (.leaf 43) (.leaf 27) (.leaf 44)) (.node (.leaf 43) (.leaf 9) (.leaf 48))) (.node (.node (.leaf 52) (.leaf 29) (.leaf 56)) (.node (.leaf 45) (.leaf 19) (.leaf 52)) (.node (.leaf 40) (.leaf 28) (.leaf 43))))
          (.node (.node (.node (.leaf 38) (.leaf 41) (.leaf 50)) (.node (.leaf 32) (.leaf 31) (.leaf 61)) (.node (.leaf 68) (.leaf 32) (.leaf 56))) (.node (.node (.leaf 43) (.leaf 31) (.leaf 34)) (.node (.leaf 33) (.leaf 21) (.leaf 44)) (.node (.leaf 45) (.leaf 37) (.leaf 52))) (.node (.node (.leaf 61) (.leaf 38) (.leaf 47)) (.node (.leaf 30) (.leaf 21) (.leaf 70)) (.node (.leaf 63) (.leaf 16) (.leaf 80))))
          (.node (.node (.node (.leaf 36) (.leaf 46) (.leaf 41)) (.node (.leaf 30) (.leaf 36) (.leaf 56)) (.node (.leaf 62) (.leaf 25) (.leaf 58))) (.node (.node (.leaf 28) (.leaf 21) (.leaf 43)) (.node (.leaf 29) (.leaf 23) (.leaf 56)) (.node (.leaf 51) (.leaf 25) (.leaf 52))) (.node (.node (.leaf 46) (.leaf 33) (.leaf 34)) (.node (.leaf 44) (.leaf 14) (.leaf 70)) (.node (.leaf 57) (.leaf 16) (.leaf 77)))))
        (.node
          (.node (.node (.node (.leaf 58) (.leaf 52) (.leaf 52)) (.node (.leaf 61) (.leaf 52) (.leaf 44)) (.node (.leaf 79) (.leaf 21) (.leaf 47))) (.node (.node (.leaf 52) (.leaf 34) (.leaf 19)) (.node (.leaf 61) (.leaf 26) (.leaf 52)) (.node (.leaf 43) (.leaf 21) (.leaf 35))) (.node (.node (.leaf 45) (.leaf 62) (.leaf 27)) (.node (.leaf 33) (.leaf 23) (.leaf 61)) (.node (.leaf 59) (.leaf 19) (.leaf 52))))
          (.node (.node (.node (.leaf 43) (.leaf 44) (.leaf 42)) (.node (.leaf 43) (.leaf 35) (.leaf 43)) (.node (.leaf 59) (.leaf 23) (.leaf 73))) (.node (.node (.leaf 50) (.leaf 44) (.leaf 27)) (.node (.leaf 46) (.leaf 18) (.leaf 54)) (.node (.leaf 47) (.leaf 19) (.leaf 60))) (.node (.node (.leaf 59) (.leaf 43) (.leaf 32)) (.node (.leaf 27) (.leaf 7) (.leaf 56)) (.node (.leaf 48) (.leaf 16) (.leaf 61))))
          (.node (.node (.node (.leaf 43) (.leaf 54) (.leaf 27)) (.node (.leaf 52) (.leaf 23) (.leaf 54)) (.node (.leaf 59) (.leaf 12) (.leaf 61))) (.node (.node (.leaf 43) (.leaf 29) (.leaf 34)) (.node (.leaf 36) (.leaf 17) (.leaf 54)) (.node (.leaf 41) (.leaf 27) (.leaf 43))) (.node (.node (.leaf 49) (.leaf 22) (.leaf 36)) (.node (.leaf 50) (.leaf 17) (.leaf 49)) (.node (.leaf 63) (.leaf 29) (.leaf 54)))))
        (.node
          (.node (.node (.node (.leaf 44) (.leaf 54) (.leaf 36)) (.node (.leaf 32) (.leaf 33) (.leaf 52)) (.node (.leaf 77) (.leaf 11) (.leaf 55))) (.node (.node (.leaf 41) (.leaf 49) (.leaf 34)) (.node (.leaf 52) (.leaf 39) (.leaf 44)) (.node (.leaf 62) (.leaf 22) (.leaf 38))) (.node (.node (.leaf 47) (.leaf 34) (.leaf 41)) (.node (.leaf 52) (.leaf 46) (.leaf 45)) (.node (.leaf 54) (.leaf 17) (.leaf 60))))
          (.node (.node (.node (.leaf 40) (.leaf 41) (.leaf 31)) (.node (.leaf 43) (.leaf 41) (.leaf 50)) (.node (.leaf 62) (.leaf 17) (.leaf 79))) (.node (.node (.leaf 38) (.leaf 43) (.leaf 20)) (.node (.leaf 59) (.leaf 31) (.leaf 59)) (.node (.leaf 41) (.leaf 28) (.leaf 66))) (.node (.node (.leaf 48) (.leaf 25) (.leaf 48)) (.node (.leaf 46) (.leaf 18) (.leaf 80)) (.node (.leaf 58) (.leaf 9) (.leaf 76))))
          (.node (.node (.node (.leaf 53) (.leaf 40) (.leaf 30)) (.node (.leaf 41) (.leaf 27) (.leaf 45)) (.node (.leaf 57) (.leaf 22) (.leaf 70))) (.node (.node (.leaf 59) (.leaf 31) (.leaf 32)) (.node (.leaf 28) (.leaf 32) (.leaf 49)) (.node (.leaf 52) (.leaf 23) (.leaf 50))) (.node (.node (.leaf 54) (.leaf 29) (.leaf 26)) (.node (.leaf 26) (.leaf 25) (.leaf 63)) (.node (.leaf 59) (.leaf 7) (.leaf 79))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 40) (.leaf 59)) (.node (.leaf 35) (.leaf 19) (.leaf 45)) (.node (.leaf 52) (.leaf 18) (.leaf 70))) (.node (.node (.leaf 44) (.leaf 17) (.leaf 28)) (.node (.leaf 52) (.leaf 27) (.leaf 41)) (.node (.leaf 41) (.leaf 18) (.leaf 34))) (.node (.node (.leaf 44) (.leaf 34) (.leaf 52)) (.node (.leaf 34) (.leaf 20) (.leaf 50)) (.node (.leaf 33) (.leaf 27) (.leaf 45))))
          (.node (.node (.node (.leaf 52) (.leaf 25) (.leaf 61)) (.node (.leaf 58) (.leaf 48) (.leaf 59)) (.node (.leaf 45) (.leaf 25) (.leaf 61))) (.node (.node (.leaf 34) (.leaf 34) (.leaf 27)) (.node (.leaf 31) (.leaf 23) (.leaf 44)) (.node (.leaf 41) (.leaf 43) (.leaf 39))) (.node (.node (.leaf 70) (.leaf 27) (.leaf 50)) (.node (.leaf 25) (.leaf 34) (.leaf 68)) (.node (.leaf 54) (.leaf 25) (.leaf 66))))
          (.node (.node (.node (.leaf 43) (.leaf 50) (.leaf 52)) (.node (.leaf 43) (.leaf 34) (.leaf 73)) (.node (.leaf 80) (.leaf 27) (.leaf 57))) (.node (.node (.leaf 44) (.leaf 18) (.leaf 36)) (.node (.leaf 50) (.leaf 17) (.leaf 70)) (.node (.leaf 39) (.leaf 10) (.leaf 52))) (.node (.node (.leaf 49) (.leaf 43) (.leaf 31)) (.node (.leaf 36) (.leaf 18) (.leaf 48)) (.node (.leaf 52) (.leaf 34) (.leaf 77)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 39) (.leaf 55)) (.node (.leaf 43) (.leaf 21) (.leaf 46)) (.node (.leaf 62) (.leaf 15) (.leaf 67))) (.node (.node (.leaf 36) (.leaf 34) (.leaf 31)) (.node (.leaf 60) (.leaf 52) (.leaf 43)) (.node (.leaf 43) (.leaf 34) (.leaf 35))) (.node (.node (.leaf 55) (.leaf 52) (.leaf 41)) (.node (.leaf 49) (.leaf 20) (.leaf 70)) (.node (.leaf 53) (.leaf 16) (.leaf 54))))
          (.node (.node (.node (.leaf 31) (.leaf 38) (.leaf 36)) (.node (.leaf 34) (.leaf 34) (.leaf 52)) (.node (.leaf 52) (.leaf 16) (.leaf 63))) (.node (.node (.leaf 37) (.leaf 44) (.leaf 31)) (.node (.leaf 49) (.leaf 19) (.leaf 70)) (.node (.leaf 70) (.leaf 22) (.leaf 53))) (.node (.node (.leaf 58) (.leaf 26) (.leaf 42)) (.node (.leaf 34) (.leaf 21) (.leaf 61)) (.node (.leaf 45) (.leaf 16) (.leaf 58))))
          (.node (.node (.node (.leaf 61) (.leaf 44) (.leaf 31)) (.node (.leaf 38) (.leaf 19) (.leaf 64)) (.node (.leaf 62) (.leaf 30) (.leaf 57))) (.node (.node (.leaf 43) (.leaf 18) (.leaf 43)) (.node (.leaf 40) (.leaf 15) (.leaf 79)) (.node (.leaf 49) (.leaf 21) (.leaf 42))) (.node (.node (.leaf 49) (.leaf 34) (.leaf 50)) (.node (.leaf 29) (.leaf 20) (.leaf 61)) (.node (.leaf 68) (.leaf 34) (.leaf 70)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 50) (.leaf 38)) (.node (.leaf 34) (.leaf 36) (.leaf 43)) (.node (.leaf 49) (.leaf 18) (.leaf 59))) (.node (.node (.leaf 52) (.leaf 34) (.leaf 41)) (.node (.leaf 62) (.leaf 32) (.leaf 43)) (.node (.leaf 52) (.leaf 18) (.leaf 49))) (.node (.node (.leaf 61) (.leaf 38) (.leaf 43)) (.node (.leaf 38) (.leaf 36) (.leaf 51)) (.node (.leaf 38) (.leaf 18) (.leaf 51))))
          (.node (.node (.node (.leaf 37) (.leaf 36) (.leaf 34)) (.node (.leaf 43) (.leaf 45) (.leaf 37)) (.node (.leaf 55) (.leaf 15) (.leaf 79))) (.node (.node (.leaf 45) (.leaf 27) (.leaf 27)) (.node (.leaf 37) (.leaf 18) (.leaf 58)) (.node (.leaf 46) (.leaf 43) (.leaf 45))) (.node (.node (.leaf 61) (.leaf 30) (.leaf 34)) (.node (.leaf 27) (.leaf 13) (.leaf 72)) (.node (.leaf 76) (.leaf 18) (.leaf 71))))
          (.node (.node (.node (.leaf 61) (.leaf 44) (.leaf 39)) (.node (.leaf 57) (.leaf 28) (.leaf 47)) (.node (.leaf 70) (.leaf 23) (.leaf 63))) (.node (.node (.leaf 45) (.leaf 30) (.leaf 29)) (.node (.leaf 34) (.leaf 22) (.leaf 70)) (.node (.leaf 61) (.leaf 13) (.leaf 43))) (.node (.node (.leaf 55) (.leaf 48) (.leaf 34)) (.node (.leaf 30) (.leaf 25) (.leaf 77)) (.node (.leaf 70) (.leaf 16) (.leaf 80)))))))
def tropV10_2 : TriTree :=
  .node
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 31) (.leaf 43)) (.node (.leaf 36) (.leaf 30) (.leaf 52)) (.node (.leaf 49) (.leaf 16) (.leaf 57))) (.node (.node (.leaf 43) (.leaf 25) (.leaf 25)) (.node (.leaf 41) (.leaf 25) (.leaf 50)) (.node (.leaf 43) (.leaf 16) (.leaf 32))) (.node (.node (.leaf 58) (.leaf 33) (.leaf 38)) (.node (.leaf 33) (.leaf 25) (.leaf 59)) (.node (.leaf 54) (.leaf 45) (.leaf 41))))
          (.node (.node (.node (.leaf 36) (.leaf 43) (.leaf 52)) (.node (.leaf 34) (.leaf 45) (.leaf 47)) (.node (.leaf 54) (.leaf 25) (.leaf 60))) (.node (.node (.leaf 27) (.leaf 26) (.leaf 41)) (.node (.leaf 43) (.leaf 47) (.leaf 45)) (.node (.leaf 41) (.leaf 32) (.leaf 52))) (.node (.node (.leaf 70) (.leaf 27) (.leaf 51)) (.node (.leaf 34) (.leaf 25) (.leaf 61)) (.node (.leaf 64) (.leaf 12) (.leaf 72))))
          (.node (.node (.node (.leaf 50) (.leaf 61) (.leaf 36)) (.node (.leaf 27) (.leaf 32) (.leaf 45)) (.node (.leaf 80) (.leaf 25) (.leaf 59))) (.node (.node (.leaf 32) (.leaf 43) (.leaf 54)) (.node (.leaf 37) (.leaf 25) (.leaf 72)) (.node (.leaf 48) (.leaf 25) (.leaf 70))) (.node (.node (.leaf 52) (.leaf 35) (.leaf 41)) (.node (.leaf 45) (.leaf 10) (.leaf 69)) (.node (.leaf 61) (.leaf 16) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 52) (.leaf 70)) (.node (.leaf 34) (.leaf 33) (.leaf 44)) (.node (.leaf 69) (.leaf 43) (.leaf 50))) (.node (.node (.leaf 44) (.leaf 36) (.leaf 23)) (.node (.leaf 50) (.leaf 23) (.leaf 58)) (.node (.leaf 52) (.leaf 25) (.leaf 61))) (.node (.node (.leaf 47) (.leaf 45) (.leaf 36)) (.node (.leaf 64) (.leaf 25) (.leaf 52)) (.node (.leaf 58) (.leaf 23) (.leaf 57))))
          (.node (.node (.node (.leaf 41) (.leaf 43) (.leaf 50)) (.node (.leaf 35) (.leaf 27) (.leaf 61)) (.node (.leaf 62) (.leaf 25) (.leaf 72))) (.node (.node (.leaf 47) (.leaf 29) (.leaf 34)) (.node (.leaf 38) (.leaf 32) (.leaf 46)) (.node (.leaf 52) (.leaf 25) (.leaf 65))) (.node (.node (.leaf 57) (.leaf 21) (.leaf 45)) (.node (.leaf 30) (.leaf 7) (.leaf 77)) (.node (.leaf 49) (.leaf 14) (.leaf 79))))
          (.node (.node (.node (.leaf 59) (.leaf 62) (.leaf 31)) (.node (.leaf 44) (.leaf 25) (.leaf 52)) (.node (.leaf 70) (.leaf 23) (.leaf 52))) (.node (.node (.leaf 28) (.leaf 31) (.leaf 29)) (.node (.leaf 45) (.leaf 16) (.leaf 56)) (.node (.leaf 50) (.leaf 40) (.leaf 43))) (.node (.node (.leaf 39) (.leaf 32) (.leaf 34)) (.node (.leaf 38) (.leaf 19) (.leaf 60)) (.node (.leaf 72) (.leaf 16) (.leaf 70)))))
        (.node
          (.node (.node (.node (.leaf 68) (.leaf 31) (.leaf 50)) (.node (.leaf 43) (.leaf 52) (.leaf 44)) (.node (.leaf 61) (.leaf 18) (.leaf 53))) (.node (.node (.leaf 33) (.leaf 23) (.leaf 34)) (.node (.leaf 61) (.leaf 41) (.leaf 52)) (.node (.leaf 45) (.leaf 7) (.leaf 50))) (.node (.node (.leaf 63) (.leaf 62) (.leaf 43)) (.node (.leaf 35) (.leaf 27) (.leaf 49)) (.node (.leaf 39) (.leaf 16) (.leaf 74))))
          (.node (.node (.node (.leaf 39) (.leaf 33) (.leaf 31)) (.node (.leaf 28) (.leaf 46) (.leaf 48)) (.node (.leaf 53) (.leaf 16) (.leaf 79))) (.node (.node (.leaf 48) (.leaf 23) (.leaf 34)) (.node (.leaf 46) (.leaf 32) (.leaf 57)) (.node (.leaf 44) (.leaf 27) (.leaf 43))) (.node (.node (.leaf 57) (.leaf 43) (.leaf 36)) (.node (.leaf 33) (.leaf 22) (.leaf 63)) (.node (.leaf 61) (.leaf 27) (.leaf 61))))
          (.node (.node (.node (.leaf 53) (.leaf 44) (.leaf 43)) (.node (.leaf 52) (.leaf 22) (.leaf 43)) (.node (.leaf 78) (.leaf 11) (.leaf 68))) (.node (.node (.leaf 43) (.leaf 32) (.leaf 45)) (.node (.leaf 40) (.leaf 41) (.leaf 53)) (.node (.leaf 59) (.leaf 43) (.leaf 36))) (.node (.node (.leaf 59) (.leaf 27) (.leaf 32)) (.node (.leaf 43) (.leaf 32) (.leaf 80)) (.node (.leaf 60) (.leaf 40) (.leaf 69))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 39) (.leaf 52)) (.node (.leaf 50) (.leaf 25) (.leaf 36)) (.node (.leaf 53) (.leaf 32) (.leaf 52))) (.node (.node (.leaf 47) (.leaf 32) (.leaf 30)) (.node (.leaf 52) (.leaf 25) (.leaf 40)) (.node (.leaf 62) (.leaf 31) (.leaf 34))) (.node (.node (.leaf 42) (.leaf 38) (.leaf 43)) (.node (.leaf 46) (.leaf 20) (.leaf 46)) (.node (.leaf 38) (.leaf 22) (.leaf 47))))
          (.node (.node (.node (.leaf 38) (.leaf 31) (.leaf 52)) (.node (.leaf 43) (.leaf 34) (.leaf 42)) (.node (.leaf 63) (.leaf 44) (.leaf 76))) (.node (.node (.leaf 32) (.leaf 34) (.leaf 27)) (.node (.leaf 49) (.leaf 29) (.leaf 57)) (.node (.leaf 45) (.leaf 29) (.leaf 44))) (.node (.node (.leaf 63) (.leaf 27) (.leaf 57)) (.node (.leaf 32) (.leaf 32) (.leaf 55)) (.node (.leaf 52) (.leaf 18) (.leaf 79))))
          (.node (.node (.node (.leaf 38) (.leaf 52) (.leaf 29)) (.node (.leaf 41) (.leaf 27) (.leaf 54)) (.node (.leaf 62) (.leaf 25) (.leaf 70))) (.node (.node (.leaf 36) (.leaf 29) (.leaf 28)) (.node (.leaf 43) (.leaf 17) (.leaf 57)) (.node (.leaf 52) (.leaf 25) (.leaf 41))) (.node (.node (.leaf 54) (.leaf 35) (.leaf 34)) (.node (.leaf 40) (.leaf 8) (.leaf 55)) (.node (.leaf 44) (.leaf 17) (.leaf 73)))))
        (.node
          (.node (.node (.node (.leaf 55) (.leaf 43) (.leaf 47)) (.node (.leaf 38) (.leaf 41) (.leaf 48)) (.node (.leaf 67) (.leaf 27) (.leaf 59))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 18)) (.node (.leaf 48) (.leaf 36) (.leaf 42)) (.node (.leaf 41) (.leaf 32) (.leaf 45))) (.node (.node (.leaf 58) (.leaf 43) (.leaf 33)) (.node (.leaf 39) (.leaf 11) (.leaf 57)) (.node (.leaf 43) (.leaf 34) (.leaf 59))))
          (.node (.node (.node (.leaf 52) (.leaf 41) (.leaf 39)) (.node (.leaf 59) (.leaf 41) (.leaf 52)) (.node (.leaf 52) (.leaf 34) (.leaf 80))) (.node (.node (.leaf 29) (.leaf 38) (.leaf 27)) (.node (.leaf 54) (.leaf 34) (.leaf 52)) (.node (.leaf 52) (.leaf 34) (.leaf 61))) (.node (.node (.leaf 59) (.leaf 38) (.leaf 50)) (.node (.leaf 39) (.leaf 14) (.leaf 77)) (.node (.leaf 43) (.leaf 14) (.leaf 63))))
          (.node (.node (.node (.leaf 45) (.leaf 50) (.leaf 32)) (.node (.leaf 44) (.leaf 34) (.leaf 66)) (.node (.leaf 62) (.leaf 15) (.leaf 61))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 25)) (.node (.leaf 50) (.leaf 23) (.leaf 61)) (.node (.leaf 51) (.leaf 24) (.leaf 50))) (.node (.node (.leaf 41) (.leaf 27) (.leaf 44)) (.node (.leaf 38) (.leaf 21) (.leaf 53)) (.node (.leaf 56) (.leaf 30) (.leaf 56)))))
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 37) (.leaf 55)) (.node (.leaf 34) (.leaf 43) (.leaf 47)) (.node (.leaf 63) (.leaf 14) (.leaf 58))) (.node (.node (.leaf 36) (.leaf 19) (.leaf 52)) (.node (.leaf 54) (.leaf 48) (.leaf 43)) (.node (.leaf 43) (.leaf 18) (.leaf 38))) (.node (.node (.leaf 54) (.leaf 45) (.leaf 31)) (.node (.leaf 43) (.leaf 19) (.leaf 52)) (.node (.leaf 51) (.leaf 28) (.leaf 54))))
          (.node (.node (.node (.leaf 32) (.leaf 43) (.leaf 34)) (.node (.leaf 41) (.leaf 38) (.leaf 29)) (.node (.leaf 58) (.leaf 23) (.leaf 70))) (.node (.node (.leaf 47) (.leaf 39) (.leaf 39)) (.node (.leaf 49) (.leaf 36) (.leaf 59)) (.node (.leaf 38) (.leaf 27) (.leaf 43))) (.node (.node (.leaf 52) (.leaf 26) (.leaf 34)) (.node (.leaf 41) (.leaf 18) (.leaf 71)) (.node (.leaf 54) (.leaf 16) (.leaf 77))))
          (.node (.node (.node (.leaf 61) (.leaf 44) (.leaf 34)) (.node (.leaf 36) (.leaf 23) (.leaf 44)) (.node (.leaf 58) (.leaf 16) (.leaf 72))) (.node (.node (.leaf 43) (.leaf 43) (.leaf 25)) (.node (.leaf 34) (.leaf 34) (.leaf 61)) (.node (.leaf 47) (.leaf 27) (.leaf 36))) (.node (.node (.leaf 53) (.leaf 38) (.leaf 30)) (.node (.leaf 27) (.leaf 43) (.leaf 63)) (.node (.leaf 51) (.leaf 9) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 43) (.leaf 54)) (.node (.leaf 37) (.leaf 25) (.leaf 50)) (.node (.leaf 47) (.leaf 24) (.leaf 70))) (.node (.node (.leaf 64) (.leaf 13) (.leaf 25)) (.node (.leaf 43) (.leaf 25) (.leaf 43)) (.node (.leaf 45) (.leaf 18) (.leaf 29))) (.node (.node (.leaf 45) (.leaf 35) (.leaf 41)) (.node (.leaf 34) (.leaf 13) (.leaf 46)) (.node (.leaf 36) (.leaf 27) (.leaf 43))))
          (.node (.node (.node (.leaf 40) (.leaf 32) (.leaf 52)) (.node (.leaf 43) (.leaf 45) (.leaf 52)) (.node (.leaf 52) (.leaf 34) (.leaf 79))) (.node (.node (.leaf 27) (.leaf 33) (.leaf 36)) (.node (.leaf 36) (.leaf 32) (.leaf 52)) (.node (.leaf 43) (.leaf 44) (.leaf 61))) (.node (.node (.leaf 68) (.leaf 25) (.leaf 43)) (.node (.leaf 43) (.leaf 27) (.leaf 61)) (.node (.leaf 68) (.leaf 11) (.leaf 80))))
          (.node (.node (.node (.leaf 61) (.leaf 52) (.leaf 54)) (.node (.leaf 52) (.leaf 45) (.leaf 63)) (.node (.leaf 80) (.leaf 13) (.leaf 60))) (.node (.node (.leaf 33) (.leaf 18) (.leaf 34)) (.node (.leaf 29) (.leaf 9) (.leaf 59)) (.node (.leaf 40) (.leaf 23) (.leaf 46))) (.node (.node (.leaf 38) (.leaf 61) (.leaf 44)) (.node (.leaf 34) (.leaf 13) (.leaf 59)) (.node (.leaf 49) (.leaf 25) (.leaf 67)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 61) (.leaf 68)) (.node (.leaf 45) (.leaf 28) (.leaf 70)) (.node (.leaf 60) (.leaf 8) (.leaf 58))) (.node (.node (.leaf 43) (.leaf 32) (.leaf 22)) (.node (.leaf 61) (.leaf 41) (.leaf 45)) (.node (.leaf 52) (.leaf 25) (.leaf 36))) (.node (.node (.leaf 76) (.leaf 54) (.leaf 22)) (.node (.leaf 61) (.leaf 25) (.leaf 70)) (.node (.leaf 52) (.leaf 25) (.leaf 55))))
          (.node (.node (.node (.leaf 33) (.leaf 43) (.leaf 37)) (.node (.leaf 45) (.leaf 36) (.leaf 43)) (.node (.leaf 54) (.leaf 32) (.leaf 65))) (.node (.node (.leaf 42) (.leaf 42) (.leaf 34)) (.node (.leaf 55) (.leaf 21) (.leaf 52)) (.node (.leaf 70) (.leaf 32) (.leaf 52))) (.node (.node (.leaf 70) (.leaf 29) (.leaf 50)) (.node (.leaf 34) (.leaf 5) (.leaf 65)) (.node (.leaf 44) (.leaf 5) (.leaf 62))))
          (.node (.node (.node (.leaf 42) (.leaf 44) (.leaf 43)) (.node (.leaf 43) (.leaf 25) (.leaf 63)) (.node (.leaf 61) (.leaf 27) (.leaf 44))) (.node (.node (.leaf 28) (.leaf 27) (.leaf 34)) (.node (.leaf 49) (.leaf 21) (.leaf 59)) (.node (.leaf 62) (.leaf 23) (.leaf 59))) (.node (.node (.leaf 52) (.leaf 32) (.leaf 43)) (.node (.leaf 43) (.leaf 18) (.leaf 48)) (.node (.leaf 72) (.leaf 16) (.leaf 68)))))
        (.node
          (.node (.node (.node (.leaf 54) (.leaf 40) (.leaf 45)) (.node (.leaf 27) (.leaf 35) (.leaf 43)) (.node (.leaf 55) (.leaf 25) (.leaf 45))) (.node (.node (.leaf 41) (.leaf 25) (.leaf 23)) (.node (.leaf 55) (.leaf 52) (.leaf 59)) (.node (.leaf 54) (.leaf 7) (.leaf 29))) (.node (.node (.leaf 64) (.leaf 43) (.leaf 30)) (.node (.leaf 35) (.leaf 36) (.leaf 54)) (.node (.leaf 39) (.leaf 25) (.leaf 52))))
          (.node (.node (.node (.leaf 41) (.leaf 26) (.leaf 31)) (.node (.leaf 32) (.leaf 41) (.leaf 42)) (.node (.leaf 62) (.leaf 21) (.leaf 80))) (.node (.node (.leaf 43) (.leaf 23) (.leaf 32)) (.node (.leaf 36) (.leaf 21) (.leaf 70)) (.node (.leaf 45) (.leaf 34) (.leaf 52))) (.node (.node (.leaf 61) (.leaf 26) (.leaf 29)) (.node (.leaf 27) (.leaf 27) (.leaf 72)) (.node (.leaf 63) (.leaf 7) (.leaf 80))))
          (.node (.node (.node (.leaf 52) (.leaf 43) (.leaf 34)) (.node (.leaf 44) (.leaf 25) (.leaf 36)) (.node (.leaf 59) (.leaf 16) (.leaf 61))) (.node (.node (.leaf 52) (.leaf 34) (.leaf 31)) (.node (.leaf 26) (.leaf 23) (.leaf 50)) (.node (.leaf 62) (.leaf 20) (.leaf 37))) (.node (.node (.leaf 58) (.leaf 34) (.leaf 30)) (.node (.leaf 26) (.leaf 24) (.leaf 70)) (.node (.leaf 75) (.leaf 11) (.leaf 80)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 31) (.leaf 35)) (.node (.leaf 47) (.leaf 35) (.leaf 59)) (.node (.leaf 50) (.leaf 10) (.leaf 51))) (.node (.node (.leaf 52) (.leaf 17) (.leaf 27)) (.node (.leaf 35) (.leaf 41) (.leaf 59)) (.node (.leaf 43) (.leaf 27) (.leaf 50))) (.node (.node (.leaf 49) (.leaf 57) (.leaf 43)) (.node (.leaf 36) (.leaf 43) (.leaf 53)) (.node (.leaf 47) (.leaf 46) (.leaf 42))))
          (.node (.node (.node (.leaf 43) (.leaf 32) (.leaf 44)) (.node (.leaf 32) (.leaf 40) (.leaf 48)) (.node (.leaf 52) (.leaf 43) (.leaf 56))) (.node (.node (.leaf 25) (.leaf 41) (.leaf 45)) (.node (.leaf 34) (.leaf 34) (.leaf 45)) (.node (.leaf 38) (.leaf 44) (.leaf 60))) (.node (.node (.leaf 64) (.leaf 25) (.leaf 61)) (.node (.leaf 24) (.leaf 31) (.leaf 55)) (.node (.leaf 63) (.leaf 28) (.leaf 66))))
          (.node (.node (.node (.leaf 45) (.leaf 52) (.leaf 50)) (.node (.leaf 33) (.leaf 22) (.leaf 52)) (.node (.leaf 70) (.leaf 11) (.leaf 51))) (.node (.node (.leaf 37) (.leaf 22) (.leaf 45)) (.node (.leaf 42) (.leaf 25) (.leaf 80)) (.node (.leaf 36) (.leaf 13) (.leaf 49))) (.node (.node (.leaf 38) (.leaf 43) (.leaf 22)) (.node (.leaf 39) (.leaf 7) (.leaf 58)) (.node (.leaf 65) (.leaf 37) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 58) (.leaf 50)) (.node (.leaf 48) (.leaf 34) (.leaf 52)) (.node (.leaf 80) (.leaf 22) (.leaf 57))) (.node (.node (.leaf 43) (.leaf 27) (.leaf 30)) (.node (.leaf 42) (.leaf 19) (.leaf 47)) (.node (.leaf 58) (.leaf 18) (.leaf 40))) (.node (.node (.leaf 45) (.leaf 44) (.leaf 25)) (.node (.leaf 48) (.leaf 25) (.leaf 47)) (.node (.leaf 54) (.leaf 32) (.leaf 59))))
          (.node (.node (.node (.leaf 38) (.leaf 43) (.leaf 52)) (.node (.leaf 43) (.leaf 34) (.leaf 40)) (.node (.leaf 50) (.leaf 25) (.leaf 60))) (.node (.node (.leaf 36) (.leaf 34) (.leaf 36)) (.node (.leaf 59) (.leaf 34) (.leaf 52)) (.node (.leaf 43) (.leaf 25) (.leaf 74))) (.node (.node (.leaf 60) (.leaf 17) (.leaf 43)) (.node (.leaf 52) (.leaf 17) (.leaf 73)) (.node (.leaf 50) (.leaf 7) (.leaf 68))))
          (.node (.node (.node (.leaf 53) (.leaf 44) (.leaf 34)) (.node (.leaf 47) (.leaf 34) (.leaf 60)) (.node (.leaf 59) (.leaf 11) (.leaf 49))) (.node (.node (.leaf 38) (.leaf 34) (.leaf 39)) (.node (.leaf 43) (.leaf 14) (.leaf 61)) (.node (.leaf 43) (.leaf 34) (.leaf 37))) (.node (.node (.leaf 35) (.leaf 34) (.leaf 26)) (.node (.leaf 55) (.leaf 34) (.leaf 61)) (.node (.leaf 75) (.leaf 17) (.leaf 56)))))
        (.node
          (.node (.node (.node (.leaf 63) (.leaf 43) (.leaf 46)) (.node (.leaf 32) (.leaf 41) (.leaf 43)) (.node (.leaf 66) (.leaf 34) (.leaf 60))) (.node (.node (.leaf 24) (.leaf 34) (.leaf 33)) (.node (.leaf 62) (.leaf 38) (.leaf 47)) (.node (.leaf 44) (.leaf 17) (.leaf 34))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 31)) (.node (.leaf 35) (.leaf 23) (.leaf 55)) (.node (.leaf 48) (.leaf 11) (.leaf 70))))
          (.node (.node (.node (.leaf 56) (.leaf 25) (.leaf 44)) (.node (.leaf 34) (.leaf 62) (.leaf 39)) (.node (.leaf 47) (.leaf 14) (.leaf 80))) (.node (.node (.leaf 34) (.leaf 20) (.leaf 25)) (.node (.leaf 54) (.leaf 18) (.leaf 60)) (.node (.leaf 50) (.leaf 27) (.leaf 44))) (.node (.node (.leaf 44) (.leaf 52) (.leaf 50)) (.node (.leaf 41) (.leaf 16) (.leaf 73)) (.node (.leaf 52) (.leaf 18) (.leaf 64))))
          (.node (.node (.node (.leaf 61) (.leaf 31) (.leaf 32)) (.node (.leaf 41) (.leaf 34) (.leaf 66)) (.node (.leaf 80) (.leaf 16) (.leaf 72))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 52)) (.node (.leaf 38) (.leaf 19) (.leaf 61)) (.node (.leaf 53) (.leaf 39) (.leaf 55))) (.node (.node (.leaf 43) (.leaf 36) (.leaf 30)) (.node (.leaf 52) (.leaf 18) (.leaf 70)) (.node (.leaf 56) (.leaf 16) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 32) (.leaf 49)) (.node (.leaf 29) (.leaf 43) (.leaf 36)) (.node (.leaf 61) (.leaf 20) (.leaf 48))) (.node (.node (.leaf 52) (.leaf 20) (.leaf 32)) (.node (.leaf 54) (.leaf 36) (.leaf 44)) (.node (.leaf 43) (.leaf 16) (.leaf 37))) (.node (.node (.leaf 43) (.leaf 34) (.leaf 43)) (.node (.leaf 36) (.leaf 27) (.leaf 70)) (.node (.leaf 47) (.leaf 18) (.leaf 47))))
          (.node (.node (.node (.leaf 43) (.leaf 43) (.leaf 41)) (.node (.leaf 41) (.leaf 30) (.leaf 50)) (.node (.leaf 52) (.leaf 43) (.leaf 66))) (.node (.node (.leaf 27) (.leaf 34) (.leaf 40)) (.node (.leaf 27) (.leaf 22) (.leaf 44)) (.node (.leaf 52) (.leaf 34) (.leaf 50))) (.node (.node (.leaf 56) (.leaf 25) (.leaf 59)) (.node (.leaf 19) (.leaf 30) (.leaf 61)) (.node (.leaf 62) (.leaf 22) (.leaf 80))))
          (.node (.node (.node (.leaf 42) (.leaf 45) (.leaf 31)) (.node (.leaf 36) (.leaf 30) (.leaf 39)) (.node (.leaf 62) (.leaf 34) (.leaf 75))) (.node (.node (.leaf 29) (.leaf 22) (.leaf 39)) (.node (.leaf 39) (.leaf 23) (.leaf 68)) (.node (.leaf 43) (.leaf 23) (.leaf 38))) (.node (.node (.leaf 51) (.leaf 32) (.leaf 34)) (.node (.leaf 41) (.leaf 18) (.leaf 57)) (.node (.leaf 45) (.leaf 13) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 50) (.leaf 54)) (.node (.leaf 47) (.leaf 32) (.leaf 52)) (.node (.leaf 80) (.leaf 15) (.leaf 59))) (.node (.node (.leaf 38) (.leaf 45) (.leaf 16)) (.node (.leaf 46) (.leaf 43) (.leaf 43)) (.node (.leaf 37) (.leaf 34) (.leaf 47))) (.node (.node (.leaf 54) (.leaf 52) (.leaf 27)) (.node (.leaf 36) (.leaf 23) (.leaf 67)) (.node (.leaf 35) (.leaf 27) (.leaf 43))))
          (.node (.node (.node (.leaf 41) (.leaf 32) (.leaf 43)) (.node (.leaf 43) (.leaf 45) (.leaf 44)) (.node (.leaf 55) (.leaf 30) (.leaf 77))) (.node (.node (.leaf 31) (.leaf 44) (.leaf 27)) (.node (.leaf 53) (.leaf 20) (.leaf 56)) (.node (.leaf 46) (.leaf 27) (.leaf 61))) (.node (.node (.leaf 51) (.leaf 29) (.leaf 28)) (.node (.leaf 26) (.leaf 13) (.leaf 63)) (.node (.leaf 67) (.leaf 16) (.leaf 58))))
          (.node (.node (.node (.leaf 46) (.leaf 61) (.leaf 34)) (.node (.leaf 62) (.leaf 25) (.leaf 53)) (.node (.leaf 58) (.leaf 14) (.leaf 65))) (.node (.node (.leaf 30) (.leaf 16) (.leaf 34)) (.node (.leaf 27) (.leaf 11) (.leaf 49)) (.node (.leaf 61) (.leaf 26) (.leaf 46))) (.node (.node (.leaf 36) (.leaf 24) (.leaf 41)) (.node (.leaf 37) (.leaf 10) (.leaf 57)) (.node (.leaf 53) (.leaf 25) (.leaf 54)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 61) (.leaf 43)) (.node (.leaf 25) (.leaf 34) (.leaf 41)) (.node (.leaf 52) (.leaf 12) (.leaf 57))) (.node (.node (.leaf 43) (.leaf 32) (.leaf 41)) (.node (.leaf 42) (.leaf 43) (.leaf 43)) (.node (.leaf 52) (.leaf 29) (.leaf 40))) (.node (.node (.leaf 68) (.leaf 52) (.leaf 43)) (.node (.leaf 61) (.leaf 25) (.leaf 59)) (.node (.leaf 52) (.leaf 25) (.leaf 70))))
          (.node (.node (.node (.leaf 52) (.leaf 34) (.leaf 36)) (.node (.leaf 30) (.leaf 42) (.leaf 31)) (.node (.leaf 61) (.leaf 14) (.leaf 70))) (.node (.node (.leaf 61) (.leaf 28) (.leaf 26)) (.node (.leaf 43) (.leaf 37) (.leaf 51)) (.node (.leaf 59) (.leaf 36) (.leaf 52))) (.node (.node (.leaf 48) (.leaf 23) (.leaf 37)) (.node (.leaf 32) (.leaf 9) (.leaf 79)) (.node (.leaf 52) (.leaf 10) (.leaf 70))))
          (.node (.node (.node (.leaf 56) (.leaf 44) (.leaf 43)) (.node (.leaf 43) (.leaf 18) (.leaf 45)) (.node (.leaf 68) (.leaf 14) (.leaf 79))) (.node (.node (.leaf 52) (.leaf 23) (.leaf 25)) (.node (.leaf 27) (.leaf 25) (.leaf 52)) (.node (.leaf 61) (.leaf 27) (.leaf 49))) (.node (.node (.leaf 52) (.leaf 50) (.leaf 25)) (.node (.leaf 23) (.leaf 23) (.leaf 63)) (.node (.leaf 52) (.leaf 16) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 54) (.leaf 35) (.leaf 70)) (.node (.leaf 42) (.leaf 28) (.leaf 45)) (.node (.leaf 56) (.leaf 23) (.leaf 52))) (.node (.node (.leaf 64) (.leaf 16) (.leaf 43)) (.node (.leaf 50) (.leaf 33) (.leaf 68)) (.node (.leaf 52) (.leaf 16) (.leaf 45))) (.node (.node (.leaf 44) (.leaf 43) (.leaf 34)) (.node (.leaf 45) (.leaf 12) (.leaf 56)) (.node (.leaf 38) (.leaf 33) (.leaf 50))))
          (.node (.node (.node (.leaf 41) (.leaf 49) (.leaf 50)) (.node (.leaf 28) (.leaf 41) (.leaf 57)) (.node (.leaf 58) (.leaf 20) (.leaf 60))) (.node (.node (.leaf 43) (.leaf 44) (.leaf 30)) (.node (.leaf 36) (.leaf 50) (.leaf 41)) (.node (.leaf 30) (.leaf 43) (.leaf 48))) (.node (.node (.leaf 72) (.leaf 41) (.leaf 47)) (.node (.leaf 30) (.leaf 18) (.leaf 60)) (.node (.leaf 53) (.leaf 8) (.leaf 75))))
          (.node (.node (.node (.leaf 40) (.leaf 43) (.leaf 37)) (.node (.leaf 41) (.leaf 46) (.leaf 52)) (.node (.leaf 72) (.leaf 27) (.leaf 59))) (.node (.node (.leaf 31) (.leaf 40) (.leaf 34)) (.node (.leaf 31) (.leaf 23) (.leaf 61)) (.node (.leaf 50) (.leaf 23) (.leaf 54))) (.node (.node (.leaf 43) (.leaf 40) (.leaf 41)) (.node (.leaf 41) (.leaf 32) (.leaf 59)) (.node (.leaf 59) (.leaf 43) (.leaf 71)))))
        (.node
          (.node (.node (.node (.leaf 42) (.leaf 48) (.leaf 72)) (.node (.leaf 43) (.leaf 32) (.leaf 70)) (.node (.leaf 56) (.leaf 17) (.leaf 70))) (.node (.node (.leaf 31) (.leaf 20) (.leaf 32)) (.node (.leaf 61) (.leaf 31) (.leaf 44)) (.node (.leaf 54) (.leaf 17) (.leaf 50))) (.node (.node (.leaf 63) (.leaf 62) (.leaf 27)) (.node (.leaf 41) (.leaf 12) (.leaf 50)) (.node (.leaf 49) (.leaf 17) (.leaf 52))))
          (.node (.node (.node (.leaf 27) (.leaf 31) (.leaf 36)) (.node (.leaf 52) (.leaf 29) (.leaf 61)) (.node (.leaf 47) (.leaf 25) (.leaf 60))) (.node (.node (.leaf 50) (.leaf 33) (.leaf 25)) (.node (.leaf 58) (.leaf 32) (.leaf 57)) (.node (.leaf 47) (.leaf 37) (.leaf 54))) (.node (.node (.leaf 75) (.leaf 25) (.leaf 61)) (.node (.leaf 41) (.leaf 18) (.leaf 72)) (.node (.leaf 45) (.leaf 9) (.leaf 67))))
          (.node (.node (.node (.leaf 50) (.leaf 43) (.leaf 43)) (.node (.leaf 52) (.leaf 32) (.leaf 65)) (.node (.leaf 57) (.leaf 25) (.leaf 47))) (.node (.node (.leaf 39) (.leaf 25) (.leaf 25)) (.node (.leaf 55) (.leaf 27) (.leaf 79)) (.node (.leaf 59) (.leaf 34) (.leaf 49))) (.node (.node (.leaf 47) (.leaf 34) (.leaf 43)) (.node (.leaf 29) (.leaf 17) (.leaf 52)) (.node (.leaf 62) (.leaf 18) (.leaf 72)))))
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 38) (.leaf 52)) (.node (.leaf 25) (.leaf 35) (.leaf 38)) (.node (.leaf 68) (.leaf 25) (.leaf 43))) (.node (.node (.leaf 38) (.leaf 34) (.leaf 27)) (.node (.leaf 62) (.leaf 41) (.leaf 47)) (.node (.leaf 62) (.leaf 8) (.leaf 24))) (.node (.node (.leaf 63) (.leaf 41) (.leaf 28)) (.node (.leaf 43) (.leaf 34) (.leaf 53)) (.node (.leaf 41) (.leaf 25) (.leaf 47))))
          (.node (.node (.node (.leaf 38) (.leaf 34) (.leaf 52)) (.node (.leaf 37) (.leaf 59) (.leaf 50)) (.node (.leaf 62) (.leaf 27) (.leaf 80))) (.node (.node (.leaf 52) (.leaf 18) (.leaf 34)) (.node (.leaf 35) (.leaf 27) (.leaf 74)) (.node (.leaf 39) (.leaf 34) (.leaf 43))) (.node (.node (.leaf 63) (.leaf 38) (.leaf 45)) (.node (.leaf 32) (.leaf 18) (.leaf 79)) (.node (.leaf 52) (.leaf 13) (.leaf 70))))
          (.node (.node (.node (.leaf 53) (.leaf 44) (.leaf 35)) (.node (.leaf 43) (.leaf 36) (.leaf 43)) (.node (.leaf 61) (.leaf 14) (.leaf 53))) (.node (.node (.leaf 36) (.leaf 41) (.leaf 36)) (.node (.leaf 43) (.leaf 16) (.leaf 49)) (.node (.leaf 53) (.leaf 13) (.leaf 36))) (.node (.node (.leaf 54) (.leaf 37) (.leaf 26)) (.node (.leaf 40) (.leaf 16) (.leaf 68)) (.node (.leaf 70) (.leaf 22) (.leaf 68)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 43) (.leaf 39)) (.node (.leaf 36) (.leaf 20) (.leaf 43)) (.node (.leaf 53) (.leaf 16) (.leaf 54))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 24)) (.node (.leaf 41) (.leaf 22) (.leaf 52)) (.node (.leaf 41) (.leaf 16) (.leaf 29))) (.node (.node (.leaf 36) (.leaf 43) (.leaf 44)) (.node (.leaf 34) (.leaf 39) (.leaf 52)) (.node (.leaf 61) (.leaf 28) (.leaf 59))))
          (.node (.node (.node (.leaf 36) (.leaf 34) (.leaf 40)) (.node (.leaf 45) (.leaf 32) (.leaf 52)) (.node (.leaf 61) (.leaf 41) (.leaf 63))) (.node (.node (.leaf 30) (.leaf 21) (.leaf 39)) (.node (.leaf 34) (.leaf 36) (.leaf 47)) (.node (.leaf 43) (.leaf 43) (.leaf 61))) (.node (.node (.leaf 64) (.leaf 36) (.leaf 42)) (.node (.leaf 26) (.leaf 18) (.leaf 76)) (.node (.leaf 67) (.leaf 21) (.leaf 65))))
          (.node (.node (.node (.leaf 45) (.leaf 50) (.leaf 39)) (.node (.leaf 24) (.leaf 20) (.leaf 44)) (.node (.leaf 79) (.leaf 14) (.leaf 54))) (.node (.node (.leaf 31) (.leaf 25) (.leaf 48)) (.node (.leaf 34) (.leaf 20) (.leaf 65)) (.node (.leaf 38) (.leaf 15) (.leaf 55))) (.node (.node (.leaf 48) (.leaf 45) (.leaf 32)) (.node (.leaf 56) (.leaf 10) (.leaf 70)) (.node (.leaf 52) (.leaf 26) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 34) (.leaf 61) (.leaf 51)) (.node (.leaf 34) (.leaf 27) (.leaf 41)) (.node (.leaf 63) (.leaf 25) (.leaf 60))) (.node (.node (.leaf 50) (.leaf 29) (.leaf 27)) (.node (.leaf 38) (.leaf 25) (.leaf 38)) (.node (.leaf 50) (.leaf 18) (.leaf 49))) (.node (.node (.leaf 52) (.leaf 45) (.leaf 36)) (.node (.leaf 46) (.leaf 23) (.leaf 59)) (.node (.leaf 70) (.leaf 34) (.leaf 54))))
          (.node (.node (.node (.leaf 43) (.leaf 44) (.leaf 41)) (.node (.leaf 41) (.leaf 30) (.leaf 50)) (.node (.leaf 58) (.leaf 23) (.leaf 74))) (.node (.node (.leaf 36) (.leaf 34) (.leaf 27)) (.node (.leaf 45) (.leaf 25) (.leaf 59)) (.node (.leaf 52) (.leaf 34) (.leaf 63))) (.node (.node (.leaf 55) (.leaf 15) (.leaf 52)) (.node (.leaf 41) (.leaf 16) (.leaf 80)) (.node (.leaf 46) (.leaf 7) (.leaf 58))))
          (.node (.node (.node (.leaf 61) (.leaf 62) (.leaf 41)) (.node (.leaf 52) (.leaf 31) (.leaf 61)) (.node (.leaf 59) (.leaf 25) (.leaf 59))) (.node (.node (.leaf 43) (.leaf 25) (.leaf 34)) (.node (.leaf 52) (.leaf 13) (.leaf 55)) (.node (.leaf 45) (.leaf 31) (.leaf 38))) (.node (.node (.leaf 47) (.leaf 27) (.leaf 34)) (.node (.leaf 46) (.leaf 25) (.leaf 61)) (.node (.leaf 80) (.leaf 11) (.leaf 58)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 31) (.leaf 54)) (.node (.leaf 25) (.leaf 43) (.leaf 50)) (.node (.leaf 64) (.leaf 25) (.leaf 49))) (.node (.node (.leaf 32) (.leaf 28) (.leaf 34)) (.node (.leaf 54) (.leaf 43) (.leaf 52)) (.node (.leaf 45) (.leaf 16) (.leaf 34))) (.node (.node (.leaf 62) (.leaf 52) (.leaf 29)) (.node (.leaf 34) (.leaf 25) (.leaf 58)) (.node (.leaf 36) (.leaf 15) (.leaf 68))))
          (.node (.node (.node (.leaf 43) (.leaf 36) (.leaf 43)) (.node (.leaf 29) (.leaf 52) (.leaf 38)) (.node (.leaf 54) (.leaf 9) (.leaf 64))) (.node (.node (.leaf 36) (.leaf 30) (.leaf 22)) (.node (.leaf 51) (.leaf 25) (.leaf 54)) (.node (.leaf 46) (.leaf 32) (.leaf 35))) (.node (.node (.leaf 45) (.leaf 40) (.leaf 34)) (.node (.leaf 43) (.leaf 29) (.leaf 70)) (.node (.leaf 47) (.leaf 12) (.leaf 63))))
          (.node (.node (.node (.leaf 79) (.leaf 52) (.leaf 34)) (.node (.leaf 38) (.leaf 21) (.leaf 47)) (.node (.leaf 67) (.leaf 25) (.leaf 62))) (.node (.node (.leaf 29) (.leaf 27) (.leaf 44)) (.node (.leaf 31) (.leaf 21) (.leaf 50)) (.node (.leaf 61) (.leaf 28) (.leaf 43))) (.node (.node (.leaf 35) (.leaf 43) (.leaf 26)) (.node (.leaf 41) (.leaf 25) (.leaf 72)) (.node (.leaf 70) (.leaf 25) (.leaf 65))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 35) (.leaf 61)) (.node (.leaf 31) (.leaf 24) (.leaf 37)) (.node (.leaf 52) (.leaf 25) (.leaf 56))) (.node (.node (.leaf 46) (.leaf 27) (.leaf 19)) (.node (.leaf 37) (.leaf 20) (.leaf 45)) (.node (.leaf 52) (.leaf 25) (.leaf 45))) (.node (.node (.leaf 67) (.leaf 26) (.leaf 50)) (.node (.leaf 46) (.leaf 23) (.leaf 70)) (.node (.leaf 52) (.leaf 21) (.leaf 49))))
          (.node (.node (.node (.leaf 33) (.leaf 34) (.leaf 43)) (.node (.leaf 34) (.leaf 41) (.leaf 52)) (.node (.leaf 58) (.leaf 26) (.leaf 56))) (.node (.node (.leaf 38) (.leaf 33) (.leaf 24)) (.node (.leaf 35) (.leaf 27) (.leaf 43)) (.node (.leaf 49) (.leaf 36) (.leaf 42))) (.node (.node (.leaf 51) (.leaf 33) (.leaf 52)) (.node (.leaf 25) (.leaf 29) (.leaf 73)) (.node (.leaf 61) (.leaf 23) (.leaf 79))))
          (.node (.node (.node (.leaf 50) (.leaf 40) (.leaf 43)) (.node (.leaf 43) (.leaf 35) (.leaf 61)) (.node (.leaf 62) (.leaf 19) (.leaf 70))) (.node (.node (.leaf 32) (.leaf 27) (.leaf 34)) (.node (.leaf 28) (.leaf 22) (.leaf 59)) (.node (.leaf 61) (.leaf 18) (.leaf 59))) (.node (.node (.leaf 52) (.leaf 50) (.leaf 34)) (.node (.leaf 52) (.leaf 15) (.leaf 60)) (.node (.leaf 51) (.leaf 16) (.leaf 78)))))
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 42) (.leaf 51)) (.node (.leaf 61) (.leaf 58) (.leaf 46)) (.node (.leaf 70) (.leaf 27) (.leaf 51))) (.node (.node (.leaf 59) (.leaf 52) (.leaf 26)) (.node (.leaf 47) (.leaf 24) (.leaf 67)) (.node (.leaf 34) (.leaf 31) (.leaf 43))) (.node (.node (.leaf 52) (.leaf 54) (.leaf 36)) (.node (.leaf 50) (.leaf 23) (.leaf 58)) (.node (.leaf 40) (.leaf 17) (.leaf 61))))
          (.node (.node (.node (.leaf 31) (.leaf 44) (.leaf 38)) (.node (.leaf 52) (.leaf 43) (.leaf 36)) (.node (.leaf 62) (.leaf 26) (.leaf 71))) (.node (.node (.leaf 36) (.leaf 44) (.leaf 18)) (.node (.leaf 52) (.leaf 23) (.leaf 54)) (.node (.leaf 54) (.leaf 17) (.leaf 63))) (.node (.node (.leaf 52) (.leaf 29) (.leaf 30)) (.node (.leaf 30) (.leaf 7) (.leaf 63)) (.node (.leaf 43) (.leaf 6) (.leaf 77))))
          (.node (.node (.node (.leaf 52) (.leaf 52) (.leaf 27)) (.node (.leaf 62) (.leaf 20) (.leaf 52)) (.node (.leaf 62) (.leaf 30) (.leaf 52))) (.node (.node (.leaf 34) (.leaf 40) (.leaf 26)) (.node (.leaf 31) (.leaf 20) (.leaf 50)) (.node (.leaf 42) (.leaf 41) (.leaf 54))) (.node (.node (.leaf 36) (.leaf 32) (.leaf 28)) (.node (.leaf 42) (.leaf 20) (.leaf 44)) (.node (.leaf 70) (.leaf 37) (.leaf 56)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 48) (.leaf 36)) (.node (.leaf 43) (.leaf 34) (.leaf 59)) (.node (.leaf 63) (.leaf 16) (.leaf 70))) (.node (.node (.leaf 30) (.leaf 32) (.leaf 34)) (.node (.leaf 55) (.leaf 43) (.leaf 44)) (.node (.leaf 54) (.leaf 20) (.leaf 38))) (.node (.node (.leaf 53) (.leaf 38) (.leaf 34)) (.node (.leaf 40) (.leaf 34) (.leaf 45)) (.node (.leaf 43) (.leaf 18) (.leaf 50))))
          (.node (.node (.node (.leaf 41) (.leaf 34) (.leaf 37)) (.node (.leaf 31) (.leaf 38) (.leaf 36)) (.node (.leaf 62) (.leaf 18) (.leaf 72))) (.node (.node (.leaf 38) (.leaf 25) (.leaf 27)) (.node (.leaf 39) (.leaf 25) (.leaf 52)) (.node (.leaf 47) (.leaf 28) (.leaf 56))) (.node (.node (.leaf 59) (.leaf 17) (.leaf 42)) (.node (.leaf 46) (.leaf 13) (.leaf 80)) (.node (.leaf 61) (.leaf 8) (.leaf 68))))
          (.node (.node (.node (.leaf 50) (.leaf 40) (.leaf 29)) (.node (.leaf 31) (.leaf 18) (.leaf 52)) (.node (.leaf 59) (.leaf 7) (.leaf 80))) (.node (.node (.leaf 54) (.leaf 34) (.leaf 34)) (.node (.leaf 41) (.leaf 34) (.leaf 53)) (.node (.leaf 52) (.leaf 25) (.leaf 42))) (.node (.node (.leaf 49) (.leaf 34) (.leaf 29)) (.node (.leaf 27) (.leaf 34) (.leaf 58)) (.node (.leaf 47) (.leaf 5) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 38) (.leaf 50)) (.node (.leaf 50) (.leaf 26) (.leaf 54)) (.node (.leaf 67) (.leaf 10) (.leaf 57))) (.node (.node (.leaf 47) (.leaf 12) (.leaf 23)) (.node (.leaf 42) (.leaf 22) (.leaf 43)) (.node (.leaf 43) (.leaf 13) (.leaf 39))) (.node (.node (.leaf 45) (.leaf 41) (.leaf 59)) (.node (.leaf 52) (.leaf 13) (.leaf 51)) (.node (.leaf 38) (.leaf 23) (.leaf 46))))
          (.node (.node (.node (.leaf 43) (.leaf 29) (.leaf 59)) (.node (.leaf 39) (.leaf 57) (.leaf 54)) (.node (.leaf 50) (.leaf 34) (.leaf 79))) (.node (.node (.leaf 39) (.leaf 41) (.leaf 27)) (.node (.leaf 34) (.leaf 21) (.leaf 42)) (.node (.leaf 36) (.leaf 44) (.leaf 47))) (.node (.node (.leaf 62) (.leaf 23) (.leaf 43)) (.node (.leaf 34) (.leaf 34) (.leaf 54)) (.node (.leaf 56) (.leaf 14) (.leaf 70))))
          (.node (.node (.node (.leaf 50) (.leaf 43) (.leaf 55)) (.node (.leaf 34) (.leaf 36) (.leaf 60)) (.node (.leaf 79) (.leaf 18) (.leaf 70))) (.node (.node (.leaf 43) (.leaf 23) (.leaf 33)) (.node (.leaf 34) (.leaf 18) (.leaf 66)) (.node (.leaf 45) (.leaf 16) (.leaf 53))) (.node (.node (.leaf 40) (.leaf 49) (.leaf 32)) (.node (.leaf 38) (.leaf 13) (.leaf 51)) (.node (.leaf 59) (.leaf 38) (.leaf 62)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 45) (.leaf 55)) (.node (.leaf 52) (.leaf 34) (.leaf 49)) (.node (.leaf 61) (.leaf 23) (.leaf 74))) (.node (.node (.leaf 37) (.leaf 34) (.leaf 41)) (.node (.leaf 62) (.leaf 43) (.leaf 45)) (.node (.leaf 41) (.leaf 34) (.leaf 52))) (.node (.node (.leaf 52) (.leaf 62) (.leaf 26)) (.node (.leaf 51) (.leaf 14) (.leaf 57)) (.node (.leaf 61) (.leaf 16) (.leaf 52))))
          (.node (.node (.node (.leaf 32) (.leaf 36) (.leaf 41)) (.node (.leaf 36) (.leaf 27) (.leaf 40)) (.node (.leaf 61) (.leaf 20) (.leaf 61))) (.node (.node (.leaf 33) (.leaf 43) (.leaf 43)) (.node (.leaf 54) (.leaf 18) (.leaf 59)) (.node (.leaf 55) (.leaf 19) (.leaf 44))) (.node (.node (.leaf 70) (.leaf 34) (.leaf 40)) (.node (.leaf 34) (.leaf 20) (.leaf 60)) (.node (.leaf 52) (.leaf 7) (.leaf 63))))
          (.node (.node (.node (.leaf 52) (.leaf 44) (.leaf 34)) (.node (.leaf 41) (.leaf 34) (.leaf 73)) (.node (.leaf 60) (.leaf 43) (.leaf 51))) (.node (.node (.leaf 32) (.leaf 16) (.leaf 36)) (.node (.leaf 40) (.leaf 13) (.leaf 68)) (.node (.leaf 53) (.leaf 34) (.leaf 43))) (.node (.node (.leaf 61) (.leaf 25) (.leaf 37)) (.node (.leaf 36) (.leaf 16) (.leaf 49)) (.node (.leaf 64) (.leaf 24) (.leaf 62)))))
        (.node
          (.node (.node (.node (.leaf 61) (.leaf 45) (.leaf 38)) (.node (.leaf 27) (.leaf 35) (.leaf 45)) (.node (.leaf 56) (.leaf 13) (.leaf 48))) (.node (.node (.leaf 43) (.leaf 29) (.leaf 26)) (.node (.leaf 62) (.leaf 32) (.leaf 52)) (.node (.leaf 62) (.leaf 23) (.leaf 36))) (.node (.node (.leaf 67) (.leaf 29) (.leaf 29)) (.node (.leaf 45) (.leaf 29) (.leaf 57)) (.node (.leaf 50) (.leaf 34) (.leaf 56))))
          (.node (.node (.node (.leaf 43) (.leaf 32) (.leaf 41)) (.node (.leaf 30) (.leaf 44) (.leaf 34)) (.node (.leaf 52) (.leaf 16) (.leaf 79))) (.node (.node (.leaf 42) (.leaf 27) (.leaf 31)) (.node (.leaf 33) (.leaf 25) (.leaf 70)) (.node (.leaf 56) (.leaf 44) (.leaf 50))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 39)) (.node (.leaf 34) (.leaf 15) (.leaf 80)) (.node (.leaf 60) (.leaf 16) (.leaf 72))))
          (.node (.node (.node (.leaf 61) (.leaf 42) (.leaf 41)) (.node (.leaf 50) (.leaf 43) (.leaf 44)) (.node (.leaf 66) (.leaf 9) (.leaf 70))) (.node (.node (.leaf 50) (.leaf 44) (.leaf 23)) (.node (.leaf 39) (.leaf 25) (.leaf 66)) (.node (.leaf 61) (.leaf 15) (.leaf 37))) (.node (.node (.leaf 64) (.leaf 42) (.leaf 36)) (.node (.leaf 43) (.leaf 32) (.leaf 72)) (.node (.leaf 68) (.leaf 25) (.leaf 80)))))))
def tropV10_3 : TriTree :=
  .node
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 40) (.leaf 29) (.leaf 39)) (.node (.leaf 36) (.leaf 28) (.leaf 43)) (.node (.leaf 47) (.leaf 25) (.leaf 59))) (.node (.node (.leaf 38) (.leaf 25) (.leaf 26)) (.node (.leaf 47) (.leaf 27) (.leaf 54)) (.node (.leaf 36) (.leaf 16) (.leaf 32))) (.node (.node (.leaf 46) (.leaf 28) (.leaf 43)) (.node (.leaf 32) (.leaf 28) (.leaf 48)) (.node (.leaf 43) (.leaf 36) (.leaf 43))))
          (.node (.node (.node (.leaf 28) (.leaf 36) (.leaf 44)) (.node (.leaf 43) (.leaf 52) (.leaf 44)) (.node (.leaf 48) (.leaf 28) (.leaf 63))) (.node (.node (.leaf 25) (.leaf 28) (.leaf 52)) (.node (.leaf 47) (.leaf 40) (.leaf 43)) (.node (.leaf 43) (.leaf 28) (.leaf 61))) (.node (.node (.leaf 80) (.leaf 20) (.leaf 50)) (.node (.leaf 32) (.leaf 25) (.leaf 65)) (.node (.leaf 77) (.leaf 25) (.leaf 71))))
          (.node (.node (.node (.leaf 45) (.leaf 59) (.leaf 37)) (.node (.leaf 32) (.leaf 22) (.leaf 50)) (.node (.leaf 75) (.leaf 16) (.leaf 54))) (.node (.node (.leaf 34) (.leaf 36) (.leaf 43)) (.node (.leaf 34) (.leaf 9) (.leaf 77)) (.node (.leaf 42) (.leaf 15) (.leaf 58))) (.node (.node (.leaf 39) (.leaf 43) (.leaf 36)) (.node (.leaf 43) (.leaf 16) (.leaf 75)) (.node (.leaf 46) (.leaf 25) (.leaf 76)))))
        (.node
          (.node (.node (.node (.leaf 34) (.leaf 61) (.leaf 68)) (.node (.leaf 29) (.leaf 43) (.leaf 38)) (.node (.leaf 72) (.leaf 36) (.leaf 54))) (.node (.node (.leaf 46) (.leaf 33) (.leaf 34)) (.node (.leaf 42) (.leaf 27) (.leaf 43)) (.node (.leaf 39) (.leaf 16) (.leaf 61))) (.node (.node (.leaf 44) (.leaf 52) (.leaf 31)) (.node (.leaf 54) (.leaf 18) (.leaf 59)) (.node (.leaf 48) (.leaf 32) (.leaf 70))))
          (.node (.node (.node (.leaf 30) (.leaf 44) (.leaf 43)) (.node (.leaf 29) (.leaf 41) (.leaf 52)) (.node (.leaf 54) (.leaf 19) (.leaf 77))) (.node (.node (.leaf 41) (.leaf 35) (.leaf 27)) (.node (.leaf 35) (.leaf 43) (.leaf 43)) (.node (.leaf 57) (.leaf 21) (.leaf 72))) (.node (.node (.leaf 70) (.leaf 32) (.leaf 42)) (.node (.leaf 32) (.leaf 10) (.leaf 77)) (.node (.leaf 44) (.leaf 12) (.leaf 61))))
          (.node (.node (.node (.leaf 52) (.leaf 62) (.leaf 45)) (.node (.leaf 46) (.leaf 32) (.leaf 61)) (.node (.leaf 66) (.leaf 24) (.leaf 59))) (.node (.node (.leaf 32) (.leaf 43) (.leaf 34)) (.node (.leaf 42) (.leaf 31) (.leaf 55)) (.node (.leaf 46) (.leaf 44) (.leaf 35))) (.node (.node (.leaf 52) (.leaf 25) (.leaf 26)) (.node (.leaf 45) (.leaf 17) (.leaf 65)) (.node (.leaf 62) (.leaf 12) (.leaf 68)))))
        (.node
          (.node (.node (.node (.leaf 58) (.leaf 34) (.leaf 51)) (.node (.leaf 38) (.leaf 59) (.leaf 46)) (.node (.leaf 68) (.leaf 16) (.leaf 61))) (.node (.node (.leaf 49) (.leaf 25) (.leaf 25)) (.node (.leaf 46) (.leaf 30) (.leaf 58)) (.node (.leaf 52) (.leaf 15) (.leaf 43))) (.node (.node (.leaf 61) (.leaf 54) (.leaf 36)) (.node (.leaf 50) (.leaf 39) (.leaf 56)) (.node (.leaf 38) (.leaf 28) (.leaf 72))))
          (.node (.node (.node (.leaf 45) (.leaf 44) (.leaf 29)) (.node (.leaf 32) (.leaf 44) (.leaf 41)) (.node (.leaf 62) (.leaf 31) (.leaf 80))) (.node (.node (.leaf 43) (.leaf 32) (.leaf 34)) (.node (.leaf 52) (.leaf 25) (.leaf 70)) (.node (.leaf 54) (.leaf 22) (.leaf 42))) (.node (.node (.leaf 50) (.leaf 31) (.leaf 31)) (.node (.leaf 43) (.leaf 16) (.leaf 70)) (.node (.leaf 61) (.leaf 29) (.leaf 58))))
          (.node (.node (.node (.leaf 59) (.leaf 41) (.leaf 36)) (.node (.leaf 59) (.leaf 31) (.leaf 52)) (.node (.leaf 77) (.leaf 12) (.leaf 67))) (.node (.node (.leaf 34) (.leaf 25) (.leaf 48)) (.node (.leaf 52) (.leaf 32) (.leaf 50)) (.node (.leaf 56) (.leaf 25) (.leaf 37))) (.node (.node (.leaf 40) (.leaf 24) (.leaf 21)) (.node (.leaf 38) (.leaf 25) (.leaf 79)) (.node (.leaf 58) (.leaf 25) (.leaf 72))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 54) (.leaf 41) (.leaf 41)) (.node (.leaf 34) (.leaf 34) (.leaf 49)) (.node (.leaf 51) (.leaf 27) (.leaf 54))) (.node (.node (.leaf 54) (.leaf 25) (.leaf 25)) (.node (.leaf 55) (.leaf 34) (.leaf 44)) (.node (.leaf 54) (.leaf 25) (.leaf 34))) (.node (.node (.leaf 43) (.leaf 39) (.leaf 45)) (.node (.leaf 35) (.leaf 12) (.leaf 52)) (.node (.leaf 47) (.leaf 27) (.leaf 54))))
          (.node (.node (.node (.leaf 27) (.leaf 34) (.leaf 68)) (.node (.leaf 34) (.leaf 36) (.leaf 45)) (.node (.leaf 61) (.leaf 37) (.leaf 60))) (.node (.node (.leaf 30) (.leaf 34) (.leaf 27)) (.node (.leaf 33) (.leaf 24) (.leaf 50)) (.node (.leaf 41) (.leaf 34) (.leaf 38))) (.node (.node (.leaf 64) (.leaf 25) (.leaf 57)) (.node (.leaf 29) (.leaf 30) (.leaf 59)) (.node (.leaf 61) (.leaf 14) (.leaf 80))))
          (.node (.node (.node (.leaf 33) (.leaf 44) (.leaf 29)) (.node (.leaf 30) (.leaf 23) (.leaf 48)) (.node (.leaf 62) (.leaf 34) (.leaf 68))) (.node (.node (.leaf 34) (.leaf 22) (.leaf 35)) (.node (.leaf 41) (.leaf 20) (.leaf 68)) (.node (.leaf 40) (.leaf 18) (.leaf 47))) (.node (.node (.leaf 43) (.leaf 26) (.leaf 29)) (.node (.leaf 43) (.leaf 16) (.leaf 59)) (.node (.leaf 47) (.leaf 13) (.leaf 71)))))
        (.node
          (.node (.node (.node (.leaf 37) (.leaf 38) (.leaf 52)) (.node (.leaf 38) (.leaf 43) (.leaf 54)) (.node (.leaf 79) (.leaf 21) (.leaf 52))) (.node (.node (.leaf 47) (.leaf 36) (.leaf 19)) (.node (.leaf 59) (.leaf 28) (.leaf 43)) (.node (.leaf 43) (.leaf 34) (.leaf 52))) (.node (.node (.leaf 61) (.leaf 37) (.leaf 49)) (.node (.leaf 43) (.leaf 20) (.leaf 70)) (.node (.leaf 38) (.leaf 34) (.leaf 47))))
          (.node (.node (.node (.leaf 43) (.leaf 43) (.leaf 36)) (.node (.leaf 54) (.leaf 46) (.leaf 50)) (.node (.leaf 62) (.leaf 36) (.leaf 80))) (.node (.node (.leaf 34) (.leaf 41) (.leaf 41)) (.node (.leaf 49) (.leaf 27) (.leaf 56)) (.node (.leaf 51) (.leaf 34) (.leaf 55))) (.node (.node (.leaf 47) (.leaf 43) (.leaf 34)) (.node (.leaf 27) (.leaf 9) (.leaf 60)) (.node (.leaf 52) (.leaf 2) (.leaf 63))))
          (.node (.node (.node (.leaf 45) (.leaf 55) (.leaf 40)) (.node (.leaf 47) (.leaf 24) (.leaf 54)) (.node (.leaf 62) (.leaf 21) (.leaf 46))) (.node (.node (.leaf 43) (.leaf 26) (.leaf 32)) (.node (.leaf 34) (.leaf 18) (.leaf 53)) (.node (.leaf 50) (.leaf 23) (.leaf 51))) (.node (.node (.leaf 36) (.leaf 24) (.leaf 43)) (.node (.leaf 37) (.leaf 18) (.leaf 47)) (.node (.leaf 70) (.leaf 30) (.leaf 55)))))
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 45) (.leaf 39)) (.node (.leaf 39) (.leaf 45) (.leaf 49)) (.node (.leaf 67) (.leaf 9) (.leaf 49))) (.node (.node (.leaf 36) (.leaf 34) (.leaf 50)) (.node (.leaf 48) (.leaf 50) (.leaf 38)) (.node (.leaf 41) (.leaf 14) (.leaf 33))) (.node (.node (.leaf 54) (.leaf 50) (.leaf 34)) (.node (.leaf 50) (.leaf 34) (.leaf 43)) (.node (.leaf 61) (.leaf 24) (.leaf 51))))
          (.node (.node (.node (.leaf 34) (.leaf 45) (.leaf 35)) (.node (.leaf 43) (.leaf 43) (.leaf 34)) (.node (.leaf 62) (.leaf 18) (.leaf 66))) (.node (.node (.leaf 50) (.leaf 43) (.leaf 25)) (.node (.leaf 42) (.leaf 25) (.leaf 47)) (.node (.leaf 38) (.leaf 31) (.leaf 37))) (.node (.node (.leaf 59) (.leaf 25) (.leaf 34)) (.node (.leaf 43) (.leaf 23) (.leaf 73)) (.node (.leaf 52) (.leaf 13) (.leaf 72))))
          (.node (.node (.node (.leaf 61) (.leaf 44) (.leaf 40)) (.node (.leaf 37) (.leaf 16) (.leaf 43)) (.node (.leaf 68) (.leaf 23) (.leaf 64))) (.node (.node (.leaf 37) (.leaf 30) (.leaf 27)) (.node (.leaf 22) (.leaf 25) (.leaf 61)) (.node (.leaf 53) (.leaf 25) (.leaf 36))) (.node (.node (.leaf 61) (.leaf 33) (.leaf 23)) (.node (.leaf 27) (.leaf 28) (.leaf 53)) (.node (.leaf 54) (.leaf 23) (.leaf 77))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 61) (.leaf 40) (.leaf 49)) (.node (.leaf 33) (.leaf 32) (.leaf 49)) (.node (.leaf 49) (.leaf 23) (.leaf 59))) (.node (.node (.leaf 55) (.leaf 16) (.leaf 34)) (.node (.leaf 39) (.leaf 32) (.leaf 52)) (.node (.leaf 50) (.leaf 16) (.leaf 29))) (.node (.node (.leaf 52) (.leaf 30) (.leaf 43)) (.node (.leaf 36) (.leaf 15) (.leaf 52)) (.node (.leaf 50) (.leaf 32) (.leaf 56))))
          (.node (.node (.node (.leaf 34) (.leaf 32) (.leaf 52)) (.node (.leaf 34) (.leaf 44) (.leaf 50)) (.node (.leaf 42) (.leaf 25) (.leaf 68))) (.node (.node (.leaf 28) (.leaf 32) (.leaf 36)) (.node (.leaf 34) (.leaf 23) (.leaf 59)) (.node (.leaf 36) (.leaf 40) (.leaf 49))) (.node (.node (.leaf 63) (.leaf 25) (.leaf 52)) (.node (.leaf 30) (.leaf 18) (.leaf 63)) (.node (.leaf 54) (.leaf 7) (.leaf 80))))
          (.node (.node (.node (.leaf 61) (.leaf 62) (.leaf 46)) (.node (.leaf 43) (.leaf 46) (.leaf 61)) (.node (.leaf 80) (.leaf 13) (.leaf 60))) (.node (.node (.leaf 43) (.leaf 27) (.leaf 34)) (.node (.leaf 34) (.leaf 9) (.leaf 64)) (.node (.leaf 45) (.leaf 30) (.leaf 52))) (.node (.node (.leaf 50) (.leaf 61) (.leaf 44)) (.node (.leaf 43) (.leaf 25) (.leaf 54)) (.node (.leaf 51) (.leaf 27) (.leaf 69)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 41) (.leaf 61)) (.node (.leaf 42) (.leaf 27) (.leaf 55)) (.node (.leaf 63) (.leaf 11) (.leaf 70))) (.node (.node (.leaf 36) (.leaf 21) (.leaf 23)) (.node (.leaf 52) (.leaf 34) (.leaf 52)) (.node (.leaf 61) (.leaf 16) (.leaf 36))) (.node (.node (.leaf 60) (.leaf 52) (.leaf 34)) (.node (.leaf 61) (.leaf 15) (.leaf 60)) (.node (.leaf 41) (.leaf 16) (.leaf 61))))
          (.node (.node (.node (.leaf 49) (.leaf 36) (.leaf 38)) (.node (.leaf 50) (.leaf 33) (.leaf 49)) (.node (.leaf 52) (.leaf 21) (.leaf 64))) (.node (.node (.leaf 52) (.leaf 34) (.leaf 38)) (.node (.leaf 62) (.leaf 25) (.leaf 54)) (.node (.leaf 56) (.leaf 23) (.leaf 61))) (.node (.node (.leaf 68) (.leaf 24) (.leaf 50)) (.node (.leaf 27) (.leaf 6) (.leaf 72)) (.node (.leaf 43) (.leaf 5) (.leaf 67))))
          (.node (.node (.node (.leaf 47) (.leaf 44) (.leaf 30)) (.node (.leaf 38) (.leaf 32) (.leaf 63)) (.node (.leaf 61) (.leaf 23) (.leaf 49))) (.node (.node (.leaf 35) (.leaf 20) (.leaf 27)) (.node (.leaf 50) (.leaf 29) (.leaf 60)) (.node (.leaf 61) (.leaf 33) (.leaf 39))) (.node (.node (.leaf 40) (.leaf 43) (.leaf 34)) (.node (.leaf 30) (.leaf 12) (.leaf 59)) (.node (.leaf 70) (.leaf 23) (.leaf 61)))))
        (.node
          (.node (.node (.node (.leaf 48) (.leaf 43) (.leaf 48)) (.node (.leaf 27) (.leaf 43) (.leaf 52)) (.node (.leaf 52) (.leaf 12) (.leaf 40))) (.node (.node (.leaf 34) (.leaf 18) (.leaf 34)) (.node (.leaf 55) (.leaf 59) (.leaf 56)) (.node (.leaf 52) (.leaf 16) (.leaf 41))) (.node (.node (.leaf 77) (.leaf 31) (.leaf 43)) (.node (.leaf 43) (.leaf 46) (.leaf 49)) (.node (.leaf 43) (.leaf 18) (.leaf 51))))
          (.node (.node (.node (.leaf 45) (.leaf 22) (.leaf 33)) (.node (.leaf 34) (.leaf 45) (.leaf 52)) (.node (.leaf 62) (.leaf 29) (.leaf 80))) (.node (.node (.leaf 33) (.leaf 26) (.leaf 34)) (.node (.leaf 36) (.leaf 27) (.leaf 68)) (.node (.leaf 43) (.leaf 44) (.leaf 42))) (.node (.node (.leaf 46) (.leaf 24) (.leaf 29)) (.node (.leaf 32) (.leaf 40) (.leaf 64)) (.node (.leaf 61) (.leaf 13) (.leaf 79))))
          (.node (.node (.node (.leaf 48) (.leaf 34) (.leaf 45)) (.node (.leaf 46) (.leaf 32) (.leaf 40)) (.node (.leaf 64) (.leaf 8) (.leaf 70))) (.node (.node (.leaf 39) (.leaf 43) (.leaf 32)) (.node (.leaf 33) (.leaf 22) (.leaf 59)) (.node (.leaf 62) (.leaf 32) (.leaf 34))) (.node (.node (.leaf 48) (.leaf 34) (.leaf 43)) (.node (.leaf 30) (.leaf 22) (.leaf 62)) (.node (.leaf 72) (.leaf 14) (.leaf 80)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 34) (.leaf 50)) (.node (.leaf 41) (.leaf 31) (.leaf 39)) (.node (.leaf 54) (.leaf 11) (.leaf 61))) (.node (.node (.leaf 57) (.leaf 31) (.leaf 32)) (.node (.leaf 43) (.leaf 25) (.leaf 68)) (.node (.leaf 41) (.leaf 37) (.leaf 34))) (.node (.node (.leaf 44) (.leaf 39) (.leaf 44)) (.node (.leaf 46) (.leaf 25) (.leaf 54)) (.node (.leaf 49) (.leaf 34) (.leaf 37))))
          (.node (.node (.node (.leaf 36) (.leaf 38) (.leaf 45)) (.node (.leaf 32) (.leaf 41) (.leaf 42)) (.node (.leaf 62) (.leaf 28) (.leaf 57))) (.node (.node (.leaf 25) (.leaf 26) (.leaf 38)) (.node (.leaf 52) (.leaf 34) (.leaf 49)) (.node (.leaf 34) (.leaf 39) (.leaf 63))) (.node (.node (.leaf 62) (.leaf 34) (.leaf 52)) (.node (.leaf 25) (.leaf 25) (.leaf 56)) (.node (.leaf 63) (.leaf 25) (.leaf 80))))
          (.node (.node (.node (.leaf 52) (.leaf 52) (.leaf 44)) (.node (.leaf 49) (.leaf 29) (.leaf 42)) (.node (.leaf 77) (.leaf 7) (.leaf 54))) (.node (.node (.leaf 41) (.leaf 27) (.leaf 55)) (.node (.leaf 52) (.leaf 17) (.leaf 79)) (.node (.leaf 50) (.leaf 13) (.leaf 54))) (.node (.node (.leaf 37) (.leaf 52) (.leaf 34)) (.node (.leaf 43) (.leaf 9) (.leaf 70)) (.node (.leaf 70) (.leaf 25) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 62) (.leaf 59)) (.node (.leaf 43) (.leaf 41) (.leaf 59)) (.node (.leaf 79) (.leaf 27) (.leaf 70))) (.node (.node (.leaf 54) (.leaf 23) (.leaf 24)) (.node (.leaf 40) (.leaf 29) (.leaf 44)) (.node (.leaf 39) (.leaf 17) (.leaf 40))) (.node (.node (.leaf 50) (.leaf 43) (.leaf 25)) (.node (.leaf 59) (.leaf 18) (.leaf 51)) (.node (.leaf 49) (.leaf 34) (.leaf 50))))
          (.node (.node (.node (.leaf 36) (.leaf 44) (.leaf 67)) (.node (.leaf 34) (.leaf 36) (.leaf 44)) (.node (.leaf 46) (.leaf 15) (.leaf 70))) (.node (.node (.leaf 34) (.leaf 34) (.leaf 33)) (.node (.leaf 39) (.leaf 39) (.leaf 61)) (.node (.leaf 43) (.leaf 34) (.leaf 79))) (.node (.node (.leaf 56) (.leaf 24) (.leaf 33)) (.node (.leaf 47) (.leaf 18) (.leaf 71)) (.node (.leaf 35) (.leaf 11) (.leaf 66))))
          (.node (.node (.node (.leaf 50) (.leaf 52) (.leaf 43)) (.node (.leaf 54) (.leaf 34) (.leaf 63)) (.node (.leaf 59) (.leaf 16) (.leaf 52))) (.node (.node (.leaf 34) (.leaf 38) (.leaf 44)) (.node (.leaf 33) (.leaf 18) (.leaf 77)) (.node (.leaf 52) (.leaf 41) (.leaf 33))) (.node (.node (.leaf 49) (.leaf 27) (.leaf 32)) (.node (.leaf 39) (.leaf 34) (.leaf 52)) (.node (.leaf 80) (.leaf 16) (.leaf 66)))))
        (.node
          (.node (.node (.node (.leaf 61) (.leaf 34) (.leaf 52)) (.node (.leaf 30) (.leaf 43) (.leaf 54)) (.node (.leaf 80) (.leaf 34) (.leaf 54))) (.node (.node (.leaf 27) (.leaf 36) (.leaf 43)) (.node (.leaf 62) (.leaf 36) (.leaf 53)) (.node (.leaf 43) (.leaf 26) (.leaf 42))) (.node (.node (.leaf 61) (.leaf 37) (.leaf 32)) (.node (.leaf 27) (.leaf 20) (.leaf 70)) (.node (.leaf 42) (.leaf 16) (.leaf 61))))
          (.node (.node (.node (.leaf 50) (.leaf 30) (.leaf 40)) (.node (.leaf 34) (.leaf 62) (.leaf 45)) (.node (.leaf 53) (.leaf 18) (.leaf 74))) (.node (.node (.leaf 39) (.leaf 20) (.leaf 16)) (.node (.leaf 43) (.leaf 23) (.leaf 50)) (.node (.leaf 51) (.leaf 22) (.leaf 48))) (.node (.node (.leaf 46) (.leaf 43) (.leaf 36)) (.node (.leaf 41) (.leaf 14) (.leaf 70)) (.node (.leaf 42) (.leaf 12) (.leaf 55))))
          (.node (.node (.node (.leaf 79) (.leaf 37) (.leaf 29)) (.node (.leaf 47) (.leaf 24) (.leaf 56)) (.node (.leaf 79) (.leaf 14) (.leaf 70))) (.node (.node (.leaf 43) (.leaf 24) (.leaf 34)) (.node (.leaf 41) (.leaf 34) (.leaf 52)) (.node (.leaf 50) (.leaf 43) (.leaf 47))) (.node (.node (.leaf 38) (.leaf 27) (.leaf 29)) (.node (.leaf 43) (.leaf 23) (.leaf 80)) (.node (.leaf 51) (.leaf 34) (.leaf 79))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 45) (.leaf 51)) (.node (.leaf 34) (.leaf 30) (.leaf 33)) (.node (.leaf 59) (.leaf 23) (.leaf 52))) (.node (.node (.leaf 51) (.leaf 34) (.leaf 29)) (.node (.leaf 48) (.leaf 29) (.leaf 45)) (.node (.leaf 37) (.leaf 13) (.leaf 34))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 54)) (.node (.leaf 37) (.leaf 27) (.leaf 57)) (.node (.leaf 51) (.leaf 20) (.leaf 40))))
          (.node (.node (.node (.leaf 38) (.leaf 44) (.leaf 43)) (.node (.leaf 45) (.leaf 43) (.leaf 45)) (.node (.leaf 61) (.leaf 30) (.leaf 65))) (.node (.node (.leaf 30) (.leaf 25) (.leaf 25)) (.node (.leaf 36) (.leaf 26) (.leaf 46)) (.node (.leaf 43) (.leaf 32) (.leaf 42))) (.node (.node (.leaf 64) (.leaf 32) (.leaf 52)) (.node (.leaf 23) (.leaf 25) (.leaf 73)) (.node (.leaf 63) (.leaf 23) (.leaf 80))))
          (.node (.node (.node (.leaf 52) (.leaf 46) (.leaf 34)) (.node (.leaf 36) (.leaf 32) (.leaf 47)) (.node (.leaf 77) (.leaf 25) (.leaf 72))) (.node (.node (.leaf 27) (.leaf 25) (.leaf 43)) (.node (.leaf 43) (.leaf 29) (.leaf 61)) (.node (.leaf 50) (.leaf 10) (.leaf 35))) (.node (.node (.leaf 61) (.leaf 32) (.leaf 43)) (.node (.leaf 52) (.leaf 25) (.leaf 70)) (.node (.leaf 57) (.leaf 15) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 37) (.leaf 42) (.leaf 47)) (.node (.leaf 50) (.leaf 28) (.leaf 53)) (.node (.leaf 73) (.leaf 14) (.leaf 47))) (.node (.node (.leaf 30) (.leaf 39) (.leaf 20)) (.node (.leaf 44) (.leaf 36) (.leaf 52)) (.node (.leaf 43) (.leaf 25) (.leaf 42))) (.node (.node (.leaf 48) (.leaf 61) (.leaf 41)) (.node (.leaf 45) (.leaf 30) (.leaf 73)) (.node (.leaf 50) (.leaf 18) (.leaf 45))))
          (.node (.node (.node (.leaf 34) (.leaf 30) (.leaf 45)) (.node (.leaf 37) (.leaf 41) (.leaf 37)) (.node (.leaf 52) (.leaf 43) (.leaf 70))) (.node (.node (.leaf 35) (.leaf 43) (.leaf 40)) (.node (.leaf 61) (.leaf 29) (.leaf 52)) (.node (.leaf 52) (.leaf 25) (.leaf 46))) (.node (.node (.leaf 54) (.leaf 25) (.leaf 37)) (.node (.leaf 34) (.leaf 4) (.leaf 61)) (.node (.leaf 56) (.leaf 12) (.leaf 62))))
          (.node (.node (.node (.leaf 40) (.leaf 62) (.leaf 27)) (.node (.leaf 55) (.leaf 23) (.leaf 44)) (.node (.leaf 62) (.leaf 25) (.leaf 70))) (.node (.node (.leaf 32) (.leaf 25) (.leaf 34)) (.node (.leaf 36) (.leaf 16) (.leaf 49)) (.node (.leaf 52) (.leaf 27) (.leaf 54))) (.node (.node (.leaf 50) (.leaf 25) (.leaf 44)) (.node (.leaf 32) (.leaf 9) (.leaf 51)) (.node (.leaf 61) (.leaf 27) (.leaf 53)))))
        (.node
          (.node (.node (.node (.leaf 42) (.leaf 41) (.leaf 39)) (.node (.leaf 28) (.leaf 52) (.leaf 43)) (.node (.leaf 61) (.leaf 9) (.leaf 59))) (.node (.node (.leaf 36) (.leaf 32) (.leaf 43)) (.node (.leaf 52) (.leaf 45) (.leaf 36)) (.node (.leaf 61) (.leaf 19) (.leaf 52))) (.node (.node (.leaf 54) (.leaf 40) (.leaf 45)) (.node (.leaf 61) (.leaf 33) (.leaf 48)) (.node (.leaf 43) (.leaf 23) (.leaf 68))))
          (.node (.node (.node (.leaf 59) (.leaf 52) (.leaf 35)) (.node (.leaf 43) (.leaf 46) (.leaf 35)) (.node (.leaf 62) (.leaf 16) (.leaf 65))) (.node (.node (.leaf 48) (.leaf 24) (.leaf 34)) (.node (.leaf 35) (.leaf 36) (.leaf 56)) (.node (.leaf 43) (.leaf 36) (.leaf 61))) (.node (.node (.leaf 51) (.leaf 26) (.leaf 31)) (.node (.leaf 32) (.leaf 16) (.leaf 79)) (.node (.leaf 50) (.leaf 16) (.leaf 62))))
          (.node (.node (.node (.leaf 52) (.leaf 44) (.leaf 30)) (.node (.leaf 36) (.leaf 18) (.leaf 50)) (.node (.leaf 62) (.leaf 16) (.leaf 80))) (.node (.node (.leaf 61) (.leaf 26) (.leaf 34)) (.node (.leaf 30) (.leaf 17) (.leaf 48)) (.node (.leaf 61) (.leaf 24) (.leaf 33))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 26)) (.node (.leaf 27) (.leaf 25) (.leaf 70)) (.node (.leaf 51) (.leaf 16) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 48) (.leaf 31) (.leaf 66)) (.node (.leaf 52) (.leaf 22) (.leaf 52)) (.node (.leaf 58) (.leaf 23) (.leaf 54))) (.node (.node (.leaf 56) (.leaf 32) (.leaf 30)) (.node (.leaf 45) (.leaf 48) (.leaf 54)) (.node (.leaf 40) (.leaf 12) (.leaf 41))) (.node (.node (.leaf 43) (.leaf 31) (.leaf 36)) (.node (.leaf 47) (.leaf 32) (.leaf 59)) (.node (.leaf 34) (.leaf 46) (.leaf 51))))
          (.node (.node (.node (.leaf 38) (.leaf 32) (.leaf 54)) (.node (.leaf 35) (.leaf 43) (.leaf 59)) (.node (.leaf 46) (.leaf 32) (.leaf 58))) (.node (.node (.leaf 41) (.leaf 44) (.leaf 43)) (.node (.leaf 36) (.leaf 34) (.leaf 43)) (.node (.leaf 34) (.leaf 37) (.leaf 59))) (.node (.node (.leaf 70) (.leaf 25) (.leaf 44)) (.node (.leaf 26) (.leaf 18) (.leaf 61)) (.node (.leaf 44) (.leaf 13) (.leaf 68))))
          (.node (.node (.node (.leaf 40) (.leaf 43) (.leaf 45)) (.node (.leaf 34) (.leaf 36) (.leaf 61)) (.node (.leaf 62) (.leaf 32) (.leaf 58))) (.node (.node (.leaf 34) (.leaf 25) (.leaf 34)) (.node (.leaf 33) (.leaf 31) (.leaf 69)) (.node (.leaf 43) (.leaf 16) (.leaf 49))) (.node (.node (.leaf 43) (.leaf 40) (.leaf 43)) (.node (.leaf 31) (.leaf 25) (.leaf 54)) (.node (.leaf 54) (.leaf 25) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 38) (.leaf 59) (.leaf 55)) (.node (.leaf 33) (.leaf 36) (.leaf 58)) (.node (.leaf 56) (.leaf 20) (.leaf 68))) (.node (.node (.leaf 35) (.leaf 29) (.leaf 22)) (.node (.leaf 46) (.leaf 34) (.leaf 43)) (.node (.leaf 46) (.leaf 18) (.leaf 47))) (.node (.node (.leaf 61) (.leaf 54) (.leaf 22)) (.node (.leaf 42) (.leaf 11) (.leaf 54)) (.node (.leaf 51) (.leaf 18) (.leaf 41))))
          (.node (.node (.node (.leaf 29) (.leaf 34) (.leaf 43)) (.node (.leaf 39) (.leaf 24) (.leaf 61)) (.node (.leaf 45) (.leaf 27) (.leaf 63))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 27)) (.node (.leaf 48) (.leaf 27) (.leaf 70)) (.node (.leaf 54) (.leaf 32) (.leaf 48))) (.node (.node (.leaf 72) (.leaf 34) (.leaf 52)) (.node (.leaf 43) (.leaf 11) (.leaf 77)) (.node (.leaf 50) (.leaf 7) (.leaf 71))))
          (.node (.node (.node (.leaf 46) (.leaf 45) (.leaf 38)) (.node (.leaf 57) (.leaf 34) (.leaf 72)) (.node (.leaf 62) (.leaf 34) (.leaf 58))) (.node (.node (.leaf 41) (.leaf 18) (.leaf 29)) (.node (.leaf 52) (.leaf 16) (.leaf 61)) (.node (.leaf 52) (.leaf 34) (.leaf 42))) (.node (.node (.leaf 49) (.leaf 39) (.leaf 44)) (.node (.leaf 41) (.leaf 13) (.leaf 59)) (.node (.leaf 55) (.leaf 14) (.leaf 70)))))
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 34) (.leaf 36)) (.node (.leaf 25) (.leaf 41) (.leaf 38)) (.node (.leaf 54) (.leaf 15) (.leaf 50))) (.node (.node (.leaf 38) (.leaf 34) (.leaf 20)) (.node (.leaf 57) (.leaf 43) (.leaf 44)) (.node (.leaf 58) (.leaf 14) (.leaf 32))) (.node (.node (.leaf 63) (.leaf 43) (.leaf 27)) (.node (.leaf 52) (.leaf 41) (.leaf 61)) (.node (.leaf 47) (.leaf 34) (.leaf 54))))
          (.node (.node (.node (.leaf 43) (.leaf 34) (.leaf 58)) (.node (.leaf 41) (.leaf 52) (.leaf 45)) (.node (.leaf 61) (.leaf 16) (.leaf 79))) (.node (.node (.leaf 43) (.leaf 26) (.leaf 29)) (.node (.leaf 35) (.leaf 18) (.leaf 72)) (.node (.leaf 45) (.leaf 36) (.leaf 39))) (.node (.node (.leaf 64) (.leaf 25) (.leaf 41)) (.node (.leaf 41) (.leaf 23) (.leaf 80)) (.node (.leaf 61) (.leaf 20) (.leaf 80))))
          (.node (.node (.node (.leaf 50) (.leaf 43) (.leaf 43)) (.node (.leaf 54) (.leaf 25) (.leaf 42)) (.node (.leaf 69) (.leaf 5) (.leaf 62))) (.node (.node (.leaf 37) (.leaf 44) (.leaf 50)) (.node (.leaf 36) (.leaf 16) (.leaf 53)) (.node (.leaf 59) (.leaf 19) (.leaf 41))) (.node (.node (.leaf 49) (.leaf 34) (.leaf 26)) (.node (.leaf 29) (.leaf 14) (.leaf 67)) (.node (.leaf 62) (.leaf 18) (.leaf 80)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 30) (.leaf 43)) (.node (.leaf 34) (.leaf 26) (.leaf 35)) (.node (.leaf 68) (.leaf 14) (.leaf 45))) (.node (.node (.leaf 43) (.leaf 24) (.leaf 25)) (.node (.leaf 52) (.leaf 34) (.leaf 63)) (.node (.leaf 47) (.leaf 16) (.leaf 36))) (.node (.node (.leaf 35) (.leaf 32) (.leaf 40)) (.node (.leaf 29) (.leaf 43) (.leaf 54)) (.node (.leaf 61) (.leaf 34) (.leaf 39))))
          (.node (.node (.node (.leaf 35) (.leaf 31) (.leaf 44)) (.node (.leaf 36) (.leaf 35) (.leaf 45)) (.node (.leaf 43) (.leaf 43) (.leaf 77))) (.node (.node (.leaf 27) (.leaf 34) (.leaf 29)) (.node (.leaf 36) (.leaf 31) (.leaf 54)) (.node (.leaf 47) (.leaf 32) (.leaf 52))) (.node (.node (.leaf 80) (.leaf 29) (.leaf 41)) (.node (.leaf 20) (.leaf 14) (.leaf 60)) (.node (.leaf 72) (.leaf 18) (.leaf 70))))
          (.node (.node (.node (.leaf 44) (.leaf 55) (.leaf 40)) (.node (.leaf 27) (.leaf 22) (.leaf 38)) (.node (.leaf 73) (.leaf 16) (.leaf 54))) (.node (.node (.leaf 45) (.leaf 25) (.leaf 38)) (.node (.leaf 41) (.leaf 16) (.leaf 65)) (.node (.leaf 33) (.leaf 26) (.leaf 70))) (.node (.node (.leaf 42) (.leaf 42) (.leaf 34)) (.node (.leaf 50) (.leaf 16) (.leaf 68)) (.node (.leaf 70) (.leaf 34) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 34) (.leaf 52) (.leaf 53)) (.node (.leaf 39) (.leaf 29) (.leaf 47)) (.node (.leaf 61) (.leaf 25) (.leaf 50))) (.node (.node (.leaf 51) (.leaf 32) (.leaf 34)) (.node (.leaf 44) (.leaf 32) (.leaf 35)) (.node (.leaf 44) (.leaf 16) (.leaf 50))) (.node (.node (.leaf 42) (.leaf 50) (.leaf 34)) (.node (.leaf 46) (.leaf 9) (.leaf 52)) (.node (.leaf 65) (.leaf 25) (.leaf 49))))
          (.node (.node (.node (.leaf 36) (.leaf 44) (.leaf 43)) (.node (.leaf 43) (.leaf 43) (.leaf 52)) (.node (.leaf 61) (.leaf 10) (.leaf 68))) (.node (.node (.leaf 31) (.leaf 35) (.leaf 24)) (.node (.leaf 41) (.leaf 28) (.leaf 49)) (.node (.leaf 43) (.leaf 25) (.leaf 61))) (.node (.node (.leaf 51) (.leaf 25) (.leaf 43)) (.node (.leaf 43) (.leaf 25) (.leaf 80)) (.node (.leaf 42) (.leaf 8) (.leaf 64))))
          (.node (.node (.node (.leaf 59) (.leaf 61) (.leaf 52)) (.node (.leaf 51) (.leaf 25) (.leaf 55)) (.node (.leaf 53) (.leaf 32) (.leaf 52))) (.node (.node (.leaf 36) (.leaf 27) (.leaf 44)) (.node (.leaf 43) (.leaf 27) (.leaf 63)) (.node (.leaf 45) (.leaf 32) (.leaf 37))) (.node (.node (.leaf 48) (.leaf 23) (.leaf 34)) (.node (.leaf 48) (.leaf 16) (.leaf 46)) (.node (.leaf 70) (.leaf 14) (.leaf 54)))))
        (.node
          (.node (.node (.node (.leaf 61) (.leaf 41) (.leaf 43)) (.node (.leaf 30) (.leaf 52) (.leaf 51)) (.node (.leaf 63) (.leaf 16) (.leaf 51))) (.node (.node (.leaf 35) (.leaf 43) (.leaf 41)) (.node (.leaf 62) (.leaf 36) (.leaf 39)) (.node (.leaf 50) (.leaf 25) (.leaf 37))) (.node (.node (.leaf 63) (.leaf 61) (.leaf 31)) (.node (.leaf 30) (.leaf 25) (.leaf 49)) (.node (.leaf 50) (.leaf 25) (.leaf 61))))
          (.node (.node (.node (.leaf 45) (.leaf 35) (.leaf 37)) (.node (.leaf 27) (.leaf 62) (.leaf 33)) (.node (.leaf 52) (.leaf 27) (.leaf 70))) (.node (.node (.leaf 35) (.leaf 25) (.leaf 18)) (.node (.leaf 61) (.leaf 18) (.leaf 51)) (.node (.leaf 52) (.leaf 21) (.leaf 45))) (.node (.node (.leaf 56) (.leaf 34) (.leaf 36)) (.node (.leaf 34) (.leaf 22) (.leaf 66)) (.node (.leaf 50) (.leaf 21) (.leaf 70))))
          (.node (.node (.node (.leaf 68) (.leaf 58) (.leaf 27)) (.node (.leaf 30) (.leaf 28) (.leaf 38)) (.node (.leaf 67) (.leaf 14) (.leaf 57))) (.node (.node (.leaf 29) (.leaf 23) (.leaf 37)) (.node (.leaf 32) (.leaf 31) (.leaf 47)) (.node (.leaf 61) (.leaf 23) (.leaf 52))) (.node (.node (.leaf 50) (.leaf 41) (.leaf 27)) (.node (.leaf 34) (.leaf 18) (.leaf 64)) (.node (.leaf 68) (.leaf 19) (.leaf 61))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 34) (.leaf 43) (.leaf 61)) (.node (.leaf 33) (.leaf 26) (.leaf 36)) (.node (.leaf 52) (.leaf 16) (.leaf 52))) (.node (.node (.leaf 52) (.leaf 20) (.leaf 23)) (.node (.leaf 45) (.leaf 20) (.leaf 52)) (.node (.leaf 61) (.leaf 16) (.leaf 52))) (.node (.node (.leaf 56) (.leaf 32) (.leaf 49)) (.node (.leaf 42) (.leaf 24) (.leaf 59)) (.node (.leaf 52) (.leaf 27) (.leaf 48))))
          (.node (.node (.node (.leaf 49) (.leaf 44) (.leaf 52)) (.node (.leaf 32) (.leaf 31) (.leaf 68)) (.node (.leaf 63) (.leaf 34) (.leaf 63))) (.node (.node (.leaf 32) (.leaf 43) (.leaf 34)) (.node (.leaf 32) (.leaf 41) (.leaf 54)) (.node (.leaf 34) (.leaf 33) (.leaf 40))) (.node (.node (.leaf 61) (.leaf 49) (.leaf 50)) (.node (.leaf 27) (.leaf 43) (.leaf 68)) (.node (.leaf 58) (.leaf 22) (.leaf 80))))
          (.node (.node (.node (.leaf 41) (.leaf 45) (.leaf 31)) (.node (.leaf 36) (.leaf 46) (.leaf 49)) (.node (.leaf 63) (.leaf 17) (.leaf 62))) (.node (.node (.leaf 40) (.leaf 41) (.leaf 45)) (.node (.leaf 28) (.leaf 20) (.leaf 59)) (.node (.leaf 61) (.leaf 19) (.leaf 39))) (.node (.node (.leaf 43) (.leaf 34) (.leaf 41)) (.node (.leaf 59) (.leaf 31) (.leaf 60)) (.node (.leaf 51) (.leaf 32) (.leaf 76)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 40) (.leaf 55)) (.node (.leaf 48) (.leaf 39) (.leaf 52)) (.node (.leaf 77) (.leaf 41) (.leaf 56))) (.node (.node (.leaf 39) (.leaf 34) (.leaf 25)) (.node (.leaf 49) (.leaf 29) (.leaf 56)) (.node (.leaf 38) (.leaf 37) (.leaf 36))) (.node (.node (.leaf 50) (.leaf 48) (.leaf 26)) (.node (.leaf 43) (.leaf 16) (.leaf 70)) (.node (.leaf 43) (.leaf 23) (.leaf 50))))
          (.node (.node (.node (.leaf 34) (.leaf 39) (.leaf 52)) (.node (.leaf 61) (.leaf 31) (.leaf 34)) (.node (.leaf 60) (.leaf 22) (.leaf 72))) (.node (.node (.leaf 41) (.leaf 44) (.leaf 25)) (.node (.leaf 41) (.leaf 25) (.leaf 61)) (.node (.leaf 49) (.leaf 20) (.leaf 70))) (.node (.node (.leaf 51) (.leaf 34) (.leaf 36)) (.node (.leaf 31) (.leaf 8) (.leaf 64)) (.node (.leaf 52) (.leaf 9) (.leaf 63))))
          (.node (.node (.node (.leaf 44) (.leaf 62) (.leaf 27)) (.node (.leaf 56) (.leaf 20) (.leaf 61)) (.node (.leaf 62) (.leaf 25) (.leaf 70))) (.node (.node (.leaf 40) (.leaf 25) (.leaf 27)) (.node (.leaf 41) (.leaf 14) (.leaf 55)) (.node (.leaf 47) (.leaf 26) (.leaf 45))) (.node (.node (.leaf 34) (.leaf 25) (.leaf 31)) (.node (.leaf 52) (.leaf 14) (.leaf 49)) (.node (.leaf 57) (.leaf 25) (.leaf 61)))))
        (.node
          (.node (.node (.node (.leaf 38) (.leaf 57) (.leaf 50)) (.node (.leaf 41) (.leaf 36) (.leaf 39)) (.node (.leaf 63) (.leaf 14) (.leaf 65))) (.node (.node (.leaf 34) (.leaf 34) (.leaf 28)) (.node (.leaf 45) (.leaf 54) (.leaf 47)) (.node (.leaf 48) (.leaf 27) (.leaf 41))) (.node (.node (.leaf 44) (.leaf 37) (.leaf 52)) (.node (.leaf 40) (.leaf 34) (.leaf 40)) (.node (.leaf 50) (.leaf 10) (.leaf 59))))
          (.node (.node (.node (.leaf 43) (.leaf 36) (.leaf 43)) (.node (.leaf 34) (.leaf 41) (.leaf 41)) (.node (.leaf 62) (.leaf 13) (.leaf 71))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 19)) (.node (.leaf 43) (.leaf 19) (.leaf 51)) (.node (.leaf 40) (.leaf 23) (.leaf 48))) (.node (.node (.leaf 54) (.leaf 26) (.leaf 52)) (.node (.leaf 37) (.leaf 20) (.leaf 79)) (.node (.leaf 51) (.leaf 14) (.leaf 70))))
          (.node (.node (.node (.leaf 55) (.leaf 41) (.leaf 41)) (.node (.leaf 35) (.leaf 26) (.leaf 42)) (.node (.leaf 60) (.leaf 11) (.leaf 70))) (.node (.node (.leaf 46) (.leaf 36) (.leaf 29)) (.node (.leaf 35) (.leaf 34) (.leaf 54)) (.node (.leaf 48) (.leaf 18) (.leaf 52))) (.node (.node (.leaf 51) (.leaf 38) (.leaf 40)) (.node (.leaf 41) (.leaf 36) (.leaf 70)) (.node (.leaf 55) (.leaf 14) (.leaf 77))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 55) (.leaf 29) (.leaf 59)) (.node (.leaf 41) (.leaf 20) (.leaf 47)) (.node (.leaf 58) (.leaf 16) (.leaf 70))) (.node (.node (.leaf 54) (.leaf 16) (.leaf 26)) (.node (.leaf 40) (.leaf 19) (.leaf 40)) (.node (.leaf 38) (.leaf 22) (.leaf 43))) (.node (.node (.leaf 50) (.leaf 43) (.leaf 43)) (.node (.leaf 39) (.leaf 19) (.leaf 61)) (.node (.leaf 36) (.leaf 19) (.leaf 56))))
          (.node (.node (.node (.leaf 47) (.leaf 34) (.leaf 68)) (.node (.leaf 41) (.leaf 50) (.leaf 52)) (.node (.leaf 44) (.leaf 34) (.leaf 61))) (.node (.node (.leaf 43) (.leaf 43) (.leaf 25)) (.node (.leaf 35) (.leaf 34) (.leaf 37)) (.node (.leaf 34) (.leaf 43) (.leaf 44))) (.node (.node (.leaf 55) (.leaf 34) (.leaf 39)) (.node (.leaf 36) (.leaf 24) (.leaf 57)) (.node (.leaf 61) (.leaf 20) (.leaf 68))))
          (.node (.node (.node (.leaf 50) (.leaf 52) (.leaf 39)) (.node (.leaf 34) (.leaf 36) (.leaf 63)) (.node (.leaf 80) (.leaf 12) (.leaf 68))) (.node (.node (.leaf 30) (.leaf 34) (.leaf 48)) (.node (.leaf 34) (.leaf 23) (.leaf 80)) (.node (.leaf 52) (.leaf 15) (.leaf 61))) (.node (.node (.leaf 45) (.leaf 50) (.leaf 28)) (.node (.leaf 36) (.leaf 34) (.leaf 54)) (.node (.leaf 48) (.leaf 43) (.leaf 67)))))
        (.node
          (.node (.node (.node (.leaf 40) (.leaf 44) (.leaf 53)) (.node (.leaf 43) (.leaf 25) (.leaf 54)) (.node (.leaf 77) (.leaf 18) (.leaf 72))) (.node (.node (.leaf 33) (.leaf 24) (.leaf 32)) (.node (.leaf 62) (.leaf 45) (.leaf 50)) (.node (.leaf 45) (.leaf 26) (.leaf 36))) (.node (.node (.leaf 61) (.leaf 61) (.leaf 34)) (.node (.leaf 50) (.leaf 23) (.leaf 70)) (.node (.leaf 61) (.leaf 13) (.leaf 51))))
          (.node (.node (.node (.leaf 35) (.leaf 33) (.leaf 41)) (.node (.leaf 37) (.leaf 32) (.leaf 40)) (.node (.leaf 50) (.leaf 15) (.leaf 58))) (.node (.node (.leaf 35) (.leaf 44) (.leaf 25)) (.node (.leaf 49) (.leaf 18) (.leaf 50)) (.node (.leaf 70) (.leaf 34) (.leaf 52))) (.node (.node (.leaf 62) (.leaf 35) (.leaf 41)) (.node (.leaf 41) (.leaf 16) (.leaf 70)) (.node (.leaf 43) (.leaf 16) (.leaf 54))))
          (.node (.node (.node (.leaf 68) (.leaf 52) (.leaf 36)) (.node (.leaf 43) (.leaf 25) (.leaf 73)) (.node (.leaf 57) (.leaf 28) (.leaf 54))) (.node (.node (.leaf 45) (.leaf 15) (.leaf 33)) (.node (.leaf 41) (.leaf 16) (.leaf 66)) (.node (.leaf 50) (.leaf 25) (.leaf 36))) (.node (.node (.leaf 61) (.leaf 28) (.leaf 44)) (.node (.leaf 38) (.leaf 17) (.leaf 52)) (.node (.leaf 65) (.leaf 25) (.leaf 55)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 52) (.leaf 37)) (.node (.leaf 27) (.leaf 29) (.leaf 48)) (.node (.leaf 46) (.leaf 16) (.leaf 54))) (.node (.node (.leaf 47) (.leaf 19) (.leaf 34)) (.node (.leaf 58) (.leaf 28) (.leaf 61)) (.node (.leaf 61) (.leaf 9) (.leaf 36))) (.node (.node (.leaf 72) (.leaf 31) (.leaf 34)) (.node (.leaf 42) (.leaf 32) (.leaf 50)) (.node (.leaf 43) (.leaf 25) (.leaf 49))))
          (.node (.node (.node (.leaf 52) (.leaf 29) (.leaf 43)) (.node (.leaf 45) (.leaf 46) (.leaf 42)) (.node (.leaf 61) (.leaf 13) (.leaf 80))) (.node (.node (.leaf 36) (.leaf 32) (.leaf 43)) (.node (.leaf 32) (.leaf 16) (.leaf 61)) (.node (.leaf 50) (.leaf 44) (.leaf 45))) (.node (.node (.leaf 64) (.leaf 36) (.leaf 43)) (.node (.leaf 25) (.leaf 25) (.leaf 72)) (.node (.leaf 63) (.leaf 25) (.leaf 64))))
          (.node (.node (.node (.leaf 52) (.leaf 43) (.leaf 52)) (.node (.leaf 51) (.leaf 36) (.leaf 48)) (.node (.leaf 80) (.leaf 9) (.leaf 57))) (.node (.node (.leaf 44) (.leaf 40) (.leaf 21)) (.node (.leaf 43) (.leaf 29) (.leaf 61)) (.node (.leaf 62) (.leaf 25) (.leaf 37))) (.node (.node (.leaf 64) (.leaf 52) (.leaf 25)) (.node (.leaf 36) (.leaf 21) (.leaf 70)) (.node (.leaf 61) (.leaf 16) (.leaf 79)))))))
def tropV10_4 : TriTree :=
  .node
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 41) (.leaf 45)) (.node (.leaf 31) (.leaf 31) (.leaf 47)) (.node (.leaf 53) (.leaf 14) (.leaf 50))) (.node (.node (.leaf 35) (.leaf 25) (.leaf 23)) (.node (.leaf 41) (.leaf 21) (.leaf 52)) (.node (.leaf 45) (.leaf 25) (.leaf 35))) (.node (.node (.leaf 42) (.leaf 35) (.leaf 33)) (.node (.leaf 30) (.leaf 23) (.leaf 52)) (.node (.leaf 50) (.leaf 31) (.leaf 40))))
          (.node (.node (.node (.leaf 27) (.leaf 36) (.leaf 45)) (.node (.leaf 36) (.leaf 59) (.leaf 45)) (.node (.leaf 59) (.leaf 23) (.leaf 63))) (.node (.node (.leaf 26) (.leaf 20) (.leaf 39)) (.node (.leaf 48) (.leaf 52) (.leaf 40)) (.node (.leaf 52) (.leaf 35) (.leaf 46))) (.node (.node (.leaf 70) (.leaf 17) (.leaf 43)) (.node (.leaf 23) (.leaf 14) (.leaf 63)) (.node (.leaf 79) (.leaf 7) (.leaf 74))))
          (.node (.node (.node (.leaf 39) (.leaf 62) (.leaf 32)) (.node (.leaf 35) (.leaf 27) (.leaf 42)) (.node (.leaf 80) (.leaf 16) (.leaf 55))) (.node (.node (.leaf 43) (.leaf 33) (.leaf 47)) (.node (.leaf 32) (.leaf 16) (.leaf 75)) (.node (.leaf 52) (.leaf 19) (.leaf 48))) (.node (.node (.leaf 50) (.leaf 33) (.leaf 34)) (.node (.leaf 45) (.leaf 12) (.leaf 72)) (.node (.leaf 49) (.leaf 24) (.leaf 73)))))
        (.node
          (.node (.node (.node (.leaf 35) (.leaf 46) (.leaf 61)) (.node (.leaf 35) (.leaf 34) (.leaf 35)) (.node (.leaf 59) (.leaf 31) (.leaf 51))) (.node (.node (.leaf 52) (.leaf 50) (.leaf 25)) (.node (.leaf 52) (.leaf 22) (.leaf 42)) (.node (.leaf 40) (.leaf 13) (.leaf 52))) (.node (.node (.leaf 45) (.leaf 41) (.leaf 29)) (.node (.leaf 46) (.leaf 17) (.leaf 47)) (.node (.leaf 59) (.leaf 43) (.leaf 66))))
          (.node (.node (.node (.leaf 34) (.leaf 44) (.leaf 52)) (.node (.leaf 29) (.leaf 29) (.leaf 67)) (.node (.leaf 48) (.leaf 18) (.leaf 72))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 32)) (.node (.leaf 50) (.leaf 25) (.leaf 45)) (.node (.leaf 39) (.leaf 32) (.leaf 57))) (.node (.node (.leaf 68) (.leaf 29) (.leaf 37)) (.node (.leaf 29) (.leaf 22) (.leaf 70)) (.node (.leaf 49) (.leaf 28) (.leaf 68))))
          (.node (.node (.node (.leaf 52) (.leaf 61) (.leaf 40)) (.node (.leaf 52) (.leaf 29) (.leaf 46)) (.node (.leaf 61) (.leaf 22) (.leaf 49))) (.node (.node (.leaf 29) (.leaf 25) (.leaf 36)) (.node (.leaf 34) (.leaf 25) (.leaf 52)) (.node (.leaf 40) (.leaf 44) (.leaf 43))) (.node (.node (.leaf 52) (.leaf 19) (.leaf 27)) (.node (.leaf 49) (.leaf 18) (.leaf 70)) (.node (.leaf 70) (.leaf 30) (.leaf 61)))))
        (.node
          (.node (.node (.node (.leaf 63) (.leaf 36) (.leaf 55)) (.node (.leaf 32) (.leaf 54) (.leaf 52)) (.node (.leaf 72) (.leaf 18) (.leaf 61))) (.node (.node (.leaf 33) (.leaf 22) (.leaf 28)) (.node (.leaf 50) (.leaf 34) (.leaf 42)) (.node (.leaf 42) (.leaf 18) (.leaf 37))) (.node (.node (.leaf 58) (.leaf 48) (.leaf 36)) (.node (.leaf 34) (.leaf 25) (.leaf 59)) (.node (.leaf 36) (.leaf 25) (.leaf 70))))
          (.node (.node (.node (.leaf 54) (.leaf 32) (.leaf 26)) (.node (.leaf 40) (.leaf 43) (.leaf 52)) (.node (.leaf 54) (.leaf 25) (.leaf 80))) (.node (.node (.leaf 36) (.leaf 30) (.leaf 26)) (.node (.leaf 43) (.leaf 18) (.leaf 68)) (.node (.leaf 59) (.leaf 27) (.leaf 52))) (.node (.node (.leaf 51) (.leaf 34) (.leaf 35)) (.node (.leaf 31) (.leaf 27) (.leaf 65)) (.node (.leaf 48) (.leaf 21) (.leaf 70))))
          (.node (.node (.node (.leaf 56) (.leaf 43) (.leaf 33)) (.node (.leaf 39) (.leaf 25) (.leaf 61)) (.node (.leaf 80) (.leaf 11) (.leaf 66))) (.node (.node (.leaf 38) (.leaf 17) (.leaf 42)) (.node (.leaf 50) (.leaf 34) (.leaf 52)) (.node (.leaf 52) (.leaf 34) (.leaf 37))) (.node (.node (.leaf 43) (.leaf 27) (.leaf 27)) (.node (.leaf 34) (.leaf 15) (.leaf 80)) (.node (.leaf 59) (.leaf 34) (.leaf 66))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 52) (.leaf 42)) (.node (.leaf 41) (.leaf 36) (.leaf 36)) (.node (.leaf 55) (.leaf 18) (.leaf 61))) (.node (.node (.leaf 46) (.leaf 34) (.leaf 27)) (.node (.leaf 41) (.leaf 34) (.leaf 43)) (.node (.leaf 48) (.leaf 15) (.leaf 41))) (.node (.node (.leaf 37) (.leaf 34) (.leaf 52)) (.node (.leaf 50) (.leaf 16) (.leaf 54)) (.node (.leaf 42) (.leaf 23) (.leaf 40))))
          (.node (.node (.node (.leaf 41) (.leaf 36) (.leaf 54)) (.node (.leaf 40) (.leaf 37) (.leaf 45)) (.node (.leaf 52) (.leaf 41) (.leaf 65))) (.node (.node (.leaf 24) (.leaf 41) (.leaf 26)) (.node (.leaf 36) (.leaf 23) (.leaf 51)) (.node (.leaf 38) (.leaf 34) (.leaf 44))) (.node (.node (.leaf 57) (.leaf 19) (.leaf 59)) (.node (.leaf 23) (.leaf 30) (.leaf 58)) (.node (.leaf 48) (.leaf 16) (.leaf 75))))
          (.node (.node (.node (.leaf 38) (.leaf 45) (.leaf 41)) (.node (.leaf 34) (.leaf 21) (.leaf 59)) (.node (.leaf 62) (.leaf 34) (.leaf 61))) (.node (.node (.leaf 31) (.leaf 24) (.leaf 43)) (.node (.leaf 36) (.leaf 16) (.leaf 56)) (.node (.leaf 43) (.leaf 23) (.leaf 41))) (.node (.node (.leaf 50) (.leaf 36) (.leaf 40)) (.node (.leaf 43) (.leaf 18) (.leaf 57)) (.node (.leaf 54) (.leaf 18) (.leaf 73)))))
        (.node
          (.node (.node (.node (.leaf 55) (.leaf 44) (.leaf 52)) (.node (.leaf 41) (.leaf 32) (.leaf 49)) (.node (.leaf 72) (.leaf 14) (.leaf 53))) (.node (.node (.leaf 40) (.leaf 36) (.leaf 31)) (.node (.leaf 52) (.leaf 31) (.leaf 37)) (.node (.leaf 38) (.leaf 37) (.leaf 50))) (.node (.node (.leaf 51) (.leaf 45) (.leaf 32)) (.node (.leaf 46) (.leaf 15) (.leaf 68)) (.node (.leaf 47) (.leaf 27) (.leaf 48))))
          (.node (.node (.node (.leaf 47) (.leaf 32) (.leaf 41)) (.node (.leaf 46) (.leaf 43) (.leaf 45)) (.node (.leaf 61) (.leaf 25) (.leaf 79))) (.node (.node (.leaf 25) (.leaf 43) (.leaf 32)) (.node (.leaf 51) (.leaf 27) (.leaf 47)) (.node (.leaf 61) (.leaf 24) (.leaf 70))) (.node (.node (.leaf 55) (.leaf 28) (.leaf 35)) (.node (.leaf 34) (.leaf 23) (.leaf 63)) (.node (.leaf 61) (.leaf 3) (.leaf 61))))
          (.node (.node (.node (.leaf 46) (.leaf 52) (.leaf 25)) (.node (.leaf 54) (.leaf 23) (.leaf 48)) (.node (.leaf 62) (.leaf 23) (.leaf 49))) (.node (.node (.leaf 30) (.leaf 34) (.leaf 25)) (.node (.leaf 35) (.leaf 16) (.leaf 68)) (.node (.leaf 46) (.leaf 34) (.leaf 61))) (.node (.node (.leaf 34) (.leaf 30) (.leaf 44)) (.node (.leaf 41) (.leaf 16) (.leaf 58)) (.node (.leaf 62) (.leaf 37) (.leaf 56)))))
        (.node
          (.node (.node (.node (.leaf 42) (.leaf 44) (.leaf 45)) (.node (.leaf 43) (.leaf 50) (.leaf 43)) (.node (.leaf 61) (.leaf 11) (.leaf 59))) (.node (.node (.leaf 33) (.leaf 25) (.leaf 37)) (.node (.leaf 55) (.leaf 45) (.leaf 43)) (.node (.leaf 45) (.leaf 23) (.leaf 32))) (.node (.node (.leaf 61) (.leaf 45) (.leaf 36)) (.node (.leaf 50) (.leaf 25) (.leaf 50)) (.node (.leaf 61) (.leaf 23) (.leaf 53))))
          (.node (.node (.node (.leaf 36) (.leaf 47) (.leaf 41)) (.node (.leaf 30) (.leaf 36) (.leaf 35)) (.node (.leaf 62) (.leaf 16) (.leaf 80))) (.node (.node (.leaf 43) (.leaf 30) (.leaf 34)) (.node (.leaf 45) (.leaf 30) (.leaf 54)) (.node (.leaf 36) (.leaf 32) (.leaf 45))) (.node (.node (.leaf 48) (.leaf 32) (.leaf 41)) (.node (.leaf 30) (.leaf 25) (.leaf 73)) (.node (.leaf 59) (.leaf 16) (.leaf 70))))
          (.node (.node (.node (.leaf 77) (.leaf 43) (.leaf 36)) (.node (.leaf 33) (.leaf 25) (.leaf 39)) (.node (.leaf 58) (.leaf 8) (.leaf 70))) (.node (.node (.leaf 45) (.leaf 43) (.leaf 24)) (.node (.leaf 34) (.leaf 16) (.leaf 52)) (.node (.leaf 50) (.leaf 32) (.leaf 41))) (.node (.node (.leaf 61) (.leaf 33) (.leaf 26)) (.node (.leaf 32) (.leaf 43) (.leaf 62)) (.node (.leaf 49) (.leaf 10) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 35) (.leaf 53)) (.node (.leaf 34) (.leaf 21) (.leaf 61)) (.node (.leaf 45) (.leaf 30) (.leaf 50))) (.node (.node (.leaf 64) (.leaf 25) (.leaf 36)) (.node (.leaf 43) (.leaf 23) (.leaf 61)) (.node (.leaf 45) (.leaf 25) (.leaf 29))) (.node (.node (.leaf 43) (.leaf 29) (.leaf 32)) (.node (.leaf 36) (.leaf 25) (.leaf 43)) (.node (.leaf 45) (.leaf 25) (.leaf 47))))
          (.node (.node (.node (.leaf 52) (.leaf 32) (.leaf 63)) (.node (.leaf 45) (.leaf 46) (.leaf 54)) (.node (.leaf 40) (.leaf 27) (.leaf 66))) (.node (.node (.leaf 33) (.leaf 28) (.leaf 27)) (.node (.leaf 32) (.leaf 33) (.leaf 39)) (.node (.leaf 36) (.leaf 44) (.leaf 49))) (.node (.node (.leaf 63) (.leaf 21) (.leaf 43)) (.node (.leaf 43) (.leaf 23) (.leaf 73)) (.node (.leaf 48) (.leaf 5) (.leaf 80))))
          (.node (.node (.node (.leaf 52) (.leaf 54) (.leaf 55)) (.node (.leaf 47) (.leaf 40) (.leaf 52)) (.node (.leaf 70) (.leaf 25) (.leaf 65))) (.node (.node (.leaf 38) (.leaf 19) (.leaf 26)) (.node (.leaf 35) (.leaf 25) (.leaf 63)) (.node (.leaf 44) (.leaf 21) (.leaf 41))) (.node (.node (.leaf 43) (.leaf 52) (.leaf 39)) (.node (.leaf 36) (.leaf 18) (.leaf 54)) (.node (.leaf 54) (.leaf 23) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 48) (.leaf 61)) (.node (.leaf 34) (.leaf 32) (.leaf 70)) (.node (.leaf 65) (.leaf 17) (.leaf 61))) (.node (.node (.leaf 33) (.leaf 27) (.leaf 34)) (.node (.leaf 62) (.leaf 52) (.leaf 45)) (.node (.leaf 39) (.leaf 23) (.leaf 37))) (.node (.node (.leaf 63) (.leaf 57) (.leaf 25)) (.node (.leaf 52) (.leaf 16) (.leaf 50)) (.node (.leaf 42) (.leaf 16) (.leaf 65))))
          (.node (.node (.node (.leaf 33) (.leaf 33) (.leaf 36)) (.node (.leaf 44) (.leaf 49) (.leaf 50)) (.node (.leaf 57) (.leaf 27) (.leaf 55))) (.node (.node (.leaf 58) (.leaf 44) (.leaf 43)) (.node (.leaf 62) (.leaf 32) (.leaf 49)) (.node (.leaf 48) (.leaf 32) (.leaf 47))) (.node (.node (.leaf 61) (.leaf 22) (.leaf 43)) (.node (.leaf 31) (.leaf 11) (.leaf 68)) (.node (.leaf 40) (.leaf 7) (.leaf 70))))
          (.node (.node (.node (.leaf 43) (.leaf 44) (.leaf 43)) (.node (.leaf 35) (.leaf 43) (.leaf 61)) (.node (.leaf 52) (.leaf 25) (.leaf 54))) (.node (.node (.leaf 43) (.leaf 32) (.leaf 24)) (.node (.leaf 43) (.leaf 40) (.leaf 64)) (.node (.leaf 59) (.leaf 43) (.leaf 43))) (.node (.node (.leaf 50) (.leaf 25) (.leaf 45)) (.node (.leaf 43) (.leaf 32) (.leaf 52)) (.node (.leaf 79) (.leaf 24) (.leaf 61)))))
        (.node
          (.node (.node (.node (.leaf 59) (.leaf 43) (.leaf 42)) (.node (.leaf 26) (.leaf 31) (.leaf 36)) (.node (.leaf 61) (.leaf 32) (.leaf 47))) (.node (.node (.leaf 52) (.leaf 20) (.leaf 29)) (.node (.leaf 55) (.leaf 39) (.leaf 46)) (.node (.leaf 61) (.leaf 14) (.leaf 35))) (.node (.node (.leaf 79) (.leaf 34) (.leaf 31)) (.node (.leaf 36) (.leaf 46) (.leaf 51)) (.node (.leaf 52) (.leaf 16) (.leaf 61))))
          (.node (.node (.node (.leaf 40) (.leaf 29) (.leaf 28)) (.node (.leaf 43) (.leaf 54) (.leaf 57)) (.node (.leaf 62) (.leaf 39) (.leaf 80))) (.node (.node (.leaf 36) (.leaf 22) (.leaf 38)) (.node (.leaf 50) (.leaf 37) (.leaf 61)) (.node (.leaf 45) (.leaf 34) (.leaf 40))) (.node (.node (.leaf 49) (.leaf 27) (.leaf 29)) (.node (.leaf 32) (.leaf 25) (.leaf 70)) (.node (.leaf 52) (.leaf 18) (.leaf 80))))
          (.node (.node (.node (.leaf 47) (.leaf 41) (.leaf 41)) (.node (.leaf 52) (.leaf 29) (.leaf 45)) (.node (.leaf 64) (.leaf 4) (.leaf 62))) (.node (.node (.leaf 40) (.leaf 31) (.leaf 31)) (.node (.leaf 43) (.leaf 17) (.leaf 52)) (.node (.leaf 62) (.leaf 27) (.leaf 37))) (.node (.node (.leaf 59) (.leaf 41) (.leaf 38)) (.node (.leaf 32) (.leaf 27) (.leaf 57)) (.node (.leaf 70) (.leaf 9) (.leaf 80)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 38) (.leaf 36) (.leaf 46)) (.node (.leaf 52) (.leaf 20) (.leaf 52)) (.node (.leaf 52) (.leaf 18) (.leaf 61))) (.node (.node (.leaf 39) (.leaf 25) (.leaf 21)) (.node (.leaf 41) (.leaf 34) (.leaf 58)) (.node (.leaf 52) (.leaf 25) (.leaf 34))) (.node (.node (.leaf 49) (.leaf 41) (.leaf 43)) (.node (.leaf 36) (.leaf 34) (.leaf 52)) (.node (.leaf 50) (.leaf 34) (.leaf 50))))
          (.node (.node (.node (.leaf 34) (.leaf 34) (.leaf 52)) (.node (.leaf 29) (.leaf 45) (.leaf 52)) (.node (.leaf 56) (.leaf 34) (.leaf 62))) (.node (.node (.leaf 26) (.leaf 34) (.leaf 34)) (.node (.leaf 34) (.leaf 41) (.leaf 48)) (.node (.leaf 49) (.leaf 43) (.leaf 70))) (.node (.node (.leaf 64) (.leaf 34) (.leaf 68)) (.node (.leaf 31) (.leaf 15) (.leaf 61)) (.node (.leaf 61) (.leaf 17) (.leaf 79))))
          (.node (.node (.node (.leaf 43) (.leaf 62) (.leaf 52)) (.node (.leaf 33) (.leaf 24) (.leaf 40)) (.node (.leaf 78) (.leaf 6) (.leaf 53))) (.node (.node (.leaf 52) (.leaf 25) (.leaf 55)) (.node (.leaf 55) (.leaf 26) (.leaf 70)) (.node (.leaf 41) (.leaf 17) (.leaf 49))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 43)) (.node (.leaf 54) (.leaf 6) (.leaf 62)) (.node (.leaf 57) (.leaf 34) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 37) (.leaf 62) (.leaf 54)) (.node (.leaf 34) (.leaf 43) (.leaf 40)) (.node (.leaf 71) (.leaf 22) (.leaf 68))) (.node (.node (.leaf 43) (.leaf 20) (.leaf 29)) (.node (.leaf 41) (.leaf 22) (.leaf 48)) (.node (.leaf 41) (.leaf 16) (.leaf 41))) (.node (.node (.leaf 45) (.leaf 38) (.leaf 32)) (.node (.leaf 52) (.leaf 23) (.leaf 56)) (.node (.leaf 52) (.leaf 39) (.leaf 59))))
          (.node (.node (.node (.leaf 36) (.leaf 43) (.leaf 54)) (.node (.leaf 38) (.leaf 34) (.leaf 43)) (.node (.leaf 56) (.leaf 23) (.leaf 62))) (.node (.node (.leaf 41) (.leaf 41) (.leaf 49)) (.node (.leaf 43) (.leaf 43) (.leaf 50)) (.node (.leaf 38) (.leaf 34) (.leaf 63))) (.node (.node (.leaf 59) (.leaf 23) (.leaf 34)) (.node (.leaf 37) (.leaf 18) (.leaf 72)) (.node (.leaf 45) (.leaf 16) (.leaf 80))))
          (.node (.node (.node (.leaf 55) (.leaf 61) (.leaf 41)) (.node (.leaf 46) (.leaf 27) (.leaf 70)) (.node (.leaf 52) (.leaf 18) (.leaf 54))) (.node (.node (.leaf 27) (.leaf 43) (.leaf 43)) (.node (.leaf 34) (.leaf 8) (.leaf 63)) (.node (.leaf 44) (.leaf 43) (.leaf 32))) (.node (.node (.leaf 42) (.leaf 25) (.leaf 26)) (.node (.leaf 43) (.leaf 24) (.leaf 70)) (.node (.leaf 80) (.leaf 16) (.leaf 58)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 43) (.leaf 40)) (.node (.leaf 25) (.leaf 37) (.leaf 43)) (.node (.leaf 79) (.leaf 22) (.leaf 51))) (.node (.node (.leaf 36) (.leaf 25) (.leaf 31)) (.node (.leaf 57) (.leaf 32) (.leaf 44)) (.node (.leaf 38) (.leaf 19) (.leaf 43))) (.node (.node (.leaf 48) (.leaf 45) (.leaf 29)) (.node (.leaf 37) (.leaf 34) (.leaf 65)) (.node (.leaf 52) (.leaf 23) (.leaf 55))))
          (.node (.node (.node (.leaf 49) (.leaf 34) (.leaf 40)) (.node (.leaf 26) (.leaf 52) (.leaf 41)) (.node (.leaf 44) (.leaf 13) (.leaf 68))) (.node (.node (.leaf 43) (.leaf 23) (.leaf 23)) (.node (.leaf 50) (.leaf 18) (.leaf 59)) (.node (.leaf 61) (.leaf 22) (.leaf 41))) (.node (.node (.leaf 52) (.leaf 45) (.leaf 34)) (.node (.leaf 43) (.leaf 13) (.leaf 69)) (.node (.leaf 44) (.leaf 34) (.leaf 62))))
          (.node (.node (.node (.leaf 61) (.leaf 36) (.leaf 25)) (.node (.leaf 40) (.leaf 23) (.leaf 48)) (.node (.leaf 70) (.leaf 16) (.leaf 79))) (.node (.node (.leaf 31) (.leaf 25) (.leaf 34)) (.node (.leaf 43) (.leaf 25) (.leaf 67)) (.node (.leaf 55) (.leaf 30) (.leaf 48))) (.node (.node (.leaf 47) (.leaf 28) (.leaf 27)) (.node (.leaf 45) (.leaf 8) (.leaf 70)) (.node (.leaf 53) (.leaf 25) (.leaf 69))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 41) (.leaf 50)) (.node (.leaf 25) (.leaf 43) (.leaf 36)) (.node (.leaf 76) (.leaf 16) (.leaf 52))) (.node (.node (.leaf 61) (.leaf 25) (.leaf 18)) (.node (.leaf 55) (.leaf 25) (.leaf 50)) (.node (.leaf 45) (.leaf 11) (.leaf 33))) (.node (.node (.leaf 61) (.leaf 38) (.leaf 43)) (.node (.leaf 31) (.leaf 32) (.leaf 70)) (.node (.leaf 42) (.leaf 25) (.leaf 47))))
          (.node (.node (.node (.leaf 35) (.leaf 44) (.leaf 39)) (.node (.leaf 38) (.leaf 36) (.leaf 54)) (.node (.leaf 50) (.leaf 44) (.leaf 68))) (.node (.node (.leaf 32) (.leaf 28) (.leaf 34)) (.node (.leaf 31) (.leaf 27) (.leaf 54)) (.node (.leaf 47) (.leaf 32) (.leaf 52))) (.node (.node (.leaf 60) (.leaf 23) (.leaf 52)) (.node (.leaf 19) (.leaf 27) (.leaf 61)) (.node (.leaf 70) (.leaf 28) (.leaf 80))))
          (.node (.node (.node (.leaf 58) (.leaf 52) (.leaf 38)) (.node (.leaf 33) (.leaf 23) (.leaf 44)) (.node (.leaf 60) (.leaf 25) (.leaf 70))) (.node (.node (.leaf 27) (.leaf 29) (.leaf 52)) (.node (.leaf 34) (.leaf 19) (.leaf 61)) (.node (.leaf 50) (.leaf 11) (.leaf 50))) (.node (.node (.leaf 61) (.leaf 35) (.leaf 31)) (.node (.leaf 43) (.leaf 25) (.leaf 68)) (.node (.leaf 59) (.leaf 25) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 52) (.leaf 51)) (.node (.leaf 43) (.leaf 35) (.leaf 61)) (.node (.leaf 80) (.leaf 25) (.leaf 54))) (.node (.node (.leaf 35) (.leaf 36) (.leaf 18)) (.node (.leaf 46) (.leaf 36) (.leaf 61)) (.node (.leaf 41) (.leaf 27) (.leaf 34))) (.node (.node (.leaf 59) (.leaf 41) (.leaf 36)) (.node (.leaf 42) (.leaf 21) (.leaf 72)) (.node (.leaf 45) (.leaf 25) (.leaf 45))))
          (.node (.node (.node (.leaf 52) (.leaf 35) (.leaf 50)) (.node (.leaf 45) (.leaf 34) (.leaf 52)) (.node (.leaf 61) (.leaf 36) (.leaf 80))) (.node (.node (.leaf 43) (.leaf 44) (.leaf 34)) (.node (.leaf 61) (.leaf 24) (.leaf 51)) (.node (.leaf 41) (.leaf 23) (.leaf 50))) (.node (.node (.leaf 49) (.leaf 25) (.leaf 38)) (.node (.leaf 27) (.leaf 16) (.leaf 58)) (.node (.leaf 48) (.leaf 16) (.leaf 63))))
          (.node (.node (.node (.leaf 47) (.leaf 60) (.leaf 36)) (.node (.leaf 62) (.leaf 23) (.leaf 52)) (.node (.leaf 62) (.leaf 18) (.leaf 57))) (.node (.node (.leaf 41) (.leaf 24) (.leaf 29)) (.node (.leaf 35) (.leaf 12) (.leaf 56)) (.node (.leaf 62) (.leaf 20) (.leaf 45))) (.node (.node (.leaf 45) (.leaf 35) (.leaf 44)) (.node (.leaf 32) (.leaf 10) (.leaf 54)) (.node (.leaf 61) (.leaf 23) (.leaf 54)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 43) (.leaf 45)) (.node (.leaf 33) (.leaf 39) (.leaf 50)) (.node (.leaf 61) (.leaf 8) (.leaf 52))) (.node (.node (.leaf 36) (.leaf 43) (.leaf 30)) (.node (.leaf 59) (.leaf 48) (.leaf 36)) (.node (.leaf 41) (.leaf 27) (.leaf 50))) (.node (.node (.leaf 48) (.leaf 43) (.leaf 48)) (.node (.leaf 52) (.leaf 43) (.leaf 54)) (.node (.leaf 40) (.leaf 23) (.leaf 61))))
          (.node (.node (.node (.leaf 43) (.leaf 34) (.leaf 31)) (.node (.leaf 38) (.leaf 46) (.leaf 43)) (.node (.leaf 62) (.leaf 12) (.leaf 70))) (.node (.node (.leaf 56) (.leaf 31) (.leaf 27)) (.node (.leaf 45) (.leaf 22) (.leaf 52)) (.node (.leaf 43) (.leaf 44) (.leaf 41))) (.node (.node (.leaf 54) (.leaf 22) (.leaf 33)) (.node (.leaf 34) (.leaf 11) (.leaf 80)) (.node (.leaf 45) (.leaf 3) (.leaf 60))))
          (.node (.node (.node (.leaf 63) (.leaf 44) (.leaf 43)) (.node (.leaf 33) (.leaf 20) (.leaf 45)) (.node (.leaf 61) (.leaf 30) (.leaf 80))) (.node (.node (.leaf 39) (.leaf 28) (.leaf 34)) (.node (.leaf 28) (.leaf 18) (.leaf 50)) (.node (.leaf 52) (.leaf 25) (.leaf 36))) (.node (.node (.leaf 42) (.leaf 41) (.leaf 27)) (.node (.leaf 25) (.leaf 22) (.leaf 57)) (.node (.leaf 61) (.leaf 18) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 57) (.leaf 24) (.leaf 61)) (.node (.leaf 58) (.leaf 27) (.leaf 40)) (.node (.leaf 63) (.leaf 16) (.leaf 49))) (.node (.node (.leaf 48) (.leaf 25) (.leaf 43)) (.node (.leaf 52) (.leaf 32) (.leaf 48)) (.node (.leaf 43) (.leaf 20) (.leaf 38))) (.node (.node (.leaf 40) (.leaf 34) (.leaf 35)) (.node (.leaf 41) (.leaf 25) (.leaf 50)) (.node (.leaf 42) (.leaf 34) (.leaf 61))))
          (.node (.node (.node (.leaf 39) (.leaf 34) (.leaf 52)) (.node (.leaf 43) (.leaf 54) (.leaf 65)) (.node (.leaf 44) (.leaf 25) (.leaf 64))) (.node (.node (.leaf 36) (.leaf 39) (.leaf 36)) (.node (.leaf 50) (.leaf 34) (.leaf 40)) (.node (.leaf 34) (.leaf 34) (.leaf 52))) (.node (.node (.leaf 79) (.leaf 34) (.leaf 45)) (.node (.leaf 29) (.leaf 11) (.leaf 63)) (.node (.leaf 52) (.leaf 18) (.leaf 80))))
          (.node (.node (.node (.leaf 42) (.leaf 39) (.leaf 43)) (.node (.leaf 52) (.leaf 34) (.leaf 46)) (.node (.leaf 70) (.leaf 25) (.leaf 54))) (.node (.node (.leaf 36) (.leaf 34) (.leaf 29)) (.node (.leaf 43) (.leaf 25) (.leaf 72)) (.node (.leaf 39) (.leaf 27) (.leaf 51))) (.node (.node (.leaf 52) (.leaf 41) (.leaf 32)) (.node (.leaf 34) (.leaf 34) (.leaf 55)) (.node (.leaf 54) (.leaf 34) (.leaf 70)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 52) (.leaf 73)) (.node (.leaf 34) (.leaf 34) (.leaf 48)) (.node (.leaf 62) (.leaf 14) (.leaf 61))) (.node (.node (.leaf 35) (.leaf 23) (.leaf 31)) (.node (.leaf 49) (.leaf 36) (.leaf 39)) (.node (.leaf 56) (.leaf 12) (.leaf 40))) (.node (.node (.leaf 52) (.leaf 62) (.leaf 32)) (.node (.leaf 43) (.leaf 14) (.leaf 51)) (.node (.leaf 50) (.leaf 13) (.leaf 45))))
          (.node (.node (.node (.leaf 36) (.leaf 35) (.leaf 31)) (.node (.leaf 40) (.leaf 27) (.leaf 52)) (.node (.leaf 44) (.leaf 22) (.leaf 70))) (.node (.node (.leaf 45) (.leaf 36) (.leaf 23)) (.node (.leaf 59) (.leaf 20) (.leaf 66)) (.node (.leaf 47) (.leaf 34) (.leaf 59))) (.node (.node (.leaf 70) (.leaf 34) (.leaf 67)) (.node (.leaf 34) (.leaf 20) (.leaf 72)) (.node (.leaf 45) (.leaf 14) (.leaf 72))))
          (.node (.node (.node (.leaf 56) (.leaf 50) (.leaf 33)) (.node (.leaf 39) (.leaf 39) (.leaf 57)) (.node (.leaf 62) (.leaf 36) (.leaf 62))) (.node (.node (.leaf 52) (.leaf 21) (.leaf 32)) (.node (.leaf 55) (.leaf 14) (.leaf 68)) (.node (.leaf 52) (.leaf 41) (.leaf 47))) (.node (.node (.leaf 50) (.leaf 43) (.leaf 44)) (.node (.leaf 34) (.leaf 20) (.leaf 49)) (.node (.leaf 59) (.leaf 16) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 44) (.leaf 38) (.leaf 50)) (.node (.leaf 26) (.leaf 43) (.leaf 37)) (.node (.leaf 52) (.leaf 21) (.leaf 51))) (.node (.node (.leaf 36) (.leaf 27) (.leaf 32)) (.node (.leaf 62) (.leaf 32) (.leaf 48)) (.node (.leaf 62) (.leaf 16) (.leaf 43))) (.node (.node (.leaf 61) (.leaf 30) (.leaf 27)) (.node (.leaf 43) (.leaf 43) (.leaf 61)) (.node (.leaf 44) (.leaf 34) (.leaf 53))))
          (.node (.node (.node (.leaf 33) (.leaf 26) (.leaf 39)) (.node (.leaf 52) (.leaf 51) (.leaf 45)) (.node (.leaf 58) (.leaf 14) (.leaf 80))) (.node (.node (.leaf 45) (.leaf 20) (.leaf 32)) (.node (.leaf 28) (.leaf 26) (.leaf 70)) (.node (.leaf 54) (.leaf 37) (.leaf 43))) (.node (.node (.leaf 57) (.leaf 30) (.leaf 38)) (.node (.leaf 34) (.leaf 34) (.leaf 80)) (.node (.leaf 46) (.leaf 18) (.leaf 70))))
          (.node (.node (.node (.leaf 54) (.leaf 44) (.leaf 31)) (.node (.leaf 43) (.leaf 27) (.leaf 52)) (.node (.leaf 72) (.leaf 7) (.leaf 61))) (.node (.node (.leaf 32) (.leaf 43) (.leaf 36)) (.node (.leaf 44) (.leaf 14) (.leaf 51)) (.node (.leaf 56) (.leaf 23) (.leaf 32))) (.node (.node (.leaf 52) (.leaf 32) (.leaf 27)) (.node (.leaf 34) (.leaf 15) (.leaf 66)) (.node (.leaf 55) (.leaf 16) (.leaf 79)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 54) (.leaf 43) (.leaf 52)) (.node (.leaf 41) (.leaf 20) (.leaf 45)) (.node (.leaf 54) (.leaf 23) (.leaf 50))) (.node (.node (.leaf 38) (.leaf 23) (.leaf 29)) (.node (.leaf 43) (.leaf 25) (.leaf 61)) (.node (.leaf 41) (.leaf 34) (.leaf 35))) (.node (.node (.leaf 45) (.leaf 45) (.leaf 35)) (.node (.leaf 34) (.leaf 30) (.leaf 61)) (.node (.leaf 52) (.leaf 25) (.leaf 43))))
          (.node (.node (.node (.leaf 30) (.leaf 32) (.leaf 43)) (.node (.leaf 30) (.leaf 30) (.leaf 46)) (.node (.leaf 48) (.leaf 30) (.leaf 63))) (.node (.node (.leaf 32) (.leaf 25) (.leaf 34)) (.node (.leaf 37) (.leaf 32) (.leaf 38)) (.node (.leaf 48) (.leaf 44) (.leaf 70))) (.node (.node (.leaf 80) (.leaf 25) (.leaf 43)) (.node (.leaf 23) (.leaf 14) (.leaf 63)) (.node (.leaf 57) (.leaf 16) (.leaf 71))))
          (.node (.node (.node (.leaf 45) (.leaf 52) (.leaf 41)) (.node (.leaf 36) (.leaf 26) (.leaf 44)) (.node (.leaf 71) (.leaf 13) (.leaf 61))) (.node (.node (.leaf 40) (.leaf 32) (.leaf 38)) (.node (.leaf 43) (.leaf 25) (.leaf 75)) (.node (.leaf 38) (.leaf 11) (.leaf 65))) (.node (.node (.leaf 52) (.leaf 34) (.leaf 38)) (.node (.leaf 49) (.leaf 12) (.leaf 61)) (.node (.leaf 59) (.leaf 32) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 62) (.leaf 50)) (.node (.leaf 43) (.leaf 32) (.leaf 41)) (.node (.leaf 60) (.leaf 32) (.leaf 59))) (.node (.node (.leaf 61) (.leaf 25) (.leaf 34)) (.node (.leaf 40) (.leaf 21) (.leaf 45)) (.node (.leaf 52) (.leaf 25) (.leaf 43))) (.node (.node (.leaf 40) (.leaf 42) (.leaf 44)) (.node (.leaf 46) (.leaf 11) (.leaf 51)) (.node (.leaf 61) (.leaf 28) (.leaf 53))))
          (.node (.node (.node (.leaf 36) (.leaf 44) (.leaf 37)) (.node (.leaf 30) (.leaf 36) (.leaf 54)) (.node (.leaf 49) (.leaf 13) (.leaf 70))) (.node (.node (.leaf 32) (.leaf 29) (.leaf 20)) (.node (.leaf 47) (.leaf 30) (.leaf 48)) (.node (.leaf 50) (.leaf 25) (.leaf 56))) (.node (.node (.leaf 53) (.leaf 18) (.leaf 45)) (.node (.leaf 30) (.leaf 14) (.leaf 79)) (.node (.leaf 52) (.leaf 25) (.leaf 63))))
          (.node (.node (.node (.leaf 76) (.leaf 62) (.leaf 43)) (.node (.leaf 61) (.leaf 23) (.leaf 70)) (.node (.leaf 55) (.leaf 21) (.leaf 54))) (.node (.node (.leaf 33) (.leaf 23) (.leaf 39)) (.node (.leaf 45) (.leaf 16) (.leaf 65)) (.node (.leaf 46) (.leaf 28) (.leaf 50))) (.node (.node (.leaf 42) (.leaf 28) (.leaf 27)) (.node (.leaf 50) (.leaf 23) (.leaf 49)) (.node (.leaf 66) (.leaf 25) (.leaf 58)))))
        (.node
          (.node (.node (.node (.leaf 46) (.leaf 31) (.leaf 50)) (.node (.leaf 32) (.leaf 61) (.leaf 61)) (.node (.leaf 61) (.leaf 23) (.leaf 56))) (.node (.node (.leaf 32) (.leaf 36) (.leaf 43)) (.node (.leaf 60) (.leaf 33) (.leaf 40)) (.node (.leaf 42) (.leaf 14) (.leaf 43))) (.node (.node (.leaf 70) (.leaf 41) (.leaf 38)) (.node (.leaf 36) (.leaf 20) (.leaf 59)) (.node (.leaf 41) (.leaf 16) (.leaf 61))))
          (.node (.node (.node (.leaf 52) (.leaf 50) (.leaf 43)) (.node (.leaf 27) (.leaf 56) (.leaf 32)) (.node (.leaf 61) (.leaf 16) (.leaf 68))) (.node (.node (.leaf 43) (.leaf 29) (.leaf 13)) (.node (.leaf 61) (.leaf 19) (.leaf 53)) (.node (.leaf 42) (.leaf 27) (.leaf 41))) (.node (.node (.leaf 59) (.leaf 52) (.leaf 35)) (.node (.leaf 43) (.leaf 27) (.leaf 73)) (.node (.leaf 45) (.leaf 18) (.leaf 57))))
          (.node (.node (.node (.leaf 64) (.leaf 43) (.leaf 32)) (.node (.leaf 35) (.leaf 41) (.leaf 45)) (.node (.leaf 79) (.leaf 10) (.leaf 59))) (.node (.node (.leaf 41) (.leaf 26) (.leaf 34)) (.node (.leaf 32) (.leaf 43) (.leaf 47)) (.node (.leaf 62) (.leaf 26) (.leaf 50))) (.node (.node (.leaf 45) (.leaf 32) (.leaf 25)) (.node (.leaf 52) (.leaf 17) (.leaf 70)) (.node (.leaf 61) (.leaf 17) (.leaf 62))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 31) (.leaf 52)) (.node (.leaf 43) (.leaf 22) (.leaf 50)) (.node (.leaf 63) (.leaf 15) (.leaf 53))) (.node (.node (.leaf 41) (.leaf 16) (.leaf 18)) (.node (.leaf 44) (.leaf 21) (.leaf 42)) (.node (.leaf 41) (.leaf 14) (.leaf 58))) (.node (.node (.leaf 48) (.leaf 30) (.leaf 61)) (.node (.leaf 46) (.leaf 25) (.leaf 52)) (.node (.leaf 46) (.leaf 28) (.leaf 44))))
          (.node (.node (.node (.leaf 36) (.leaf 34) (.leaf 61)) (.node (.leaf 41) (.leaf 35) (.leaf 54)) (.node (.leaf 70) (.leaf 39) (.leaf 54))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 35)) (.node (.leaf 45) (.leaf 26) (.leaf 45)) (.node (.leaf 52) (.leaf 37) (.leaf 41))) (.node (.node (.leaf 61) (.leaf 32) (.leaf 54)) (.node (.leaf 40) (.leaf 27) (.leaf 66)) (.node (.leaf 70) (.leaf 16) (.leaf 77))))
          (.node (.node (.node (.leaf 47) (.leaf 44) (.leaf 43)) (.node (.leaf 36) (.leaf 34) (.leaf 49)) (.node (.leaf 67) (.leaf 18) (.leaf 55))) (.node (.node (.leaf 27) (.leaf 25) (.leaf 42)) (.node (.leaf 31) (.leaf 27) (.leaf 63)) (.node (.leaf 52) (.leaf 18) (.leaf 43))) (.node (.node (.leaf 40) (.leaf 35) (.leaf 43)) (.node (.leaf 39) (.leaf 25) (.leaf 63)) (.node (.leaf 61) (.leaf 25) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 41) (.leaf 55)) (.node (.leaf 56) (.leaf 41) (.leaf 41)) (.node (.leaf 76) (.leaf 25) (.leaf 49))) (.node (.node (.leaf 45) (.leaf 34) (.leaf 27)) (.node (.leaf 54) (.leaf 23) (.leaf 48)) (.node (.leaf 38) (.leaf 25) (.leaf 34))) (.node (.node (.leaf 44) (.leaf 59) (.leaf 34)) (.node (.leaf 38) (.leaf 27) (.leaf 61)) (.node (.leaf 52) (.leaf 25) (.leaf 47))))
          (.node (.node (.node (.leaf 36) (.leaf 43) (.leaf 40)) (.node (.leaf 39) (.leaf 34) (.leaf 38)) (.node (.leaf 62) (.leaf 27) (.leaf 64))) (.node (.node (.leaf 41) (.leaf 44) (.leaf 34)) (.node (.leaf 42) (.leaf 20) (.leaf 63)) (.node (.leaf 51) (.leaf 18) (.leaf 57))) (.node (.node (.leaf 61) (.leaf 36) (.leaf 43)) (.node (.leaf 32) (.leaf 14) (.leaf 53)) (.node (.leaf 58) (.leaf 11) (.leaf 63))))
          (.node (.node (.node (.leaf 45) (.leaf 61) (.leaf 27)) (.node (.leaf 48) (.leaf 27) (.leaf 47)) (.node (.leaf 61) (.leaf 15) (.leaf 59))) (.node (.node (.leaf 38) (.leaf 34) (.leaf 23)) (.node (.leaf 43) (.leaf 22) (.leaf 52)) (.node (.leaf 43) (.leaf 34) (.leaf 50))) (.node (.node (.leaf 39) (.leaf 20) (.leaf 32)) (.node (.leaf 55) (.leaf 20) (.leaf 54)) (.node (.leaf 70) (.leaf 34) (.leaf 67)))))
        (.node
          (.node (.node (.node (.leaf 44) (.leaf 50) (.leaf 43)) (.node (.leaf 34) (.leaf 37) (.leaf 45)) (.node (.leaf 70) (.leaf 17) (.leaf 61))) (.node (.node (.leaf 34) (.leaf 39) (.leaf 34)) (.node (.leaf 50) (.leaf 43) (.leaf 39)) (.node (.leaf 59) (.leaf 18) (.leaf 43))) (.node (.node (.leaf 52) (.leaf 32) (.leaf 34)) (.node (.leaf 41) (.leaf 41) (.leaf 47)) (.node (.leaf 50) (.leaf 16) (.leaf 57))))
          (.node (.node (.node (.leaf 32) (.leaf 36) (.leaf 31)) (.node (.leaf 40) (.leaf 43) (.leaf 41)) (.node (.leaf 62) (.leaf 16) (.leaf 74))) (.node (.node (.leaf 43) (.leaf 36) (.leaf 17)) (.node (.leaf 52) (.leaf 21) (.leaf 61)) (.node (.leaf 45) (.leaf 23) (.leaf 57))) (.node (.node (.leaf 54) (.leaf 20) (.leaf 57)) (.node (.leaf 41) (.leaf 14) (.leaf 80)) (.node (.leaf 49) (.leaf 5) (.leaf 67))))
          (.node (.node (.node (.leaf 52) (.leaf 43) (.leaf 32)) (.node (.leaf 35) (.leaf 19) (.leaf 40)) (.node (.leaf 64) (.leaf 16) (.leaf 66))) (.node (.node (.leaf 56) (.leaf 25) (.leaf 41)) (.node (.leaf 36) (.leaf 26) (.leaf 54)) (.node (.leaf 47) (.leaf 23) (.leaf 55))) (.node (.node (.leaf 50) (.leaf 29) (.leaf 26)) (.node (.leaf 25) (.leaf 25) (.leaf 62)) (.node (.leaf 53) (.leaf 10) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 44) (.leaf 33) (.leaf 52)) (.node (.leaf 43) (.leaf 22) (.leaf 49)) (.node (.leaf 55) (.leaf 14) (.leaf 66))) (.node (.node (.leaf 47) (.leaf 23) (.leaf 22)) (.node (.leaf 41) (.leaf 34) (.leaf 45)) (.node (.leaf 43) (.leaf 14) (.leaf 34))) (.node (.node (.leaf 45) (.leaf 30) (.leaf 43)) (.node (.leaf 43) (.leaf 23) (.leaf 61)) (.node (.leaf 37) (.leaf 34) (.leaf 47))))
          (.node (.node (.node (.leaf 47) (.leaf 25) (.leaf 58)) (.node (.leaf 52) (.leaf 51) (.leaf 63)) (.node (.leaf 52) (.leaf 24) (.leaf 68))) (.node (.node (.leaf 34) (.leaf 32) (.leaf 27)) (.node (.leaf 28) (.leaf 25) (.leaf 50)) (.node (.leaf 34) (.leaf 44) (.leaf 46))) (.node (.node (.leaf 59) (.leaf 31) (.leaf 44)) (.node (.leaf 25) (.leaf 25) (.leaf 62)) (.node (.leaf 50) (.leaf 23) (.leaf 69))))
          (.node (.node (.node (.leaf 43) (.leaf 61) (.leaf 45)) (.node (.leaf 36) (.leaf 31) (.leaf 70)) (.node (.leaf 80) (.leaf 34) (.leaf 61))) (.node (.node (.leaf 43) (.leaf 25) (.leaf 34)) (.node (.leaf 41) (.leaf 9) (.leaf 79)) (.node (.leaf 43) (.leaf 13) (.leaf 61))) (.node (.node (.leaf 42) (.leaf 43) (.leaf 35)) (.node (.leaf 33) (.leaf 25) (.leaf 49)) (.node (.leaf 52) (.leaf 28) (.leaf 71)))))
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 46) (.leaf 55)) (.node (.leaf 45) (.leaf 28) (.leaf 49)) (.node (.leaf 60) (.leaf 17) (.leaf 70))) (.node (.node (.leaf 32) (.leaf 25) (.leaf 34)) (.node (.leaf 57) (.leaf 48) (.leaf 45)) (.node (.leaf 43) (.leaf 25) (.leaf 36))) (.node (.node (.leaf 46) (.leaf 52) (.leaf 34)) (.node (.leaf 43) (.leaf 9) (.leaf 68)) (.node (.leaf 52) (.leaf 16) (.leaf 50))))
          (.node (.node (.node (.leaf 32) (.leaf 32) (.leaf 45)) (.node (.leaf 32) (.leaf 32) (.leaf 41)) (.node (.leaf 43) (.leaf 14) (.leaf 70))) (.node (.node (.leaf 29) (.leaf 44) (.leaf 34)) (.node (.leaf 52) (.leaf 25) (.leaf 59)) (.node (.leaf 57) (.leaf 25) (.leaf 59))) (.node (.node (.leaf 55) (.leaf 22) (.leaf 43)) (.node (.leaf 43) (.leaf 25) (.leaf 62)) (.node (.leaf 40) (.leaf 12) (.leaf 51))))
          (.node (.node (.node (.leaf 54) (.leaf 44) (.leaf 25)) (.node (.leaf 38) (.leaf 28) (.leaf 63)) (.node (.leaf 59) (.leaf 43) (.leaf 61))) (.node (.node (.leaf 41) (.leaf 25) (.leaf 44)) (.node (.leaf 43) (.leaf 25) (.leaf 80)) (.node (.leaf 55) (.leaf 28) (.leaf 47))) (.node (.node (.leaf 52) (.leaf 30) (.leaf 52)) (.node (.leaf 36) (.leaf 25) (.leaf 54)) (.node (.leaf 79) (.leaf 32) (.leaf 59)))))
        (.node
          (.node (.node (.node (.leaf 48) (.leaf 59) (.leaf 33)) (.node (.leaf 32) (.leaf 29) (.leaf 42)) (.node (.leaf 53) (.leaf 25) (.leaf 52))) (.node (.node (.leaf 48) (.leaf 23) (.leaf 34)) (.node (.leaf 62) (.leaf 35) (.leaf 40)) (.node (.leaf 52) (.leaf 10) (.leaf 39))) (.node (.node (.leaf 57) (.leaf 41) (.leaf 36)) (.node (.leaf 36) (.leaf 26) (.leaf 51)) (.node (.leaf 39) (.leaf 16) (.leaf 53))))
          (.node (.node (.node (.leaf 43) (.leaf 27) (.leaf 32)) (.node (.leaf 40) (.leaf 52) (.leaf 43)) (.node (.leaf 48) (.leaf 25) (.leaf 75))) (.node (.node (.leaf 52) (.leaf 21) (.leaf 25)) (.node (.leaf 30) (.leaf 25) (.leaf 55)) (.node (.leaf 50) (.leaf 42) (.leaf 52))) (.node (.node (.leaf 59) (.leaf 35) (.leaf 34)) (.node (.leaf 34) (.leaf 19) (.leaf 68)) (.node (.leaf 70) (.leaf 16) (.leaf 70))))
          (.node (.node (.node (.leaf 66) (.leaf 44) (.leaf 43)) (.node (.leaf 61) (.leaf 31) (.leaf 41)) (.node (.leaf 79) (.leaf 16) (.leaf 70))) (.node (.node (.leaf 52) (.leaf 34) (.leaf 34)) (.node (.leaf 33) (.leaf 19) (.leaf 59)) (.node (.leaf 61) (.leaf 19) (.leaf 50))) (.node (.node (.leaf 61) (.leaf 58) (.leaf 26)) (.node (.leaf 36) (.leaf 27) (.leaf 79)) (.node (.leaf 61) (.leaf 12) (.leaf 80)))))))
def tropV10_5 : TriTree :=
  .node
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 47) (.leaf 31) (.leaf 45)) (.node (.leaf 32) (.leaf 40) (.leaf 48)) (.node (.leaf 46) (.leaf 16) (.leaf 50))) (.node (.node (.leaf 50) (.leaf 23) (.leaf 22)) (.node (.leaf 43) (.leaf 32) (.leaf 61)) (.node (.leaf 41) (.leaf 19) (.leaf 43))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 34)) (.node (.leaf 33) (.leaf 26) (.leaf 52)) (.node (.leaf 43) (.leaf 46) (.leaf 45))))
          (.node (.node (.node (.leaf 32) (.leaf 44) (.leaf 50)) (.node (.leaf 33) (.leaf 39) (.leaf 52)) (.node (.leaf 61) (.leaf 26) (.leaf 61))) (.node (.node (.leaf 22) (.leaf 32) (.leaf 45)) (.node (.leaf 42) (.leaf 50) (.leaf 43)) (.node (.leaf 35) (.leaf 43) (.leaf 51))) (.node (.node (.leaf 66) (.leaf 21) (.leaf 52)) (.node (.leaf 30) (.leaf 30) (.leaf 68)) (.node (.leaf 67) (.leaf 15) (.leaf 65))))
          (.node (.node (.node (.leaf 44) (.leaf 60) (.leaf 32)) (.node (.leaf 35) (.leaf 41) (.leaf 52)) (.node (.leaf 80) (.leaf 32) (.leaf 54))) (.node (.node (.leaf 41) (.leaf 44) (.leaf 50)) (.node (.leaf 28) (.leaf 20) (.leaf 73)) (.node (.leaf 58) (.leaf 31) (.leaf 59))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 34)) (.node (.leaf 52) (.leaf 18) (.leaf 70)) (.node (.leaf 54) (.leaf 22) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 49) (.leaf 61)) (.node (.leaf 43) (.leaf 40) (.leaf 50)) (.node (.leaf 70) (.leaf 41) (.leaf 53))) (.node (.node (.leaf 42) (.leaf 34) (.leaf 20)) (.node (.leaf 59) (.leaf 27) (.leaf 52)) (.node (.leaf 43) (.leaf 32) (.leaf 59))) (.node (.node (.leaf 44) (.leaf 38) (.leaf 24)) (.node (.leaf 59) (.leaf 18) (.leaf 54)) (.node (.leaf 54) (.leaf 25) (.leaf 61))))
          (.node (.node (.node (.leaf 34) (.leaf 40) (.leaf 61)) (.node (.leaf 41) (.leaf 34) (.leaf 54)) (.node (.leaf 59) (.leaf 18) (.leaf 70))) (.node (.node (.leaf 50) (.leaf 29) (.leaf 32)) (.node (.leaf 45) (.leaf 34) (.leaf 45)) (.node (.leaf 52) (.leaf 25) (.leaf 70))) (.node (.node (.leaf 61) (.leaf 18) (.leaf 52)) (.node (.leaf 40) (.leaf 9) (.leaf 80)) (.node (.leaf 43) (.leaf 25) (.leaf 72))))
          (.node (.node (.node (.leaf 63) (.leaf 62) (.leaf 34)) (.node (.leaf 41) (.leaf 20) (.leaf 50)) (.node (.leaf 59) (.leaf 27) (.leaf 54))) (.node (.node (.leaf 27) (.leaf 34) (.leaf 36)) (.node (.leaf 52) (.leaf 15) (.leaf 61)) (.node (.leaf 47) (.leaf 37) (.leaf 36))) (.node (.node (.leaf 45) (.leaf 26) (.leaf 26)) (.node (.leaf 45) (.leaf 10) (.leaf 57)) (.node (.leaf 68) (.leaf 25) (.leaf 61)))))
        (.node
          (.node (.node (.node (.leaf 70) (.leaf 37) (.leaf 55)) (.node (.leaf 41) (.leaf 46) (.leaf 43)) (.node (.leaf 59) (.leaf 14) (.leaf 55))) (.node (.node (.leaf 34) (.leaf 27) (.leaf 23)) (.node (.leaf 54) (.leaf 34) (.leaf 45)) (.node (.leaf 43) (.leaf 8) (.leaf 44))) (.node (.node (.leaf 70) (.leaf 57) (.leaf 50)) (.node (.leaf 41) (.leaf 34) (.leaf 52)) (.node (.leaf 38) (.leaf 18) (.leaf 79))))
          (.node (.node (.node (.leaf 43) (.leaf 34) (.leaf 35)) (.node (.leaf 27) (.leaf 46) (.leaf 50)) (.node (.leaf 48) (.leaf 15) (.leaf 78))) (.node (.node (.leaf 44) (.leaf 18) (.leaf 25)) (.node (.leaf 40) (.leaf 23) (.leaf 61)) (.node (.leaf 50) (.leaf 24) (.leaf 43))) (.node (.node (.leaf 61) (.leaf 36) (.leaf 43)) (.node (.leaf 34) (.leaf 18) (.leaf 70)) (.node (.leaf 56) (.leaf 34) (.leaf 63))))
          (.node (.node (.node (.leaf 63) (.leaf 41) (.leaf 49)) (.node (.leaf 43) (.leaf 17) (.leaf 41)) (.node (.leaf 75) (.leaf 14) (.leaf 79))) (.node (.node (.leaf 38) (.leaf 26) (.leaf 52)) (.node (.leaf 37) (.leaf 38) (.leaf 56)) (.node (.leaf 62) (.leaf 36) (.leaf 43))) (.node (.node (.leaf 52) (.leaf 34) (.leaf 41)) (.node (.leaf 48) (.leaf 23) (.leaf 80)) (.node (.leaf 58) (.leaf 34) (.leaf 76))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 43) (.leaf 44)) (.node (.leaf 41) (.leaf 25) (.leaf 36)) (.node (.leaf 52) (.leaf 23) (.leaf 61))) (.node (.node (.leaf 51) (.leaf 34) (.leaf 40)) (.node (.leaf 43) (.leaf 24) (.leaf 38)) (.node (.leaf 57) (.leaf 21) (.leaf 43))) (.node (.node (.leaf 45) (.leaf 27) (.leaf 40)) (.node (.leaf 41) (.leaf 20) (.leaf 49)) (.node (.leaf 36) (.leaf 18) (.leaf 53))))
          (.node (.node (.node (.leaf 38) (.leaf 37) (.leaf 48)) (.node (.leaf 38) (.leaf 33) (.leaf 38)) (.node (.leaf 70) (.leaf 44) (.leaf 70))) (.node (.node (.leaf 27) (.leaf 43) (.leaf 22)) (.node (.leaf 39) (.leaf 34) (.leaf 61)) (.node (.leaf 39) (.leaf 24) (.leaf 40))) (.node (.node (.leaf 64) (.leaf 34) (.leaf 65)) (.node (.leaf 23) (.leaf 43) (.leaf 64)) (.node (.leaf 50) (.leaf 14) (.leaf 80))))
          (.node (.node (.node (.leaf 36) (.leaf 50) (.leaf 31)) (.node (.leaf 34) (.leaf 34) (.leaf 54)) (.node (.leaf 62) (.leaf 24) (.leaf 61))) (.node (.node (.leaf 36) (.leaf 34) (.leaf 33)) (.node (.leaf 38) (.leaf 23) (.leaf 56)) (.node (.leaf 42) (.leaf 18) (.leaf 47))) (.node (.node (.leaf 50) (.leaf 35) (.leaf 25)) (.node (.leaf 34) (.leaf 13) (.leaf 53)) (.node (.leaf 42) (.leaf 23) (.leaf 66)))))
        (.node
          (.node (.node (.node (.leaf 54) (.leaf 38) (.leaf 47)) (.node (.leaf 43) (.leaf 45) (.leaf 51)) (.node (.leaf 70) (.leaf 34) (.leaf 61))) (.node (.node (.leaf 45) (.leaf 29) (.leaf 25)) (.node (.leaf 54) (.leaf 32) (.leaf 45)) (.node (.leaf 43) (.leaf 37) (.leaf 45))) (.node (.node (.leaf 49) (.leaf 44) (.leaf 34)) (.node (.leaf 43) (.leaf 20) (.leaf 61)) (.node (.leaf 44) (.leaf 25) (.leaf 56))))
          (.node (.node (.node (.leaf 48) (.leaf 44) (.leaf 38)) (.node (.leaf 56) (.leaf 45) (.leaf 50)) (.node (.leaf 52) (.leaf 25) (.leaf 80))) (.node (.node (.leaf 34) (.leaf 35) (.leaf 36)) (.node (.leaf 50) (.leaf 32) (.leaf 49)) (.node (.leaf 61) (.leaf 23) (.leaf 60))) (.node (.node (.leaf 53) (.leaf 43) (.leaf 41)) (.node (.leaf 34) (.leaf 12) (.leaf 70)) (.node (.leaf 43) (.leaf 8) (.leaf 58))))
          (.node (.node (.node (.leaf 52) (.leaf 61) (.leaf 34)) (.node (.leaf 47) (.leaf 30) (.leaf 59)) (.node (.leaf 62) (.leaf 16) (.leaf 54))) (.node (.node (.leaf 43) (.leaf 32) (.leaf 27)) (.node (.leaf 41) (.leaf 25) (.leaf 54)) (.node (.leaf 56) (.leaf 27) (.leaf 61))) (.node (.node (.leaf 36) (.leaf 28) (.leaf 44)) (.node (.leaf 43) (.leaf 25) (.leaf 62)) (.node (.leaf 56) (.leaf 28) (.leaf 50)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 46) (.leaf 52)) (.node (.leaf 34) (.leaf 44) (.leaf 47)) (.node (.leaf 70) (.leaf 11) (.leaf 56))) (.node (.node (.leaf 32) (.leaf 28) (.leaf 41)) (.node (.leaf 52) (.leaf 61) (.leaf 41)) (.node (.leaf 44) (.leaf 13) (.leaf 35))) (.node (.node (.leaf 50) (.leaf 52) (.leaf 37)) (.node (.leaf 43) (.leaf 28) (.leaf 48)) (.node (.leaf 52) (.leaf 28) (.leaf 50))))
          (.node (.node (.node (.leaf 35) (.leaf 40) (.leaf 43)) (.node (.leaf 43) (.leaf 33) (.leaf 34)) (.node (.leaf 61) (.leaf 25) (.leaf 79))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 34)) (.node (.leaf 42) (.leaf 32) (.leaf 53)) (.node (.leaf 43) (.leaf 29) (.leaf 44))) (.node (.node (.leaf 52) (.leaf 22) (.leaf 43)) (.node (.leaf 45) (.leaf 18) (.leaf 79)) (.node (.leaf 52) (.leaf 12) (.leaf 79))))
          (.node (.node (.node (.leaf 60) (.leaf 44) (.leaf 34)) (.node (.leaf 32) (.leaf 18) (.leaf 43)) (.node (.leaf 56) (.leaf 25) (.leaf 68))) (.node (.node (.leaf 43) (.leaf 36) (.leaf 21)) (.node (.leaf 29) (.leaf 23) (.leaf 68)) (.node (.leaf 54) (.leaf 21) (.leaf 47))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 36)) (.node (.leaf 34) (.leaf 36) (.leaf 61)) (.node (.leaf 54) (.leaf 9) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 49) (.leaf 50)) (.node (.leaf 28) (.leaf 27) (.leaf 61)) (.node (.leaf 49) (.leaf 21) (.leaf 59))) (.node (.node (.leaf 57) (.leaf 18) (.leaf 25)) (.node (.leaf 36) (.leaf 32) (.leaf 41)) (.node (.leaf 52) (.leaf 16) (.leaf 26))) (.node (.node (.leaf 40) (.leaf 41) (.leaf 45)) (.node (.leaf 31) (.leaf 19) (.leaf 50)) (.node (.leaf 44) (.leaf 33) (.leaf 50))))
          (.node (.node (.node (.leaf 38) (.leaf 43) (.leaf 61)) (.node (.leaf 41) (.leaf 52) (.leaf 52)) (.node (.leaf 45) (.leaf 23) (.leaf 80))) (.node (.node (.leaf 26) (.leaf 35) (.leaf 29)) (.node (.leaf 31) (.leaf 43) (.leaf 43)) (.node (.leaf 50) (.leaf 44) (.leaf 54))) (.node (.node (.leaf 79) (.leaf 32) (.leaf 45)) (.node (.leaf 36) (.leaf 24) (.leaf 63)) (.node (.leaf 59) (.leaf 16) (.leaf 79))))
          (.node (.node (.node (.leaf 66) (.leaf 48) (.leaf 50)) (.node (.leaf 48) (.leaf 46) (.leaf 70)) (.node (.leaf 80) (.leaf 18) (.leaf 58))) (.node (.node (.leaf 33) (.leaf 18) (.leaf 34)) (.node (.leaf 30) (.leaf 10) (.leaf 61)) (.node (.leaf 45) (.leaf 29) (.leaf 42))) (.node (.node (.leaf 41) (.leaf 59) (.leaf 41)) (.node (.leaf 33) (.leaf 16) (.leaf 61)) (.node (.leaf 49) (.leaf 25) (.leaf 73)))))
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 54) (.leaf 73)) (.node (.leaf 52) (.leaf 26) (.leaf 65)) (.node (.leaf 61) (.leaf 11) (.leaf 55))) (.node (.node (.leaf 50) (.leaf 39) (.leaf 27)) (.node (.leaf 59) (.leaf 34) (.leaf 43)) (.node (.leaf 43) (.leaf 24) (.leaf 43))) (.node (.node (.leaf 70) (.leaf 44) (.leaf 27)) (.node (.leaf 64) (.leaf 31) (.leaf 59)) (.node (.leaf 41) (.leaf 32) (.leaf 59))))
          (.node (.node (.node (.leaf 34) (.leaf 44) (.leaf 31)) (.node (.leaf 52) (.leaf 32) (.leaf 43)) (.node (.leaf 50) (.leaf 41) (.leaf 62))) (.node (.node (.leaf 43) (.leaf 38) (.leaf 31)) (.node (.leaf 61) (.leaf 36) (.leaf 53)) (.node (.leaf 59) (.leaf 37) (.leaf 50))) (.node (.node (.leaf 61) (.leaf 29) (.leaf 52)) (.node (.leaf 43) (.leaf 12) (.leaf 67)) (.node (.leaf 44) (.leaf 11) (.leaf 64))))
          (.node (.node (.node (.leaf 39) (.leaf 44) (.leaf 37)) (.node (.leaf 50) (.leaf 25) (.leaf 56)) (.node (.leaf 68) (.leaf 20) (.leaf 47))) (.node (.node (.leaf 31) (.leaf 25) (.leaf 30)) (.node (.leaf 52) (.leaf 25) (.leaf 63)) (.node (.leaf 62) (.leaf 31) (.leaf 52))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 40)) (.node (.leaf 36) (.leaf 25) (.leaf 54)) (.node (.leaf 70) (.leaf 19) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 49) (.leaf 52)) (.node (.leaf 22) (.leaf 36) (.leaf 50)) (.node (.leaf 48) (.leaf 25) (.leaf 46))) (.node (.node (.leaf 34) (.leaf 20) (.leaf 27)) (.node (.leaf 55) (.leaf 43) (.leaf 56)) (.node (.leaf 46) (.leaf 4) (.leaf 38))) (.node (.node (.leaf 67) (.leaf 36) (.leaf 43)) (.node (.leaf 34) (.leaf 37) (.leaf 54)) (.node (.leaf 43) (.leaf 18) (.leaf 61))))
          (.node (.node (.node (.leaf 35) (.leaf 24) (.leaf 35)) (.node (.leaf 41) (.leaf 45) (.leaf 43)) (.node (.leaf 62) (.leaf 25) (.leaf 80))) (.node (.node (.leaf 36) (.leaf 27) (.leaf 43)) (.node (.leaf 36) (.leaf 25) (.leaf 61)) (.node (.leaf 52) (.leaf 34) (.leaf 41))) (.node (.node (.leaf 54) (.leaf 23) (.leaf 29)) (.node (.leaf 31) (.leaf 34) (.leaf 68)) (.node (.leaf 70) (.leaf 9) (.leaf 80))))
          (.node (.node (.node (.leaf 53) (.leaf 43) (.leaf 34)) (.node (.leaf 42) (.leaf 22) (.leaf 41)) (.node (.leaf 61) (.leaf 9) (.leaf 59))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 33)) (.node (.leaf 31) (.leaf 27) (.leaf 52)) (.node (.leaf 62) (.leaf 18) (.leaf 36))) (.node (.node (.leaf 54) (.leaf 43) (.leaf 33)) (.node (.leaf 28) (.leaf 21) (.leaf 59)) (.node (.leaf 79) (.leaf 12) (.leaf 80)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 36) (.leaf 40)) (.node (.leaf 50) (.leaf 26) (.leaf 52)) (.node (.leaf 61) (.leaf 14) (.leaf 52))) (.node (.node (.leaf 43) (.leaf 16) (.leaf 27)) (.node (.leaf 38) (.leaf 34) (.leaf 63)) (.node (.leaf 43) (.leaf 34) (.leaf 41))) (.node (.node (.leaf 41) (.leaf 52) (.leaf 50)) (.node (.leaf 41) (.leaf 36) (.leaf 51)) (.node (.leaf 43) (.leaf 41) (.leaf 45))))
          (.node (.node (.node (.leaf 49) (.leaf 28) (.leaf 42)) (.node (.leaf 43) (.leaf 38) (.leaf 58)) (.node (.leaf 48) (.leaf 36) (.leaf 61))) (.node (.node (.leaf 26) (.leaf 34) (.leaf 52)) (.node (.leaf 34) (.leaf 43) (.leaf 45)) (.node (.leaf 37) (.leaf 44) (.leaf 57))) (.node (.node (.leaf 64) (.leaf 24) (.leaf 54)) (.node (.leaf 27) (.leaf 21) (.leaf 54)) (.node (.leaf 58) (.leaf 23) (.leaf 69))))
          (.node (.node (.node (.leaf 45) (.leaf 61) (.leaf 55)) (.node (.leaf 34) (.leaf 20) (.leaf 41)) (.node (.leaf 70) (.leaf 16) (.leaf 54))) (.node (.node (.leaf 43) (.leaf 19) (.leaf 48)) (.node (.leaf 39) (.leaf 20) (.leaf 77)) (.node (.leaf 47) (.leaf 18) (.leaf 52))) (.node (.node (.leaf 37) (.leaf 45) (.leaf 29)) (.node (.leaf 43) (.leaf 9) (.leaf 55)) (.node (.leaf 70) (.leaf 34) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 55) (.leaf 52)) (.node (.leaf 41) (.leaf 30) (.leaf 43)) (.node (.leaf 77) (.leaf 19) (.leaf 61))) (.node (.node (.leaf 50) (.leaf 34) (.leaf 40)) (.node (.leaf 43) (.leaf 22) (.leaf 41)) (.node (.leaf 52) (.leaf 18) (.leaf 45))) (.node (.node (.leaf 54) (.leaf 43) (.leaf 32)) (.node (.leaf 52) (.leaf 18) (.leaf 49)) (.node (.leaf 50) (.leaf 43) (.leaf 52))))
          (.node (.node (.node (.leaf 32) (.leaf 44) (.leaf 48)) (.node (.leaf 38) (.leaf 33) (.leaf 38)) (.node (.leaf 59) (.leaf 18) (.leaf 57))) (.node (.node (.leaf 43) (.leaf 43) (.leaf 32)) (.node (.leaf 52) (.leaf 30) (.leaf 47)) (.node (.leaf 47) (.leaf 27) (.leaf 66))) (.node (.node (.leaf 58) (.leaf 16) (.leaf 38)) (.node (.leaf 41) (.leaf 23) (.leaf 64)) (.node (.leaf 44) (.leaf 8) (.leaf 79))))
          (.node (.node (.node (.leaf 52) (.leaf 44) (.leaf 36)) (.node (.leaf 51) (.leaf 25) (.leaf 57)) (.node (.leaf 61) (.leaf 15) (.leaf 49))) (.node (.node (.leaf 32) (.leaf 28) (.leaf 36)) (.node (.leaf 36) (.leaf 11) (.leaf 63)) (.node (.leaf 45) (.leaf 30) (.leaf 30))) (.node (.node (.leaf 34) (.leaf 32) (.leaf 27)) (.node (.leaf 54) (.leaf 23) (.leaf 59)) (.node (.leaf 72) (.leaf 23) (.leaf 52)))))
        (.node
          (.node (.node (.node (.leaf 70) (.leaf 36) (.leaf 40)) (.node (.leaf 26) (.leaf 45) (.leaf 50)) (.node (.leaf 69) (.leaf 23) (.leaf 61))) (.node (.node (.leaf 29) (.leaf 27) (.leaf 34)) (.node (.leaf 62) (.leaf 32) (.leaf 52)) (.node (.leaf 44) (.leaf 18) (.leaf 34))) (.node (.node (.leaf 50) (.leaf 44) (.leaf 34)) (.node (.leaf 36) (.leaf 25) (.leaf 61)) (.node (.leaf 58) (.leaf 11) (.leaf 59))))
          (.node (.node (.node (.leaf 61) (.leaf 25) (.leaf 38)) (.node (.leaf 36) (.leaf 62) (.leaf 47)) (.node (.leaf 52) (.leaf 9) (.leaf 80))) (.node (.node (.leaf 33) (.leaf 15) (.leaf 24)) (.node (.leaf 50) (.leaf 16) (.leaf 57)) (.node (.leaf 61) (.leaf 26) (.leaf 43))) (.node (.node (.leaf 42) (.leaf 47) (.leaf 41)) (.node (.leaf 34) (.leaf 13) (.leaf 72)) (.node (.leaf 43) (.leaf 25) (.leaf 62))))
          (.node (.node (.node (.leaf 65) (.leaf 35) (.leaf 29)) (.node (.leaf 45) (.leaf 30) (.leaf 57)) (.node (.leaf 77) (.leaf 12) (.leaf 70))) (.node (.node (.leaf 43) (.leaf 32) (.leaf 43)) (.node (.leaf 31) (.leaf 27) (.leaf 56)) (.node (.leaf 52) (.leaf 43) (.leaf 54))) (.node (.node (.leaf 44) (.leaf 32) (.leaf 40)) (.node (.leaf 48) (.leaf 11) (.leaf 66)) (.node (.leaf 56) (.leaf 16) (.leaf 77))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 34) (.leaf 45)) (.node (.leaf 34) (.leaf 38) (.leaf 34)) (.node (.leaf 60) (.leaf 14) (.leaf 48))) (.node (.node (.leaf 61) (.leaf 16) (.leaf 31)) (.node (.leaf 50) (.leaf 23) (.leaf 44)) (.node (.leaf 44) (.leaf 10) (.leaf 28))) (.node (.node (.leaf 41) (.leaf 33) (.leaf 49)) (.node (.leaf 34) (.leaf 21) (.leaf 66)) (.node (.leaf 52) (.leaf 25) (.leaf 38))))
          (.node (.node (.node (.leaf 50) (.leaf 42) (.leaf 45)) (.node (.leaf 43) (.leaf 33) (.leaf 61)) (.node (.leaf 49) (.leaf 38) (.leaf 72))) (.node (.node (.leaf 29) (.leaf 29) (.leaf 34)) (.node (.leaf 31) (.leaf 20) (.leaf 43)) (.node (.leaf 47) (.leaf 27) (.leaf 59))) (.node (.node (.leaf 54) (.leaf 32) (.leaf 63)) (.node (.leaf 25) (.leaf 23) (.leaf 68)) (.node (.leaf 57) (.leaf 19) (.leaf 80))))
          (.node (.node (.node (.leaf 43) (.leaf 42) (.leaf 36)) (.node (.leaf 36) (.leaf 33) (.leaf 46)) (.node (.leaf 63) (.leaf 23) (.leaf 79))) (.node (.node (.leaf 27) (.leaf 20) (.leaf 43)) (.node (.leaf 43) (.leaf 29) (.leaf 75)) (.node (.leaf 43) (.leaf 17) (.leaf 45))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 34)) (.node (.leaf 45) (.leaf 12) (.leaf 61)) (.node (.leaf 50) (.leaf 18) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 38) (.leaf 59) (.leaf 50)) (.node (.leaf 52) (.leaf 43) (.leaf 61)) (.node (.leaf 80) (.leaf 19) (.leaf 53))) (.node (.node (.leaf 43) (.leaf 52) (.leaf 17)) (.node (.leaf 52) (.leaf 50) (.leaf 41)) (.node (.leaf 36) (.leaf 23) (.leaf 52))) (.node (.node (.leaf 52) (.leaf 47) (.leaf 34)) (.node (.leaf 43) (.leaf 29) (.leaf 70)) (.node (.leaf 40) (.leaf 24) (.leaf 46))))
          (.node (.node (.node (.leaf 34) (.leaf 43) (.leaf 45)) (.node (.leaf 43) (.leaf 46) (.leaf 40)) (.node (.leaf 46) (.leaf 33) (.leaf 70))) (.node (.node (.leaf 34) (.leaf 44) (.leaf 34)) (.node (.leaf 52) (.leaf 25) (.leaf 56)) (.node (.leaf 42) (.leaf 23) (.leaf 54))) (.node (.node (.leaf 54) (.leaf 32) (.leaf 29)) (.node (.leaf 27) (.leaf 8) (.leaf 70)) (.node (.leaf 57) (.leaf 5) (.leaf 55))))
          (.node (.node (.node (.leaf 44) (.leaf 62) (.leaf 35)) (.node (.leaf 57) (.leaf 32) (.leaf 59)) (.node (.leaf 55) (.leaf 17) (.leaf 70))) (.node (.node (.leaf 31) (.leaf 22) (.leaf 27)) (.node (.leaf 31) (.leaf 16) (.leaf 46)) (.node (.leaf 54) (.leaf 32) (.leaf 47))) (.node (.node (.leaf 44) (.leaf 31) (.leaf 43)) (.node (.leaf 32) (.leaf 11) (.leaf 61)) (.node (.leaf 57) (.leaf 31) (.leaf 50)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 54) (.leaf 42)) (.node (.leaf 26) (.leaf 40) (.leaf 47)) (.node (.leaf 52) (.leaf 22) (.leaf 50))) (.node (.node (.leaf 50) (.leaf 41) (.leaf 45)) (.node (.leaf 47) (.leaf 38) (.leaf 38)) (.node (.leaf 48) (.leaf 32) (.leaf 37))) (.node (.node (.leaf 59) (.leaf 41) (.leaf 42)) (.node (.leaf 64) (.leaf 28) (.leaf 52)) (.node (.leaf 42) (.leaf 32) (.leaf 61))))
          (.node (.node (.node (.leaf 43) (.leaf 34) (.leaf 29)) (.node (.leaf 33) (.leaf 39) (.leaf 31)) (.node (.leaf 57) (.leaf 16) (.leaf 71))) (.node (.node (.leaf 54) (.leaf 25) (.leaf 25)) (.node (.leaf 41) (.leaf 37) (.leaf 53)) (.node (.leaf 52) (.leaf 34) (.leaf 43))) (.node (.node (.leaf 49) (.leaf 29) (.leaf 28)) (.node (.leaf 43) (.leaf 7) (.leaf 75)) (.node (.leaf 52) (.leaf 16) (.leaf 65))))
          (.node (.node (.node (.leaf 61) (.leaf 44) (.leaf 36)) (.node (.leaf 50) (.leaf 16) (.leaf 52)) (.node (.leaf 77) (.leaf 25) (.leaf 76))) (.node (.node (.leaf 45) (.leaf 27) (.leaf 28)) (.node (.leaf 32) (.leaf 18) (.leaf 53)) (.node (.leaf 62) (.leaf 27) (.leaf 39))) (.node (.node (.leaf 41) (.leaf 41) (.leaf 25)) (.node (.leaf 27) (.leaf 27) (.leaf 70)) (.node (.leaf 61) (.leaf 14) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 27) (.leaf 59)) (.node (.leaf 43) (.leaf 25) (.leaf 50)) (.node (.leaf 53) (.leaf 27) (.leaf 53))) (.node (.node (.leaf 59) (.leaf 18) (.leaf 36)) (.node (.leaf 55) (.leaf 34) (.leaf 59)) (.node (.leaf 47) (.leaf 17) (.leaf 39))) (.node (.node (.leaf 44) (.leaf 36) (.leaf 43)) (.node (.leaf 52) (.leaf 15) (.leaf 50)) (.node (.leaf 43) (.leaf 34) (.leaf 61))))
          (.node (.node (.node (.leaf 38) (.leaf 39) (.leaf 61)) (.node (.leaf 31) (.leaf 43) (.leaf 54)) (.node (.leaf 52) (.leaf 17) (.leaf 63))) (.node (.node (.leaf 38) (.leaf 41) (.leaf 33)) (.node (.leaf 34) (.leaf 41) (.leaf 45)) (.node (.leaf 29) (.leaf 37) (.leaf 54))) (.node (.node (.leaf 70) (.leaf 34) (.leaf 52)) (.node (.leaf 39) (.leaf 18) (.leaf 61)) (.node (.leaf 59) (.leaf 14) (.leaf 79))))
          (.node (.node (.node (.leaf 43) (.leaf 46) (.leaf 45)) (.node (.leaf 34) (.leaf 41) (.leaf 51)) (.node (.leaf 68) (.leaf 34) (.leaf 59))) (.node (.node (.leaf 25) (.leaf 34) (.leaf 35)) (.node (.leaf 34) (.leaf 16) (.leaf 59)) (.node (.leaf 44) (.leaf 16) (.leaf 50))) (.node (.node (.leaf 50) (.leaf 43) (.leaf 44)) (.node (.leaf 35) (.leaf 34) (.leaf 53)) (.node (.leaf 61) (.leaf 36) (.leaf 66)))))
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 53) (.leaf 68)) (.node (.leaf 36) (.leaf 27) (.leaf 59)) (.node (.leaf 63) (.leaf 20) (.leaf 63))) (.node (.node (.leaf 31) (.leaf 20) (.leaf 43)) (.node (.leaf 54) (.leaf 37) (.leaf 43)) (.node (.leaf 50) (.leaf 16) (.leaf 52))) (.node (.node (.leaf 70) (.leaf 62) (.leaf 25)) (.node (.leaf 43) (.leaf 18) (.leaf 53)) (.node (.leaf 43) (.leaf 19) (.leaf 48))))
          (.node (.node (.node (.leaf 29) (.leaf 26) (.leaf 34)) (.node (.leaf 41) (.leaf 34) (.leaf 59)) (.node (.leaf 46) (.leaf 22) (.leaf 57))) (.node (.node (.leaf 41) (.leaf 37) (.leaf 25)) (.node (.leaf 52) (.leaf 23) (.leaf 61)) (.node (.leaf 52) (.leaf 37) (.leaf 52))) (.node (.node (.leaf 79) (.leaf 24) (.leaf 54)) (.node (.leaf 38) (.leaf 14) (.leaf 70)) (.node (.leaf 52) (.leaf 1) (.leaf 59))))
          (.node (.node (.node (.leaf 61) (.leaf 42) (.leaf 49)) (.node (.leaf 43) (.leaf 43) (.leaf 70)) (.node (.leaf 61) (.leaf 25) (.leaf 50))) (.node (.node (.leaf 43) (.leaf 23) (.leaf 32)) (.node (.leaf 54) (.leaf 34) (.leaf 72)) (.node (.leaf 62) (.leaf 43) (.leaf 42))) (.node (.node (.leaf 43) (.leaf 30) (.leaf 42)) (.node (.leaf 34) (.leaf 23) (.leaf 54)) (.node (.leaf 59) (.leaf 14) (.leaf 68)))))
        (.node
          (.node (.node (.node (.leaf 46) (.leaf 43) (.leaf 41)) (.node (.leaf 23) (.leaf 30) (.leaf 36)) (.node (.leaf 59) (.leaf 20) (.leaf 44))) (.node (.node (.leaf 37) (.leaf 25) (.leaf 25)) (.node (.leaf 62) (.leaf 45) (.leaf 43)) (.node (.leaf 62) (.leaf 10) (.leaf 29))) (.node (.node (.leaf 58) (.leaf 43) (.leaf 27)) (.node (.leaf 45) (.leaf 30) (.leaf 54)) (.node (.leaf 45) (.leaf 23) (.leaf 49))))
          (.node (.node (.node (.leaf 34) (.leaf 26) (.leaf 41)) (.node (.leaf 43) (.leaf 61) (.leaf 44)) (.node (.leaf 62) (.leaf 34) (.leaf 77))) (.node (.node (.leaf 50) (.leaf 21) (.leaf 25)) (.node (.leaf 37) (.leaf 34) (.leaf 79)) (.node (.leaf 43) (.leaf 31) (.leaf 38))) (.node (.node (.leaf 64) (.leaf 32) (.leaf 39)) (.node (.leaf 34) (.leaf 27) (.leaf 78)) (.node (.leaf 52) (.leaf 16) (.leaf 68))))
          (.node (.node (.node (.leaf 52) (.leaf 44) (.leaf 34)) (.node (.leaf 50) (.leaf 32) (.leaf 43)) (.node (.leaf 62) (.leaf 8) (.leaf 58))) (.node (.node (.leaf 32) (.leaf 44) (.leaf 34)) (.node (.leaf 43) (.leaf 15) (.leaf 55)) (.node (.leaf 62) (.leaf 10) (.leaf 34))) (.node (.node (.leaf 50) (.leaf 28) (.leaf 26)) (.node (.leaf 36) (.leaf 14) (.leaf 79)) (.node (.leaf 59) (.leaf 16) (.leaf 70)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 59) (.leaf 36) (.leaf 44)) (.node (.leaf 43) (.leaf 27) (.leaf 42)) (.node (.leaf 48) (.leaf 12) (.leaf 47))) (.node (.node (.leaf 47) (.leaf 30) (.leaf 26)) (.node (.leaf 45) (.leaf 27) (.leaf 52)) (.node (.leaf 43) (.leaf 25) (.leaf 30))) (.node (.node (.leaf 44) (.leaf 41) (.leaf 44)) (.node (.leaf 35) (.leaf 43) (.leaf 61)) (.node (.leaf 59) (.leaf 28) (.leaf 52))))
          (.node (.node (.node (.leaf 29) (.leaf 31) (.leaf 38)) (.node (.leaf 32) (.leaf 35) (.leaf 53)) (.node (.leaf 54) (.leaf 43) (.leaf 63))) (.node (.node (.leaf 30) (.leaf 28) (.leaf 36)) (.node (.leaf 31) (.leaf 28) (.leaf 53)) (.node (.leaf 42) (.leaf 42) (.leaf 59))) (.node (.node (.leaf 67) (.leaf 23) (.leaf 37)) (.node (.leaf 25) (.leaf 25) (.leaf 70)) (.node (.leaf 70) (.leaf 25) (.leaf 67))))
          (.node (.node (.node (.leaf 52) (.leaf 61) (.leaf 43)) (.node (.leaf 29) (.leaf 27) (.leaf 40)) (.node (.leaf 72) (.leaf 25) (.leaf 65))) (.node (.node (.leaf 34) (.leaf 23) (.leaf 41)) (.node (.leaf 34) (.leaf 18) (.leaf 72)) (.node (.leaf 36) (.leaf 27) (.leaf 61))) (.node (.node (.leaf 58) (.leaf 52) (.leaf 43)) (.node (.leaf 61) (.leaf 9) (.leaf 61)) (.node (.leaf 50) (.leaf 21) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 37) (.leaf 58) (.leaf 55)) (.node (.leaf 30) (.leaf 26) (.leaf 47)) (.node (.leaf 70) (.leaf 21) (.leaf 57))) (.node (.node (.leaf 61) (.leaf 33) (.leaf 26)) (.node (.leaf 35) (.leaf 27) (.leaf 41)) (.node (.leaf 59) (.leaf 25) (.leaf 52))) (.node (.node (.leaf 41) (.leaf 52) (.leaf 32)) (.node (.leaf 52) (.leaf 16) (.leaf 61)) (.node (.leaf 59) (.leaf 23) (.leaf 50))))
          (.node (.node (.node (.leaf 50) (.leaf 44) (.leaf 45)) (.node (.leaf 43) (.leaf 36) (.leaf 61)) (.node (.leaf 49) (.leaf 17) (.leaf 67))) (.node (.node (.leaf 32) (.leaf 29) (.leaf 34)) (.node (.leaf 44) (.leaf 26) (.leaf 54)) (.node (.leaf 48) (.leaf 23) (.leaf 66))) (.node (.node (.leaf 53) (.leaf 19) (.leaf 50)) (.node (.leaf 45) (.leaf 16) (.leaf 80)) (.node (.leaf 45) (.leaf 7) (.leaf 61))))
          (.node (.node (.node (.leaf 60) (.leaf 62) (.leaf 45)) (.node (.leaf 61) (.leaf 24) (.leaf 60)) (.node (.leaf 55) (.leaf 27) (.leaf 61))) (.node (.node (.leaf 49) (.leaf 25) (.leaf 43)) (.node (.leaf 50) (.leaf 14) (.leaf 61)) (.node (.leaf 52) (.leaf 34) (.leaf 36))) (.node (.node (.leaf 52) (.leaf 22) (.leaf 26)) (.node (.leaf 45) (.leaf 23) (.leaf 54)) (.node (.leaf 80) (.leaf 18) (.leaf 55)))))
        (.node
          (.node (.node (.node (.leaf 49) (.leaf 35) (.leaf 50)) (.node (.leaf 29) (.leaf 39) (.leaf 61)) (.node (.leaf 58) (.leaf 22) (.leaf 45))) (.node (.node (.leaf 45) (.leaf 32) (.leaf 30)) (.node (.leaf 50) (.leaf 48) (.leaf 47)) (.node (.leaf 52) (.leaf 15) (.leaf 31))) (.node (.node (.leaf 57) (.leaf 43) (.leaf 33)) (.node (.leaf 43) (.leaf 32) (.leaf 54)) (.node (.leaf 47) (.leaf 15) (.leaf 79))))
          (.node (.node (.node (.leaf 40) (.leaf 43) (.leaf 40)) (.node (.leaf 26) (.leaf 48) (.leaf 36)) (.node (.leaf 47) (.leaf 17) (.leaf 69))) (.node (.node (.leaf 32) (.leaf 40) (.leaf 18)) (.node (.leaf 52) (.leaf 18) (.leaf 50)) (.node (.leaf 40) (.leaf 41) (.leaf 38))) (.node (.node (.leaf 50) (.leaf 36) (.leaf 30)) (.node (.leaf 36) (.leaf 32) (.leaf 73)) (.node (.leaf 52) (.leaf 22) (.leaf 70))))
          (.node (.node (.node (.leaf 74) (.leaf 41) (.leaf 32)) (.node (.leaf 43) (.leaf 27) (.leaf 49)) (.node (.leaf 73) (.leaf 23) (.leaf 59))) (.node (.node (.leaf 31) (.leaf 25) (.leaf 39)) (.node (.leaf 34) (.leaf 25) (.leaf 45)) (.node (.leaf 60) (.leaf 22) (.leaf 40))) (.node (.node (.leaf 40) (.leaf 38) (.leaf 25)) (.node (.leaf 34) (.leaf 20) (.leaf 68)) (.node (.leaf 61) (.leaf 30) (.leaf 70))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 34) (.leaf 68)) (.node (.leaf 34) (.leaf 27) (.leaf 45)) (.node (.leaf 61) (.leaf 20) (.leaf 50))) (.node (.node (.leaf 42) (.leaf 21) (.leaf 25)) (.node (.leaf 46) (.leaf 18) (.leaf 40)) (.node (.leaf 43) (.leaf 20) (.leaf 39))) (.node (.node (.leaf 57) (.leaf 24) (.leaf 61)) (.node (.leaf 46) (.leaf 27) (.leaf 59)) (.node (.leaf 47) (.leaf 25) (.leaf 52))))
          (.node (.node (.node (.leaf 34) (.leaf 34) (.leaf 41)) (.node (.leaf 32) (.leaf 35) (.leaf 48)) (.node (.leaf 55) (.leaf 29) (.leaf 51))) (.node (.node (.leaf 32) (.leaf 38) (.leaf 21)) (.node (.leaf 44) (.leaf 34) (.leaf 50)) (.node (.leaf 39) (.leaf 34) (.leaf 43))) (.node (.node (.leaf 56) (.leaf 34) (.leaf 52)) (.node (.leaf 25) (.leaf 34) (.leaf 73)) (.node (.leaf 60) (.leaf 27) (.leaf 79))))
          (.node (.node (.node (.leaf 44) (.leaf 38) (.leaf 36)) (.node (.leaf 50) (.leaf 34) (.leaf 54)) (.node (.leaf 62) (.leaf 10) (.leaf 59))) (.node (.node (.leaf 34) (.leaf 34) (.leaf 34)) (.node (.leaf 32) (.leaf 20) (.leaf 65)) (.node (.leaf 62) (.leaf 13) (.leaf 52))) (.node (.node (.leaf 41) (.leaf 41) (.leaf 30)) (.node (.leaf 52) (.leaf 15) (.leaf 58)) (.node (.leaf 61) (.leaf 15) (.leaf 76)))))
        (.node
          (.node (.node (.node (.leaf 55) (.leaf 43) (.leaf 52)) (.node (.leaf 54) (.leaf 52) (.leaf 42)) (.node (.leaf 70) (.leaf 34) (.leaf 53))) (.node (.node (.leaf 52) (.leaf 41) (.leaf 21)) (.node (.leaf 49) (.leaf 21) (.leaf 57)) (.node (.leaf 36) (.leaf 34) (.leaf 36))) (.node (.node (.leaf 47) (.leaf 52) (.leaf 43)) (.node (.leaf 44) (.leaf 16) (.leaf 55)) (.node (.leaf 44) (.leaf 16) (.leaf 54))))
          (.node (.node (.node (.leaf 37) (.leaf 44) (.leaf 43)) (.node (.leaf 43) (.leaf 36) (.leaf 43)) (.node (.leaf 62) (.leaf 24) (.leaf 70))) (.node (.node (.leaf 45) (.leaf 44) (.leaf 25)) (.node (.leaf 41) (.leaf 23) (.leaf 59)) (.node (.leaf 50) (.leaf 20) (.leaf 70))) (.node (.node (.leaf 61) (.leaf 25) (.leaf 31)) (.node (.leaf 40) (.leaf 8) (.leaf 62)) (.node (.leaf 44) (.leaf 9) (.leaf 70))))
          (.node (.node (.node (.leaf 50) (.leaf 52) (.leaf 22)) (.node (.leaf 59) (.leaf 19) (.leaf 50)) (.node (.leaf 61) (.leaf 23) (.leaf 51))) (.node (.node (.leaf 34) (.leaf 34) (.leaf 26)) (.node (.leaf 34) (.leaf 14) (.leaf 61)) (.node (.leaf 39) (.leaf 34) (.leaf 54))) (.node (.node (.leaf 43) (.leaf 26) (.leaf 26)) (.node (.leaf 39) (.leaf 14) (.leaf 47)) (.node (.leaf 68) (.leaf 36) (.leaf 62)))))
        (.node
          (.node (.node (.node (.leaf 38) (.leaf 51) (.leaf 38)) (.node (.leaf 36) (.leaf 32) (.leaf 52)) (.node (.leaf 57) (.leaf 18) (.leaf 59))) (.node (.node (.leaf 27) (.leaf 43) (.leaf 43)) (.node (.leaf 54) (.leaf 47) (.leaf 43)) (.node (.leaf 52) (.leaf 13) (.leaf 36))) (.node (.node (.leaf 59) (.leaf 38) (.leaf 34)) (.node (.leaf 43) (.leaf 43) (.leaf 45)) (.node (.leaf 43) (.leaf 16) (.leaf 52))))
          (.node (.node (.node (.leaf 47) (.leaf 31) (.leaf 34)) (.node (.leaf 25) (.leaf 36) (.leaf 45)) (.node (.leaf 62) (.leaf 18) (.leaf 65))) (.node (.node (.leaf 35) (.leaf 25) (.leaf 31)) (.node (.leaf 43) (.leaf 20) (.leaf 61)) (.node (.leaf 42) (.leaf 34) (.leaf 50))) (.node (.node (.leaf 61) (.leaf 22) (.leaf 39)) (.node (.leaf 46) (.leaf 16) (.leaf 80)) (.node (.leaf 56) (.leaf 9) (.leaf 79))))
          (.node (.node (.node (.leaf 61) (.leaf 37) (.leaf 38)) (.node (.leaf 28) (.leaf 26) (.leaf 41)) (.node (.leaf 63) (.leaf 8) (.leaf 80))) (.node (.node (.leaf 50) (.leaf 30) (.leaf 26)) (.node (.leaf 34) (.leaf 25) (.leaf 52)) (.node (.leaf 53) (.leaf 23) (.leaf 39))) (.node (.node (.leaf 43) (.leaf 34) (.leaf 34)) (.node (.leaf 34) (.leaf 27) (.leaf 59)) (.node (.leaf 49) (.leaf 9) (.leaf 78))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 46) (.leaf 35) (.leaf 52)) (.node (.leaf 41) (.leaf 26) (.leaf 50)) (.node (.leaf 57) (.leaf 13) (.leaf 61))) (.node (.node (.leaf 52) (.leaf 11) (.leaf 27)) (.node (.leaf 43) (.leaf 25) (.leaf 44)) (.node (.leaf 41) (.leaf 16) (.leaf 43))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 52)) (.node (.leaf 41) (.leaf 13) (.leaf 52)) (.node (.leaf 43) (.leaf 25) (.leaf 47))))
          (.node (.node (.node (.leaf 40) (.leaf 28) (.leaf 63)) (.node (.leaf 43) (.leaf 61) (.leaf 61)) (.node (.leaf 59) (.leaf 25) (.leaf 72))) (.node (.node (.leaf 43) (.leaf 44) (.leaf 23)) (.node (.leaf 36) (.leaf 28) (.leaf 45)) (.node (.leaf 31) (.leaf 44) (.leaf 52))) (.node (.node (.leaf 59) (.leaf 27) (.leaf 43)) (.node (.leaf 26) (.leaf 32) (.leaf 61)) (.node (.leaf 51) (.leaf 16) (.leaf 68))))
          (.node (.node (.node (.leaf 52) (.leaf 44) (.leaf 54)) (.node (.leaf 37) (.leaf 32) (.leaf 57)) (.node (.leaf 79) (.leaf 25) (.leaf 61))) (.node (.node (.leaf 37) (.leaf 25) (.leaf 34)) (.node (.leaf 43) (.leaf 11) (.leaf 69)) (.node (.leaf 45) (.leaf 13) (.leaf 52))) (.node (.node (.leaf 43) (.leaf 52) (.leaf 43)) (.node (.leaf 32) (.leaf 16) (.leaf 54)) (.node (.leaf 52) (.leaf 43) (.leaf 65)))))
        (.node
          (.node (.node (.node (.leaf 49) (.leaf 52) (.leaf 52)) (.node (.leaf 50) (.leaf 23) (.leaf 52)) (.node (.leaf 63) (.leaf 25) (.leaf 79))) (.node (.node (.leaf 30) (.leaf 30) (.leaf 38)) (.node (.leaf 62) (.leaf 42) (.leaf 52)) (.node (.leaf 45) (.leaf 32) (.leaf 41))) (.node (.node (.leaf 52) (.leaf 62) (.leaf 27)) (.node (.leaf 52) (.leaf 27) (.leaf 61)) (.node (.leaf 68) (.leaf 25) (.leaf 47))))
          (.node (.node (.node (.leaf 45) (.leaf 29) (.leaf 38)) (.node (.leaf 32) (.leaf 32) (.leaf 43)) (.node (.leaf 54) (.leaf 25) (.leaf 63))) (.node (.node (.leaf 35) (.leaf 42) (.leaf 36)) (.node (.leaf 50) (.leaf 21) (.leaf 52)) (.node (.leaf 57) (.leaf 28) (.leaf 47))) (.node (.node (.leaf 59) (.leaf 29) (.leaf 37)) (.node (.leaf 30) (.leaf 14) (.leaf 57)) (.node (.leaf 41) (.leaf 7) (.leaf 58))))
          (.node (.node (.node (.leaf 48) (.leaf 44) (.leaf 30)) (.node (.leaf 47) (.leaf 23) (.leaf 66)) (.node (.leaf 58) (.leaf 36) (.leaf 61))) (.node (.node (.leaf 34) (.leaf 18) (.leaf 34)) (.node (.leaf 37) (.leaf 19) (.leaf 79)) (.node (.leaf 52) (.leaf 23) (.leaf 40))) (.node (.node (.leaf 59) (.leaf 26) (.leaf 43)) (.node (.leaf 32) (.leaf 16) (.leaf 49)) (.node (.leaf 61) (.leaf 21) (.leaf 58)))))
        (.node
          (.node (.node (.node (.leaf 54) (.leaf 39) (.leaf 37)) (.node (.leaf 25) (.leaf 41) (.leaf 52)) (.node (.leaf 59) (.leaf 7) (.leaf 53))) (.node (.node (.leaf 42) (.leaf 24) (.leaf 24)) (.node (.leaf 62) (.leaf 43) (.leaf 47)) (.node (.leaf 62) (.leaf 16) (.leaf 43))) (.node (.node (.leaf 70) (.leaf 31) (.leaf 27)) (.node (.leaf 52) (.leaf 34) (.leaf 61)) (.node (.leaf 44) (.leaf 23) (.leaf 50))))
          (.node (.node (.node (.leaf 50) (.leaf 41) (.leaf 45)) (.node (.leaf 34) (.leaf 41) (.leaf 35)) (.node (.leaf 50) (.leaf 19) (.leaf 80))) (.node (.node (.leaf 38) (.leaf 27) (.leaf 34)) (.node (.leaf 36) (.leaf 31) (.leaf 59)) (.node (.leaf 61) (.leaf 44) (.leaf 59))) (.node (.node (.leaf 50) (.leaf 50) (.leaf 43)) (.node (.leaf 25) (.leaf 17) (.leaf 80)) (.node (.leaf 57) (.leaf 12) (.leaf 68))))
          (.node (.node (.node (.leaf 54) (.leaf 40) (.leaf 45)) (.node (.leaf 61) (.leaf 41) (.leaf 43)) (.node (.leaf 72) (.leaf 7) (.leaf 68))) (.node (.node (.leaf 59) (.leaf 44) (.leaf 25)) (.node (.leaf 43) (.leaf 32) (.leaf 75)) (.node (.leaf 62) (.leaf 18) (.leaf 34))) (.node (.node (.leaf 59) (.leaf 39) (.leaf 32)) (.node (.leaf 50) (.leaf 41) (.leaf 70)) (.node (.leaf 79) (.leaf 32) (.leaf 80)))))))
def tropV10_6 : TriTree :=
  .node
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 49) (.leaf 34) (.leaf 46)) (.node (.leaf 32) (.leaf 27) (.leaf 42)) (.node (.leaf 52) (.leaf 31) (.leaf 52))) (.node (.node (.leaf 43) (.leaf 32) (.leaf 25)) (.node (.leaf 52) (.leaf 25) (.leaf 46)) (.node (.leaf 36) (.leaf 22) (.leaf 34))) (.node (.node (.leaf 45) (.leaf 31) (.leaf 36)) (.node (.leaf 43) (.leaf 22) (.leaf 50)) (.node (.leaf 47) (.leaf 46) (.leaf 46))))
          (.node (.node (.node (.leaf 24) (.leaf 34) (.leaf 42)) (.node (.leaf 49) (.leaf 43) (.leaf 41)) (.node (.leaf 53) (.leaf 24) (.leaf 58))) (.node (.node (.leaf 32) (.leaf 26) (.leaf 39)) (.node (.leaf 52) (.leaf 37) (.leaf 38)) (.node (.leaf 50) (.leaf 33) (.leaf 54))) (.node (.node (.leaf 80) (.leaf 20) (.leaf 61)) (.node (.leaf 41) (.leaf 25) (.leaf 70)) (.node (.leaf 74) (.leaf 18) (.leaf 70))))
          (.node (.node (.node (.leaf 43) (.leaf 62) (.leaf 30)) (.node (.leaf 45) (.leaf 26) (.leaf 59)) (.node (.leaf 79) (.leaf 25) (.leaf 51))) (.node (.node (.leaf 36) (.leaf 32) (.leaf 43)) (.node (.leaf 40) (.leaf 16) (.leaf 80)) (.node (.leaf 43) (.leaf 25) (.leaf 52))) (.node (.node (.leaf 45) (.leaf 36) (.leaf 25)) (.node (.leaf 40) (.leaf 17) (.leaf 79)) (.node (.leaf 49) (.leaf 27) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 54) (.leaf 73)) (.node (.leaf 29) (.leaf 36) (.leaf 45)) (.node (.leaf 68) (.leaf 32) (.leaf 50))) (.node (.node (.leaf 40) (.leaf 34) (.leaf 27)) (.node (.leaf 39) (.leaf 24) (.leaf 43)) (.node (.leaf 43) (.leaf 25) (.leaf 54))) (.node (.node (.leaf 40) (.leaf 41) (.leaf 34)) (.node (.leaf 64) (.leaf 13) (.leaf 53)) (.node (.leaf 52) (.leaf 34) (.leaf 59))))
          (.node (.node (.node (.leaf 29) (.leaf 40) (.leaf 41)) (.node (.leaf 31) (.leaf 34) (.leaf 52)) (.node (.leaf 52) (.leaf 12) (.leaf 79))) (.node (.node (.leaf 40) (.leaf 34) (.leaf 32)) (.node (.leaf 40) (.leaf 36) (.leaf 46)) (.node (.leaf 52) (.leaf 18) (.leaf 68))) (.node (.node (.leaf 61) (.leaf 26) (.leaf 40)) (.node (.leaf 39) (.leaf 11) (.leaf 70)) (.node (.leaf 47) (.leaf 15) (.leaf 59))))
          (.node (.node (.node (.leaf 61) (.leaf 62) (.leaf 52)) (.node (.leaf 42) (.leaf 26) (.leaf 54)) (.node (.leaf 76) (.leaf 20) (.leaf 53))) (.node (.node (.leaf 29) (.leaf 36) (.leaf 29)) (.node (.leaf 39) (.leaf 21) (.leaf 48)) (.node (.leaf 44) (.leaf 41) (.leaf 37))) (.node (.node (.leaf 46) (.leaf 20) (.leaf 26)) (.node (.leaf 48) (.leaf 16) (.leaf 70)) (.node (.leaf 65) (.leaf 15) (.leaf 77)))))
        (.node
          (.node (.node (.node (.leaf 55) (.leaf 33) (.leaf 52)) (.node (.leaf 32) (.leaf 56) (.leaf 40)) (.node (.leaf 70) (.leaf 16) (.leaf 68))) (.node (.node (.leaf 39) (.leaf 22) (.leaf 26)) (.node (.leaf 51) (.leaf 26) (.leaf 52)) (.node (.leaf 41) (.leaf 16) (.leaf 43))) (.node (.node (.leaf 60) (.leaf 50) (.leaf 36)) (.node (.leaf 41) (.leaf 34) (.leaf 50)) (.node (.leaf 38) (.leaf 23) (.leaf 68))))
          (.node (.node (.node (.leaf 49) (.leaf 39) (.leaf 31)) (.node (.leaf 34) (.leaf 46) (.leaf 40)) (.node (.leaf 59) (.leaf 21) (.leaf 79))) (.node (.node (.leaf 43) (.leaf 26) (.leaf 32)) (.node (.leaf 41) (.leaf 18) (.leaf 61)) (.node (.leaf 50) (.leaf 21) (.leaf 47))) (.node (.node (.leaf 61) (.leaf 36) (.leaf 31)) (.node (.leaf 36) (.leaf 16) (.leaf 71)) (.node (.leaf 59) (.leaf 34) (.leaf 57))))
          (.node (.node (.node (.leaf 63) (.leaf 45) (.leaf 32)) (.node (.leaf 52) (.leaf 34) (.leaf 43)) (.node (.leaf 80) (.leaf 18) (.leaf 61))) (.node (.node (.leaf 36) (.leaf 20) (.leaf 55)) (.node (.leaf 41) (.leaf 43) (.leaf 63)) (.node (.leaf 61) (.leaf 25) (.leaf 37))) (.node (.node (.leaf 44) (.leaf 25) (.leaf 25)) (.node (.leaf 37) (.leaf 18) (.leaf 76)) (.node (.leaf 55) (.leaf 24) (.leaf 68))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 47) (.leaf 43)) (.node (.leaf 43) (.leaf 25) (.leaf 39)) (.node (.leaf 61) (.leaf 18) (.leaf 52))) (.node (.node (.leaf 50) (.leaf 23) (.leaf 25)) (.node (.leaf 54) (.leaf 24) (.leaf 44)) (.node (.leaf 50) (.leaf 18) (.leaf 32))) (.node (.node (.leaf 44) (.leaf 32) (.leaf 40)) (.node (.leaf 43) (.leaf 15) (.leaf 53)) (.node (.leaf 52) (.leaf 28) (.leaf 42))))
          (.node (.node (.node (.leaf 34) (.leaf 34) (.leaf 59)) (.node (.leaf 34) (.leaf 32) (.leaf 45)) (.node (.leaf 58) (.leaf 39) (.leaf 61))) (.node (.node (.leaf 36) (.leaf 30) (.leaf 29)) (.node (.leaf 43) (.leaf 29) (.leaf 61)) (.node (.leaf 38) (.leaf 34) (.leaf 37))) (.node (.node (.leaf 64) (.leaf 25) (.leaf 54)) (.node (.leaf 34) (.leaf 28) (.leaf 63)) (.node (.leaf 54) (.leaf 23) (.leaf 80))))
          (.node (.node (.node (.leaf 38) (.leaf 42) (.leaf 34)) (.node (.leaf 34) (.leaf 25) (.leaf 54)) (.node (.leaf 62) (.leaf 23) (.leaf 79))) (.node (.node (.leaf 35) (.leaf 31) (.leaf 34)) (.node (.leaf 34) (.leaf 16) (.leaf 62)) (.node (.leaf 43) (.leaf 17) (.leaf 44))) (.node (.node (.leaf 43) (.leaf 29) (.leaf 34)) (.node (.leaf 45) (.leaf 12) (.leaf 59)) (.node (.leaf 50) (.leaf 9) (.leaf 70)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 35) (.leaf 45)) (.node (.leaf 35) (.leaf 41) (.leaf 50)) (.node (.leaf 72) (.leaf 25) (.leaf 61))) (.node (.node (.leaf 42) (.leaf 32) (.leaf 18)) (.node (.leaf 61) (.leaf 31) (.leaf 44)) (.node (.leaf 36) (.leaf 28) (.leaf 50))) (.node (.node (.leaf 54) (.leaf 46) (.leaf 39)) (.node (.leaf 45) (.leaf 15) (.leaf 63)) (.node (.leaf 45) (.leaf 32) (.leaf 48))))
          (.node (.node (.node (.leaf 42) (.leaf 42) (.leaf 37)) (.node (.leaf 50) (.leaf 46) (.leaf 45)) (.node (.leaf 62) (.leaf 32) (.leaf 80))) (.node (.node (.leaf 29) (.leaf 44) (.leaf 34)) (.node (.leaf 43) (.leaf 29) (.leaf 50)) (.node (.leaf 52) (.leaf 30) (.leaf 50))) (.node (.node (.leaf 49) (.leaf 38) (.leaf 43)) (.node (.leaf 24) (.leaf 10) (.leaf 57)) (.node (.leaf 43) (.leaf 7) (.leaf 70))))
          (.node (.node (.node (.leaf 42) (.leaf 46) (.leaf 34)) (.node (.leaf 52) (.leaf 25) (.leaf 52)) (.node (.leaf 62) (.leaf 25) (.leaf 49))) (.node (.node (.leaf 36) (.leaf 21) (.leaf 39)) (.node (.leaf 43) (.leaf 16) (.leaf 48)) (.node (.leaf 61) (.leaf 27) (.leaf 52))) (.node (.node (.leaf 43) (.leaf 31) (.leaf 39)) (.node (.leaf 34) (.leaf 14) (.leaf 50)) (.node (.leaf 59) (.leaf 37) (.leaf 51)))))
        (.node
          (.node (.node (.node (.leaf 59) (.leaf 52) (.leaf 43)) (.node (.leaf 43) (.leaf 52) (.leaf 42)) (.node (.leaf 60) (.leaf 7) (.leaf 52))) (.node (.node (.leaf 31) (.leaf 25) (.leaf 52)) (.node (.leaf 51) (.leaf 61) (.leaf 35)) (.node (.leaf 46) (.leaf 25) (.leaf 34))) (.node (.node (.leaf 51) (.leaf 59) (.leaf 34)) (.node (.leaf 52) (.leaf 23) (.leaf 44)) (.node (.leaf 67) (.leaf 25) (.leaf 55))))
          (.node (.node (.node (.leaf 43) (.leaf 52) (.leaf 30)) (.node (.leaf 36) (.leaf 50) (.leaf 34)) (.node (.leaf 58) (.leaf 18) (.leaf 69))) (.node (.node (.leaf 61) (.leaf 38) (.leaf 25)) (.node (.leaf 38) (.leaf 29) (.leaf 49)) (.node (.leaf 33) (.leaf 33) (.leaf 46))) (.node (.node (.leaf 52) (.leaf 27) (.leaf 32)) (.node (.leaf 40) (.leaf 21) (.leaf 73)) (.node (.leaf 54) (.leaf 7) (.leaf 70))))
          (.node (.node (.node (.leaf 63) (.leaf 44) (.leaf 35)) (.node (.leaf 30) (.leaf 19) (.leaf 38)) (.node (.leaf 63) (.leaf 16) (.leaf 67))) (.node (.node (.leaf 45) (.leaf 35) (.leaf 34)) (.node (.leaf 27) (.leaf 24) (.leaf 54)) (.node (.leaf 52) (.leaf 27) (.leaf 44))) (.node (.node (.leaf 64) (.leaf 34) (.leaf 29)) (.node (.leaf 27) (.leaf 31) (.leaf 58)) (.node (.leaf 50) (.leaf 16) (.leaf 79))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 54) (.leaf 33) (.leaf 55)) (.node (.leaf 35) (.leaf 41) (.leaf 52)) (.node (.leaf 44) (.leaf 27) (.leaf 52))) (.node (.node (.leaf 57) (.leaf 17) (.leaf 25)) (.node (.leaf 36) (.leaf 43) (.leaf 48)) (.node (.leaf 59) (.leaf 12) (.leaf 33))) (.node (.node (.leaf 41) (.leaf 30) (.leaf 42)) (.node (.leaf 32) (.leaf 18) (.leaf 46)) (.node (.leaf 44) (.leaf 43) (.leaf 56))))
          (.node (.node (.node (.leaf 38) (.leaf 41) (.leaf 52)) (.node (.leaf 34) (.leaf 40) (.leaf 57)) (.node (.leaf 44) (.leaf 26) (.leaf 79))) (.node (.node (.leaf 29) (.leaf 43) (.leaf 32)) (.node (.leaf 37) (.leaf 31) (.leaf 52)) (.node (.leaf 36) (.leaf 37) (.leaf 52))) (.node (.node (.leaf 61) (.leaf 25) (.leaf 50)) (.node (.leaf 33) (.leaf 22) (.leaf 63)) (.node (.leaf 52) (.leaf 9) (.leaf 80))))
          (.node (.node (.node (.leaf 56) (.leaf 59) (.leaf 49)) (.node (.leaf 42) (.leaf 46) (.leaf 59)) (.node (.leaf 80) (.leaf 16) (.leaf 56))) (.node (.node (.leaf 49) (.leaf 28) (.leaf 35)) (.node (.leaf 29) (.leaf 14) (.leaf 60)) (.node (.leaf 52) (.leaf 40) (.leaf 41))) (.node (.node (.leaf 44) (.leaf 54) (.leaf 44)) (.node (.leaf 50) (.leaf 20) (.leaf 63)) (.node (.leaf 53) (.leaf 32) (.leaf 72)))))
        (.node
          (.node (.node (.node (.leaf 42) (.leaf 49) (.leaf 61)) (.node (.leaf 38) (.leaf 19) (.leaf 61)) (.node (.leaf 58) (.leaf 16) (.leaf 59))) (.node (.node (.leaf 34) (.leaf 25) (.leaf 27)) (.node (.leaf 50) (.leaf 34) (.leaf 41)) (.node (.leaf 54) (.leaf 22) (.leaf 36))) (.node (.node (.leaf 57) (.leaf 47) (.leaf 23)) (.node (.leaf 54) (.leaf 25) (.leaf 57)) (.node (.leaf 43) (.leaf 25) (.leaf 68))))
          (.node (.node (.node (.leaf 39) (.leaf 34) (.leaf 41)) (.node (.leaf 59) (.leaf 34) (.leaf 52)) (.node (.leaf 51) (.leaf 25) (.leaf 62))) (.node (.node (.leaf 41) (.leaf 37) (.leaf 43)) (.node (.leaf 59) (.leaf 21) (.leaf 50)) (.node (.leaf 52) (.leaf 25) (.leaf 56))) (.node (.node (.leaf 79) (.leaf 21) (.leaf 61)) (.node (.leaf 29) (.leaf 13) (.leaf 67)) (.node (.leaf 38) (.leaf 9) (.leaf 70))))
          (.node (.node (.node (.leaf 47) (.leaf 44) (.leaf 35)) (.node (.leaf 43) (.leaf 34) (.leaf 66)) (.node (.leaf 54) (.leaf 27) (.leaf 53))) (.node (.node (.leaf 34) (.leaf 17) (.leaf 34)) (.node (.leaf 55) (.leaf 34) (.leaf 61)) (.node (.leaf 60) (.leaf 34) (.leaf 43))) (.node (.node (.leaf 45) (.leaf 36) (.leaf 34)) (.node (.leaf 33) (.leaf 18) (.leaf 61)) (.node (.leaf 66) (.leaf 27) (.leaf 61)))))
        (.node
          (.node (.node (.node (.leaf 53) (.leaf 40) (.leaf 58)) (.node (.leaf 32) (.leaf 38) (.leaf 41)) (.node (.leaf 51) (.leaf 17) (.leaf 45))) (.node (.node (.leaf 34) (.leaf 16) (.leaf 23)) (.node (.leaf 55) (.leaf 52) (.leaf 50)) (.node (.leaf 49) (.leaf 9) (.leaf 34))) (.node (.node (.leaf 74) (.leaf 37) (.leaf 41)) (.node (.leaf 41) (.leaf 41) (.leaf 43)) (.node (.leaf 45) (.leaf 14) (.leaf 53))))
          (.node (.node (.node (.leaf 52) (.leaf 22) (.leaf 43)) (.node (.leaf 34) (.leaf 51) (.leaf 41)) (.node (.leaf 57) (.leaf 34) (.leaf 80))) (.node (.node (.leaf 37) (.leaf 24) (.leaf 28)) (.node (.leaf 41) (.leaf 34) (.leaf 79)) (.node (.leaf 40) (.leaf 41) (.leaf 43))) (.node (.node (.leaf 49) (.leaf 21) (.leaf 32)) (.node (.leaf 43) (.leaf 34) (.leaf 69)) (.node (.leaf 59) (.leaf 16) (.leaf 78))))
          (.node (.node (.node (.leaf 44) (.leaf 37) (.leaf 52)) (.node (.leaf 40) (.leaf 23) (.leaf 38)) (.node (.leaf 60) (.leaf 7) (.leaf 59))) (.node (.node (.leaf 43) (.leaf 36) (.leaf 43)) (.node (.leaf 34) (.leaf 18) (.leaf 63)) (.node (.leaf 62) (.leaf 23) (.leaf 36))) (.node (.node (.leaf 52) (.leaf 32) (.leaf 49)) (.node (.leaf 34) (.leaf 14) (.leaf 59)) (.node (.leaf 68) (.leaf 18) (.leaf 80)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 34) (.leaf 45)) (.node (.leaf 37) (.leaf 36) (.leaf 45)) (.node (.leaf 49) (.leaf 16) (.leaf 67))) (.node (.node (.leaf 52) (.leaf 24) (.leaf 41)) (.node (.leaf 38) (.leaf 27) (.leaf 70)) (.node (.leaf 45) (.leaf 34) (.leaf 43))) (.node (.node (.leaf 47) (.leaf 43) (.leaf 44)) (.node (.leaf 41) (.leaf 25) (.leaf 50)) (.node (.leaf 52) (.leaf 43) (.leaf 40))))
          (.node (.node (.node (.leaf 32) (.leaf 34) (.leaf 40)) (.node (.leaf 29) (.leaf 45) (.leaf 42)) (.node (.leaf 57) (.leaf 25) (.leaf 54))) (.node (.node (.leaf 26) (.leaf 24) (.leaf 36)) (.node (.leaf 41) (.leaf 30) (.leaf 52)) (.node (.leaf 34) (.leaf 43) (.leaf 70))) (.node (.node (.leaf 64) (.leaf 24) (.leaf 48)) (.node (.leaf 27) (.leaf 23) (.leaf 51)) (.node (.leaf 70) (.leaf 18) (.leaf 77))))
          (.node (.node (.node (.leaf 50) (.leaf 52) (.leaf 39)) (.node (.leaf 39) (.leaf 34) (.leaf 43)) (.node (.leaf 80) (.leaf 9) (.leaf 50))) (.node (.node (.leaf 45) (.leaf 34) (.leaf 55)) (.node (.leaf 41) (.leaf 19) (.leaf 74)) (.node (.leaf 44) (.leaf 8) (.leaf 50))) (.node (.node (.leaf 38) (.leaf 50) (.leaf 34)) (.node (.leaf 49) (.leaf 11) (.leaf 59)) (.node (.leaf 66) (.leaf 24) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 62) (.leaf 63)) (.node (.leaf 43) (.leaf 43) (.leaf 52)) (.node (.leaf 72) (.leaf 34) (.leaf 61))) (.node (.node (.leaf 50) (.leaf 25) (.leaf 25)) (.node (.leaf 39) (.leaf 26) (.leaf 43)) (.node (.leaf 43) (.leaf 23) (.leaf 37))) (.node (.node (.leaf 59) (.leaf 38) (.leaf 32)) (.node (.leaf 63) (.leaf 16) (.leaf 53)) (.node (.leaf 54) (.leaf 30) (.leaf 52))))
          (.node (.node (.node (.leaf 32) (.leaf 44) (.leaf 57)) (.node (.leaf 36) (.leaf 32) (.leaf 45)) (.node (.leaf 48) (.leaf 17) (.leaf 65))) (.node (.node (.leaf 34) (.leaf 30) (.leaf 34)) (.node (.leaf 44) (.leaf 43) (.leaf 54)) (.node (.leaf 44) (.leaf 27) (.leaf 72))) (.node (.node (.leaf 54) (.leaf 25) (.leaf 37)) (.node (.leaf 52) (.leaf 9) (.leaf 70)) (.node (.leaf 43) (.leaf 16) (.leaf 69))))
          (.node (.node (.node (.leaf 61) (.leaf 49) (.leaf 38)) (.node (.leaf 50) (.leaf 32) (.leaf 70)) (.node (.leaf 63) (.leaf 14) (.leaf 55))) (.node (.node (.leaf 32) (.leaf 43) (.leaf 44)) (.node (.leaf 37) (.leaf 14) (.leaf 70)) (.node (.leaf 50) (.leaf 44) (.leaf 36))) (.node (.node (.leaf 52) (.leaf 21) (.leaf 41)) (.node (.leaf 43) (.leaf 30) (.leaf 50)) (.node (.leaf 77) (.leaf 12) (.leaf 65)))))
        (.node
          (.node (.node (.node (.leaf 58) (.leaf 33) (.leaf 41)) (.node (.leaf 36) (.leaf 43) (.leaf 50)) (.node (.leaf 75) (.leaf 29) (.leaf 61))) (.node (.node (.leaf 29) (.leaf 32) (.leaf 36)) (.node (.leaf 62) (.leaf 29) (.leaf 59)) (.node (.leaf 38) (.leaf 25) (.leaf 43))) (.node (.node (.leaf 54) (.leaf 46) (.leaf 38)) (.node (.leaf 34) (.leaf 27) (.leaf 59)) (.node (.leaf 43) (.leaf 11) (.leaf 58))))
          (.node (.node (.node (.leaf 61) (.leaf 33) (.leaf 29)) (.node (.leaf 32) (.leaf 54) (.leaf 38)) (.node (.leaf 59) (.leaf 11) (.leaf 79))) (.node (.node (.leaf 43) (.leaf 27) (.leaf 22)) (.node (.leaf 43) (.leaf 19) (.leaf 52)) (.node (.leaf 52) (.leaf 28) (.leaf 54))) (.node (.node (.leaf 50) (.leaf 40) (.leaf 43)) (.node (.leaf 43) (.leaf 25) (.leaf 63)) (.node (.leaf 43) (.leaf 16) (.leaf 58))))
          (.node (.node (.node (.leaf 72) (.leaf 43) (.leaf 34)) (.node (.leaf 42) (.leaf 24) (.leaf 50)) (.node (.leaf 77) (.leaf 25) (.leaf 66))) (.node (.node (.leaf 36) (.leaf 21) (.leaf 43)) (.node (.leaf 45) (.leaf 23) (.leaf 52)) (.node (.leaf 61) (.leaf 36) (.leaf 54))) (.node (.node (.leaf 45) (.leaf 32) (.leaf 34)) (.node (.leaf 42) (.leaf 17) (.leaf 80)) (.node (.leaf 55) (.leaf 25) (.leaf 72))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 38) (.leaf 52) (.leaf 54)) (.node (.leaf 29) (.leaf 33) (.leaf 36)) (.node (.leaf 65) (.leaf 16) (.leaf 47))) (.node (.node (.leaf 52) (.leaf 23) (.leaf 34)) (.node (.leaf 51) (.leaf 26) (.leaf 52)) (.node (.leaf 46) (.leaf 7) (.leaf 35))) (.node (.node (.leaf 43) (.leaf 49) (.leaf 50)) (.node (.leaf 28) (.leaf 27) (.leaf 61)) (.node (.leaf 58) (.leaf 20) (.leaf 39))))
          (.node (.node (.node (.leaf 43) (.leaf 44) (.leaf 44)) (.node (.leaf 36) (.leaf 50) (.leaf 47)) (.node (.leaf 54) (.leaf 34) (.leaf 59))) (.node (.node (.leaf 40) (.leaf 26) (.leaf 24)) (.node (.leaf 29) (.leaf 32) (.leaf 47)) (.node (.leaf 41) (.leaf 33) (.leaf 39))) (.node (.node (.leaf 59) (.leaf 43) (.leaf 61)) (.node (.leaf 25) (.leaf 25) (.leaf 72)) (.node (.leaf 70) (.leaf 27) (.leaf 80))))
          (.node (.node (.node (.leaf 42) (.leaf 40) (.leaf 33)) (.node (.leaf 31) (.leaf 43) (.leaf 52)) (.node (.leaf 70) (.leaf 23) (.leaf 68))) (.node (.node (.leaf 25) (.leaf 32) (.leaf 45)) (.node (.leaf 36) (.leaf 32) (.leaf 60)) (.node (.leaf 52) (.leaf 13) (.leaf 40))) (.node (.node (.leaf 64) (.leaf 34) (.leaf 36)) (.node (.leaf 48) (.leaf 32) (.leaf 61)) (.node (.leaf 50) (.leaf 17) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 37) (.leaf 39) (.leaf 52)) (.node (.leaf 61) (.leaf 31) (.leaf 52)) (.node (.leaf 79) (.leaf 17) (.leaf 49))) (.node (.node (.leaf 33) (.leaf 47) (.leaf 15)) (.node (.leaf 41) (.leaf 34) (.leaf 43)) (.node (.leaf 49) (.leaf 25) (.leaf 39))) (.node (.node (.leaf 54) (.leaf 54) (.leaf 34)) (.node (.leaf 46) (.leaf 39) (.leaf 73)) (.node (.leaf 44) (.leaf 22) (.leaf 48))))
          (.node (.node (.node (.leaf 34) (.leaf 33) (.leaf 52)) (.node (.leaf 45) (.leaf 34) (.leaf 43)) (.node (.leaf 52) (.leaf 44) (.leaf 68))) (.node (.node (.leaf 38) (.leaf 39) (.leaf 34)) (.node (.leaf 62) (.leaf 29) (.leaf 47)) (.node (.leaf 45) (.leaf 32) (.leaf 51))) (.node (.node (.leaf 50) (.leaf 30) (.leaf 31)) (.node (.leaf 32) (.leaf 4) (.leaf 63)) (.node (.leaf 50) (.leaf 16) (.leaf 62))))
          (.node (.node (.node (.leaf 38) (.leaf 62) (.leaf 30)) (.node (.leaf 57) (.leaf 29) (.leaf 47)) (.node (.leaf 59) (.leaf 20) (.leaf 66))) (.node (.node (.leaf 34) (.leaf 27) (.leaf 32)) (.node (.leaf 43) (.leaf 17) (.leaf 53)) (.node (.leaf 48) (.leaf 25) (.leaf 48))) (.node (.node (.leaf 44) (.leaf 20) (.leaf 44)) (.node (.leaf 35) (.leaf 11) (.leaf 61)) (.node (.leaf 68) (.leaf 25) (.leaf 55)))))
        (.node
          (.node (.node (.node (.leaf 47) (.leaf 43) (.leaf 43)) (.node (.leaf 29) (.leaf 41) (.leaf 40)) (.node (.leaf 59) (.leaf 9) (.leaf 56))) (.node (.node (.leaf 36) (.leaf 34) (.leaf 40)) (.node (.leaf 52) (.leaf 38) (.leaf 36)) (.node (.leaf 54) (.leaf 25) (.leaf 41))) (.node (.node (.leaf 52) (.leaf 47) (.leaf 52)) (.node (.leaf 54) (.leaf 34) (.leaf 53)) (.node (.leaf 43) (.leaf 27) (.leaf 77))))
          (.node (.node (.node (.leaf 52) (.leaf 41) (.leaf 41)) (.node (.leaf 49) (.leaf 43) (.leaf 40)) (.node (.leaf 62) (.leaf 17) (.leaf 66))) (.node (.node (.leaf 46) (.leaf 27) (.leaf 27)) (.node (.leaf 36) (.leaf 32) (.leaf 50)) (.node (.leaf 50) (.leaf 34) (.leaf 54))) (.node (.node (.leaf 51) (.leaf 24) (.leaf 35)) (.node (.leaf 41) (.leaf 9) (.leaf 80)) (.node (.leaf 56) (.leaf 17) (.leaf 59))))
          (.node (.node (.node (.leaf 55) (.leaf 44) (.leaf 36)) (.node (.leaf 34) (.leaf 18) (.leaf 59)) (.node (.leaf 60) (.leaf 15) (.leaf 77))) (.node (.node (.leaf 54) (.leaf 23) (.leaf 25)) (.node (.leaf 40) (.leaf 16) (.leaf 52)) (.node (.leaf 54) (.leaf 22) (.leaf 43))) (.node (.node (.leaf 43) (.leaf 43) (.leaf 25)) (.node (.leaf 32) (.leaf 22) (.leaf 68)) (.node (.leaf 53) (.leaf 14) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 51) (.leaf 36) (.leaf 73)) (.node (.leaf 41) (.leaf 22) (.leaf 41)) (.node (.leaf 47) (.leaf 16) (.leaf 51))) (.node (.node (.leaf 52) (.leaf 23) (.leaf 33)) (.node (.leaf 39) (.leaf 39) (.leaf 52)) (.node (.leaf 49) (.leaf 14) (.leaf 34))) (.node (.node (.leaf 38) (.leaf 36) (.leaf 33)) (.node (.leaf 50) (.leaf 23) (.leaf 52)) (.node (.leaf 38) (.leaf 41) (.leaf 52))))
          (.node (.node (.node (.leaf 34) (.leaf 43) (.leaf 46)) (.node (.leaf 34) (.leaf 50) (.leaf 63)) (.node (.leaf 43) (.leaf 26) (.leaf 61))) (.node (.node (.leaf 34) (.leaf 44) (.leaf 50)) (.node (.leaf 35) (.leaf 43) (.leaf 46)) (.node (.leaf 34) (.leaf 37) (.leaf 61))) (.node (.node (.leaf 66) (.leaf 27) (.leaf 41)) (.node (.leaf 25) (.leaf 18) (.leaf 58)) (.node (.leaf 47) (.leaf 16) (.leaf 70))))
          (.node (.node (.node (.leaf 37) (.leaf 44) (.leaf 52)) (.node (.leaf 34) (.leaf 43) (.leaf 54)) (.node (.leaf 67) (.leaf 34) (.leaf 56))) (.node (.node (.leaf 30) (.leaf 24) (.leaf 43)) (.node (.leaf 40) (.leaf 21) (.leaf 70)) (.node (.leaf 43) (.leaf 14) (.leaf 43))) (.node (.node (.leaf 45) (.leaf 37) (.leaf 41)) (.node (.leaf 27) (.leaf 22) (.leaf 49)) (.node (.leaf 61) (.leaf 25) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 61) (.leaf 61)) (.node (.leaf 37) (.leaf 27) (.leaf 54)) (.node (.leaf 53) (.leaf 14) (.leaf 79))) (.node (.node (.leaf 37) (.leaf 34) (.leaf 29)) (.node (.leaf 49) (.leaf 33) (.leaf 38)) (.node (.leaf 49) (.leaf 14) (.leaf 54))) (.node (.node (.leaf 59) (.leaf 55) (.leaf 19)) (.node (.leaf 37) (.leaf 13) (.leaf 50)) (.node (.leaf 52) (.leaf 23) (.leaf 43))))
          (.node (.node (.node (.leaf 29) (.leaf 36) (.leaf 36)) (.node (.leaf 43) (.leaf 29) (.leaf 54)) (.node (.leaf 52) (.leaf 34) (.leaf 70))) (.node (.node (.leaf 47) (.leaf 32) (.leaf 25)) (.node (.leaf 52) (.leaf 34) (.leaf 59)) (.node (.leaf 50) (.leaf 37) (.leaf 51))) (.node (.node (.leaf 68) (.leaf 27) (.leaf 48)) (.node (.leaf 43) (.leaf 18) (.leaf 79)) (.node (.leaf 59) (.leaf 3) (.leaf 62))))
          (.node (.node (.node (.leaf 49) (.leaf 52) (.leaf 32)) (.node (.leaf 52) (.leaf 30) (.leaf 68)) (.node (.leaf 61) (.leaf 25) (.leaf 51))) (.node (.node (.leaf 45) (.leaf 18) (.leaf 33)) (.node (.leaf 46) (.leaf 25) (.leaf 59)) (.node (.leaf 61) (.leaf 30) (.leaf 38))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 44)) (.node (.leaf 34) (.leaf 16) (.leaf 53)) (.node (.leaf 64) (.leaf 15) (.leaf 66)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 35) (.leaf 45)) (.node (.leaf 23) (.leaf 43) (.leaf 37)) (.node (.leaf 53) (.leaf 16) (.leaf 52))) (.node (.node (.leaf 33) (.leaf 32) (.leaf 17)) (.node (.leaf 61) (.leaf 42) (.leaf 47)) (.node (.leaf 55) (.leaf 16) (.leaf 34))) (.node (.node (.leaf 70) (.leaf 36) (.leaf 27)) (.node (.leaf 50) (.leaf 45) (.leaf 68)) (.node (.leaf 52) (.leaf 23) (.leaf 47))))
          (.node (.node (.node (.leaf 36) (.leaf 30) (.leaf 52)) (.node (.leaf 45) (.leaf 61) (.leaf 47)) (.node (.leaf 60) (.leaf 25) (.leaf 79))) (.node (.node (.leaf 42) (.leaf 25) (.leaf 34)) (.node (.leaf 38) (.leaf 27) (.leaf 68)) (.node (.leaf 49) (.leaf 32) (.leaf 36))) (.node (.node (.leaf 64) (.leaf 23) (.leaf 34)) (.node (.leaf 38) (.leaf 25) (.leaf 79)) (.node (.leaf 54) (.leaf 25) (.leaf 80))))
          (.node (.node (.node (.leaf 61) (.leaf 44) (.leaf 36)) (.node (.leaf 50) (.leaf 22) (.leaf 47)) (.node (.leaf 70) (.leaf 9) (.leaf 68))) (.node (.node (.leaf 30) (.leaf 44) (.leaf 41)) (.node (.leaf 30) (.leaf 25) (.leaf 52)) (.node (.leaf 62) (.leaf 13) (.leaf 37))) (.node (.node (.leaf 54) (.leaf 35) (.leaf 26)) (.node (.leaf 33) (.leaf 25) (.leaf 61)) (.node (.leaf 60) (.leaf 25) (.leaf 77)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 47) (.leaf 36) (.leaf 45)) (.node (.leaf 30) (.leaf 22) (.leaf 34)) (.node (.leaf 59) (.leaf 25) (.leaf 47))) (.node (.node (.leaf 44) (.leaf 25) (.leaf 25)) (.node (.leaf 48) (.leaf 27) (.leaf 70)) (.node (.leaf 52) (.leaf 16) (.leaf 29))) (.node (.node (.leaf 40) (.leaf 34) (.leaf 36)) (.node (.leaf 34) (.leaf 36) (.leaf 52)) (.node (.leaf 56) (.leaf 26) (.leaf 44))))
          (.node (.node (.node (.leaf 41) (.leaf 33) (.leaf 44)) (.node (.leaf 43) (.leaf 43) (.leaf 42)) (.node (.leaf 49) (.leaf 36) (.leaf 70))) (.node (.node (.leaf 28) (.leaf 23) (.leaf 36)) (.node (.leaf 33) (.leaf 34) (.leaf 42)) (.node (.leaf 52) (.leaf 34) (.leaf 50))) (.node (.node (.leaf 77) (.leaf 23) (.leaf 45)) (.node (.leaf 25) (.leaf 19) (.leaf 61)) (.node (.leaf 68) (.leaf 14) (.leaf 72))))
          (.node (.node (.node (.leaf 42) (.leaf 46) (.leaf 32)) (.node (.leaf 29) (.leaf 20) (.leaf 37)) (.node (.leaf 64) (.leaf 10) (.leaf 59))) (.node (.node (.leaf 52) (.leaf 32) (.leaf 43)) (.node (.leaf 45) (.leaf 15) (.leaf 70)) (.node (.leaf 40) (.leaf 20) (.leaf 59))) (.node (.node (.leaf 43) (.leaf 39) (.leaf 28)) (.node (.leaf 61) (.leaf 9) (.leaf 79)) (.node (.leaf 59) (.leaf 27) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 34) (.leaf 48) (.leaf 52)) (.node (.leaf 43) (.leaf 30) (.leaf 44)) (.node (.leaf 62) (.leaf 31) (.leaf 52))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 34)) (.node (.leaf 50) (.leaf 41) (.leaf 38)) (.node (.leaf 39) (.leaf 18) (.leaf 61))) (.node (.node (.leaf 43) (.leaf 57) (.leaf 34)) (.node (.leaf 46) (.leaf 12) (.leaf 61)) (.node (.leaf 68) (.leaf 26) (.leaf 55))))
          (.node (.node (.node (.leaf 34) (.leaf 44) (.leaf 44)) (.node (.leaf 36) (.leaf 46) (.leaf 50)) (.node (.leaf 54) (.leaf 11) (.leaf 79))) (.node (.node (.leaf 34) (.leaf 41) (.leaf 25)) (.node (.leaf 45) (.leaf 27) (.leaf 50)) (.node (.leaf 42) (.leaf 24) (.leaf 61))) (.node (.node (.leaf 55) (.leaf 20) (.leaf 45)) (.node (.leaf 38) (.leaf 30) (.leaf 80)) (.node (.leaf 49) (.leaf 14) (.leaf 58))))
          (.node (.node (.node (.leaf 63) (.leaf 57) (.leaf 47)) (.node (.leaf 52) (.leaf 25) (.leaf 52)) (.node (.leaf 52) (.leaf 41) (.leaf 61))) (.node (.node (.leaf 32) (.leaf 32) (.leaf 41)) (.node (.leaf 44) (.leaf 21) (.leaf 70)) (.node (.leaf 42) (.leaf 43) (.leaf 41))) (.node (.node (.leaf 58) (.leaf 27) (.leaf 32)) (.node (.leaf 55) (.leaf 16) (.leaf 49)) (.node (.leaf 79) (.leaf 17) (.leaf 56)))))
        (.node
          (.node (.node (.node (.leaf 54) (.leaf 35) (.leaf 43)) (.node (.leaf 40) (.leaf 43) (.leaf 52)) (.node (.leaf 70) (.leaf 16) (.leaf 52))) (.node (.node (.leaf 41) (.leaf 41) (.leaf 43)) (.node (.leaf 59) (.leaf 34) (.leaf 43)) (.node (.leaf 59) (.leaf 31) (.leaf 35))) (.node (.node (.leaf 70) (.leaf 54) (.leaf 33)) (.node (.leaf 31) (.leaf 25) (.leaf 52)) (.node (.leaf 44) (.leaf 18) (.leaf 61))))
          (.node (.node (.node (.leaf 40) (.leaf 34) (.leaf 36)) (.node (.leaf 25) (.leaf 59) (.leaf 34)) (.node (.leaf 51) (.leaf 21) (.leaf 68))) (.node (.node (.leaf 34) (.leaf 25) (.leaf 25)) (.node (.leaf 62) (.leaf 16) (.leaf 55)) (.node (.leaf 43) (.leaf 26) (.leaf 39))) (.node (.node (.leaf 50) (.leaf 34) (.leaf 32)) (.node (.leaf 33) (.leaf 25) (.leaf 69)) (.node (.leaf 61) (.leaf 18) (.leaf 68))))
          (.node (.node (.node (.leaf 79) (.leaf 52) (.leaf 32)) (.node (.leaf 33) (.leaf 34) (.leaf 46)) (.node (.leaf 71) (.leaf 25) (.leaf 64))) (.node (.node (.leaf 34) (.leaf 29) (.leaf 43)) (.node (.leaf 43) (.leaf 34) (.leaf 48)) (.node (.leaf 62) (.leaf 27) (.leaf 55))) (.node (.node (.leaf 44) (.leaf 34) (.leaf 34)) (.node (.leaf 34) (.leaf 14) (.leaf 67)) (.node (.leaf 77) (.leaf 25) (.leaf 62))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 36) (.leaf 54)) (.node (.leaf 38) (.leaf 22) (.leaf 44)) (.node (.leaf 52) (.leaf 15) (.leaf 54))) (.node (.node (.leaf 41) (.leaf 17) (.leaf 19)) (.node (.leaf 52) (.leaf 20) (.leaf 41)) (.node (.leaf 54) (.leaf 14) (.leaf 41))) (.node (.node (.leaf 50) (.leaf 27) (.leaf 52)) (.node (.leaf 43) (.leaf 22) (.leaf 52)) (.node (.leaf 53) (.leaf 28) (.leaf 58))))
          (.node (.node (.node (.leaf 42) (.leaf 41) (.leaf 48)) (.node (.leaf 36) (.leaf 26) (.leaf 59)) (.node (.leaf 70) (.leaf 34) (.leaf 57))) (.node (.node (.leaf 34) (.leaf 36) (.leaf 28)) (.node (.leaf 40) (.leaf 34) (.leaf 54)) (.node (.leaf 43) (.leaf 34) (.leaf 39))) (.node (.node (.leaf 68) (.leaf 39) (.leaf 57)) (.node (.leaf 34) (.leaf 36) (.leaf 73)) (.node (.leaf 50) (.leaf 18) (.leaf 76))))
          (.node (.node (.node (.leaf 48) (.leaf 44) (.leaf 33)) (.node (.leaf 36) (.leaf 41) (.leaf 52)) (.node (.leaf 70) (.leaf 16) (.leaf 61))) (.node (.node (.leaf 34) (.leaf 34) (.leaf 52)) (.node (.leaf 29) (.leaf 14) (.leaf 61)) (.node (.leaf 56) (.leaf 16) (.leaf 44))) (.node (.node (.leaf 43) (.leaf 43) (.leaf 43)) (.node (.leaf 52) (.leaf 21) (.leaf 56)) (.node (.leaf 52) (.leaf 23) (.leaf 71)))))
        (.node
          (.node (.node (.node (.leaf 47) (.leaf 38) (.leaf 55)) (.node (.leaf 46) (.leaf 43) (.leaf 41)) (.node (.leaf 80) (.leaf 34) (.leaf 50))) (.node (.node (.leaf 43) (.leaf 43) (.leaf 32)) (.node (.leaf 51) (.leaf 34) (.leaf 50)) (.node (.leaf 33) (.leaf 36) (.leaf 43))) (.node (.node (.leaf 54) (.leaf 51) (.leaf 27)) (.node (.leaf 43) (.leaf 14) (.leaf 59)) (.node (.leaf 45) (.leaf 20) (.leaf 47))))
          (.node (.node (.node (.leaf 34) (.leaf 43) (.leaf 45)) (.node (.leaf 54) (.leaf 37) (.leaf 36)) (.node (.leaf 57) (.leaf 19) (.leaf 68))) (.node (.node (.leaf 39) (.leaf 44) (.leaf 20)) (.node (.leaf 43) (.leaf 22) (.leaf 68)) (.node (.leaf 43) (.leaf 19) (.leaf 68))) (.node (.node (.leaf 53) (.leaf 29) (.leaf 34)) (.node (.leaf 25) (.leaf 8) (.leaf 62)) (.node (.leaf 46) (.leaf 16) (.leaf 57))))
          (.node (.node (.node (.leaf 42) (.leaf 62) (.leaf 29)) (.node (.leaf 52) (.leaf 23) (.leaf 56)) (.node (.leaf 62) (.leaf 18) (.leaf 59))) (.node (.node (.leaf 35) (.leaf 24) (.leaf 25)) (.node (.leaf 38) (.leaf 16) (.leaf 48)) (.node (.leaf 47) (.leaf 24) (.leaf 43))) (.node (.node (.leaf 37) (.leaf 20) (.leaf 29)) (.node (.leaf 43) (.leaf 23) (.leaf 53)) (.node (.leaf 61) (.leaf 25) (.leaf 68)))))
        (.node
          (.node (.node (.node (.leaf 35) (.leaf 61) (.leaf 44)) (.node (.leaf 34) (.leaf 32) (.leaf 43)) (.node (.leaf 70) (.leaf 23) (.leaf 68))) (.node (.node (.leaf 34) (.leaf 34) (.leaf 31)) (.node (.leaf 47) (.leaf 50) (.leaf 38)) (.node (.leaf 53) (.leaf 34) (.leaf 45))) (.node (.node (.leaf 47) (.leaf 30) (.leaf 41)) (.node (.leaf 37) (.leaf 30) (.leaf 45)) (.node (.leaf 52) (.leaf 13) (.leaf 63))))
          (.node (.node (.node (.leaf 42) (.leaf 32) (.leaf 36)) (.node (.leaf 34) (.leaf 45) (.leaf 39)) (.node (.leaf 62) (.leaf 13) (.leaf 70))) (.node (.node (.leaf 45) (.leaf 25) (.leaf 25)) (.node (.leaf 45) (.leaf 19) (.leaf 53)) (.node (.leaf 37) (.leaf 25) (.leaf 51))) (.node (.node (.leaf 61) (.leaf 26) (.leaf 41)) (.node (.leaf 43) (.leaf 13) (.leaf 76)) (.node (.leaf 52) (.leaf 11) (.leaf 65))))
          (.node (.node (.node (.leaf 46) (.leaf 44) (.leaf 34)) (.node (.leaf 37) (.leaf 25) (.leaf 43)) (.node (.leaf 61) (.leaf 16) (.leaf 79))) (.node (.node (.leaf 49) (.leaf 32) (.leaf 34)) (.node (.leaf 27) (.leaf 32) (.leaf 61)) (.node (.leaf 44) (.leaf 19) (.leaf 43))) (.node (.node (.leaf 52) (.leaf 32) (.leaf 34)) (.node (.leaf 34) (.leaf 32) (.leaf 59)) (.node (.leaf 49) (.leaf 8) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 32) (.leaf 63)) (.node (.leaf 45) (.leaf 27) (.leaf 43)) (.node (.leaf 51) (.leaf 16) (.leaf 59))) (.node (.node (.leaf 50) (.leaf 11) (.leaf 25)) (.node (.leaf 39) (.leaf 28) (.leaf 46)) (.node (.leaf 43) (.leaf 17) (.leaf 38))) (.node (.node (.leaf 59) (.leaf 36) (.leaf 44)) (.node (.leaf 43) (.leaf 13) (.leaf 67)) (.node (.leaf 36) (.leaf 28) (.leaf 51))))
          (.node (.node (.node (.leaf 52) (.leaf 28) (.leaf 70)) (.node (.leaf 45) (.leaf 61) (.leaf 54)) (.node (.leaf 47) (.leaf 32) (.leaf 59))) (.node (.node (.leaf 38) (.leaf 41) (.leaf 31)) (.node (.leaf 35) (.leaf 23) (.leaf 41)) (.node (.leaf 35) (.leaf 43) (.leaf 41))) (.node (.node (.leaf 64) (.leaf 23) (.leaf 38)) (.node (.leaf 34) (.leaf 21) (.leaf 54)) (.node (.leaf 56) (.leaf 25) (.leaf 79))))
          (.node (.node (.node (.leaf 61) (.leaf 49) (.leaf 43)) (.node (.leaf 31) (.leaf 28) (.leaf 70)) (.node (.leaf 79) (.leaf 16) (.leaf 77))) (.node (.node (.leaf 35) (.leaf 27) (.leaf 41)) (.node (.leaf 30) (.leaf 16) (.leaf 77)) (.node (.leaf 50) (.leaf 25) (.leaf 68))) (.node (.node (.leaf 52) (.leaf 61) (.leaf 31)) (.node (.leaf 32) (.leaf 23) (.leaf 50)) (.node (.leaf 48) (.leaf 36) (.leaf 71)))))
        (.node
          (.node (.node (.node (.leaf 34) (.leaf 41) (.leaf 61)) (.node (.leaf 42) (.leaf 27) (.leaf 50)) (.node (.leaf 70) (.leaf 16) (.leaf 68))) (.node (.node (.leaf 36) (.leaf 21) (.leaf 43)) (.node (.leaf 62) (.leaf 52) (.leaf 59)) (.node (.leaf 52) (.leaf 21) (.leaf 43))) (.node (.node (.leaf 54) (.leaf 56) (.leaf 25)) (.node (.leaf 61) (.leaf 16) (.leaf 61)) (.node (.leaf 54) (.leaf 19) (.leaf 58))))
          (.node (.node (.node (.leaf 41) (.leaf 35) (.leaf 43)) (.node (.leaf 30) (.leaf 43) (.leaf 41)) (.node (.leaf 59) (.leaf 19) (.leaf 57))) (.node (.node (.leaf 43) (.leaf 44) (.leaf 25)) (.node (.leaf 54) (.leaf 19) (.leaf 52)) (.node (.leaf 59) (.leaf 23) (.leaf 52))) (.node (.node (.leaf 58) (.leaf 41) (.leaf 45)) (.node (.leaf 43) (.leaf 13) (.leaf 62)) (.node (.leaf 43) (.leaf 5) (.leaf 62))))
          (.node (.node (.node (.leaf 59) (.leaf 41) (.leaf 36)) (.node (.leaf 44) (.leaf 26) (.leaf 72)) (.node (.leaf 61) (.leaf 27) (.leaf 54))) (.node (.node (.leaf 52) (.leaf 17) (.leaf 34)) (.node (.leaf 45) (.leaf 17) (.leaf 69)) (.node (.leaf 61) (.leaf 26) (.leaf 38))) (.node (.node (.leaf 54) (.leaf 27) (.leaf 45)) (.node (.leaf 32) (.leaf 15) (.leaf 55)) (.node (.leaf 69) (.leaf 27) (.leaf 64)))))
        (.node
          (.node (.node (.node (.leaf 49) (.leaf 43) (.leaf 36)) (.node (.leaf 27) (.leaf 31) (.leaf 58)) (.node (.leaf 52) (.leaf 15) (.leaf 47))) (.node (.node (.leaf 52) (.leaf 25) (.leaf 25)) (.node (.leaf 55) (.leaf 33) (.leaf 54)) (.node (.leaf 58) (.leaf 12) (.leaf 41))) (.node (.node (.leaf 68) (.leaf 35) (.leaf 29)) (.node (.leaf 40) (.leaf 39) (.leaf 61)) (.node (.leaf 43) (.leaf 31) (.leaf 54))))
          (.node (.node (.node (.leaf 47) (.leaf 35) (.leaf 41)) (.node (.leaf 52) (.leaf 42) (.leaf 45)) (.node (.leaf 54) (.leaf 22) (.leaf 80))) (.node (.node (.leaf 40) (.leaf 41) (.leaf 36)) (.node (.leaf 43) (.leaf 25) (.leaf 58)) (.node (.leaf 61) (.leaf 44) (.leaf 39))) (.node (.node (.leaf 59) (.leaf 34) (.leaf 38)) (.node (.leaf 27) (.leaf 18) (.leaf 79)) (.node (.leaf 70) (.leaf 32) (.leaf 67))))
          (.node (.node (.node (.leaf 48) (.leaf 40) (.leaf 48)) (.node (.leaf 52) (.leaf 32) (.leaf 54)) (.node (.leaf 77) (.leaf 16) (.leaf 62))) (.node (.node (.leaf 39) (.leaf 34) (.leaf 28)) (.node (.leaf 38) (.leaf 32) (.leaf 60)) (.node (.leaf 62) (.leaf 18) (.leaf 37))) (.node (.node (.leaf 64) (.leaf 41) (.leaf 23)) (.node (.leaf 34) (.leaf 25) (.leaf 66)) (.node (.leaf 61) (.leaf 25) (.leaf 80)))))))
def tropV10_7 : TriTree :=
  .node
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 42) (.leaf 35) (.leaf 52)) (.node (.leaf 34) (.leaf 34) (.leaf 52)) (.node (.leaf 59) (.leaf 25) (.leaf 56))) (.node (.node (.leaf 39) (.leaf 27) (.leaf 29)) (.node (.leaf 36) (.leaf 25) (.leaf 49)) (.node (.leaf 46) (.leaf 18) (.leaf 40))) (.node (.node (.leaf 49) (.leaf 34) (.leaf 36)) (.node (.leaf 31) (.leaf 27) (.leaf 47)) (.node (.leaf 44) (.leaf 34) (.leaf 45))))
          (.node (.node (.node (.leaf 32) (.leaf 34) (.leaf 52)) (.node (.leaf 32) (.leaf 52) (.leaf 40)) (.node (.leaf 61) (.leaf 27) (.leaf 70))) (.node (.node (.leaf 27) (.leaf 19) (.leaf 36)) (.node (.leaf 58) (.leaf 41) (.leaf 43)) (.node (.leaf 43) (.leaf 34) (.leaf 49))) (.node (.node (.leaf 79) (.leaf 20) (.leaf 41)) (.node (.leaf 29) (.leaf 19) (.leaf 59)) (.node (.leaf 72) (.leaf 7) (.leaf 68))))
          (.node (.node (.node (.leaf 39) (.leaf 62) (.leaf 35)) (.node (.leaf 41) (.leaf 34) (.leaf 39)) (.node (.leaf 80) (.leaf 18) (.leaf 49))) (.node (.node (.leaf 38) (.leaf 34) (.leaf 52)) (.node (.leaf 43) (.leaf 16) (.leaf 80)) (.node (.leaf 42) (.leaf 18) (.leaf 52))) (.node (.node (.leaf 52) (.leaf 37) (.leaf 25)) (.node (.leaf 50) (.leaf 17) (.leaf 68)) (.node (.leaf 53) (.leaf 21) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 49) (.leaf 60)) (.node (.leaf 34) (.leaf 29) (.leaf 40)) (.node (.leaf 67) (.leaf 34) (.leaf 55))) (.node (.node (.leaf 41) (.leaf 41) (.leaf 24)) (.node (.leaf 43) (.leaf 21) (.leaf 47)) (.node (.leaf 34) (.leaf 15) (.leaf 46))) (.node (.node (.leaf 37) (.leaf 43) (.leaf 35)) (.node (.leaf 49) (.leaf 16) (.leaf 49)) (.node (.leaf 63) (.leaf 36) (.leaf 76))))
          (.node (.node (.node (.leaf 34) (.leaf 41) (.leaf 43)) (.node (.leaf 34) (.leaf 27) (.leaf 57)) (.node (.leaf 54) (.leaf 16) (.leaf 70))) (.node (.node (.leaf 41) (.leaf 38) (.leaf 43)) (.node (.leaf 44) (.leaf 25) (.leaf 48)) (.node (.leaf 43) (.leaf 26) (.leaf 61))) (.node (.node (.leaf 77) (.leaf 20) (.leaf 43)) (.node (.leaf 34) (.leaf 18) (.leaf 68)) (.node (.leaf 54) (.leaf 21) (.leaf 70))))
          (.node (.node (.node (.leaf 52) (.leaf 58) (.leaf 36)) (.node (.leaf 41) (.leaf 20) (.leaf 51)) (.node (.leaf 60) (.leaf 16) (.leaf 50))) (.node (.node (.leaf 34) (.leaf 25) (.leaf 32)) (.node (.leaf 40) (.leaf 20) (.leaf 50)) (.node (.leaf 38) (.leaf 44) (.leaf 50))) (.node (.node (.leaf 53) (.leaf 23) (.leaf 26)) (.node (.leaf 39) (.leaf 14) (.leaf 66)) (.node (.leaf 65) (.leaf 23) (.leaf 63)))))
        (.node
          (.node (.node (.node (.leaf 70) (.leaf 32) (.leaf 55)) (.node (.leaf 34) (.leaf 50) (.leaf 41)) (.node (.leaf 68) (.leaf 14) (.leaf 56))) (.node (.node (.leaf 43) (.leaf 23) (.leaf 24)) (.node (.leaf 53) (.leaf 34) (.leaf 43)) (.node (.leaf 47) (.leaf 18) (.leaf 31))) (.node (.node (.leaf 50) (.leaf 51) (.leaf 41)) (.node (.leaf 43) (.leaf 24) (.leaf 54)) (.node (.leaf 35) (.leaf 18) (.leaf 64))))
          (.node (.node (.node (.leaf 50) (.leaf 43) (.leaf 29)) (.node (.leaf 34) (.leaf 46) (.leaf 41)) (.node (.leaf 52) (.leaf 20) (.leaf 80))) (.node (.node (.leaf 32) (.leaf 36) (.leaf 27)) (.node (.leaf 43) (.leaf 17) (.leaf 77)) (.node (.leaf 52) (.leaf 34) (.leaf 48))) (.node (.node (.leaf 52) (.leaf 31) (.leaf 34)) (.node (.leaf 25) (.leaf 34) (.leaf 65)) (.node (.leaf 48) (.leaf 23) (.leaf 59))))
          (.node (.node (.node (.leaf 61) (.leaf 41) (.leaf 34)) (.node (.leaf 43) (.leaf 25) (.leaf 54)) (.node (.leaf 80) (.leaf 7) (.leaf 69))) (.node (.node (.leaf 33) (.leaf 22) (.leaf 39)) (.node (.leaf 52) (.leaf 28) (.leaf 53)) (.node (.leaf 55) (.leaf 25) (.leaf 37))) (.node (.node (.leaf 45) (.leaf 30) (.leaf 34)) (.node (.leaf 34) (.leaf 17) (.leaf 77)) (.node (.leaf 63) (.leaf 23) (.leaf 69))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 48) (.leaf 39)) (.node (.leaf 34) (.leaf 32) (.leaf 43)) (.node (.leaf 46) (.leaf 23) (.leaf 68))) (.node (.node (.leaf 43) (.leaf 23) (.leaf 34)) (.node (.leaf 43) (.leaf 30) (.leaf 38)) (.node (.leaf 51) (.leaf 16) (.leaf 45))) (.node (.node (.leaf 46) (.leaf 35) (.leaf 41)) (.node (.leaf 41) (.leaf 14) (.leaf 50)) (.node (.leaf 39) (.leaf 25) (.leaf 49))))
          (.node (.node (.node (.leaf 34) (.leaf 32) (.leaf 52)) (.node (.leaf 31) (.leaf 30) (.leaf 45)) (.node (.leaf 48) (.leaf 44) (.leaf 70))) (.node (.node (.leaf 31) (.leaf 43) (.leaf 23)) (.node (.leaf 37) (.leaf 27) (.leaf 52)) (.node (.leaf 33) (.leaf 35) (.leaf 50))) (.node (.node (.leaf 61) (.leaf 28) (.leaf 63)) (.node (.leaf 27) (.leaf 43) (.leaf 61)) (.node (.leaf 51) (.leaf 13) (.leaf 79))))
          (.node (.node (.node (.leaf 45) (.leaf 52) (.leaf 35)) (.node (.leaf 36) (.leaf 28) (.leaf 61)) (.node (.leaf 62) (.leaf 30) (.leaf 61))) (.node (.node (.leaf 30) (.leaf 25) (.leaf 36)) (.node (.leaf 27) (.leaf 27) (.leaf 61)) (.node (.leaf 38) (.leaf 25) (.leaf 45))) (.node (.node (.leaf 52) (.leaf 29) (.leaf 34)) (.node (.leaf 42) (.leaf 25) (.leaf 56)) (.node (.leaf 47) (.leaf 11) (.leaf 68)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 50) (.leaf 53)) (.node (.leaf 45) (.leaf 34) (.leaf 43)) (.node (.leaf 64) (.leaf 16) (.leaf 53))) (.node (.node (.leaf 37) (.leaf 26) (.leaf 22)) (.node (.leaf 61) (.leaf 33) (.leaf 46)) (.node (.leaf 35) (.leaf 37) (.leaf 45))) (.node (.node (.leaf 52) (.leaf 52) (.leaf 43)) (.node (.leaf 46) (.leaf 25) (.leaf 73)) (.node (.leaf 52) (.leaf 21) (.leaf 61))))
          (.node (.node (.node (.leaf 52) (.leaf 34) (.leaf 41)) (.node (.leaf 49) (.leaf 42) (.leaf 54)) (.node (.leaf 59) (.leaf 23) (.leaf 78))) (.node (.node (.leaf 28) (.leaf 43) (.leaf 27)) (.node (.leaf 52) (.leaf 27) (.leaf 47)) (.node (.leaf 68) (.leaf 25) (.leaf 59))) (.node (.node (.leaf 49) (.leaf 31) (.leaf 30)) (.node (.leaf 34) (.leaf 16) (.leaf 70)) (.node (.leaf 54) (.leaf 2) (.leaf 64))))
          (.node (.node (.node (.leaf 40) (.leaf 50) (.leaf 26)) (.node (.leaf 50) (.leaf 27) (.leaf 51)) (.node (.leaf 62) (.leaf 16) (.leaf 53))) (.node (.node (.leaf 36) (.leaf 27) (.leaf 25)) (.node (.leaf 31) (.leaf 12) (.leaf 59)) (.node (.leaf 49) (.leaf 23) (.leaf 67))) (.node (.node (.leaf 31) (.leaf 40) (.leaf 43)) (.node (.leaf 45) (.leaf 16) (.leaf 51)) (.node (.leaf 59) (.leaf 36) (.leaf 54)))))
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 43) (.leaf 45)) (.node (.leaf 38) (.leaf 59) (.leaf 43)) (.node (.leaf 58) (.leaf 16) (.leaf 63))) (.node (.node (.leaf 35) (.leaf 26) (.leaf 43)) (.node (.leaf 55) (.leaf 48) (.leaf 50)) (.node (.leaf 52) (.leaf 18) (.leaf 45))) (.node (.node (.leaf 56) (.leaf 39) (.leaf 32)) (.node (.leaf 61) (.leaf 26) (.leaf 52)) (.node (.leaf 56) (.leaf 27) (.leaf 52))))
          (.node (.node (.node (.leaf 33) (.leaf 50) (.leaf 43)) (.node (.leaf 35) (.leaf 43) (.leaf 41)) (.node (.leaf 62) (.leaf 12) (.leaf 77))) (.node (.node (.leaf 39) (.leaf 33) (.leaf 23)) (.node (.leaf 52) (.leaf 40) (.leaf 47)) (.node (.leaf 34) (.leaf 43) (.leaf 52))) (.node (.node (.leaf 47) (.leaf 41) (.leaf 45)) (.node (.leaf 34) (.leaf 32) (.leaf 73)) (.node (.leaf 61) (.leaf 9) (.leaf 66))))
          (.node (.node (.node (.leaf 70) (.leaf 41) (.leaf 32)) (.node (.leaf 36) (.leaf 31) (.leaf 36)) (.node (.leaf 64) (.leaf 14) (.leaf 67))) (.node (.node (.leaf 52) (.leaf 44) (.leaf 25)) (.node (.leaf 27) (.leaf 22) (.leaf 48)) (.node (.leaf 61) (.leaf 41) (.leaf 45))) (.node (.node (.leaf 54) (.leaf 40) (.leaf 25)) (.node (.leaf 41) (.leaf 41) (.leaf 68)) (.node (.leaf 55) (.leaf 8) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 34) (.leaf 52)) (.node (.leaf 43) (.leaf 26) (.leaf 59)) (.node (.leaf 49) (.leaf 40) (.leaf 52))) (.node (.node (.leaf 59) (.leaf 23) (.leaf 32)) (.node (.leaf 50) (.leaf 25) (.leaf 56)) (.node (.leaf 39) (.leaf 32) (.leaf 30))) (.node (.node (.leaf 43) (.leaf 34) (.leaf 34)) (.node (.leaf 32) (.leaf 18) (.leaf 47)) (.node (.leaf 47) (.leaf 31) (.leaf 43))))
          (.node (.node (.node (.leaf 41) (.leaf 34) (.leaf 70)) (.node (.leaf 52) (.leaf 40) (.leaf 44)) (.node (.leaf 40) (.leaf 20) (.leaf 69))) (.node (.node (.leaf 40) (.leaf 31) (.leaf 29)) (.node (.leaf 43) (.leaf 34) (.leaf 44)) (.node (.leaf 41) (.leaf 44) (.leaf 51))) (.node (.node (.leaf 69) (.leaf 20) (.leaf 42)) (.node (.leaf 46) (.leaf 27) (.leaf 70)) (.node (.leaf 51) (.leaf 9) (.leaf 75))))
          (.node (.node (.node (.leaf 48) (.leaf 52) (.leaf 55)) (.node (.leaf 52) (.leaf 37) (.leaf 50)) (.node (.leaf 79) (.leaf 18) (.leaf 65))) (.node (.node (.leaf 32) (.leaf 25) (.leaf 29)) (.node (.leaf 41) (.leaf 18) (.leaf 70)) (.node (.leaf 42) (.leaf 25) (.leaf 43))) (.node (.node (.leaf 47) (.leaf 46) (.leaf 43)) (.node (.leaf 34) (.leaf 14) (.leaf 59)) (.node (.leaf 52) (.leaf 27) (.leaf 72)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 51) (.leaf 65)) (.node (.leaf 40) (.leaf 29) (.leaf 59)) (.node (.leaf 70) (.leaf 17) (.leaf 58))) (.node (.node (.leaf 35) (.leaf 34) (.leaf 23)) (.node (.leaf 59) (.leaf 41) (.leaf 49)) (.node (.leaf 43) (.leaf 27) (.leaf 34))) (.node (.node (.leaf 70) (.leaf 54) (.leaf 28)) (.node (.leaf 48) (.leaf 15) (.leaf 52)) (.node (.leaf 39) (.leaf 17) (.leaf 54))))
          (.node (.node (.node (.leaf 43) (.leaf 35) (.leaf 31)) (.node (.leaf 39) (.leaf 39) (.leaf 61)) (.node (.leaf 61) (.leaf 34) (.leaf 58))) (.node (.node (.leaf 52) (.leaf 41) (.leaf 36)) (.node (.leaf 62) (.leaf 34) (.leaf 55)) (.node (.leaf 52) (.leaf 34) (.leaf 47))) (.node (.node (.leaf 61) (.leaf 20) (.leaf 41)) (.node (.leaf 34) (.leaf 14) (.leaf 79)) (.node (.leaf 37) (.leaf 14) (.leaf 66))))
          (.node (.node (.node (.leaf 44) (.leaf 44) (.leaf 50)) (.node (.leaf 39) (.leaf 36) (.leaf 61)) (.node (.leaf 55) (.leaf 20) (.leaf 47))) (.node (.node (.leaf 36) (.leaf 23) (.leaf 29)) (.node (.leaf 39) (.leaf 34) (.leaf 58)) (.node (.leaf 62) (.leaf 36) (.leaf 45))) (.node (.node (.leaf 41) (.leaf 25) (.leaf 52)) (.node (.leaf 48) (.leaf 23) (.leaf 61)) (.node (.leaf 80) (.leaf 20) (.leaf 68)))))
        (.node
          (.node (.node (.node (.leaf 61) (.leaf 45) (.leaf 43)) (.node (.leaf 25) (.leaf 36) (.leaf 47)) (.node (.leaf 54) (.leaf 23) (.leaf 52))) (.node (.node (.leaf 41) (.leaf 20) (.leaf 26)) (.node (.leaf 53) (.leaf 43) (.leaf 49)) (.node (.leaf 54) (.leaf 16) (.leaf 28))) (.node (.node (.leaf 72) (.leaf 33) (.leaf 32)) (.node (.leaf 37) (.leaf 46) (.leaf 52)) (.node (.leaf 50) (.leaf 16) (.leaf 68))))
          (.node (.node (.node (.leaf 36) (.leaf 34) (.leaf 31)) (.node (.leaf 36) (.leaf 50) (.leaf 52)) (.node (.leaf 62) (.leaf 34) (.leaf 80))) (.node (.node (.leaf 32) (.leaf 22) (.leaf 43)) (.node (.leaf 41) (.leaf 34) (.leaf 61)) (.node (.leaf 40) (.leaf 43) (.leaf 40))) (.node (.node (.leaf 53) (.leaf 34) (.leaf 30)) (.node (.leaf 26) (.leaf 24) (.leaf 68)) (.node (.leaf 50) (.leaf 16) (.leaf 77))))
          (.node (.node (.node (.leaf 52) (.leaf 43) (.leaf 34)) (.node (.leaf 41) (.leaf 34) (.leaf 39)) (.node (.leaf 70) (.leaf 9) (.leaf 60))) (.node (.node (.leaf 32) (.leaf 36) (.leaf 34)) (.node (.leaf 36) (.leaf 23) (.leaf 61)) (.node (.leaf 62) (.leaf 18) (.leaf 37))) (.node (.node (.leaf 63) (.leaf 45) (.leaf 32)) (.node (.leaf 36) (.leaf 34) (.leaf 64)) (.node (.leaf 66) (.leaf 8) (.leaf 80)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 32) (.leaf 44)) (.node (.leaf 41) (.leaf 31) (.leaf 46)) (.node (.leaf 52) (.leaf 14) (.leaf 56))) (.node (.node (.leaf 43) (.leaf 20) (.leaf 25)) (.node (.leaf 37) (.leaf 27) (.leaf 55)) (.node (.leaf 48) (.leaf 24) (.leaf 30))) (.node (.node (.leaf 54) (.leaf 47) (.leaf 40)) (.node (.leaf 43) (.leaf 25) (.leaf 52)) (.node (.leaf 61) (.leaf 30) (.leaf 44))))
          (.node (.node (.node (.leaf 34) (.leaf 32) (.leaf 41)) (.node (.leaf 34) (.leaf 42) (.leaf 45)) (.node (.leaf 50) (.leaf 29) (.leaf 61))) (.node (.node (.leaf 25) (.leaf 25) (.leaf 36)) (.node (.leaf 43) (.leaf 45) (.leaf 58)) (.node (.leaf 42) (.leaf 44) (.leaf 66))) (.node (.node (.leaf 61) (.leaf 30) (.leaf 59)) (.node (.leaf 34) (.leaf 16) (.leaf 56)) (.node (.leaf 61) (.leaf 23) (.leaf 72))))
          (.node (.node (.node (.leaf 45) (.leaf 62) (.leaf 43)) (.node (.leaf 43) (.leaf 25) (.leaf 39)) (.node (.leaf 72) (.leaf 11) (.leaf 55))) (.node (.node (.leaf 47) (.leaf 25) (.leaf 54)) (.node (.leaf 52) (.leaf 25) (.leaf 70)) (.node (.leaf 48) (.leaf 9) (.leaf 54))) (.node (.node (.leaf 41) (.leaf 44) (.leaf 36)) (.node (.leaf 50) (.leaf 11) (.leaf 61)) (.node (.leaf 61) (.leaf 23) (.leaf 77)))))
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 62) (.leaf 61)) (.node (.leaf 30) (.leaf 36) (.leaf 44)) (.node (.leaf 70) (.leaf 25) (.leaf 77))) (.node (.node (.leaf 43) (.leaf 28) (.leaf 34)) (.node (.leaf 45) (.leaf 28) (.leaf 54)) (.node (.leaf 47) (.leaf 9) (.leaf 45))) (.node (.node (.leaf 47) (.leaf 35) (.leaf 43)) (.node (.leaf 61) (.leaf 25) (.leaf 50)) (.node (.leaf 52) (.leaf 43) (.leaf 63))))
          (.node (.node (.node (.leaf 35) (.leaf 43) (.leaf 50)) (.node (.leaf 33) (.leaf 30) (.leaf 44)) (.node (.leaf 52) (.leaf 25) (.leaf 59))) (.node (.node (.leaf 45) (.leaf 43) (.leaf 39)) (.node (.leaf 45) (.leaf 36) (.leaf 47)) (.node (.leaf 45) (.leaf 32) (.leaf 66))) (.node (.node (.leaf 63) (.leaf 20) (.leaf 32)) (.node (.leaf 39) (.leaf 25) (.leaf 68)) (.node (.leaf 40) (.leaf 12) (.leaf 75))))
          (.node (.node (.node (.leaf 46) (.leaf 54) (.leaf 36)) (.node (.leaf 43) (.leaf 25) (.leaf 68)) (.node (.leaf 61) (.leaf 25) (.leaf 50))) (.node (.node (.leaf 35) (.leaf 36) (.leaf 44)) (.node (.leaf 32) (.leaf 9) (.leaf 57)) (.node (.leaf 42) (.leaf 40) (.leaf 43))) (.node (.node (.leaf 43) (.leaf 27) (.leaf 25)) (.node (.leaf 47) (.leaf 21) (.leaf 59)) (.node (.leaf 75) (.leaf 11) (.leaf 61)))))
        (.node
          (.node (.node (.node (.leaf 48) (.leaf 50) (.leaf 43)) (.node (.leaf 29) (.leaf 45) (.leaf 43)) (.node (.leaf 72) (.leaf 19) (.leaf 52))) (.node (.node (.leaf 29) (.leaf 21) (.leaf 25)) (.node (.leaf 61) (.leaf 35) (.leaf 40)) (.node (.leaf 35) (.leaf 25) (.leaf 38))) (.node (.node (.leaf 51) (.leaf 52) (.leaf 29)) (.node (.leaf 31) (.leaf 23) (.leaf 68)) (.node (.leaf 42) (.leaf 16) (.leaf 63))))
          (.node (.node (.node (.leaf 52) (.leaf 43) (.leaf 33)) (.node (.leaf 29) (.leaf 46) (.leaf 45)) (.node (.leaf 47) (.leaf 6) (.leaf 70))) (.node (.node (.leaf 41) (.leaf 20) (.leaf 27)) (.node (.leaf 52) (.leaf 16) (.leaf 63)) (.node (.leaf 67) (.leaf 20) (.leaf 36))) (.node (.node (.leaf 46) (.leaf 52) (.leaf 30)) (.node (.leaf 36) (.leaf 18) (.leaf 70)) (.node (.leaf 45) (.leaf 23) (.leaf 68))))
          (.node (.node (.node (.leaf 57) (.leaf 41) (.leaf 29)) (.node (.leaf 37) (.leaf 29) (.leaf 51)) (.node (.leaf 70) (.leaf 7) (.leaf 80))) (.node (.node (.leaf 33) (.leaf 27) (.leaf 34)) (.node (.leaf 40) (.leaf 25) (.leaf 57)) (.node (.leaf 46) (.leaf 33) (.leaf 58))) (.node (.node (.leaf 52) (.leaf 29) (.leaf 34)) (.node (.leaf 52) (.leaf 11) (.leaf 79)) (.node (.leaf 52) (.leaf 23) (.leaf 70))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 34) (.leaf 61)) (.node (.leaf 27) (.leaf 49) (.leaf 43)) (.node (.leaf 70) (.leaf 16) (.leaf 53))) (.node (.node (.leaf 64) (.leaf 31) (.leaf 29)) (.node (.leaf 55) (.leaf 32) (.leaf 59)) (.node (.leaf 52) (.leaf 10) (.leaf 43))) (.node (.node (.leaf 54) (.leaf 33) (.leaf 43)) (.node (.leaf 35) (.leaf 41) (.leaf 59)) (.node (.leaf 42) (.leaf 32) (.leaf 50))))
          (.node (.node (.node (.leaf 37) (.leaf 44) (.leaf 46)) (.node (.leaf 36) (.leaf 34) (.leaf 47)) (.node (.leaf 59) (.leaf 44) (.leaf 62))) (.node (.node (.leaf 43) (.leaf 24) (.leaf 27)) (.node (.leaf 26) (.leaf 25) (.leaf 48)) (.node (.leaf 52) (.leaf 37) (.leaf 43))) (.node (.node (.leaf 59) (.leaf 25) (.leaf 52)) (.node (.leaf 18) (.leaf 20) (.leaf 59)) (.node (.leaf 68) (.leaf 28) (.leaf 80))))
          (.node (.node (.node (.leaf 52) (.leaf 41) (.leaf 32)) (.node (.leaf 35) (.leaf 31) (.leaf 41)) (.node (.leaf 62) (.leaf 32) (.leaf 66))) (.node (.node (.leaf 29) (.leaf 25) (.leaf 50)) (.node (.leaf 33) (.leaf 25) (.leaf 63)) (.node (.leaf 61) (.leaf 16) (.leaf 44))) (.node (.node (.leaf 54) (.leaf 38) (.leaf 25)) (.node (.leaf 42) (.leaf 25) (.leaf 77)) (.node (.leaf 52) (.leaf 20) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 49) (.leaf 43) (.leaf 52)) (.node (.leaf 39) (.leaf 34) (.leaf 68)) (.node (.leaf 80) (.leaf 18) (.leaf 47))) (.node (.node (.leaf 34) (.leaf 37) (.leaf 25)) (.node (.leaf 46) (.leaf 34) (.leaf 54)) (.node (.leaf 35) (.leaf 22) (.leaf 40))) (.node (.node (.leaf 61) (.leaf 46) (.leaf 30)) (.node (.leaf 41) (.leaf 25) (.leaf 68)) (.node (.leaf 43) (.leaf 27) (.leaf 52))))
          (.node (.node (.node (.leaf 41) (.leaf 34) (.leaf 59)) (.node (.leaf 52) (.leaf 34) (.leaf 41)) (.node (.leaf 54) (.leaf 32) (.leaf 80))) (.node (.node (.leaf 36) (.leaf 43) (.leaf 24)) (.node (.leaf 54) (.leaf 22) (.leaf 58)) (.node (.leaf 43) (.leaf 29) (.leaf 53))) (.node (.node (.leaf 55) (.leaf 25) (.leaf 41)) (.node (.leaf 27) (.leaf 7) (.leaf 57)) (.node (.leaf 51) (.leaf 14) (.leaf 61))))
          (.node (.node (.node (.leaf 44) (.leaf 57) (.leaf 28)) (.node (.leaf 59) (.leaf 21) (.leaf 52)) (.node (.leaf 58) (.leaf 11) (.leaf 61))) (.node (.node (.leaf 34) (.leaf 21) (.leaf 34)) (.node (.leaf 41) (.leaf 12) (.leaf 59)) (.node (.leaf 59) (.leaf 17) (.leaf 45))) (.node (.node (.leaf 45) (.leaf 26) (.leaf 44)) (.node (.leaf 43) (.leaf 14) (.leaf 54)) (.node (.leaf 56) (.leaf 27) (.leaf 52)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 50) (.leaf 52)) (.node (.leaf 40) (.leaf 43) (.leaf 44)) (.node (.leaf 54) (.leaf 14) (.leaf 56))) (.node (.node (.leaf 34) (.leaf 36) (.leaf 34)) (.node (.leaf 52) (.leaf 41) (.leaf 33)) (.node (.leaf 49) (.leaf 34) (.leaf 52))) (.node (.node (.leaf 51) (.leaf 40) (.leaf 58)) (.node (.leaf 48) (.leaf 36) (.leaf 46)) (.node (.leaf 37) (.leaf 17) (.leaf 62))))
          (.node (.node (.node (.leaf 50) (.leaf 43) (.leaf 31)) (.node (.leaf 32) (.leaf 46) (.leaf 41)) (.node (.leaf 62) (.leaf 12) (.leaf 70))) (.node (.node (.leaf 48) (.leaf 22) (.leaf 23)) (.node (.leaf 41) (.leaf 19) (.leaf 54)) (.node (.leaf 45) (.leaf 41) (.leaf 43))) (.node (.node (.leaf 50) (.leaf 20) (.leaf 43)) (.node (.leaf 34) (.leaf 16) (.leaf 80)) (.node (.leaf 47) (.leaf 9) (.leaf 65))))
          (.node (.node (.node (.leaf 70) (.leaf 44) (.leaf 50)) (.node (.leaf 35) (.leaf 18) (.leaf 39)) (.node (.leaf 63) (.leaf 21) (.leaf 80))) (.node (.node (.leaf 43) (.leaf 23) (.leaf 32)) (.node (.leaf 25) (.leaf 16) (.leaf 52)) (.node (.leaf 48) (.leaf 24) (.leaf 43))) (.node (.node (.leaf 39) (.leaf 34) (.leaf 26)) (.node (.leaf 25) (.leaf 19) (.leaf 62)) (.node (.leaf 68) (.leaf 9) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 61) (.leaf 31) (.leaf 60)) (.node (.leaf 52) (.leaf 34) (.leaf 45)) (.node (.leaf 58) (.leaf 16) (.leaf 55))) (.node (.node (.leaf 52) (.leaf 18) (.leaf 49)) (.node (.leaf 45) (.leaf 43) (.leaf 53)) (.node (.leaf 42) (.leaf 16) (.leaf 31))) (.node (.node (.leaf 37) (.leaf 33) (.leaf 34)) (.node (.leaf 37) (.leaf 18) (.leaf 54)) (.node (.leaf 43) (.leaf 43) (.leaf 67))))
          (.node (.node (.node (.leaf 34) (.leaf 34) (.leaf 49)) (.node (.leaf 36) (.leaf 50) (.leaf 70)) (.node (.leaf 50) (.leaf 20) (.leaf 58))) (.node (.node (.leaf 27) (.leaf 43) (.leaf 34)) (.node (.leaf 41) (.leaf 30) (.leaf 45)) (.node (.leaf 35) (.leaf 37) (.leaf 61))) (.node (.node (.leaf 80) (.leaf 25) (.leaf 38)) (.node (.leaf 34) (.leaf 15) (.leaf 70)) (.node (.leaf 54) (.leaf 14) (.leaf 77))))
          (.node (.node (.node (.leaf 45) (.leaf 46) (.leaf 40)) (.node (.leaf 41) (.leaf 30) (.leaf 49)) (.node (.leaf 67) (.leaf 23) (.leaf 56))) (.node (.node (.leaf 36) (.leaf 23) (.leaf 29)) (.node (.leaf 36) (.leaf 18) (.leaf 68)) (.node (.leaf 39) (.leaf 34) (.leaf 52))) (.node (.node (.leaf 50) (.leaf 45) (.leaf 34)) (.node (.leaf 36) (.leaf 23) (.leaf 49)) (.node (.leaf 52) (.leaf 25) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 61) (.leaf 73)) (.node (.leaf 32) (.leaf 32) (.leaf 52)) (.node (.leaf 62) (.leaf 16) (.leaf 61))) (.node (.node (.leaf 38) (.leaf 25) (.leaf 34)) (.node (.leaf 53) (.leaf 32) (.leaf 38)) (.node (.leaf 61) (.leaf 15) (.leaf 40))) (.node (.node (.leaf 50) (.leaf 62) (.leaf 26)) (.node (.leaf 45) (.leaf 9) (.leaf 55)) (.node (.leaf 61) (.leaf 9) (.leaf 47))))
          (.node (.node (.node (.leaf 32) (.leaf 35) (.leaf 37)) (.node (.leaf 32) (.leaf 28) (.leaf 49)) (.node (.leaf 43) (.leaf 29) (.leaf 68))) (.node (.node (.leaf 41) (.leaf 32) (.leaf 27)) (.node (.leaf 62) (.leaf 25) (.leaf 76)) (.node (.leaf 54) (.leaf 30) (.leaf 61))) (.node (.node (.leaf 66) (.leaf 33) (.leaf 57)) (.node (.leaf 28) (.leaf 12) (.leaf 70)) (.node (.leaf 39) (.leaf 5) (.leaf 60))))
          (.node (.node (.node (.leaf 49) (.leaf 59) (.leaf 34)) (.node (.leaf 43) (.leaf 43) (.leaf 61)) (.node (.leaf 62) (.leaf 32) (.leaf 56))) (.node (.node (.leaf 48) (.leaf 25) (.leaf 43)) (.node (.leaf 55) (.leaf 16) (.leaf 70)) (.node (.leaf 52) (.leaf 43) (.leaf 52))) (.node (.node (.leaf 61) (.leaf 38) (.leaf 44)) (.node (.leaf 30) (.leaf 14) (.leaf 49)) (.node (.leaf 63) (.leaf 14) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 43) (.leaf 41)) (.node (.leaf 25) (.leaf 36) (.leaf 38)) (.node (.leaf 51) (.leaf 25) (.leaf 59))) (.node (.node (.leaf 33) (.leaf 25) (.leaf 26)) (.node (.leaf 61) (.leaf 34) (.leaf 54)) (.node (.leaf 62) (.leaf 12) (.leaf 36))) (.node (.node (.leaf 61) (.leaf 33) (.leaf 34)) (.node (.leaf 45) (.leaf 38) (.leaf 55)) (.node (.leaf 45) (.leaf 29) (.leaf 53))))
          (.node (.node (.node (.leaf 36) (.leaf 28) (.leaf 43)) (.node (.leaf 47) (.leaf 52) (.leaf 41)) (.node (.leaf 50) (.leaf 16) (.leaf 74))) (.node (.node (.leaf 52) (.leaf 25) (.leaf 34)) (.node (.leaf 36) (.leaf 20) (.leaf 64)) (.node (.leaf 50) (.leaf 28) (.leaf 50))) (.node (.node (.leaf 61) (.leaf 33) (.leaf 27)) (.node (.leaf 43) (.leaf 23) (.leaf 80)) (.node (.leaf 49) (.leaf 25) (.leaf 79))))
          (.node (.node (.node (.leaf 47) (.leaf 44) (.leaf 37)) (.node (.leaf 43) (.leaf 31) (.leaf 48)) (.node (.leaf 68) (.leaf 7) (.leaf 56))) (.node (.node (.leaf 35) (.leaf 40) (.leaf 43)) (.node (.leaf 43) (.leaf 25) (.leaf 61)) (.node (.leaf 61) (.leaf 17) (.leaf 43))) (.node (.node (.leaf 52) (.leaf 43) (.leaf 34)) (.node (.leaf 33) (.leaf 19) (.leaf 69)) (.node (.leaf 64) (.leaf 11) (.leaf 74)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 50) (.leaf 50)) (.node (.leaf 45) (.leaf 17) (.leaf 52)) (.node (.leaf 52) (.leaf 18) (.leaf 47))) (.node (.node (.leaf 45) (.leaf 29) (.leaf 34)) (.node (.leaf 42) (.leaf 26) (.leaf 58)) (.node (.leaf 36) (.leaf 23) (.leaf 41))) (.node (.node (.leaf 40) (.leaf 52) (.leaf 35)) (.node (.leaf 29) (.leaf 33) (.leaf 68)) (.node (.leaf 46) (.leaf 28) (.leaf 45))))
          (.node (.node (.node (.leaf 35) (.leaf 43) (.leaf 38)) (.node (.leaf 32) (.leaf 33) (.leaf 52)) (.node (.leaf 51) (.leaf 33) (.leaf 57))) (.node (.node (.leaf 41) (.leaf 27) (.leaf 29)) (.node (.leaf 28) (.leaf 43) (.leaf 49)) (.node (.leaf 57) (.leaf 44) (.leaf 59))) (.node (.node (.leaf 72) (.leaf 32) (.leaf 44)) (.node (.leaf 21) (.leaf 17) (.leaf 70)) (.node (.leaf 61) (.leaf 16) (.leaf 77))))
          (.node (.node (.node (.leaf 40) (.leaf 49) (.leaf 45)) (.node (.leaf 29) (.leaf 32) (.leaf 50)) (.node (.leaf 70) (.leaf 15) (.leaf 68))) (.node (.node (.leaf 36) (.leaf 43) (.leaf 35)) (.node (.leaf 41) (.leaf 31) (.leaf 72)) (.node (.leaf 45) (.leaf 14) (.leaf 68))) (.node (.node (.leaf 41) (.leaf 40) (.leaf 43)) (.node (.leaf 52) (.leaf 22) (.leaf 61)) (.node (.leaf 52) (.leaf 41) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 37) (.leaf 59) (.leaf 61)) (.node (.leaf 41) (.leaf 32) (.leaf 45)) (.node (.leaf 57) (.leaf 43) (.leaf 65))) (.node (.node (.leaf 64) (.leaf 31) (.leaf 35)) (.node (.leaf 46) (.leaf 26) (.leaf 39)) (.node (.leaf 52) (.leaf 23) (.leaf 39))) (.node (.node (.leaf 39) (.leaf 39) (.leaf 39)) (.node (.leaf 46) (.leaf 16) (.leaf 53)) (.node (.leaf 58) (.leaf 22) (.leaf 52))))
          (.node (.node (.node (.leaf 34) (.leaf 44) (.leaf 46)) (.node (.leaf 33) (.leaf 36) (.leaf 45)) (.node (.leaf 52) (.leaf 17) (.leaf 64))) (.node (.node (.leaf 43) (.leaf 30) (.leaf 28)) (.node (.leaf 52) (.leaf 37) (.leaf 61)) (.node (.leaf 52) (.leaf 22) (.leaf 53))) (.node (.node (.leaf 52) (.leaf 18) (.leaf 52)) (.node (.leaf 34) (.leaf 25) (.leaf 78)) (.node (.leaf 48) (.leaf 18) (.leaf 70))))
          (.node (.node (.node (.leaf 70) (.leaf 62) (.leaf 40)) (.node (.leaf 62) (.leaf 27) (.leaf 59)) (.node (.leaf 61) (.leaf 25) (.leaf 53))) (.node (.node (.leaf 34) (.leaf 27) (.leaf 43)) (.node (.leaf 52) (.leaf 17) (.leaf 60)) (.node (.leaf 40) (.leaf 31) (.leaf 41))) (.node (.node (.leaf 42) (.leaf 25) (.leaf 34)) (.node (.leaf 55) (.leaf 27) (.leaf 53)) (.node (.leaf 70) (.leaf 20) (.leaf 67)))))
        (.node
          (.node (.node (.node (.leaf 49) (.leaf 28) (.leaf 52)) (.node (.leaf 43) (.leaf 54) (.leaf 67)) (.node (.leaf 62) (.leaf 27) (.leaf 61))) (.node (.node (.leaf 38) (.leaf 32) (.leaf 36)) (.node (.leaf 54) (.leaf 34) (.leaf 38)) (.node (.leaf 39) (.leaf 25) (.leaf 38))) (.node (.node (.leaf 68) (.leaf 43) (.leaf 43)) (.node (.leaf 34) (.leaf 17) (.leaf 63)) (.node (.leaf 48) (.leaf 12) (.leaf 67))))
          (.node (.node (.node (.leaf 41) (.leaf 41) (.leaf 49)) (.node (.leaf 29) (.leaf 52) (.leaf 45)) (.node (.leaf 56) (.leaf 17) (.leaf 79))) (.node (.node (.leaf 38) (.leaf 34) (.leaf 18)) (.node (.leaf 54) (.leaf 17) (.leaf 52)) (.node (.leaf 43) (.leaf 34) (.leaf 38))) (.node (.node (.leaf 52) (.leaf 41) (.leaf 41)) (.node (.leaf 49) (.leaf 34) (.leaf 73)) (.node (.leaf 50) (.leaf 11) (.leaf 62))))
          (.node (.node (.node (.leaf 63) (.leaf 43) (.leaf 43)) (.node (.leaf 34) (.leaf 34) (.leaf 52)) (.node (.leaf 72) (.leaf 14) (.leaf 63))) (.node (.node (.leaf 35) (.leaf 24) (.leaf 35)) (.node (.leaf 41) (.leaf 36) (.leaf 47)) (.node (.leaf 62) (.leaf 25) (.leaf 55))) (.node (.node (.leaf 43) (.leaf 30) (.leaf 32)) (.node (.leaf 43) (.leaf 20) (.leaf 67)) (.node (.leaf 63) (.leaf 16) (.leaf 57))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 37) (.leaf 37) (.leaf 48)) (.node (.leaf 36) (.leaf 19) (.leaf 44)) (.node (.leaf 70) (.leaf 22) (.leaf 58))) (.node (.node (.leaf 43) (.leaf 20) (.leaf 19)) (.node (.leaf 40) (.leaf 20) (.leaf 43)) (.node (.leaf 43) (.leaf 18) (.leaf 52))) (.node (.node (.leaf 51) (.leaf 36) (.leaf 59)) (.node (.leaf 41) (.leaf 22) (.leaf 52)) (.node (.leaf 44) (.leaf 28) (.leaf 46))))
          (.node (.node (.node (.leaf 43) (.leaf 43) (.leaf 54)) (.node (.leaf 34) (.leaf 37) (.leaf 52)) (.node (.leaf 65) (.leaf 36) (.leaf 59))) (.node (.node (.leaf 39) (.leaf 28) (.leaf 39)) (.node (.leaf 40) (.leaf 24) (.leaf 43)) (.node (.leaf 41) (.leaf 37) (.leaf 45))) (.node (.node (.leaf 54) (.leaf 43) (.leaf 44)) (.node (.leaf 34) (.leaf 25) (.leaf 69)) (.node (.leaf 59) (.leaf 12) (.leaf 80))))
          (.node (.node (.node (.leaf 44) (.leaf 40) (.leaf 50)) (.node (.leaf 34) (.leaf 43) (.leaf 51)) (.node (.leaf 62) (.leaf 16) (.leaf 64))) (.node (.node (.leaf 27) (.leaf 27) (.leaf 38)) (.node (.leaf 25) (.leaf 34) (.leaf 56)) (.node (.leaf 48) (.leaf 14) (.leaf 45))) (.node (.node (.leaf 37) (.leaf 30) (.leaf 36)) (.node (.leaf 43) (.leaf 20) (.leaf 63)) (.node (.leaf 67) (.leaf 18) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 48) (.leaf 47) (.leaf 54)) (.node (.leaf 48) (.leaf 45) (.leaf 43)) (.node (.leaf 70) (.leaf 26) (.leaf 54))) (.node (.node (.leaf 45) (.leaf 30) (.leaf 27)) (.node (.leaf 50) (.leaf 25) (.leaf 51)) (.node (.leaf 36) (.leaf 25) (.leaf 32))) (.node (.node (.leaf 46) (.leaf 61) (.leaf 34)) (.node (.leaf 38) (.leaf 34) (.leaf 58)) (.node (.leaf 50) (.leaf 18) (.leaf 47))))
          (.node (.node (.node (.leaf 33) (.leaf 44) (.leaf 49)) (.node (.leaf 43) (.leaf 31) (.leaf 38)) (.node (.leaf 62) (.leaf 34) (.leaf 67))) (.node (.node (.leaf 43) (.leaf 44) (.leaf 23)) (.node (.leaf 39) (.leaf 20) (.leaf 54)) (.node (.leaf 52) (.leaf 23) (.leaf 61))) (.node (.node (.leaf 68) (.leaf 32) (.leaf 36)) (.node (.leaf 34) (.leaf 8) (.leaf 58)) (.node (.leaf 52) (.leaf 13) (.leaf 70))))
          (.node (.node (.node (.leaf 52) (.leaf 60) (.leaf 24)) (.node (.leaf 52) (.leaf 34) (.leaf 47)) (.node (.leaf 61) (.leaf 16) (.leaf 52))) (.node (.node (.leaf 38) (.leaf 23) (.leaf 27)) (.node (.leaf 43) (.leaf 18) (.leaf 51)) (.node (.leaf 44) (.leaf 25) (.leaf 52))) (.node (.node (.leaf 43) (.leaf 27) (.leaf 43)) (.node (.leaf 52) (.leaf 9) (.leaf 47)) (.node (.leaf 61) (.leaf 25) (.leaf 54)))))
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 61) (.leaf 43)) (.node (.leaf 26) (.leaf 30) (.leaf 45)) (.node (.leaf 68) (.leaf 8) (.leaf 58))) (.node (.node (.leaf 35) (.leaf 43) (.leaf 34)) (.node (.leaf 51) (.leaf 43) (.leaf 36)) (.node (.leaf 61) (.leaf 25) (.leaf 40))) (.node (.node (.leaf 54) (.leaf 35) (.leaf 43)) (.node (.leaf 45) (.leaf 43) (.leaf 52)) (.node (.leaf 61) (.leaf 13) (.leaf 61))))
          (.node (.node (.node (.leaf 34) (.leaf 32) (.leaf 36)) (.node (.leaf 36) (.leaf 42) (.leaf 43)) (.node (.leaf 62) (.leaf 15) (.leaf 68))) (.node (.node (.leaf 43) (.leaf 32) (.leaf 18)) (.node (.leaf 50) (.leaf 27) (.leaf 68)) (.node (.leaf 52) (.leaf 28) (.leaf 61))) (.node (.node (.leaf 52) (.leaf 27) (.leaf 52)) (.node (.leaf 45) (.leaf 25) (.leaf 80)) (.node (.leaf 51) (.leaf 9) (.leaf 69))))
          (.node (.node (.node (.leaf 50) (.leaf 44) (.leaf 29)) (.node (.leaf 38) (.leaf 27) (.leaf 40)) (.node (.leaf 58) (.leaf 15) (.leaf 70))) (.node (.node (.leaf 61) (.leaf 23) (.leaf 34)) (.node (.leaf 36) (.leaf 25) (.leaf 49)) (.node (.leaf 52) (.leaf 27) (.leaf 52))) (.node (.node (.leaf 61) (.leaf 27) (.leaf 26)) (.node (.leaf 28) (.leaf 21) (.leaf 60)) (.node (.leaf 56) (.leaf 7) (.leaf 77))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 45) (.leaf 61)) (.node (.leaf 41) (.leaf 22) (.leaf 52)) (.node (.leaf 53) (.leaf 25) (.leaf 76))) (.node (.node (.leaf 54) (.leaf 16) (.leaf 19)) (.node (.leaf 45) (.leaf 24) (.leaf 52)) (.node (.leaf 50) (.leaf 25) (.leaf 33))) (.node (.node (.leaf 39) (.leaf 36) (.leaf 45)) (.node (.leaf 36) (.leaf 17) (.leaf 54)) (.node (.leaf 36) (.leaf 25) (.leaf 47))))
          (.node (.node (.node (.leaf 50) (.leaf 26) (.leaf 55)) (.node (.leaf 48) (.leaf 52) (.leaf 70)) (.node (.leaf 54) (.leaf 21) (.leaf 70))) (.node (.node (.leaf 33) (.leaf 34) (.leaf 34)) (.node (.leaf 31) (.leaf 26) (.leaf 44)) (.node (.leaf 43) (.leaf 44) (.leaf 42))) (.node (.node (.leaf 63) (.leaf 26) (.leaf 43)) (.node (.leaf 27) (.leaf 27) (.leaf 61)) (.node (.leaf 52) (.leaf 16) (.leaf 73))))
          (.node (.node (.node (.leaf 41) (.leaf 54) (.leaf 49)) (.node (.leaf 33) (.leaf 34) (.leaf 66)) (.node (.leaf 80) (.leaf 23) (.leaf 63))) (.node (.node (.leaf 50) (.leaf 23) (.leaf 43)) (.node (.leaf 43) (.leaf 12) (.leaf 72)) (.node (.leaf 45) (.leaf 19) (.leaf 54))) (.node (.node (.leaf 44) (.leaf 39) (.leaf 34)) (.node (.leaf 35) (.leaf 22) (.leaf 55)) (.node (.leaf 47) (.leaf 31) (.leaf 72)))))
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 42) (.leaf 55)) (.node (.leaf 52) (.leaf 22) (.leaf 54)) (.node (.leaf 57) (.leaf 12) (.leaf 64))) (.node (.node (.leaf 43) (.leaf 32) (.leaf 28)) (.node (.leaf 61) (.leaf 58) (.leaf 39)) (.node (.leaf 40) (.leaf 27) (.leaf 41))) (.node (.node (.leaf 49) (.leaf 48) (.leaf 32)) (.node (.leaf 43) (.leaf 14) (.leaf 73)) (.node (.leaf 48) (.leaf 18) (.leaf 61))))
          (.node (.node (.node (.leaf 38) (.leaf 43) (.leaf 36)) (.node (.leaf 35) (.leaf 41) (.leaf 45)) (.node (.leaf 50) (.leaf 17) (.leaf 59))) (.node (.node (.leaf 31) (.leaf 44) (.leaf 27)) (.node (.leaf 52) (.leaf 18) (.leaf 63)) (.node (.leaf 65) (.leaf 26) (.leaf 52))) (.node (.node (.leaf 64) (.leaf 28) (.leaf 44)) (.node (.leaf 36) (.leaf 23) (.leaf 59)) (.node (.leaf 40) (.leaf 22) (.leaf 53))))
          (.node (.node (.node (.leaf 52) (.leaf 49) (.leaf 26)) (.node (.leaf 45) (.leaf 22) (.leaf 66)) (.node (.leaf 62) (.leaf 38) (.leaf 67))) (.node (.node (.leaf 34) (.leaf 20) (.leaf 41)) (.node (.leaf 43) (.leaf 18) (.leaf 75)) (.node (.leaf 46) (.leaf 24) (.leaf 41))) (.node (.node (.leaf 46) (.leaf 40) (.leaf 47)) (.node (.leaf 35) (.leaf 20) (.leaf 50)) (.node (.leaf 72) (.leaf 37) (.leaf 63)))))
        (.node
          (.node (.node (.node (.leaf 51) (.leaf 52) (.leaf 35)) (.node (.leaf 41) (.leaf 34) (.leaf 43)) (.node (.leaf 55) (.leaf 22) (.leaf 53))) (.node (.node (.leaf 57) (.leaf 27) (.leaf 32)) (.node (.leaf 62) (.leaf 34) (.leaf 47)) (.node (.leaf 48) (.leaf 18) (.leaf 43))) (.node (.node (.leaf 61) (.leaf 35) (.leaf 32)) (.node (.leaf 40) (.leaf 29) (.leaf 52)) (.node (.leaf 39) (.leaf 25) (.leaf 52))))
          (.node (.node (.node (.leaf 40) (.leaf 34) (.leaf 34)) (.node (.leaf 34) (.leaf 41) (.leaf 38)) (.node (.leaf 51) (.leaf 18) (.leaf 79))) (.node (.node (.leaf 41) (.leaf 25) (.leaf 25)) (.node (.leaf 31) (.leaf 18) (.leaf 63)) (.node (.leaf 52) (.leaf 39) (.leaf 45))) (.node (.node (.leaf 52) (.leaf 34) (.leaf 33)) (.node (.leaf 23) (.leaf 11) (.leaf 70)) (.node (.leaf 66) (.leaf 25) (.leaf 70))))
          (.node (.node (.node (.leaf 59) (.leaf 41) (.leaf 42)) (.node (.leaf 62) (.leaf 34) (.leaf 36)) (.node (.leaf 72) (.leaf 14) (.leaf 61))) (.node (.node (.leaf 43) (.leaf 34) (.leaf 29)) (.node (.leaf 33) (.leaf 25) (.leaf 65)) (.node (.leaf 57) (.leaf 12) (.leaf 41))) (.node (.node (.leaf 58) (.leaf 52) (.leaf 32)) (.node (.leaf 34) (.leaf 34) (.leaf 80)) (.node (.leaf 68) (.leaf 18) (.leaf 80)))))))
def tropV10_8 : TriTree :=
  .node
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 47) (.leaf 28) (.leaf 42)) (.node (.leaf 43) (.leaf 34) (.leaf 58)) (.node (.leaf 49) (.leaf 15) (.leaf 63))) (.node (.node (.leaf 44) (.leaf 17) (.leaf 21)) (.node (.leaf 50) (.leaf 26) (.leaf 54)) (.node (.leaf 37) (.leaf 10) (.leaf 38))) (.node (.node (.leaf 48) (.leaf 36) (.leaf 43)) (.node (.leaf 34) (.leaf 24) (.leaf 53)) (.node (.leaf 48) (.leaf 41) (.leaf 52))))
          (.node (.node (.node (.leaf 43) (.leaf 41) (.leaf 59)) (.node (.leaf 34) (.leaf 43) (.leaf 45)) (.node (.leaf 61) (.leaf 23) (.leaf 62))) (.node (.node (.leaf 22) (.leaf 29) (.leaf 52)) (.node (.leaf 39) (.leaf 52) (.leaf 50)) (.node (.leaf 43) (.leaf 36) (.leaf 53))) (.node (.node (.leaf 70) (.leaf 20) (.leaf 47)) (.node (.leaf 34) (.leaf 26) (.leaf 59)) (.node (.leaf 70) (.leaf 16) (.leaf 67))))
          (.node (.node (.node (.leaf 43) (.leaf 57) (.leaf 43)) (.node (.leaf 38) (.leaf 34) (.leaf 43)) (.node (.leaf 80) (.leaf 23) (.leaf 56))) (.node (.node (.leaf 36) (.leaf 39) (.leaf 55)) (.node (.leaf 34) (.leaf 20) (.leaf 75)) (.node (.leaf 52) (.leaf 21) (.leaf 63))) (.node (.node (.leaf 47) (.leaf 32) (.leaf 32)) (.node (.leaf 41) (.leaf 18) (.leaf 66)) (.node (.leaf 51) (.leaf 16) (.leaf 77)))))
        (.node
          (.node (.node (.node (.leaf 32) (.leaf 52) (.leaf 63)) (.node (.leaf 38) (.leaf 31) (.leaf 44)) (.node (.leaf 66) (.leaf 38) (.leaf 52))) (.node (.node (.leaf 43) (.leaf 43) (.leaf 25)) (.node (.leaf 52) (.leaf 34) (.leaf 48)) (.node (.leaf 45) (.leaf 23) (.leaf 56))) (.node (.node (.leaf 50) (.leaf 38) (.leaf 31)) (.node (.leaf 63) (.leaf 14) (.leaf 47)) (.node (.leaf 61) (.leaf 25) (.leaf 60))))
          (.node (.node (.node (.leaf 35) (.leaf 43) (.leaf 54)) (.node (.leaf 35) (.leaf 34) (.leaf 50)) (.node (.leaf 61) (.leaf 14) (.leaf 66))) (.node (.node (.leaf 52) (.leaf 36) (.leaf 41)) (.node (.leaf 43) (.leaf 25) (.leaf 52)) (.node (.leaf 45) (.leaf 18) (.leaf 61))) (.node (.node (.leaf 63) (.leaf 26) (.leaf 41)) (.node (.leaf 34) (.leaf 8) (.leaf 80)) (.node (.leaf 38) (.leaf 18) (.leaf 68))))
          (.node (.node (.node (.leaf 70) (.leaf 62) (.leaf 38)) (.node (.leaf 43) (.leaf 23) (.leaf 53)) (.node (.leaf 63) (.leaf 34) (.leaf 47))) (.node (.node (.leaf 29) (.leaf 25) (.leaf 29)) (.node (.leaf 41) (.leaf 16) (.leaf 56)) (.node (.leaf 44) (.leaf 43) (.leaf 36))) (.node (.node (.leaf 44) (.leaf 26) (.leaf 29)) (.node (.leaf 43) (.leaf 13) (.leaf 61)) (.node (.leaf 75) (.leaf 18) (.leaf 63)))))
        (.node
          (.node (.node (.node (.leaf 65) (.leaf 30) (.leaf 54)) (.node (.leaf 38) (.leaf 49) (.leaf 43)) (.node (.leaf 61) (.leaf 23) (.leaf 49))) (.node (.node (.leaf 34) (.leaf 34) (.leaf 27)) (.node (.leaf 50) (.leaf 35) (.leaf 47)) (.node (.leaf 41) (.leaf 13) (.leaf 43))) (.node (.node (.leaf 59) (.leaf 61) (.leaf 41)) (.node (.leaf 34) (.leaf 25) (.leaf 54)) (.node (.leaf 45) (.leaf 23) (.leaf 77))))
          (.node (.node (.node (.leaf 43) (.leaf 30) (.leaf 27)) (.node (.leaf 27) (.leaf 46) (.leaf 52)) (.node (.leaf 51) (.leaf 16) (.leaf 75))) (.node (.node (.leaf 43) (.leaf 29) (.leaf 27)) (.node (.leaf 37) (.leaf 25) (.leaf 62)) (.node (.leaf 52) (.leaf 25) (.leaf 42))) (.node (.node (.leaf 67) (.leaf 32) (.leaf 36)) (.node (.leaf 30) (.leaf 25) (.leaf 70)) (.node (.leaf 48) (.leaf 23) (.leaf 60))))
          (.node (.node (.node (.leaf 56) (.leaf 43) (.leaf 39)) (.node (.leaf 45) (.leaf 16) (.leaf 43)) (.node (.leaf 79) (.leaf 8) (.leaf 72))) (.node (.node (.leaf 32) (.leaf 26) (.leaf 41)) (.node (.leaf 43) (.leaf 43) (.leaf 45)) (.node (.leaf 62) (.leaf 32) (.leaf 37))) (.node (.node (.leaf 50) (.leaf 25) (.leaf 34)) (.node (.leaf 39) (.leaf 25) (.leaf 80)) (.node (.leaf 65) (.leaf 30) (.leaf 63))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 42) (.leaf 46)) (.node (.leaf 43) (.leaf 23) (.leaf 37)) (.node (.leaf 49) (.leaf 25) (.leaf 54))) (.node (.node (.leaf 52) (.leaf 29) (.leaf 34)) (.node (.leaf 50) (.leaf 25) (.leaf 35)) (.node (.leaf 61) (.leaf 25) (.leaf 41))) (.node (.node (.leaf 52) (.leaf 32) (.leaf 43)) (.node (.leaf 45) (.leaf 25) (.leaf 55)) (.node (.leaf 40) (.leaf 25) (.leaf 44))))
          (.node (.node (.node (.leaf 43) (.leaf 28) (.leaf 53)) (.node (.leaf 38) (.leaf 36) (.leaf 46)) (.node (.leaf 59) (.leaf 39) (.leaf 66))) (.node (.node (.leaf 29) (.leaf 36) (.leaf 22)) (.node (.leaf 43) (.leaf 23) (.leaf 67)) (.node (.leaf 32) (.leaf 29) (.leaf 46))) (.node (.node (.leaf 61) (.leaf 24) (.leaf 70)) (.node (.leaf 25) (.leaf 36) (.leaf 58)) (.node (.leaf 53) (.leaf 25) (.leaf 80))))
          (.node (.node (.node (.leaf 41) (.leaf 59) (.leaf 26)) (.node (.leaf 35) (.leaf 23) (.leaf 61)) (.node (.leaf 62) (.leaf 25) (.leaf 68))) (.node (.node (.leaf 28) (.leaf 29) (.leaf 37)) (.node (.leaf 32) (.leaf 20) (.leaf 53)) (.node (.leaf 45) (.leaf 16) (.leaf 52))) (.node (.node (.leaf 61) (.leaf 41) (.leaf 28)) (.node (.leaf 34) (.leaf 7) (.leaf 54)) (.node (.leaf 47) (.leaf 17) (.leaf 69)))))
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 45) (.leaf 42)) (.node (.leaf 43) (.leaf 52) (.leaf 52)) (.node (.leaf 70) (.leaf 23) (.leaf 68))) (.node (.node (.leaf 52) (.leaf 34) (.leaf 23)) (.node (.leaf 52) (.leaf 43) (.leaf 52)) (.node (.leaf 50) (.leaf 36) (.leaf 54))) (.node (.node (.leaf 51) (.leaf 41) (.leaf 30)) (.node (.leaf 42) (.leaf 19) (.leaf 61)) (.node (.leaf 42) (.leaf 27) (.leaf 61))))
          (.node (.node (.node (.leaf 58) (.leaf 44) (.leaf 43)) (.node (.leaf 61) (.leaf 46) (.leaf 59)) (.node (.leaf 52) (.leaf 32) (.leaf 77))) (.node (.node (.leaf 27) (.leaf 44) (.leaf 27)) (.node (.leaf 61) (.leaf 41) (.leaf 52)) (.node (.leaf 54) (.leaf 27) (.leaf 56))) (.node (.node (.leaf 54) (.leaf 41) (.leaf 43)) (.node (.leaf 35) (.leaf 12) (.leaf 68)) (.node (.leaf 43) (.leaf 7) (.leaf 58))))
          (.node (.node (.node (.leaf 41) (.leaf 54) (.leaf 27)) (.node (.leaf 54) (.leaf 40) (.leaf 61)) (.node (.leaf 62) (.leaf 12) (.leaf 51))) (.node (.node (.leaf 50) (.leaf 41) (.leaf 34)) (.node (.leaf 43) (.leaf 32) (.leaf 52)) (.node (.leaf 49) (.leaf 26) (.leaf 54))) (.node (.node (.leaf 36) (.leaf 27) (.leaf 44)) (.node (.leaf 42) (.leaf 31) (.leaf 56)) (.node (.leaf 63) (.leaf 27) (.leaf 46)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 40) (.leaf 50)) (.node (.leaf 33) (.leaf 39) (.leaf 52)) (.node (.leaf 61) (.leaf 8) (.leaf 61))) (.node (.node (.leaf 43) (.leaf 22) (.leaf 45)) (.node (.leaf 55) (.leaf 56) (.leaf 38)) (.node (.leaf 41) (.leaf 16) (.leaf 41))) (.node (.node (.leaf 49) (.leaf 43) (.leaf 28)) (.node (.leaf 41) (.leaf 24) (.leaf 58)) (.node (.leaf 48) (.leaf 28) (.leaf 61))))
          (.node (.node (.node (.leaf 34) (.leaf 37) (.leaf 36)) (.node (.leaf 50) (.leaf 38) (.leaf 30)) (.node (.leaf 61) (.leaf 32) (.leaf 72))) (.node (.node (.leaf 45) (.leaf 44) (.leaf 30)) (.node (.leaf 40) (.leaf 37) (.leaf 53)) (.node (.leaf 38) (.leaf 31) (.leaf 40))) (.node (.node (.leaf 45) (.leaf 26) (.leaf 41)) (.node (.leaf 46) (.leaf 27) (.leaf 73)) (.node (.leaf 61) (.leaf 22) (.leaf 80))))
          (.node (.node (.node (.leaf 57) (.leaf 43) (.leaf 31)) (.node (.leaf 43) (.leaf 25) (.leaf 50)) (.node (.leaf 53) (.leaf 18) (.leaf 79))) (.node (.node (.leaf 40) (.leaf 34) (.leaf 28)) (.node (.leaf 32) (.leaf 29) (.leaf 59)) (.node (.leaf 47) (.leaf 25) (.leaf 42))) (.node (.node (.leaf 48) (.leaf 38) (.leaf 23)) (.node (.leaf 32) (.leaf 32) (.leaf 56)) (.node (.leaf 52) (.leaf 16) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 39) (.leaf 61)) (.node (.leaf 31) (.leaf 34) (.leaf 54)) (.node (.leaf 54) (.leaf 25) (.leaf 63))) (.node (.node (.leaf 64) (.leaf 13) (.leaf 23)) (.node (.leaf 43) (.leaf 34) (.leaf 49)) (.node (.leaf 43) (.leaf 25) (.leaf 27))) (.node (.node (.leaf 40) (.leaf 34) (.leaf 52)) (.node (.leaf 34) (.leaf 12) (.leaf 47)) (.node (.leaf 39) (.leaf 34) (.leaf 52))))
          (.node (.node (.node (.leaf 43) (.leaf 36) (.leaf 58)) (.node (.leaf 34) (.leaf 41) (.leaf 47)) (.node (.leaf 47) (.leaf 29) (.leaf 75))) (.node (.node (.leaf 25) (.leaf 34) (.leaf 33)) (.node (.leaf 31) (.leaf 36) (.leaf 45)) (.node (.leaf 41) (.leaf 44) (.leaf 50))) (.node (.node (.leaf 72) (.leaf 26) (.leaf 52)) (.node (.leaf 32) (.leaf 20) (.leaf 57)) (.node (.leaf 61) (.leaf 7) (.leaf 80))))
          (.node (.node (.node (.leaf 57) (.leaf 54) (.leaf 55)) (.node (.leaf 57) (.leaf 41) (.leaf 59)) (.node (.leaf 80) (.leaf 14) (.leaf 67))) (.node (.node (.leaf 34) (.leaf 18) (.leaf 29)) (.node (.leaf 32) (.leaf 6) (.leaf 62)) (.node (.leaf 40) (.leaf 34) (.leaf 39))) (.node (.node (.leaf 43) (.leaf 56) (.leaf 44)) (.node (.leaf 41) (.leaf 18) (.leaf 68)) (.node (.leaf 54) (.leaf 22) (.leaf 66)))))
        (.node
          (.node (.node (.node (.leaf 55) (.leaf 50) (.leaf 72)) (.node (.leaf 41) (.leaf 22) (.leaf 68)) (.node (.leaf 62) (.leaf 13) (.leaf 63))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 25)) (.node (.leaf 52) (.leaf 43) (.leaf 41)) (.node (.leaf 49) (.leaf 21) (.leaf 38))) (.node (.node (.leaf 66) (.leaf 47) (.leaf 22)) (.node (.leaf 59) (.leaf 21) (.leaf 63)) (.node (.leaf 45) (.leaf 23) (.leaf 57))))
          (.node (.node (.node (.leaf 34) (.leaf 41) (.leaf 35)) (.node (.leaf 43) (.leaf 43) (.leaf 43)) (.node (.leaf 61) (.leaf 34) (.leaf 68))) (.node (.node (.leaf 43) (.leaf 43) (.leaf 32)) (.node (.leaf 58) (.leaf 34) (.leaf 52)) (.node (.leaf 63) (.leaf 36) (.leaf 53))) (.node (.node (.leaf 68) (.leaf 34) (.leaf 43)) (.node (.leaf 36) (.leaf 18) (.leaf 63)) (.node (.leaf 50) (.leaf 16) (.leaf 61))))
          (.node (.node (.node (.leaf 46) (.leaf 44) (.leaf 43)) (.node (.leaf 44) (.leaf 25) (.leaf 53)) (.node (.leaf 59) (.leaf 17) (.leaf 49))) (.node (.node (.leaf 37) (.leaf 18) (.leaf 40)) (.node (.leaf 45) (.leaf 24) (.leaf 70)) (.node (.leaf 62) (.leaf 25) (.leaf 50))) (.node (.node (.leaf 47) (.leaf 25) (.leaf 36)) (.node (.leaf 34) (.leaf 18) (.leaf 53)) (.node (.leaf 79) (.leaf 16) (.leaf 72)))))
        (.node
          (.node (.node (.node (.leaf 61) (.leaf 42) (.leaf 41)) (.node (.leaf 22) (.leaf 33) (.leaf 41)) (.node (.leaf 49) (.leaf 18) (.leaf 42))) (.node (.node (.leaf 43) (.leaf 15) (.leaf 25)) (.node (.leaf 55) (.leaf 45) (.leaf 61)) (.node (.leaf 49) (.leaf 9) (.leaf 36))) (.node (.node (.leaf 70) (.leaf 32) (.leaf 45)) (.node (.leaf 34) (.leaf 39) (.leaf 61)) (.node (.leaf 45) (.leaf 14) (.leaf 54))))
          (.node (.node (.node (.leaf 35) (.leaf 26) (.leaf 34)) (.node (.leaf 36) (.leaf 43) (.leaf 43)) (.node (.leaf 62) (.leaf 24) (.leaf 80))) (.node (.node (.leaf 36) (.leaf 34) (.leaf 36)) (.node (.leaf 45) (.leaf 24) (.leaf 67)) (.node (.leaf 41) (.leaf 32) (.leaf 45))) (.node (.node (.leaf 50) (.leaf 25) (.leaf 24)) (.node (.leaf 34) (.leaf 23) (.leaf 79)) (.node (.leaf 59) (.leaf 11) (.leaf 80))))
          (.node (.node (.node (.leaf 59) (.leaf 36) (.leaf 34)) (.node (.leaf 43) (.leaf 27) (.leaf 38)) (.node (.leaf 62) (.leaf 14) (.leaf 63))) (.node (.node (.leaf 45) (.leaf 31) (.leaf 38)) (.node (.leaf 25) (.leaf 34) (.leaf 52)) (.node (.leaf 62) (.leaf 23) (.leaf 34))) (.node (.node (.leaf 61) (.leaf 41) (.leaf 34)) (.node (.leaf 27) (.leaf 25) (.leaf 63)) (.node (.leaf 80) (.leaf 16) (.leaf 80)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 47) (.leaf 31) (.leaf 38)) (.node (.leaf 52) (.leaf 29) (.leaf 53)) (.node (.leaf 54) (.leaf 11) (.leaf 52))) (.node (.node (.leaf 45) (.leaf 16) (.leaf 34)) (.node (.leaf 33) (.leaf 32) (.leaf 70)) (.node (.leaf 42) (.leaf 23) (.leaf 43))) (.node (.node (.leaf 38) (.leaf 48) (.leaf 44)) (.node (.leaf 34) (.leaf 32) (.leaf 58)) (.node (.leaf 40) (.leaf 45) (.leaf 43))))
          (.node (.node (.node (.leaf 39) (.leaf 30) (.leaf 45)) (.node (.leaf 36) (.leaf 36) (.leaf 52)) (.node (.leaf 51) (.leaf 32) (.leaf 61))) (.node (.node (.leaf 26) (.leaf 32) (.leaf 41)) (.node (.leaf 32) (.leaf 40) (.leaf 46)) (.node (.leaf 43) (.leaf 44) (.leaf 61))) (.node (.node (.leaf 64) (.leaf 25) (.leaf 52)) (.node (.leaf 31) (.leaf 25) (.leaf 59)) (.node (.leaf 55) (.leaf 25) (.leaf 71))))
          (.node (.node (.node (.leaf 52) (.leaf 59) (.leaf 52)) (.node (.leaf 34) (.leaf 27) (.leaf 45)) (.node (.leaf 68) (.leaf 11) (.leaf 52))) (.node (.node (.leaf 40) (.leaf 28) (.leaf 46)) (.node (.leaf 43) (.leaf 25) (.leaf 80)) (.node (.leaf 41) (.leaf 11) (.leaf 52))) (.node (.node (.leaf 43) (.leaf 52) (.leaf 25)) (.node (.leaf 43) (.leaf 7) (.leaf 64)) (.node (.leaf 59) (.leaf 30) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 61) (.leaf 54)) (.node (.leaf 43) (.leaf 36) (.leaf 45)) (.node (.leaf 79) (.leaf 27) (.leaf 62))) (.node (.node (.leaf 52) (.leaf 27) (.leaf 34)) (.node (.leaf 45) (.leaf 20) (.leaf 36)) (.node (.leaf 48) (.leaf 25) (.leaf 45))) (.node (.node (.leaf 45) (.leaf 50) (.leaf 27)) (.node (.leaf 52) (.leaf 18) (.leaf 54)) (.node (.leaf 61) (.leaf 36) (.leaf 61))))
          (.node (.node (.node (.leaf 43) (.leaf 44) (.leaf 51)) (.node (.leaf 32) (.leaf 33) (.leaf 46)) (.node (.leaf 52) (.leaf 16) (.leaf 64))) (.node (.node (.leaf 40) (.leaf 36) (.leaf 43)) (.node (.leaf 50) (.leaf 33) (.leaf 47)) (.node (.leaf 52) (.leaf 21) (.leaf 79))) (.node (.node (.leaf 63) (.leaf 20) (.leaf 38)) (.node (.leaf 45) (.leaf 16) (.leaf 67)) (.node (.leaf 43) (.leaf 7) (.leaf 74))))
          (.node (.node (.node (.leaf 51) (.leaf 49) (.leaf 31)) (.node (.leaf 52) (.leaf 27) (.leaf 61)) (.node (.leaf 62) (.leaf 19) (.leaf 54))) (.node (.node (.leaf 43) (.leaf 31) (.leaf 37)) (.node (.leaf 32) (.leaf 11) (.leaf 70)) (.node (.leaf 52) (.leaf 34) (.leaf 36))) (.node (.node (.leaf 40) (.leaf 41) (.leaf 34)) (.node (.leaf 50) (.leaf 27) (.leaf 52)) (.node (.leaf 73) (.leaf 16) (.leaf 58)))))
        (.node
          (.node (.node (.node (.leaf 59) (.leaf 35) (.leaf 37)) (.node (.leaf 29) (.leaf 52) (.leaf 52)) (.node (.leaf 70) (.leaf 27) (.leaf 67))) (.node (.node (.leaf 31) (.leaf 31) (.leaf 30)) (.node (.leaf 61) (.leaf 43) (.leaf 52)) (.node (.leaf 50) (.leaf 12) (.leaf 33))) (.node (.node (.leaf 53) (.leaf 42) (.leaf 34)) (.node (.leaf 41) (.leaf 26) (.leaf 58)) (.node (.leaf 52) (.leaf 16) (.leaf 63))))
          (.node (.node (.node (.leaf 59) (.leaf 31) (.leaf 35)) (.node (.leaf 27) (.leaf 59) (.leaf 49)) (.node (.leaf 54) (.leaf 11) (.leaf 77))) (.node (.node (.leaf 33) (.leaf 22) (.leaf 21)) (.node (.leaf 61) (.leaf 16) (.leaf 61)) (.node (.leaf 54) (.leaf 32) (.leaf 50))) (.node (.node (.leaf 47) (.leaf 50) (.leaf 43)) (.node (.leaf 35) (.leaf 16) (.leaf 68)) (.node (.leaf 45) (.leaf 20) (.leaf 58))))
          (.node (.node (.node (.leaf 70) (.leaf 34) (.leaf 28)) (.node (.leaf 52) (.leaf 40) (.leaf 61)) (.node (.leaf 80) (.leaf 22) (.leaf 79))) (.node (.node (.leaf 50) (.leaf 41) (.leaf 45)) (.node (.leaf 34) (.leaf 22) (.leaf 51)) (.node (.leaf 50) (.leaf 44) (.leaf 50))) (.node (.node (.leaf 42) (.leaf 43) (.leaf 34)) (.node (.leaf 58) (.leaf 16) (.leaf 70)) (.node (.leaf 61) (.leaf 16) (.leaf 79))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 34) (.leaf 47)) (.node (.leaf 24) (.leaf 32) (.leaf 34)) (.node (.leaf 57) (.leaf 18) (.leaf 47))) (.node (.node (.leaf 54) (.leaf 25) (.leaf 25)) (.node (.leaf 55) (.leaf 30) (.leaf 40)) (.node (.leaf 43) (.leaf 11) (.leaf 31))) (.node (.node (.leaf 43) (.leaf 34) (.leaf 52)) (.node (.leaf 43) (.leaf 25) (.leaf 73)) (.node (.leaf 45) (.leaf 25) (.leaf 35))))
          (.node (.node (.node (.leaf 44) (.leaf 39) (.leaf 52)) (.node (.leaf 50) (.leaf 35) (.leaf 54)) (.node (.leaf 52) (.leaf 34) (.leaf 59))) (.node (.node (.leaf 36) (.leaf 29) (.leaf 30)) (.node (.leaf 35) (.leaf 17) (.leaf 45)) (.node (.leaf 50) (.leaf 29) (.leaf 52))) (.node (.node (.leaf 61) (.leaf 34) (.leaf 70)) (.node (.leaf 21) (.leaf 27) (.leaf 70)) (.node (.leaf 61) (.leaf 25) (.leaf 80))))
          (.node (.node (.node (.leaf 43) (.leaf 43) (.leaf 29)) (.node (.leaf 43) (.leaf 34) (.leaf 42)) (.node (.leaf 70) (.leaf 27) (.leaf 80))) (.node (.node (.leaf 24) (.leaf 25) (.leaf 42)) (.node (.leaf 49) (.leaf 34) (.leaf 70)) (.node (.leaf 41) (.leaf 17) (.leaf 43))) (.node (.node (.leaf 48) (.leaf 38) (.leaf 31)) (.node (.leaf 52) (.leaf 17) (.leaf 63)) (.node (.leaf 56) (.leaf 14) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 52) (.leaf 55)) (.node (.leaf 43) (.leaf 36) (.leaf 54)) (.node (.leaf 80) (.leaf 12) (.leaf 53))) (.node (.node (.leaf 38) (.leaf 41) (.leaf 23)) (.node (.leaf 44) (.leaf 41) (.leaf 43)) (.node (.leaf 36) (.leaf 27) (.leaf 41))) (.node (.node (.leaf 61) (.leaf 51) (.leaf 26)) (.node (.leaf 40) (.leaf 34) (.leaf 64)) (.node (.leaf 38) (.leaf 22) (.leaf 45))))
          (.node (.node (.node (.leaf 43) (.leaf 36) (.leaf 39)) (.node (.leaf 40) (.leaf 41) (.leaf 47)) (.node (.leaf 49) (.leaf 34) (.leaf 79))) (.node (.node (.leaf 28) (.leaf 44) (.leaf 26)) (.node (.leaf 48) (.leaf 24) (.leaf 61)) (.node (.leaf 38) (.leaf 18) (.leaf 50))) (.node (.node (.leaf 52) (.leaf 26) (.leaf 31)) (.node (.leaf 22) (.leaf 9) (.leaf 59)) (.node (.leaf 61) (.leaf 11) (.leaf 58))))
          (.node (.node (.node (.leaf 40) (.leaf 62) (.leaf 41)) (.node (.leaf 62) (.leaf 34) (.leaf 52)) (.node (.leaf 62) (.leaf 16) (.leaf 59))) (.node (.node (.leaf 34) (.leaf 16) (.leaf 27)) (.node (.leaf 34) (.leaf 16) (.leaf 47)) (.node (.leaf 52) (.leaf 26) (.leaf 52))) (.node (.node (.leaf 39) (.leaf 36) (.leaf 50)) (.node (.leaf 33) (.leaf 16) (.leaf 67)) (.node (.leaf 56) (.leaf 21) (.leaf 61)))))
        (.node
          (.node (.node (.node (.leaf 47) (.leaf 50) (.leaf 42)) (.node (.leaf 25) (.leaf 32) (.leaf 43)) (.node (.leaf 53) (.leaf 16) (.leaf 63))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 52)) (.node (.leaf 47) (.leaf 43) (.leaf 41)) (.node (.leaf 51) (.leaf 34) (.leaf 43))) (.node (.node (.leaf 61) (.leaf 45) (.leaf 39)) (.node (.leaf 57) (.leaf 25) (.leaf 53)) (.node (.leaf 45) (.leaf 23) (.leaf 63))))
          (.node (.node (.node (.leaf 45) (.leaf 30) (.leaf 34)) (.node (.leaf 34) (.leaf 43) (.leaf 36)) (.node (.leaf 61) (.leaf 18) (.leaf 77))) (.node (.node (.leaf 50) (.leaf 20) (.leaf 32)) (.node (.leaf 38) (.leaf 34) (.leaf 56)) (.node (.leaf 50) (.leaf 43) (.leaf 50))) (.node (.node (.leaf 52) (.leaf 34) (.leaf 31)) (.node (.leaf 36) (.leaf 10) (.leaf 79)) (.node (.leaf 49) (.leaf 16) (.leaf 65))))
          (.node (.node (.node (.leaf 60) (.leaf 44) (.leaf 34)) (.node (.leaf 41) (.leaf 13) (.leaf 45)) (.node (.leaf 70) (.leaf 20) (.leaf 73))) (.node (.node (.leaf 49) (.leaf 34) (.leaf 26)) (.node (.leaf 34) (.leaf 15) (.leaf 59)) (.node (.leaf 59) (.leaf 34) (.leaf 43))) (.node (.node (.leaf 45) (.leaf 43) (.leaf 23)) (.node (.leaf 34) (.leaf 34) (.leaf 61)) (.node (.leaf 54) (.leaf 23) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 61) (.leaf 31) (.leaf 63)) (.node (.leaf 43) (.leaf 25) (.leaf 41)) (.node (.leaf 62) (.leaf 34) (.leaf 52))) (.node (.node (.leaf 63) (.leaf 23) (.leaf 32)) (.node (.leaf 52) (.leaf 30) (.leaf 61)) (.node (.leaf 47) (.leaf 23) (.leaf 32))) (.node (.node (.leaf 50) (.leaf 34) (.leaf 36)) (.node (.leaf 41) (.leaf 17) (.leaf 61)) (.node (.leaf 41) (.leaf 30) (.leaf 56))))
          (.node (.node (.node (.leaf 35) (.leaf 43) (.leaf 54)) (.node (.leaf 37) (.leaf 43) (.leaf 55)) (.node (.leaf 48) (.leaf 21) (.leaf 70))) (.node (.node (.leaf 36) (.leaf 44) (.leaf 34)) (.node (.leaf 43) (.leaf 43) (.leaf 52)) (.node (.leaf 34) (.leaf 35) (.leaf 52))) (.node (.node (.leaf 79) (.leaf 32) (.leaf 41)) (.node (.leaf 34) (.leaf 14) (.leaf 60)) (.node (.leaf 53) (.leaf 8) (.leaf 78))))
          (.node (.node (.node (.leaf 44) (.leaf 52) (.leaf 40)) (.node (.leaf 43) (.leaf 45) (.leaf 53)) (.node (.leaf 79) (.leaf 23) (.leaf 65))) (.node (.node (.leaf 26) (.leaf 30) (.leaf 34)) (.node (.leaf 34) (.leaf 16) (.leaf 64)) (.node (.leaf 43) (.leaf 25) (.leaf 61))) (.node (.node (.leaf 45) (.leaf 43) (.leaf 44)) (.node (.leaf 35) (.leaf 29) (.leaf 56)) (.node (.leaf 68) (.leaf 32) (.leaf 69)))))
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 52) (.leaf 73)) (.node (.leaf 36) (.leaf 29) (.leaf 63)) (.node (.leaf 61) (.leaf 15) (.leaf 67))) (.node (.node (.leaf 29) (.leaf 27) (.leaf 36)) (.node (.leaf 50) (.leaf 28) (.leaf 50)) (.node (.leaf 61) (.leaf 14) (.leaf 45))) (.node (.node (.leaf 59) (.leaf 57) (.leaf 32)) (.node (.leaf 44) (.leaf 11) (.leaf 52)) (.node (.leaf 41) (.leaf 13) (.leaf 47))))
          (.node (.node (.node (.leaf 26) (.leaf 29) (.leaf 33)) (.node (.leaf 45) (.leaf 28) (.leaf 56)) (.node (.leaf 50) (.leaf 19) (.leaf 62))) (.node (.node (.leaf 43) (.leaf 28) (.leaf 22)) (.node (.leaf 61) (.leaf 25) (.leaf 60)) (.node (.leaf 52) (.leaf 37) (.leaf 61))) (.node (.node (.leaf 80) (.leaf 24) (.leaf 50)) (.node (.leaf 43) (.leaf 25) (.leaf 66)) (.node (.leaf 43) (.leaf 0) (.leaf 56))))
          (.node (.node (.node (.leaf 54) (.leaf 44) (.leaf 39)) (.node (.leaf 45) (.leaf 36) (.leaf 61)) (.node (.leaf 62) (.leaf 21) (.leaf 58))) (.node (.node (.leaf 42) (.leaf 17) (.leaf 28)) (.node (.leaf 50) (.leaf 23) (.leaf 68)) (.node (.leaf 62) (.leaf 36) (.leaf 40))) (.node (.node (.leaf 40) (.leaf 33) (.leaf 39)) (.node (.leaf 34) (.leaf 16) (.leaf 47)) (.node (.leaf 61) (.leaf 25) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 42) (.leaf 36) (.leaf 47)) (.node (.leaf 27) (.leaf 33) (.leaf 37)) (.node (.leaf 61) (.leaf 14) (.leaf 47))) (.node (.node (.leaf 29) (.leaf 27) (.leaf 20)) (.node (.leaf 62) (.leaf 52) (.leaf 43)) (.node (.leaf 62) (.leaf 7) (.leaf 28))) (.node (.node (.leaf 55) (.leaf 50) (.leaf 25)) (.node (.leaf 52) (.leaf 34) (.leaf 48)) (.node (.leaf 43) (.leaf 19) (.leaf 44))))
          (.node (.node (.node (.leaf 43) (.leaf 32) (.leaf 47)) (.node (.leaf 40) (.leaf 62) (.leaf 43)) (.node (.leaf 59) (.leaf 23) (.leaf 80))) (.node (.node (.leaf 59) (.leaf 21) (.leaf 27)) (.node (.leaf 31) (.leaf 23) (.leaf 77)) (.node (.leaf 43) (.leaf 35) (.leaf 43))) (.node (.node (.leaf 59) (.leaf 43) (.leaf 32)) (.node (.leaf 31) (.leaf 23) (.leaf 75)) (.node (.leaf 53) (.leaf 10) (.leaf 70))))
          (.node (.node (.node (.leaf 50) (.leaf 44) (.leaf 34)) (.node (.leaf 52) (.leaf 43) (.leaf 42)) (.node (.leaf 67) (.leaf 7) (.leaf 56))) (.node (.node (.leaf 43) (.leaf 44) (.leaf 30)) (.node (.leaf 37) (.leaf 18) (.leaf 46)) (.node (.leaf 56) (.leaf 18) (.leaf 36))) (.node (.node (.leaf 61) (.leaf 31) (.leaf 26)) (.node (.leaf 43) (.leaf 17) (.leaf 72)) (.node (.leaf 63) (.leaf 15) (.leaf 76)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 34) (.leaf 42)) (.node (.leaf 40) (.leaf 22) (.leaf 39)) (.node (.leaf 54) (.leaf 14) (.leaf 48))) (.node (.node (.leaf 52) (.leaf 39) (.leaf 31)) (.node (.leaf 52) (.leaf 22) (.leaf 48)) (.node (.leaf 50) (.leaf 23) (.leaf 30))) (.node (.node (.leaf 40) (.leaf 34) (.leaf 41)) (.node (.leaf 41) (.leaf 46) (.leaf 54)) (.node (.leaf 56) (.leaf 28) (.leaf 50))))
          (.node (.node (.node (.leaf 38) (.leaf 34) (.leaf 35)) (.node (.leaf 43) (.leaf 34) (.leaf 57)) (.node (.leaf 52) (.leaf 44) (.leaf 70))) (.node (.node (.leaf 32) (.leaf 22) (.leaf 32)) (.node (.leaf 35) (.leaf 31) (.leaf 44)) (.node (.leaf 43) (.leaf 36) (.leaf 52))) (.node (.node (.leaf 70) (.leaf 30) (.leaf 46)) (.node (.leaf 32) (.leaf 20) (.leaf 66)) (.node (.leaf 61) (.leaf 31) (.leaf 62))))
          (.node (.node (.node (.leaf 45) (.leaf 54) (.leaf 42)) (.node (.leaf 31) (.leaf 25) (.leaf 46)) (.node (.leaf 68) (.leaf 18) (.leaf 54))) (.node (.node (.leaf 38) (.leaf 25) (.leaf 45)) (.node (.leaf 34) (.leaf 25) (.leaf 62)) (.node (.leaf 41) (.leaf 22) (.leaf 58))) (.node (.node (.leaf 52) (.leaf 41) (.leaf 38)) (.node (.leaf 59) (.leaf 9) (.leaf 68)) (.node (.leaf 52) (.leaf 25) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 52) (.leaf 46)) (.node (.leaf 33) (.leaf 28) (.leaf 52)) (.node (.leaf 59) (.leaf 25) (.leaf 61))) (.node (.node (.leaf 54) (.leaf 34) (.leaf 21)) (.node (.leaf 40) (.leaf 34) (.leaf 38)) (.node (.leaf 52) (.leaf 25) (.leaf 45))) (.node (.node (.leaf 45) (.leaf 43) (.leaf 43)) (.node (.leaf 44) (.leaf 17) (.leaf 68)) (.node (.leaf 63) (.leaf 27) (.leaf 61))))
          (.node (.node (.node (.leaf 41) (.leaf 44) (.leaf 52)) (.node (.leaf 50) (.leaf 34) (.leaf 56)) (.node (.leaf 51) (.leaf 20) (.leaf 69))) (.node (.node (.leaf 31) (.leaf 34) (.leaf 26)) (.node (.leaf 42) (.leaf 25) (.leaf 61)) (.node (.leaf 58) (.leaf 27) (.leaf 59))) (.node (.node (.leaf 61) (.leaf 18) (.leaf 59)) (.node (.leaf 52) (.leaf 15) (.leaf 77)) (.node (.leaf 45) (.leaf 9) (.leaf 62))))
          (.node (.node (.node (.leaf 57) (.leaf 62) (.leaf 52)) (.node (.leaf 54) (.leaf 26) (.leaf 56)) (.node (.leaf 54) (.leaf 34) (.leaf 68))) (.node (.node (.leaf 39) (.leaf 22) (.leaf 38)) (.node (.leaf 55) (.leaf 20) (.leaf 58)) (.node (.leaf 41) (.leaf 34) (.leaf 47))) (.node (.node (.leaf 41) (.leaf 22) (.leaf 31)) (.node (.leaf 48) (.leaf 16) (.leaf 51)) (.node (.leaf 77) (.leaf 17) (.leaf 61)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 37) (.leaf 55)) (.node (.leaf 34) (.leaf 43) (.leaf 54)) (.node (.leaf 55) (.leaf 16) (.leaf 47))) (.node (.node (.leaf 39) (.leaf 34) (.leaf 35)) (.node (.leaf 52) (.leaf 41) (.leaf 47)) (.node (.leaf 43) (.leaf 15) (.leaf 29))) (.node (.node (.leaf 61) (.leaf 50) (.leaf 34)) (.node (.leaf 40) (.leaf 26) (.leaf 61)) (.node (.leaf 41) (.leaf 16) (.leaf 72))))
          (.node (.node (.node (.leaf 43) (.leaf 43) (.leaf 33)) (.node (.leaf 32) (.leaf 52) (.leaf 41)) (.node (.leaf 49) (.leaf 20) (.leaf 73))) (.node (.node (.leaf 37) (.leaf 34) (.leaf 17)) (.node (.leaf 48) (.leaf 14) (.leaf 61)) (.node (.leaf 37) (.leaf 34) (.leaf 33))) (.node (.node (.leaf 54) (.leaf 43) (.leaf 30)) (.node (.leaf 32) (.leaf 34) (.leaf 72)) (.node (.leaf 46) (.leaf 16) (.leaf 62))))
          (.node (.node (.node (.leaf 66) (.leaf 45) (.leaf 41)) (.node (.leaf 38) (.leaf 26) (.leaf 42)) (.node (.leaf 64) (.leaf 20) (.leaf 61))) (.node (.node (.leaf 26) (.leaf 23) (.leaf 43)) (.node (.leaf 36) (.leaf 25) (.leaf 47)) (.node (.leaf 57) (.leaf 19) (.leaf 37))) (.node (.node (.leaf 38) (.leaf 30) (.leaf 25)) (.node (.leaf 43) (.leaf 14) (.leaf 79)) (.node (.leaf 63) (.leaf 21) (.leaf 67))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 31) (.leaf 59)) (.node (.leaf 28) (.leaf 34) (.leaf 45)) (.node (.leaf 59) (.leaf 20) (.leaf 61))) (.node (.node (.leaf 37) (.leaf 14) (.leaf 20)) (.node (.leaf 40) (.leaf 23) (.leaf 38)) (.node (.leaf 50) (.leaf 14) (.leaf 45))) (.node (.node (.leaf 61) (.leaf 29) (.leaf 54)) (.node (.leaf 46) (.leaf 34) (.leaf 63)) (.node (.leaf 52) (.leaf 24) (.leaf 45))))
          (.node (.node (.node (.leaf 33) (.leaf 34) (.leaf 49)) (.node (.leaf 34) (.leaf 36) (.leaf 51)) (.node (.leaf 61) (.leaf 36) (.leaf 53))) (.node (.node (.leaf 43) (.leaf 31) (.leaf 27)) (.node (.leaf 38) (.leaf 25) (.leaf 52)) (.node (.leaf 43) (.leaf 37) (.leaf 45))) (.node (.node (.leaf 56) (.leaf 30) (.leaf 47)) (.node (.leaf 24) (.leaf 27) (.leaf 73)) (.node (.leaf 57) (.leaf 28) (.leaf 76))))
          (.node (.node (.node (.leaf 43) (.leaf 35) (.leaf 34)) (.node (.leaf 41) (.leaf 30) (.leaf 50)) (.node (.leaf 62) (.leaf 13) (.leaf 63))) (.node (.node (.leaf 27) (.leaf 25) (.leaf 37)) (.node (.leaf 29) (.leaf 25) (.leaf 70)) (.node (.leaf 57) (.leaf 13) (.leaf 50))) (.node (.node (.leaf 45) (.leaf 43) (.leaf 36)) (.node (.leaf 45) (.leaf 16) (.leaf 67)) (.node (.leaf 56) (.leaf 23) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 54) (.leaf 44) (.leaf 48)) (.node (.leaf 50) (.leaf 48) (.leaf 39)) (.node (.leaf 66) (.leaf 25) (.leaf 52))) (.node (.node (.leaf 50) (.leaf 45) (.leaf 18)) (.node (.leaf 45) (.leaf 28) (.leaf 61)) (.node (.leaf 32) (.leaf 27) (.leaf 37))) (.node (.node (.leaf 48) (.leaf 61) (.leaf 36)) (.node (.leaf 43) (.leaf 25) (.leaf 63)) (.node (.leaf 44) (.leaf 16) (.leaf 50))))
          (.node (.node (.node (.leaf 28) (.leaf 44) (.leaf 42)) (.node (.leaf 49) (.leaf 32) (.leaf 38)) (.node (.leaf 62) (.leaf 25) (.leaf 69))) (.node (.node (.leaf 36) (.leaf 44) (.leaf 23)) (.node (.leaf 45) (.leaf 29) (.leaf 56)) (.node (.leaf 61) (.leaf 15) (.leaf 61))) (.node (.node (.leaf 54) (.leaf 22) (.leaf 37)) (.node (.leaf 34) (.leaf 8) (.leaf 68)) (.node (.leaf 43) (.leaf 13) (.leaf 68))))
          (.node (.node (.node (.leaf 59) (.leaf 50) (.leaf 22)) (.node (.leaf 62) (.leaf 25) (.leaf 53)) (.node (.leaf 62) (.leaf 25) (.leaf 52))) (.node (.node (.leaf 34) (.leaf 30) (.leaf 32)) (.node (.leaf 36) (.leaf 25) (.leaf 54)) (.node (.leaf 46) (.leaf 32) (.leaf 61))) (.node (.node (.leaf 41) (.leaf 25) (.leaf 31)) (.node (.leaf 43) (.leaf 25) (.leaf 49)) (.node (.leaf 75) (.leaf 32) (.leaf 57)))))
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 52) (.leaf 39)) (.node (.leaf 34) (.leaf 35) (.leaf 50)) (.node (.leaf 61) (.leaf 9) (.leaf 65))) (.node (.node (.leaf 30) (.leaf 36) (.leaf 36)) (.node (.leaf 50) (.leaf 52) (.leaf 50)) (.node (.leaf 61) (.leaf 16) (.leaf 34))) (.node (.node (.leaf 53) (.leaf 43) (.leaf 32)) (.node (.leaf 44) (.leaf 36) (.leaf 42)) (.node (.leaf 41) (.leaf 25) (.leaf 58))))
          (.node (.node (.node (.leaf 52) (.leaf 34) (.leaf 34)) (.node (.leaf 27) (.leaf 43) (.leaf 37)) (.node (.leaf 62) (.leaf 25) (.leaf 65))) (.node (.node (.leaf 45) (.leaf 23) (.leaf 24)) (.node (.leaf 45) (.leaf 25) (.leaf 54)) (.node (.leaf 40) (.leaf 26) (.leaf 61))) (.node (.node (.leaf 64) (.leaf 20) (.leaf 43)) (.node (.leaf 46) (.leaf 10) (.leaf 80)) (.node (.leaf 56) (.leaf 4) (.leaf 72))))
          (.node (.node (.node (.leaf 54) (.leaf 44) (.leaf 34)) (.node (.leaf 29) (.leaf 21) (.leaf 45)) (.node (.leaf 70) (.leaf 7) (.leaf 77))) (.node (.node (.leaf 61) (.leaf 33) (.leaf 27)) (.node (.leaf 35) (.leaf 27) (.leaf 51)) (.node (.leaf 59) (.leaf 20) (.leaf 43))) (.node (.node (.leaf 41) (.leaf 31) (.leaf 26)) (.node (.leaf 27) (.leaf 31) (.leaf 63)) (.node (.leaf 46) (.leaf 16) (.leaf 73))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 44) (.leaf 52)) (.node (.leaf 43) (.leaf 32) (.leaf 61)) (.node (.leaf 61) (.leaf 19) (.leaf 60))) (.node (.node (.leaf 52) (.leaf 16) (.leaf 34)) (.node (.leaf 42) (.leaf 26) (.leaf 41)) (.node (.leaf 47) (.leaf 16) (.leaf 49))) (.node (.node (.leaf 43) (.leaf 50) (.leaf 50)) (.node (.leaf 45) (.leaf 11) (.leaf 52)) (.node (.leaf 38) (.leaf 26) (.leaf 52))))
          (.node (.node (.node (.leaf 37) (.leaf 32) (.leaf 70)) (.node (.leaf 42) (.leaf 62) (.leaf 56)) (.node (.leaf 52) (.leaf 27) (.leaf 68))) (.node (.node (.leaf 48) (.leaf 44) (.leaf 27)) (.node (.leaf 29) (.leaf 24) (.leaf 43)) (.node (.leaf 31) (.leaf 44) (.leaf 47))) (.node (.node (.leaf 61) (.leaf 25) (.leaf 38)) (.node (.leaf 32) (.leaf 41) (.leaf 61)) (.node (.leaf 53) (.leaf 13) (.leaf 71))))
          (.node (.node (.node (.leaf 43) (.leaf 49) (.leaf 50)) (.node (.leaf 29) (.leaf 43) (.leaf 61)) (.node (.leaf 75) (.leaf 22) (.leaf 63))) (.node (.node (.leaf 43) (.leaf 32) (.leaf 30)) (.node (.leaf 36) (.leaf 20) (.leaf 70)) (.node (.leaf 52) (.leaf 17) (.leaf 48))) (.node (.node (.leaf 43) (.leaf 43) (.leaf 36)) (.node (.leaf 43) (.leaf 20) (.leaf 52)) (.node (.leaf 53) (.leaf 41) (.leaf 67)))))
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 41) (.leaf 55)) (.node (.leaf 59) (.leaf 27) (.leaf 52)) (.node (.leaf 70) (.leaf 32) (.leaf 77))) (.node (.node (.leaf 31) (.leaf 40) (.leaf 43)) (.node (.leaf 59) (.leaf 39) (.leaf 43)) (.node (.leaf 50) (.leaf 37) (.leaf 45))) (.node (.node (.leaf 53) (.leaf 59) (.leaf 21)) (.node (.leaf 45) (.leaf 21) (.leaf 62)) (.node (.leaf 59) (.leaf 22) (.leaf 49))))
          (.node (.node (.node (.leaf 39) (.leaf 31) (.leaf 36)) (.node (.leaf 43) (.leaf 36) (.leaf 43)) (.node (.leaf 50) (.leaf 20) (.leaf 60))) (.node (.node (.leaf 34) (.leaf 39) (.leaf 32)) (.node (.leaf 61) (.leaf 18) (.leaf 61)) (.node (.leaf 54) (.leaf 22) (.leaf 48))) (.node (.node (.leaf 63) (.leaf 34) (.leaf 46)) (.node (.leaf 33) (.leaf 25) (.leaf 64)) (.node (.leaf 45) (.leaf 6) (.leaf 56))))
          (.node (.node (.node (.leaf 54) (.leaf 44) (.leaf 33)) (.node (.leaf 52) (.leaf 27) (.leaf 73)) (.node (.leaf 61) (.leaf 32) (.leaf 58))) (.node (.node (.leaf 34) (.leaf 14) (.leaf 43)) (.node (.leaf 45) (.leaf 10) (.leaf 72)) (.node (.leaf 51) (.leaf 27) (.leaf 38))) (.node (.node (.leaf 56) (.leaf 25) (.leaf 40)) (.node (.leaf 35) (.leaf 16) (.leaf 54)) (.node (.leaf 59) (.leaf 25) (.leaf 61)))))
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 43) (.leaf 43)) (.node (.leaf 32) (.leaf 35) (.leaf 41)) (.node (.leaf 53) (.leaf 9) (.leaf 45))) (.node (.node (.leaf 39) (.leaf 22) (.leaf 22)) (.node (.leaf 62) (.leaf 36) (.leaf 49)) (.node (.leaf 59) (.leaf 17) (.leaf 36))) (.node (.node (.leaf 61) (.leaf 28) (.leaf 32)) (.node (.leaf 43) (.leaf 34) (.leaf 67)) (.node (.leaf 43) (.leaf 27) (.leaf 61))))
          (.node (.node (.node (.leaf 52) (.leaf 34) (.leaf 52)) (.node (.leaf 34) (.leaf 43) (.leaf 36)) (.node (.leaf 53) (.leaf 11) (.leaf 80))) (.node (.node (.leaf 45) (.leaf 34) (.leaf 25)) (.node (.leaf 34) (.leaf 21) (.leaf 63)) (.node (.leaf 59) (.leaf 41) (.leaf 52))) (.node (.node (.leaf 52) (.leaf 41) (.leaf 49)) (.node (.leaf 29) (.leaf 16) (.leaf 77)) (.node (.leaf 61) (.leaf 15) (.leaf 79))))
          (.node (.node (.node (.leaf 52) (.leaf 43) (.leaf 52)) (.node (.leaf 54) (.leaf 38) (.leaf 50)) (.node (.leaf 70) (.leaf 14) (.leaf 77))) (.node (.node (.leaf 52) (.leaf 41) (.leaf 26)) (.node (.leaf 49) (.leaf 34) (.leaf 70)) (.node (.leaf 62) (.leaf 16) (.leaf 43))) (.node (.node (.leaf 63) (.leaf 43) (.leaf 43)) (.node (.leaf 41) (.leaf 34) (.leaf 79)) (.node (.leaf 72) (.leaf 23) (.leaf 80)))))))
def tropV10_t0 : TriTree := TriTree.node tropV10_0 tropV10_1 tropV10_2
def tropV10_t1 : TriTree := TriTree.node tropV10_3 tropV10_4 tropV10_5
def tropV10_t2 : TriTree := TriTree.node tropV10_6 tropV10_7 tropV10_8
/-- Certified `m = 10` (`19,683`-state) Tropical potential tree for `p/q = 9/20`. -/
def tropTree_m10 : TriTree := TriTree.node tropV10_t0 tropV10_t1 tropV10_t2
private def tropW10_0 : TriTree :=
  .node
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 40) (.leaf 29) (.leaf 39)) (.node (.leaf 31) (.leaf 27) (.leaf 42)) (.node (.leaf 47) (.leaf 21) (.leaf 52))) (.node (.node (.leaf 38) (.leaf 25) (.leaf 25)) (.node (.leaf 41) (.leaf 23) (.leaf 46)) (.node (.leaf 36) (.leaf 16) (.leaf 32))) (.node (.node (.leaf 45) (.leaf 28) (.leaf 34)) (.node (.leaf 32) (.leaf 19) (.leaf 47)) (.node (.leaf 43) (.leaf 36) (.leaf 43))))
          (.node (.node (.node (.leaf 24) (.leaf 34) (.leaf 39)) (.node (.leaf 39) (.leaf 43) (.leaf 41)) (.node (.leaf 48) (.leaf 19) (.leaf 58))) (.node (.node (.leaf 25) (.leaf 22) (.leaf 39)) (.node (.leaf 41) (.leaf 37) (.leaf 38)) (.node (.leaf 43) (.leaf 28) (.leaf 50))) (.node (.node (.leaf 77) (.leaf 20) (.leaf 50)) (.node (.leaf 32) (.leaf 19) (.leaf 59)) (.node (.leaf 74) (.leaf 16) (.leaf 69))))
          (.node (.node (.node (.leaf 41) (.leaf 59) (.leaf 30)) (.node (.leaf 32) (.leaf 22) (.leaf 50)) (.node (.leaf 75) (.leaf 16) (.leaf 49))) (.node (.node (.leaf 31) (.leaf 32) (.leaf 39)) (.node (.leaf 34) (.leaf 9) (.leaf 77)) (.node (.leaf 42) (.leaf 15) (.leaf 52))) (.node (.node (.leaf 39) (.leaf 32) (.leaf 25)) (.node (.leaf 40) (.leaf 16) (.leaf 75)) (.node (.leaf 46) (.leaf 25) (.leaf 76)))))
        (.node
          (.node (.node (.node (.leaf 34) (.leaf 50) (.leaf 68)) (.node (.leaf 29) (.leaf 36) (.leaf 38)) (.node (.leaf 68) (.leaf 32) (.leaf 50))) (.node (.node (.leaf 37) (.leaf 30) (.leaf 27)) (.node (.leaf 39) (.leaf 24) (.leaf 42)) (.node (.leaf 39) (.leaf 16) (.leaf 50))) (.node (.node (.leaf 40) (.leaf 41) (.leaf 23)) (.node (.leaf 54) (.leaf 13) (.leaf 53)) (.node (.leaf 48) (.leaf 25) (.leaf 59))))
          (.node (.node (.node (.leaf 29) (.leaf 37) (.leaf 41)) (.node (.leaf 26) (.leaf 34) (.leaf 51)) (.node (.leaf 52) (.leaf 12) (.leaf 77))) (.node (.node (.leaf 40) (.leaf 32) (.leaf 27)) (.node (.leaf 35) (.leaf 34) (.leaf 43)) (.node (.leaf 50) (.leaf 18) (.leaf 68))) (.node (.node (.leaf 61) (.leaf 25) (.leaf 40)) (.node (.leaf 32) (.leaf 10) (.leaf 70)) (.node (.leaf 44) (.leaf 12) (.leaf 59))))
          (.node (.node (.node (.leaf 52) (.leaf 62) (.leaf 41)) (.node (.leaf 37) (.leaf 25) (.leaf 50)) (.node (.leaf 66) (.leaf 20) (.leaf 53))) (.node (.node (.leaf 28) (.leaf 32) (.leaf 29)) (.node (.leaf 39) (.leaf 21) (.leaf 48)) (.node (.leaf 40) (.leaf 41) (.leaf 34))) (.node (.node (.leaf 46) (.leaf 20) (.leaf 26)) (.node (.leaf 41) (.leaf 16) (.leaf 59)) (.node (.leaf 62) (.leaf 12) (.leaf 68)))))
        (.node
          (.node (.node (.node (.leaf 55) (.leaf 33) (.leaf 48)) (.node (.leaf 32) (.leaf 56) (.leaf 37)) (.node (.leaf 61) (.leaf 13) (.leaf 61))) (.node (.node (.leaf 39) (.leaf 22) (.leaf 23)) (.node (.leaf 46) (.leaf 26) (.leaf 51)) (.node (.leaf 41) (.leaf 12) (.leaf 38))) (.node (.node (.leaf 57) (.leaf 50) (.leaf 36)) (.node (.leaf 41) (.leaf 32) (.leaf 50)) (.node (.leaf 38) (.leaf 23) (.leaf 68))))
          (.node (.node (.node (.leaf 45) (.leaf 39) (.leaf 29)) (.node (.leaf 26) (.leaf 44) (.leaf 40)) (.node (.leaf 59) (.leaf 21) (.leaf 79))) (.node (.node (.leaf 37) (.leaf 25) (.leaf 32)) (.node (.leaf 41) (.leaf 16) (.leaf 61)) (.node (.leaf 50) (.leaf 21) (.leaf 42))) (.node (.node (.leaf 50) (.leaf 28) (.leaf 31)) (.node (.leaf 34) (.leaf 16) (.leaf 70)) (.node (.leaf 52) (.leaf 21) (.leaf 57))))
          (.node (.node (.node (.leaf 59) (.leaf 41) (.leaf 32)) (.node (.leaf 50) (.leaf 27) (.leaf 43)) (.node (.leaf 77) (.leaf 7) (.leaf 59))) (.node (.node (.leaf 32) (.leaf 20) (.leaf 48)) (.node (.leaf 41) (.leaf 32) (.leaf 50)) (.node (.leaf 56) (.leaf 25) (.leaf 37))) (.node (.node (.leaf 40) (.leaf 24) (.leaf 21)) (.node (.leaf 37) (.leaf 16) (.leaf 73)) (.node (.leaf 55) (.leaf 21) (.leaf 68))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 41) (.leaf 41)) (.node (.leaf 34) (.leaf 25) (.leaf 39)) (.node (.leaf 51) (.leaf 18) (.leaf 48))) (.node (.node (.leaf 50) (.leaf 19) (.leaf 24)) (.node (.leaf 50) (.leaf 24) (.leaf 44)) (.node (.leaf 50) (.leaf 14) (.leaf 32))) (.node (.node (.leaf 40) (.leaf 32) (.leaf 37)) (.node (.leaf 35) (.leaf 12) (.leaf 52)) (.node (.leaf 47) (.leaf 23) (.leaf 42))))
          (.node (.node (.node (.leaf 27) (.leaf 34) (.leaf 59)) (.node (.leaf 33) (.leaf 32) (.leaf 45)) (.node (.leaf 52) (.leaf 36) (.leaf 60))) (.node (.node (.leaf 23) (.leaf 30) (.leaf 27)) (.node (.leaf 33) (.leaf 24) (.leaf 50)) (.node (.leaf 35) (.leaf 27) (.leaf 37))) (.node (.node (.leaf 64) (.leaf 25) (.leaf 54)) (.node (.leaf 23) (.leaf 27) (.leaf 59)) (.node (.leaf 50) (.leaf 14) (.leaf 80))))
          (.node (.node (.node (.leaf 33) (.leaf 39) (.leaf 29)) (.node (.leaf 30) (.leaf 23) (.leaf 48)) (.node (.leaf 62) (.leaf 23) (.leaf 68))) (.node (.node (.leaf 34) (.leaf 22) (.leaf 32)) (.node (.leaf 32) (.leaf 16) (.leaf 61)) (.node (.leaf 40) (.leaf 12) (.leaf 42))) (.node (.node (.leaf 43) (.leaf 26) (.leaf 27)) (.node (.leaf 43) (.leaf 12) (.leaf 59)) (.node (.leaf 45) (.leaf 9) (.leaf 68)))))
        (.node
          (.node (.node (.node (.leaf 37) (.leaf 35) (.leaf 45)) (.node (.leaf 35) (.leaf 34) (.leaf 50)) (.node (.leaf 68) (.leaf 21) (.leaf 52))) (.node (.node (.leaf 40) (.leaf 32) (.leaf 18)) (.node (.leaf 59) (.leaf 28) (.leaf 43)) (.node (.leaf 36) (.leaf 28) (.leaf 50))) (.node (.node (.leaf 54) (.leaf 37) (.leaf 39)) (.node (.leaf 43) (.leaf 15) (.leaf 63)) (.node (.leaf 38) (.leaf 32) (.leaf 47))))
          (.node (.node (.node (.leaf 39) (.leaf 39) (.leaf 35)) (.node (.leaf 50) (.leaf 46) (.leaf 45)) (.node (.leaf 59) (.leaf 32) (.leaf 80))) (.node (.node (.leaf 29) (.leaf 41) (.leaf 32)) (.node (.leaf 41) (.leaf 27) (.leaf 50)) (.node (.leaf 48) (.leaf 30) (.leaf 50))) (.node (.node (.leaf 44) (.leaf 32) (.leaf 34)) (.node (.leaf 21) (.leaf 9) (.leaf 57)) (.node (.leaf 43) (.leaf 2) (.leaf 59))))
          (.node (.node (.node (.leaf 42) (.leaf 46) (.leaf 30)) (.node (.leaf 47) (.leaf 24) (.leaf 52)) (.node (.leaf 62) (.leaf 21) (.leaf 46))) (.node (.node (.leaf 36) (.leaf 21) (.leaf 32)) (.node (.leaf 34) (.leaf 16) (.leaf 48)) (.node (.leaf 50) (.leaf 22) (.leaf 48))) (.node (.node (.leaf 36) (.leaf 24) (.leaf 39)) (.node (.leaf 34) (.leaf 14) (.leaf 47)) (.node (.leaf 59) (.leaf 30) (.leaf 51)))))
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 41) (.leaf 39)) (.node (.leaf 39) (.leaf 43) (.leaf 42)) (.node (.leaf 58) (.leaf 7) (.leaf 49))) (.node (.node (.leaf 31) (.leaf 25) (.leaf 47)) (.node (.leaf 48) (.leaf 50) (.leaf 34)) (.node (.leaf 41) (.leaf 14) (.leaf 33))) (.node (.node (.leaf 51) (.leaf 50) (.leaf 34)) (.node (.leaf 43) (.leaf 23) (.leaf 43)) (.node (.leaf 57) (.leaf 24) (.leaf 48))))
          (.node (.node (.node (.leaf 34) (.leaf 41) (.leaf 30)) (.node (.leaf 36) (.leaf 43) (.leaf 34)) (.node (.leaf 55) (.leaf 18) (.leaf 66))) (.node (.node (.leaf 50) (.leaf 32) (.leaf 25)) (.node (.leaf 38) (.leaf 25) (.leaf 44)) (.node (.leaf 33) (.leaf 31) (.leaf 37))) (.node (.node (.leaf 52) (.leaf 25) (.leaf 32)) (.node (.leaf 36) (.leaf 18) (.leaf 73)) (.node (.leaf 52) (.leaf 7) (.leaf 70))))
          (.node (.node (.node (.leaf 61) (.leaf 44) (.leaf 33)) (.node (.leaf 30) (.leaf 16) (.leaf 38)) (.node (.leaf 62) (.leaf 16) (.leaf 64))) (.node (.node (.leaf 37) (.leaf 30) (.leaf 23)) (.node (.leaf 22) (.leaf 21) (.leaf 54)) (.node (.leaf 50) (.leaf 25) (.leaf 36))) (.node (.node (.leaf 59) (.leaf 29) (.leaf 23)) (.node (.leaf 27) (.leaf 28) (.leaf 53)) (.node (.leaf 50) (.leaf 14) (.leaf 77))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 33) (.leaf 46)) (.node (.leaf 33) (.leaf 32) (.leaf 46)) (.node (.leaf 42) (.leaf 23) (.leaf 52))) (.node (.node (.leaf 54) (.leaf 16) (.leaf 25)) (.node (.leaf 36) (.leaf 32) (.leaf 48)) (.node (.leaf 50) (.leaf 12) (.leaf 29))) (.node (.node (.leaf 41) (.leaf 30) (.leaf 39)) (.node (.leaf 32) (.leaf 15) (.leaf 46)) (.node (.leaf 43) (.leaf 32) (.leaf 56))))
          (.node (.node (.node (.leaf 32) (.leaf 32) (.leaf 48)) (.node (.leaf 34) (.leaf 40) (.leaf 50)) (.node (.leaf 42) (.leaf 23) (.leaf 68))) (.node (.node (.leaf 28) (.leaf 32) (.leaf 32)) (.node (.leaf 34) (.leaf 23) (.leaf 50)) (.node (.leaf 36) (.leaf 37) (.leaf 46))) (.node (.node (.leaf 59) (.leaf 20) (.leaf 50)) (.node (.leaf 30) (.leaf 18) (.leaf 63)) (.node (.leaf 52) (.leaf 6) (.leaf 80))))
          (.node (.node (.node (.leaf 50) (.leaf 59) (.leaf 46)) (.node (.leaf 39) (.leaf 46) (.leaf 52)) (.node (.leaf 80) (.leaf 13) (.leaf 56))) (.node (.node (.leaf 39) (.leaf 21) (.leaf 34)) (.node (.leaf 29) (.leaf 9) (.leaf 55)) (.node (.leaf 41) (.leaf 30) (.leaf 41))) (.node (.node (.leaf 43) (.leaf 50) (.leaf 44)) (.node (.leaf 41) (.leaf 14) (.leaf 54)) (.node (.leaf 51) (.leaf 23) (.leaf 69)))))
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 41) (.leaf 57)) (.node (.leaf 38) (.leaf 19) (.leaf 55)) (.node (.leaf 56) (.leaf 11) (.leaf 59))) (.node (.node (.leaf 34) (.leaf 21) (.leaf 23)) (.node (.leaf 50) (.leaf 32) (.leaf 41)) (.node (.leaf 50) (.leaf 14) (.leaf 36))) (.node (.node (.leaf 57) (.leaf 47) (.leaf 23)) (.node (.leaf 52) (.leaf 15) (.leaf 57)) (.node (.leaf 41) (.leaf 16) (.leaf 59))))
          (.node (.node (.node (.leaf 39) (.leaf 34) (.leaf 35)) (.node (.leaf 50) (.leaf 33) (.leaf 45)) (.node (.leaf 51) (.leaf 21) (.leaf 58))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 38)) (.node (.leaf 59) (.leaf 21) (.leaf 50)) (.node (.leaf 52) (.leaf 23) (.leaf 50))) (.node (.node (.leaf 68) (.leaf 21) (.leaf 50)) (.node (.leaf 25) (.leaf 6) (.leaf 67)) (.node (.leaf 38) (.leaf 5) (.leaf 60))))
          (.node (.node (.node (.leaf 47) (.leaf 44) (.leaf 30)) (.node (.leaf 38) (.leaf 25) (.leaf 59)) (.node (.leaf 54) (.leaf 23) (.leaf 45))) (.node (.node (.leaf 34) (.leaf 17) (.leaf 25)) (.node (.leaf 50) (.leaf 23) (.leaf 60)) (.node (.leaf 57) (.leaf 30) (.leaf 39))) (.node (.node (.leaf 40) (.leaf 34) (.leaf 34)) (.node (.leaf 30) (.leaf 12) (.leaf 59)) (.node (.leaf 66) (.leaf 23) (.leaf 59)))))
        (.node
          (.node (.node (.node (.leaf 48) (.leaf 38) (.leaf 48)) (.node (.leaf 27) (.leaf 32) (.leaf 41)) (.node (.leaf 51) (.leaf 12) (.leaf 40))) (.node (.node (.leaf 32) (.leaf 14) (.leaf 23)) (.node (.leaf 52) (.leaf 50) (.leaf 50)) (.node (.leaf 49) (.leaf 9) (.leaf 34))) (.node (.node (.leaf 74) (.leaf 30) (.leaf 36)) (.node (.leaf 38) (.leaf 41) (.leaf 43)) (.node (.leaf 43) (.leaf 13) (.leaf 48))))
          (.node (.node (.node (.leaf 41) (.leaf 22) (.leaf 33)) (.node (.leaf 31) (.leaf 45) (.leaf 41)) (.node (.leaf 57) (.leaf 23) (.leaf 80))) (.node (.node (.leaf 29) (.leaf 24) (.leaf 28)) (.node (.leaf 36) (.leaf 25) (.leaf 68)) (.node (.leaf 40) (.leaf 41) (.leaf 42))) (.node (.node (.leaf 46) (.leaf 21) (.leaf 27)) (.node (.leaf 32) (.leaf 30) (.leaf 64)) (.node (.leaf 52) (.leaf 9) (.leaf 75))))
          (.node (.node (.node (.leaf 44) (.leaf 34) (.leaf 41)) (.node (.leaf 37) (.leaf 23) (.leaf 33)) (.node (.leaf 57) (.leaf 7) (.leaf 59))) (.node (.node (.leaf 39) (.leaf 32) (.leaf 32)) (.node (.leaf 30) (.leaf 18) (.leaf 59)) (.node (.leaf 62) (.leaf 23) (.leaf 34))) (.node (.node (.leaf 48) (.leaf 32) (.leaf 39)) (.node (.leaf 29) (.leaf 14) (.leaf 59)) (.node (.leaf 68) (.leaf 14) (.leaf 80)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 40) (.leaf 34) (.leaf 44)) (.node (.leaf 37) (.leaf 24) (.leaf 39)) (.node (.leaf 49) (.leaf 11) (.leaf 57))) (.node (.node (.leaf 50) (.leaf 24) (.leaf 32)) (.node (.leaf 37) (.leaf 21) (.leaf 65)) (.node (.leaf 41) (.leaf 30) (.leaf 34))) (.node (.node (.leaf 44) (.leaf 39) (.leaf 44)) (.node (.leaf 41) (.leaf 23) (.leaf 50)) (.node (.leaf 47) (.leaf 34) (.leaf 37))))
          (.node (.node (.node (.leaf 32) (.leaf 29) (.leaf 40)) (.node (.leaf 28) (.leaf 41) (.leaf 42)) (.node (.leaf 57) (.leaf 25) (.leaf 54))) (.node (.node (.leaf 25) (.leaf 21) (.leaf 36)) (.node (.leaf 41) (.leaf 30) (.leaf 43)) (.node (.leaf 34) (.leaf 39) (.leaf 59))) (.node (.node (.leaf 62) (.leaf 24) (.leaf 48)) (.node (.leaf 25) (.leaf 18) (.leaf 51)) (.node (.leaf 59) (.leaf 18) (.leaf 77))))
          (.node (.node (.node (.leaf 50) (.leaf 50) (.leaf 39)) (.node (.leaf 39) (.leaf 23) (.leaf 42)) (.node (.leaf 77) (.leaf 5) (.leaf 50))) (.node (.node (.leaf 41) (.leaf 23) (.leaf 48)) (.node (.leaf 41) (.leaf 13) (.leaf 70)) (.node (.leaf 43) (.leaf 8) (.leaf 50))) (.node (.node (.leaf 37) (.leaf 50) (.leaf 29)) (.node (.leaf 43) (.leaf 9) (.leaf 59)) (.node (.leaf 66) (.leaf 21) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 34) (.leaf 59) (.leaf 59)) (.node (.leaf 36) (.leaf 41) (.leaf 50)) (.node (.leaf 70) (.leaf 23) (.leaf 61))) (.node (.node (.leaf 50) (.leaf 23) (.leaf 24)) (.node (.leaf 39) (.leaf 26) (.leaf 43)) (.node (.leaf 39) (.leaf 17) (.leaf 37))) (.node (.node (.leaf 50) (.leaf 38) (.leaf 25)) (.node (.leaf 59) (.leaf 12) (.leaf 51)) (.node (.leaf 46) (.leaf 30) (.leaf 50))))
          (.node (.node (.node (.leaf 32) (.leaf 44) (.leaf 57)) (.node (.leaf 32) (.leaf 32) (.leaf 44)) (.node (.leaf 46) (.leaf 12) (.leaf 65))) (.node (.node (.leaf 34) (.leaf 30) (.leaf 33)) (.node (.leaf 39) (.leaf 39) (.leaf 50)) (.node (.leaf 41) (.leaf 27) (.leaf 68))) (.node (.node (.leaf 54) (.leaf 24) (.leaf 30)) (.node (.leaf 39) (.leaf 9) (.leaf 67)) (.node (.leaf 35) (.leaf 10) (.leaf 66))))
          (.node (.node (.node (.leaf 50) (.leaf 47) (.leaf 32)) (.node (.leaf 50) (.leaf 32) (.leaf 61)) (.node (.leaf 59) (.leaf 14) (.leaf 52))) (.node (.node (.leaf 32) (.leaf 38) (.leaf 41)) (.node (.leaf 30) (.leaf 12) (.leaf 68)) (.node (.leaf 50) (.leaf 41) (.leaf 33))) (.node (.node (.leaf 45) (.leaf 21) (.leaf 32)) (.node (.leaf 39) (.leaf 30) (.leaf 50)) (.node (.leaf 77) (.leaf 12) (.leaf 65)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 33) (.leaf 41)) (.node (.leaf 25) (.leaf 40) (.leaf 50)) (.node (.leaf 75) (.leaf 29) (.leaf 54))) (.node (.node (.leaf 27) (.leaf 32) (.leaf 32)) (.node (.leaf 62) (.leaf 29) (.leaf 52)) (.node (.leaf 38) (.leaf 25) (.leaf 42))) (.node (.node (.leaf 50) (.leaf 37) (.leaf 32)) (.node (.leaf 27) (.leaf 20) (.leaf 59)) (.node (.leaf 42) (.leaf 11) (.leaf 58))))
          (.node (.node (.node (.leaf 50) (.leaf 30) (.leaf 29)) (.node (.leaf 32) (.leaf 54) (.leaf 36)) (.node (.leaf 53) (.leaf 11) (.leaf 74))) (.node (.node (.leaf 39) (.leaf 20) (.leaf 16)) (.node (.leaf 43) (.leaf 19) (.leaf 50)) (.node (.leaf 51) (.leaf 22) (.leaf 41))) (.node (.node (.leaf 45) (.leaf 37) (.leaf 36)) (.node (.leaf 41) (.leaf 14) (.leaf 63)) (.node (.leaf 42) (.leaf 12) (.leaf 55))))
          (.node (.node (.node (.leaf 68) (.leaf 36) (.leaf 28)) (.node (.leaf 40) (.leaf 24) (.leaf 50)) (.node (.leaf 70) (.leaf 14) (.leaf 66))) (.node (.node (.leaf 34) (.leaf 21) (.leaf 34)) (.node (.leaf 41) (.leaf 23) (.leaf 51)) (.node (.leaf 50) (.leaf 32) (.leaf 45))) (.node (.node (.leaf 38) (.leaf 27) (.leaf 24)) (.node (.leaf 39) (.leaf 17) (.leaf 77)) (.node (.leaf 48) (.leaf 25) (.leaf 70))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 38) (.leaf 41) (.leaf 49)) (.node (.leaf 29) (.leaf 30) (.leaf 33)) (.node (.leaf 59) (.leaf 14) (.leaf 47))) (.node (.node (.leaf 48) (.leaf 23) (.leaf 23)) (.node (.leaf 48) (.leaf 18) (.leaf 43)) (.node (.leaf 37) (.leaf 7) (.leaf 34))) (.node (.node (.leaf 43) (.leaf 39) (.leaf 50)) (.node (.leaf 28) (.leaf 27) (.leaf 57)) (.node (.leaf 51) (.leaf 15) (.leaf 39))))
          (.node (.node (.node (.leaf 38) (.leaf 41) (.leaf 41)) (.node (.leaf 36) (.leaf 41) (.leaf 45)) (.node (.leaf 50) (.leaf 30) (.leaf 54))) (.node (.node (.leaf 30) (.leaf 23) (.leaf 24)) (.node (.leaf 29) (.leaf 26) (.leaf 46)) (.node (.leaf 37) (.leaf 32) (.leaf 39))) (.node (.node (.leaf 59) (.leaf 32) (.leaf 52)) (.node (.leaf 23) (.leaf 20) (.leaf 68)) (.node (.leaf 61) (.leaf 23) (.leaf 80))))
          (.node (.node (.node (.leaf 42) (.leaf 39) (.leaf 33)) (.node (.leaf 31) (.leaf 32) (.leaf 47)) (.node (.leaf 68) (.leaf 17) (.leaf 68))) (.node (.node (.leaf 25) (.leaf 23) (.leaf 43)) (.node (.leaf 32) (.leaf 29) (.leaf 57)) (.node (.leaf 43) (.leaf 10) (.leaf 35))) (.node (.node (.leaf 57) (.leaf 32) (.leaf 36)) (.node (.leaf 48) (.leaf 25) (.leaf 61)) (.node (.leaf 50) (.leaf 15) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 37) (.leaf 39) (.leaf 45)) (.node (.leaf 50) (.leaf 28) (.leaf 48)) (.node (.leaf 73) (.leaf 14) (.leaf 44))) (.node (.node (.leaf 30) (.leaf 39) (.leaf 15)) (.node (.leaf 41) (.leaf 34) (.leaf 43)) (.node (.leaf 39) (.leaf 22) (.leaf 39))) (.node (.node (.leaf 48) (.leaf 50) (.leaf 32)) (.node (.leaf 41) (.leaf 30) (.leaf 73)) (.node (.leaf 44) (.leaf 18) (.leaf 45))))
          (.node (.node (.node (.leaf 32) (.leaf 30) (.leaf 43)) (.node (.leaf 37) (.leaf 34) (.leaf 37)) (.node (.leaf 52) (.leaf 39) (.leaf 68))) (.node (.node (.leaf 31) (.leaf 39) (.leaf 30)) (.node (.leaf 59) (.leaf 29) (.leaf 47)) (.node (.leaf 45) (.leaf 23) (.leaf 46))) (.node (.node (.leaf 50) (.leaf 25) (.leaf 31)) (.node (.leaf 29) (.leaf 4) (.leaf 60)) (.node (.leaf 50) (.leaf 12) (.leaf 62))))
          (.node (.node (.node (.leaf 37) (.leaf 62) (.leaf 27)) (.node (.leaf 54) (.leaf 23) (.leaf 44)) (.node (.leaf 59) (.leaf 16) (.leaf 66))) (.node (.node (.leaf 32) (.leaf 25) (.leaf 32)) (.node (.leaf 36) (.leaf 16) (.leaf 49)) (.node (.leaf 48) (.leaf 20) (.leaf 48))) (.node (.node (.leaf 43) (.leaf 20) (.leaf 44)) (.node (.leaf 32) (.leaf 9) (.leaf 51)) (.node (.leaf 61) (.leaf 20) (.leaf 48)))))
        (.node
          (.node (.node (.node (.leaf 42) (.leaf 41) (.leaf 39)) (.node (.leaf 28) (.leaf 41) (.leaf 39)) (.node (.leaf 56) (.leaf 9) (.leaf 53))) (.node (.node (.leaf 36) (.leaf 26) (.leaf 36)) (.node (.leaf 45) (.leaf 35) (.leaf 36)) (.node (.leaf 50) (.leaf 19) (.leaf 41))) (.node (.node (.leaf 52) (.leaf 40) (.leaf 41)) (.node (.leaf 50) (.leaf 29) (.leaf 45)) (.node (.leaf 43) (.leaf 23) (.leaf 68))))
          (.node (.node (.node (.leaf 50) (.leaf 41) (.leaf 35)) (.node (.leaf 39) (.leaf 43) (.leaf 35)) (.node (.leaf 61) (.leaf 16) (.leaf 62))) (.node (.node (.leaf 45) (.leaf 24) (.leaf 27)) (.node (.leaf 35) (.leaf 32) (.leaf 50)) (.node (.leaf 43) (.leaf 30) (.leaf 50))) (.node (.node (.leaf 51) (.leaf 24) (.leaf 31)) (.node (.leaf 32) (.leaf 9) (.leaf 79)) (.node (.leaf 50) (.leaf 16) (.leaf 59))))
          (.node (.node (.node (.leaf 50) (.leaf 44) (.leaf 30)) (.node (.leaf 34) (.leaf 18) (.leaf 50)) (.node (.leaf 57) (.leaf 15) (.leaf 77))) (.node (.node (.leaf 50) (.leaf 23) (.leaf 25)) (.node (.leaf 30) (.leaf 14) (.leaf 48)) (.node (.leaf 52) (.leaf 22) (.leaf 33))) (.node (.node (.leaf 41) (.leaf 34) (.leaf 25)) (.node (.leaf 26) (.leaf 22) (.leaf 68)) (.node (.leaf 48) (.leaf 9) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 48) (.leaf 29) (.leaf 66)) (.node (.leaf 41) (.leaf 22) (.leaf 41)) (.node (.leaf 47) (.leaf 16) (.leaf 51))) (.node (.node (.leaf 52) (.leaf 23) (.leaf 30)) (.node (.leaf 39) (.leaf 39) (.leaf 52)) (.node (.leaf 40) (.leaf 11) (.leaf 34))) (.node (.node (.leaf 38) (.leaf 31) (.leaf 33)) (.node (.leaf 47) (.leaf 23) (.leaf 50)) (.node (.leaf 34) (.leaf 41) (.leaf 48))))
          (.node (.node (.node (.leaf 34) (.leaf 32) (.leaf 46)) (.node (.leaf 34) (.leaf 43) (.leaf 59)) (.node (.leaf 43) (.leaf 25) (.leaf 58))) (.node (.node (.leaf 34) (.leaf 44) (.leaf 41)) (.node (.leaf 30) (.leaf 34) (.leaf 43)) (.node (.leaf 29) (.leaf 37) (.leaf 59))) (.node (.node (.leaf 66) (.leaf 21) (.leaf 41)) (.node (.leaf 25) (.leaf 18) (.leaf 57)) (.node (.leaf 44) (.leaf 9) (.leaf 68))))
          (.node (.node (.node (.leaf 37) (.leaf 41) (.leaf 41)) (.node (.leaf 32) (.leaf 36) (.leaf 50)) (.node (.leaf 62) (.leaf 29) (.leaf 56))) (.node (.node (.leaf 30) (.leaf 24) (.leaf 34)) (.node (.leaf 33) (.leaf 21) (.leaf 65)) (.node (.leaf 38) (.leaf 14) (.leaf 41))) (.node (.node (.leaf 43) (.leaf 37) (.leaf 34)) (.node (.leaf 27) (.leaf 19) (.leaf 46)) (.node (.leaf 54) (.leaf 21) (.leaf 77)))))
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 59) (.leaf 55)) (.node (.leaf 29) (.leaf 27) (.leaf 54)) (.node (.leaf 53) (.leaf 14) (.leaf 68))) (.node (.node (.leaf 31) (.leaf 25) (.leaf 22)) (.node (.leaf 46) (.leaf 33) (.leaf 38)) (.node (.leaf 46) (.leaf 14) (.leaf 47))) (.node (.node (.leaf 52) (.leaf 54) (.leaf 19)) (.node (.leaf 37) (.leaf 6) (.leaf 50)) (.node (.leaf 48) (.leaf 17) (.leaf 41))))
          (.node (.node (.node (.leaf 29) (.leaf 29) (.leaf 32)) (.node (.leaf 39) (.leaf 24) (.leaf 50)) (.node (.leaf 45) (.leaf 23) (.leaf 61))) (.node (.node (.leaf 41) (.leaf 32) (.leaf 23)) (.node (.leaf 48) (.leaf 23) (.leaf 59)) (.node (.leaf 50) (.leaf 32) (.leaf 48))) (.node (.node (.leaf 68) (.leaf 27) (.leaf 48)) (.node (.leaf 36) (.leaf 9) (.leaf 77)) (.node (.leaf 50) (.leaf 1) (.leaf 62))))
          (.node (.node (.node (.leaf 46) (.leaf 44) (.leaf 32)) (.node (.leaf 50) (.leaf 30) (.leaf 68)) (.node (.leaf 61) (.leaf 25) (.leaf 51))) (.node (.node (.leaf 41) (.leaf 18) (.leaf 29)) (.node (.leaf 46) (.leaf 16) (.leaf 59)) (.node (.leaf 52) (.leaf 30) (.leaf 38))) (.node (.node (.leaf 45) (.leaf 39) (.leaf 43)) (.node (.leaf 34) (.leaf 12) (.leaf 53)) (.node (.leaf 55) (.leaf 14) (.leaf 66)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 34) (.leaf 36)) (.node (.leaf 23) (.leaf 41) (.leaf 37)) (.node (.leaf 53) (.leaf 12) (.leaf 47))) (.node (.node (.leaf 33) (.leaf 32) (.leaf 17)) (.node (.leaf 57) (.leaf 38) (.leaf 44)) (.node (.leaf 55) (.leaf 9) (.leaf 27))) (.node (.node (.leaf 59) (.leaf 34) (.leaf 27)) (.node (.leaf 50) (.leaf 41) (.leaf 61)) (.node (.leaf 41) (.leaf 23) (.leaf 47))))
          (.node (.node (.node (.leaf 32) (.leaf 30) (.leaf 48)) (.node (.leaf 41) (.leaf 52) (.leaf 45)) (.node (.leaf 57) (.leaf 16) (.leaf 74))) (.node (.node (.leaf 39) (.leaf 25) (.leaf 23)) (.node (.leaf 35) (.leaf 18) (.leaf 68)) (.node (.leaf 45) (.leaf 32) (.leaf 36))) (.node (.node (.leaf 64) (.leaf 23) (.leaf 34)) (.node (.leaf 38) (.leaf 23) (.leaf 79)) (.node (.leaf 50) (.leaf 20) (.leaf 77))))
          (.node (.node (.node (.leaf 50) (.leaf 39) (.leaf 32)) (.node (.leaf 50) (.leaf 22) (.leaf 42)) (.node (.leaf 67) (.leaf 5) (.leaf 62))) (.node (.node (.leaf 30) (.leaf 44) (.leaf 41)) (.node (.leaf 30) (.leaf 16) (.leaf 49)) (.node (.leaf 59) (.leaf 13) (.leaf 35))) (.node (.node (.leaf 46) (.leaf 34) (.leaf 26)) (.node (.leaf 29) (.leaf 14) (.leaf 59)) (.node (.leaf 60) (.leaf 18) (.leaf 77)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 30) (.leaf 43)) (.node (.leaf 30) (.leaf 18) (.leaf 34)) (.node (.leaf 59) (.leaf 14) (.leaf 44))) (.node (.node (.leaf 41) (.leaf 24) (.leaf 25)) (.node (.leaf 48) (.leaf 27) (.leaf 59)) (.node (.leaf 45) (.leaf 16) (.leaf 29))) (.node (.node (.leaf 35) (.leaf 32) (.leaf 36)) (.node (.leaf 29) (.leaf 32) (.leaf 48)) (.node (.leaf 50) (.leaf 26) (.leaf 39))))
          (.node (.node (.node (.leaf 34) (.leaf 31) (.leaf 44)) (.node (.leaf 36) (.leaf 35) (.leaf 39)) (.node (.leaf 43) (.leaf 34) (.leaf 68))) (.node (.node (.leaf 27) (.leaf 23) (.leaf 26)) (.node (.leaf 33) (.leaf 31) (.leaf 42)) (.node (.leaf 41) (.leaf 32) (.leaf 50))) (.node (.node (.leaf 77) (.leaf 18) (.leaf 41)) (.node (.leaf 20) (.leaf 14) (.leaf 60)) (.node (.leaf 68) (.leaf 14) (.leaf 65))))
          (.node (.node (.node (.leaf 42) (.leaf 46) (.leaf 32)) (.node (.leaf 27) (.leaf 17) (.leaf 37)) (.node (.leaf 64) (.leaf 10) (.leaf 54))) (.node (.node (.leaf 41) (.leaf 25) (.leaf 38)) (.node (.leaf 41) (.leaf 15) (.leaf 65)) (.node (.leaf 33) (.leaf 17) (.leaf 59))) (.node (.node (.leaf 42) (.leaf 39) (.leaf 28)) (.node (.leaf 50) (.leaf 9) (.leaf 68)) (.node (.leaf 59) (.leaf 27) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 34) (.leaf 48) (.leaf 50)) (.node (.leaf 39) (.leaf 29) (.leaf 42)) (.node (.leaf 59) (.leaf 25) (.leaf 50))) (.node (.node (.leaf 48) (.leaf 32) (.leaf 28)) (.node (.leaf 44) (.leaf 32) (.leaf 35)) (.node (.leaf 39) (.leaf 13) (.leaf 50))) (.node (.node (.leaf 42) (.leaf 50) (.leaf 34)) (.node (.leaf 43) (.leaf 9) (.leaf 52)) (.node (.leaf 65) (.leaf 22) (.leaf 46))))
          (.node (.node (.node (.leaf 34) (.leaf 44) (.leaf 43)) (.node (.leaf 34) (.leaf 41) (.leaf 50)) (.node (.leaf 50) (.leaf 10) (.leaf 68))) (.node (.node (.leaf 31) (.leaf 34) (.leaf 24)) (.node (.leaf 40) (.leaf 27) (.leaf 48)) (.node (.leaf 39) (.leaf 24) (.leaf 56))) (.node (.node (.leaf 48) (.leaf 20) (.leaf 39)) (.node (.leaf 36) (.leaf 21) (.leaf 80)) (.node (.leaf 42) (.leaf 8) (.leaf 55))))
          (.node (.node (.node (.leaf 59) (.leaf 57) (.leaf 47)) (.node (.leaf 48) (.leaf 22) (.leaf 52)) (.node (.leaf 49) (.leaf 32) (.leaf 52))) (.node (.node (.leaf 32) (.leaf 23) (.leaf 41)) (.node (.leaf 39) (.leaf 14) (.leaf 59)) (.node (.leaf 42) (.leaf 32) (.leaf 37))) (.node (.node (.leaf 48) (.leaf 23) (.leaf 32)) (.node (.leaf 48) (.leaf 14) (.leaf 46)) (.node (.leaf 70) (.leaf 14) (.leaf 54)))))
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 35) (.leaf 41)) (.node (.leaf 30) (.leaf 43) (.leaf 48)) (.node (.leaf 59) (.leaf 12) (.leaf 48))) (.node (.node (.leaf 34) (.leaf 38) (.leaf 41)) (.node (.leaf 59) (.leaf 34) (.leaf 39)) (.node (.leaf 50) (.leaf 21) (.leaf 35))) (.node (.node (.leaf 61) (.leaf 50) (.leaf 31)) (.node (.leaf 30) (.leaf 20) (.leaf 49)) (.node (.leaf 43) (.leaf 14) (.leaf 57))))
          (.node (.node (.node (.leaf 37) (.leaf 30) (.leaf 36)) (.node (.leaf 25) (.leaf 59) (.leaf 33)) (.node (.leaf 51) (.leaf 14) (.leaf 68))) (.node (.node (.leaf 32) (.leaf 24) (.leaf 18)) (.node (.leaf 57) (.leaf 16) (.leaf 48)) (.node (.leaf 43) (.leaf 21) (.leaf 38))) (.node (.node (.leaf 50) (.leaf 30) (.leaf 32)) (.node (.leaf 33) (.leaf 22) (.leaf 66)) (.node (.leaf 50) (.leaf 14) (.leaf 68))))
          (.node (.node (.node (.leaf 68) (.leaf 48) (.leaf 27)) (.node (.leaf 30) (.leaf 28) (.leaf 38)) (.node (.leaf 67) (.leaf 14) (.leaf 57))) (.node (.node (.leaf 29) (.leaf 23) (.leaf 36)) (.node (.leaf 32) (.leaf 27) (.leaf 47)) (.node (.leaf 61) (.leaf 23) (.leaf 52))) (.node (.node (.leaf 44) (.leaf 34) (.leaf 23)) (.node (.leaf 34) (.leaf 14) (.leaf 64)) (.node (.leaf 68) (.leaf 19) (.leaf 59))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 34) (.leaf 33) (.leaf 52)) (.node (.leaf 31) (.leaf 22) (.leaf 36)) (.node (.leaf 50) (.leaf 15) (.leaf 50))) (.node (.node (.leaf 41) (.leaf 17) (.leaf 19)) (.node (.leaf 41) (.leaf 15) (.leaf 41)) (.node (.leaf 50) (.leaf 14) (.leaf 41))) (.node (.node (.leaf 50) (.leaf 27) (.leaf 46)) (.node (.leaf 42) (.leaf 22) (.leaf 52)) (.node (.leaf 52) (.leaf 25) (.leaf 48))))
          (.node (.node (.node (.leaf 42) (.leaf 41) (.leaf 48)) (.node (.leaf 32) (.leaf 26) (.leaf 59)) (.node (.leaf 59) (.leaf 29) (.leaf 56))) (.node (.node (.leaf 31) (.leaf 32) (.leaf 28)) (.node (.leaf 29) (.leaf 32) (.leaf 54)) (.node (.leaf 34) (.leaf 30) (.leaf 39))) (.node (.node (.leaf 61) (.leaf 39) (.leaf 50)) (.node (.leaf 23) (.leaf 32) (.leaf 68)) (.node (.leaf 50) (.leaf 18) (.leaf 73))))
          (.node (.node (.node (.leaf 41) (.leaf 44) (.leaf 31)) (.node (.leaf 36) (.leaf 41) (.leaf 46)) (.node (.leaf 59) (.leaf 15) (.leaf 61))) (.node (.node (.leaf 30) (.leaf 32) (.leaf 41)) (.node (.leaf 28) (.leaf 14) (.leaf 59)) (.node (.leaf 50) (.leaf 16) (.leaf 39))) (.node (.node (.leaf 43) (.leaf 34) (.leaf 41)) (.node (.leaf 50) (.leaf 21) (.leaf 56)) (.node (.leaf 51) (.leaf 23) (.leaf 70)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 38) (.leaf 55)) (.node (.leaf 45) (.leaf 39) (.leaf 41)) (.node (.leaf 77) (.leaf 32) (.leaf 50))) (.node (.node (.leaf 39) (.leaf 34) (.leaf 25)) (.node (.leaf 49) (.leaf 29) (.leaf 50)) (.node (.leaf 33) (.leaf 32) (.leaf 36))) (.node (.node (.leaf 50) (.leaf 48) (.leaf 25)) (.node (.leaf 36) (.leaf 14) (.leaf 59)) (.node (.leaf 43) (.leaf 20) (.leaf 44))))
          (.node (.node (.node (.leaf 34) (.leaf 39) (.leaf 45)) (.node (.leaf 50) (.leaf 28) (.leaf 34)) (.node (.leaf 57) (.leaf 19) (.leaf 68))) (.node (.node (.leaf 36) (.leaf 44) (.leaf 20)) (.node (.leaf 41) (.leaf 22) (.leaf 59)) (.node (.leaf 43) (.leaf 19) (.leaf 68))) (.node (.node (.leaf 48) (.leaf 29) (.leaf 33)) (.node (.leaf 25) (.leaf 7) (.leaf 58)) (.node (.leaf 45) (.leaf 7) (.leaf 57))))
          (.node (.node (.node (.leaf 39) (.leaf 59) (.leaf 27)) (.node (.leaf 52) (.leaf 19) (.leaf 50)) (.node (.leaf 62) (.leaf 18) (.leaf 59))) (.node (.node (.leaf 33) (.leaf 21) (.leaf 25)) (.node (.leaf 38) (.leaf 14) (.leaf 48)) (.node (.leaf 47) (.leaf 21) (.leaf 43))) (.node (.node (.leaf 34) (.leaf 17) (.leaf 29)) (.node (.leaf 43) (.leaf 14) (.leaf 45)) (.node (.leaf 57) (.leaf 21) (.leaf 59)))))
        (.node
          (.node (.node (.node (.leaf 35) (.leaf 57) (.leaf 43)) (.node (.leaf 34) (.leaf 32) (.leaf 39)) (.node (.leaf 61) (.leaf 14) (.leaf 65))) (.node (.node (.leaf 29) (.leaf 33) (.leaf 28)) (.node (.leaf 45) (.leaf 50) (.leaf 38)) (.node (.leaf 48) (.leaf 23) (.leaf 41))) (.node (.node (.leaf 44) (.leaf 30) (.leaf 41)) (.node (.leaf 37) (.leaf 30) (.leaf 40)) (.node (.leaf 43) (.leaf 10) (.leaf 59))))
          (.node (.node (.node (.leaf 39) (.leaf 32) (.leaf 32)) (.node (.leaf 33) (.leaf 41) (.leaf 36)) (.node (.leaf 62) (.leaf 13) (.leaf 68))) (.node (.node (.leaf 41) (.leaf 25) (.leaf 19)) (.node (.leaf 43) (.leaf 19) (.leaf 48)) (.node (.leaf 37) (.leaf 23) (.leaf 48))) (.node (.node (.leaf 54) (.leaf 26) (.leaf 41)) (.node (.leaf 37) (.leaf 13) (.leaf 73)) (.node (.leaf 47) (.leaf 11) (.leaf 65))))
          (.node (.node (.node (.leaf 46) (.leaf 41) (.leaf 34)) (.node (.leaf 31) (.leaf 25) (.leaf 42)) (.node (.leaf 60) (.leaf 10) (.leaf 70))) (.node (.node (.leaf 46) (.leaf 32) (.leaf 25)) (.node (.leaf 27) (.leaf 32) (.leaf 54)) (.node (.leaf 44) (.leaf 17) (.leaf 43))) (.node (.node (.leaf 48) (.leaf 32) (.leaf 30)) (.node (.leaf 32) (.leaf 32) (.leaf 59)) (.node (.leaf 49) (.leaf 8) (.leaf 77))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 48) (.leaf 29) (.leaf 59)) (.node (.leaf 41) (.leaf 20) (.leaf 40)) (.node (.leaf 51) (.leaf 16) (.leaf 59))) (.node (.node (.leaf 50) (.leaf 11) (.leaf 25)) (.node (.leaf 39) (.leaf 19) (.leaf 40)) (.node (.leaf 38) (.leaf 15) (.leaf 33))) (.node (.node (.leaf 50) (.leaf 36) (.leaf 43)) (.node (.leaf 39) (.leaf 13) (.leaf 57)) (.node (.leaf 36) (.leaf 19) (.leaf 51))))
          (.node (.node (.node (.leaf 41) (.leaf 27) (.leaf 65)) (.node (.leaf 41) (.leaf 50) (.leaf 48)) (.node (.leaf 44) (.leaf 32) (.leaf 59))) (.node (.node (.leaf 32) (.leaf 34) (.leaf 25)) (.node (.leaf 35) (.leaf 23) (.leaf 37)) (.node (.leaf 34) (.leaf 39) (.leaf 41))) (.node (.node (.leaf 55) (.leaf 23) (.leaf 35)) (.node (.leaf 34) (.leaf 21) (.leaf 54)) (.node (.leaf 50) (.leaf 20) (.leaf 68))))
          (.node (.node (.node (.leaf 50) (.leaf 49) (.leaf 39)) (.node (.leaf 31) (.leaf 28) (.leaf 59)) (.node (.leaf 79) (.leaf 12) (.leaf 68))) (.node (.node (.leaf 30) (.leaf 27) (.leaf 41)) (.node (.leaf 30) (.leaf 16) (.leaf 77)) (.node (.leaf 50) (.leaf 15) (.leaf 59))) (.node (.node (.leaf 41) (.leaf 50) (.leaf 28)) (.node (.leaf 31) (.leaf 23) (.leaf 50)) (.node (.leaf 48) (.leaf 32) (.leaf 67)))))
        (.node
          (.node (.node (.node (.leaf 34) (.leaf 41) (.leaf 53)) (.node (.leaf 39) (.leaf 24) (.leaf 50)) (.node (.leaf 68) (.leaf 16) (.leaf 68))) (.node (.node (.leaf 33) (.leaf 21) (.leaf 32)) (.node (.leaf 62) (.leaf 41) (.leaf 50)) (.node (.leaf 41) (.leaf 21) (.leaf 36))) (.node (.node (.leaf 50) (.leaf 52) (.leaf 25)) (.node (.leaf 50) (.leaf 16) (.leaf 61)) (.node (.leaf 52) (.leaf 12) (.leaf 49))))
          (.node (.node (.node (.leaf 34) (.leaf 33) (.leaf 41)) (.node (.leaf 30) (.leaf 32) (.leaf 40)) (.node (.leaf 50) (.leaf 12) (.leaf 57))) (.node (.node (.leaf 35) (.leaf 43) (.leaf 25)) (.node (.leaf 46) (.leaf 16) (.leaf 50)) (.node (.leaf 59) (.leaf 23) (.leaf 47))) (.node (.node (.leaf 58) (.leaf 34) (.leaf 41)) (.node (.leaf 41) (.leaf 13) (.leaf 62)) (.node (.leaf 43) (.leaf 5) (.leaf 54))))
          (.node (.node (.node (.leaf 59) (.leaf 41) (.leaf 36)) (.node (.leaf 41) (.leaf 25) (.leaf 68)) (.node (.leaf 57) (.leaf 27) (.leaf 54))) (.node (.node (.leaf 41) (.leaf 15) (.leaf 30)) (.node (.leaf 41) (.leaf 16) (.leaf 66)) (.node (.leaf 50) (.leaf 23) (.leaf 36))) (.node (.node (.leaf 50) (.leaf 27) (.leaf 44)) (.node (.leaf 32) (.leaf 15) (.leaf 52)) (.node (.leaf 65) (.leaf 25) (.leaf 55)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 43) (.leaf 36)) (.node (.leaf 27) (.leaf 26) (.leaf 48)) (.node (.leaf 46) (.leaf 15) (.leaf 47))) (.node (.node (.leaf 41) (.leaf 19) (.leaf 25)) (.node (.leaf 55) (.leaf 28) (.leaf 50)) (.node (.leaf 52) (.leaf 9) (.leaf 34))) (.node (.node (.leaf 68) (.leaf 31) (.leaf 29)) (.node (.leaf 40) (.leaf 32) (.leaf 50)) (.node (.leaf 38) (.leaf 21) (.leaf 47))))
          (.node (.node (.node (.leaf 47) (.leaf 26) (.leaf 34)) (.node (.leaf 41) (.leaf 37) (.leaf 42)) (.node (.leaf 50) (.leaf 13) (.leaf 80))) (.node (.node (.leaf 36) (.leaf 32) (.leaf 32)) (.node (.leaf 32) (.leaf 16) (.leaf 58)) (.node (.leaf 50) (.leaf 44) (.leaf 39))) (.node (.node (.leaf 59) (.leaf 34) (.leaf 33)) (.node (.leaf 24) (.leaf 17) (.leaf 72)) (.node (.leaf 59) (.leaf 23) (.leaf 64))))
          (.node (.node (.node (.leaf 48) (.leaf 39) (.leaf 48)) (.node (.leaf 48) (.leaf 32) (.leaf 41)) (.node (.leaf 77) (.leaf 9) (.leaf 57))) (.node (.node (.leaf 39) (.leaf 34) (.leaf 21)) (.node (.leaf 32) (.leaf 29) (.leaf 57)) (.node (.leaf 62) (.leaf 14) (.leaf 37))) (.node (.node (.leaf 64) (.leaf 41) (.leaf 23)) (.node (.leaf 34) (.leaf 21) (.leaf 66)) (.node (.leaf 59) (.leaf 16) (.leaf 79)))))))
private def tropW10_1 : TriTree :=
  .node
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 38) (.leaf 35) (.leaf 41)) (.node (.leaf 31) (.leaf 24) (.leaf 41)) (.node (.leaf 53) (.leaf 14) (.leaf 45))) (.node (.node (.leaf 35) (.leaf 25) (.leaf 23)) (.node (.leaf 36) (.leaf 21) (.leaf 49)) (.node (.leaf 39) (.leaf 14) (.leaf 35))) (.node (.node (.leaf 42) (.leaf 31) (.leaf 33)) (.node (.leaf 30) (.leaf 23) (.leaf 47)) (.node (.leaf 44) (.leaf 28) (.leaf 40))))
          (.node (.node (.node (.leaf 27) (.leaf 30) (.leaf 43)) (.node (.leaf 32) (.leaf 50) (.leaf 40)) (.node (.leaf 59) (.leaf 23) (.leaf 59))) (.node (.node (.leaf 26) (.leaf 19) (.leaf 36)) (.node (.leaf 48) (.leaf 41) (.leaf 40)) (.node (.leaf 43) (.leaf 32) (.leaf 46))) (.node (.node (.leaf 70) (.leaf 17) (.leaf 41)) (.node (.leaf 23) (.leaf 14) (.leaf 54)) (.node (.leaf 68) (.leaf 7) (.leaf 68))))
          (.node (.node (.node (.leaf 39) (.leaf 62) (.leaf 32)) (.node (.leaf 34) (.leaf 25) (.leaf 39)) (.node (.leaf 79) (.leaf 16) (.leaf 49))) (.node (.node (.leaf 32) (.leaf 30) (.leaf 43)) (.node (.leaf 32) (.leaf 16) (.leaf 75)) (.node (.leaf 42) (.leaf 18) (.leaf 48))) (.node (.node (.leaf 43) (.leaf 30) (.leaf 25)) (.node (.leaf 41) (.leaf 12) (.leaf 68)) (.node (.leaf 49) (.leaf 21) (.leaf 73)))))
        (.node
          (.node (.node (.node (.leaf 35) (.leaf 46) (.leaf 57)) (.node (.leaf 32) (.leaf 29) (.leaf 35)) (.node (.leaf 59) (.leaf 28) (.leaf 48))) (.node (.node (.leaf 41) (.leaf 41) (.leaf 21)) (.node (.leaf 43) (.leaf 21) (.leaf 42)) (.node (.leaf 34) (.leaf 13) (.leaf 46))) (.node (.node (.leaf 37) (.leaf 41) (.leaf 26)) (.node (.leaf 46) (.leaf 15) (.leaf 44)) (.node (.leaf 59) (.leaf 32) (.leaf 66))))
          (.node (.node (.node (.leaf 29) (.leaf 41) (.leaf 43)) (.node (.leaf 29) (.leaf 27) (.leaf 57)) (.node (.leaf 48) (.leaf 15) (.leaf 70))) (.node (.node (.leaf 41) (.leaf 32) (.leaf 32)) (.node (.leaf 44) (.leaf 25) (.leaf 45)) (.node (.leaf 39) (.leaf 25) (.leaf 57))) (.node (.node (.leaf 68) (.leaf 20) (.leaf 37)) (.node (.leaf 29) (.leaf 15) (.leaf 68)) (.node (.leaf 42) (.leaf 21) (.leaf 61))))
          (.node (.node (.node (.leaf 50) (.leaf 52) (.leaf 36)) (.node (.leaf 41) (.leaf 20) (.leaf 46)) (.node (.leaf 60) (.leaf 16) (.leaf 46))) (.node (.node (.leaf 28) (.leaf 21) (.leaf 32)) (.node (.leaf 32) (.leaf 15) (.leaf 50)) (.node (.leaf 37) (.leaf 44) (.leaf 43))) (.node (.node (.leaf 52) (.leaf 19) (.leaf 26)) (.node (.leaf 39) (.leaf 14) (.leaf 66)) (.node (.leaf 65) (.leaf 23) (.leaf 57)))))
        (.node
          (.node (.node (.node (.leaf 59) (.leaf 32) (.leaf 55)) (.node (.leaf 28) (.leaf 50) (.leaf 41)) (.node (.leaf 68) (.leaf 14) (.leaf 56))) (.node (.node (.leaf 33) (.leaf 22) (.leaf 21)) (.node (.leaf 50) (.leaf 29) (.leaf 42)) (.node (.leaf 42) (.leaf 18) (.leaf 31))) (.node (.node (.leaf 50) (.leaf 48) (.leaf 36)) (.node (.leaf 34) (.leaf 21) (.leaf 50)) (.node (.leaf 35) (.leaf 18) (.leaf 64))))
          (.node (.node (.node (.leaf 50) (.leaf 32) (.leaf 26)) (.node (.leaf 30) (.leaf 43) (.leaf 41)) (.node (.leaf 52) (.leaf 15) (.leaf 80))) (.node (.node (.leaf 32) (.leaf 23) (.leaf 25)) (.node (.leaf 43) (.leaf 17) (.leaf 68)) (.node (.leaf 50) (.leaf 23) (.leaf 48))) (.node (.node (.leaf 51) (.leaf 31) (.leaf 33)) (.node (.leaf 25) (.leaf 23) (.leaf 60)) (.node (.leaf 48) (.leaf 19) (.leaf 59))))
          (.node (.node (.node (.leaf 56) (.leaf 34) (.leaf 33)) (.node (.leaf 39) (.leaf 24) (.leaf 50)) (.node (.leaf 80) (.leaf 7) (.leaf 66))) (.node (.node (.leaf 33) (.leaf 17) (.leaf 39)) (.node (.leaf 47) (.leaf 28) (.leaf 52)) (.node (.leaf 52) (.leaf 25) (.leaf 37))) (.node (.node (.leaf 43) (.leaf 26) (.leaf 25)) (.node (.leaf 34) (.leaf 13) (.leaf 77)) (.node (.leaf 59) (.leaf 23) (.leaf 65))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 48) (.leaf 39)) (.node (.leaf 34) (.leaf 32) (.leaf 36)) (.node (.leaf 46) (.leaf 18) (.leaf 59))) (.node (.node (.leaf 43) (.leaf 23) (.leaf 23)) (.node (.leaf 41) (.leaf 30) (.leaf 38)) (.node (.leaf 48) (.leaf 15) (.leaf 41))) (.node (.node (.leaf 37) (.leaf 34) (.leaf 41)) (.node (.leaf 41) (.leaf 14) (.leaf 50)) (.node (.leaf 39) (.leaf 23) (.leaf 40))))
          (.node (.node (.node (.leaf 34) (.leaf 32) (.leaf 52)) (.node (.leaf 31) (.leaf 30) (.leaf 41)) (.node (.leaf 48) (.leaf 41) (.leaf 60))) (.node (.node (.leaf 24) (.leaf 41) (.leaf 23)) (.node (.leaf 36) (.leaf 23) (.leaf 48)) (.node (.leaf 33) (.leaf 34) (.leaf 44))) (.node (.node (.leaf 57) (.leaf 19) (.leaf 59)) (.node (.leaf 23) (.leaf 30) (.leaf 58)) (.node (.leaf 48) (.leaf 13) (.leaf 75))))
          (.node (.node (.node (.leaf 38) (.leaf 43) (.leaf 35)) (.node (.leaf 32) (.leaf 21) (.leaf 59)) (.node (.leaf 62) (.leaf 30) (.leaf 59))) (.node (.node (.leaf 30) (.leaf 24) (.leaf 32)) (.node (.leaf 27) (.leaf 16) (.leaf 56)) (.node (.leaf 38) (.leaf 23) (.leaf 41))) (.node (.node (.leaf 43) (.leaf 29) (.leaf 33)) (.node (.leaf 39) (.leaf 18) (.leaf 56)) (.node (.leaf 47) (.leaf 11) (.leaf 68)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 44) (.leaf 52)) (.node (.leaf 41) (.leaf 32) (.leaf 41)) (.node (.leaf 64) (.leaf 14) (.leaf 49))) (.node (.node (.leaf 37) (.leaf 26) (.leaf 22)) (.node (.leaf 52) (.leaf 31) (.leaf 37)) (.node (.leaf 35) (.leaf 37) (.leaf 45))) (.node (.node (.leaf 47) (.leaf 41) (.leaf 32)) (.node (.leaf 46) (.leaf 15) (.leaf 68)) (.node (.leaf 41) (.leaf 21) (.leaf 48))))
          (.node (.node (.node (.leaf 41) (.leaf 32) (.leaf 41)) (.node (.leaf 46) (.leaf 39) (.leaf 45)) (.node (.leaf 52) (.leaf 23) (.leaf 75))) (.node (.node (.leaf 25) (.leaf 38) (.leaf 27)) (.node (.leaf 48) (.leaf 27) (.leaf 45)) (.node (.leaf 59) (.leaf 24) (.leaf 59))) (.node (.node (.leaf 49) (.leaf 28) (.leaf 30)) (.node (.leaf 28) (.leaf 14) (.leaf 61)) (.node (.leaf 52) (.leaf 2) (.leaf 61))))
          (.node (.node (.node (.leaf 39) (.leaf 50) (.leaf 25)) (.node (.leaf 50) (.leaf 23) (.leaf 48)) (.node (.leaf 62) (.leaf 16) (.leaf 49))) (.node (.node (.leaf 30) (.leaf 27) (.leaf 25)) (.node (.leaf 31) (.leaf 12) (.leaf 59)) (.node (.leaf 46) (.leaf 23) (.leaf 57))) (.node (.node (.leaf 31) (.leaf 30) (.leaf 43)) (.node (.leaf 41) (.leaf 15) (.leaf 51)) (.node (.leaf 59) (.leaf 32) (.leaf 54)))))
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 43) (.leaf 45)) (.node (.leaf 32) (.leaf 50) (.leaf 43)) (.node (.leaf 56) (.leaf 9) (.leaf 59))) (.node (.node (.leaf 33) (.leaf 24) (.leaf 37)) (.node (.leaf 55) (.leaf 45) (.leaf 42)) (.node (.leaf 41) (.leaf 14) (.leaf 32))) (.node (.node (.leaf 50) (.leaf 39) (.leaf 32)) (.node (.leaf 50) (.leaf 23) (.leaf 45)) (.node (.leaf 50) (.leaf 23) (.leaf 50))))
          (.node (.node (.node (.leaf 33) (.leaf 47) (.leaf 41)) (.node (.leaf 30) (.leaf 36) (.leaf 34)) (.node (.leaf 59) (.leaf 12) (.leaf 77))) (.node (.node (.leaf 39) (.leaf 30) (.leaf 23)) (.node (.leaf 45) (.leaf 30) (.leaf 47)) (.node (.leaf 32) (.leaf 32) (.leaf 42))) (.node (.node (.leaf 45) (.leaf 32) (.leaf 41)) (.node (.leaf 30) (.leaf 23) (.leaf 70)) (.node (.leaf 59) (.leaf 9) (.leaf 66))))
          (.node (.node (.node (.leaf 68) (.leaf 41) (.leaf 32)) (.node (.leaf 33) (.leaf 21) (.leaf 36)) (.node (.leaf 58) (.leaf 8) (.leaf 67))) (.node (.node (.leaf 41) (.leaf 41) (.leaf 24)) (.node (.leaf 27) (.leaf 14) (.leaf 48)) (.node (.leaf 50) (.leaf 32) (.leaf 41))) (.node (.node (.leaf 52) (.leaf 31) (.leaf 25)) (.node (.leaf 32) (.leaf 38) (.leaf 62)) (.node (.leaf 48) (.leaf 7) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 34) (.leaf 49)) (.node (.leaf 34) (.leaf 21) (.leaf 56)) (.node (.leaf 45) (.leaf 30) (.leaf 50))) (.node (.node (.leaf 59) (.leaf 16) (.leaf 32)) (.node (.leaf 43) (.leaf 23) (.leaf 50)) (.node (.leaf 39) (.leaf 23) (.leaf 29))) (.node (.node (.leaf 43) (.leaf 29) (.leaf 32)) (.node (.leaf 31) (.leaf 14) (.leaf 43)) (.node (.leaf 38) (.leaf 25) (.leaf 43))))
          (.node (.node (.node (.leaf 41) (.leaf 25) (.leaf 59)) (.node (.leaf 41) (.leaf 37) (.leaf 44)) (.node (.leaf 40) (.leaf 20) (.leaf 66))) (.node (.node (.leaf 33) (.leaf 28) (.leaf 27)) (.node (.leaf 32) (.leaf 30) (.leaf 39)) (.node (.leaf 34) (.leaf 44) (.leaf 49))) (.node (.node (.leaf 63) (.leaf 20) (.leaf 39)) (.node (.leaf 39) (.leaf 23) (.leaf 68)) (.node (.leaf 48) (.leaf 5) (.leaf 75))))
          (.node (.node (.node (.leaf 48) (.leaf 52) (.leaf 55)) (.node (.leaf 41) (.leaf 37) (.leaf 50)) (.node (.leaf 70) (.leaf 14) (.leaf 65))) (.node (.node (.leaf 32) (.leaf 19) (.leaf 26)) (.node (.leaf 34) (.leaf 14) (.leaf 59)) (.node (.leaf 42) (.leaf 21) (.leaf 41))) (.node (.node (.leaf 38) (.leaf 46) (.leaf 39)) (.node (.leaf 34) (.leaf 14) (.leaf 54)) (.node (.leaf 52) (.leaf 23) (.leaf 68)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 48) (.leaf 61)) (.node (.leaf 34) (.leaf 26) (.leaf 59)) (.node (.leaf 59) (.leaf 17) (.leaf 58))) (.node (.node (.leaf 30) (.leaf 27) (.leaf 23)) (.node (.leaf 59) (.leaf 41) (.leaf 44)) (.node (.leaf 39) (.leaf 23) (.leaf 34))) (.node (.node (.leaf 59) (.leaf 50) (.leaf 25)) (.node (.leaf 48) (.leaf 15) (.leaf 50)) (.node (.leaf 39) (.leaf 16) (.leaf 54))))
          (.node (.node (.node (.leaf 33) (.leaf 30) (.leaf 28)) (.node (.leaf 39) (.leaf 39) (.leaf 50)) (.node (.leaf 57) (.leaf 25) (.leaf 55))) (.node (.node (.leaf 48) (.leaf 41) (.leaf 32)) (.node (.leaf 62) (.leaf 27) (.leaf 46)) (.node (.leaf 48) (.leaf 25) (.leaf 47))) (.node (.node (.leaf 59) (.leaf 18) (.leaf 41)) (.node (.leaf 27) (.leaf 9) (.leaf 68)) (.node (.leaf 37) (.leaf 5) (.leaf 66))))
          (.node (.node (.node (.leaf 41) (.leaf 44) (.leaf 43)) (.node (.leaf 35) (.leaf 32) (.leaf 56)) (.node (.leaf 52) (.leaf 20) (.leaf 47))) (.node (.node (.leaf 32) (.leaf 23) (.leaf 24)) (.node (.leaf 39) (.leaf 30) (.leaf 55)) (.node (.leaf 59) (.leaf 32) (.leaf 43))) (.node (.node (.leaf 41) (.leaf 25) (.leaf 43)) (.node (.leaf 41) (.leaf 23) (.leaf 52)) (.node (.leaf 77) (.leaf 20) (.leaf 61)))))
        (.node
          (.node (.node (.node (.leaf 59) (.leaf 43) (.leaf 42)) (.node (.leaf 25) (.leaf 31) (.leaf 36)) (.node (.leaf 50) (.leaf 23) (.leaf 47))) (.node (.node (.leaf 41) (.leaf 20) (.leaf 24)) (.node (.leaf 53) (.leaf 39) (.leaf 46)) (.node (.leaf 50) (.leaf 11) (.leaf 28))) (.node (.node (.leaf 68) (.leaf 33) (.leaf 31)) (.node (.leaf 36) (.leaf 39) (.leaf 48)) (.node (.leaf 50) (.leaf 13) (.leaf 59))))
          (.node (.node (.node (.leaf 36) (.leaf 27) (.leaf 28)) (.node (.leaf 32) (.leaf 50) (.leaf 48)) (.node (.leaf 61) (.leaf 30) (.leaf 80))) (.node (.node (.leaf 32) (.leaf 22) (.leaf 38)) (.node (.leaf 41) (.leaf 32) (.leaf 57)) (.node (.leaf 40) (.leaf 34) (.leaf 40))) (.node (.node (.leaf 49) (.leaf 23) (.leaf 29)) (.node (.leaf 26) (.leaf 24) (.leaf 68)) (.node (.leaf 50) (.leaf 16) (.leaf 77))))
          (.node (.node (.node (.leaf 47) (.leaf 41) (.leaf 34)) (.node (.leaf 41) (.leaf 23) (.leaf 38)) (.node (.leaf 61) (.leaf 4) (.leaf 60))) (.node (.node (.leaf 32) (.leaf 28) (.leaf 28)) (.node (.leaf 36) (.leaf 17) (.leaf 52)) (.node (.leaf 62) (.leaf 18) (.leaf 37))) (.node (.node (.leaf 59) (.leaf 41) (.leaf 32)) (.node (.leaf 32) (.leaf 23) (.leaf 57)) (.node (.leaf 66) (.leaf 8) (.leaf 80)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 32) (.leaf 40)) (.node (.leaf 41) (.leaf 20) (.leaf 46)) (.node (.leaf 52) (.leaf 14) (.leaf 51))) (.node (.node (.leaf 39) (.leaf 19) (.leaf 21)) (.node (.leaf 36) (.leaf 27) (.leaf 55)) (.node (.leaf 48) (.leaf 21) (.leaf 30))) (.node (.node (.leaf 42) (.leaf 41) (.leaf 37)) (.node (.leaf 36) (.leaf 25) (.leaf 49)) (.node (.leaf 50) (.leaf 30) (.leaf 44))))
          (.node (.node (.node (.leaf 34) (.leaf 32) (.leaf 41)) (.node (.leaf 29) (.leaf 40) (.leaf 45)) (.node (.leaf 50) (.leaf 29) (.leaf 61))) (.node (.node (.leaf 25) (.leaf 25) (.leaf 30)) (.node (.leaf 34) (.leaf 41) (.leaf 48)) (.node (.leaf 42) (.leaf 43) (.leaf 66))) (.node (.node (.leaf 61) (.leaf 30) (.leaf 59)) (.node (.leaf 29) (.leaf 15) (.leaf 55)) (.node (.leaf 58) (.leaf 16) (.leaf 70))))
          (.node (.node (.node (.leaf 39) (.leaf 59) (.leaf 43)) (.node (.leaf 33) (.leaf 24) (.leaf 39)) (.node (.leaf 72) (.leaf 6) (.leaf 48))) (.node (.node (.leaf 47) (.leaf 25) (.leaf 50)) (.node (.leaf 48) (.leaf 25) (.leaf 66)) (.node (.leaf 41) (.leaf 9) (.leaf 46))) (.node (.node (.leaf 41) (.leaf 39) (.leaf 32)) (.node (.leaf 50) (.leaf 6) (.leaf 61)) (.node (.leaf 57) (.leaf 23) (.leaf 77)))))
        (.node
          (.node (.node (.node (.leaf 35) (.leaf 62) (.leaf 54)) (.node (.leaf 30) (.leaf 34) (.leaf 40)) (.node (.leaf 66) (.leaf 22) (.leaf 68))) (.node (.node (.leaf 41) (.leaf 20) (.leaf 23)) (.node (.leaf 41) (.leaf 22) (.leaf 41)) (.node (.leaf 41) (.leaf 9) (.leaf 41))) (.node (.node (.leaf 45) (.leaf 35) (.leaf 32)) (.node (.leaf 52) (.leaf 23) (.leaf 50)) (.node (.leaf 49) (.leaf 39) (.leaf 59))))
          (.node (.node (.node (.leaf 35) (.leaf 39) (.leaf 50)) (.node (.leaf 33) (.leaf 30) (.leaf 42)) (.node (.leaf 47) (.leaf 23) (.leaf 59))) (.node (.node (.leaf 41) (.leaf 41) (.leaf 39)) (.node (.leaf 43) (.leaf 32) (.leaf 45)) (.node (.leaf 38) (.leaf 32) (.leaf 63))) (.node (.node (.leaf 59) (.leaf 20) (.leaf 32)) (.node (.leaf 37) (.leaf 18) (.leaf 68)) (.node (.leaf 38) (.leaf 12) (.leaf 75))))
          (.node (.node (.node (.leaf 46) (.leaf 50) (.leaf 32)) (.node (.leaf 43) (.leaf 25) (.leaf 68)) (.node (.leaf 52) (.leaf 18) (.leaf 50))) (.node (.node (.leaf 27) (.leaf 32) (.leaf 43)) (.node (.leaf 32) (.leaf 8) (.leaf 57)) (.node (.leaf 39) (.leaf 34) (.leaf 32))) (.node (.node (.leaf 42) (.leaf 25) (.leaf 25)) (.node (.leaf 43) (.leaf 21) (.leaf 59)) (.node (.leaf 75) (.leaf 11) (.leaf 58)))))
        (.node
          (.node (.node (.node (.leaf 48) (.leaf 41) (.leaf 40)) (.node (.leaf 25) (.leaf 37) (.leaf 41)) (.node (.leaf 68) (.leaf 19) (.leaf 51))) (.node (.node (.leaf 29) (.leaf 21) (.leaf 23)) (.node (.leaf 57) (.leaf 32) (.leaf 40)) (.node (.leaf 35) (.leaf 19) (.leaf 36))) (.node (.node (.leaf 48) (.leaf 41) (.leaf 27)) (.node (.leaf 31) (.leaf 23) (.leaf 65)) (.node (.leaf 42) (.leaf 16) (.leaf 55))))
          (.node (.node (.node (.leaf 46) (.leaf 34) (.leaf 33)) (.node (.leaf 26) (.leaf 46) (.leaf 41)) (.node (.leaf 44) (.leaf 6) (.leaf 68))) (.node (.node (.leaf 36) (.leaf 18) (.leaf 23)) (.node (.leaf 43) (.leaf 16) (.leaf 59)) (.node (.leaf 57) (.leaf 17) (.leaf 36))) (.node (.node (.leaf 46) (.leaf 41) (.leaf 30)) (.node (.leaf 36) (.leaf 13) (.leaf 68)) (.node (.leaf 44) (.leaf 23) (.leaf 62))))
          (.node (.node (.node (.leaf 57) (.leaf 36) (.leaf 25)) (.node (.leaf 37) (.leaf 23) (.leaf 48)) (.node (.leaf 68) (.leaf 7) (.leaf 77))) (.node (.node (.leaf 31) (.leaf 25) (.leaf 34)) (.node (.leaf 36) (.leaf 22) (.leaf 57)) (.node (.leaf 46) (.leaf 30) (.leaf 48))) (.node (.node (.leaf 41) (.leaf 28) (.leaf 26)) (.node (.leaf 41) (.leaf 8) (.leaf 70)) (.node (.leaf 50) (.leaf 16) (.leaf 66))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 34) (.leaf 50)) (.node (.leaf 23) (.leaf 39) (.leaf 36)) (.node (.leaf 66) (.leaf 14) (.leaf 52))) (.node (.node (.leaf 59) (.leaf 21) (.leaf 18)) (.node (.leaf 55) (.leaf 25) (.leaf 50)) (.node (.leaf 41) (.leaf 10) (.leaf 33))) (.node (.node (.leaf 50) (.leaf 33) (.leaf 39)) (.node (.leaf 31) (.leaf 32) (.leaf 59)) (.node (.leaf 42) (.leaf 25) (.leaf 45))))
          (.node (.node (.node (.leaf 31) (.leaf 44) (.leaf 39)) (.node (.leaf 36) (.leaf 34) (.leaf 47)) (.node (.leaf 50) (.leaf 41) (.leaf 61))) (.node (.node (.leaf 32) (.leaf 21) (.leaf 27)) (.node (.leaf 26) (.leaf 20) (.leaf 48)) (.node (.leaf 41) (.leaf 32) (.leaf 43))) (.node (.node (.leaf 59) (.leaf 23) (.leaf 48)) (.node (.leaf 18) (.leaf 17) (.leaf 59)) (.node (.leaf 68) (.leaf 28) (.leaf 80))))
          (.node (.node (.node (.leaf 48) (.leaf 41) (.leaf 32)) (.node (.leaf 33) (.leaf 23) (.leaf 41)) (.node (.leaf 60) (.leaf 23) (.leaf 66))) (.node (.node (.leaf 27) (.leaf 23) (.leaf 50)) (.node (.leaf 33) (.leaf 19) (.leaf 61)) (.node (.leaf 50) (.leaf 11) (.leaf 44))) (.node (.node (.leaf 50) (.leaf 33) (.leaf 25)) (.node (.leaf 39) (.leaf 19) (.leaf 68)) (.node (.leaf 52) (.leaf 14) (.leaf 75)))))
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 43) (.leaf 50)) (.node (.leaf 39) (.leaf 34) (.leaf 59)) (.node (.leaf 77) (.leaf 14) (.leaf 47))) (.node (.node (.leaf 32) (.leaf 36) (.leaf 18)) (.node (.leaf 41) (.leaf 30) (.leaf 50)) (.node (.leaf 35) (.leaf 19) (.leaf 32))) (.node (.node (.leaf 59) (.leaf 41) (.leaf 30)) (.node (.leaf 41) (.leaf 21) (.leaf 68)) (.node (.leaf 38) (.leaf 25) (.leaf 45))))
          (.node (.node (.node (.leaf 41) (.leaf 32) (.leaf 50)) (.node (.leaf 41) (.leaf 32) (.leaf 41)) (.node (.leaf 50) (.leaf 32) (.leaf 77))) (.node (.node (.leaf 32) (.leaf 43) (.leaf 24)) (.node (.leaf 52) (.leaf 22) (.leaf 49)) (.node (.leaf 41) (.leaf 23) (.leaf 50))) (.node (.node (.leaf 48) (.leaf 25) (.leaf 35)) (.node (.leaf 23) (.leaf 7) (.leaf 57)) (.node (.leaf 48) (.leaf 14) (.leaf 56))))
          (.node (.node (.node (.leaf 44) (.leaf 57) (.leaf 28)) (.node (.leaf 59) (.leaf 21) (.leaf 47)) (.node (.leaf 58) (.leaf 11) (.leaf 57))) (.node (.node (.leaf 34) (.leaf 21) (.leaf 25)) (.node (.leaf 35) (.leaf 11) (.leaf 53)) (.node (.leaf 59) (.leaf 17) (.leaf 44))) (.node (.node (.leaf 37) (.leaf 26) (.leaf 44)) (.node (.leaf 32) (.leaf 10) (.leaf 54)) (.node (.leaf 56) (.leaf 23) (.leaf 51)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 43) (.leaf 41)) (.node (.leaf 33) (.leaf 39) (.leaf 43)) (.node (.leaf 54) (.leaf 8) (.leaf 51))) (.node (.node (.leaf 30) (.leaf 32) (.leaf 30)) (.node (.leaf 52) (.leaf 41) (.leaf 33)) (.node (.leaf 41) (.leaf 23) (.leaf 47))) (.node (.node (.leaf 48) (.leaf 37) (.leaf 48)) (.node (.leaf 48) (.leaf 32) (.leaf 46)) (.node (.leaf 37) (.leaf 17) (.leaf 57))))
          (.node (.node (.node (.leaf 43) (.leaf 34) (.leaf 28)) (.node (.leaf 32) (.leaf 46) (.leaf 34)) (.node (.leaf 62) (.leaf 12) (.leaf 65))) (.node (.node (.leaf 48) (.leaf 22) (.leaf 18)) (.node (.leaf 41) (.leaf 19) (.leaf 50)) (.node (.leaf 43) (.leaf 41) (.leaf 41))) (.node (.node (.leaf 50) (.leaf 20) (.leaf 33)) (.node (.leaf 31) (.leaf 11) (.leaf 80)) (.node (.leaf 45) (.leaf 3) (.leaf 60))))
          (.node (.node (.node (.leaf 59) (.leaf 44) (.leaf 41)) (.node (.leaf 30) (.leaf 18) (.leaf 39)) (.node (.leaf 61) (.leaf 21) (.leaf 80))) (.node (.node (.leaf 39) (.leaf 23) (.leaf 32)) (.node (.leaf 25) (.leaf 16) (.leaf 50)) (.node (.leaf 48) (.leaf 20) (.leaf 36))) (.node (.node (.leaf 39) (.leaf 34) (.leaf 26)) (.node (.leaf 25) (.leaf 19) (.leaf 57)) (.node (.leaf 59) (.leaf 9) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 57) (.leaf 24) (.leaf 57)) (.node (.leaf 48) (.leaf 23) (.leaf 40)) (.node (.leaf 51) (.leaf 16) (.leaf 46))) (.node (.node (.leaf 48) (.leaf 18) (.leaf 39)) (.node (.leaf 45) (.leaf 32) (.leaf 48)) (.node (.leaf 42) (.leaf 11) (.leaf 31))) (.node (.node (.leaf 37) (.leaf 33) (.leaf 32)) (.node (.leaf 37) (.leaf 16) (.leaf 45)) (.node (.leaf 42) (.leaf 34) (.leaf 57))))
          (.node (.node (.node (.leaf 34) (.leaf 33) (.leaf 49)) (.node (.leaf 32) (.leaf 50) (.leaf 57)) (.node (.leaf 44) (.leaf 20) (.leaf 55))) (.node (.node (.leaf 27) (.leaf 39) (.leaf 34)) (.node (.leaf 41) (.leaf 30) (.leaf 40)) (.node (.leaf 34) (.leaf 34) (.leaf 52))) (.node (.node (.leaf 77) (.leaf 25) (.leaf 38)) (.node (.leaf 28) (.leaf 11) (.leaf 59)) (.node (.leaf 47) (.leaf 14) (.leaf 77))))
          (.node (.node (.node (.leaf 42) (.leaf 39) (.leaf 40)) (.node (.leaf 41) (.leaf 30) (.leaf 46)) (.node (.leaf 65) (.leaf 19) (.leaf 54))) (.node (.node (.leaf 36) (.leaf 23) (.leaf 29)) (.node (.leaf 32) (.leaf 14) (.leaf 68)) (.node (.leaf 36) (.leaf 23) (.leaf 48))) (.node (.node (.leaf 50) (.leaf 41) (.leaf 32)) (.node (.leaf 29) (.leaf 23) (.leaf 49)) (.node (.leaf 48) (.leaf 25) (.leaf 70)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 52) (.leaf 63)) (.node (.leaf 32) (.leaf 32) (.leaf 48)) (.node (.leaf 62) (.leaf 14) (.leaf 57))) (.node (.node (.leaf 35) (.leaf 23) (.leaf 27)) (.node (.leaf 49) (.leaf 32) (.leaf 38)) (.node (.leaf 56) (.leaf 12) (.leaf 40))) (.node (.node (.leaf 50) (.leaf 59) (.leaf 26)) (.node (.leaf 43) (.leaf 9) (.leaf 48)) (.node (.leaf 50) (.leaf 9) (.leaf 45))))
          (.node (.node (.node (.leaf 30) (.leaf 35) (.leaf 30)) (.node (.leaf 32) (.leaf 27) (.leaf 49)) (.node (.leaf 43) (.leaf 22) (.leaf 68))) (.node (.node (.leaf 36) (.leaf 32) (.leaf 23)) (.node (.leaf 59) (.leaf 20) (.leaf 66)) (.node (.leaf 44) (.leaf 30) (.leaf 59))) (.node (.node (.leaf 66) (.leaf 33) (.leaf 57)) (.node (.leaf 28) (.leaf 12) (.leaf 70)) (.node (.leaf 39) (.leaf 5) (.leaf 60))))
          (.node (.node (.node (.leaf 49) (.leaf 50) (.leaf 33)) (.node (.leaf 39) (.leaf 39) (.leaf 57)) (.node (.leaf 62) (.leaf 32) (.leaf 53))) (.node (.node (.leaf 48) (.leaf 21) (.leaf 32)) (.node (.leaf 55) (.leaf 14) (.leaf 61)) (.node (.leaf 50) (.leaf 41) (.leaf 47))) (.node (.node (.leaf 50) (.leaf 32) (.leaf 44)) (.node (.leaf 30) (.leaf 14) (.leaf 46)) (.node (.leaf 59) (.leaf 14) (.leaf 75)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 38) (.leaf 41)) (.node (.leaf 25) (.leaf 34) (.leaf 37)) (.node (.leaf 51) (.leaf 21) (.leaf 51))) (.node (.node (.leaf 33) (.leaf 25) (.leaf 26)) (.node (.leaf 61) (.leaf 32) (.leaf 43)) (.node (.leaf 59) (.leaf 12) (.leaf 36))) (.node (.node (.leaf 58) (.leaf 30) (.leaf 27)) (.node (.leaf 39) (.leaf 34) (.leaf 55)) (.node (.leaf 44) (.leaf 29) (.leaf 53))))
          (.node (.node (.node (.leaf 33) (.leaf 25) (.leaf 39)) (.node (.leaf 47) (.leaf 48) (.leaf 36)) (.node (.leaf 50) (.leaf 14) (.leaf 71))) (.node (.node (.leaf 43) (.leaf 20) (.leaf 30)) (.node (.leaf 28) (.leaf 18) (.leaf 64)) (.node (.leaf 50) (.leaf 28) (.leaf 43))) (.node (.node (.leaf 57) (.leaf 30) (.leaf 27)) (.node (.leaf 34) (.leaf 23) (.leaf 80)) (.node (.leaf 46) (.leaf 18) (.leaf 70))))
          (.node (.node (.node (.leaf 47) (.leaf 43) (.leaf 28)) (.node (.leaf 41) (.leaf 27) (.leaf 48)) (.node (.leaf 68) (.leaf 5) (.leaf 56))) (.node (.node (.leaf 32) (.leaf 37) (.leaf 36)) (.node (.leaf 43) (.leaf 14) (.leaf 51)) (.node (.leaf 56) (.leaf 17) (.leaf 32))) (.node (.node (.leaf 49) (.leaf 32) (.leaf 26)) (.node (.leaf 33) (.leaf 12) (.leaf 66)) (.node (.leaf 55) (.leaf 11) (.leaf 74)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 41) (.leaf 50)) (.node (.leaf 41) (.leaf 17) (.leaf 45)) (.node (.leaf 52) (.leaf 18) (.leaf 47))) (.node (.node (.leaf 38) (.leaf 23) (.leaf 29)) (.node (.leaf 42) (.leaf 24) (.leaf 54)) (.node (.leaf 36) (.leaf 23) (.leaf 34))) (.node (.node (.leaf 38) (.leaf 41) (.leaf 35)) (.node (.leaf 29) (.leaf 30) (.leaf 59)) (.node (.leaf 46) (.leaf 25) (.leaf 43))))
          (.node (.node (.node (.leaf 27) (.leaf 32) (.leaf 38)) (.node (.leaf 30) (.leaf 30) (.leaf 46)) (.node (.leaf 48) (.leaf 30) (.leaf 57))) (.node (.node (.leaf 32) (.leaf 24) (.leaf 29)) (.node (.leaf 28) (.leaf 32) (.leaf 38)) (.node (.leaf 48) (.leaf 41) (.leaf 59))) (.node (.node (.leaf 72) (.leaf 25) (.leaf 41)) (.node (.leaf 20) (.leaf 14) (.leaf 59)) (.node (.leaf 57) (.leaf 15) (.leaf 71))))
          (.node (.node (.node (.leaf 40) (.leaf 49) (.leaf 41)) (.node (.leaf 29) (.leaf 26) (.leaf 44)) (.node (.leaf 68) (.leaf 13) (.leaf 59))) (.node (.node (.leaf 36) (.leaf 32) (.leaf 35)) (.node (.leaf 34) (.leaf 24) (.leaf 68)) (.node (.leaf 38) (.leaf 11) (.leaf 65))) (.node (.node (.leaf 41) (.leaf 32) (.leaf 38)) (.node (.leaf 46) (.leaf 12) (.leaf 59)) (.node (.leaf 52) (.leaf 32) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 37) (.leaf 59) (.leaf 50)) (.node (.leaf 34) (.leaf 32) (.leaf 41)) (.node (.leaf 57) (.leaf 32) (.leaf 59))) (.node (.node (.leaf 57) (.leaf 25) (.leaf 34)) (.node (.leaf 40) (.leaf 21) (.leaf 39)) (.node (.leaf 45) (.leaf 20) (.leaf 39))) (.node (.node (.leaf 39) (.leaf 39) (.leaf 39)) (.node (.leaf 46) (.leaf 11) (.leaf 49)) (.node (.leaf 55) (.leaf 19) (.leaf 52))))
          (.node (.node (.node (.leaf 30) (.leaf 44) (.leaf 37)) (.node (.leaf 30) (.leaf 36) (.leaf 45)) (.node (.leaf 49) (.leaf 13) (.leaf 64))) (.node (.node (.leaf 32) (.leaf 26) (.leaf 20)) (.node (.leaf 41) (.leaf 30) (.leaf 48)) (.node (.leaf 43) (.leaf 21) (.leaf 53))) (.node (.node (.leaf 50) (.leaf 18) (.leaf 43)) (.node (.leaf 30) (.leaf 14) (.leaf 75)) (.node (.leaf 48) (.leaf 16) (.leaf 60))))
          (.node (.node (.node (.leaf 66) (.leaf 61) (.leaf 37)) (.node (.leaf 59) (.leaf 23) (.leaf 59)) (.node (.leaf 54) (.leaf 21) (.leaf 48))) (.node (.node (.leaf 33) (.leaf 23) (.leaf 39)) (.node (.leaf 43) (.leaf 16) (.leaf 58)) (.node (.leaf 39) (.leaf 28) (.leaf 41))) (.node (.node (.leaf 42) (.leaf 25) (.leaf 26)) (.node (.leaf 50) (.leaf 23) (.leaf 49)) (.node (.leaf 66) (.leaf 14) (.leaf 58)))))
        (.node
          (.node (.node (.node (.leaf 46) (.leaf 28) (.leaf 43)) (.node (.leaf 32) (.leaf 50) (.leaf 57)) (.node (.leaf 61) (.leaf 23) (.leaf 56))) (.node (.node (.leaf 27) (.leaf 32) (.leaf 34)) (.node (.leaf 54) (.leaf 30) (.leaf 36)) (.node (.leaf 39) (.leaf 14) (.leaf 38))) (.node (.node (.leaf 68) (.leaf 41) (.leaf 38)) (.node (.leaf 34) (.leaf 17) (.leaf 59)) (.node (.leaf 41) (.leaf 12) (.leaf 61))))
          (.node (.node (.node (.leaf 41) (.leaf 41) (.leaf 39)) (.node (.leaf 27) (.leaf 52) (.leaf 32)) (.node (.leaf 50) (.leaf 16) (.leaf 68))) (.node (.node (.leaf 36) (.leaf 24) (.leaf 13)) (.node (.leaf 50) (.leaf 17) (.leaf 50)) (.node (.leaf 42) (.leaf 25) (.leaf 36))) (.node (.node (.leaf 50) (.leaf 41) (.leaf 34)) (.node (.leaf 39) (.leaf 23) (.leaf 73)) (.node (.leaf 45) (.leaf 11) (.leaf 57))))
          (.node (.node (.node (.leaf 63) (.leaf 42) (.leaf 32)) (.node (.leaf 32) (.leaf 34) (.leaf 42)) (.node (.leaf 68) (.leaf 10) (.leaf 59))) (.node (.node (.leaf 35) (.leaf 24) (.leaf 34)) (.node (.leaf 32) (.leaf 32) (.leaf 42)) (.node (.leaf 62) (.leaf 25) (.leaf 50))) (.node (.node (.leaf 38) (.leaf 30) (.leaf 25)) (.node (.leaf 43) (.leaf 15) (.leaf 67)) (.node (.leaf 57) (.leaf 16) (.leaf 57))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 28) (.leaf 48)) (.node (.leaf 32) (.leaf 19) (.leaf 43)) (.node (.leaf 59) (.leaf 13) (.leaf 53))) (.node (.node (.leaf 41) (.leaf 15) (.leaf 18)) (.node (.leaf 40) (.leaf 20) (.leaf 42)) (.node (.leaf 41) (.leaf 9) (.leaf 48))) (.node (.node (.leaf 48) (.leaf 29) (.leaf 56)) (.node (.leaf 41) (.leaf 19) (.leaf 52)) (.node (.leaf 40) (.leaf 28) (.leaf 43))))
          (.node (.node (.node (.leaf 36) (.leaf 34) (.leaf 50)) (.node (.leaf 32) (.leaf 31) (.leaf 52)) (.node (.leaf 65) (.leaf 32) (.leaf 54))) (.node (.node (.leaf 39) (.leaf 28) (.leaf 34)) (.node (.leaf 33) (.leaf 21) (.leaf 43)) (.node (.leaf 41) (.leaf 37) (.leaf 41))) (.node (.node (.leaf 54) (.leaf 32) (.leaf 44)) (.node (.leaf 30) (.leaf 21) (.leaf 66)) (.node (.leaf 59) (.leaf 12) (.leaf 77))))
          (.node (.node (.node (.leaf 36) (.leaf 40) (.leaf 41)) (.node (.leaf 30) (.leaf 34) (.leaf 49)) (.node (.leaf 62) (.leaf 16) (.leaf 55))) (.node (.node (.leaf 27) (.leaf 21) (.leaf 38)) (.node (.leaf 25) (.leaf 23) (.leaf 56)) (.node (.leaf 48) (.leaf 14) (.leaf 43))) (.node (.node (.leaf 37) (.leaf 30) (.leaf 34)) (.node (.leaf 39) (.leaf 14) (.leaf 63)) (.node (.leaf 57) (.leaf 16) (.leaf 77)))))
        (.node
          (.node (.node (.node (.leaf 48) (.leaf 41) (.leaf 52)) (.node (.leaf 48) (.leaf 41) (.leaf 41)) (.node (.leaf 70) (.leaf 21) (.leaf 47))) (.node (.node (.leaf 45) (.leaf 30) (.leaf 19)) (.node (.leaf 50) (.leaf 23) (.leaf 48)) (.node (.leaf 36) (.leaf 21) (.leaf 32))) (.node (.node (.leaf 44) (.leaf 59) (.leaf 27)) (.node (.leaf 33) (.leaf 23) (.leaf 58)) (.node (.leaf 50) (.leaf 18) (.leaf 47))))
          (.node (.node (.node (.leaf 33) (.leaf 43) (.leaf 40)) (.node (.leaf 39) (.leaf 31) (.leaf 38)) (.node (.leaf 59) (.leaf 23) (.leaf 64))) (.node (.node (.leaf 41) (.leaf 44) (.leaf 23)) (.node (.leaf 39) (.leaf 18) (.leaf 54)) (.node (.leaf 47) (.leaf 18) (.leaf 57))) (.node (.node (.leaf 59) (.leaf 32) (.leaf 32)) (.node (.leaf 27) (.leaf 7) (.leaf 53)) (.node (.leaf 48) (.leaf 11) (.leaf 61))))
          (.node (.node (.node (.leaf 43) (.leaf 54) (.leaf 24)) (.node (.leaf 48) (.leaf 23) (.leaf 47)) (.node (.leaf 59) (.leaf 12) (.leaf 52))) (.node (.node (.leaf 38) (.leaf 23) (.leaf 23)) (.node (.leaf 36) (.leaf 17) (.leaf 51)) (.node (.leaf 41) (.leaf 25) (.leaf 43))) (.node (.node (.leaf 39) (.leaf 20) (.leaf 32)) (.node (.leaf 50) (.leaf 9) (.leaf 47)) (.node (.leaf 61) (.leaf 25) (.leaf 54)))))
        (.node
          (.node (.node (.node (.leaf 44) (.leaf 50) (.leaf 36)) (.node (.leaf 26) (.leaf 30) (.leaf 45)) (.node (.leaf 68) (.leaf 8) (.leaf 55))) (.node (.node (.leaf 34) (.leaf 39) (.leaf 34)) (.node (.leaf 50) (.leaf 39) (.leaf 36)) (.node (.leaf 59) (.leaf 18) (.leaf 38))) (.node (.node (.leaf 47) (.leaf 32) (.leaf 34)) (.node (.leaf 41) (.leaf 41) (.leaf 45)) (.node (.leaf 50) (.leaf 13) (.leaf 57))))
          (.node (.node (.node (.leaf 32) (.leaf 32) (.leaf 31)) (.node (.leaf 36) (.leaf 41) (.leaf 41)) (.node (.leaf 62) (.leaf 15) (.leaf 68))) (.node (.node (.leaf 38) (.leaf 32) (.leaf 17)) (.node (.leaf 50) (.leaf 21) (.leaf 59)) (.node (.leaf 41) (.leaf 23) (.leaf 57))) (.node (.node (.leaf 48) (.leaf 20) (.leaf 48)) (.node (.leaf 41) (.leaf 14) (.leaf 80)) (.node (.leaf 49) (.leaf 5) (.leaf 67))))
          (.node (.node (.node (.leaf 50) (.leaf 40) (.leaf 29)) (.node (.leaf 35) (.leaf 19) (.leaf 40)) (.node (.leaf 57) (.leaf 15) (.leaf 66))) (.node (.node (.leaf 56) (.leaf 23) (.leaf 32)) (.node (.leaf 28) (.leaf 25) (.leaf 49)) (.node (.leaf 47) (.leaf 23) (.leaf 50))) (.node (.node (.leaf 50) (.leaf 27) (.leaf 26)) (.node (.leaf 25) (.leaf 21) (.leaf 60)) (.node (.leaf 53) (.leaf 7) (.leaf 77))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 33) (.leaf 52)) (.node (.leaf 35) (.leaf 19) (.leaf 45)) (.node (.leaf 52) (.leaf 14) (.leaf 66))) (.node (.node (.leaf 44) (.leaf 16) (.leaf 19)) (.node (.leaf 41) (.leaf 24) (.leaf 41)) (.node (.leaf 41) (.leaf 14) (.leaf 33))) (.node (.node (.leaf 39) (.leaf 30) (.leaf 43)) (.node (.leaf 34) (.leaf 17) (.leaf 50)) (.node (.leaf 33) (.leaf 25) (.leaf 45))))
          (.node (.node (.node (.leaf 47) (.leaf 25) (.leaf 55)) (.node (.leaf 48) (.leaf 48) (.leaf 59)) (.node (.leaf 45) (.leaf 21) (.leaf 61))) (.node (.node (.leaf 33) (.leaf 32) (.leaf 27)) (.node (.leaf 28) (.leaf 23) (.leaf 44)) (.node (.leaf 34) (.leaf 43) (.leaf 39))) (.node (.node (.leaf 59) (.leaf 26) (.leaf 43)) (.node (.leaf 25) (.leaf 25) (.leaf 61)) (.node (.leaf 50) (.leaf 16) (.leaf 66))))
          (.node (.node (.node (.leaf 41) (.leaf 50) (.leaf 45)) (.node (.leaf 33) (.leaf 31) (.leaf 66)) (.node (.leaf 80) (.leaf 23) (.leaf 57))) (.node (.node (.leaf 43) (.leaf 18) (.leaf 34)) (.node (.leaf 41) (.leaf 9) (.leaf 70)) (.node (.leaf 39) (.leaf 10) (.leaf 52))) (.node (.node (.leaf 42) (.leaf 39) (.leaf 31)) (.node (.leaf 33) (.leaf 18) (.leaf 48)) (.node (.leaf 47) (.leaf 28) (.leaf 71)))))
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 39) (.leaf 55)) (.node (.leaf 43) (.leaf 21) (.leaf 46)) (.node (.leaf 57) (.leaf 12) (.leaf 64))) (.node (.node (.leaf 32) (.leaf 25) (.leaf 28)) (.node (.leaf 57) (.leaf 48) (.leaf 39)) (.node (.leaf 40) (.leaf 25) (.leaf 35))) (.node (.node (.leaf 46) (.leaf 48) (.leaf 32)) (.node (.leaf 43) (.leaf 9) (.leaf 68)) (.node (.leaf 48) (.leaf 16) (.leaf 50))))
          (.node (.node (.node (.leaf 31) (.leaf 32) (.leaf 36)) (.node (.leaf 32) (.leaf 32) (.leaf 41)) (.node (.leaf 43) (.leaf 14) (.leaf 59))) (.node (.node (.leaf 29) (.leaf 44) (.leaf 27)) (.node (.leaf 49) (.leaf 18) (.leaf 59)) (.node (.leaf 57) (.leaf 22) (.leaf 52))) (.node (.node (.leaf 55) (.leaf 22) (.leaf 42)) (.node (.leaf 34) (.leaf 21) (.leaf 59)) (.node (.leaf 40) (.leaf 12) (.leaf 51))))
          (.node (.node (.node (.leaf 52) (.leaf 44) (.leaf 25)) (.node (.leaf 38) (.leaf 19) (.leaf 63)) (.node (.leaf 59) (.leaf 30) (.leaf 57))) (.node (.node (.leaf 34) (.leaf 18) (.leaf 41)) (.node (.leaf 40) (.leaf 15) (.leaf 75)) (.node (.leaf 46) (.leaf 21) (.leaf 41))) (.node (.node (.leaf 46) (.leaf 30) (.leaf 47)) (.node (.leaf 29) (.leaf 20) (.leaf 50)) (.node (.leaf 68) (.leaf 32) (.leaf 59)))))
        (.node
          (.node (.node (.node (.leaf 48) (.leaf 50) (.leaf 33)) (.node (.leaf 32) (.leaf 29) (.leaf 42)) (.node (.leaf 49) (.leaf 18) (.leaf 52))) (.node (.node (.leaf 48) (.leaf 23) (.leaf 32)) (.node (.leaf 62) (.leaf 32) (.leaf 40)) (.node (.leaf 48) (.leaf 10) (.leaf 39))) (.node (.node (.leaf 57) (.leaf 35) (.leaf 32)) (.node (.leaf 36) (.leaf 26) (.leaf 51)) (.node (.leaf 38) (.leaf 16) (.leaf 51))))
          (.node (.node (.node (.leaf 37) (.leaf 27) (.leaf 32)) (.node (.leaf 34) (.leaf 41) (.leaf 37)) (.node (.leaf 48) (.leaf 15) (.leaf 75))) (.node (.node (.leaf 41) (.leaf 21) (.leaf 25)) (.node (.leaf 30) (.leaf 18) (.leaf 55)) (.node (.leaf 46) (.leaf 39) (.leaf 45))) (.node (.node (.leaf 52) (.leaf 30) (.leaf 33)) (.node (.leaf 23) (.leaf 11) (.leaf 68)) (.node (.leaf 66) (.leaf 16) (.leaf 70))))
          (.node (.node (.node (.leaf 59) (.leaf 41) (.leaf 39)) (.node (.leaf 57) (.leaf 28) (.leaf 36)) (.node (.leaf 70) (.leaf 14) (.leaf 61))) (.node (.node (.leaf 43) (.leaf 30) (.leaf 29)) (.node (.leaf 33) (.leaf 19) (.leaf 59)) (.node (.leaf 57) (.leaf 12) (.leaf 41))) (.node (.node (.leaf 55) (.leaf 48) (.leaf 26)) (.node (.leaf 30) (.leaf 25) (.leaf 77)) (.node (.leaf 61) (.leaf 12) (.leaf 80)))))))
private def tropW10_2 : TriTree :=
  .node
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 47) (.leaf 28) (.leaf 42)) (.node (.leaf 32) (.leaf 30) (.leaf 48)) (.node (.leaf 46) (.leaf 15) (.leaf 50))) (.node (.node (.leaf 43) (.leaf 17) (.leaf 21)) (.node (.leaf 41) (.leaf 25) (.leaf 50)) (.node (.leaf 37) (.leaf 10) (.leaf 32))) (.node (.node (.leaf 48) (.leaf 33) (.leaf 34)) (.node (.leaf 33) (.leaf 24) (.leaf 52)) (.node (.leaf 43) (.leaf 41) (.leaf 41))))
          (.node (.node (.node (.leaf 32) (.leaf 41) (.leaf 50)) (.node (.leaf 33) (.leaf 39) (.leaf 45)) (.node (.leaf 54) (.leaf 23) (.leaf 60))) (.node (.node (.leaf 22) (.leaf 26) (.leaf 41)) (.node (.leaf 39) (.leaf 47) (.leaf 43)) (.node (.leaf 35) (.leaf 32) (.leaf 51))) (.node (.node (.leaf 66) (.leaf 20) (.leaf 47)) (.node (.leaf 30) (.leaf 25) (.leaf 59)) (.node (.leaf 64) (.leaf 12) (.leaf 65))))
          (.node (.node (.node (.leaf 43) (.leaf 57) (.leaf 32)) (.node (.leaf 27) (.leaf 32) (.leaf 43)) (.node (.leaf 80) (.leaf 23) (.leaf 54))) (.node (.node (.leaf 32) (.leaf 39) (.leaf 50)) (.node (.leaf 28) (.leaf 20) (.leaf 72)) (.node (.leaf 48) (.leaf 21) (.leaf 59))) (.node (.node (.leaf 41) (.leaf 32) (.leaf 32)) (.node (.leaf 41) (.leaf 10) (.leaf 66)) (.node (.leaf 51) (.leaf 16) (.leaf 77)))))
        (.node
          (.node (.node (.node (.leaf 32) (.leaf 49) (.leaf 61)) (.node (.leaf 34) (.leaf 31) (.leaf 44)) (.node (.leaf 66) (.leaf 38) (.leaf 50))) (.node (.node (.leaf 42) (.leaf 34) (.leaf 20)) (.node (.leaf 50) (.leaf 23) (.leaf 48)) (.node (.leaf 43) (.leaf 23) (.leaf 56))) (.node (.node (.leaf 44) (.leaf 38) (.leaf 24)) (.node (.leaf 59) (.leaf 14) (.leaf 47)) (.node (.leaf 54) (.leaf 23) (.leaf 57))))
          (.node (.node (.node (.leaf 34) (.leaf 40) (.leaf 50)) (.node (.leaf 35) (.leaf 27) (.leaf 50)) (.node (.leaf 59) (.leaf 14) (.leaf 66))) (.node (.node (.leaf 47) (.leaf 29) (.leaf 32)) (.node (.leaf 38) (.leaf 25) (.leaf 45)) (.node (.leaf 45) (.leaf 18) (.leaf 61))) (.node (.node (.leaf 57) (.leaf 18) (.leaf 41)) (.node (.leaf 30) (.leaf 7) (.leaf 77)) (.node (.leaf 38) (.leaf 14) (.leaf 68))))
          (.node (.node (.node (.leaf 59) (.leaf 62) (.leaf 31)) (.node (.leaf 41) (.leaf 20) (.leaf 50)) (.node (.leaf 59) (.leaf 23) (.leaf 47))) (.node (.node (.leaf 27) (.leaf 25) (.leaf 29)) (.node (.leaf 41) (.leaf 15) (.leaf 56)) (.node (.leaf 44) (.leaf 37) (.leaf 36))) (.node (.node (.leaf 39) (.leaf 26) (.leaf 26)) (.node (.leaf 38) (.leaf 10) (.leaf 57)) (.node (.leaf 68) (.leaf 16) (.leaf 61)))))
        (.node
          (.node (.node (.node (.leaf 65) (.leaf 30) (.leaf 50)) (.node (.leaf 38) (.leaf 46) (.leaf 43)) (.node (.leaf 59) (.leaf 14) (.leaf 49))) (.node (.node (.leaf 33) (.leaf 23) (.leaf 23)) (.node (.leaf 50) (.leaf 34) (.leaf 45)) (.node (.leaf 41) (.leaf 7) (.leaf 43))) (.node (.node (.leaf 59) (.leaf 57) (.leaf 41)) (.node (.leaf 34) (.leaf 25) (.leaf 49)) (.node (.leaf 38) (.leaf 16) (.leaf 74))))
          (.node (.node (.node (.leaf 39) (.leaf 30) (.leaf 27)) (.node (.leaf 27) (.leaf 46) (.leaf 48)) (.node (.leaf 48) (.leaf 15) (.leaf 75))) (.node (.node (.leaf 43) (.leaf 18) (.leaf 25)) (.node (.leaf 37) (.leaf 23) (.leaf 57)) (.node (.leaf 44) (.leaf 24) (.leaf 42))) (.node (.node (.leaf 57) (.leaf 32) (.leaf 36)) (.node (.leaf 30) (.leaf 18) (.leaf 63)) (.node (.leaf 48) (.leaf 23) (.leaf 60))))
          (.node (.node (.node (.leaf 53) (.leaf 41) (.leaf 39)) (.node (.leaf 43) (.leaf 16) (.leaf 41)) (.node (.leaf 75) (.leaf 8) (.leaf 68))) (.node (.node (.leaf 32) (.leaf 26) (.leaf 41)) (.node (.leaf 37) (.leaf 38) (.leaf 45)) (.node (.leaf 59) (.leaf 32) (.leaf 36))) (.node (.node (.leaf 50) (.leaf 25) (.leaf 32)) (.node (.leaf 39) (.leaf 23) (.leaf 80)) (.node (.leaf 58) (.leaf 30) (.leaf 63))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 39) (.leaf 44)) (.node (.leaf 41) (.leaf 23) (.leaf 36)) (.node (.leaf 49) (.leaf 23) (.leaf 52))) (.node (.node (.leaf 47) (.leaf 29) (.leaf 30)) (.node (.leaf 43) (.leaf 24) (.leaf 35)) (.node (.leaf 57) (.leaf 21) (.leaf 34))) (.node (.node (.leaf 42) (.leaf 27) (.leaf 40)) (.node (.leaf 41) (.leaf 20) (.leaf 46)) (.node (.leaf 36) (.leaf 18) (.leaf 44))))
          (.node (.node (.node (.leaf 38) (.leaf 28) (.leaf 48)) (.node (.leaf 38) (.leaf 33) (.leaf 38)) (.node (.leaf 59) (.leaf 39) (.leaf 66))) (.node (.node (.leaf 27) (.leaf 34) (.leaf 22)) (.node (.leaf 39) (.leaf 23) (.leaf 57)) (.node (.leaf 32) (.leaf 24) (.leaf 40))) (.node (.node (.leaf 61) (.leaf 24) (.leaf 57)) (.node (.leaf 23) (.leaf 32) (.leaf 55)) (.node (.leaf 50) (.leaf 14) (.leaf 79))))
          (.node (.node (.node (.leaf 36) (.leaf 50) (.leaf 26)) (.node (.leaf 34) (.leaf 23) (.leaf 54)) (.node (.leaf 62) (.leaf 24) (.leaf 61))) (.node (.node (.leaf 28) (.leaf 29) (.leaf 28)) (.node (.leaf 32) (.leaf 17) (.leaf 53)) (.node (.leaf 42) (.leaf 16) (.leaf 41))) (.node (.node (.leaf 50) (.leaf 35) (.leaf 25)) (.node (.leaf 34) (.leaf 7) (.leaf 53)) (.node (.leaf 42) (.leaf 17) (.leaf 66)))))
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 38) (.leaf 42)) (.node (.leaf 38) (.leaf 41) (.leaf 48)) (.node (.leaf 67) (.leaf 23) (.leaf 59))) (.node (.node (.leaf 41) (.leaf 29) (.leaf 18)) (.node (.leaf 48) (.leaf 32) (.leaf 42)) (.node (.leaf 41) (.leaf 32) (.leaf 45))) (.node (.node (.leaf 49) (.leaf 41) (.leaf 30)) (.node (.leaf 39) (.leaf 11) (.leaf 57)) (.node (.leaf 42) (.leaf 25) (.leaf 56))))
          (.node (.node (.node (.leaf 48) (.leaf 41) (.leaf 38)) (.node (.leaf 56) (.leaf 41) (.leaf 50)) (.node (.leaf 52) (.leaf 25) (.leaf 77))) (.node (.node (.leaf 27) (.leaf 35) (.leaf 27)) (.node (.leaf 50) (.leaf 32) (.leaf 49)) (.node (.leaf 52) (.leaf 23) (.leaf 56))) (.node (.node (.leaf 53) (.leaf 38) (.leaf 41)) (.node (.leaf 34) (.leaf 12) (.leaf 68)) (.node (.leaf 43) (.leaf 7) (.leaf 58))))
          (.node (.node (.node (.leaf 41) (.leaf 50) (.leaf 27)) (.node (.leaf 44) (.leaf 30) (.leaf 59)) (.node (.leaf 62) (.leaf 12) (.leaf 51))) (.node (.node (.leaf 41) (.leaf 32) (.leaf 25)) (.node (.leaf 41) (.leaf 23) (.leaf 52)) (.node (.leaf 49) (.leaf 24) (.leaf 50))) (.node (.node (.leaf 36) (.leaf 27) (.leaf 44)) (.node (.leaf 38) (.leaf 21) (.leaf 53)) (.node (.leaf 56) (.leaf 27) (.leaf 46)))))
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 37) (.leaf 50)) (.node (.leaf 33) (.leaf 39) (.leaf 47)) (.node (.leaf 61) (.leaf 8) (.leaf 56))) (.node (.node (.leaf 32) (.leaf 19) (.leaf 41)) (.node (.leaf 52) (.leaf 48) (.leaf 38)) (.node (.leaf 41) (.leaf 13) (.leaf 35))) (.node (.node (.leaf 49) (.leaf 43) (.leaf 28)) (.node (.leaf 41) (.leaf 19) (.leaf 48)) (.node (.leaf 48) (.leaf 28) (.leaf 50))))
          (.node (.node (.node (.leaf 32) (.leaf 37) (.leaf 34)) (.node (.leaf 41) (.leaf 33) (.leaf 29)) (.node (.leaf 58) (.leaf 23) (.leaf 70))) (.node (.node (.leaf 45) (.leaf 39) (.leaf 30)) (.node (.leaf 40) (.leaf 32) (.leaf 53)) (.node (.leaf 38) (.leaf 27) (.leaf 40))) (.node (.node (.leaf 45) (.leaf 22) (.leaf 34)) (.node (.leaf 41) (.leaf 18) (.leaf 71)) (.node (.leaf 52) (.leaf 12) (.leaf 77))))
          (.node (.node (.node (.leaf 57) (.leaf 43) (.leaf 31)) (.node (.leaf 32) (.leaf 18) (.leaf 43)) (.node (.leaf 53) (.leaf 16) (.leaf 68))) (.node (.node (.leaf 40) (.leaf 34) (.leaf 21)) (.node (.leaf 29) (.leaf 23) (.leaf 59)) (.node (.leaf 47) (.leaf 21) (.leaf 36))) (.node (.node (.leaf 48) (.leaf 38) (.leaf 23)) (.node (.leaf 27) (.leaf 32) (.leaf 56)) (.node (.leaf 51) (.leaf 9) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 43) (.leaf 39) (.leaf 50)) (.node (.leaf 28) (.leaf 25) (.leaf 50)) (.node (.leaf 47) (.leaf 21) (.leaf 59))) (.node (.node (.leaf 57) (.leaf 13) (.leaf 23)) (.node (.leaf 36) (.leaf 25) (.leaf 41)) (.node (.leaf 43) (.leaf 16) (.leaf 26))) (.node (.node (.leaf 40) (.leaf 34) (.leaf 41)) (.node (.leaf 31) (.leaf 12) (.leaf 46)) (.node (.leaf 36) (.leaf 27) (.leaf 43))))
          (.node (.node (.node (.leaf 38) (.leaf 32) (.leaf 52)) (.node (.leaf 34) (.leaf 41) (.leaf 47)) (.node (.leaf 45) (.leaf 23) (.leaf 75))) (.node (.node (.leaf 25) (.leaf 33) (.leaf 29)) (.node (.leaf 31) (.leaf 32) (.leaf 43)) (.node (.leaf 41) (.leaf 44) (.leaf 50))) (.node (.node (.leaf 68) (.leaf 25) (.leaf 43)) (.node (.leaf 32) (.leaf 20) (.leaf 57)) (.node (.leaf 59) (.leaf 7) (.leaf 79))))
          (.node (.node (.node (.leaf 57) (.leaf 48) (.leaf 50)) (.node (.leaf 48) (.leaf 41) (.leaf 59)) (.node (.leaf 80) (.leaf 13) (.leaf 58))) (.node (.node (.leaf 33) (.leaf 18) (.leaf 29)) (.node (.leaf 29) (.leaf 6) (.leaf 59)) (.node (.leaf 40) (.leaf 23) (.leaf 39))) (.node (.node (.leaf 38) (.leaf 56) (.leaf 41)) (.node (.leaf 33) (.leaf 13) (.leaf 59)) (.node (.leaf 49) (.leaf 22) (.leaf 66)))))
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 50) (.leaf 68)) (.node (.leaf 41) (.leaf 22) (.leaf 65)) (.node (.leaf 60) (.leaf 8) (.leaf 55))) (.node (.node (.leaf 41) (.leaf 32) (.leaf 22)) (.node (.leaf 52) (.leaf 34) (.leaf 41)) (.node (.leaf 43) (.leaf 21) (.leaf 36))) (.node (.node (.leaf 66) (.leaf 44) (.leaf 22)) (.node (.leaf 59) (.leaf 21) (.leaf 59)) (.node (.leaf 41) (.leaf 23) (.leaf 55))))
          (.node (.node (.node (.leaf 33) (.leaf 41) (.leaf 31)) (.node (.leaf 43) (.leaf 32) (.leaf 43)) (.node (.leaf 50) (.leaf 32) (.leaf 62))) (.node (.node (.leaf 42) (.leaf 38) (.leaf 31)) (.node (.leaf 55) (.leaf 21) (.leaf 52)) (.node (.leaf 59) (.leaf 32) (.leaf 50))) (.node (.node (.leaf 61) (.leaf 29) (.leaf 43)) (.node (.leaf 34) (.leaf 5) (.leaf 63)) (.node (.leaf 44) (.leaf 5) (.leaf 61))))
          (.node (.node (.node (.leaf 39) (.leaf 44) (.leaf 37)) (.node (.leaf 43) (.leaf 25) (.leaf 53)) (.node (.leaf 59) (.leaf 17) (.leaf 44))) (.node (.node (.leaf 28) (.leaf 18) (.leaf 30)) (.node (.leaf 45) (.leaf 21) (.leaf 59)) (.node (.leaf 62) (.leaf 23) (.leaf 50))) (.node (.node (.leaf 41) (.leaf 25) (.leaf 36)) (.node (.leaf 34) (.leaf 18) (.leaf 48)) (.node (.leaf 70) (.leaf 16) (.leaf 68)))))
        (.node
          (.node (.node (.node (.leaf 52) (.leaf 40) (.leaf 41)) (.node (.leaf 22) (.leaf 33) (.leaf 41)) (.node (.leaf 48) (.leaf 18) (.leaf 42))) (.node (.node (.leaf 34) (.leaf 15) (.leaf 23)) (.node (.leaf 55) (.leaf 43) (.leaf 56)) (.node (.leaf 46) (.leaf 4) (.leaf 29))) (.node (.node (.leaf 64) (.leaf 32) (.leaf 30)) (.node (.leaf 34) (.leaf 36) (.leaf 54)) (.node (.leaf 39) (.leaf 14) (.leaf 52))))
          (.node (.node (.node (.leaf 35) (.leaf 24) (.leaf 31)) (.node (.leaf 32) (.leaf 41) (.leaf 42)) (.node (.leaf 62) (.leaf 21) (.leaf 80))) (.node (.node (.leaf 36) (.leaf 23) (.leaf 32)) (.node (.leaf 36) (.leaf 21) (.leaf 61)) (.node (.leaf 41) (.leaf 32) (.leaf 41))) (.node (.node (.leaf 50) (.leaf 23) (.leaf 24)) (.node (.leaf 27) (.leaf 23) (.leaf 68)) (.node (.leaf 59) (.leaf 7) (.leaf 80))))
          (.node (.node (.node (.leaf 52) (.leaf 36) (.leaf 34)) (.node (.leaf 42) (.leaf 22) (.leaf 36)) (.node (.leaf 59) (.leaf 9) (.leaf 59))) (.node (.node (.leaf 41) (.leaf 31) (.leaf 31)) (.node (.leaf 25) (.leaf 23) (.leaf 50)) (.node (.leaf 62) (.leaf 18) (.leaf 34))) (.node (.node (.leaf 54) (.leaf 34) (.leaf 30)) (.node (.leaf 26) (.leaf 21) (.leaf 59)) (.node (.leaf 75) (.leaf 11) (.leaf 80)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 31) (.leaf 35)) (.node (.leaf 47) (.leaf 26) (.leaf 52)) (.node (.leaf 50) (.leaf 10) (.leaf 51))) (.node (.node (.leaf 43) (.leaf 16) (.leaf 27)) (.node (.leaf 33) (.leaf 32) (.leaf 59)) (.node (.leaf 42) (.leaf 23) (.leaf 41))) (.node (.node (.leaf 38) (.leaf 48) (.leaf 43)) (.node (.leaf 34) (.leaf 32) (.leaf 51)) (.node (.leaf 40) (.leaf 41) (.leaf 42))))
          (.node (.node (.node (.leaf 39) (.leaf 28) (.leaf 42)) (.node (.leaf 32) (.leaf 36) (.leaf 48)) (.node (.leaf 48) (.leaf 32) (.leaf 56))) (.node (.node (.leaf 25) (.leaf 32) (.leaf 41)) (.node (.leaf 32) (.leaf 34) (.leaf 45)) (.node (.leaf 37) (.leaf 44) (.leaf 57))) (.node (.node (.leaf 64) (.leaf 24) (.leaf 52)) (.node (.leaf 24) (.leaf 21) (.leaf 54)) (.node (.leaf 55) (.leaf 23) (.leaf 66))))
          (.node (.node (.node (.leaf 45) (.leaf 52) (.leaf 50)) (.node (.leaf 33) (.leaf 20) (.leaf 41)) (.node (.leaf 68) (.leaf 11) (.leaf 51))) (.node (.node (.leaf 37) (.leaf 19) (.leaf 45)) (.node (.leaf 39) (.leaf 20) (.leaf 77)) (.node (.leaf 36) (.leaf 11) (.leaf 49))) (.node (.node (.leaf 37) (.leaf 43) (.leaf 22)) (.node (.leaf 39) (.leaf 7) (.leaf 55)) (.node (.leaf 59) (.leaf 30) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 55) (.leaf 50)) (.node (.leaf 41) (.leaf 30) (.leaf 43)) (.node (.leaf 77) (.leaf 19) (.leaf 57))) (.node (.node (.leaf 43) (.leaf 27) (.leaf 30)) (.node (.leaf 42) (.leaf 19) (.leaf 36)) (.node (.leaf 48) (.leaf 18) (.leaf 40))) (.node (.node (.leaf 45) (.leaf 43) (.leaf 25)) (.node (.leaf 48) (.leaf 18) (.leaf 47)) (.node (.leaf 50) (.leaf 32) (.leaf 52))))
          (.node (.node (.node (.leaf 32) (.leaf 43) (.leaf 48)) (.node (.leaf 32) (.leaf 33) (.leaf 38)) (.node (.leaf 50) (.leaf 16) (.leaf 57))) (.node (.node (.leaf 36) (.leaf 34) (.leaf 32)) (.node (.leaf 50) (.leaf 30) (.leaf 47)) (.node (.leaf 43) (.leaf 21) (.leaf 66))) (.node (.node (.leaf 58) (.leaf 16) (.leaf 38)) (.node (.leaf 41) (.leaf 16) (.leaf 64)) (.node (.leaf 43) (.leaf 7) (.leaf 68))))
          (.node (.node (.node (.leaf 51) (.leaf 44) (.leaf 31)) (.node (.leaf 47) (.leaf 25) (.leaf 57)) (.node (.leaf 59) (.leaf 11) (.leaf 49))) (.node (.node (.leaf 32) (.leaf 28) (.leaf 36)) (.node (.leaf 32) (.leaf 11) (.leaf 61)) (.node (.leaf 43) (.leaf 30) (.leaf 30))) (.node (.node (.leaf 34) (.leaf 32) (.leaf 26)) (.node (.leaf 50) (.leaf 23) (.leaf 52)) (.node (.leaf 72) (.leaf 16) (.leaf 52)))))
        (.node
          (.node (.node (.node (.leaf 59) (.leaf 35) (.leaf 37)) (.node (.leaf 26) (.leaf 41) (.leaf 43)) (.node (.leaf 66) (.leaf 23) (.leaf 60))) (.node (.node (.leaf 24) (.leaf 27) (.leaf 30)) (.node (.leaf 61) (.leaf 32) (.leaf 47)) (.node (.leaf 44) (.leaf 12) (.leaf 33))) (.node (.node (.leaf 50) (.leaf 42) (.leaf 31)) (.node (.leaf 35) (.leaf 23) (.leaf 55)) (.node (.leaf 48) (.leaf 11) (.leaf 59))))
          (.node (.node (.node (.leaf 56) (.leaf 25) (.leaf 35)) (.node (.leaf 27) (.leaf 59) (.leaf 39)) (.node (.leaf 47) (.leaf 9) (.leaf 77))) (.node (.node (.leaf 33) (.leaf 15) (.leaf 21)) (.node (.leaf 50) (.leaf 16) (.leaf 57)) (.node (.leaf 50) (.leaf 26) (.leaf 43))) (.node (.node (.leaf 42) (.leaf 47) (.leaf 41)) (.node (.leaf 34) (.leaf 13) (.leaf 68)) (.node (.leaf 43) (.leaf 18) (.leaf 58))))
          (.node (.node (.node (.leaf 61) (.leaf 31) (.leaf 28)) (.node (.leaf 41) (.leaf 30) (.leaf 57)) (.node (.leaf 77) (.leaf 12) (.leaf 70))) (.node (.node (.leaf 41) (.leaf 32) (.leaf 43)) (.node (.leaf 31) (.leaf 19) (.leaf 51)) (.node (.leaf 50) (.leaf 39) (.leaf 50))) (.node (.node (.leaf 42) (.leaf 32) (.leaf 30)) (.node (.leaf 48) (.leaf 11) (.leaf 66)) (.node (.leaf 56) (.leaf 16) (.leaf 77))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 32) (.leaf 45)) (.node (.leaf 24) (.leaf 32) (.leaf 34)) (.node (.leaf 57) (.leaf 14) (.leaf 47))) (.node (.node (.leaf 52) (.leaf 16) (.leaf 25)) (.node (.leaf 50) (.leaf 23) (.leaf 40)) (.node (.leaf 43) (.leaf 10) (.leaf 28))) (.node (.node (.leaf 41) (.leaf 33) (.leaf 43)) (.node (.leaf 34) (.leaf 21) (.leaf 66)) (.node (.leaf 45) (.leaf 18) (.leaf 35))))
          (.node (.node (.node (.leaf 43) (.leaf 39) (.leaf 41)) (.node (.leaf 41) (.leaf 30) (.leaf 50)) (.node (.leaf 49) (.leaf 34) (.leaf 59))) (.node (.node (.leaf 27) (.leaf 29) (.leaf 30)) (.node (.leaf 27) (.leaf 17) (.leaf 43)) (.node (.leaf 47) (.leaf 27) (.leaf 50))) (.node (.node (.leaf 54) (.leaf 25) (.leaf 59)) (.node (.leaf 19) (.leaf 23) (.leaf 61)) (.node (.leaf 57) (.leaf 19) (.leaf 80))))
          (.node (.node (.node (.leaf 42) (.leaf 42) (.leaf 29)) (.node (.leaf 36) (.leaf 30) (.leaf 39)) (.node (.leaf 62) (.leaf 23) (.leaf 75))) (.node (.node (.leaf 24) (.leaf 20) (.leaf 39)) (.node (.leaf 39) (.leaf 23) (.leaf 68)) (.node (.leaf 41) (.leaf 17) (.leaf 38))) (.node (.node (.leaf 48) (.leaf 32) (.leaf 31)) (.node (.leaf 41) (.leaf 12) (.leaf 57)) (.node (.leaf 45) (.leaf 13) (.leaf 79)))))
        (.node
          (.node (.node (.node (.leaf 38) (.leaf 50) (.leaf 50)) (.node (.leaf 43) (.leaf 32) (.leaf 52)) (.node (.leaf 80) (.leaf 12) (.leaf 53))) (.node (.node (.leaf 38) (.leaf 41) (.leaf 16)) (.node (.leaf 44) (.leaf 41) (.leaf 41)) (.node (.leaf 36) (.leaf 23) (.leaf 41))) (.node (.node (.leaf 52) (.leaf 47) (.leaf 26)) (.node (.leaf 36) (.leaf 23) (.leaf 64)) (.node (.leaf 35) (.leaf 22) (.leaf 43))))
          (.node (.node (.node (.leaf 34) (.leaf 32) (.leaf 39)) (.node (.leaf 40) (.leaf 41) (.leaf 40)) (.node (.leaf 46) (.leaf 30) (.leaf 70))) (.node (.node (.leaf 28) (.leaf 44) (.leaf 26)) (.node (.leaf 48) (.leaf 20) (.leaf 56)) (.node (.leaf 38) (.leaf 18) (.leaf 50))) (.node (.node (.leaf 51) (.leaf 26) (.leaf 28)) (.node (.leaf 22) (.leaf 8) (.leaf 59)) (.node (.leaf 57) (.leaf 5) (.leaf 55))))
          (.node (.node (.node (.leaf 40) (.leaf 61) (.leaf 34)) (.node (.leaf 57) (.leaf 25) (.leaf 52)) (.node (.leaf 55) (.leaf 14) (.leaf 59))) (.node (.node (.leaf 30) (.leaf 16) (.leaf 27)) (.node (.leaf 27) (.leaf 11) (.leaf 46)) (.node (.leaf 52) (.leaf 26) (.leaf 46))) (.node (.node (.leaf 36) (.leaf 24) (.leaf 41)) (.node (.leaf 32) (.leaf 10) (.leaf 57)) (.node (.leaf 53) (.leaf 21) (.leaf 50)))))
        (.node
          (.node (.node (.node (.leaf 41) (.leaf 50) (.leaf 42)) (.node (.leaf 25) (.leaf 32) (.leaf 41)) (.node (.leaf 52) (.leaf 12) (.leaf 50))) (.node (.node (.leaf 41) (.leaf 32) (.leaf 41)) (.node (.leaf 42) (.leaf 38) (.leaf 38)) (.node (.leaf 48) (.leaf 29) (.leaf 37))) (.node (.node (.leaf 59) (.leaf 41) (.leaf 39)) (.node (.leaf 57) (.leaf 25) (.leaf 52)) (.node (.leaf 42) (.leaf 23) (.leaf 61))))
          (.node (.node (.node (.leaf 43) (.leaf 30) (.leaf 29)) (.node (.leaf 30) (.leaf 39) (.leaf 31)) (.node (.leaf 57) (.leaf 14) (.leaf 70))) (.node (.node (.leaf 50) (.leaf 20) (.leaf 25)) (.node (.leaf 38) (.leaf 34) (.leaf 51)) (.node (.leaf 50) (.leaf 34) (.leaf 43))) (.node (.node (.leaf 48) (.leaf 23) (.leaf 28)) (.node (.leaf 32) (.leaf 7) (.leaf 75)) (.node (.leaf 49) (.leaf 10) (.leaf 65))))
          (.node (.node (.node (.leaf 56) (.leaf 44) (.leaf 34)) (.node (.leaf 41) (.leaf 13) (.leaf 45)) (.node (.leaf 68) (.leaf 14) (.leaf 73))) (.node (.node (.leaf 45) (.leaf 23) (.leaf 25)) (.node (.leaf 27) (.leaf 15) (.leaf 52)) (.node (.leaf 59) (.leaf 27) (.leaf 39))) (.node (.node (.leaf 41) (.leaf 41) (.leaf 23)) (.node (.leaf 23) (.leaf 23) (.leaf 61)) (.node (.leaf 52) (.leaf 14) (.leaf 80))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 27) (.leaf 59)) (.node (.leaf 42) (.leaf 25) (.leaf 41)) (.node (.leaf 53) (.leaf 23) (.leaf 52))) (.node (.node (.leaf 59) (.leaf 16) (.leaf 32)) (.node (.leaf 50) (.leaf 30) (.leaf 59)) (.node (.leaf 47) (.leaf 16) (.leaf 32))) (.node (.node (.leaf 44) (.leaf 34) (.leaf 34)) (.node (.leaf 41) (.leaf 12) (.leaf 50)) (.node (.leaf 38) (.leaf 30) (.leaf 50))))
          (.node (.node (.node (.leaf 35) (.leaf 39) (.leaf 50)) (.node (.leaf 28) (.leaf 41) (.leaf 54)) (.node (.leaf 48) (.leaf 17) (.leaf 60))) (.node (.node (.leaf 36) (.leaf 41) (.leaf 30)) (.node (.leaf 34) (.leaf 41) (.leaf 41)) (.node (.leaf 29) (.leaf 35) (.leaf 48))) (.node (.node (.leaf 70) (.leaf 32) (.leaf 41)) (.node (.leaf 30) (.leaf 14) (.leaf 60)) (.node (.leaf 53) (.leaf 8) (.leaf 75))))
          (.node (.node (.node (.leaf 40) (.leaf 43) (.leaf 37)) (.node (.leaf 34) (.leaf 41) (.leaf 51)) (.node (.leaf 68) (.leaf 23) (.leaf 59))) (.node (.node (.leaf 25) (.leaf 30) (.leaf 34)) (.node (.leaf 31) (.leaf 16) (.leaf 59)) (.node (.leaf 43) (.leaf 16) (.leaf 50))) (.node (.node (.leaf 43) (.leaf 40) (.leaf 41)) (.node (.leaf 35) (.leaf 29) (.leaf 53)) (.node (.leaf 59) (.leaf 32) (.leaf 66)))))
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 48) (.leaf 68)) (.node (.leaf 36) (.leaf 27) (.leaf 59)) (.node (.leaf 56) (.leaf 15) (.leaf 63))) (.node (.node (.leaf 29) (.leaf 20) (.leaf 32)) (.node (.leaf 50) (.leaf 28) (.leaf 43)) (.node (.leaf 50) (.leaf 14) (.leaf 45))) (.node (.node (.leaf 59) (.leaf 57) (.leaf 25)) (.node (.leaf 41) (.leaf 11) (.leaf 50)) (.node (.leaf 41) (.leaf 13) (.leaf 47))))
          (.node (.node (.node (.leaf 26) (.leaf 26) (.leaf 33)) (.node (.leaf 41) (.leaf 28) (.leaf 56)) (.node (.leaf 46) (.leaf 19) (.leaf 57))) (.node (.node (.leaf 41) (.leaf 28) (.leaf 22)) (.node (.leaf 52) (.leaf 23) (.leaf 57)) (.node (.leaf 47) (.leaf 37) (.leaf 52))) (.node (.node (.leaf 75) (.leaf 24) (.leaf 50)) (.node (.leaf 38) (.leaf 14) (.leaf 66)) (.node (.leaf 43) (.leaf 0) (.leaf 56))))
          (.node (.node (.node (.leaf 50) (.leaf 42) (.leaf 39)) (.node (.leaf 43) (.leaf 32) (.leaf 61)) (.node (.leaf 57) (.leaf 21) (.leaf 47))) (.node (.node (.leaf 39) (.leaf 17) (.leaf 25)) (.node (.leaf 50) (.leaf 23) (.leaf 68)) (.node (.leaf 59) (.leaf 34) (.leaf 40))) (.node (.node (.leaf 40) (.leaf 30) (.leaf 39)) (.node (.leaf 29) (.leaf 16) (.leaf 47)) (.node (.leaf 59) (.leaf 14) (.leaf 68)))))
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 36) (.leaf 41)) (.node (.leaf 23) (.leaf 30) (.leaf 36)) (.node (.leaf 59) (.leaf 14) (.leaf 43))) (.node (.node (.leaf 29) (.leaf 25) (.leaf 20)) (.node (.leaf 62) (.leaf 41) (.leaf 43)) (.node (.leaf 62) (.leaf 7) (.leaf 24))) (.node (.node (.leaf 55) (.leaf 41) (.leaf 25)) (.node (.leaf 43) (.leaf 30) (.leaf 48)) (.node (.leaf 41) (.leaf 19) (.leaf 44))))
          (.node (.node (.node (.leaf 34) (.leaf 26) (.leaf 41)) (.node (.leaf 37) (.leaf 59) (.leaf 43)) (.node (.leaf 59) (.leaf 23) (.leaf 77))) (.node (.node (.leaf 50) (.leaf 18) (.leaf 25)) (.node (.leaf 31) (.leaf 23) (.leaf 74)) (.node (.leaf 39) (.leaf 31) (.leaf 38))) (.node (.node (.leaf 59) (.leaf 32) (.leaf 32)) (.node (.leaf 31) (.leaf 18) (.leaf 75)) (.node (.leaf 52) (.leaf 10) (.leaf 68))))
          (.node (.node (.node (.leaf 50) (.leaf 44) (.leaf 34)) (.node (.leaf 43) (.leaf 32) (.leaf 42)) (.node (.leaf 61) (.leaf 7) (.leaf 53))) (.node (.node (.leaf 32) (.leaf 41) (.leaf 30)) (.node (.leaf 37) (.leaf 15) (.leaf 46)) (.node (.leaf 53) (.leaf 10) (.leaf 34))) (.node (.node (.leaf 50) (.leaf 28) (.leaf 26)) (.node (.leaf 36) (.leaf 14) (.leaf 68)) (.node (.leaf 59) (.leaf 15) (.leaf 68)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 34) (.leaf 39)) (.node (.leaf 36) (.leaf 20) (.leaf 39)) (.node (.leaf 48) (.leaf 12) (.leaf 47))) (.node (.node (.leaf 41) (.leaf 30) (.leaf 24)) (.node (.leaf 41) (.leaf 22) (.leaf 48)) (.node (.leaf 41) (.leaf 16) (.leaf 29))) (.node (.node (.leaf 36) (.leaf 34) (.leaf 41)) (.node (.leaf 34) (.leaf 39) (.leaf 52)) (.node (.leaf 56) (.leaf 28) (.leaf 50))))
          (.node (.node (.node (.leaf 29) (.leaf 31) (.leaf 35)) (.node (.leaf 32) (.leaf 32) (.leaf 52)) (.node (.leaf 52) (.leaf 41) (.leaf 63))) (.node (.node (.leaf 30) (.leaf 21) (.leaf 32)) (.node (.leaf 31) (.leaf 28) (.leaf 44)) (.node (.leaf 42) (.leaf 36) (.leaf 52))) (.node (.node (.leaf 64) (.leaf 23) (.leaf 37)) (.node (.leaf 25) (.leaf 18) (.leaf 66)) (.node (.leaf 61) (.leaf 21) (.leaf 62))))
          (.node (.node (.node (.leaf 45) (.leaf 50) (.leaf 39)) (.node (.leaf 24) (.leaf 20) (.leaf 40)) (.node (.leaf 68) (.leaf 14) (.leaf 54))) (.node (.node (.leaf 31) (.leaf 23) (.leaf 41)) (.node (.leaf 34) (.leaf 18) (.leaf 62)) (.node (.leaf 36) (.leaf 15) (.leaf 55))) (.node (.node (.leaf 48) (.leaf 41) (.leaf 32)) (.node (.leaf 56) (.leaf 9) (.leaf 61)) (.node (.leaf 50) (.leaf 21) (.leaf 80)))))
        (.node
          (.node (.node (.node (.leaf 34) (.leaf 52) (.leaf 46)) (.node (.leaf 30) (.leaf 26) (.leaf 41)) (.node (.leaf 59) (.leaf 21) (.leaf 57))) (.node (.node (.leaf 50) (.leaf 29) (.leaf 21)) (.node (.leaf 35) (.leaf 25) (.leaf 38)) (.node (.leaf 50) (.leaf 18) (.leaf 45))) (.node (.node (.leaf 41) (.leaf 43) (.leaf 32)) (.node (.leaf 44) (.leaf 16) (.leaf 59)) (.node (.leaf 59) (.leaf 23) (.leaf 50))))
          (.node (.node (.node (.leaf 41) (.leaf 44) (.leaf 41)) (.node (.leaf 41) (.leaf 30) (.leaf 50)) (.node (.leaf 49) (.leaf 17) (.leaf 67))) (.node (.node (.leaf 31) (.leaf 29) (.leaf 26)) (.node (.leaf 42) (.leaf 25) (.leaf 54)) (.node (.leaf 48) (.leaf 23) (.leaf 59))) (.node (.node (.leaf 53) (.leaf 15) (.leaf 50)) (.node (.leaf 41) (.leaf 15) (.leaf 77)) (.node (.leaf 45) (.leaf 7) (.leaf 58))))
          (.node (.node (.node (.leaf 57) (.leaf 62) (.leaf 41)) (.node (.leaf 52) (.leaf 24) (.leaf 56)) (.node (.leaf 54) (.leaf 25) (.leaf 59))) (.node (.node (.leaf 39) (.leaf 22) (.leaf 34)) (.node (.leaf 50) (.leaf 13) (.leaf 55)) (.node (.leaf 41) (.leaf 31) (.leaf 36))) (.node (.node (.leaf 41) (.leaf 22) (.leaf 26)) (.node (.leaf 45) (.leaf 16) (.leaf 51)) (.node (.leaf 77) (.leaf 11) (.leaf 55)))))
        (.node
          (.node (.node (.node (.leaf 49) (.leaf 31) (.leaf 50)) (.node (.leaf 25) (.leaf 39) (.leaf 50)) (.node (.leaf 55) (.leaf 16) (.leaf 45))) (.node (.node (.leaf 32) (.leaf 28) (.leaf 30)) (.node (.leaf 50) (.leaf 41) (.leaf 47)) (.node (.leaf 43) (.leaf 15) (.leaf 29))) (.node (.node (.leaf 57) (.leaf 43) (.leaf 29)) (.node (.leaf 34) (.leaf 25) (.leaf 54)) (.node (.leaf 36) (.leaf 15) (.leaf 68))))
          (.node (.node (.node (.leaf 40) (.leaf 36) (.leaf 33)) (.node (.leaf 26) (.leaf 48) (.leaf 36)) (.node (.leaf 47) (.leaf 9) (.leaf 64))) (.node (.node (.leaf 32) (.leaf 30) (.leaf 17)) (.node (.leaf 48) (.leaf 14) (.leaf 50)) (.node (.leaf 37) (.leaf 32) (.leaf 33))) (.node (.node (.leaf 45) (.leaf 36) (.leaf 30)) (.node (.leaf 32) (.leaf 29) (.leaf 70)) (.node (.leaf 46) (.leaf 12) (.leaf 62))))
          (.node (.node (.node (.leaf 66) (.leaf 41) (.leaf 32)) (.node (.leaf 38) (.leaf 21) (.leaf 42)) (.node (.leaf 64) (.leaf 20) (.leaf 59))) (.node (.node (.leaf 26) (.leaf 23) (.leaf 39)) (.node (.leaf 31) (.leaf 21) (.leaf 45)) (.node (.leaf 57) (.leaf 19) (.leaf 37))) (.node (.node (.leaf 35) (.leaf 30) (.leaf 25)) (.node (.leaf 34) (.leaf 14) (.leaf 68)) (.node (.leaf 61) (.leaf 21) (.leaf 65))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 36) (.leaf 31) (.leaf 59)) (.node (.leaf 28) (.leaf 24) (.leaf 37)) (.node (.leaf 52) (.leaf 20) (.leaf 50))) (.node (.node (.leaf 37) (.leaf 14) (.leaf 19)) (.node (.leaf 37) (.leaf 18) (.leaf 38)) (.node (.leaf 43) (.leaf 14) (.leaf 39))) (.node (.node (.leaf 57) (.leaf 24) (.leaf 50)) (.node (.leaf 46) (.leaf 23) (.leaf 59)) (.node (.leaf 47) (.leaf 21) (.leaf 45))))
          (.node (.node (.node (.leaf 33) (.leaf 34) (.leaf 41)) (.node (.leaf 32) (.leaf 35) (.leaf 48)) (.node (.leaf 55) (.leaf 26) (.leaf 51))) (.node (.node (.leaf 32) (.leaf 31) (.leaf 21)) (.node (.leaf 35) (.leaf 25) (.leaf 43)) (.node (.leaf 39) (.leaf 34) (.leaf 42))) (.node (.node (.leaf 51) (.leaf 30) (.leaf 47)) (.node (.leaf 24) (.leaf 27) (.leaf 73)) (.node (.leaf 57) (.leaf 23) (.leaf 76))))
          (.node (.node (.node (.leaf 43) (.leaf 35) (.leaf 34)) (.node (.leaf 41) (.leaf 30) (.leaf 50)) (.node (.leaf 62) (.leaf 10) (.leaf 59))) (.node (.node (.leaf 27) (.leaf 25) (.leaf 34)) (.node (.leaf 28) (.leaf 20) (.leaf 59)) (.node (.leaf 57) (.leaf 13) (.leaf 50))) (.node (.node (.leaf 41) (.leaf 41) (.leaf 30)) (.node (.leaf 45) (.leaf 15) (.leaf 58)) (.node (.leaf 51) (.leaf 15) (.leaf 76)))))
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 42) (.leaf 48)) (.node (.leaf 50) (.leaf 48) (.leaf 39)) (.node (.leaf 66) (.leaf 25) (.leaf 51))) (.node (.node (.leaf 50) (.leaf 41) (.leaf 18)) (.node (.leaf 45) (.leaf 21) (.leaf 57)) (.node (.leaf 32) (.leaf 27) (.leaf 36))) (.node (.node (.leaf 47) (.leaf 52) (.leaf 36)) (.node (.leaf 43) (.leaf 16) (.leaf 55)) (.node (.leaf 40) (.leaf 16) (.leaf 50))))
          (.node (.node (.node (.leaf 28) (.leaf 44) (.leaf 38)) (.node (.leaf 43) (.leaf 32) (.leaf 36)) (.node (.leaf 62) (.leaf 24) (.leaf 69))) (.node (.node (.leaf 36) (.leaf 44) (.leaf 18)) (.node (.leaf 41) (.leaf 23) (.leaf 54)) (.node (.leaf 50) (.leaf 15) (.leaf 61))) (.node (.node (.leaf 52) (.leaf 22) (.leaf 30)) (.node (.leaf 30) (.leaf 7) (.leaf 62)) (.node (.leaf 43) (.leaf 6) (.leaf 68))))
          (.node (.node (.node (.leaf 50) (.leaf 50) (.leaf 22)) (.node (.leaf 59) (.leaf 19) (.leaf 50)) (.node (.leaf 61) (.leaf 23) (.leaf 51))) (.node (.node (.leaf 34) (.leaf 30) (.leaf 26)) (.node (.leaf 31) (.leaf 14) (.leaf 50)) (.node (.leaf 39) (.leaf 32) (.leaf 54))) (.node (.node (.leaf 36) (.leaf 25) (.leaf 26)) (.node (.leaf 39) (.leaf 14) (.leaf 44)) (.node (.leaf 68) (.leaf 32) (.leaf 56)))))
        (.node
          (.node (.node (.node (.leaf 38) (.leaf 48) (.leaf 36)) (.node (.leaf 34) (.leaf 32) (.leaf 50)) (.node (.leaf 57) (.leaf 9) (.leaf 59))) (.node (.node (.leaf 27) (.leaf 32) (.leaf 34)) (.node (.leaf 50) (.leaf 43) (.leaf 43)) (.node (.leaf 52) (.leaf 13) (.leaf 34))) (.node (.node (.leaf 53) (.leaf 38) (.leaf 32)) (.node (.leaf 40) (.leaf 34) (.leaf 42)) (.node (.leaf 41) (.leaf 16) (.leaf 50))))
          (.node (.node (.node (.leaf 41) (.leaf 31) (.leaf 34)) (.node (.leaf 25) (.leaf 36) (.leaf 36)) (.node (.leaf 62) (.leaf 18) (.leaf 65))) (.node (.node (.leaf 35) (.leaf 23) (.leaf 24)) (.node (.leaf 39) (.leaf 20) (.leaf 52)) (.node (.leaf 40) (.leaf 26) (.leaf 50))) (.node (.node (.leaf 59) (.leaf 17) (.leaf 39)) (.node (.leaf 46) (.leaf 10) (.leaf 80)) (.node (.leaf 56) (.leaf 4) (.leaf 68))))
          (.node (.node (.node (.leaf 50) (.leaf 37) (.leaf 29)) (.node (.leaf 28) (.leaf 18) (.leaf 41)) (.node (.leaf 59) (.leaf 7) (.leaf 77))) (.node (.node (.leaf 50) (.leaf 30) (.leaf 26)) (.node (.leaf 34) (.leaf 25) (.leaf 51)) (.node (.leaf 52) (.leaf 20) (.leaf 39))) (.node (.node (.leaf 41) (.leaf 31) (.leaf 26)) (.node (.leaf 27) (.leaf 27) (.leaf 58)) (.node (.leaf 46) (.leaf 5) (.leaf 73))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 45) (.leaf 35) (.leaf 50)) (.node (.leaf 41) (.leaf 26) (.leaf 50)) (.node (.leaf 57) (.leaf 10) (.leaf 57))) (.node (.node (.leaf 47) (.leaf 11) (.leaf 23)) (.node (.leaf 42) (.leaf 22) (.leaf 41)) (.node (.leaf 41) (.leaf 13) (.leaf 39))) (.node (.node (.leaf 43) (.leaf 41) (.leaf 50)) (.node (.leaf 41) (.leaf 11) (.leaf 51)) (.node (.leaf 38) (.leaf 23) (.leaf 46))))
          (.node (.node (.node (.leaf 37) (.leaf 28) (.leaf 59)) (.node (.leaf 39) (.leaf 57) (.leaf 54)) (.node (.leaf 50) (.leaf 25) (.leaf 68))) (.node (.node (.leaf 39) (.leaf 41) (.leaf 23)) (.node (.leaf 29) (.leaf 21) (.leaf 42)) (.node (.leaf 31) (.leaf 44) (.leaf 47))) (.node (.node (.leaf 59) (.leaf 23) (.leaf 38)) (.node (.leaf 26) (.leaf 32) (.leaf 54)) (.node (.leaf 51) (.leaf 13) (.leaf 68))))
          (.node (.node (.node (.leaf 43) (.leaf 43) (.leaf 50)) (.node (.leaf 29) (.leaf 32) (.leaf 57)) (.node (.leaf 75) (.leaf 18) (.leaf 61))) (.node (.node (.leaf 37) (.leaf 23) (.leaf 30)) (.node (.leaf 34) (.leaf 11) (.leaf 66)) (.node (.leaf 45) (.leaf 13) (.leaf 48))) (.node (.node (.leaf 40) (.leaf 43) (.leaf 32)) (.node (.leaf 32) (.leaf 13) (.leaf 51)) (.node (.leaf 52) (.leaf 38) (.leaf 62)))))
        (.node
          (.node (.node (.node (.leaf 39) (.leaf 41) (.leaf 52)) (.node (.leaf 50) (.leaf 23) (.leaf 49)) (.node (.leaf 61) (.leaf 23) (.leaf 74))) (.node (.node (.leaf 30) (.leaf 30) (.leaf 38)) (.node (.leaf 59) (.leaf 39) (.leaf 43)) (.node (.leaf 41) (.leaf 32) (.leaf 41))) (.node (.node (.leaf 52) (.leaf 59) (.leaf 21)) (.node (.leaf 45) (.leaf 14) (.leaf 57)) (.node (.leaf 59) (.leaf 16) (.leaf 47))))
          (.node (.node (.node (.leaf 32) (.leaf 29) (.leaf 36)) (.node (.leaf 32) (.leaf 27) (.leaf 40)) (.node (.leaf 50) (.leaf 20) (.leaf 60))) (.node (.node (.leaf 33) (.leaf 39) (.leaf 32)) (.node (.leaf 50) (.leaf 18) (.leaf 52)) (.node (.leaf 54) (.leaf 19) (.leaf 44))) (.node (.node (.leaf 59) (.leaf 29) (.leaf 37)) (.node (.leaf 30) (.leaf 14) (.leaf 57)) (.node (.leaf 41) (.leaf 6) (.leaf 56))))
          (.node (.node (.node (.leaf 48) (.leaf 44) (.leaf 30)) (.node (.leaf 41) (.leaf 23) (.leaf 66)) (.node (.leaf 58) (.leaf 32) (.leaf 51))) (.node (.node (.leaf 32) (.leaf 14) (.leaf 34)) (.node (.leaf 37) (.leaf 10) (.leaf 68)) (.node (.leaf 51) (.leaf 23) (.leaf 38))) (.node (.node (.leaf 56) (.leaf 25) (.leaf 37)) (.node (.leaf 32) (.leaf 16) (.leaf 49)) (.node (.leaf 59) (.leaf 21) (.leaf 58)))))
        (.node
          (.node (.node (.node (.leaf 50) (.leaf 39) (.leaf 37)) (.node (.leaf 25) (.leaf 35) (.leaf 41)) (.node (.leaf 53) (.leaf 7) (.leaf 45))) (.node (.node (.leaf 39) (.leaf 22) (.leaf 22)) (.node (.leaf 62) (.leaf 32) (.leaf 47)) (.node (.leaf 59) (.leaf 16) (.leaf 36))) (.node (.node (.leaf 61) (.leaf 28) (.leaf 27)) (.node (.leaf 43) (.leaf 29) (.leaf 57)) (.node (.leaf 43) (.leaf 23) (.leaf 50))))
          (.node (.node (.node (.leaf 43) (.leaf 32) (.leaf 41)) (.node (.leaf 30) (.leaf 41) (.leaf 34)) (.node (.leaf 50) (.leaf 11) (.leaf 79))) (.node (.node (.leaf 38) (.leaf 27) (.leaf 25)) (.node (.leaf 33) (.leaf 21) (.leaf 59)) (.node (.leaf 56) (.leaf 41) (.leaf 50))) (.node (.node (.leaf 50) (.leaf 41) (.leaf 39)) (.node (.leaf 25) (.leaf 15) (.leaf 77)) (.node (.leaf 57) (.leaf 12) (.leaf 68))))
          (.node (.node (.node (.leaf 52) (.leaf 40) (.leaf 41)) (.node (.leaf 50) (.leaf 38) (.leaf 43)) (.node (.leaf 66) (.leaf 7) (.leaf 68))) (.node (.node (.leaf 50) (.leaf 41) (.leaf 23)) (.node (.leaf 39) (.leaf 25) (.leaf 66)) (.node (.leaf 61) (.leaf 15) (.leaf 34))) (.node (.node (.leaf 59) (.leaf 39) (.leaf 32)) (.node (.leaf 41) (.leaf 32) (.leaf 70)) (.node (.leaf 68) (.leaf 23) (.leaf 80)))))))
private def tropW10Tree : TriTree := TriTree.node tropW10_0 tropW10_1 tropW10_2
private theorem tropW10_zip_0 : TriTree.checkZipMin3 7 tropV10_0 tropV10_3 tropV10_6 tropW10_0 = true := rfl
private theorem tropW10_zip_1 : TriTree.checkZipMin3 7 tropV10_1 tropV10_4 tropV10_7 tropW10_1 = true := rfl
private theorem tropW10_zip_2 : TriTree.checkZipMin3 7 tropV10_2 tropV10_5 tropV10_8 tropW10_2 = true := rfl
private theorem tropV10_sub_0 : checkTropSub 19683 6561 6561 2187 9 20 tropTree_m10 tropW10Tree 9 8 7 729 0 tropV10_0 = true := rfl
private theorem tropV10_sub_1 : checkTropSub 19683 6561 6561 2187 9 20 tropTree_m10 tropW10Tree 9 8 7 729 2187 tropV10_1 = true := rfl
private theorem tropV10_sub_2 : checkTropSub 19683 6561 6561 2187 9 20 tropTree_m10 tropW10Tree 9 8 7 729 4374 tropV10_2 = true := rfl
private theorem tropV10_sub_3 : checkTropSub 19683 6561 6561 2187 9 20 tropTree_m10 tropW10Tree 9 8 7 729 6561 tropV10_3 = true := rfl
private theorem tropV10_sub_4 : checkTropSub 19683 6561 6561 2187 9 20 tropTree_m10 tropW10Tree 9 8 7 729 8748 tropV10_4 = true := rfl
private theorem tropV10_sub_5 : checkTropSub 19683 6561 6561 2187 9 20 tropTree_m10 tropW10Tree 9 8 7 729 10935 tropV10_5 = true := rfl
private theorem tropV10_sub_6 : checkTropSub 19683 6561 6561 2187 9 20 tropTree_m10 tropW10Tree 9 8 7 729 13122 tropV10_6 = true := rfl
private theorem tropV10_sub_7 : checkTropSub 19683 6561 6561 2187 9 20 tropTree_m10 tropW10Tree 9 8 7 729 15309 tropV10_7 = true := rfl
private theorem tropV10_sub_8 : checkTropSub 19683 6561 6561 2187 9 20 tropTree_m10 tropW10Tree 9 8 7 729 17496 tropV10_8 = true := rfl

/-- Pure-kernel certified `m = 10` Tropical certificate (`p/q = 9/20`, `19,683` states). -/
theorem isTropicalCert_m10 : IsTropicalCert 10 9 20 (TriTree.get 9 tropTree_m10) :=
  isTropicalCert_of_triTree (by omega) (by omega) (by omega)
    (TriTree.checkZipMin3_node tropW10_zip_0 tropW10_zip_1 tropW10_zip_2)
    (checkTropSub_node
      (checkTropSub_node tropV10_sub_0 tropV10_sub_1 tropV10_sub_2)
      (checkTropSub_node tropV10_sub_3 tropV10_sub_4 tropV10_sub_5)
      (checkTropSub_node tropV10_sub_6 tropV10_sub_7 tropV10_sub_8))

theorem tropical_m10_slope_bounds :
    (9 : ℝ) * Real.log 3 < (20 : ℝ) * Real.log 2 ∧
    (503 : ℝ) / 100 < (20 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3) ∧
    (729 : ℝ) / 100 < ((9 + 20 : ℕ) : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3) ∧
    (226 : ℝ) / 100 < (9 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3) := by
  have hl2_lo := log2_gt_693147; have hl2_hi := log2_lt_693148
  have hl3_lo := log3_gt_1098612; have hl3_hi := log3_lt_1098613
  have hden : 0 < (20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3 := by linarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden]; linarith
  · push_cast; rw [lt_div_iff₀ hden]; linarith
  · rw [lt_div_iff₀ hden]; linarith

/-- **Certified `m = 10` (`19,683`-State) Simultaneous Lower Bounds** (`c_T > 5.03, c_C > 7.29, c_S > 2.26`). Breaks `c_T > 5.03`, `c_C > 7.29`, and `c_S > 2.26`! -/
theorem tropical_m10_stopping_time_bounds :
    (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (503 / 100 : ℝ) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ)) ∧
    (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (729 / 100 : ℝ) * Real.log (n : ℝ) ≤ (stdTotalStoppingTime n : ℝ)) ∧
    (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ReachesOne n ∧ (226 / 100 : ℝ) * Real.log (n : ℝ) ≤ (syrTotalStoppingTime n : ℝ)) := by
  rcases tropical_m10_slope_bounds with ⟨hlog, hT, hC, hS⟩
  exact tropicalCert_ratio_lower_bounds isTropicalCert_m10 hlog hT hC hS


/-- **Exact Zero-`-ε`-Loss Simultaneous `m = 10` (`p/q = 9/20`) Lower Bounds** across all three
Collatz maps (`T`, `C`, `S`) with explicit `ReachesOne n` witnesses. -/
theorem tropical_m10_exact_stopping_time_bounds :
    ∃ C_T C_C C_S : ℝ,
      (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧
        ((20 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3)) * Real.log (n : ℝ) - C_T ≤
          (compTotalStoppingTime n : ℝ)) ∧
      (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧
        ((29 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3)) * Real.log (n : ℝ) - C_C ≤
          (stdTotalStoppingTime n : ℝ)) ∧
      (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ReachesOne n ∧
        ((9 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3)) * Real.log (n : ℝ) - C_S ≤
          (syrTotalStoppingTime n : ℝ)) := by
  have hlog := tropical_m10_slope_bounds.1
  simpa [show ((9 + 20 : ℕ) : ℝ) = (29 : ℝ) by norm_num] using
    tropicalCert_stopping_time_lower_bounds isTropicalCert_m10 hlog

end TropicalCertLadder

/-! ## §3. Elementary Baselines (`2^k`, `2^k - 1`) & Direct `W_k^{(γ)}` Integral-Test Theorem -/

section BaselinesAndWeightedTreeBridge

/-! ### 3.1 Exact `2^k` and `2^k - 1` Mersenne Climbing Baselines -/

theorem compIter_pow_two_eq_one (k : ℕ) : compIter k (2 ^ k) = 1 := by
  induction k with
  | zero => simp [compIter_zero]
  | succ k ih =>
    rw [compIter_succ, show 2 ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ, mul_comm],
        compStep_even (by omega), Nat.mul_div_right _ (by decide), ih]

theorem le_two_pow_mul_compIter (k n : ℕ) : n ≤ 2 ^ k * compIter k n := by
  induction k generalizing n with
  | zero => simp [compIter_zero]
  | succ k ih =>
    have hstep : n ≤ 2 * compStep n := by
      by_cases hpar : n % 2 = 0
      · rw [compStep_even hpar]; omega
      · rw [compStep_odd (by omega)]; omega
    calc n ≤ 2 * compStep n := hstep
      _ ≤ 2 * (2 ^ k * compIter k (compStep n)) := Nat.mul_le_mul_left 2 (ih (compStep n))
      _ = 2 ^ (k + 1) * compIter (k + 1) n := by rw [compIter_succ, pow_succ]; ring

theorem le_two_pow_compTotalStoppingTime {n : ℕ} (hr : ReachesOne n) :
    n ≤ 2 ^ compTotalStoppingTime n := by
  have h := le_two_pow_mul_compIter (compTotalStoppingTime n) n
  rw [compIter_compTotalStoppingTime hr, mul_one] at h
  exact h

theorem natLog_two_le_compTotalStoppingTime {n : ℕ} (hr : ReachesOne n) :
    Nat.log 2 n ≤ compTotalStoppingTime n := by
  calc Nat.log 2 n
      ≤ Nat.log 2 (2 ^ compTotalStoppingTime n) := Nat.log_mono_right (le_two_pow_compTotalStoppingTime hr)
    _ = compTotalStoppingTime n := Nat.log_pow (by decide) _

/-- Exact compressed total stopping time on powers of `2`: `compTotalStoppingTime (2^k) = k`. -/
theorem compTotalStoppingTime_pow_two (k : ℕ) : compTotalStoppingTime (2 ^ k) = k := by
  apply le_antisymm
  · exact compTotalStoppingTime_le_of_eq_one (compIter_pow_two_eq_one k)
  · have hr : ReachesOne (2 ^ k) := ⟨k, collatzIter_pow_two_eq_one k⟩
    have h := le_two_pow_compTotalStoppingTime hr
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- Exact standard total stopping time on powers of `2`: `stdTotalStoppingTime (2^k) = k`. -/
theorem stdTotalStoppingTime_pow_two (k : ℕ) : stdTotalStoppingTime (2 ^ k) = k :=
  totalStoppingTime_pow_two k

/-- Exact Syracuse total stopping time on `stripTwos (2^k)`: `0`. -/
theorem syrTotalStoppingTime_pow_two (k : ℕ) :
    syrTotalStoppingTime (stripTwos (2 ^ k)) = 0 := by
  have hs : stripTwos (2 ^ k) = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2 ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ, mul_comm],
          stripTwos_two_mul (pow_pos (by decide) k), ih]
  rw [hs, syrTotalStoppingTime_one]

/-- Exact `2^k - 1` Mersenne climbing lower bound for Compressed Collatz `T`:
for every `k ≥ 2`, if `ReachesOne (2^k - 1)`, then
`k + Nat.log 2 (3^k - 1) ≤ compTotalStoppingTime (2^k - 1)`. -/
theorem compTotalStoppingTime_mersenne_lower {k : ℕ} (hk : 2 ≤ k)
    (hr : ReachesOne (2 ^ k - 1)) :
    k + Nat.log 2 (3 ^ k - 1) ≤ compTotalStoppingTime (2 ^ k - 1) := by
  have hadd : ∀ j m : ℕ, 1 ≤ m → (j ≥ 1 → 2 ≤ 2 ^ j * m - 1) →
      (∀ r < j, 2 ≤ 2 ^ (j - r) * (3 ^ r * m) - 1) →
      ReachesOne (2 ^ j * m - 1) →
      compTotalStoppingTime (2 ^ j * m - 1) = j + compTotalStoppingTime (3 ^ j * m - 1) := by
    intro j
    induction j with
    | zero => intro m _ _ _ _; simp
    | succ j ih =>
      intro m hm _ hge hrj
      have hge0 : 2 ≤ 2 ^ (j + 1) * m - 1 := by
        simpa using hge 0 (by omega)
      have hpow : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by rw [pow_succ]; ring
      have hpos_jm : 1 ≤ 2 ^ j * m := Nat.mul_pos (pow_pos (by decide) j) hm
      have hodd : (2 ^ (j + 1) * m - 1) % 2 = 1 := by omega
      have hstep : compStep (2 ^ (j + 1) * m - 1) = 2 ^ j * (3 * m) - 1 := by
        rw [compStep_odd hodd]
        have h3eq : 3 * (2 ^ (j + 1) * m - 1) + 1 = 2 * (2 ^ j * (3 * m) - 1) := by
          have : 2 ^ j * (3 * m) = 3 * (2 ^ j * m) := by ring
          omega
        omega
      have hr_next : ReachesOne (2 ^ j * (3 * m) - 1) := by
        rw [reachesOne_iff_exists_compIter_eq_one] at hrj ⊢
        rcases hrj with ⟨u, hu⟩
        cases u with
        | zero => simp [compIter_zero] at hu; omega
        | succ u' =>
          rw [compIter_succ, hstep] at hu
          exact ⟨u', hu⟩
      have hge_next : ∀ r < j, 2 ≤ 2 ^ (j - r) * (3 ^ r * (3 * m)) - 1 := by
        intro r hr_lt
        have := hge (r + 1) (by omega)
        have heq1 : j + 1 - (r + 1) = j - r := by omega
        have heq2 : 3 ^ (r + 1) * m = 3 ^ r * (3 * m) := by rw [pow_succ]; ring
        rw [heq1, heq2] at this
        exact this
      have hih := ih (3 * m) (by omega)
        (fun hj1 => by
          have := hge_next 0 (by omega)
          simpa using this)
        hge_next hr_next
      rw [compTotalStoppingTime_step_eq_add_one hge0 hrj, hstep, hih]
      have h3eq : 3 ^ j * (3 * m) = 3 ^ (j + 1) * m := by rw [pow_succ]; ring
      rw [h3eq]
      omega
  have hge_k : ∀ r < k, 2 ≤ 2 ^ (k - r) * (3 ^ r * 1) - 1 := by
    intro r hr_lt
    have h2 : 2 ≤ 2 ^ (k - r) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - r) := Nat.pow_le_pow_right (by decide) (by omega)
    by_cases hr0 : r = 0
    · subst hr0
      have h4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      simp; omega
    · have h3 : 3 ≤ 3 ^ r := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [mul_one]
      have hmul : 6 ≤ 2 ^ (k - r) * 3 ^ r := Nat.mul_le_mul h2 h3
      omega
  have heq := hadd k 1 (by omega)
    (fun _ => by simpa using hge_k 0 (by omega)) hge_k (by simpa using hr)
  simp only [mul_one] at heq
  have hr3 : ReachesOne (3 ^ k - 1) := by
    rw [reachesOne_iff_exists_compIter_eq_one] at hr ⊢
    rcases hr with ⟨u, hu⟩
    have hle : k ≤ compTotalStoppingTime (2 ^ k - 1) := by omega
    have hu_ge : k ≤ u := le_trans hle (compTotalStoppingTime_le_of_eq_one hu)
    refine ⟨u - k, ?_⟩
    have : compIter (u - k) (compIter k (2 ^ k - 1)) = 1 := by
      rw [← compIter_add, show u - k + k = u by omega, hu]
    rwa [compIter_mersenne] at this
  have hlog := natLog_two_le_compTotalStoppingTime hr3
  omega

/-- Exact `2^k - 1` Mersenne climbing lower bound for Standard Collatz `C`:
for every `k ≥ 2`, if `ReachesOne (2^k - 1)`, then
`2 * k + Nat.log 2 (3^k - 1) ≤ stdTotalStoppingTime (2^k - 1)`. -/
theorem stdTotalStoppingTime_mersenne_lower {k : ℕ} (hk : 2 ≤ k)
    (hr : ReachesOne (2 ^ k - 1)) :
    2 * k + Nat.log 2 (3 ^ k - 1) ≤ stdTotalStoppingTime (2 ^ k - 1) := by
  have hadd : ∀ j m : ℕ, 1 ≤ m →
      (∀ r < j, 2 ≤ 2 ^ (j - r) * (3 ^ r * m) - 1) →
      ReachesOne (2 ^ j * m - 1) →
      stdTotalStoppingTime (2 ^ j * m - 1) = 2 * j + stdTotalStoppingTime (3 ^ j * m - 1) := by
    intro j
    induction j with
    | zero => intro m _ _ _; simp
    | succ j ih =>
      intro m hm hge hrj
      have hge0 : 2 ≤ 2 ^ (j + 1) * m - 1 := by simpa using hge 0 (by omega)
      have hpow : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by rw [pow_succ]; ring
      have hpos_jm : 1 ≤ 2 ^ j * m := Nat.mul_pos (pow_pos (by decide) j) hm
      have hodd : (2 ^ (j + 1) * m - 1) % 2 = 1 := by omega
      have hcol1 : collatzStep (2 ^ (j + 1) * m - 1) = 2 * (2 ^ j * (3 * m) - 1) := by
        rw [collatzStep_odd hodd]
        have : 2 ^ j * (3 * m) = 3 * (2 ^ j * m) := by ring
        omega
      have hcol2 : collatzStep (2 * (2 ^ j * (3 * m) - 1)) = 2 ^ j * (3 * m) - 1 := by
        rw [collatzStep_even (by omega), Nat.mul_div_right _ (by decide)]
      have hge_mid : 2 ≤ 2 * (2 ^ j * (3 * m) - 1) := by
        have : 3 ≤ 2 ^ j * (3 * m) := by
          have : 2 ^ j * (3 * m) = 3 * (2 ^ j * m) := by ring
          omega
        omega
      have hr_mid : ReachesOne (2 * (2 ^ j * (3 * m) - 1)) := by
        rcases hrj with ⟨u, hu⟩
        cases u with
        | zero => simp [collatzIter_zero] at hu; omega
        | succ u' => rw [collatzIter_succ, hcol1] at hu; exact ⟨u', hu⟩
      have hr_next : ReachesOne (2 ^ j * (3 * m) - 1) := by
        rcases hr_mid with ⟨u, hu⟩
        cases u with
        | zero => simp [collatzIter_zero] at hu
        | succ u' => rw [collatzIter_succ, hcol2] at hu; exact ⟨u', hu⟩
      have hge_next : ∀ r < j, 2 ≤ 2 ^ (j - r) * (3 ^ r * (3 * m)) - 1 := by
        intro r hr_lt
        have := hge (r + 1) (by omega)
        have heq1 : j + 1 - (r + 1) = j - r := by omega
        have heq2 : 3 ^ (r + 1) * m = 3 ^ r * (3 * m) := by rw [pow_succ]; ring
        rw [heq1, heq2] at this
        exact this
      have hih := ih (3 * m) (by omega) hge_next hr_next
      rw [stdTotalStoppingTime_step_eq_add_one hge0 hrj, hcol1,
          stdTotalStoppingTime_step_eq_add_one hge_mid hr_mid, hcol2, hih]
      have h3eq : 3 ^ j * (3 * m) = 3 ^ (j + 1) * m := by rw [pow_succ]; ring
      rw [h3eq]
      omega
  have hge_k : ∀ r < k, 2 ≤ 2 ^ (k - r) * (3 ^ r * 1) - 1 := by
    intro r hr_lt
    have h2 : 2 ≤ 2 ^ (k - r) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - r) := Nat.pow_le_pow_right (by decide) (by omega)
    by_cases hr0 : r = 0
    · subst hr0
      have h4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      simp; omega
    · have h3 : 3 ≤ 3 ^ r := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [mul_one]
      have hmul : 6 ≤ 2 ^ (k - r) * 3 ^ r := Nat.mul_le_mul h2 h3
      omega
  have heq := hadd k 1 (by omega) hge_k (by simpa using hr)
  simp only [mul_one] at heq
  have hr3 : ReachesOne (3 ^ k - 1) := by
    rcases hr with ⟨u, hu⟩
    have hle : 2 * k ≤ totalStoppingTime (2 ^ k - 1) := by
      rw [← stdTotalStoppingTime_eq_totalStoppingTime]; omega
    have hu_ge : 2 * k ≤ u := le_trans hle (totalStoppingTime_le_of_eq_one hu)
    refine ⟨u - 2 * k, ?_⟩
    have : collatzIter (u - 2 * k) (collatzIter (2 * k) (2 ^ k - 1)) = 1 := by
      rw [← collatzIter_add, show u - 2 * k + 2 * k = u by omega, hu]
    rwa [collatzIter_mersenne] at this
  have hlog : Nat.log 2 (3 ^ k - 1) ≤ stdTotalStoppingTime (3 ^ k - 1) :=
    natLog_two_le_totalStoppingTime hr3
  omega


/-- **Strict Quantitative Improvement Over the Elementary `2^k - 1` Mersenne Climbing Baseline**:
- Mersenne slopes satisfy `(log 2 + log 3) / (log 2)^2 < 3.73` (on `T`) and
  `(2 log 2 + log 3) / (log 2)^2 < 5.18` (on `C`).
- Already at `m = 5` (`81` states, `p/q = 2/5`), the Tropical slopes strictly beat `2^k - 1`.
- At `m = 10` (`19,683` states, `p/q = 9/20`), the Tropical slopes beat `2^k - 1` by
  `> +1.30` on `T` and `> +2.10` on `C`! -/
theorem tropical_strictly_beats_mersenne_baseline :
    (Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 < 373 / 100 ∧
    (2 * Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 < 518 / 100 ∧
    (Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 <
      (5 : ℝ) / ((5 : ℝ) * Real.log 2 - (2 : ℝ) * Real.log 3) ∧
    (2 * Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 <
      (7 : ℝ) / ((5 : ℝ) * Real.log 2 - (2 : ℝ) * Real.log 3) ∧
    (Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 + 13 / 10 <
      (20 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3) ∧
    (2 * Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 + 21 / 10 <
      (29 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3) := by
  have hl2_lo := log2_gt_693147; have hl2_hi := log2_lt_693148
  have hl3_lo := log3_gt_1098612; have hl3_hi := log3_lt_1098613
  have hl2_pos : 0 < Real.log 2 := by linarith
  have hl2sq_pos : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hl2_pos
  have hl2sq_lo : (693147 / 1000000 : ℝ) ^ 2 < (Real.log 2) ^ 2 := by nlinarith
  have hmT : (Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 < 373 / 100 := by
    rw [div_lt_iff₀ hl2sq_pos]; nlinarith
  have hmC : (2 * Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 < 518 / 100 := by
    rw [div_lt_iff₀ hl2sq_pos]; nlinarith
  have hm5 := tropical_m5_slope_bounds
  have hm10 := tropical_m10_slope_bounds
  have h5C : (551 : ℝ) / 100 < (7 : ℝ) / ((5 : ℝ) * Real.log 2 - (2 : ℝ) * Real.log 3) := by
    simpa [show ((2 + 5 : ℕ) : ℝ) = (7 : ℝ) by norm_num] using hm5.2.2.1
  have h10C : (729 : ℝ) / 100 < (29 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3) := by
    simpa [show ((9 + 20 : ℕ) : ℝ) = (29 : ℝ) by norm_num] using hm10.2.2.1
  exact ⟨hmT, hmC, lt_trans hmT (lt_trans (by norm_num) hm5.2.1),
    lt_trans hmC (lt_trans (by norm_num) h5C),
    by linarith [hmT, hm10.2.1], by linarith [hmC, h10C]⟩

/-! ### 3.2 Elementary MVT Telescoping `W_k^{(γ)}` Integral-Test Theorem & `γ → +∞` Tropical Limit -/

/-- Weighted backward-tree sum `W_k^{(γ)}(8) = ∑_{m ∈ T^{-k}(8)} m^{-γ}` at cycle-free root `8`. -/
noncomputable def weightedPredSum (γ : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ wirschingPredSet k 8, (m : ℝ) ^ (-γ)

/-- Elementary MVT telescoping tail bound (purely finite sums and single-variable calculus):
for every `γ > 1` and `2 ≤ M ≤ N`, `∑_{m=M}^{N-1} m^{-γ} ≤ (M - 1)^{-(γ - 1)} / (γ - 1)`. -/
theorem sum_Ico_rpow_neg_le {γ : ℝ} (hγ : 1 < γ) {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    ∑ m ∈ Finset.Ico M N, (m : ℝ) ^ (-γ) ≤
      (((M - 1 : ℕ) : ℝ) ^ (-(γ - 1))) / (γ - 1) := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hstep : ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ^ (-γ) ≤
        (((m - 1 : ℕ) : ℝ) ^ (-(γ - 1))) / (γ - 1) - ((m : ℝ) ^ (-(γ - 1))) / (γ - 1) := by
    intro m hm
    set f : ℝ → ℝ := fun x => -(x ^ (-(γ - 1))) / (γ - 1)
    have ha : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hab : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m - 1 < m)
    have hdiff : ∀ x ∈ Set.Ioo (((m - 1 : ℕ) : ℝ)) (m : ℝ),
        HasDerivAt f (x ^ (-γ)) x := by
      intro x hx
      have hxpos : 0 < x := lt_trans ha hx.1
      have hd1 : HasDerivAt (fun t : ℝ => t ^ (-(γ - 1)))
          (-(γ - 1) * x ^ (-(γ - 1) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hxpos))
      have hd2 : HasDerivAt f (-(-(γ - 1) * x ^ (-(γ - 1) - 1)) / (γ - 1)) x :=
        (hd1.neg).div_const (γ - 1)
      have hsimp : -(-(γ - 1) * x ^ (-(γ - 1) - 1)) / (γ - 1) = x ^ (-γ) := by
        have hne : γ - 1 ≠ 0 := ne_of_gt hγ1
        have hexp : -(γ - 1) - 1 = -γ := by ring
        rw [hexp]
        field_simp
      rwa [hsimp] at hd2
    have hcont : ContinuousOn f (Set.Icc (((m - 1 : ℕ) : ℝ)) (m : ℝ)) := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
      exact ((Real.continuousAt_rpow_const x (-(γ - 1)) (Or.inl (ne_of_gt hxpos))).neg.div_const (γ - 1)).continuousWithinAt
    rcases exists_hasDerivAt_eq_slope f (fun x => x ^ (-γ)) hab hcont hdiff with ⟨c, hc, hslope⟩
    have hsub : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
      have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (by omega : (m - 1) + 1 = m)
      linarith
    have hc_le : (m : ℝ) ^ (-γ) ≤ c ^ (-γ) := by
      have hcpos : 0 < c := lt_trans ha hc.1
      have hcm : c ≤ (m : ℝ) := le_of_lt hc.2
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hcpos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hcpos γ)
        (Real.rpow_le_rpow (le_of_lt hcpos) hcm (by linarith))
    rw [hsub, div_one] at hslope
    have hf_diff : f (m : ℝ) - f ((m - 1 : ℕ) : ℝ) =
        (((m - 1 : ℕ) : ℝ) ^ (-(γ - 1))) / (γ - 1) - ((m : ℝ) ^ (-(γ - 1))) / (γ - 1) := by
      dsimp only [f]; ring
    linarith
  have hsum : ∑ m ∈ Finset.Ico M N, (m : ℝ) ^ (-γ) ≤
      ∑ m ∈ Finset.Ico M N,
        ((((m - 1 : ℕ) : ℝ) ^ (-(γ - 1))) / (γ - 1) - ((m : ℝ) ^ (-(γ - 1))) / (γ - 1)) :=
    Finset.sum_le_sum fun m hm => hstep m (le_trans hM (Finset.mem_Ico.mp hm).1)
  have htelesc :
      ∑ m ∈ Finset.Ico M N,
        ((((m - 1 : ℕ) : ℝ) ^ (-(γ - 1))) / (γ - 1) - ((m : ℝ) ^ (-(γ - 1))) / (γ - 1)) =
      (((M - 1 : ℕ) : ℝ) ^ (-(γ - 1))) / (γ - 1) - (((N - 1 : ℕ) : ℝ) ^ (-(γ - 1))) / (γ - 1) := by
    obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hMN
    clear hsum hMN
    induction L with
    | zero => simp
    | succ L ih =>
      rw [show M + (L + 1) = (M + L) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : M ≤ M + L), ih]
      have h1 : M + L + 1 - 1 = M + L := by omega
      rw [h1]
      ring
  have hnonneg : 0 ≤ (((N - 1 : ℕ) : ℝ) ^ (-(γ - 1))) / (γ - 1) := by positivity
  linarith

/-- Every element `m ∈ wirschingPredSet k 8` satisfies `3 ≤ m`, `ReachesOne m`, and exact
compressed total stopping time `compTotalStoppingTime m = k + 3`. -/
theorem wirschingPredSet_eight_spec {k m : ℕ} (hm : m ∈ wirschingPredSet k 8) :
    3 ≤ m ∧ ReachesOne m ∧ compTotalStoppingTime m = k + 3 := by
  have hts : ∀ k m : ℕ, m ∈ wirschingPredSet k 8 →
      3 ≤ m ∧ ReachesOne m ∧ compTotalStoppingTime m = k + 3 := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have hmem := (mem_wirschingPredSet_iff 0 (by omega) m).mp hm
      have hm8 : m = 8 := by simpa [compIter_zero] using hmem.2
      subst hm8
      exact ⟨by omega, ⟨3, by decide⟩, compTotalStoppingTime_eight⟩
    | succ k ih =>
      intro m hm
      have hm3 : 3 ≤ m := wirschingPredSet_ge_three (k + 1) (by omega) hm
      have hmem := (mem_wirschingPredSet_iff (k + 1) (by omega) m).mp hm
      have hm_step_mem : compStep m ∈ wirschingPredSet k 8 := by
        rw [mem_wirschingPredSet_iff k (by omega)]
        refine ⟨?_, ?_⟩
        · by_cases hpar : m % 2 = 0
          · rw [compStep_even hpar]; omega
          · rw [compStep_odd (by omega)]; omega
        · rw [← compIter_succ]; exact hmem.2
      have ⟨_, hr_step, hts_step⟩ := ih (compStep m) hm_step_mem
      have hr : ReachesOne m :=
        (reachesOne_iff_exists_compIter_eq_one m).mpr
          ⟨k + 1 + 3, by rw [Nat.add_comm (k + 1) 3, compIter_add, hmem.2]; decide⟩
      refine ⟨hm3, hr, ?_⟩
      rw [compTotalStoppingTime_step_eq_add_one (by omega) hr, hts_step]
  exact hts k m hm

/-- Finite-`k` minimum-predecessor corollary of the `W_k^{(γ)}` integral test. -/
theorem weightedPredSum_exists_small_elem {γ c ρ : ℝ} (hγ : 1 < γ) (hc : 0 < c) (hρ0 : 0 < ρ)
    (k : ℕ) (hW : c * ρ ^ k ≤ weightedPredSum γ k) :
    ∃ m ∈ wirschingPredSet k 8,
      3 ≤ m ∧ ReachesOne m ∧ compTotalStoppingTime m = k + 3 ∧
      ((m - 1 : ℕ) : ℝ) ≤ (1 / ((γ - 1) * c)) ^ (1 / (γ - 1)) * (ρ ^ (-(1 / (γ - 1)))) ^ k := by
  have hpos : 0 < weightedPredSum γ k := lt_of_lt_of_le (by positivity) hW
  have hne : (wirschingPredSet k 8).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [weightedPredSum, hemp] at hpos
  set M := (wirschingPredSet k 8).min' hne
  have hM_mem : M ∈ wirschingPredSet k 8 := Finset.min'_mem _ hne
  have ⟨hM3, hMr, hMts⟩ := wirschingPredSet_eight_spec hM_mem
  have hsub : wirschingPredSet k 8 ⊆ Finset.Ico M (2 ^ k * 8 + 1) := by
    intro x hx
    rw [Finset.mem_Ico]
    have hx_le_hi : x ≤ 2 ^ k * 8 := by
      have hspec := (mem_wirschingPredSet_iff k (by omega) x).mp hx
      have h2 := le_two_pow_mul_compIter k x
      rw [hspec.2] at h2
      exact h2
    exact ⟨Finset.min'_le _ x hx, by omega⟩
  have hMN : M ≤ 2 ^ k * 8 + 1 := by
    have := Finset.mem_Ico.mp (hsub hM_mem)
    omega
  have hsum_le : weightedPredSum γ k ≤ (((M - 1 : ℕ) : ℝ) ^ (-(γ - 1))) / (γ - 1) := by
    calc weightedPredSum γ k
        ≤ ∑ m ∈ Finset.Ico M (2 ^ k * 8 + 1), (m : ℝ) ^ (-γ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ (((M - 1 : ℕ) : ℝ) ^ (-(γ - 1))) / (γ - 1) :=
          sum_Ico_rpow_neg_le hγ (by omega) hMN
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_le : ((M - 1 : ℕ) : ℝ) ^ (γ - 1) ≤ (1 / ((γ - 1) * c)) * (ρ ^ (-1 : ℝ)) ^ k := by
    have h1 : c * ρ ^ k ≤ (((M - 1 : ℕ) : ℝ) ^ (-(γ - 1))) / (γ - 1) := le_trans hW hsum_le
    rw [Real.rpow_neg (le_of_lt hM1_pos), div_eq_mul_inv, ← mul_inv] at h1
    have h2 : c * ρ ^ k * (((M - 1 : ℕ) : ℝ) ^ (γ - 1) * (γ - 1)) ≤ 1 := by
      have hpos_den : 0 < ((M - 1 : ℕ) : ℝ) ^ (γ - 1) * (γ - 1) := by positivity
      calc c * ρ ^ k * (((M - 1 : ℕ) : ℝ) ^ (γ - 1) * (γ - 1))
          ≤ (((M - 1 : ℕ) : ℝ) ^ (γ - 1) * (γ - 1))⁻¹ *
              (((M - 1 : ℕ) : ℝ) ^ (γ - 1) * (γ - 1)) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hpos_den)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos_den)
    have hρk : 0 < ρ ^ k := pow_pos hρ0 k
    have h3 : ((M - 1 : ℕ) : ℝ) ^ (γ - 1) ≤ 1 / ((γ - 1) * c * ρ ^ k) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h4 : 1 / ((γ - 1) * c * ρ ^ k) = (1 / ((γ - 1) * c)) * (ρ ^ (-1 : ℝ)) ^ k := by
      rw [Real.rpow_neg_one, inv_pow]
      field_simp
    rwa [h4] at h3
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / (γ - 1))
  rw [← Real.rpow_mul (le_of_lt hM1_pos), mul_one_div_cancel (ne_of_gt hγ1), Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (ρ ^ (-1 : ℝ)) k, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (le_of_lt hρ0),
      show (-1 : ℝ) * ((k : ℝ) * (1 / (γ - 1))) = (-(1 / (γ - 1))) * (k : ℝ) by ring,
      Real.rpow_mul (le_of_lt hρ0), Real.rpow_natCast] at hrpow
  exact ⟨M, hM_mem, hM3, hMr, hMts, hrpow⟩

/-- **Weighted-Tree `W_k^{(γ)}` Integral-Test Theorem (`weightedPredSum_integral_test_bound`)**:
For any `γ > 1`, `c > 0`, `0 < ρ < 1`, if `c * ρ^k ≤ weightedPredSum γ k` for all `k`, then
for every `ε > 0` and every `B : ℕ`, there exists `n ≥ B` with `ReachesOne n` satisfying
`((γ - 1) / log(1 / ρ) - ε) * log n ≤ compTotalStoppingTime n`. -/
theorem weightedPredSum_integral_test_bound {γ c ρ : ℝ}
    (hγ : 1 < γ) (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hW : ∀ k : ℕ, c * ρ ^ k ≤ weightedPredSum γ k) :
    ∀ {ε : ℝ}, 0 < ε → ∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧
      ((γ - 1) / Real.log (1 / ρ) - ε) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ) := by
  intro ε hε B
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hlog_inv : 0 < Real.log (1 / ρ) := Real.log_pos (by rw [one_lt_div hρ0]; exact hρ1)
  set C₀ : ℝ := (1 / ((γ - 1) * c)) ^ (1 / (γ - 1))
  have hC₀ : 0 < C₀ := by positivity
  set C' : ℝ := ((γ - 1) / Real.log (1 / ρ)) * Real.log (2 * C₀)
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (Real.exp (max C' 0 / ε))
  set B_big : ℕ := max B (max K₁ 2)
  set M_sup : ℕ := (Finset.range B_big).sup compTotalStoppingTime
  rcases weightedPredSum_exists_small_elem hγ hc hρ0 (M_sup + 1) (hW (M_sup + 1)) with
    ⟨n, _, hn3, hnr, hnts, hsmall⟩
  have hn_ge_big : B_big ≤ n := by
    by_contra hlt
    have hle := Finset.le_sup (f := compTotalStoppingTime) (Finset.mem_range.mpr (by omega : n < B_big))
    omega
  refine ⟨n, le_trans (le_max_left B _) hn_ge_big, hnr, ?_⟩
  have hn_le_2 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - 1) := by omega
    exact_mod_cast this
  have hn_bound : (n : ℝ) ≤ (2 * C₀) * (ρ ^ (-(1 / (γ - 1)))) ^ (M_sup + 1) := by
    calc (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := hn_le_2
      _ ≤ 2 * (C₀ * (ρ ^ (-(1 / (γ - 1)))) ^ (M_sup + 1)) := mul_le_mul_of_nonneg_left hsmall (by norm_num)
      _ = (2 * C₀) * (ρ ^ (-(1 / (γ - 1)))) ^ (M_sup + 1) := by ring
  have hlog_n : Real.log (n : ℝ) ≤
      Real.log (2 * C₀) + ((M_sup + 1 : ℕ) : ℝ) * (Real.log (1 / ρ) / (γ - 1)) := by
    have h1 : Real.log (n : ℝ) ≤ Real.log ((2 * C₀) * (ρ ^ (-(1 / (γ - 1)))) ^ (M_sup + 1)) :=
      Real.log_le_log (by positivity) hn_bound
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hρ0] at h1
    have hlog_eq : -(1 / (γ - 1)) * Real.log ρ = Real.log (1 / ρ) / (γ - 1) := by
      rw [Real.log_div (by norm_num) (ne_of_gt hρ0), Real.log_one]
      ring
    rw [hlog_eq] at h1
    exact h1
  have hts_lb : ((γ - 1) / Real.log (1 / ρ)) * Real.log (n : ℝ) - C' ≤ (compTotalStoppingTime n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_n (by positivity : (0 : ℝ) ≤ (γ - 1) / Real.log (1 / ρ))
    have hsimp : ((γ - 1) / Real.log (1 / ρ)) *
        (((M_sup + 1 : ℕ) : ℝ) * (Real.log (1 / ρ) / (γ - 1))) = ((M_sup + 1 : ℕ) : ℝ) := by
      field_simp
    rw [mul_add, hsimp] at hmul
    have htsR : (compTotalStoppingTime n : ℝ) = ((M_sup + 1 : ℕ) : ℝ) + 3 := by
      exact_mod_cast hnts
    dsimp only [C']
    linarith
  have hn_gt_exp : Real.exp (max C' 0 / ε) < (n : ℝ) :=
    lt_of_lt_of_le hK₁ (by exact_mod_cast le_trans (le_max_left K₁ 2) (le_trans (le_max_right B _) hn_ge_big))
  have hlog_ge : max C' 0 / ε ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp (max C' 0 / ε)]
    exact Real.log_le_log (Real.exp_pos _) (le_of_lt hn_gt_exp)
  have hC'_le : C' ≤ ε * Real.log (n : ℝ) := by
    have : max C' 0 ≤ ε * Real.log (n : ℝ) := by rwa [div_le_iff₀ hε, mul_comm] at hlog_ge
    exact le_trans (le_max_left C' 0) this
  linarith

/-- Exact `γ → +∞` Tropical limit identity connecting `W_k^{(γ)}` to the Tropical slope `p/q`:
for `ρ(γ) = (3^p / 2^q)^{γ / q}`, `(γ - 1) / log (1 / ρ(γ)) → q / (q * log 2 - p * log 3)`. -/
theorem tropical_limit_of_weighted_exponent {p q : ℕ} (hq : 1 ≤ q)
    (hlog : (p : ℝ) * Real.log 3 < (q : ℝ) * Real.log 2) :
    Filter.Tendsto
      (fun γ : ℝ => (γ - 1) / Real.log (1 / (((3 : ℝ) ^ p / (2 : ℝ) ^ q) ^ (γ / (q : ℝ)))))
      Filter.atTop
      (nhds ((q : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3))) := by
  have hΔ : 0 < (q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3 := sub_pos.mpr hlog
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEq : ∀ᶠ γ : ℝ in Filter.atTop,
      (γ - 1) / Real.log (1 / (((3 : ℝ) ^ p / (2 : ℝ) ^ q) ^ (γ / (q : ℝ)))) =
        (1 - γ⁻¹) * ((q : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
    rw [Real.log_div (by norm_num) (by positivity), Real.log_one,
        Real.log_rpow (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hγne : γ ≠ 0 := ne_of_gt hγ
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqR
    have hΔne : (q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3 ≠ 0 := ne_of_gt hΔ
    have hlog_simp : 0 - γ / (q : ℝ) * ((p : ℝ) * Real.log 3 - (q : ℝ) * Real.log 2) =
        γ * ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3) / (q : ℝ) := by ring
    rw [hlog_simp]
    field_simp
  refine Filter.Tendsto.congr' (hEq.mono fun _ h => h.symm) ?_
  have h1 : Filter.Tendsto (fun γ : ℝ => 1 - γ⁻¹) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_atTop_zero
  simpa using h1.mul_const ((q : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3))

end BaselinesAndWeightedTreeBridge


/-! ## §4. Master Unconditional Total-Stopping-Time Theorem -/

section MasterStoppingTimeTheorem

/-- **Master Unconditional Applegate–Lagarias Total-Stopping-Time Theorem
(`applegate_lagarias_stopping_time_master`)**:
Unifies across all three Collatz formulations (`T`, `C`, `S`):
1. Record certified `m = 10` (`p/q = 9/20`, `19,683` states) constant-free rational lower bounds
   `c_T ≥ 503/100`, `c_C ≥ 729/100`, `c_S ≥ 226/100` with explicit `ReachesOne n` witnesses,
2. Exact zero-`-ε`-loss `m = 10` (`9/20`) simultaneous lower bounds,
3. Complete pure-kernel Tropical certification ladder (`m = 5, 7, 9, 10`),
4. Strict quantitative superiority over the elementary `2^k - 1` Mersenne climbing baseline
   (already at `m = 5`, and by `> +1.30` on `T` / `> +2.10` on `C` at `m = 10`),
5. Exact `2^k` and `2^k - 1` baselines plus the general `W_k^{(γ)}` integral-test bridge. -/
theorem applegate_lagarias_stopping_time_master :
    -- (1) Record `m = 10` constant-free bounds (`c_T > 5.03, c_C > 7.29, c_S > 2.26`)
    ((∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (503 / 100 : ℝ) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ)) ∧
     (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (729 / 100 : ℝ) * Real.log (n : ℝ) ≤ (stdTotalStoppingTime n : ℝ)) ∧
     (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ReachesOne n ∧ (226 / 100 : ℝ) * Real.log (n : ℝ) ≤ (syrTotalStoppingTime n : ℝ))) ∧
    -- (2) Record `m = 10` zero-`-ε`-loss exact slope `9/20`
    (∃ C_T C_C C_S : ℝ,
      (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧
        ((20 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3)) * Real.log (n : ℝ) - C_T ≤
          (compTotalStoppingTime n : ℝ)) ∧
      (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧
        ((29 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3)) * Real.log (n : ℝ) - C_C ≤
          (stdTotalStoppingTime n : ℝ)) ∧
      (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ReachesOne n ∧
        ((9 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3)) * Real.log (n : ℝ) - C_S ≤
          (syrTotalStoppingTime n : ℝ))) ∧
    -- (3) Certified Tropical ladder (`m = 5, 7, 9, 10`)
    (IsTropicalCert 5 2 5 (TriTree.get 4 tropTree_m5) ∧
     IsTropicalCert 7 5 12 (TriTree.get 6 tropTree_m7) ∧
     IsTropicalCert 9 4 9 (TriTree.get 8 tropTree_m9) ∧
     IsTropicalCert 10 9 20 (TriTree.get 9 tropTree_m10)) ∧
    -- (4) Strict quantitative superiority over `2^k - 1` Mersenne climbing
    ((Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 + 13 / 10 <
      (20 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3) ∧
     (2 * Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 + 21 / 10 <
      (29 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3)) ∧
    -- (5) Exact `2^k` baselines
    (∀ k : ℕ, compTotalStoppingTime (2 ^ k) = k ∧ stdTotalStoppingTime (2 ^ k) = k ∧
      syrTotalStoppingTime (stripTwos (2 ^ k)) = 0) :=
  ⟨tropical_m10_stopping_time_bounds,
   tropical_m10_exact_stopping_time_bounds,
   ⟨isTropicalCert_m5, isTropicalCert_m7, isTropicalCert_m9, isTropicalCert_m10⟩,
   ⟨tropical_strictly_beats_mersenne_baseline.2.2.2.2.1,
    tropical_strictly_beats_mersenne_baseline.2.2.2.2.2⟩,
   fun k => ⟨compTotalStoppingTime_pow_two k, stdTotalStoppingTime_pow_two k, syrTotalStoppingTime_pow_two k⟩⟩

end MasterStoppingTimeTheorem

end
