module

public import Collatz.FiveXFortyEightHundredthsCheckZero0
public import Collatz.FiveXFortyEightHundredthsCheckZero1
public import Collatz.FiveXFortyEightHundredthsCheckZero2
public import Collatz.FiveXFortyEightHundredthsCheckZero3
public import Collatz.FiveXFortyEightHundredthsCheckZero4
public import Collatz.FiveXFortyEightHundredthsCheckOne0
public import Collatz.FiveXFortyEightHundredthsCheckOne1
public import Collatz.FiveXFortyEightHundredthsCheckOne2
public import Collatz.FiveXFortyEightHundredthsCheckOne3
public import Collatz.FiveXFortyEightHundredthsCheckOne4
public import Collatz.FiveXFortyEightHundredthsCheckThree0
public import Collatz.FiveXFortyEightHundredthsCheckThree1
public import Collatz.FiveXFortyEightHundredthsCheckThree2
public import Collatz.FiveXFortyEightHundredthsCheckThree3
public import Collatz.FiveXFortyEightHundredthsCheckThree4
public import Collatz.FiveXFortyEightHundredthsCheckFour0
public import Collatz.FiveXFortyEightHundredthsCheckFour1
public import Collatz.FiveXFortyEightHundredthsCheckFour2
public import Collatz.FiveXFortyEightHundredthsCheckFour3
public import Collatz.FiveXFortyEightHundredthsCheckFour4

import Mathlib.Tactic.NormNum

/-!
# Unconditional `5x + 1` `π₁(x) ≥ c · x^{12/25}` (`0.480`), Three Cycle Basins, and Zero-One Laws

This capstone assembles the 20 independently verified `KLMinTree5` check shards (`1,377,488`
stored `r % 5 ≠ 2` leaves, virtual depth `K = 14`, `8.51×` compression vs uniform `K = 11`)
to upgrade ALL `5x + 1` polynomial growth bounds from committed `3/8 = 0.375` to **`12/25 = 0.480`**
(`+0.105` exponent jump):

1. `piOne5_lower_bound_twelve_twenty_fifths_nat` / `_real`: `π₁^{(5x+1)}(X) ≥ c · X^{12/25}` `∀ X ≥ 1`.
2. `piPred5_lower_bound_twelve_twenty_fifths_nat` & `backwardTree5_card_lower_bound_twelve_twenty_fifths`:
   universal `5 ∤ a` backward-tree growth `≥ c · X^{12/25}`.
3. `three_disjoint_cycle_basins5_twelve_twenty_fifths`: simultaneous `c · X^{12/25}` bounds on
   ALL THREE pairwise-disjoint `5x + 1` cycle basins `{1}`, `{13}`, and `{17}`.
4. `orbit_invariant5_zero_one_twelve_twenty_fifths`, `divergentOrbit5_zero_one_twelve_twenty_fifths`,
   and unconditional `not_reachesOne5_lower_bound_twelve_twenty_fifths` at `γ = 12/25 = 0.480`.
5. `five_x_forty_eight_hundredths_pi_one_master`: unified capstone.
-/

@[expose] public section

open scoped Classical

/-- Full root check for `kl5Tree480_t0` (`i ≡ 0 (mod 5)`). -/
theorem kl5Tree480_t0_check :
    klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4
      kl5Params480.wl kl5Params480.w16 kl5Params480.w5_16 0 0 1 kl5Tree480_t0 = true :=
  klMin5CheckSub0_node kl5Tree480_t0_c0_check kl5Tree480_t0_c1_check kl5Tree480_t0_c2_check
    kl5Tree480_t0_c3_check kl5Tree480_t0_c4_check

/-- Full root check for `kl5Tree480_t1` (`i ≡ 1 (mod 5)`). -/
theorem kl5Tree480_t1_check :
    klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4
      kl5Params480.wl kl5Params480.w16 kl5Params480.w5_2 0 0 1 kl5Tree480_t1 = true :=
  klMin5CheckSub1_node kl5Tree480_t1_c0_check kl5Tree480_t1_c1_check kl5Tree480_t1_c2_check
    kl5Tree480_t1_c3_check kl5Tree480_t1_c4_check

/-- Full root check for `kl5Tree480_t3` (`i ≡ 3 (mod 5)`). -/
theorem kl5Tree480_t3_check :
    klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4
      kl5Params480.wl kl5Params480.w16 kl5Params480.w5_8 0 0 1 kl5Tree480_t3 = true :=
  klMin5CheckSub3_node kl5Tree480_t3_c0_check kl5Tree480_t3_c1_check kl5Tree480_t3_c2_check
    kl5Tree480_t3_c3_check kl5Tree480_t3_c4_check

/-- Full root check for `kl5Tree480_t4` (`i ≡ 4 (mod 5)`). -/
theorem kl5Tree480_t4_check :
    klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4
      kl5Params480.wl kl5Params480.w16 kl5Params480.w5_4 0 0 1 kl5Tree480_t4 = true :=
  klMin5CheckSub4_node kl5Tree480_t4_c0_check kl5Tree480_t4_c1_check kl5Tree480_t4_c2_check
    kl5Tree480_t4_c3_check kl5Tree480_t4_c4_check

/-- Unconditional pure-`ℕ` `5x + 1` basin-of-`1` lower bound `X ^ 12 ≤ C * (piOne5 X) ^ 25` (`∀ X ≥ 1`). -/
theorem piOne5_lower_bound_twelve_twenty_fifths_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 12 ≤ C * (piOne5 X) ^ 25 :=
  piOne5_pow_lower_bound_of_minTree5_elim kl5Params480 kl5Tree480_t0 kl5Tree480_t1
    kl5Tree480_t3 kl5Tree480_t4 kl5Params480_ok kl5Tree480_t0_ok kl5Tree480_t1_ok
    kl5Tree480_t3_ok kl5Tree480_t4_ok kl5Tree480_t1_minVal
    kl5Tree480_t0_check kl5Tree480_t1_check kl5Tree480_t3_check kl5Tree480_t4_check

/-- Unconditional real `rpow` `5x + 1` basin-of-`1` lower bound `c · X^{12/25} ≤ piOne5 X` (`∀ X ≥ 1`). -/
theorem piOne5_lower_bound_twelve_twenty_fifths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (12 / 25 : ℝ) ≤ (piOne5 X : ℝ) := by
  simpa [kl5Params480, show ((12 : ℝ) / (25 : ℕ)) = (12 / 25 : ℝ) by norm_num] using
    piOne5_rpow_lower_bound_of_minTree5_elim kl5Params480 kl5Tree480_t0 kl5Tree480_t1
      kl5Tree480_t3 kl5Tree480_t4 kl5Params480_ok kl5Tree480_t0_ok kl5Tree480_t1_ok
      kl5Tree480_t3_ok kl5Tree480_t4_ok kl5Tree480_t1_minVal
      kl5Tree480_t0_check kl5Tree480_t1_check kl5Tree480_t3_check kl5Tree480_t4_check

/-- Universal backward-closed `5x + 1` `ℕ` lower bound (`γ = 12/25 = 0.480`). -/
theorem piPred5_lower_bound_twelve_twenty_fifths_nat {P : ℕ → Prop}
    (hback : ∀ n, 1 ≤ n → P (collatz5 n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb5 : b % 5 = 3) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ 12 ≤ C * (piPred P X) ^ 25 :=
  piPred5_pow_lower_bound_of_minTree5_elim kl5Params480 kl5Tree480_t0 kl5Tree480_t1
    kl5Tree480_t3 kl5Tree480_t4 kl5Params480_ok kl5Tree480_t0_ok kl5Tree480_t1_ok
    kl5Tree480_t3_ok kl5Tree480_t4_ok kl5Tree480_t1_minVal
    kl5Tree480_t0_check kl5Tree480_t1_check kl5Tree480_t3_check kl5Tree480_t4_check
    hback hb1 hb5 hPb

/-- Universal `5 ∤ a` backward-tree growth `c · X^{12/25}` for `5x + 1`. -/
theorem backwardTree5_card_lower_bound_twelve_twenty_fifths {a : ℕ} (ha : 1 ≤ a) (ha5 : a % 5 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 8 * a ≤ X → c * (X : ℝ) ^ (12 / 25 : ℝ) ≤ (piBasinA 5 a X : ℝ) := by
  simpa [kl5Params480, show ((12 : ℝ) / (25 : ℕ)) = (12 / 25 : ℝ) by norm_num] using
    backwardTree5_rpow_lower_bound_of_minTree5_elim kl5Params480 kl5Tree480_t0 kl5Tree480_t1
      kl5Tree480_t3 kl5Tree480_t4 kl5Params480_ok kl5Tree480_t0_ok kl5Tree480_t1_ok
      kl5Tree480_t3_ok kl5Tree480_t4_ok kl5Tree480_t1_minVal
      kl5Tree480_t0_check kl5Tree480_t1_check kl5Tree480_t3_check kl5Tree480_t4_check ha ha5

/-- Simultaneous `γ = 12/25 = 0.480` lower bounds on ALL THREE pairwise-disjoint `5x + 1`
cycle basins `{1}`, `{13}`, and `{17}`. -/
theorem three_disjoint_cycle_basins5_twelve_twenty_fifths :
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (12 / 25 : ℝ) ≤ (piOne5 X : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 13 ≤ X → c * (X : ℝ) ^ (12 / 25 : ℝ) ≤ (piBasinA 5 13 X : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 43 ≤ X → c * (X : ℝ) ^ (12 / 25 : ℝ) ≤ (piBasinA 5 17 X : ℝ)) := by
  simpa [kl5Params480, show ((12 : ℝ) / (25 : ℕ)) = (12 / 25 : ℝ) by norm_num] using
    three_disjoint_cycle_basins5_of_minTree5_elim kl5Params480 kl5Tree480_t0 kl5Tree480_t1
      kl5Tree480_t3 kl5Tree480_t4 kl5Params480_ok kl5Tree480_t0_ok kl5Tree480_t1_ok
      kl5Tree480_t3_ok kl5Tree480_t4_ok kl5Tree480_t1_minVal
      kl5Tree480_t0_check kl5Tree480_t1_check kl5Tree480_t3_check kl5Tree480_t4_check

/-- Master `5x + 1` fractal zero-one power-law dichotomy at `γ = 12/25 = 0.480`. -/
theorem orbit_invariant5_zero_one_twelve_twenty_fifths {P : ℕ → Prop}
    (hinv : ∀ k n, P ((collatz5^[k]) n) ↔ P n)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (12 / 25 : ℝ) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := by
  simpa [kl5Params480, show ((12 : ℝ) / (25 : ℕ)) = (12 / 25 : ℝ) by norm_num] using
    orbit_invariant5_zero_one_of_minTree5_elim kl5Params480 kl5Tree480_t0 kl5Tree480_t1
      kl5Tree480_t3 kl5Tree480_t4 kl5Params480_ok kl5Tree480_t0_ok kl5Tree480_t1_ok
      kl5Tree480_t3_ok kl5Tree480_t4_ok kl5Tree480_t1_minVal
      kl5Tree480_t0_check kl5Tree480_t1_check kl5Tree480_t3_check kl5Tree480_t4_check hinv hex

/-- `5x + 1` divergent-orbit zero-one dichotomy at `γ = 12/25 = 0.480`. -/
theorem divergentOrbit5_zero_one_twelve_twenty_fifths
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit5 n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (12 / 25 : ℝ) ≤ (((Finset.Icc 1 X).filter DivergentOrbit5).card : ℝ) := by
  simpa [kl5Params480, show ((12 : ℝ) / (25 : ℕ)) = (12 / 25 : ℝ) by norm_num] using
    divergentOrbit5_zero_one_of_minTree5_elim kl5Params480 kl5Tree480_t0 kl5Tree480_t1
      kl5Tree480_t3 kl5Tree480_t4 kl5Params480_ok kl5Tree480_t0_ok kl5Tree480_t1_ok
      kl5Tree480_t3_ok kl5Tree480_t4_ok kl5Tree480_t1_minVal
      kl5Tree480_t0_check kl5Tree480_t1_check kl5Tree480_t3_check kl5Tree480_t4_check hex

/-- Unconditional `¬ ReachesOne5` lower bound `c · X^{12/25}` (realized by `13`). -/
theorem not_reachesOne5_lower_bound_twelve_twenty_fifths :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (12 / 25 : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne5 n)).card : ℝ) := by
  simpa [kl5Params480, show ((12 : ℝ) / (25 : ℕ)) = (12 / 25 : ℝ) by norm_num] using
    not_reachesOne5_rpow_lower_bound_of_minTree5_elim kl5Params480 kl5Tree480_t0 kl5Tree480_t1
      kl5Tree480_t3 kl5Tree480_t4 kl5Params480_ok kl5Tree480_t0_ok kl5Tree480_t1_ok
      kl5Tree480_t3_ok kl5Tree480_t4_ok kl5Tree480_t1_minVal
      kl5Tree480_t0_check kl5Tree480_t1_check kl5Tree480_t3_check kl5Tree480_t4_check

/-- Master capstone for `5x + 1` at `γ = 12/25 = 0.480`: basin of `1`, all three disjoint
cycle basins `{1}, {13}, {17}`, universal `5 ∤ a` backward trees, `DivergentOrbit5`
zero-one dichotomy, and unconditional `¬ ReachesOne5` growth. -/
theorem five_x_forty_eight_hundredths_pi_one_master :
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 12 ≤ C * (piOne5 X) ^ 25) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (12 / 25 : ℝ) ≤ (piOne5 X : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 13 ≤ X → c * (X : ℝ) ^ (12 / 25 : ℝ) ≤ (piBasinA 5 13 X : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 43 ≤ X → c * (X : ℝ) ^ (12 / 25 : ℝ) ≤ (piBasinA 5 17 X : ℝ)) ∧
    (∀ a : ℕ, 1 ≤ a → a % 5 ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 8 * a ≤ X → c * (X : ℝ) ^ (12 / 25 : ℝ) ≤ (piBasinA 5 a X : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit5 n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ (12 / 25 : ℝ) ≤ (((Finset.Icc 1 X).filter DivergentOrbit5).card : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (12 / 25 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne5 n)).card : ℝ)) :=
  ⟨piOne5_lower_bound_twelve_twenty_fifths_nat,
   three_disjoint_cycle_basins5_twelve_twenty_fifths.1,
   three_disjoint_cycle_basins5_twelve_twenty_fifths.2.1,
   three_disjoint_cycle_basins5_twelve_twenty_fifths.2.2,
   fun _ ha ha5 => backwardTree5_card_lower_bound_twelve_twenty_fifths ha ha5,
   divergentOrbit5_zero_one_twelve_twenty_fifths,
   not_reachesOne5_lower_bound_twelve_twenty_fifths⟩

end
