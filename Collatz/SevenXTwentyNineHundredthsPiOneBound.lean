module

public import Collatz.SevenXTwentyNineHundredthsCheckZeroA
public import Collatz.SevenXTwentyNineHundredthsCheckZeroB
public import Collatz.SevenXTwentyNineHundredthsCheckZeroC
public import Collatz.SevenXTwentyNineHundredthsCheckZeroD
public import Collatz.SevenXTwentyNineHundredthsCheckFourA
public import Collatz.SevenXTwentyNineHundredthsCheckFourB
public import Collatz.SevenXTwentyNineHundredthsCheckFourC
public import Collatz.SevenXTwentyNineHundredthsCheckFourD
public import Collatz.SevenXTwentyNineHundredthsCheckFiveA
public import Collatz.SevenXTwentyNineHundredthsCheckFiveB
public import Collatz.SevenXTwentyNineHundredthsCheckFiveC
public import Collatz.SevenXTwentyNineHundredthsCheckFiveD

import Mathlib.Tactic.NormNum

/-!
# Unconditional `7x + 1` `π₁(x) ≥ c · x^{29/100}` (`0.290 > γ_8`) and Universal Zero-One Laws

Assembles the 12 independently verified `KLMinTree7` check shards (`744,069` stored
`4/7`-DAG-eliminated leaves across `(t0, t4, t5)`, virtual depth `K = 11`) to upgrade ALL
`7x + 1` polynomial lower bounds from committed `1/5 = 0.200` to **`29/100 = 0.290`** (`+0.090`
jump, strictly exceeding uniform `K = 8`'s `γ_8 = 0.2853`!).
-/

@[expose] public section

open scoped Classical

/-- Full root check for `kl7Tree290_t0` (`i ≡ 0 (mod 7)`). -/
theorem kl7Tree290_t0_check :
    klMin7CheckSub0 kl7Tree290_t0 kl7Tree290_t4 kl7Tree290_t5
      kl7Params290.wl kl7Params290.w8 kl7Params290.w7_8 0 0 1 kl7Tree290_t0 = true :=
  klMin7CheckSub0_node kl7Tree290_t0_c0_check kl7Tree290_t0_c1_check kl7Tree290_t0_c2_check
    kl7Tree290_t0_c3_check kl7Tree290_t0_c4_check kl7Tree290_t0_c5_check kl7Tree290_t0_c6_check

/-- Full root check for `kl7Tree290_t4` (`i ≡ 4 (mod 7)`). -/
theorem kl7Tree290_t4_check :
    klMin7CheckSub4 kl7Tree290_t0 kl7Tree290_t4 kl7Tree290_t5
      kl7Params290.wl kl7Params290.w8 kl7Params290.w7_4 0 0 1 kl7Tree290_t4 = true :=
  klMin7CheckSub4_node kl7Tree290_t4_c0_check kl7Tree290_t4_c1_check kl7Tree290_t4_c2_check
    kl7Tree290_t4_c3_check kl7Tree290_t4_c4_check kl7Tree290_t4_c5_check kl7Tree290_t4_c6_check

/-- Full root check for `kl7Tree290_t5` (`i ≡ 5 (mod 7)`). -/
theorem kl7Tree290_t5_check :
    klMin7CheckSub5 kl7Tree290_t0 kl7Tree290_t4 kl7Tree290_t5
      kl7Params290.wl kl7Params290.w8 kl7Params290.w7_2 0 0 1 kl7Tree290_t5 = true :=
  klMin7CheckSub5_node kl7Tree290_t5_c0_check kl7Tree290_t5_c1_check kl7Tree290_t5_c2_check
    kl7Tree290_t5_c3_check kl7Tree290_t5_c4_check kl7Tree290_t5_c5_check kl7Tree290_t5_c6_check

/-- Unconditional pure-`ℕ` `7x + 1` basin-of-`1` lower bound `X ^ 29 ≤ C * (piOne7 X) ^ 100` (`∀ X ≥ 1`). -/
theorem piOne7_lower_bound_twenty_nine_hundredths_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 29 ≤ C * (piOne7 X) ^ 100 :=
  piOne7_pow_lower_bound_of_minTree7_elim kl7Params290 kl7Tree290_t0 kl7Tree290_t4 kl7Tree290_t5
    kl7Params290_ok kl7Tree290_t0_ok kl7Tree290_t4_ok kl7Tree290_t5_ok
    kl7Tree290_t5_minVal kl7Tree290_t0_minVal
    kl7Tree290_t0_check kl7Tree290_t4_check kl7Tree290_t5_check

/-- Unconditional real `rpow` `7x + 1` basin-of-`1` lower bound `c · X^{29/100} ≤ piOne7 X` (`∀ X ≥ 1`). -/
theorem piOne7_lower_bound_twenty_nine_hundredths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (29 / 100 : ℝ) ≤ (piOne7 X : ℝ) := by
  simpa [kl7Params290, show ((29 : ℝ) / (100 : ℕ)) = (29 / 100 : ℝ) by norm_num] using
    piOne7_rpow_lower_bound_of_minTree7_elim kl7Params290 kl7Tree290_t0 kl7Tree290_t4 kl7Tree290_t5
      kl7Params290_ok kl7Tree290_t0_ok kl7Tree290_t4_ok kl7Tree290_t5_ok
      kl7Tree290_t5_minVal kl7Tree290_t0_minVal
      kl7Tree290_t0_check kl7Tree290_t4_check kl7Tree290_t5_check

/-- Universal backward-closed `7x + 1` `ℕ` lower bound (`γ = 29/100 = 0.290`). -/
theorem piPred7_lower_bound_twenty_nine_hundredths_nat {P : ℕ → Prop}
    (hback : ∀ n, 1 ≤ n → P (collatz7 n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb7 : b % 7 = 4) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ 29 ≤ C * (piPred P X) ^ 100 :=
  piPred7_pow_lower_bound_of_minTree7_elim kl7Params290 kl7Tree290_t0 kl7Tree290_t4 kl7Tree290_t5
    kl7Params290_ok kl7Tree290_t0_ok kl7Tree290_t4_ok kl7Tree290_t5_ok
    kl7Tree290_t5_minVal kl7Tree290_t0_minVal
    kl7Tree290_t0_check kl7Tree290_t4_check kl7Tree290_t5_check hback hb1 hb7 hPb

/-- Universal quadratic-residue (`a % 7 ∈ {1, 2, 4}`) backward-tree growth `c · X^{29/100}` for `7x + 1`. -/
theorem backwardTree7_card_lower_bound_twenty_nine_hundredths {a : ℕ} (ha : 1 ≤ a)
    (ha7 : a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 4 * a ≤ X → c * (X : ℝ) ^ (29 / 100 : ℝ) ≤ (piBasinA 7 a X : ℝ) := by
  simpa [kl7Params290, show ((29 : ℝ) / (100 : ℕ)) = (29 / 100 : ℝ) by norm_num] using
    backwardTree7_rpow_lower_bound_of_minTree7_elim kl7Params290 kl7Tree290_t0 kl7Tree290_t4 kl7Tree290_t5
      kl7Params290_ok kl7Tree290_t0_ok kl7Tree290_t4_ok kl7Tree290_t5_ok
      kl7Tree290_t5_minVal kl7Tree290_t0_minVal
      kl7Tree290_t0_check kl7Tree290_t4_check kl7Tree290_t5_check ha ha7

/-- Master `7x + 1` fractal zero-one power-law dichotomy at `γ = 29/100 = 0.290`. -/
theorem orbit_invariant7_zero_one_twenty_nine_hundredths {P : ℕ → Prop}
    (hinv : ∀ k n, P ((collatz7^[k]) n) ↔ P n)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (29 / 100 : ℝ) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := by
  simpa [kl7Params290, show ((29 : ℝ) / (100 : ℕ)) = (29 / 100 : ℝ) by norm_num] using
    orbit_invariant7_zero_one_of_minTree7_elim kl7Params290 kl7Tree290_t0 kl7Tree290_t4 kl7Tree290_t5
      kl7Params290_ok kl7Tree290_t0_ok kl7Tree290_t4_ok kl7Tree290_t5_ok
      kl7Tree290_t5_minVal kl7Tree290_t0_minVal
      kl7Tree290_t0_check kl7Tree290_t4_check kl7Tree290_t5_check hinv hex

/-- `7x + 1` divergent-orbit zero-one dichotomy at `γ = 29/100 = 0.290`. -/
theorem divergentOrbit7_zero_one_twenty_nine_hundredths
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit7 n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (29 / 100 : ℝ) ≤ (((Finset.Icc 1 X).filter DivergentOrbit7).card : ℝ) := by
  simpa [kl7Params290, show ((29 : ℝ) / (100 : ℕ)) = (29 / 100 : ℝ) by norm_num] using
    divergentOrbit7_zero_one_of_minTree7_elim kl7Params290 kl7Tree290_t0 kl7Tree290_t4 kl7Tree290_t5
      kl7Params290_ok kl7Tree290_t0_ok kl7Tree290_t4_ok kl7Tree290_t5_ok
      kl7Tree290_t5_minVal kl7Tree290_t0_minVal
      kl7Tree290_t0_check kl7Tree290_t4_check kl7Tree290_t5_check hex

/-- `7x + 1` non-`{1}` zero-one dichotomy at `γ = 29/100 = 0.290`. -/
theorem not_reachesOne7_zero_one_twenty_nine_hundredths
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ ¬ ReachesOne7 n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (29 / 100 : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne7 n)).card : ℝ) := by
  simpa [kl7Params290, show ((29 : ℝ) / (100 : ℕ)) = (29 / 100 : ℝ) by norm_num] using
    not_reachesOne7_zero_one_of_minTree7_elim kl7Params290 kl7Tree290_t0 kl7Tree290_t4 kl7Tree290_t5
      kl7Params290_ok kl7Tree290_t0_ok kl7Tree290_t4_ok kl7Tree290_t5_ok
      kl7Tree290_t5_minVal kl7Tree290_t0_minVal
      kl7Tree290_t0_check kl7Tree290_t4_check kl7Tree290_t5_check hex

/-- Master capstone for `7x + 1` at `γ = 29/100 = 0.290`: basin of `1`, universal quadratic-residue
backward trees, `DivergentOrbit7` zero-one dichotomy, and `¬ ReachesOne7` zero-one dichotomy. -/
theorem seven_x_twenty_nine_hundredths_pi_one_master :
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 29 ≤ C * (piOne7 X) ^ 100) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (29 / 100 : ℝ) ≤ (piOne7 X : ℝ)) ∧
    (∀ a : ℕ, 1 ≤ a → (a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4) →
      ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 4 * a ≤ X → c * (X : ℝ) ^ (29 / 100 : ℝ) ≤ (piBasinA 7 a X : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit7 n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ (29 / 100 : ℝ) ≤ (((Finset.Icc 1 X).filter DivergentOrbit7).card : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ ¬ ReachesOne7 n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ (29 / 100 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne7 n)).card : ℝ)) :=
  ⟨piOne7_lower_bound_twenty_nine_hundredths_nat,
   piOne7_lower_bound_twenty_nine_hundredths_real,
   fun _ ha ha7 => backwardTree7_card_lower_bound_twenty_nine_hundredths ha ha7,
   divergentOrbit7_zero_one_twenty_nine_hundredths,
   not_reachesOne7_zero_one_twenty_nine_hundredths⟩

end
