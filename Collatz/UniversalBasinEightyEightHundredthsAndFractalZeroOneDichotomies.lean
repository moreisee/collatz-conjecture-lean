module

public import Collatz.Basic
public import Collatz.KrasikovTwoAdicCollapseAndEightySevenFiveUniversalBasins
public import Collatz.KrasikovLagariasEightyEightHundredthsPiOneBound
public import Collatz.UniversalBasinEightySixHundredthsAndFractalZeroOneDichotomies
public import Collatz.FiveXSevenXFractalBasinAndThreeXMinusOneMultiBasinBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# World-Record `γ = 22/25 = 0.880` Universal Backward-Tree Bounds, Fractal Zero-One Dichotomies, and `3x - 1` Sign-Flip Transfer

Zero-certificate-duplication upgrade of ALL universal `3x + 1` backward-tree bounds, all four
fractal zero-one power-law dichotomies & little-`o` contrapositive reductions, and the exact
`3x - 1` sign-flip transfer from `7/8 = 0.875` to the world-record exponent **`22/25 = 0.880`**
(`+0.040` above Krasikov–Lagarias 2003!), directly reusing `klMinTree880_t0_check`/`t2_check`
(`1,615,298` stored leaves, virtual depth `K = 18`):

1. **§1 Universal `3 ∤ a` Backward-Tree Growth at `γ = 22/25 = 0.880`** (no `CycleFree` hypothesis):
   - `piPred_lower_bound_0880_nat` / `piPred_lower_bound_0880_real`,
   - `backwardTree_card_lower_bound_0880_nat` / `backwardTree_card_lower_bound_0880_real`,
   - `backwardTree_card_lower_bound_cycleFree_0880`.
2. **§2 All Four Fractal Zero-One Dichotomies & Little-`o` Reductions at `γ = 22/25 = 0.880`**:
   - `orbit_invariant_zero_one_0880_nat` / `orbit_invariant_zero_one_0880`,
   - `not_reachesOne_zero_one_0880` / `collatzConjecture_of_little_o_0880`,
   - `divergentOrbit_zero_one_0880` / `no_divergentOrbit_of_little_o_0880`,
   - `reachesNontrivialCycle_zero_one_0880` / `no_nontrivialCycle_of_little_o_0880`,
   - `oscillatingUnboundedOrbit_zero_one_0880` / `no_oscillatingUnboundedOrbit_of_little_o_0880`.
3. **§3 Exact `3x - 1` Sign-Flip Transfer at `γ = 22/25 = 0.880` (`y ≥ 23689`)**:
   - `klMinTree880_three_x_minus_one_pred_sign_flip_large_y` and
     `klMinTree880_three_x_minus_one_sign_flip_large_y`.
4. **§4 Master Capstone**:
   - `universal_basin_eighty_eight_hundredths_and_fractal_zero_one_master`.
-/

@[expose] public section

section UniversalBasins0880

open scoped Classical

private theorem piPred_eq_filter_card_880 (P : ℕ → Prop) (X : ℕ) :
    piPred P X = ((Finset.Icc 1 X).filter P).card := by
  unfold piPred; congr 1

private theorem exists_odd_of_collatz_inv_880 {P : ℕ → Prop}
    (hinv : ∀ k n, P (collatzIter k n) ↔ P n) :
    ∀ n : ℕ, 0 < n → P n → ∃ u : ℕ, 0 < u ∧ u % 2 = 1 ∧ P u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hP
    by_cases he : n % 2 = 0
    · have hstep : collatzIter 1 n = n / 2 := by
        rw [collatzIter_succ, collatzIter_zero, collatzStep_even he]
      exact ih (n / 2) (by omega) (by omega) (by rw [← hstep]; exact (hinv 1 n).mpr hP)
    · exact ⟨n, hn, by omega, hP⟩

private theorem reachesNontrivialCycle_collatzIter_iff_880 (k n : ℕ) :
    ReachesNontrivialCycle (collatzIter k n) ↔ ReachesNontrivialCycle n := by
  rw [reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
    reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
    isBoundedOrbit_collatzIter_iff, reachesOne_collatzIter_iff]

/-- **World-Record Universal Backward-Closed `3x + 1` Bound (`γ = 22 / 25 = 0.880`, pure `ℕ`)**:
reuses `klMinTree880_t0_check`/`t2_check` (`1,615,298` stored leaves, `0` cert duplication). -/
theorem piPred_lower_bound_0880_nat {P : ℕ → Prop}
    (hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb3 : b % 3 = 2) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ 22 ≤ C * (piPred P X) ^ 25 :=
  piPred_pow_lower_bound_of_minTree_elim klParams880 klMinTree880_t0 klMinTree880_t2
    klParams880_valid (by decide) (by decide)
    klMinTree880_t0_ok klMinTree880_t2_ok
    klMinTree880_t0_check klMinTree880_t2_check
    hback hb1 hb3 hPb

/-- **World-Record Universal Backward-Closed `3x + 1` Bound (`γ = 22 / 25 = 0.880`, `Real.rpow`)**. -/
theorem piPred_lower_bound_0880_real {P : ℕ → Prop}
    (hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb3 : b % 3 = 2) (hPb : P b) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, b ≤ X → c * (X : ℝ) ^ ((22 : ℝ) / 25) ≤ (piPred P X : ℝ) := by
  simpa [klParams880, show ((22 : ℝ) / (25 : ℕ)) = ((22 : ℝ) / 25) by norm_num] using
    piPred_rpow_lower_bound_of_minTree_elim klParams880 klMinTree880_t0 klMinTree880_t2
      klParams880_valid (by decide) (by decide)
      klMinTree880_t0_ok klMinTree880_t2_ok
      klMinTree880_t0_check klMinTree880_t2_check
      hback hb1 hb3 hPb

/-- **World-Record Universal `3 ∤ a` Backward-Tree Growth Theorem (`γ = 22 / 25 = 0.880`, pure `ℕ`)**:
for EVERY `a ≥ 1` with `3 ∤ a` (no `CycleFree` hypothesis needed!), the backward Collatz tree of `a`
satisfies `X ^ 22 ≤ C * |{n ∈ [1..X] : BackwardTree a n}| ^ 25` for all `X ≥ 2 * a`. -/
theorem backwardTree_card_lower_bound_0880_nat {a : ℕ} (ha : 1 ≤ a) (ha3 : a % 3 ≠ 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 2 * a ≤ X →
      X ^ 22 ≤ C * (((Finset.Icc 1 X).filter (BackwardTree a)).card) ^ 25 := by
  have hback : ∀ n, 1 ≤ n → BackwardTree a (collatzStep n) → BackwardTree a n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by rw [collatzIter_succ, hk]⟩
  have hcases : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · have hbt : BackwardTree a (2 * a) := ⟨1, by
      rw [collatzIter_succ, collatzIter_zero, collatzStep_even (by omega),
          Nat.mul_div_cancel_left a (by decide)]⟩
    rcases piPred_lower_bound_0880_nat hback (b := 2 * a) (by omega) (by omega) hbt with ⟨C, hC, h⟩
    refine ⟨C, hC, fun X hX => ?_⟩
    rw [← piPred_eq_filter_card_880]; exact h X hX
  · have hbt : BackwardTree a a := ⟨0, rfl⟩
    rcases piPred_lower_bound_0880_nat hback (b := a) ha h2 hbt with ⟨C, hC, h⟩
    refine ⟨C, hC, fun X hX => ?_⟩
    rw [← piPred_eq_filter_card_880]; exact h X (by omega)

/-- **World-Record Universal `3 ∤ a` Backward-Tree Growth Theorem (`γ = 22 / 25 = 0.880`, `Real.rpow`)**. -/
theorem backwardTree_card_lower_bound_0880_real {a : ℕ} (ha : 1 ≤ a) (ha3 : a % 3 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 2 * a ≤ X →
      c * (X : ℝ) ^ ((22 : ℝ) / 25) ≤ (((Finset.Icc 1 X).filter (BackwardTree a)).card : ℝ) := by
  have hback : ∀ n, 1 ≤ n → BackwardTree a (collatzStep n) → BackwardTree a n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by rw [collatzIter_succ, hk]⟩
  have hcases : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · have hbt : BackwardTree a (2 * a) := ⟨1, by
      rw [collatzIter_succ, collatzIter_zero, collatzStep_even (by omega),
          Nat.mul_div_cancel_left a (by decide)]⟩
    rcases piPred_lower_bound_0880_real hback (b := 2 * a) (by omega) (by omega) hbt with ⟨c, hc, h⟩
    refine ⟨c, hc, fun X hX => ?_⟩
    rw [← piPred_eq_filter_card_880]; exact h X hX
  · have hbt : BackwardTree a a := ⟨0, rfl⟩
    rcases piPred_lower_bound_0880_real hback (b := a) ha h2 hbt with ⟨c, hc, h⟩
    refine ⟨c, hc, fun X hX => ?_⟩
    rw [← piPred_eq_filter_card_880]; exact h X (by omega)

/-- **Upgraded Cycle-Free Backward-Tree Theorem (`7/8 → 22/25 = 0.880`)**. -/
theorem backwardTree_card_lower_bound_cycleFree_0880 :
    ∀ a : ℕ, 5 ≤ a → a % 3 = 2 → CycleFree a →
      ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, a ≤ X →
        c * (X : ℝ) ^ ((22 : ℝ) / 25) ≤ (((Finset.Icc 1 X).filter (BackwardTree a)).card : ℝ) := by
  intro a ha5 ha3 _
  have hback : ∀ n, 1 ≤ n → BackwardTree a (collatzStep n) → BackwardTree a n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by rw [collatzIter_succ, hk]⟩
  rcases piPred_lower_bound_0880_real hback (b := a) (by omega) ha3 ⟨0, rfl⟩ with ⟨c, hc, h⟩
  refine ⟨c, hc, fun X hX => ?_⟩
  rw [← piPred_eq_filter_card_880]; exact h X hX

/-- **Master `3x + 1` Zero-One Power-Law Dichotomy (`γ = 22 / 25 = 0.880`, pure `ℕ`)**:
if ANY `collatzIter`-invariant predicate `P` holds for even ONE positive integer, then
`X ^ 22 ≤ C * |{n ∈ [1..X] : P n}| ^ 25` for all `X ≥ X₀`. -/
theorem orbit_invariant_zero_one_0880_nat {P : ℕ → Prop}
    (hinv : ∀ k n, P (collatzIter k n) ↔ P n)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ C : ℕ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      X ^ 22 ≤ C * (((Finset.Icc 1 X).filter P).card) ^ 25 := by
  rcases hex with ⟨n₀, hn₀, hPn₀⟩
  rcases exists_odd_of_collatz_inv_880 hinv n₀ hn₀ hPn₀ with ⟨u, hu_pos, hu_odd, hPu⟩
  let b : ℕ := (3 * u + 1) / 2
  have hb_step : collatzIter 2 u = b := by
    rw [collatzIter_succ, collatzStep_odd hu_odd, collatzIter_succ, collatzIter_zero,
      collatzStep_even (by omega)]
  have hPb : P b := hb_step ▸ (hinv 2 u).mpr hPu
  have hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n := fun n _ h =>
    (hinv 1 n).mp (by simpa [collatzIter_succ, collatzIter_zero] using h)
  rcases piPred_lower_bound_0880_nat hback (b := b) (by dsimp [b]; omega) (by dsimp [b]; omega) hPb with ⟨C, hC, h⟩
  refine ⟨C, hC, b, fun X hX => ?_⟩
  rw [← piPred_eq_filter_card_880]; exact h X hX

/-- **Master `3x + 1` Zero-One Power-Law Dichotomy (`γ = 22 / 25 = 0.880`, `Real.rpow`)**. -/
theorem orbit_invariant_zero_one_0880 {P : ℕ → Prop}
    (hinv : ∀ k n, P (collatzIter k n) ↔ P n)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((22 : ℝ) / 25) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := by
  rcases hex with ⟨n₀, hn₀, hPn₀⟩
  rcases exists_odd_of_collatz_inv_880 hinv n₀ hn₀ hPn₀ with ⟨u, hu_pos, hu_odd, hPu⟩
  let b : ℕ := (3 * u + 1) / 2
  have hb_step : collatzIter 2 u = b := by
    rw [collatzIter_succ, collatzStep_odd hu_odd, collatzIter_succ, collatzIter_zero,
      collatzStep_even (by omega)]
  have hPb : P b := hb_step ▸ (hinv 2 u).mpr hPu
  have hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n := fun n _ h =>
    (hinv 1 n).mp (by simpa [collatzIter_succ, collatzIter_zero] using h)
  rcases piPred_lower_bound_0880_real hback (b := b) (by dsimp [b]; omega) (by dsimp [b]; omega) hPb with ⟨c, hc, h⟩
  refine ⟨c, hc, b, fun X hX => ?_⟩
  rw [← piPred_eq_filter_card_880]; exact h X hX

/-- **Zero-One Law #1 (`¬ ReachesOne`, `γ = 22 / 25 = 0.880`)**: if `CollatzConjecture` fails,
at least `c · X^{22/25}` integers up to `X` fail to reach `1`. -/
theorem not_reachesOne_zero_one_0880 (hfail : ¬ CollatzConjecture) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((22 : ℝ) / 25) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ) := by
  have hex : ∃ n₀ : ℕ, 0 < n₀ ∧ ¬ ReachesOne n₀ := by
    by_contra hall; push Not at hall; exact hfail hall
  rcases orbit_invariant_zero_one_0880 (P := fun n => ¬ ReachesOne n)
    (fun k n => not_congr (reachesOne_collatzIter_iff k n)) hex with ⟨c, hc, X₀, h⟩
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  have hcard : @Finset.card ℕ (@Finset.filter ℕ (fun n => ¬ ReachesOne n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) =
      ((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card := by congr 1; ext n; simp
  rw [← hcard]; exact h X hX

/-- **Contrapositive Reduction of `CollatzConjecture` (`γ = 22 / 25 = 0.880`)**: proving
`liminf |{n ≤ X | ¬ ReachesOne n}| / X^{22/25} = 0` proves the full `CollatzConjecture`. -/
theorem collatzConjecture_of_little_o_0880
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ) < c * (X : ℝ) ^ ((22 : ℝ) / 25)) :
    CollatzConjecture := by
  by_contra hfail
  rcases not_reachesOne_zero_one_0880 hfail with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **Zero-One Law #2 (`DivergentOrbit`, `γ = 22 / 25 = 0.880`)**: if even ONE divergent orbit exists,
at least `c · X^{22/25}` integers up to `X` diverge to `+∞`. -/
theorem divergentOrbit_zero_one_0880 (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((22 : ℝ) / 25) ≤ (((Finset.Icc 1 X).filter DivergentOrbit).card : ℝ) :=
  orbit_invariant_zero_one_0880 divergentOrbit_collatzIter_iff hex

/-- **Contrapositive Reduction of `NoDivergentOrbits` (`γ = 22 / 25 = 0.880`)**. -/
theorem no_divergentOrbit_of_little_o_0880
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter DivergentOrbit).card : ℝ) < c * (X : ℝ) ^ ((22 : ℝ) / 25)) :
    ∀ n : ℕ, 0 < n → ¬ DivergentOrbit n := by
  intro n hn hdiv
  rcases divergentOrbit_zero_one_0880 ⟨n, hn, hdiv⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **Zero-One Law #3 (`ReachesNontrivialCycle`, `γ = 22 / 25 = 0.880`)**: if even ONE nontrivial
positive cycle exists, its basin has size `≥ c · X^{22/25}`. -/
theorem reachesNontrivialCycle_zero_one_0880 (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ ReachesNontrivialCycle n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((22 : ℝ) / 25) ≤ (((Finset.Icc 1 X).filter ReachesNontrivialCycle).card : ℝ) :=
  orbit_invariant_zero_one_0880 reachesNontrivialCycle_collatzIter_iff_880 hex

/-- **Contrapositive Reduction of `NoNontrivialCycles` (`γ = 22 / 25 = 0.880`)**. -/
theorem no_nontrivialCycle_of_little_o_0880
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter ReachesNontrivialCycle).card : ℝ) < c * (X : ℝ) ^ ((22 : ℝ) / 25)) :
    ∀ n : ℕ, 0 < n → IsPeriodic n → ReachesOne n := by
  intro n hn hper
  by_contra hnr
  have hrc : ReachesNontrivialCycle n := ⟨0, by simpa using hper, by simpa using hnr⟩
  rcases reachesNontrivialCycle_zero_one_0880 ⟨n, hn, hrc⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **Zero-One Law #4 (`OscillatingUnboundedOrbit`, `γ = 22 / 25 = 0.880`)**: if even ONE oscillating
unbounded orbit exists, at least `c · X^{22/25}` integers up to `X` have oscillating unbounded orbits. -/
theorem oscillatingUnboundedOrbit_zero_one_0880
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ OscillatingUnboundedOrbit n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((22 : ℝ) / 25) ≤ (((Finset.Icc 1 X).filter OscillatingUnboundedOrbit).card : ℝ) :=
  orbit_invariant_zero_one_0880 oscillatingUnboundedOrbit_collatzIter_iff hex

/-- **Contrapositive Reduction of `NoOscillatingUnboundedOrbits` (`γ = 22 / 25 = 0.880`)**. -/
theorem no_oscillatingUnboundedOrbit_of_little_o_0880
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter OscillatingUnboundedOrbit).card : ℝ) < c * (X : ℝ) ^ ((22 : ℝ) / 25)) :
    ∀ n : ℕ, 0 < n → ¬ OscillatingUnboundedOrbit n := by
  intro n hn hosc
  rcases oscillatingUnboundedOrbit_zero_one_0880 ⟨n, hn, hosc⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

end UniversalBasins0880

section ThreeXMinusOneSignFlip0880

open scoped Classical

private theorem piPredModGt1Gen_mono_880 {P : ℕ → Prop} {M r x y : ℕ} (h : x ≤ y) :
    piPredModGt1Gen P M r x ≤ piPredModGt1Gen P M r y := by
  unfold piPredModGt1Gen; apply Finset.card_le_card; intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

private theorem piPredModGt1Gen_eq_piBasinModGt1_880 (target M r x : ℕ) :
    piPredModGt1Gen (Reaches3m target) M r x = piBasinModGt1 target M r x := by
  unfold piPredModGt1Gen piBasinModGt1; congr 1

/-- **Exact `r ↦ 3^{18} - r (mod 3^{18})` Sign-Flip `3x - 1` Transfer at `γ = 22 / 25 = 0.880`
for EVERY `n ≥ 2` Backward-Closed Predicate `P` and ALL `y ≥ 23689`**:
reuses `klMinTree880_t0_check`/`t2_check` (`129,140,163` virtual states, `0` extra checks)
to transfer the full `γ = 22/25 = 0.880` `2`-step Krasikov–Lagarias inequality verbatim to `3x - 1`! -/
theorem klMinTree880_three_x_minus_one_pred_sign_flip_large_y {P : ℕ → Prop}
    (hback : ∀ n, 2 ≤ n → P (collatz3m n) → P n) {y : ℚ} (hy : 23689 ≤ y) :
    let w880 := klMinWeight klMinTree880_t0 klMinTree880_t2 100000 29510
    (∑ i ∈ Finset.range (3 ^ 17),
        w880 (next4Idx 18 i) *
          piPredModGt1Gen P (3 ^ 18) (negR 18 i) ⌊y / ((1841 : ℚ) / 1829) ^ 212⌋₊
    + ∑ i ∈ Finset.range (3 ^ 17),
        (if i % 3 = 0 then
           min3Val (3 ^ 16) w880 (r1Idx 18 i) *
             piPredModGt1Gen P (3 ^ 18) (negR 18 i) ⌊y / ((1841 : ℚ) / 1829) ^ 44⌋₊
         else 0)
    + ∑ i ∈ Finset.range (3 ^ 17),
        (if i % 3 = 2 then
           min3Val (3 ^ 16) w880 (r3Idx 18 i) *
             piPredModGt1Gen P (3 ^ 18) (negR 18 i) ⌊((1841 : ℚ) / 1829) ^ 62 * y⌋₊
         else 0)
    ≤ ∑ i ∈ Finset.range (3 ^ 17),
        w880 i *
          piPredModGt1Gen P (3 ^ 18) (negR 18 i) ⌊y⌋₊) ∧
    (∀ i < 3 ^ 17,
      100000 * w880 i + 1 ≤
        29510 * w880 (next4Idx 18 i) +
        (if i % 3 = 0 then 77623 * min3Val (3 ^ 16) w880 (r1Idx 18 i)
         else if i % 3 = 2 then 142891 * min3Val (3 ^ 16) w880 (r3Idx 18 i) else 0)) := by
  dsimp only
  have hd4_ge : (4 : ℚ) ≤ ((1841 : ℚ) / 1829) ^ 212 := by
    have h106 : (2 : ℚ) ≤ ((1841 : ℚ) / 1829) ^ 106 := by
      have hnat : 2 * 1829 ^ 106 ≤ 1841 ^ 106 := by decide
      rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast hnat
    rw [show (212 : ℕ) = 106 + 106 by decide, pow_add]; nlinarith
  have hy4 : y / ((1841 : ℚ) / 1829) ^ 212 ≤ y / 4 := by
    rw [div_le_div_iff₀ (pow_pos (by positivity) _) (by positivity)]
    nlinarith
  have hd34_gap : y / ((1841 : ℚ) / 1829) ^ 44 ≤ (3 * (y / 2) - 1) / 2 := by
    have hnat : 2 * 1841 ^ 44 ≤ 23689 * (3 * 1841 ^ 44 - 4 * 1829 ^ 44) := by decide
    have h3 : 4 * 1829 ^ 44 ≤ 3 * 1841 ^ 44 := by decide
    have hq : (1 : ℚ) / 2 ≤ ((3 / 4 : ℚ) - ((1829 : ℚ) / 1841) ^ 44) * 23689 := by
      have hz : (2 : ℚ) * (1841 : ℚ) ^ 44 ≤ 23689 * (3 * (1841 : ℚ) ^ 44 - 4 * (1829 : ℚ) ^ 44) := by
        have : (2 : ℤ) * (1841 : ℤ) ^ 44 ≤ 23689 * (3 * (1841 : ℤ) ^ 44 - 4 * (1829 : ℤ) ^ 44) := by
          zify [h3] at hnat ⊢; exact hnat
        exact_mod_cast this
      have hp : (0 : ℚ) < 1841 ^ 44 := by positivity
      have hcalc : (((3 / 4 : ℚ) - (1829 : ℚ) ^ 44 / (1841 : ℚ) ^ 44) * 23689) * (1841 : ℚ) ^ 44 =
          (23689 * (3 * (1841 : ℚ) ^ 44 - 4 * (1829 : ℚ) ^ 44)) / 4 := by field_simp
      have hmain : (1 : ℚ) / 2 * (1841 : ℚ) ^ 44 ≤
          (((3 / 4 : ℚ) - (1829 : ℚ) ^ 44 / (1841 : ℚ) ^ 44) * 23689) * (1841 : ℚ) ^ 44 := by
        rw [hcalc]; linarith only [hz]
      rw [div_pow]; exact le_of_mul_le_mul_right hmain hp
    have hinv_eq : y / ((1841 : ℚ) / 1829) ^ 44 = ((1829 : ℚ) / 1841) ^ 44 * y := by
      rw [div_pow, div_eq_mul_inv, inv_div, div_pow, mul_comm]
    rw [hinv_eq]
    have hdiff_nn : 0 ≤ (3 / 4 : ℚ) - ((1829 : ℚ) / 1841) ^ 44 := by
      have h3q : (4 : ℚ) * 1829 ^ 44 ≤ 3 * 1841 ^ 44 := by exact_mod_cast h3
      have hle : (1829 : ℚ) ^ 44 / 1841 ^ 44 ≤ 3 / 4 :=
        (div_le_div_iff₀ (by positivity : (0 : ℚ) < 1841 ^ 44) (by positivity : (0 : ℚ) < 4)).mpr
          (by linarith only [h3q])
      rw [div_pow]; linarith only [hle]
    have hmul : ((3 / 4 : ℚ) - ((1829 : ℚ) / 1841) ^ 44) * 23689 ≤
        ((3 / 4 : ℚ) - ((1829 : ℚ) / 1841) ^ 44) * y :=
      mul_le_mul_of_nonneg_left hy hdiff_nn
    linarith
  have hd32_gap : ((1841 : ℚ) / 1829) ^ 62 * y ≤ (3 * y - 1) / 2 := by
    have hnat : 1829 ^ 62 ≤ 23689 * (3 * 1829 ^ 62 - 2 * 1841 ^ 62) := by decide
    have h3 : 2 * 1841 ^ 62 ≤ 3 * 1829 ^ 62 := by decide
    have hz : ((1829 : ℚ) ^ 62) ≤ 23689 * (3 * (1829 : ℚ) ^ 62 - 2 * (1841 : ℚ) ^ 62) := by
      have : (1829 ^ 62 : ℤ) ≤ 23689 * (3 * (1829 ^ 62 : ℤ) - 2 * (1841 ^ 62 : ℤ)) := by
        zify [h3] at hnat ⊢; exact hnat
      exact_mod_cast this
    have hp : (0 : ℚ) < 1829 ^ 62 := by positivity
    have hq : (1 : ℚ) / 2 ≤ ((3 / 2 : ℚ) - ((1841 : ℚ) / 1829) ^ 62) * 23689 := by
      have hcalc : (((3 / 2 : ℚ) - (1841 : ℚ) ^ 62 / (1829 : ℚ) ^ 62) * 23689) * (1829 : ℚ) ^ 62 =
          (23689 * (3 * (1829 : ℚ) ^ 62 - 2 * (1841 : ℚ) ^ 62)) / 2 := by field_simp
      have hmain : (1 : ℚ) / 2 * (1829 : ℚ) ^ 62 ≤
          (((3 / 2 : ℚ) - (1841 : ℚ) ^ 62 / (1829 : ℚ) ^ 62) * 23689) * (1829 : ℚ) ^ 62 := by
        rw [hcalc]; linarith only [hz]
      rw [div_pow]; exact le_of_mul_le_mul_right hmain hp
    have hdiff_nn : 0 ≤ (3 / 2 : ℚ) - ((1841 : ℚ) / 1829) ^ 62 := by
      have h3q : (2 : ℚ) * 1841 ^ 62 ≤ 3 * 1829 ^ 62 := by exact_mod_cast h3
      have hle : (1841 : ℚ) ^ 62 / 1829 ^ 62 ≤ 3 / 2 :=
        (div_le_div_iff₀ (by positivity : (0 : ℚ) < 1829 ^ 62) (by positivity : (0 : ℚ) < 2)).mpr
          (by linarith only [h3q])
      rw [div_pow]; linarith only [hle]
    have hmul : ((3 / 2 : ℚ) - ((1841 : ℚ) / 1829) ^ 62) * 23689 ≤
        ((3 / 2 : ℚ) - ((1841 : ℚ) / 1829) ^ 62) * y :=
      mul_le_mul_of_nonneg_left hy hdiff_nn
    linarith
  let w880 := klMinWeight klMinTree880_t0 klMinTree880_t2 100000 29510
  have htwo := two_step_weighted_diff_ineq_3m_pred_gen hback 18 (by decide) w880 (q := y) (by linarith)
  constructor
  · have hfour_sum :
        ∑ i ∈ Finset.range (3 ^ 17), w880 (next4Idx 18 i) *
            piPredModGt1Gen P (3 ^ 18) (negR 18 i) ⌊y / ((1841 : ℚ) / 1829) ^ 212⌋₊ ≤
        ∑ i ∈ Finset.range (3 ^ 17), w880 (next4Idx 18 i) *
            piPredModGt1Gen P (3 ^ 18) (negR 18 i) ⌊y / 4⌋₊ :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (piPredModGt1Gen_mono_880 (Nat.floor_mono hy4))
    have hsum1 :
        ∑ i ∈ Finset.range (3 ^ 17), (if i % 3 = 0 then min3Val (3 ^ 16) w880 (r1Idx 18 i) *
            piPredModGt1Gen P (3 ^ 18) (negR 18 i) ⌊y / ((1841 : ℚ) / 1829) ^ 44⌋₊ else 0) ≤
        ∑ i ∈ Finset.range (3 ^ 17), (if i % 3 = 0 then min3Val (3 ^ 16) w880 (r1Idx 18 i) *
            piPredModGt1Gen P (3 ^ 18) (negR 18 i) ⌊(3 * (y / 2) - 1) / 2⌋₊ else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_; split_ifs
      · exact Nat.mul_le_mul_left _ (piPredModGt1Gen_mono_880 (Nat.floor_mono hd34_gap))
      · exact le_rfl
    have hsum2 :
        ∑ i ∈ Finset.range (3 ^ 17), (if i % 3 = 2 then min3Val (3 ^ 16) w880 (r3Idx 18 i) *
            piPredModGt1Gen P (3 ^ 18) (negR 18 i) ⌊((1841 : ℚ) / 1829) ^ 62 * y⌋₊ else 0) ≤
        ∑ i ∈ Finset.range (3 ^ 17), (if i % 3 = 2 then min3Val (3 ^ 16) w880 (r3Idx 18 i) *
            piPredModGt1Gen P (3 ^ 18) (negR 18 i) ⌊(3 * y - 1) / 2⌋₊ else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_; split_ifs
      · exact Nat.mul_le_mul_left _ (piPredModGt1Gen_mono_880 (Nat.floor_mono hd32_gap))
      · exact le_rfl
    exact le_trans (Nat.add_le_add (Nat.add_le_add hfour_sum hsum1) hsum2) htwo
  · intro i hi
    have hsound := klMinElim_sub_sound klParams880 klMinTree880_t0 klMinTree880_t2
      (by decide) (by decide) (by decide) (by decide)
      klMinTree880_t0_ok klMinTree880_t2_ok
      klMinTree880_t0_check klMinTree880_t2_check i hi
    exact hsound.2.2

/-- **Exact `3x - 1` Target-Basin Sign-Flip Transfer at `γ = 22 / 25 = 0.880` (`y ≥ 23689`)**:
direct `0.875 → 0.880` upgrade of `klMinTree875_three_x_minus_one_sign_flip_large_y` for every
`3x - 1` basin `piBasinModGt1 target` (`{1}`, `{5, 7}`, `{17..136}`, and any other target). -/
theorem klMinTree880_three_x_minus_one_sign_flip_large_y {target : ℕ} {y : ℚ} (hy : 23689 ≤ y) :
    let w880 := klMinWeight klMinTree880_t0 klMinTree880_t2 100000 29510
    (∑ i ∈ Finset.range (3 ^ 17),
        w880 (next4Idx 18 i) *
          piBasinModGt1 target (3 ^ 18) (negR 18 i) ⌊y / ((1841 : ℚ) / 1829) ^ 212⌋₊
    + ∑ i ∈ Finset.range (3 ^ 17),
        (if i % 3 = 0 then
           min3Val (3 ^ 16) w880 (r1Idx 18 i) *
             piBasinModGt1 target (3 ^ 18) (negR 18 i) ⌊y / ((1841 : ℚ) / 1829) ^ 44⌋₊
         else 0)
    + ∑ i ∈ Finset.range (3 ^ 17),
        (if i % 3 = 2 then
           min3Val (3 ^ 16) w880 (r3Idx 18 i) *
             piBasinModGt1 target (3 ^ 18) (negR 18 i) ⌊((1841 : ℚ) / 1829) ^ 62 * y⌋₊
         else 0)
    ≤ ∑ i ∈ Finset.range (3 ^ 17),
        w880 i *
          piBasinModGt1 target (3 ^ 18) (negR 18 i) ⌊y⌋₊) ∧
    (∀ i < 3 ^ 17,
      100000 * w880 i + 1 ≤
        29510 * w880 (next4Idx 18 i) +
        (if i % 3 = 0 then 77623 * min3Val (3 ^ 16) w880 (r1Idx 18 i)
         else if i % 3 = 2 then 142891 * min3Val (3 ^ 16) w880 (r3Idx 18 i) else 0)) := by
  have hback : ∀ n, 2 ≤ n → Reaches3m target (collatz3m n) → Reaches3m target n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩
  have h := klMinTree880_three_x_minus_one_pred_sign_flip_large_y hback hy
  simpa only [piPredModGt1Gen_eq_piBasinModGt1_880] using h

end ThreeXMinusOneSignFlip0880

section MasterCapstone0880

open scoped Classical

/-- **World-Record Master Capstone (`γ = 22/25 = 0.880` Universal Basins, Zero-One Laws & `3x - 1` Transfer)**:
unconditionally bundles:
1. Universal `3 ∤ a` backward-tree lower bounds at `γ = 22/25 = 0.880` (no `CycleFree` hypothesis),
2. All four `3x + 1` zero-one power-law dichotomies upgraded to `γ = 22/25 = 0.880`
   (`¬ ReachesOne`, `DivergentOrbit`, `ReachesNontrivialCycle`, `OscillatingUnboundedOrbit`), and
3. Exact `3x - 1` `0.880` sign-flip transfer for every target basin and all `y ≥ 23689`. -/
theorem universal_basin_eighty_eight_hundredths_and_fractal_zero_one_master :
    (∀ a : ℕ, 1 ≤ a → a % 3 ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 2 * a ≤ X →
        c * (X : ℝ) ^ ((22 : ℝ) / 25) ≤ (((Finset.Icc 1 X).filter (BackwardTree a)).card : ℝ)) ∧
    ((¬ CollatzConjecture) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ ((22 : ℝ) / 25) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ ((22 : ℝ) / 25) ≤ (((Finset.Icc 1 X).filter DivergentOrbit).card : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ ReachesNontrivialCycle n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ ((22 : ℝ) / 25) ≤ (((Finset.Icc 1 X).filter ReachesNontrivialCycle).card : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ OscillatingUnboundedOrbit n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ ((22 : ℝ) / 25) ≤ (((Finset.Icc 1 X).filter OscillatingUnboundedOrbit).card : ℝ)) ∧
    (∀ target : ℕ, ∀ y : ℚ, 23689 ≤ y →
      let w880 := klMinWeight klMinTree880_t0 klMinTree880_t2 100000 29510
      (∑ i ∈ Finset.range (3 ^ 17),
          w880 (next4Idx 18 i) *
            piBasinModGt1 target (3 ^ 18) (negR 18 i) ⌊y / ((1841 : ℚ) / 1829) ^ 212⌋₊
      + ∑ i ∈ Finset.range (3 ^ 17),
          (if i % 3 = 0 then
             min3Val (3 ^ 16) w880 (r1Idx 18 i) *
               piBasinModGt1 target (3 ^ 18) (negR 18 i) ⌊y / ((1841 : ℚ) / 1829) ^ 44⌋₊
           else 0)
      + ∑ i ∈ Finset.range (3 ^ 17),
          (if i % 3 = 2 then
             min3Val (3 ^ 16) w880 (r3Idx 18 i) *
               piBasinModGt1 target (3 ^ 18) (negR 18 i) ⌊((1841 : ℚ) / 1829) ^ 62 * y⌋₊
           else 0)
      ≤ ∑ i ∈ Finset.range (3 ^ 17),
          w880 i *
            piBasinModGt1 target (3 ^ 18) (negR 18 i) ⌊y⌋₊) ∧
      (∀ i < 3 ^ 17,
        100000 * w880 i + 1 ≤
          29510 * w880 (next4Idx 18 i) +
          (if i % 3 = 0 then 77623 * min3Val (3 ^ 16) w880 (r1Idx 18 i)
           else if i % 3 = 2 then 142891 * min3Val (3 ^ 16) w880 (r3Idx 18 i) else 0))) :=
  ⟨fun _ ha ha3 => backwardTree_card_lower_bound_0880_real ha ha3,
   not_reachesOne_zero_one_0880,
   divergentOrbit_zero_one_0880,
   reachesNontrivialCycle_zero_one_0880,
   oscillatingUnboundedOrbit_zero_one_0880,
   fun _ _ hy => klMinTree880_three_x_minus_one_sign_flip_large_y hy⟩

end MasterCapstone0880

end
