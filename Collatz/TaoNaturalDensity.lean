module

public import Collatz.TaoSumCondMixing
public import Collatz.TaoNaturalDensityCore

import Mathlib.Tactic.Ring

/-!
# Unconditional Natural-Density Upgrade of Tao (2019/2022) — Resolution of Remark 1.16

Assembling the complete audited pipeline:
- `Collatz.TaoProp117Theta`: unconditional uniform-in-`θ` superpolynomial decay of the
  `2`-variable Syracuse characteristic function (`tao_prop_117_theta`).
- `Collatz.TaoSumCondMixing`: unconditional superpolynomial fine-scale `3`-adic mixing of
  the sum-conditioned Syracuse distribution (`osc3_syrCondMeasure_superpoly`).
- `Collatz.TaoNaturalDensityCore`: exact dyadic pushforward, `n`-averaged scale overlap bound,
  dyadic cover, odd-to-all lift, and master log-density-to-natural-density upgrade.
- `Collatz.TaoTheorem11` & `Collatz.TaoDivergence`: unconditional Tao (2019) Theorem 1.1 / 1.7
  and orbit classification.

This capstone module discharges `SyrCondMixingHyp` unconditionally via
`osc3_syrCondMeasure_superpoly_rpow` and proves, with **zero unproven hypotheses, pure finite
`Finset` sums (zero measure theory, zero infinite series), and strictly standard Lean foundations
(`propext`, `Classical.choice`, `Quot.sound`)**:

1. **Master Log-to-Natural Upgrade (Theorem 3)**:
   - `upperNatDensity_lt_of_upperLogDensity_lt`: uniform `upperLogDensity E < δ → upperNatDensity E < ε`
     for all Syracuse-forward-invariant odd predicates `E`.
   - `hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant`: exact equivalence
     `HasNatDensityZero A ↔ HasLogDensityZero A` for every Collatz-forward-invariant `A`.
2. **Resolution of Terence Tao (2019 / *Forum of Mathematics, Pi* 2022), Remark 1.16 (Theorem 4.1)**:
   - `tao_remark_1_16_cutoff_natural_density`: for every `ε > 0`, `∃ N₀`,
     `upperNatDensity {n | ∀ k, N₀ < collatzIter k n} < ε`.
   - **`tao_remark_1_16_natural_density`**: for EVERY diverging function `f : ℕ → ℝ`,
     `HasNatDensityOne (fun n => (collatzMin n : ℝ) < f n)`!
   - Equivalent `collatzIter` (`tao_remark_1_16_natural_density_iter`) and odd Syracuse
     (`tao_remark_1_16_natural_density_syracuse`) formulations.
3. **Natural Density `1` in Every Arithmetic Progression (Theorem 4.2)**:
   - `tao_natural_density_ap`: for every `a ≥ 1`, `b : ℕ`, and diverging `f : ℕ → ℝ`,
     `HasNatDensityOne (fun n => (collatzMin (a * n + b) : ℝ) < f n)`.
4. **Full Natural-Density Upgrade of `Collatz.TaoDivergence` (Theorem 4.3)**:
   - Fixed-delay (`tao_natural_density_delayed_almost_bounded`), consecutive-window
     (`tao_natural_density_consecutive_window_almost_bounded`), and infinitely-often dichotomy
     (`tao_natural_density_divergent_or_frequently_below`) in **natural density `1`**.
   - Exact `HasNatDensityZero ↔ HasLogDensityZero` equivalences for `DivergentOrbit`,
     `¬ IsBoundedOrbit`, `¬ ReachesOne`, `ReachesNontrivialCycle`, and `BackwardTree m`
     (for ALL `m ≥ 1`, even or odd), plus `hasNatDensityOne_reachesOne_iff_log` and
     `hasNatDensityOne_reachesOne_iff_backwardTree_zero`.
   - Finite-verification lower natural density bridge
     `exists_threshold_lowerNatDensity_reachesOne_gt`.

*Epistemic note*: Resolving Tao Remark 1.16 (natural density `1` of almost-bounded orbits) does
NOT establish `HasNatDensityOne ReachesOne` or `HasNatDensityZero DivergentOrbit`; as made
explicit by `hasNatDensityOne_reachesOne_iff_backwardTree_zero`, ruling out a single minimal
counterexample seed `m` whose backward tree has positive density remains open.
-/

@[expose] public section

section DischargeMixing

open scoped Classical

theorem ndSumProb_eq_syrSumProb (n S : ℕ) : ndSumProb n S = syrSumProb n S := by
  unfold ndSumProb syrSumProb
  split_ifs
  · rfl
  · rfl
  · rfl
  · rw [one_div, inv_pow, div_eq_mul_inv]

theorem ndSumWeight_eq_syrSumWeight (n S : ℕ) (Y : ZMod (3 ^ n)) :
    ndSumWeight n S Y = syrSumWeight n S Y := by
  unfold ndSumWeight syrSumWeight
  split_ifs
  · rfl
  · rfl
  · apply Finset.sum_congr rfl
    intro _ _
    rw [one_div, inv_pow]

theorem ndCondMeasure_eq_syrCondMeasure (n S : ℕ) :
    ndCondMeasure n S = syrCondMeasure n S := by
  funext Y
  unfold ndCondMeasure syrCondMeasure
  rw [ndSumWeight_eq_syrSumWeight, ndSumProb_eq_syrSumProb]

/-- Unconditional discharge of `SyrCondMixingHyp` via
`Collatz.TaoSumCondMixing.osc3_syrCondMeasure_superpoly_rpow`. -/
theorem syrCondMixing_unconditional : SyrCondMixingHyp := by
  intro A hA C hC
  rcases osc3_syrCondMeasure_superpoly_rpow A hA C hC with ⟨Cmix, hCmix, Nmix, hbound⟩
  refine ⟨Cmix, hCmix, Nmix, fun n hn m hmn hm S hwin => ?_⟩
  rw [ndCondMeasure_eq_syrCondMeasure]
  exact hbound n hn m hm hmn S hwin

end DischargeMixing

/-!
## Unconditional Theorem 3: Master Log-to-Natural Density Upgrade Metatheorem
-/

section UnconditionalTheorem3

/-- **Unconditional Theorem 3 (Unified Bounded-Exit Log-to-Natural Upgrade)**:
for every `B ≥ 1` and `ε > 0`, there exists `δ > 0` such that every odd predicate `E`
satisfying `E N ∧ 2^S * B < N → E (syracuseIter n N)` with `upperLogDensity E < δ` has
`upperNatDensity E < ε`. -/
theorem upperNatDensity_lt_of_upperLogDensity_lt_of_bounded_syr_inv
    (B : ℕ) (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ E : ℕ → Prop,
        (∀ N : ℕ, E N → Odd N) →
        (∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, E N → 2 ^ (syracuseVals n N).sum * B < N →
          E (syracuseIter n N)) →
        upperLogDensity E < δ →
        upperNatDensity E < ε :=
  upperNatDensity_lt_of_upperLogDensity_lt_of_bounded_syr_inv_of_mixing
    syrCondMixing_unconditional B hB hε

/-- **Unconditional Theorem 3 (Syracuse-Forward-Invariant Log-to-Natural Upgrade)**:
for every `ε > 0`, there exists `δ > 0` such that EVERY Syracuse-forward-invariant odd predicate
`E` with `upperLogDensity E < δ` has `upperNatDensity E < ε`. -/
theorem upperNatDensity_lt_of_upperLogDensity_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ E : ℕ → Prop,
        (∀ N : ℕ, E N → Odd N ∧ E (syracuseStep N)) →
        upperLogDensity E < δ →
        upperNatDensity E < ε :=
  upperNatDensity_lt_of_upperLogDensity_lt_of_mixing syrCondMixing_unconditional hε

/-- **Unconditional Theorem 3 (Master `HasNatDensityZero ↔ HasLogDensityZero` Metatheorem)**:
for EVERY Collatz-forward-invariant predicate `A` (`∀ N ≥ 1, A N → A (collatzStep N)`),
`HasNatDensityZero A ↔ HasLogDensityZero A`! -/
theorem hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant {A : ℕ → Prop}
    (hinv : ∀ N : ℕ, 1 ≤ N → A N → A (collatzStep N)) :
    HasNatDensityZero A ↔ HasLogDensityZero A :=
  hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant_of_mixing
    syrCondMixing_unconditional hinv

end UnconditionalTheorem3

/-!
## Unconditional Theorems 4.1–4.2: Resolution of Tao Remark 1.16 & Arithmetic Progressions
-/

section UnconditionalTaoRemark116

/-- **Unconditional Theorem 4.1(1) (Constant-Cutoff Natural Density Decay)**:
for every `ε > 0`, there exists `N₀ : ℕ` such that
`upperNatDensity (fun n => ∀ k : ℕ, N₀ < collatzIter k n) < ε`. -/
theorem tao_remark_1_16_cutoff_natural_density {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, upperNatDensity (fun n => ∀ k : ℕ, N₀ < collatzIter k n) < ε :=
  tao_remark_1_16_cutoff_natural_density_of_mixing syrCondMixing_unconditional hε

/-- **Unconditional Theorem 4.1(2) (Resolution of Terence Tao 2019/2022, Remark 1.16)**:
for EVERY function `f : ℕ → ℝ` tending to `+∞`, almost all positive integers in **natural
(asymptotic) density** satisfy `(collatzMin n : ℝ) < f n`! -/
theorem tao_remark_1_16_natural_density
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => (collatzMin n : ℝ) < f n) :=
  tao_remark_1_16_natural_density_of_mixing syrCondMixing_unconditional f hf

/-- **Unconditional Theorem 4.1(2) (`collatzIter` Form)**:
for every diverging `f : ℕ → ℝ`,
`HasNatDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n)`. -/
theorem tao_remark_1_16_natural_density_iter
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) :=
  tao_remark_1_16_natural_density_iter_of_mixing syrCondMixing_unconditional f hf

/-- **Unconditional Theorem 4.1(2) (Odd Syracuse Form)**:
for every diverging `f : ℕ → ℝ`,
`HasNatDensityOne (fun n => Odd n → ∃ k : ℕ, (syracuseIter k n : ℝ) < f n)`. -/
theorem tao_remark_1_16_natural_density_syracuse
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => Odd n → ∃ k : ℕ, (syracuseIter k n : ℝ) < f n) :=
  tao_remark_1_16_natural_density_syracuse_of_mixing syrCondMixing_unconditional f hf

/-- **Unconditional Theorem 4.2 (Natural Density `1` in Every Arithmetic Progression)**:
for every `a ≥ 1`, `b : ℕ`, and every diverging `f : ℕ → ℝ`,
`HasNatDensityOne (fun n => (collatzMin (a * n + b) : ℝ) < f n)`. -/
theorem tao_natural_density_ap {a : ℕ} (ha : 1 ≤ a) (b : ℕ)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => (collatzMin (a * n + b) : ℝ) < f n) :=
  tao_natural_density_ap_of_mixing syrCondMixing_unconditional ha b f hf

end UnconditionalTaoRemark116

/-!
## Unconditional Theorem 4.3: Natural-Density Upgrade of `Collatz.TaoDivergence`
-/

section UnconditionalTheorem43

/-- **Unconditional Theorem 4.3(1a) (Fixed-Delay Natural Density `1`)**. -/
theorem tao_natural_density_delayed_almost_bounded (K : ℕ)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => ∃ k : ℕ, K ≤ k ∧ (collatzIter k n : ℝ) < f n) :=
  tao_natural_density_delayed_almost_bounded_of_mixing syrCondMixing_unconditional K f hf

/-- **Unconditional Theorem 4.3(1b) (Consecutive-Window Natural Density `1`)**. -/
theorem tao_natural_density_consecutive_window_almost_bounded (K r : ℕ)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => ∃ k : ℕ, K ≤ k ∧ ∀ j ≤ r, (collatzIter (k + j) n : ℝ) < f n) :=
  tao_natural_density_consecutive_window_almost_bounded_of_mixing
    syrCondMixing_unconditional K r f hf

/-- **Unconditional Theorem 4.3(1c) (Infinitely-Often Dichotomy in Natural Density `1`)**. -/
theorem tao_natural_density_divergent_or_frequently_below
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne
      (fun n => DivergentOrbit n ∨ ∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n) :=
  tao_natural_density_divergent_or_frequently_below_of_mixing syrCondMixing_unconditional f hf

/-- **Unconditional Theorem 4.3(2a)**:
`HasNatDensityZero DivergentOrbit ↔ HasLogDensityZero DivergentOrbit`. -/
theorem hasNatDensityZero_divergentOrbit_iff_log :
    HasNatDensityZero DivergentOrbit ↔ HasLogDensityZero DivergentOrbit :=
  hasNatDensityZero_divergentOrbit_iff_log_of_mixing syrCondMixing_unconditional

/-- **Unconditional Theorem 4.3(2b)**:
`HasNatDensityZero (¬ IsBoundedOrbit) ↔ HasLogDensityZero (¬ IsBoundedOrbit)`. -/
theorem hasNatDensityZero_not_isBoundedOrbit_iff_log :
    HasNatDensityZero (fun n => ¬ IsBoundedOrbit n) ↔
      HasLogDensityZero (fun n => ¬ IsBoundedOrbit n) :=
  hasNatDensityZero_not_isBoundedOrbit_iff_log_of_mixing syrCondMixing_unconditional

/-- **Unconditional Theorem 4.3(2c)**:
`HasNatDensityZero (¬ ReachesOne) ↔ HasLogDensityZero (¬ ReachesOne)`. -/
theorem hasNatDensityZero_not_reachesOne_iff_log :
    HasNatDensityZero (fun n => ¬ ReachesOne n) ↔
      HasLogDensityZero (fun n => ¬ ReachesOne n) :=
  hasNatDensityZero_not_reachesOne_iff_log_of_mixing syrCondMixing_unconditional

/-- **Unconditional Theorem 4.3(2d)**:
`HasNatDensityZero ReachesNontrivialCycle ↔ HasLogDensityZero ReachesNontrivialCycle`. -/
theorem hasNatDensityZero_reachesNontrivialCycle_iff_log :
    HasNatDensityZero ReachesNontrivialCycle ↔ HasLogDensityZero ReachesNontrivialCycle :=
  hasNatDensityZero_reachesNontrivialCycle_iff_log_of_mixing syrCondMixing_unconditional

/-- **Unconditional Theorem 4.3(2e) (All `m ≥ 1`, Even or Odd)**:
`HasNatDensityZero (BackwardTree m) ↔ HasLogDensityZero (BackwardTree m)`. -/
theorem hasNatDensityZero_backwardTree_iff_log {m : ℕ} (hm : 1 ≤ m) :
    HasNatDensityZero (BackwardTree m) ↔ HasLogDensityZero (BackwardTree m) :=
  hasNatDensityZero_backwardTree_iff_log_of_mixing syrCondMixing_unconditional hm

/-- Exact natural-density-`1` vs logarithmic-density-`1` equivalence for `ReachesOne`. -/
theorem hasNatDensityOne_reachesOne_iff_log :
    HasNatDensityOne ReachesOne ↔ HasLogDensityOne ReachesOne := by
  rw [hasNatDensityOne_iff_compl_zero, hasLogDensityOne_iff_compl_zero]
  exact hasNatDensityZero_not_reachesOne_iff_log

/-- Sharp single-seed natural-density equivalence for `ReachesOne`:
`HasNatDensityOne ReachesOne` holds iff every minimal counterexample seed `m ≥ 1` has
`HasNatDensityZero (BackwardTree m)`. -/
theorem hasNatDensityOne_reachesOne_iff_backwardTree_zero :
    HasNatDensityOne ReachesOne ↔
      ∀ m : ℕ, 1 ≤ m → ¬ ReachesOne m → IsMinimalOnOrbit m →
        HasNatDensityZero (BackwardTree m) := by
  rw [hasNatDensityOne_reachesOne_iff_log, hasLogDensityOne_reachesOne_iff_backwardTree_zero]
  constructor
  · intro h m hm hnot hmin
    exact (hasNatDensityZero_backwardTree_iff_log hm).mpr (h m hm hnot hmin)
  · intro h m hm hnot hmin
    exact (hasNatDensityZero_backwardTree_iff_log hm).mp (h m hm hnot hmin)

/-- **Unconditional Theorem 4.3(3) (Finite-Verification Bridge for Positive Lower Natural Density)**:
for EVERY `ε > 0`, there exists a single finite threshold `M₀ : ℕ` such that verifying `ReachesOne`
on `[1, M₀]` unconditionally implies `1 - ε < lowerNatDensity ReachesOne`! -/
theorem exists_threshold_lowerNatDensity_reachesOne_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, (∀ n : ℕ, 0 < n → n ≤ M₀ → ReachesOne n) →
      1 - ε < lowerNatDensity ReachesOne :=
  exists_threshold_lowerNatDensity_reachesOne_gt_of_mixing syrCondMixing_unconditional hε

end UnconditionalTheorem43

end
