module

public import Collatz.TaoTheorem11
public import Collatz.Core

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divergent Orbits, Infinitely-Often Descent, and Sharp Tao (2019) Reductions

Building directly on the unconditional formalization of Terence Tao (2019 / *Forum of Mathematics, Pi*
2022) Theorem 1.1 and Theorem 1.7 in `Collatz.TaoTheorem11` (together with `Collatz.Core`,
`Collatz.Terras`, `Collatz.LogDensity`, and `Collatz.TaoReduction`), this module establishes four
clusters of **100% unconditional** results with strictly standard Lean foundations
(`propext`, `Classical.choice`, `Quot.sound`) and default compiler limits:

1. **Exact Orbit Classification & Syracuse Equivalence**:
   - `DivergentOrbit n` (`collatzIter k n → ∞`), `SyracuseDivergentOrbit n` (`syracuseIter k n → ∞`),
     `OscillatingUnboundedOrbit n` (`¬ IsBoundedOrbit n ∧ ¬ DivergentOrbit n`),
     `ReachesNontrivialCycle n`, `IsMinimalOnOrbit n`, `IsDivergentMin n`, and `BackwardTree m n`.
   - `divergentOrbit_iff_forall_exists_ge`: exact equivalence of `DivergentOrbit n` with `liminf = ∞`.
   - `divergentOrbit_iff_syracuseDivergentOrbit`: exact equivalence between standard Collatz and
     Syracuse divergence on all `n ≥ 1`.
   - `not_reachesOne_trichotomy`: exact pairwise-disjoint partition of `¬ ReachesOne n` (`n > 0`) into
     `ReachesNontrivialCycle n`, `DivergentOrbit n`, and `OscillatingUnboundedOrbit n`.

2. **Fixed-Delay, Consecutive-Window, and Infinitely-Often Strengthenings of Tao (2019)**:
   - `upperLogDensity_collatzIter_preimage_le`: quantitative pullback scaling
     `upperLogDensity (A ∘ collatzIter K) ≤ (9 / 2)^K * upperLogDensity A`.
   - `tao_2019_delayed_almost_bounded` & `tao_2019_consecutive_window_almost_bounded`: for every fixed
     delay `K`, every window length `r`, and every diverging `f → +∞`, almost all integers (logarithmic
     density `1`) stay strictly below `f n` for `r + 1` consecutive steps starting at some `k ≥ K`.
   - **`tao_2019_divergent_or_frequently_below`** (100% unconditional): for every diverging `f → +∞`,
     `HasLogDensityOne (fun n => DivergentOrbit n ∨ ∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n)`.
   - `hasLogDensityZero_divergentOrbit_iff_frequently_below`: exact equivalence between
     `HasLogDensityZero DivergentOrbit` and `HasLogDensityOne (∃ᶠ k, collatzIter k n < f n)`.
   - `hasNatDensityZero_isDivergentMin` & `hasLogDensityZero_isDivergentMin`: minimal seed elements of
     divergent orbits have natural density `0` (and hence logarithmic density `0`).
   - `hasLogDensityZero_cycle_min_ge`: orbits entering a nontrivial cycle whose minimum is `≥ f n` have
     logarithmic density `0`.

3. **Exact Finite-Verification Bridge to Positive Lower Logarithmic Density of `ReachesOne`**:
   - `lowerLogDensity` and exact duality `lowerLogDensity_eq_one_sub_upperLogDensity_compl`.
   - `upperLogDensity_not_reachesOne_le_of_le_reachesOne`: if `∀ n ∈ [1, M], ReachesOne n` (`M ≥ N₁`),
     then `upperLogDensity (¬ ReachesOne) ≤ C * (Real.log M)^(-1/5)`.
   - `exists_threshold_lowerLogDensity_reachesOne_gt`: for every `ε > 0`, there is a single finite
     verification threshold `M₀` such that verifying `ReachesOne` up to `M₀` unconditionally yields
     `1 - ε < lowerLogDensity ReachesOne` (in particular, strictly positive lower logarithmic density).
   - Analogous finite-verification upper bounds for `DivergentOrbit` and `¬ IsBoundedOrbit`.

4. **Sharp Single-Seed Backward-Tree Equivalences (Exposing the Exact Remaining Obstruction)**:
   - **Epistemic transparency**: Tao (2019) Theorem 1.1 / 1.7 alone cannot rule out a hypothetical single
     divergent seed `m` (or nontrivial cycle seed `m`) whose backward tree `BackwardTree m` has positive
     logarithmic density, because every `n ∈ BackwardTree m` already satisfies `collatzMin n ≤ m < f n`
     for all large `n`.
   - **`hasLogDensityOne_reachesOne_iff_backwardTree_zero`** &
     **`exists_minimal_counterexample_pos_upperLogDensity_of_not_logDensityOne`**:
     Tao (2019) eliminates all infinite-union pathologies — `ReachesOne` fails to have logarithmic
     density `1` **if and only if** there exists a **single** minimal counterexample `m ≥ 1`
     (`¬ ReachesOne m`, `IsMinimalOnOrbit m`) with `0 < upperLogDensity (BackwardTree m)`.
   - Exact single-seed equivalences for `DivergentOrbit`, `¬ IsBoundedOrbit`, and
     `ReachesNontrivialCycle`, plus the clean reduction
     `hasLogDensityOne_reachesOne_of_no_nontrivial_cycles_and_unbounded_zero`.
-/

@[expose] public section

/-!
## 1. Orbit Classification Definitions and Structural Equivalences
-/

/-- `n` has a divergent Collatz orbit: `collatzIter k n → ∞` as `k → ∞`. -/
def DivergentOrbit (n : ℕ) : Prop :=
  Filter.Tendsto (fun k : ℕ => collatzIter k n) Filter.atTop Filter.atTop

/-- `n` has a divergent Syracuse orbit: `syracuseIter k n → ∞` as `k → ∞`. -/
def SyracuseDivergentOrbit (n : ℕ) : Prop :=
  Filter.Tendsto (fun k : ℕ => syracuseIter k n) Filter.atTop Filter.atTop

/-- `n` has an oscillating unbounded Collatz orbit (`limsup = ∞`, `liminf < ∞`). -/
def OscillatingUnboundedOrbit (n : ℕ) : Prop :=
  ¬ IsBoundedOrbit n ∧ ¬ DivergentOrbit n

/-- `n` eventually enters a nontrivial Collatz cycle (a periodic orbit not reaching `1`). -/
def ReachesNontrivialCycle (n : ℕ) : Prop :=
  ∃ k : ℕ, IsPeriodic (collatzIter k n) ∧ ¬ ReachesOne (collatzIter k n)

/-- `n` is the global minimum value of its own forward Collatz orbit (`collatzMin n = n`). -/
def IsMinimalOnOrbit (n : ℕ) : Prop :=
  ∀ k : ℕ, n ≤ collatzIter k n

/-- `n` is a minimal seed element of a divergent Collatz trajectory. -/
def IsDivergentMin (n : ℕ) : Prop :=
  DivergentOrbit n ∧ IsMinimalOnOrbit n

/-- Backward Collatz tree (ancestor set) rooted at `m`: all `n` whose forward orbit hits `m`. -/
def BackwardTree (m : ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, collatzIter k n = m

section OrbitClassification

theorem divergentOrbit_iff_forall_exists_ge (n : ℕ) :
    DivergentOrbit n ↔ ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → M ≤ collatzIter k n :=
  Filter.tendsto_atTop_atTop

theorem syracuseDivergentOrbit_iff_forall_exists_ge (n : ℕ) :
    SyracuseDivergentOrbit n ↔ ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → M ≤ syracuseIter k n :=
  Filter.tendsto_atTop_atTop

theorem divergentOrbit_not_bounded {n : ℕ} (hdiv : DivergentOrbit n) : ¬ IsBoundedOrbit n := by
  rintro ⟨B, hB⟩
  obtain ⟨K, hK⟩ := (divergentOrbit_iff_forall_exists_ge n).mp hdiv (B + 1)
  have h1 := hK K le_rfl
  have h2 := hB K
  omega

theorem divergentOrbit_not_reachesOne {n : ℕ} (hdiv : DivergentOrbit n) : ¬ ReachesOne n :=
  fun hr => divergentOrbit_not_bounded hdiv (isBoundedOrbit_of_reachesOne hr)

theorem reachesOne_collatzIter_iff (k n : ℕ) :
    ReachesOne (collatzIter k n) ↔ ReachesOne n := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j + k, by rwa [collatzIter_add]⟩
  · rintro ⟨j, hj⟩
    by_cases hjk : k ≤ j
    · refine ⟨j - k, ?_⟩
      rw [← collatzIter_add, Nat.sub_add_cancel hjk, hj]
    · have hkj : j ≤ k := by omega
      have hsplit : collatzIter k n = collatzIter (k - j) 1 := by
        rw [← hj, ← collatzIter_add, Nat.sub_add_cancel hkj]
      rw [hsplit]
      rcases collatzIter_one_mem (k - j) with h1 | h4 | h2
      · exact ⟨0, h1⟩
      · exact ⟨2, by rw [h4]; rfl⟩
      · exact ⟨1, by rw [h2]; rfl⟩

theorem isBoundedOrbit_collatzIter_iff (k n : ℕ) :
    IsBoundedOrbit (collatzIter k n) ↔ IsBoundedOrbit n := by
  constructor
  · rintro ⟨B, hB⟩
    have hpre : ∃ B₀ : ℕ, ∀ j ≤ k, collatzIter j n ≤ B₀ := by
      refine ⟨(Finset.range (k + 1)).sup (fun j => collatzIter j n), fun j hj => ?_⟩
      exact Finset.le_sup (f := fun j => collatzIter j n)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    rcases hpre with ⟨B₀, hB₀⟩
    refine ⟨max B₀ B, fun j => ?_⟩
    by_cases hjk : j ≤ k
    · exact le_trans (hB₀ j hjk) (le_max_left _ _)
    · have hkj : k ≤ j := by omega
      have hsplit : collatzIter j n = collatzIter (j - k) (collatzIter k n) := by
        rw [← collatzIter_add, Nat.sub_add_cancel hkj]
      rw [hsplit]
      exact le_trans (hB (j - k)) (le_max_right _ _)
  · rintro ⟨B, hB⟩
    exact ⟨B, fun j => by rw [← collatzIter_add]; exact hB (j + k)⟩

theorem divergentOrbit_collatzIter_iff (k n : ℕ) :
    DivergentOrbit (collatzIter k n) ↔ DivergentOrbit n := by
  rw [divergentOrbit_iff_forall_exists_ge, divergentOrbit_iff_forall_exists_ge]
  constructor
  · intro h M
    obtain ⟨K, hK⟩ := h M
    refine ⟨K + k, fun j hj => ?_⟩
    have hsplit : collatzIter j n = collatzIter (j - k) (collatzIter k n) := by
      rw [← collatzIter_add, Nat.sub_add_cancel (by omega)]
    rw [hsplit]
    exact hK (j - k) (by omega)
  · intro h M
    obtain ⟨K, hK⟩ := h M
    refine ⟨K, fun j hj => ?_⟩
    rw [← collatzIter_add]
    exact hK (j + k) (by omega)

theorem oscillatingUnboundedOrbit_collatzIter_iff (k n : ℕ) :
    OscillatingUnboundedOrbit (collatzIter k n) ↔ OscillatingUnboundedOrbit n := by
  unfold OscillatingUnboundedOrbit
  rw [isBoundedOrbit_collatzIter_iff, divergentOrbit_collatzIter_iff]

theorem collatzIter_pos_of_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < collatzIter k n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [collatzIter_succ']
    unfold collatzStep
    split_ifs with h
    · omega
    · omega

theorem collatzStep_le_four_mul {n : ℕ} (hn : 1 ≤ n) : collatzStep n ≤ 4 * n := by
  unfold collatzStep
  split_ifs <;> omega

theorem collatzIter_le_four_pow_mul {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    collatzIter k n ≤ 4 ^ k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [collatzIter_succ']
    have hpos : 1 ≤ collatzIter k n := collatzIter_pos_of_pos (by omega) k
    have hstep := collatzStep_le_four_mul hpos
    calc
      collatzStep (collatzIter k n) ≤ 4 * collatzIter k n := hstep
      _ ≤ 4 * (4 ^ k * n) := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (k + 1) * n := by ring

theorem reachesNontrivialCycle_iff_bounded_and_not_reachesOne {n : ℕ} :
    ReachesNontrivialCycle n ↔ IsBoundedOrbit n ∧ ¬ ReachesOne n := by
  constructor
  · rintro ⟨k, hper, hnot⟩
    have hnotn : ¬ ReachesOne n := fun hr => hnot ((reachesOne_collatzIter_iff k n).mpr hr)
    have hbddk : IsBoundedOrbit (collatzIter k n) := by
      rcases hper with ⟨p, hp, hpeq⟩
      refine ⟨(Finset.range p).sup (fun r => collatzIter r (collatzIter k n)), fun j => ?_⟩
      have hmod : collatzIter j (collatzIter k n) = collatzIter (j % p) (collatzIter k n) := by
        have hmul : ∀ q : ℕ, collatzIter (q * p) (collatzIter k n) = collatzIter k n := by
          intro q
          induction q with
          | zero => simp
          | succ q ih =>
            rw [Nat.succ_mul, collatzIter_add, hpeq, ih]
        have hdiv : j = j % p + (j / p) * p := by
          have := Nat.div_add_mod j p
          rw [mul_comm] at this
          omega
        conv_lhs => rw [hdiv, collatzIter_add, hmul (j / p)]
      rw [hmod]
      exact Finset.le_sup (f := fun r => collatzIter r (collatzIter k n))
        (Finset.mem_range.mpr (Nat.mod_lt j hp))
    exact ⟨(isBoundedOrbit_collatzIter_iff k n).mp hbddk, hnotn⟩
  · rintro ⟨hbdd, hnot⟩
    rcases isEventuallyPeriodic_of_isBoundedOrbit hbdd with ⟨k, hper⟩
    exact ⟨k, hper, fun hr => hnot ((reachesOne_collatzIter_iff k n).mp hr)⟩

theorem not_reachesOne_trichotomy (n : ℕ) :
    ¬ ReachesOne n ↔
      ReachesNontrivialCycle n ∨ DivergentOrbit n ∨ OscillatingUnboundedOrbit n := by
  rw [reachesNontrivialCycle_iff_bounded_and_not_reachesOne]
  unfold OscillatingUnboundedOrbit
  constructor
  · intro hnot
    by_cases hbdd : IsBoundedOrbit n
    · exact Or.inl ⟨hbdd, hnot⟩
    · by_cases hdiv : DivergentOrbit n
      · exact Or.inr (Or.inl hdiv)
      · exact Or.inr (Or.inr ⟨hbdd, hdiv⟩)
  · rintro (⟨_, hnot⟩ | hdiv | ⟨hbdd, _⟩)
    · exact hnot
    · exact divergentOrbit_not_reachesOne hdiv
    · exact fun hr => hbdd (isBoundedOrbit_of_reachesOne hr)

theorem isMinimalOnOrbit_collatzMin (n : ℕ) : IsMinimalOnOrbit (collatzMin n) := by
  have hne : {m : ℕ | ∃ k : ℕ, collatzIter k n = m}.Nonempty := ⟨n, 0, rfl⟩
  rcases Nat.sInf_mem hne with ⟨k₀, hk₀⟩
  intro j
  have hk₀' : collatzIter k₀ n = collatzMin n := hk₀
  have hmem : collatzIter j (collatzMin n) ∈ {m : ℕ | ∃ k : ℕ, collatzIter k n = m} :=
    ⟨j + k₀, by rw [collatzIter_add, hk₀']⟩
  exact Nat.sInf_le hmem

theorem backwardTree_collatzMin (n : ℕ) : BackwardTree (collatzMin n) n := by
  have hne : {m : ℕ | ∃ k : ℕ, collatzIter k n = m}.Nonempty := ⟨n, 0, rfl⟩
  exact Nat.sInf_mem hne

theorem collatzMin_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < collatzMin n := by
  rcases backwardTree_collatzMin n with ⟨k, hk⟩
  rw [← hk]
  exact collatzIter_pos_of_pos hn k

theorem divergentOrbit_iff_exists_divergentMin (n : ℕ) :
    DivergentOrbit n ↔ ∃ m : ℕ, IsDivergentMin m ∧ BackwardTree m n := by
  constructor
  · intro hdiv
    rcases backwardTree_collatzMin n with ⟨k, hk⟩
    refine ⟨collatzMin n, ⟨?_, isMinimalOnOrbit_collatzMin n⟩, k, hk⟩
    rw [← hk]
    exact (divergentOrbit_collatzIter_iff k n).mpr hdiv
  · rintro ⟨m, ⟨hdivm, _⟩, k, hk⟩
    rw [← hk] at hdivm
    exact (divergentOrbit_collatzIter_iff k n).mp hdivm

private theorem syracuseCollatzSteps_ge (j m : ℕ) : j ≤ syracuseCollatzSteps j m := by
  induction j generalizing m with
  | zero => exact le_rfl
  | succ j ih =>
    unfold syracuseCollatzSteps
    have h := ih (syracuseStep m)
    omega

/-- Exact equivalence between standard Collatz divergence of `n ≥ 1` and Syracuse divergence of
`stripTwos n`. -/
theorem divergentOrbit_iff_syracuseDivergentOrbit {n : ℕ} (hn : 1 ≤ n) :
    DivergentOrbit n ↔ SyracuseDivergentOrbit (stripTwos n) := by
  rw [divergentOrbit_iff_forall_exists_ge, syracuseDivergentOrbit_iff_forall_exists_ge]
  set m := stripTwos n
  have hm_odd : m % 2 = 1 := stripTwos_mod_two hn
  constructor
  · intro h M
    obtain ⟨K, hK⟩ := h M
    refine ⟨K, fun j hj => ?_⟩
    have heq : collatzIter (syracuseCollatzSteps j m + twoVal n) n = syracuseIter j m := by
      rw [collatzIter_add, collatzIter_twoVal, collatzIter_syracuseCollatzSteps hm_odd]
    rw [← heq]
    have hge : K ≤ syracuseCollatzSteps j m + twoVal n :=
      le_trans hj (le_trans (syracuseCollatzSteps_ge j m) (Nat.le_add_right _ _))
    exact hK _ hge
  · intro h M
    obtain ⟨J, hJ⟩ := h M
    set m' := syracuseIter J m
    have hm'_odd : m' % 2 = 1 := syracuseIter_mod_two hm_odd J
    have hm'_pos : 1 ≤ m' := by omega
    have hst : stripTwos m' = m' := stripTwos_odd_self hm'_odd
    have hall_syr : ∀ i : ℕ, M ≤ syracuseIter i (stripTwos m') := by
      intro i
      rw [hst, ← syracuseIter_add]
      exact hJ (i + J) (by omega)
    have hall_col : ∀ t : ℕ, M ≤ collatzIter t m' :=
      (forall_collatzIter_ge_iff_syracuseIter hm'_pos).mpr hall_syr
    set K := syracuseCollatzSteps J m + twoVal n
    have hK_eq : collatzIter K n = m' := by
      dsimp only [K, m']
      rw [collatzIter_add, collatzIter_twoVal, collatzIter_syracuseCollatzSteps hm_odd]
    refine ⟨K, fun k hk => ?_⟩
    have hsplit : collatzIter k n = collatzIter (k - K) m' := by
      rw [← hK_eq, ← collatzIter_add, Nat.sub_add_cancel hk]
    rw [hsplit]
    exact hall_col (k - K)

/-- For odd `n`, standard Collatz divergence is identical to Syracuse divergence. -/
theorem divergentOrbit_iff_syracuseDivergentOrbit_of_odd {n : ℕ} (hodd : Odd n) :
    DivergentOrbit n ↔ SyracuseDivergentOrbit n := by
  have hm : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hn : 1 ≤ n := by omega
  have hst : stripTwos n = n := stripTwos_odd_self hm
  simpa [hst] using divergentOrbit_iff_syracuseDivergentOrbit hn

end OrbitClassification

/-!
## 2. Lower Logarithmic Density, Finite-Union Bounds, and Pullback Scaling
-/

section LogDensityTools

open scoped Classical

/-- Lower logarithmic density `liminf_{N → ∞} (logWeight A N / harmonicSum N)` in `ℝ`. -/
noncomputable def lowerLogDensity (A : ℕ → Prop) : ℝ :=
  Filter.liminf (logRatio A) Filter.atTop

theorem logRatio_isBoundedUnder_ge (A : ℕ → Prop) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (logRatio A) :=
  ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (logRatio_nonneg A))⟩

theorem logRatio_isCoboundedUnder_ge (A : ℕ → Prop) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (logRatio A) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (logRatio_le_one A)

theorem logRatio_add_compl (A : ℕ → Prop) {N : ℕ} (hN : 1 ≤ N) :
    logRatio A N + logRatio (fun n => ¬ A n) N = 1 := by
  unfold logRatio
  rw [← add_div, logWeight_add_compl]
  exact div_self (ne_of_gt (harmonicSum_pos hN))

theorem le_lowerLogDensity_of_eventually {A : ℕ → Prop} {c : ℝ}
    (h : ∀ᶠ N in Filter.atTop, c ≤ logRatio A N) :
    c ≤ lowerLogDensity A := by
  unfold lowerLogDensity
  exact Filter.le_liminf_of_le (logRatio_isCoboundedUnder_ge A) h

theorem eventually_lt_logRatio_of_lt_lowerLogDensity {A : ℕ → Prop} {c : ℝ}
    (h : c < lowerLogDensity A) :
    ∀ᶠ N in Filter.atTop, c < logRatio A N :=
  Filter.eventually_lt_of_lt_liminf h (logRatio_isBoundedUnder_ge A)

/-- Exact duality between lower and upper logarithmic density:
`lowerLogDensity A = 1 - upperLogDensity (¬ A)`. -/
theorem lowerLogDensity_eq_one_sub_upperLogDensity_compl (A : ℕ → Prop) :
    lowerLogDensity A = 1 - upperLogDensity (fun n => ¬ A n) := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hlt : lowerLogDensity A - ε < lowerLogDensity A := by linarith
    have hev := eventually_lt_logRatio_of_lt_lowerLogDensity hlt
    have hev_compl : ∀ᶠ N in Filter.atTop,
        logRatio (fun n => ¬ A n) N ≤ 1 - (lowerLogDensity A - ε) := by
      filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN hN1
      have hadd := logRatio_add_compl A hN1
      linarith
    have hup := upperLogDensity_le_of_eventually (Filter.eventually_atTop.mp hev_compl)
    linarith
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hlt : upperLogDensity (fun n => ¬ A n) < upperLogDensity (fun n => ¬ A n) + ε := by
      linarith
    have hev : ∀ᶠ N in Filter.atTop,
        logRatio (fun n => ¬ A n) N < upperLogDensity (fun n => ¬ A n) + ε :=
      Filter.eventually_atTop.mpr (eventually_logRatio_lt_of_upperLogDensity_lt hlt)
    have hev_A : ∀ᶠ N in Filter.atTop,
        1 - (upperLogDensity (fun n => ¬ A n) + ε) ≤ logRatio A N := by
      filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN hN1
      have hadd := logRatio_add_compl A hN1
      linarith
    have hlo := le_lowerLogDensity_of_eventually hev_A
    linarith

theorem lowerLogDensity_nonneg (A : ℕ → Prop) : 0 ≤ lowerLogDensity A := by
  rw [lowerLogDensity_eq_one_sub_upperLogDensity_compl]
  linarith [upperLogDensity_le_one (fun n => ¬ A n)]

theorem lowerLogDensity_le_one (A : ℕ → Prop) : lowerLogDensity A ≤ 1 := by
  rw [lowerLogDensity_eq_one_sub_upperLogDensity_compl]
  linarith [upperLogDensity_nonneg (fun n => ¬ A n)]

theorem upperLogDensity_false : upperLogDensity (fun _ => False) = 0 := by
  rw [upperLogDensity_eq_zero_iff]
  exact hasLogDensityZero_of_bddAbove (M := 0) (fun _ _ h => h)

/-- Finite subadditivity of `upperLogDensity` over any `Finset`. -/
theorem upperLogDensity_exists_mem_finset_le {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop) :
    upperLogDensity (fun n => ∃ i ∈ s, P i n) ≤ ∑ i ∈ s, upperLogDensity (P i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    exact le_of_eq upperLogDensity_false
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsub : upperLogDensity (fun n => ∃ i ∈ insert a s, P i n) ≤
        upperLogDensity (fun n => P a n ∨ ∃ i ∈ s, P i n) := by
      apply upperLogDensity_mono
      rintro n _ ⟨i, hi, hPi⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Or.inl hPi
      · exact Or.inr ⟨i, his, hPi⟩
    have hor := upperLogDensity_or_le (P a) (fun n => ∃ i ∈ s, P i n)
    linarith

theorem hasLogDensityZero_or {A B : ℕ → Prop}
    (hA : HasLogDensityZero A) (hB : HasLogDensityZero B) :
    HasLogDensityZero (fun n => A n ∨ B n) := by
  rw [← upperLogDensity_eq_zero_iff] at hA hB ⊢
  apply le_antisymm _ (upperLogDensity_nonneg _)
  have hor := upperLogDensity_or_le A B
  linarith

theorem hasLogDensityZero_exists_mem_finset {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (hP : ∀ i ∈ s, HasLogDensityZero (P i)) :
    HasLogDensityZero (fun n => ∃ i ∈ s, P i n) := by
  rw [← upperLogDensity_eq_zero_iff]
  apply le_antisymm _ (upperLogDensity_nonneg _)
  have hle := upperLogDensity_exists_mem_finset_le s P
  have hsum : ∑ i ∈ s, upperLogDensity (P i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact (upperLogDensity_eq_zero_iff (P i)).mpr (hP i hi)
  linarith

private theorem logWeight_collatzStep_preimage_le (A : ℕ → Prop) (N : ℕ) :
    logWeight (fun n => A (collatzStep n)) N ≤
      (1 / 2 : ℝ) * logWeight A N + 4 * logWeight A (4 * N) := by
  unfold logWeight
  let SA := (Finset.Icc 1 N).filter (fun n => A (collatzStep n))
  let S0 := (Finset.Icc 1 N).filter (fun n => n % 2 = 0 ∧ A (collatzStep n))
  let S1 := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ A (collatzStep n))
  have hsub : SA ⊆ S0 ∪ S1 := by
    intro n hn
    simp only [SA, S0, S1, Finset.mem_filter, Finset.mem_union] at hn ⊢
    by_cases h2 : n % 2 = 0
    · exact Or.inl ⟨hn.1, h2, hn.2⟩
    · exact Or.inr ⟨hn.1, by omega, hn.2⟩
  have hSA_le : ∑ n ∈ SA, (1 : ℝ) / (n : ℝ) ≤
      ∑ n ∈ S0, (1 : ℝ) / (n : ℝ) + ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) := by
    have h1 : ∑ n ∈ SA, (1 : ℝ) / (n : ℝ) ≤ ∑ n ∈ S0 ∪ S1, (1 : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 := Finset.sum_union_inter (s₁ := S0) (s₂ := S1) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
    have h3 : 0 ≤ ∑ n ∈ S0 ∩ S1, (1 : ℝ) / (n : ℝ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  -- Even part: `n ↦ n / 2` maps `S0` injectively into `(Icc 1 N).filter A` with `1/n = (1/2) * (1/(n/2))`.
  have hS0_le : ∑ n ∈ S0, (1 : ℝ) / (n : ℝ) ≤
      (1 / 2 : ℝ) * ∑ m ∈ (Finset.Icc 1 N).filter A, (1 : ℝ) / (m : ℝ) := by
    rw [Finset.mul_sum]
    have hterm : ∑ n ∈ S0, (1 : ℝ) / (n : ℝ) =
        ∑ n ∈ S0, (1 / 2 : ℝ) * ((1 : ℝ) / ((n / 2 : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [S0, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn_eq : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by
        have hnat : n = 2 * (n / 2) := by omega
        exact_mod_cast hnat
      have hm_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
        have : 0 < n / 2 := by omega
        exact_mod_cast this
      rw [hn_eq]
      field_simp
    rw [hterm]
    have himg : S0.image (fun n => n / 2) ⊆ (Finset.Icc 1 N).filter A := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      simp only [S0, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hAn := hn.2.2
      rwa [collatzStep_even hn.2.1] at hAn
    have hinj : Set.InjOn (fun n : ℕ => n / 2) S0 := by
      intro a ha b hb hab
      simp only [S0, Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp only at hab
      omega
    have hrew := Finset.sum_image (f := fun m : ℕ => (1 / 2 : ℝ) * ((1 : ℝ) / (m : ℝ))) hinj
    rw [← hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
  -- Odd part: `n ↦ 3 * n + 1` maps `S1` injectively into `(Icc 1 (4 * N)).filter A` with `1/n ≤ 4 / (3n+1)`.
  have hS1_le : ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) ≤
      4 * ∑ m ∈ (Finset.Icc 1 (4 * N)).filter A, (1 : ℝ) / (m : ℝ) := by
    rw [Finset.mul_sum]
    have hterm : ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) ≤
        ∑ n ∈ S1, 4 * ((1 : ℝ) / ((3 * n + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1.1
      have h31_pos : (0 : ℝ) < ((3 * n + 1 : ℕ) : ℝ) := by positivity
      have h31_le : ((3 * n + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
        have hnat : 3 * n + 1 ≤ 4 * n := by omega
        exact_mod_cast hnat
      rw [mul_one_div, div_le_div_iff₀ hn_pos h31_pos]
      linarith
    have himg : S1.image (fun n => 3 * n + 1) ⊆ (Finset.Icc 1 (4 * N)).filter A := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hAn := hn.2.2
      rwa [collatzStep_odd hn.2.1] at hAn
    have hinj : Set.InjOn (fun n : ℕ => 3 * n + 1) S1 := by
      intro a _ b _ hab
      dsimp only at hab
      omega
    have hrew := Finset.sum_image (f := fun m : ℕ => (4 : ℝ) * ((1 : ℝ) / (m : ℝ))) hinj
    exact le_trans hterm (by
      rw [← hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity))
  linarith

/-- Quantitative one-step pullback bound for `upperLogDensity` under `collatzStep`. -/
theorem upperLogDensity_collatzStep_preimage_le (A : ℕ → Prop) :
    upperLogDensity (fun n => A (collatzStep n)) ≤ (9 / 2 : ℝ) * upperLogDensity A := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set u := upperLogDensity A
  have hu_nn : 0 ≤ u := upperLogDensity_nonneg A
  -- Pick `δ > 0` small enough that `(9/2) * δ + 4 * (u + δ) * δ ≤ ε`.
  set M : ℝ := 9 / 2 + 4 * (u + 1)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  set δ : ℝ := min (1 / 2) (ε / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (2 * M) := min_le_right _ _
  have hevA : ∀ᶠ N in Filter.atTop, logRatio A N < u + δ :=
    Filter.eventually_atTop.mpr
      (eventually_logRatio_lt_of_upperLogDensity_lt (A := A) (c := u + δ) (by linarith))
  have hevA4 : ∀ᶠ N in Filter.atTop, logRatio A (4 * N) < u + δ := by
    rw [Filter.eventually_atTop] at hevA ⊢
    rcases hevA with ⟨N₀, hN₀⟩
    exact ⟨N₀, fun N hN => hN₀ (4 * N) (by omega)⟩
  have hrat : ∀ᶠ N in Filter.atTop, harmonicSum (4 * N) / harmonicSum N < 1 + δ := by
    have htend := harmonicSum_mul_ratio_tendsto_one (c := 4) (by decide)
    exact htend.eventually (Iio_mem_nhds (by linarith))
  have hev_step : ∀ᶠ N in Filter.atTop,
      logRatio (fun n => A (collatzStep n)) N ≤ (9 / 2 : ℝ) * u + ε := by
    filter_upwards [hevA, hevA4, hrat, Filter.eventually_ge_atTop 1] with N hA hA4 hH hN1
    have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN1
    have hH4N_pos : 0 < harmonicSum (4 * N) := harmonicSum_pos (by omega)
    have hlw := logWeight_collatzStep_preimage_le A N
    have hdiv : logRatio (fun n => A (collatzStep n)) N ≤
        (1 / 2 : ℝ) * logRatio A N +
          4 * logRatio A (4 * N) * (harmonicSum (4 * N) / harmonicSum N) := by
      unfold logRatio
      have hrew : (4 * logWeight A (4 * N)) / harmonicSum N =
          4 * (logWeight A (4 * N) / harmonicSum (4 * N)) *
            (harmonicSum (4 * N) / harmonicSum N) := by
        field_simp [ne_of_gt hHN_pos, ne_of_gt hH4N_pos]
      calc
        logWeight (fun n => A (collatzStep n)) N / harmonicSum N
            ≤ ((1 / 2 : ℝ) * logWeight A N + 4 * logWeight A (4 * N)) / harmonicSum N :=
              div_le_div_of_nonneg_right hlw (le_of_lt hHN_pos)
        _ = (1 / 2 : ℝ) * (logWeight A N / harmonicSum N) +
              (4 * logWeight A (4 * N)) / harmonicSum N := by ring
        _ = (1 / 2 : ℝ) * (logWeight A N / harmonicSum N) +
              4 * (logWeight A (4 * N) / harmonicSum (4 * N)) *
                (harmonicSum (4 * N) / harmonicSum N) := by rw [hrew]
    have h1 : (1 / 2 : ℝ) * logRatio A N ≤ (1 / 2 : ℝ) * (u + δ) := by linarith
    have h2 : 4 * logRatio A (4 * N) * (harmonicSum (4 * N) / harmonicSum N) ≤
        4 * (u + δ) * (1 + δ) := by
      have ha4_nn : 0 ≤ logRatio A (4 * N) := logRatio_nonneg A (4 * N)
      have hh_nn : 0 ≤ harmonicSum (4 * N) / harmonicSum N :=
        div_nonneg (le_of_lt hH4N_pos) (le_of_lt hHN_pos)
      calc
        4 * logRatio A (4 * N) * (harmonicSum (4 * N) / harmonicSum N)
            ≤ 4 * (u + δ) * (harmonicSum (4 * N) / harmonicSum N) := by
              apply mul_le_mul_of_nonneg_right _ hh_nn; linarith
        _ ≤ 4 * (u + δ) * (1 + δ) := by
              apply mul_le_mul_of_nonneg_left (le_of_lt hH); linarith
    have hδ_bound : (9 / 2 : ℝ) * δ + 4 * (u + δ) * δ ≤ ε := by
      have h1_le : u + δ ≤ u + 1 := by linarith
      have hM_mul : M * δ ≤ ε / 2 := by
        calc
          M * δ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_left hδ_le_eps (le_of_lt hM_pos)
          _ = ε / 2 := by field_simp [ne_of_gt hM_pos]
      have hstep_le : (9 / 2 : ℝ) * δ + 4 * (u + δ) * δ ≤ M * δ := by
        dsimp only [M]
        nlinarith
      linarith
    linarith
  exact upperLogDensity_le_of_eventually (Filter.eventually_atTop.mp hev_step)

/-- Quantitative `K`-step pullback bound for `upperLogDensity` under `collatzIter K`. -/
theorem upperLogDensity_collatzIter_preimage_le (A : ℕ → Prop) (K : ℕ) :
    upperLogDensity (fun n => A (collatzIter K n)) ≤ (9 / 2 : ℝ) ^ K * upperLogDensity A := by
  induction K generalizing A with
  | zero =>
    have h0 : (fun n => A (collatzIter 0 n)) = A := funext fun n => congrArg A (collatzIter_zero n)
    rw [h0, pow_zero, one_mul]
  | succ K ih =>
    have hfun : (fun n => A (collatzIter (K + 1) n)) =
        (fun n => A (collatzIter K (collatzStep n))) :=
      funext fun n => congrArg A (collatzIter_succ K n)
    rw [hfun]
    have hstep := upperLogDensity_collatzStep_preimage_le (fun n => A (collatzIter K n))
    have hih := ih A
    calc
      upperLogDensity (fun n => A (collatzIter K (collatzStep n)))
          ≤ (9 / 2 : ℝ) * upperLogDensity (fun n => A (collatzIter K n)) := hstep
      _ ≤ (9 / 2 : ℝ) * ((9 / 2 : ℝ) ^ K * upperLogDensity A) := by
            apply mul_le_mul_of_nonneg_left hih (by norm_num)
      _ = (9 / 2 : ℝ) ^ (K + 1) * upperLogDensity A := by ring

end LogDensityTools

/-!
## 3. Strengthened Tao (2019) Theorems: Delayed, Consecutive-Window, and Infinitely-Often Descent
-/

section StrengthenedTao

open scoped Classical

/-- **Delayed Quantitative Tao (2019) Theorem 1.7**:
for every fixed step delay `K : ℕ` and every `N₀ ≥ N₁`, the upper logarithmic density of integers
whose Collatz orbit stays strictly above `N₀` from step `K` onward is at most
`(9 / 2)^K * C * (Real.log N₀)^(-1/5)`. -/
theorem tao_theorem_1_7_delayed :
    ∃ C : ℝ, 0 < C ∧ ∃ N₁ : ℕ, ∀ K : ℕ, ∀ N₀ : ℕ, N₁ ≤ N₀ →
      upperLogDensity (fun n => ∀ k : ℕ, K ≤ k → N₀ < collatzIter k n) ≤
        (9 / 2 : ℝ) ^ K * C * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
  rcases tao_theorem_1_7_collatz_unconditional with ⟨C, hC, N₁, h17⟩
  refine ⟨C, hC, N₁, fun K N₀ hN₀ => ?_⟩
  have hpred : (fun n => ∀ k : ℕ, K ≤ k → N₀ < collatzIter k n) =
      (fun n => ∀ j : ℕ, N₀ < collatzIter j (collatzIter K n)) := by
    funext n
    apply propext
    constructor
    · intro h j
      rw [← collatzIter_add]
      exact h (j + K) (by omega)
    · intro h k hk
      have hsplit : collatzIter k n = collatzIter (k - K) (collatzIter K n) := by
        rw [← collatzIter_add, Nat.sub_add_cancel hk]
      rw [hsplit]
      exact h (k - K)
  rw [hpred]
  have hpull := upperLogDensity_collatzIter_preimage_le (fun m => ∀ j : ℕ, N₀ < collatzIter j m) K
  have hbound := h17 N₀ hN₀
  have hpow_nn : (0 : ℝ) ≤ (9 / 2 : ℝ) ^ K := by positivity
  calc
    upperLogDensity (fun n => ∀ j : ℕ, N₀ < collatzIter j (collatzIter K n))
        ≤ (9 / 2 : ℝ) ^ K * upperLogDensity (fun m => ∀ j : ℕ, N₀ < collatzIter j m) := hpull
    _ ≤ (9 / 2 : ℝ) ^ K * (C * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left hbound hpow_nn
    _ = (9 / 2 : ℝ) ^ K * C * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by ring

private theorem tendsto_rpow_neg_one_fifth_log :
    Filter.Tendsto (fun M : ℕ => (Real.log (M : ℝ)) ^ (-(1 / 5 : ℝ))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.exp (Real.log x * (-(1 / 5 : ℝ))))
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun x : ℝ => Real.log x * (-(1 / 5 : ℝ)))
        Filter.atTop Filter.atBot :=
      Real.tendsto_log_atTop.atTop_mul_const_of_neg (by norm_num)
    exact Real.tendsto_exp_atBot.comp hmul
  have h2 : Filter.Tendsto (fun x : ℝ => x ^ (-(1 / 5 : ℝ))) Filter.atTop (nhds 0) := by
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact (Real.rpow_def_of_pos hx _).symm
  exact h2.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Fixed-Delay Tao (2019) Theorem 1.1**:
for EVERY fixed delay `K : ℕ` and EVERY diverging `f : ℕ → ℝ`, almost all integers (logarithmic
density `1`) have a Collatz iterate at step `k ≥ K` strictly below `f n`. -/
theorem tao_2019_delayed_almost_bounded (K : ℕ)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityOne (fun n => ∃ k : ℕ, K ≤ k ∧ (collatzIter k n : ℝ) < f n) := by
  rw [hasLogDensityOne_iff_compl_zero, ← upperLogDensity_eq_zero_iff]
  apply le_antisymm _ (upperLogDensity_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rcases tao_theorem_1_7_delayed with ⟨C, hC, N₁, hdel⟩
  have hCpow_pos : 0 < (9 / 2 : ℝ) ^ K * C := by positivity
  have htend : Filter.Tendsto
      (fun M : ℕ => ((9 / 2 : ℝ) ^ K * C) * (Real.log (M : ℝ)) ^ (-(1 / 5 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_rpow_neg_one_fifth_log.const_mul ((9 / 2 : ℝ) ^ K * C)
  have hev := (htend.eventually (Iio_mem_nhds hε)).and (Filter.eventually_ge_atTop N₁)
  rcases hev.exists with ⟨M, hM_eps, hM_N1⟩
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.mp hf) ((M + 1 : ℕ) : ℝ)
  have hmono : upperLogDensity (fun n => ¬ ∃ k : ℕ, K ≤ k ∧ (collatzIter k n : ℝ) < f n) ≤
      upperLogDensity (fun n => ∀ k : ℕ, K ≤ k → M < collatzIter k n) := by
    apply upperLogDensity_mono_eventually (N₀ := N₀)
    intro n hn hnot k hk
    push Not at hnot
    have hfk : f n ≤ (collatzIter k n : ℝ) := hnot k hk
    have hMf : ((M + 1 : ℕ) : ℝ) ≤ f n := hN₀ n hn
    have hle : M + 1 ≤ collatzIter k n := Nat.cast_le.mp (le_trans hMf hfk)
    omega
  have hb := hdel K M hM_N1
  linarith

/-- **Consecutive-Window Tao (2019) Theorem 1.1**:
for EVERY fixed delay `K : ℕ`, EVERY window length `r : ℕ`, and EVERY diverging `f : ℕ → ℝ`, almost
all integers (logarithmic density `1`) stay strictly below `f n` for `r + 1` consecutive steps
starting at some `k ≥ K`. -/
theorem tao_2019_consecutive_window_almost_bounded (K r : ℕ)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityOne (fun n => ∃ k : ℕ, K ≤ k ∧ ∀ j ≤ r, (collatzIter (k + j) n : ℝ) < f n) := by
  let g : ℕ → ℝ := fun n => f n / ((4 ^ r : ℕ) : ℝ)
  have h4r_pos : (0 : ℝ) < ((4 ^ r : ℕ) : ℝ) := by positivity
  have hg : Filter.Tendsto g Filter.atTop Filter.atTop := by
    have hmul := hf.atTop_mul_const (inv_pos.mpr h4r_pos)
    refine hmul.congr fun n => ?_
    dsimp only [g]
    ring
  have hdel := tao_2019_delayed_almost_bounded K g hg
  rw [hasLogDensityOne_iff_compl_zero] at hdel ⊢
  refine hasLogDensityZero_mono hdel fun n hn hnot => ?_
  intro ⟨k, hk, hlt⟩
  apply hnot
  refine ⟨k, hk, fun j hj => ?_⟩
  have hk_pos : 1 ≤ collatzIter k n := collatzIter_pos_of_pos (by omega) k
  have hstep : collatzIter (k + j) n ≤ 4 ^ j * collatzIter k n := by
    rw [Nat.add_comm, collatzIter_add]
    exact collatzIter_le_four_pow_mul hk_pos j
  have hpow : 4 ^ j ≤ 4 ^ r := Nat.pow_le_pow_right (by decide) hj
  have hle_nat : collatzIter (k + j) n ≤ 4 ^ r * collatzIter k n :=
    le_trans hstep (Nat.mul_le_mul_right _ hpow)
  have hle_real : (collatzIter (k + j) n : ℝ) ≤ ((4 ^ r : ℕ) : ℝ) * (collatzIter k n : ℝ) := by
    exact_mod_cast hle_nat
  have hmul_lt : ((4 ^ r : ℕ) : ℝ) * (collatzIter k n : ℝ) < f n := by
    have := mul_lt_mul_of_pos_left hlt h4r_pos
    dsimp only [g] at this
    rwa [mul_div_cancel₀ _ (ne_of_gt h4r_pos)] at this
  exact lt_of_le_of_lt hle_real hmul_lt

/-- **Unconditional Infinitely-Often Dichotomy (`tao_2019_divergent_or_frequently_below`)**:
for EVERY diverging function `f : ℕ → ℝ` (`Filter.Tendsto f Filter.atTop Filter.atTop`), almost all
integers (logarithmic density `1`) EITHER have a divergent orbit (`collatzIter k n → ∞`) OR drop
strictly below `f n` **infinitely often** (`∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n`)! -/
theorem tao_2019_divergent_or_frequently_below
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityOne
      (fun n => DivergentOrbit n ∨ ∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n) := by
  rw [hasLogDensityOne_iff_compl_zero, ← upperLogDensity_eq_zero_iff]
  apply le_antisymm _ (upperLogDensity_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rcases tao_theorem_1_7_collatz_unconditional with ⟨C, hC, N₁, h17⟩
  have htend : Filter.Tendsto (fun M : ℕ => C * (Real.log (M : ℝ)) ^ (-(1 / 5 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_rpow_neg_one_fifth_log.const_mul C
  have hev := (htend.eventually (Iio_mem_nhds hε)).and (Filter.eventually_ge_atTop N₁)
  rcases hev.exists with ⟨M, hM_eps, hM_N1⟩
  -- For each `m ∈ [1, M]` with `¬ DivergentOrbit m`, extract a bound `B m` visited infinitely often.
  let S := (Finset.Icc 1 M).filter (fun m => ¬ DivergentOrbit m)
  have hex_B : ∀ m : ℕ, ¬ DivergentOrbit m → ∃ B : ℕ, ∀ K : ℕ, ∃ k ≥ K, collatzIter k m < B := by
    intro m hndiv
    rw [divergentOrbit_iff_forall_exists_ge] at hndiv
    push Not at hndiv
    exact hndiv
  let Bfn : ℕ → ℕ := fun m =>
    if h : ¬ DivergentOrbit m then Classical.choose (hex_B m h) else 0
  have hBfn_spec : ∀ m : ℕ, ¬ DivergentOrbit m →
      ∀ K : ℕ, ∃ k ≥ K, collatzIter k m < Bfn m := by
    intro m hndiv
    simp only [Bfn, hndiv]
    exact Classical.choose_spec (hex_B m hndiv)
  let Bmax : ℕ := S.sup Bfn
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.mp hf) (Bmax : ℝ)
  -- Every `n ≥ max 1 N₀` that neither diverges nor visits `< f n` infinitely often must stay `> M`.
  have hmono :
      upperLogDensity
        (fun n => ¬ (DivergentOrbit n ∨ ∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n)) ≤
      upperLogDensity (fun n => ∀ k : ℕ, M < collatzIter k n) := by
    apply upperLogDensity_mono_eventually (N₀ := max 1 N₀)
    intro n hn hnot
    push Not at hnot
    rcases hnot with ⟨hndiv, hnf⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
    have hnN0 : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn
    intro k₀
    by_contra hle
    push Not at hle
    set m := collatzIter k₀ n
    have hm1 : 1 ≤ m := collatzIter_pos_of_pos (by omega) k₀
    have hm_ndiv : ¬ DivergentOrbit m := fun hdm =>
      hndiv ((divergentOrbit_collatzIter_iff k₀ n).mp hdm)
    have hm_mem : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hle⟩, hm_ndiv⟩
    have hBm_le : Bfn m ≤ Bmax := Finset.le_sup hm_mem
    rcases Filter.eventually_atTop.mp hnf with ⟨K, hK⟩
    obtain ⟨j, hjK, hjlt⟩ := hBfn_spec m hm_ndiv K
    have hge_f : f n ≤ (collatzIter (j + k₀) n : ℝ) := hK (j + k₀) (by omega)
    have hiter : collatzIter (j + k₀) n = collatzIter j m := collatzIter_add j k₀ n
    rw [hiter] at hge_f
    have hlt_Bmax : collatzIter j m < Bmax := lt_of_lt_of_le hjlt hBm_le
    have hcast : (collatzIter j m : ℝ) < (Bmax : ℝ) := by exact_mod_cast hlt_Bmax
    have hBf : (Bmax : ℝ) ≤ f n := hN₀ n hnN0
    linarith
  have hb := h17 M hM_N1
  linarith

/-- Any divergent orbit visits `< f n` only finitely often, for ANY function `f : ℕ → ℝ`. -/
theorem not_frequently_below_of_divergentOrbit {n : ℕ} (hdiv : DivergentOrbit n) (f : ℕ → ℝ) :
    ¬ ∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n := by
  rw [Filter.frequently_atTop]
  push Not
  obtain ⟨K, hK⟩ := (divergentOrbit_iff_forall_exists_ge n).mp hdiv (⌈f n⌉₊ + 1)
  refine ⟨K, fun k hk => ?_⟩
  have h1 : ⌈f n⌉₊ ≤ collatzIter k n := le_trans (Nat.le_succ _) (hK k hk)
  exact le_trans (Nat.le_ceil (f n)) (Nat.cast_le.mpr h1)

/-- **Exact Density Identity**: for EVERY diverging `f : ℕ → ℝ`, the upper logarithmic density of
`DivergentOrbit` equals the upper logarithmic density of orbits that fail to drop below `f n`
infinitely often! -/
theorem upperLogDensity_divergentOrbit_eq_not_frequently_below
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    upperLogDensity DivergentOrbit =
      upperLogDensity (fun n => ¬ ∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n) := by
  apply le_antisymm
  · exact upperLogDensity_mono fun n _ hdiv => not_frequently_below_of_divergentOrbit hdiv f
  · have hdich := tao_2019_divergent_or_frequently_below f hf
    rw [hasLogDensityOne_iff_compl_zero, ← upperLogDensity_eq_zero_iff] at hdich
    have hsub : upperLogDensity (fun n => ¬ ∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n) ≤
        upperLogDensity (fun n => DivergentOrbit n ∨
          ¬ (DivergentOrbit n ∨ ∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n)) := by
      apply upperLogDensity_mono
      intro n _ hnf
      by_cases hd : DivergentOrbit n
      · exact Or.inl hd
      · exact Or.inr (by tauto)
    have hor := upperLogDensity_or_le DivergentOrbit
      (fun n => ¬ (DivergentOrbit n ∨ ∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n))
    linarith

/-- **Exact Equivalence**: `HasLogDensityZero DivergentOrbit` holds if and only if for a diverging
`f → +∞`, almost all orbits drop below `f n` infinitely often! -/
theorem hasLogDensityZero_divergentOrbit_iff_frequently_below
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityZero DivergentOrbit ↔
      HasLogDensityOne (fun n => ∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n) := by
  rw [hasLogDensityOne_iff_compl_zero, ← upperLogDensity_eq_zero_iff,
      ← upperLogDensity_eq_zero_iff, upperLogDensity_divergentOrbit_eq_not_frequently_below f hf]

/-- **Oscillating Unbounded Orbits Must Oscillate Below Every `f → +∞`**:
the set of oscillating unbounded orbits that fail to drop strictly below `f n` infinitely often has
exact logarithmic density `0`. -/
theorem hasLogDensityZero_oscillating_not_frequently_below
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityZero (fun n => OscillatingUnboundedOrbit n ∧
      ¬ ∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n) := by
  have hdich := tao_2019_divergent_or_frequently_below f hf
  rw [hasLogDensityOne_iff_compl_zero] at hdich
  refine hasLogDensityZero_mono hdich fun n _ ⟨hosc, hnf⟩ hdisj => ?_
  rcases hdisj with hdiv | hfreq
  · exact hosc.2 hdiv
  · exact hnf hfreq

/-- **High-Minimum Nontrivial Cycles Have Logarithmic Density Zero**:
for every diverging `f : ℕ → ℝ`, the set of positive integers whose orbit enters a nontrivial cycle
whose values are all `≥ f n` has exact logarithmic density `0`. -/
theorem hasLogDensityZero_cycle_min_ge
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityZero (fun n => ReachesNontrivialCycle n ∧
      ∀ k : ℕ, IsPeriodic (collatzIter k n) → f n ≤ (collatzIter k n : ℝ)) := by
  have hdich := tao_2019_divergent_or_frequently_below f hf
  rw [hasLogDensityOne_iff_compl_zero] at hdich
  refine hasLogDensityZero_mono hdich fun n _ ⟨hcyc, hmin⟩ hdisj => ?_
  have hbdd : IsBoundedOrbit n := (reachesNontrivialCycle_iff_bounded_and_not_reachesOne.mp hcyc).1
  rcases hdisj with hdiv | hfreq
  · exact divergentOrbit_not_bounded hdiv hbdd
  · rcases hcyc with ⟨K, ⟨p, hp, hpeq⟩, _⟩
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨k, hkK, hklt⟩ := hfreq K
    have hk_per : IsPeriodic (collatzIter k n) := by
      refine ⟨p, hp, ?_⟩
      have hsplit : collatzIter k n = collatzIter (k - K) (collatzIter K n) := by
        rw [← collatzIter_add, Nat.sub_add_cancel hkK]
      rw [hsplit, ← collatzIter_add, Nat.add_comm p (k - K), collatzIter_add, hpeq]
    have hge := hmin k hk_per
    linarith

/-- **High-Minimum Divergent Orbits Have Logarithmic Density Zero**:
for every fixed delay `K` and every diverging `f : ℕ → ℝ`, divergent orbits staying `≥ f n` from
step `K` onward have logarithmic density `0`. -/
theorem hasLogDensityZero_divergentOrbit_ge_from (K : ℕ)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityZero (fun n => DivergentOrbit n ∧ ∀ k : ℕ, K ≤ k → f n ≤ (collatzIter k n : ℝ)) := by
  have hdel := tao_2019_delayed_almost_bounded K f hf
  rw [hasLogDensityOne_iff_compl_zero] at hdel
  refine hasLogDensityZero_mono hdel fun n _ ⟨_, hge⟩ ⟨k, hk, hlt⟩ => ?_
  linarith [hge k hk]

/-- **High-Minimum Syracuse Divergent Orbits Have Logarithmic Density Zero**:
for every diverging `f : ℕ → ℝ`, odd integers with a Syracuse-divergent orbit staying `≥ f n`
have logarithmic density `0`. -/
theorem hasLogDensityZero_syracuseDivergentOrbit_ge
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityZero
      (fun n => Odd n ∧ SyracuseDivergentOrbit n ∧ ∀ k : ℕ, f n ≤ (syracuseIter k n : ℝ)) := by
  have h1 := tao_2019_syracuse_almost_bounded f hf
  rw [hasLogDensityOne_iff_compl_zero] at h1
  refine hasLogDensityZero_mono h1 fun n _ ⟨hodd, _, hge⟩ h => ?_
  rcases h hodd with ⟨k, hk⟩
  linarith [hge k]

/-- Exact density-zero equivalence between odd Syracuse-divergent orbits and odd Collatz-divergent
orbits. -/
theorem hasLogDensityZero_syracuseDivergent_iff_odd_divergent :
    HasLogDensityZero (fun n => Odd n ∧ SyracuseDivergentOrbit n) ↔
      HasLogDensityZero (fun n => Odd n ∧ DivergentOrbit n) := by
  have heq : (fun n => Odd n ∧ SyracuseDivergentOrbit n) =
      (fun n => Odd n ∧ DivergentOrbit n) := by
    funext n
    apply propext
    exact ⟨fun ⟨ho, hs⟩ => ⟨ho, (divergentOrbit_iff_syracuseDivergentOrbit_of_odd ho).mpr hs⟩,
           fun ⟨ho, hd⟩ => ⟨ho, (divergentOrbit_iff_syracuseDivergentOrbit_of_odd ho).mp hd⟩⟩
  rw [heq]

/-- **Minimal Divergent Seeds Have Natural Density Zero** (via Terras 1976). -/
theorem hasNatDensityZero_isDivergentMin : HasNatDensityZero IsDivergentMin := by
  unfold HasNatDensityZero
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp terras_noFiniteDrop_density_tendsto_zero ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hsub : (Finset.Icc 1 N).filter IsDivergentMin ⊆ (Finset.Icc 1 N).filter NoFiniteDrop := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨hn.1, ?_, fun t _ => hn.2.2 t⟩
    by_contra hle
    have hn1 : n = 1 := by omega
    subst hn1
    exact divergentOrbit_not_reachesOne hn.2.1 ⟨0, rfl⟩
  have hle :
      (((Finset.Icc 1 N).filter IsDivergentMin).card : ℝ) / (N : ℝ) ≤
        (((Finset.Icc 1 N).filter NoFiniteDrop).card : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)
  have hter := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hter
  exact lt_of_le_of_lt hle hter

/-- **Minimal Divergent Seeds Have Logarithmic Density Zero**. -/
theorem hasLogDensityZero_isDivergentMin : HasLogDensityZero IsDivergentMin :=
  hasLogDensityZero_of_hasNatDensityZero hasNatDensityZero_isDivergentMin

end StrengthenedTao

/-!
## 4. Exact Finite-Verification Bridge to Positive Lower Logarithmic Density
-/

section FiniteVerificationBridge

open scoped Classical

/-- **Finite-Verification Bridge for `ReachesOne`**:
there exist universal constants `C > 0` and `N₁ : ℕ` such that for ANY `M ≥ N₁`, if every positive
integer `1 ≤ n ≤ M` reaches `1`, then `upperLogDensity (¬ ReachesOne) ≤ C * (Real.log M)^(-1/5)`. -/
theorem upperLogDensity_not_reachesOne_le_of_le_reachesOne :
    ∃ C : ℝ, 0 < C ∧ ∃ N₁ : ℕ, ∀ M : ℕ, N₁ ≤ M →
      (∀ n : ℕ, 0 < n → n ≤ M → ReachesOne n) →
      upperLogDensity (fun n => ¬ ReachesOne n) ≤ C * (Real.log (M : ℝ)) ^ (-(1 / 5 : ℝ)) := by
  rcases tao_theorem_1_7_collatz_unconditional with ⟨C, hC, N₁, h17⟩
  refine ⟨C, hC, N₁, fun M hM hver => ?_⟩
  have hmono : upperLogDensity (fun n => ¬ ReachesOne n) ≤
      upperLogDensity (fun n => ∀ k : ℕ, M < collatzIter k n) := by
    apply upperLogDensity_mono
    intro n hn1 hnot k
    by_contra hle
    push Not at hle
    have hpos : 0 < collatzIter k n := collatzIter_pos_of_pos (by omega) k
    have hrk : ReachesOne (collatzIter k n) := hver (collatzIter k n) hpos hle
    exact hnot ((reachesOne_collatzIter_iff k n).mp hrk)
  exact le_trans hmono (h17 M hM)

/-- **Finite-Verification Bridge for Positive Lower Logarithmic Density of `ReachesOne`**:
for EVERY `ε > 0`, there exists a single finite threshold `M₀ : ℕ` such that verifying `ReachesOne`
on `[1, M₀]` unconditionally implies `1 - ε < lowerLogDensity ReachesOne` (taking `ε = 1/2` gives
strictly positive lower logarithmic density `> 1/2`). -/
theorem exists_threshold_lowerLogDensity_reachesOne_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, (∀ n : ℕ, 0 < n → n ≤ M₀ → ReachesOne n) →
      1 - ε < lowerLogDensity ReachesOne := by
  rcases upperLogDensity_not_reachesOne_le_of_le_reachesOne with ⟨C, hC, N₁, hbridge⟩
  have htend : Filter.Tendsto (fun M : ℕ => C * (Real.log (M : ℝ)) ^ (-(1 / 5 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_rpow_neg_one_fifth_log.const_mul C
  have hev := (htend.eventually (Iio_mem_nhds hε)).and (Filter.eventually_ge_atTop N₁)
  rcases hev.exists with ⟨M₀, hM₀_eps, hM₀_N1⟩
  refine ⟨M₀, fun hver => ?_⟩
  rw [lowerLogDensity_eq_one_sub_upperLogDensity_compl]
  have hup := hbridge M₀ hM₀_N1 hver
  linarith

/-- **Finite-Verification Bridge for `DivergentOrbit`**:
if no `1 ≤ n ≤ M` (`M ≥ N₁`) has a divergent orbit, then
`upperLogDensity DivergentOrbit ≤ C * (Real.log M)^(-1/5)`. -/
theorem upperLogDensity_divergentOrbit_le_of_le_not_divergent :
    ∃ C : ℝ, 0 < C ∧ ∃ N₁ : ℕ, ∀ M : ℕ, N₁ ≤ M →
      (∀ n : ℕ, 0 < n → n ≤ M → ¬ DivergentOrbit n) →
      upperLogDensity DivergentOrbit ≤ C * (Real.log (M : ℝ)) ^ (-(1 / 5 : ℝ)) := by
  rcases tao_theorem_1_7_collatz_unconditional with ⟨C, hC, N₁, h17⟩
  refine ⟨C, hC, N₁, fun M hM hver => ?_⟩
  have hmono : upperLogDensity DivergentOrbit ≤
      upperLogDensity (fun n => ∀ k : ℕ, M < collatzIter k n) := by
    apply upperLogDensity_mono
    intro n hn1 hdiv k
    by_contra hle
    push Not at hle
    have hpos : 0 < collatzIter k n := collatzIter_pos_of_pos (by omega) k
    have hdivk : DivergentOrbit (collatzIter k n) := (divergentOrbit_collatzIter_iff k n).mpr hdiv
    exact hver (collatzIter k n) hpos hle hdivk
  exact le_trans hmono (h17 M hM)

/-- **Finite-Verification Bridge for Unbounded Orbits**:
if every `1 ≤ n ≤ M` (`M ≥ N₁`) has a bounded orbit, then
`upperLogDensity (¬ IsBoundedOrbit) ≤ C * (Real.log M)^(-1/5)`. -/
theorem upperLogDensity_unbounded_le_of_le_bounded :
    ∃ C : ℝ, 0 < C ∧ ∃ N₁ : ℕ, ∀ M : ℕ, N₁ ≤ M →
      (∀ n : ℕ, 0 < n → n ≤ M → IsBoundedOrbit n) →
      upperLogDensity (fun n => ¬ IsBoundedOrbit n) ≤ C * (Real.log (M : ℝ)) ^ (-(1 / 5 : ℝ)) := by
  rcases tao_theorem_1_7_collatz_unconditional with ⟨C, hC, N₁, h17⟩
  refine ⟨C, hC, N₁, fun M hM hver => ?_⟩
  have hmono : upperLogDensity (fun n => ¬ IsBoundedOrbit n) ≤
      upperLogDensity (fun n => ∀ k : ℕ, M < collatzIter k n) := by
    apply upperLogDensity_mono
    intro n hn1 hunb k
    by_contra hle
    push Not at hle
    have hpos : 0 < collatzIter k n := collatzIter_pos_of_pos (by omega) k
    have hbk : IsBoundedOrbit (collatzIter k n) := hver (collatzIter k n) hpos hle
    exact hunb ((isBoundedOrbit_collatzIter_iff k n).mp hbk)
  exact le_trans hmono (h17 M hM)

end FiniteVerificationBridge

/-!
## 5. Sharp Tao (2019) Single-Seed Backward-Tree Reductions
-/

section SingleSeedReductions

open scoped Classical

/-- Generic master single-seed reduction from Tao (2019) Theorem 1.7:
for ANY forward/backward orbit-invariant predicate `P : ℕ → Prop`, `HasLogDensityZero P` holds if
and only if every minimal seed `m ≥ 1` in `P` (`P m ∧ IsMinimalOnOrbit m`) has a backward tree of
logarithmic density `0`! -/
theorem hasLogDensityZero_of_invariant_iff_backwardTree_zero (P : ℕ → Prop)
    (hinv : ∀ k n : ℕ, P (collatzIter k n) ↔ P n) :
    HasLogDensityZero P ↔
      ∀ m : ℕ, 1 ≤ m → P m → IsMinimalOnOrbit m → HasLogDensityZero (BackwardTree m) := by
  constructor
  · intro hP m _ hPm _
    refine hasLogDensityZero_mono hP fun n _ ⟨k, hk⟩ => ?_
    rw [← hk] at hPm
    exact (hinv k n).mp hPm
  · intro hseeds
    rw [← upperLogDensity_eq_zero_iff]
    apply le_antisymm _ (upperLogDensity_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    rcases tao_theorem_1_7_collatz_unconditional with ⟨C, hC, N₁, h17⟩
    have htend : Filter.Tendsto (fun M : ℕ => C * (Real.log (M : ℝ)) ^ (-(1 / 5 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_rpow_neg_one_fifth_log.const_mul C
    have hev := (htend.eventually (Iio_mem_nhds hε)).and (Filter.eventually_ge_atTop N₁)
    rcases hev.exists with ⟨M, hM_eps, hM_N1⟩
    let S := (Finset.Icc 1 M).filter (fun m => P m ∧ IsMinimalOnOrbit m)
    have hS_zero : HasLogDensityZero (fun n => ∃ m ∈ S, BackwardTree m n) := by
      apply hasLogDensityZero_exists_mem_finset
      intro m hm
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
      exact hseeds m hm.1.1 hm.2.1 hm.2.2
    have hS_up : upperLogDensity (fun n => ∃ m ∈ S, BackwardTree m n) = 0 :=
      (upperLogDensity_eq_zero_iff _).mpr hS_zero
    have hcov : upperLogDensity P ≤
        upperLogDensity (fun n => (∀ k : ℕ, M < collatzIter k n) ∨
          ∃ m ∈ S, BackwardTree m n) := by
      apply upperLogDensity_mono
      intro n hn1 hPn
      by_cases hhigh : ∀ k : ℕ, M < collatzIter k n
      · exact Or.inl hhigh
      · right
        push Not at hhigh
        rcases hhigh with ⟨k₀, hk₀⟩
        set m := collatzMin n
        have hm_le : m ≤ M := le_trans (Nat.sInf_le ⟨k₀, rfl⟩) hk₀
        have hm1 : 1 ≤ m := collatzMin_pos_of_pos (by omega)
        have htree : BackwardTree m n := backwardTree_collatzMin n
        rcases htree with ⟨km, hkm⟩
        have hPm : P m := by
          rw [← hkm]
          exact (hinv km n).mpr hPn
        have hmin : IsMinimalOnOrbit m := isMinimalOnOrbit_collatzMin n
        have hm_mem : m ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hPm, hmin⟩
        exact ⟨m, hm_mem, km, hkm⟩
    have hor := upperLogDensity_or_le (fun n => ∀ k : ℕ, M < collatzIter k n)
      (fun n => ∃ m ∈ S, BackwardTree m n)
    have hb := h17 M hM_N1
    linarith

/-- **Sharp Tao (2019) Reduction for `HasLogDensityOne ReachesOne`**:
`ReachesOne` has logarithmic density `1` **if and only if** every minimal counterexample seed
`m ≥ 1` (`¬ ReachesOne m`, `IsMinimalOnOrbit m`) has a backward tree of logarithmic density `0`. -/
theorem hasLogDensityOne_reachesOne_iff_backwardTree_zero :
    HasLogDensityOne ReachesOne ↔
      ∀ m : ℕ, 1 ≤ m → ¬ ReachesOne m → IsMinimalOnOrbit m →
        HasLogDensityZero (BackwardTree m) := by
  rw [hasLogDensityOne_iff_compl_zero]
  exact hasLogDensityZero_of_invariant_iff_backwardTree_zero (fun n => ¬ ReachesOne n)
    (fun k n => not_congr (reachesOne_collatzIter_iff k n))

/-- **Single-Counterexample Contrapositive**:
if `ReachesOne` fails to have logarithmic density `1`, then there MUST exist a **single** minimal
counterexample `m ≥ 1` (`¬ ReachesOne m`, `∀ k, m ≤ collatzIter k m`) whose backward Collatz tree
has strictly positive upper logarithmic density `0 < upperLogDensity (BackwardTree m)`. -/
theorem exists_minimal_counterexample_pos_upperLogDensity_of_not_logDensityOne
    (hfail : ¬ HasLogDensityOne ReachesOne) :
    ∃ m : ℕ, 1 ≤ m ∧ ¬ ReachesOne m ∧ IsMinimalOnOrbit m ∧
      0 < upperLogDensity (BackwardTree m) := by
  rw [hasLogDensityOne_reachesOne_iff_backwardTree_zero] at hfail
  push Not at hfail
  rcases hfail with ⟨m, hm1, hnot, hmin, hnz⟩
  refine ⟨m, hm1, hnot, hmin, ?_⟩
  have hne : upperLogDensity (BackwardTree m) ≠ 0 :=
    fun hz => hnz ((upperLogDensity_eq_zero_iff _).mp hz)
  exact lt_of_le_of_ne (upperLogDensity_nonneg _) hne.symm

/-- **Sharp Tao (2019) Reduction for `HasLogDensityZero DivergentOrbit`**:
`DivergentOrbit` has logarithmic density `0` **if and only if** every minimal divergent seed
`m ≥ 1` (`IsDivergentMin m`) has a backward tree of logarithmic density `0`. -/
theorem hasLogDensityZero_divergentOrbit_iff_backwardTree_zero :
    HasLogDensityZero DivergentOrbit ↔
      ∀ m : ℕ, 1 ≤ m → IsDivergentMin m → HasLogDensityZero (BackwardTree m) := by
  have h := hasLogDensityZero_of_invariant_iff_backwardTree_zero DivergentOrbit
    divergentOrbit_collatzIter_iff
  rw [h]
  constructor
  · intro H m hm1 ⟨hdiv, hmin⟩
    exact H m hm1 hdiv hmin
  · intro H m hm1 hdiv hmin
    exact H m hm1 ⟨hdiv, hmin⟩

/-- **Single-Seed Contrapositive for `DivergentOrbit`**:
if `DivergentOrbit` does NOT have logarithmic density `0`, then there exists a single minimal
divergent seed `m ≥ 1` (`IsDivergentMin m`) whose backward tree has strictly positive upper
logarithmic density. -/
theorem exists_divergentMin_pos_upperLogDensity_of_not_logDensityZero
    (hfail : ¬ HasLogDensityZero DivergentOrbit) :
    ∃ m : ℕ, 1 ≤ m ∧ IsDivergentMin m ∧ 0 < upperLogDensity (BackwardTree m) := by
  rw [hasLogDensityZero_divergentOrbit_iff_backwardTree_zero] at hfail
  push Not at hfail
  rcases hfail with ⟨m, hm1, hmin, hnz⟩
  refine ⟨m, hm1, hmin, ?_⟩
  have hne : upperLogDensity (BackwardTree m) ≠ 0 :=
    fun hz => hnz ((upperLogDensity_eq_zero_iff _).mp hz)
  exact lt_of_le_of_ne (upperLogDensity_nonneg _) hne.symm

/-- **Sharp Tao (2019) Reduction for Unbounded Orbits**:
`¬ IsBoundedOrbit` has logarithmic density `0` **if and only if** every minimal unbounded seed
`m ≥ 1` has a backward tree of logarithmic density `0`. -/
theorem hasLogDensityZero_unbounded_iff_backwardTree_zero :
    HasLogDensityZero (fun n => ¬ IsBoundedOrbit n) ↔
      ∀ m : ℕ, 1 ≤ m → ¬ IsBoundedOrbit m → IsMinimalOnOrbit m →
        HasLogDensityZero (BackwardTree m) :=
  hasLogDensityZero_of_invariant_iff_backwardTree_zero (fun n => ¬ IsBoundedOrbit n)
    (fun k n => not_congr (isBoundedOrbit_collatzIter_iff k n))

/-- **Sharp Tao (2019) Reduction for Nontrivial Cycles**:
`ReachesNontrivialCycle` has logarithmic density `0` **if and only if** every minimal element
`m ≥ 1` of a nontrivial Collatz cycle has a backward tree of logarithmic density `0`. -/
theorem hasLogDensityZero_reachesNontrivialCycle_iff_backwardTree_zero :
    HasLogDensityZero ReachesNontrivialCycle ↔
      ∀ m : ℕ, 1 ≤ m → IsPeriodic m → ¬ ReachesOne m → IsMinimalOnOrbit m →
        HasLogDensityZero (BackwardTree m) := by
  have hinv : ∀ k n : ℕ, ReachesNontrivialCycle (collatzIter k n) ↔ ReachesNontrivialCycle n := by
    intro k n
    rw [reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
        reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
        isBoundedOrbit_collatzIter_iff, reachesOne_collatzIter_iff]
  rw [hasLogDensityZero_of_invariant_iff_backwardTree_zero ReachesNontrivialCycle hinv]
  constructor
  · intro H m hm1 hper hnot hmin
    exact H m hm1 ⟨0, hper, hnot⟩ hmin
  · intro H m hm1 hcyc hmin
    rcases hcyc with ⟨k, hper, hnot⟩
    -- Since `collatzIter k m` is periodic and `m` is minimal on its orbit, check `m` itself:
    -- wait: `m` could be pre-periodic below a cycle; its backward tree is contained in the
    -- backward tree of the minimum element `m₀` of the periodic cycle reached from `m`!
    set y := collatzIter k m
    have hy_per : IsPeriodic y := hper
    have hy_not : ¬ ReachesOne y := hnot
    -- Let `m₀ = collatzMin y`. Since `y` is periodic, `m₀` is ALSO periodic and minimal on its orbit!
    set m₀ := collatzMin y
    rcases backwardTree_collatzMin y with ⟨j, hj⟩
    have hm₀_pos : 1 ≤ m₀ := collatzMin_pos_of_pos (collatzIter_pos_of_pos (by omega) k)
    have hm₀_not : ¬ ReachesOne m₀ := fun hr =>
      hy_not ((reachesOne_collatzIter_iff j y).mp (hj.symm ▸ hr))
    have hm₀_min : IsMinimalOnOrbit m₀ := isMinimalOnOrbit_collatzMin y
    have hm₀_per : IsPeriodic m₀ := by
      rcases hy_per with ⟨p, hp, hpeq⟩
      refine ⟨p, hp, ?_⟩
      have hj' : collatzIter j y = m₀ := hj
      rw [← hj', ← collatzIter_add, Nat.add_comm p j, collatzIter_add, hpeq]
    have hzero_m₀ := H m₀ hm₀_pos hm₀_per hm₀_not hm₀_min
    refine hasLogDensityZero_mono hzero_m₀ fun n _ ⟨t, ht⟩ => ?_
    exact ⟨j + k + t, by rw [collatzIter_add, ht, collatzIter_add]; exact hj⟩

/-- **Exact Trichotomy Decomposition for `HasLogDensityOne ReachesOne`**:
`ReachesOne` has logarithmic density `1` iff nontrivial cycles, divergent orbits, and oscillating
unbounded orbits all have logarithmic density `0`. -/
theorem hasLogDensityOne_reachesOne_iff_trichotomy_zero :
    HasLogDensityOne ReachesOne ↔
      HasLogDensityZero ReachesNontrivialCycle ∧
      HasLogDensityZero DivergentOrbit ∧
      HasLogDensityZero OscillatingUnboundedOrbit := by
  rw [hasLogDensityOne_iff_compl_zero]
  constructor
  · intro h0
    refine ⟨?_, ?_, ?_⟩
    · exact hasLogDensityZero_mono h0 fun n _ h => (not_reachesOne_trichotomy n).mpr (Or.inl h)
    · exact hasLogDensityZero_mono h0 fun n _ h =>
        (not_reachesOne_trichotomy n).mpr (Or.inr (Or.inl h))
    · exact hasLogDensityZero_mono h0 fun n _ h =>
        (not_reachesOne_trichotomy n).mpr (Or.inr (Or.inr h))
  · rintro ⟨hcyc, hdiv, hosc⟩
    have hunion := hasLogDensityZero_or hcyc (hasLogDensityZero_or hdiv hosc)
    exact hasLogDensityZero_mono hunion fun n _ hnot => (not_reachesOne_trichotomy n).mp hnot

/-- **Clean Reduction of `HasLogDensityOne ReachesOne`**:
ruling out nontrivial cycles together with logarithmic density `0` of divergent and oscillating
unbounded orbits implies `HasLogDensityOne ReachesOne`. -/
theorem hasLogDensityOne_reachesOne_of_no_nontrivial_cycles_and_unbounded_zero
    (hcyc : ∀ n : ℕ, 0 < n → IsPeriodic n → ReachesOne n)
    (hdiv : HasLogDensityZero DivergentOrbit)
    (hosc : HasLogDensityZero OscillatingUnboundedOrbit) :
    HasLogDensityOne ReachesOne := by
  rw [hasLogDensityOne_reachesOne_iff_trichotomy_zero]
  refine ⟨?_, hdiv, hosc⟩
  apply hasLogDensityZero_of_bddAbove (M := 0)
  intro n hn ⟨k, hper, hnot⟩
  exact hnot (hcyc (collatzIter k n) (collatzIter_pos_of_pos hn k) hper)

end SingleSeedReductions

end
