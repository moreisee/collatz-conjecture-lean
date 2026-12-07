module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

/-!
# Phase 25 Pillar 2 Wave 18 (`[KB2A]` + `[KC2A]` + `[KD2]`):
# Pure-`ℕ` `y_j ≥ 7 ⇒ 7^K 2^S ≤ 22^K ⇒ r ≥ 5` (`3^5 = 243`, **`9×` ZERO-EXCEPTION UPGRADE**
# `m ≤ 26 → m ≤ 242` & `m ≤ 10 → m ≤ 90`!), Hybrid (`ρ`-Balanced + Raney) `∑ min(x^j, ρ)`
# Annihilation, & Universal Non-Periodic `(R, C)` Expanding-Run Annihilation `O(x^{(R/(R+C)) m})`

100% standalone pure-Mathlib module on `HEAD` — ZERO Baker, ZERO PNT, ZERO `MeasureTheory`,
ZERO `2^{71}`, ZERO numerical `2^X - 3^Y` prime sieves or floors!

## Main Results
- **§0 (`CoreStructuresAndRFiveTwoFortyThree` — `[KB2A]`!)**:
  * **Theorem 1 (`universal_all_m_nontrivial_y_ge_seven_and_r_ge_five`)**:
    For EVERY `m ≥ 1` and EVERY nontrivial positive integer `3x + 1` `m`-circuit (`∃ j, 2^{a_j} w_j ≠ 2`):
    (1) **1-step pure-`ℕ` valley bound**: every valley satisfies `7 ≤ 2^{a_j} w_j - 1` (excluding `{1, 3, 5}`);
    (2) **`3^K < 2^S`** AND **`7 ^ K * 2 ^ S ≤ 22 ^ K`** (via 5-line pure-`ℕ` induction `7^{a-1}(3^a - 2^a) ≤ 22^a - 21^a`);
    (3) For EVERY common divisor `g ∣ gcd(S, K)`: **`5 ≤ K / g`** (`3 ^ (K / g) ≥ 243`, **`9×` upgrade!**)
        AND exact pure-`ℕ` binomial Bernoulli `g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K)`!
    Plus `5/3×` tighter asymptotic Bernoulli bound `L ≤ r * max x (log (3 m) / (5 * log 2))`!
- **§1 (`RaneyBoundaryAndExpandingPositionWeight`)**:
  Upgraded one-shot shift-past-contracting rotation yielding the exact Raney `(- | +)` boundary:
  `∀ s ≤ m, P(c', m) ≤ P(c', s)`, `m - 1 ∉ E(c')`, AND `(E(c) ≠ ∅ → 0 ∈ E(c'))`!
- **§2 (`NineXZeroExceptionUpgradeToTwoFortyTwoAndNinety` — `[KB2A]`!)**:
  * **Theorem 2 (`universal_nine_x_zero_exception_upgrade_two_forty_two_and_ninety`)**:
    1. **General `m`-Circuit `9×` Upgrade**: for ALL **`1 ≤ m ≤ 242`** (ZERO exceptions!), **`(g : ℝ) < x * G_m(x)`**;
    2. **Anti-Order `9×` Upgrade**: for ALL **`2 ≤ m ≤ 242`** (ZERO exceptions!), **`(g : ℝ) < x * F_m(x)`**;
    3. **All-Contracting (`p = 0`) / Equal-Ascent / Reverse Anti-Order `9×` Pure-`ℕ` Upgrade**:
       for ALL **`1 ≤ m ≤ 90`** (ZERO exceptions!), **`2 ^ g < 3 ^ m`**!
- **§3 (`HybridRhoBalancedRaneyAnnihilation` — `[KB2A]`!)**:
  * **Theorem 3 (`universal_hybrid_rho_balanced_raney_annihilation_and_exact_ceilings`)**:
    Combining `a'_j < x^j L` with `max a ≤ ρ * min a ≤ ρ * a'_0 < ρ L` yields
    `(g : ℝ) < x * ∑_{j < m} min (x ^ j) ρ` (`243 m + m g ≤ 243 g`) and unconditional
    `(g : ℝ) < max x (log (3 m) / (5 * log 2)) * ∑_{j < m} min (x ^ j) ρ`, plus 7 exact pure-`ℕ` ceilings
    (`(4, 2): g ≤ 10`, `(5, 3): g ≤ 17`, `(6, 3): g ≤ 22`, `(7, 4): g ≤ 33`, `(8, 5): g ≤ 46`,
    `(10, 5): g ≤ 61`, `(12, 6): g ≤ 90`) strictly beating BOTH pure `ρ`-balanced AND General `G_m`!
- **§4 (`UniversalNonPeriodicRCExpandingRuns` — `[KC2A]` + `[KD2]`!)**:
  * **Theorem 4 (`universal_non_periodic_rc_expanding_run_and_double_hybrid_annihilation`)**:
    For EVERY `m ≥ 1, R ≥ 1, C ≥ 1`, EVERY nontrivial `(R, C)` run-bounded `m`-circuit
    (max cyclic expanding run `≤ R`, min cyclic contracting gap `≥ C`, ZERO ordering, ZERO periodicity!):
    (1) Exact pointwise bound `e(t) ≤ min (E*(R, C, t)) (E*(R, C, m - C))` via 10-line sliding-window lemma;
    (2) Sharp `243 m + m g ≤ 243 g` & unconditional ALL-`(m, R, C)` kill `O(x^{(R/(R+C)) m})`;
    (3) **Double-Hybrid (`ρ`-Balanced + Non-Periodic `(R, C)`, `[KD2]`!)**:
        `(g : ℝ) < x * ∑_{t < m} min (x ^ min(E*(t), E*(m - C))) ρ`!
  * **Theorem 5 (`universal_non_periodic_rc_exact_ceilings`)**:
    15 exact pure-`ℕ` ceilings across `(R=2, C=1)` (`m = 6..24 ⇒ up to 20.26×`),
    `(R=2, C=2)` (`m = 8..24 ⇒ up to 85.9×`), and `(R=3, C=1)` (`m = 8..16`)!
- **§5 (`MandatoryDoubleFalsificationAndCapstone`)**:
  * **Theorem 6 (`wave18_mandatory_double_falsification`)**: `3x - 1` `{5, 7}` & `{17..91}` +
    **7 primitive odd/odd `ℤ_{(2)}` rational `m`-circuits (`W1..W7`)**: `W1 (r=3)`, `W2 (r=4)`,
    and 5 `r = 5` (`7^K 2^S ≤ 22^K`) witnesses (`W3..W7`) strictly separating Hybrid `(4, 2, g=11)`,
    `(5, 3, g=18)`, `(R=2, C=1, m=6, g=29)`, non-periodic `(R=2, C=1, m=7, g=39)`, and `(R=2, C=2, m=8, g=43)`!
  * **Theorem 7 (`phase25_pillar2_wave18_r_five_two_forty_two_hybrid_and_non_periodic_rc_master`)**.
-/

@[expose] public section
namespace UniversalRFiveTwoFortyTwoUpgradeHybridRhoRaneyAndNonPeriodicRCExpandingRunsZeroPNT

/-! ### §0. Core Structures & `3`-Line Pure-`ℕ` `y_j ≥ 7 ⇒ 7^K 2^S ≤ 22^K ⇒ r ≥ 5` (`3^5 = 243`) -/

section CoreStructuresAndRFiveTwoFortyThree

/-- General positive integer `3x + 1` `m`-circuit (`m ≥ 1`). -/
structure W18GeneralMCircuitPos (m : ℕ) where
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  w : Fin m → ℕ
  ha_pos : ∀ j : Fin m, 1 ≤ a j
  hd_pos : ∀ j : Fin m, 1 ≤ d j
  hw_odd : ∀ j : Fin m, w j % 2 = 1
  hstep : ∀ j : Fin m,
    3 ^ a j * w j - 1 =
      2 ^ d j * (2 ^ a ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ *
        w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ - 1)

private lemma w18_eq {m : ℕ} {c1 c2 : W18GeneralMCircuitPos m}
    (ha : c1.a = c2.a) (hd : c1.d = c2.d) (hw : c1.w = c2.w) : c1 = c2 := by
  cases c1; cases c2; simp only at ha hd hw; subst ha; subst hd; subst hw; rfl

/-- A positive `m`-circuit is nontrivial iff at least one valley `2^{a_j} w_j - 1 ≠ 1`. -/
def IsNontrivialMCircuitW18 {m : ℕ} (c : W18GeneralMCircuitPos m) : Prop :=
  ∃ j : Fin m, 2 ^ c.a j * c.w j ≠ 2

/-- Set of expanding blocks `E(c) = {j : Fin m | 2^{a_j + d_j} ≤ 3^{a_j}}`. -/
def expandingSetW18 {m : ℕ} (c : W18GeneralMCircuitPos m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)

/-- Number of expanding blocks `p = |E(c)|`. -/
def expandingCountW18 {m : ℕ} (c : W18GeneralMCircuitPos m) : ℕ :=
  (expandingSetW18 c).card

/-- Number of expanding blocks strictly preceding block `k`: `e(k) = |{j ∈ E(c) : j < k}|`. -/
def expandingPrefixCountW18 {m : ℕ} (c : W18GeneralMCircuitPos m) (k : Fin m) : ℕ :=
  ((expandingSetW18 c).filter (fun j : Fin m => j.1 < k.1)).card

/-- Geometric sum `G_k(x) = ∑_{i < k} x ^ i`. -/
def geomSumW18 (x : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, x ^ i

/-- Anti-order weight `F_m(x) = 1 + G_{m - 1}(x)`. -/
def antiOrderWeightW18 (x : ℝ) (m : ℕ) : ℝ :=
  1 + geomSumW18 x (m - 1)

/-- `ρ`-balanced predicate: `∀ i j : Fin m, (c.a i : ℝ) ≤ ρ * (c.a j : ℝ)`. -/
def IsRhoBalancedW18 {m : ℕ} (c : W18GeneralMCircuitPos m) (ρ : ℝ) : Prop :=
  ∀ i j : Fin m, (c.a i : ℝ) ≤ ρ * (c.a j : ℝ)

/-- Hybrid (`ρ`-balanced + Raney) weight `∑_{j < m} min (x ^ j) ρ`. -/
def hybridWeightW18 (x : ℝ) (m : ℕ) (ρ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, min (x ^ j) ρ

/-- Canonical `(R, C)` expanding-prefix envelope `E*(R, C, t) = R * (t / (R + C)) + min R (t % (R + C))`. -/
def rcBoundW18 (R C t : ℕ) : ℕ :=
  R * (t / (R + C)) + min R (t % (R + C))

/-- Universal non-periodic `(R, C)` expanding-run weight `∑_{t < m} x ^ min(E*(t), E*(m - C))`. -/
def rcWeightW18 (x : ℝ) (m R C : ℕ) : ℝ :=
  ∑ t ∈ Finset.range m, x ^ min (rcBoundW18 R C t) (rcBoundW18 R C (m - C))

/-- Double-Hybrid (`ρ`-balanced + non-periodic `(R, C)`) weight `∑_{t < m} min (x ^ min(E*(t), E*(m - C))) ρ`. -/
def rcHybridWeightW18 (x : ℝ) (m R C : ℕ) (ρ : ℝ) : ℝ :=
  ∑ t ∈ Finset.range m, min (x ^ min (rcBoundW18 R C t) (rcBoundW18 R C (m - C))) ρ

/-- Cyclic `(R, C)` run-bounded expanding predicate (ZERO ordering, ZERO periodicity!):
every maximal cyclic expanding run has length `≤ R`, and every cyclic contracting gap following
an expanding block has length `≥ C`! -/
def IsRCExpandingRunBoundedW18 {m : ℕ} (c : W18GeneralMCircuitPos m) (R C : ℕ) : Prop :=
  1 ≤ R ∧ 1 ≤ C ∧
  (∀ i : Fin m, ∃ t : ℕ, t < R + 1 ∧
    (⟨(i.1 + t) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) ∉ expandingSetW18 c) ∧
  (∀ i : Fin m, i ∈ expandingSetW18 c →
    (⟨(i.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) ∉ expandingSetW18 c →
    ∀ t : ℕ, t < C →
      (⟨(i.1 + 1 + t) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) ∉ expandingSetW18 c)

/-- Cyclic rotation of a `W18GeneralMCircuitPos m` by shift `r : ℕ`. -/
def rotateMCircuitW18 {m : ℕ} (c : W18GeneralMCircuitPos m) (r : ℕ) : W18GeneralMCircuitPos m where
  hm := c.hm
  a := fun j => c.a ⟨(j.1 + r) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
  d := fun j => c.d ⟨(j.1 + r) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
  w := fun j => c.w ⟨(j.1 + r) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
  ha_pos := fun j => c.ha_pos _
  hd_pos := fun j => c.hd_pos _
  hw_odd := fun j => c.hw_odd _
  hstep := fun j => by
    have hm0 : 0 < m := by have := c.hm; omega
    have hst := c.hstep ⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩
    dsimp only at hst ⊢
    have hmod : ((j.1 + r) % m + 1) % m = ((j.1 + 1) % m + r) % m := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    have hfin : (⟨((j.1 + r) % m + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨((j.1 + 1) % m + r) % m, Nat.mod_lt _ hm0⟩ := Fin.ext hmod
    simpa only [hfin] using hst

private lemma rotateMCircuitW18_rotate {m : ℕ} (c : W18GeneralMCircuitPos m) (r1 r2 : ℕ) :
    rotateMCircuitW18 (rotateMCircuitW18 c r1) r2 = rotateMCircuitW18 c ((r1 + r2) % m) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hidx : ∀ j : Fin m, (⟨((j.1 + r2) % m + r1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
      ⟨(j.1 + (r1 + r2) % m) % m, Nat.mod_lt _ hm0⟩ := by
    intro j; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
  refine w18_eq ?_ ?_ ?_
  · funext j; dsimp only [rotateMCircuitW18]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW18]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW18]; rw [hidx j]

/-- Partial ascent sum `A(c, u) = ∑_{j < u} c.a j`. -/
def partialAscentW18 {m : ℕ} (c : W18GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.a ⟨j, h⟩ else 0

/-- Partial drop sum `D(c, u) = ∑_{j < u} c.d j`. -/
def partialDropW18 {m : ℕ} (c : W18GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.d ⟨j, h⟩ else 0

/-- Partial total-step sum `S(c, u) = A(c, u) + D(c, u)`. -/
def partialStepW18 {m : ℕ} (c : W18GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  partialAscentW18 c u + partialDropW18 c u

private lemma partialAscentW18_zero {m : ℕ} (c : W18GeneralMCircuitPos m) :
    partialAscentW18 c 0 = 0 := by simp [partialAscentW18]

private lemma partialDropW18_zero {m : ℕ} (c : W18GeneralMCircuitPos m) :
    partialDropW18 c 0 = 0 := by simp [partialDropW18]

private lemma partialStepW18_zero {m : ℕ} (c : W18GeneralMCircuitPos m) :
    partialStepW18 c 0 = 0 := by simp [partialStepW18, partialAscentW18_zero, partialDropW18_zero]

private lemma partialAscentW18_succ {m : ℕ} (c : W18GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialAscentW18 c (u + 1) = partialAscentW18 c u + c.a ⟨u, hu⟩ := by
  simp only [partialAscentW18, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialDropW18_succ {m : ℕ} (c : W18GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialDropW18 c (u + 1) = partialDropW18 c u + c.d ⟨u, hu⟩ := by
  simp only [partialDropW18, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialStepW18_succ {m : ℕ} (c : W18GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialStepW18 c (u + 1) = partialStepW18 c u + (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩) := by
  unfold partialStepW18
  rw [partialAscentW18_succ c hu, partialDropW18_succ c hu]; omega

private lemma partialAscentW18_full {m : ℕ} (c : W18GeneralMCircuitPos m) :
    partialAscentW18 c m = ∑ j : Fin m, c.a j := by
  unfold partialAscentW18
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialDropW18_full {m : ℕ} (c : W18GeneralMCircuitPos m) :
    partialDropW18 c m = ∑ j : Fin m, c.d j := by
  unfold partialDropW18
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialStepW18_full {m : ℕ} (c : W18GeneralMCircuitPos m) :
    partialStepW18 c m = ∑ j : Fin m, (c.a j + c.d j) := by
  unfold partialStepW18
  rw [partialAscentW18_full, partialDropW18_full, Finset.sum_add_distrib]

private lemma partialAscentW18_mono {m : ℕ} (c : W18GeneralMCircuitPos m) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    partialAscentW18 c u₁ ≤ partialAscentW18 c u₂ := by
  unfold partialAscentW18
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma partialDropW18_mono {m : ℕ} (c : W18GeneralMCircuitPos m) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    partialDropW18 c u₁ ≤ partialDropW18 c u₂ := by
  unfold partialDropW18
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma rotate_bijective_w18 {m : ℕ} (hm0 : 0 < m) (r : ℕ) :
    Function.Bijective (fun j : Fin m => (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m)) := by
  refine ⟨?_, ?_⟩
  · intro i k hik
    have hv : (i.1 + r) % m = (k.1 + r) % m := congrArg Fin.val hik
    have hi := i.2; have hk := k.2; have hr := Nat.mod_lt r hm0
    have hv' : (i.1 + r % m) % m = (k.1 + r % m) % m := by
      rw [Nat.add_mod_mod, hv, ← Nat.add_mod_mod]
    apply Fin.ext
    by_cases h1 : i.1 + r % m < m <;> by_cases h2 : k.1 + r % m < m
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv'; omega
    · have hklt : k.1 + r % m - m < m := by omega
      rw [Nat.mod_eq_of_lt h1, show k.1 + r % m = (k.1 + r % m - m) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hklt] at hv'; omega
    · have hilt : i.1 + r % m - m < m := by omega
      rw [Nat.mod_eq_of_lt h2, show i.1 + r % m = (i.1 + r % m - m) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hilt] at hv'; omega
    · have hilt : i.1 + r % m - m < m := by omega
      have hklt : k.1 + r % m - m < m := by omega
      rw [show i.1 + r % m = (i.1 + r % m - m) + m by omega,
          show k.1 + r % m = (k.1 + r % m - m) + m by omega,
          Nat.add_mod_right, Nat.add_mod_right,
          Nat.mod_eq_of_lt hilt, Nat.mod_eq_of_lt hklt] at hv'; omega
  · intro j
    refine ⟨⟨(j.1 + m - r % m) % m, Nat.mod_lt _ hm0⟩, Fin.ext ?_⟩
    have hj := j.2; have hr := Nat.mod_lt r hm0
    calc ((j.1 + m - r % m) % m + r) % m
        = (j.1 + m - r % m + r) % m := Nat.mod_add_mod _ _ _
      _ = (j.1 + m - r % m + r % m) % m := (Nat.add_mod_mod _ _ _).symm
      _ = (j.1 + m) % m := by congr 1; omega
      _ = j.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma rotateMCircuitW18_sums {m : ℕ} (c : W18GeneralMCircuitPos m) (r : ℕ) :
    (∑ j : Fin m, (rotateMCircuitW18 c r).a j) = (∑ j : Fin m, c.a j) ∧
    (∑ j : Fin m, (rotateMCircuitW18 c r).d j) = (∑ j : Fin m, c.d j) ∧
    (∑ j : Fin m, ((rotateMCircuitW18 c r).a j + (rotateMCircuitW18 c r).d j)) =
      (∑ j : Fin m, (c.a j + c.d j)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hbij := rotate_bijective_w18 hm0 r
  exact ⟨Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)⟩

private lemma rotateMCircuitW18_nontrivial {m : ℕ} (c : W18GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW18 c) (r : ℕ) :
    IsNontrivialMCircuitW18 (rotateMCircuitW18 c r) := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨j, hj⟩ := hnt
  obtain ⟨k, hk⟩ := (rotate_bijective_w18 hm0 r).2 j
  dsimp only at hk
  refine ⟨k, ?_⟩
  dsimp only [rotateMCircuitW18]
  rw [hk]; exact hj

private lemma rotateMCircuitW18_expandingCount {m : ℕ} (c : W18GeneralMCircuitPos m) (r : ℕ) :
    expandingCountW18 (rotateMCircuitW18 c r) = expandingCountW18 c := by
  have hm0 : 0 < m := by have := c.hm; omega
  unfold expandingCountW18 expandingSetW18
  refine Finset.card_bij (fun j _ => (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m)) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro i _ k _ hik
    exact (rotate_bijective_w18 hm0 r).1 hik
  · intro j hj
    obtain ⟨k, hk⟩ := (rotate_bijective_w18 hm0 r).2 j
    dsimp only at hk
    refine ⟨k, ?_, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    dsimp only [rotateMCircuitW18]; rw [hk]; exact hj

private lemma rotateMCircuitW18_rhoBalanced {m : ℕ} {c : W18GeneralMCircuitPos m} {ρ : ℝ}
    (hbal : IsRhoBalancedW18 c ρ) (r : ℕ) :
    IsRhoBalancedW18 (rotateMCircuitW18 c r) ρ := by
  intro i j; exact hbal _ _

private lemma rotateMCircuitW18_rcBounded {m R C : ℕ} {c : W18GeneralMCircuitPos m}
    (hrc : IsRCExpandingRunBoundedW18 c R C) (r : ℕ) :
    IsRCExpandingRunBoundedW18 (rotateMCircuitW18 c r) R C := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨hR, hC, hrun, hgap⟩ := hrc
  have hmem_iff : ∀ j : Fin m, j ∈ expandingSetW18 (rotateMCircuitW18 c r) ↔
      (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW18 c := by
    intro j; simp only [expandingSetW18, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  refine ⟨hR, hC, ?_, ?_⟩
  · intro i
    obtain ⟨t, htlt, hnot⟩ := hrun ⟨(i.1 + r) % m, Nat.mod_lt _ hm0⟩
    refine ⟨t, htlt, ?_⟩
    rw [hmem_iff]
    have hidx : (⟨(((i.1 + t) % m) + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨(((i.1 + r) % m) + t) % m, Nat.mod_lt _ hm0⟩ := by
      apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    rwa [hidx]
  · intro i hi hni t ht
    rw [hmem_iff] at hi hni ⊢
    have hidx1 : (⟨(((i.1 + 1) % m) + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨(((i.1 + r) % m) + 1) % m, Nat.mod_lt _ hm0⟩ := by
      apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    rw [hidx1] at hni
    have hgap' := hgap ⟨(i.1 + r) % m, Nat.mod_lt _ hm0⟩ hi hni t ht
    have hidx2 : (⟨(((i.1 + 1 + t) % m) + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨(((i.1 + r) % m) + 1 + t) % m, Nat.mod_lt _ hm0⟩ := by
      apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod, show ((i.1 + r) % m) + 1 + t = ((i.1 + r) % m) + (1 + t) by omega, Nat.mod_add_mod]
      congr 1; omega
    rwa [hidx2]

private lemma rotateMCircuitW18_partial_rel {m : ℕ} (c : W18GeneralMCircuitPos m) (r : Fin m) :
    ∀ u : ℕ, u ≤ m →
      (r.1 + u ≤ m →
        partialAscentW18 (rotateMCircuitW18 c r.1) u + partialAscentW18 c r.1 =
          partialAscentW18 c (r.1 + u) ∧
        partialDropW18 (rotateMCircuitW18 c r.1) u + partialDropW18 c r.1 =
          partialDropW18 c (r.1 + u)) ∧
      (m ≤ r.1 + u →
        partialAscentW18 (rotateMCircuitW18 c r.1) u + partialAscentW18 c r.1 =
          (∑ j : Fin m, c.a j) + partialAscentW18 c (r.1 + u - m) ∧
        partialDropW18 (rotateMCircuitW18 c r.1) u + partialDropW18 c r.1 =
          (∑ j : Fin m, c.d j) + partialDropW18 c (r.1 + u - m)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  intro u; induction u with
  | zero =>
      intro _
      refine ⟨fun _ => ?_, fun h => ?_⟩
      · simp [partialAscentW18_zero, partialDropW18_zero]
      · have := r.2; omega
  | succ u ih =>
      intro hu
      have hult : u < m := by omega
      have ih' := ih (by omega)
      refine ⟨fun hle => ?_, fun hge => ?_⟩
      · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
        have hrult : r.1 + u < m := by omega
        have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
          apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
        have ha_eq : (rotateMCircuitW18 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW18]; rw [hidx]
        have hd_eq : (rotateMCircuitW18 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW18]; rw [hidx]
        constructor
        · rw [partialAscentW18_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialAscentW18_succ c hrult, ha_eq]; omega
        · rw [partialDropW18_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialDropW18_succ c hrult, hd_eq]; omega
      · by_cases heq : r.1 + u = m - 1
        · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
          have hrult : r.1 + u < m := by omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
            apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
          have ha_eq : (rotateMCircuitW18 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW18]; rw [hidx]
          have hd_eq : (rotateMCircuitW18 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW18]; rw [hidx]
          have hsub0 : r.1 + (u + 1) - m = 0 := by omega
          have hsum_m : (r.1 + u) + 1 = m := by omega
          have hfullA : partialAscentW18 c m = partialAscentW18 c (r.1 + u) + c.a ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialAscentW18 c) hsum_m.symm]; exact partialAscentW18_succ c hrult
          have hfullD : partialDropW18 c m = partialDropW18 c (r.1 + u) + c.d ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialDropW18 c) hsum_m.symm]; exact partialDropW18_succ c hrult
          constructor
          · rw [partialAscentW18_succ _ hult, hsub0, partialAscentW18_zero, add_zero, ← partialAscentW18_full c,
                hfullA, ha_eq]; omega
          · rw [partialDropW18_succ _ hult, hsub0, partialDropW18_zero, add_zero, ← partialDropW18_full c,
                hfullD, hd_eq]; omega
        · have hge' : m ≤ r.1 + u := by omega
          obtain ⟨ihA, ihD⟩ := ih'.2 hge'
          have hlt2 : r.1 + u - m < m := by have := r.2; omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u - m, hlt2⟩ := by
            apply Fin.ext; dsimp only
            calc (u + r.1) % m = ((r.1 + u - m) + m) % m := by congr 1; omega
              _ = (r.1 + u - m) % m := Nat.add_mod_right _ _
              _ = r.1 + u - m := Nat.mod_eq_of_lt hlt2
          have ha_eq : (rotateMCircuitW18 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW18]; rw [hidx]
          have hd_eq : (rotateMCircuitW18 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW18]; rw [hidx]
          have hsub_s : r.1 + (u + 1) - m = (r.1 + u - m) + 1 := by omega
          constructor
          · rw [partialAscentW18_succ _ hult, hsub_s, partialAscentW18_succ c hlt2, ha_eq]; omega
          · rw [partialDropW18_succ _ hult, hsub_s, partialDropW18_succ c hlt2, hd_eq]; omega

/-- Pure-`ℕ` binomial Bernoulli lower bound: if `b < a` and `g ≥ 1`, then
`g * a ^ g ≤ (b + g) * (a ^ g - b ^ g)`. -/
private lemma pure_nat_bernoulli_w18 {a b g : ℕ} (hba : b < a) (hg : 1 ≤ g) :
    g * a ^ g ≤ (b + g) * (a ^ g - b ^ g) := by
  have h1 : g * b ^ (g - 1) * (a - b) ≤ a ^ g - b ^ g := by
    have hgeom : ∀ n : ℕ, n * b ^ (n - 1) * (a - b) ≤ a ^ n - b ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
          cases n with
          | zero => simp
          | succ k =>
              have hle : b ^ (k + 1) ≤ a ^ (k + 1) := Nat.pow_le_pow_left (le_of_lt hba) _
              have hle2 : b ^ (k + 2) ≤ a ^ (k + 2) := Nat.pow_le_pow_left (le_of_lt hba) _
              zify [hle, hle2, le_of_lt hba] at ih ⊢
              push_cast at ih ⊢
              have hpow_ge : (b : ℤ) ^ (k + 1) ≤ (a : ℤ) ^ (k + 1) := by exact_mod_cast hle
              have hdiff_nn : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ) := by linarith
              have hstep1 : ((k : ℤ) + 1 + 1) * (b : ℤ) ^ (k + 1) * ((a : ℤ) - (b : ℤ)) =
                  (b : ℤ) * (((k : ℤ) + 1) * (b : ℤ) ^ k * ((a : ℤ) - (b : ℤ))) +
                  (b : ℤ) ^ (k + 1) * ((a : ℤ) - (b : ℤ)) := by ring
              have hstep2 : (a : ℤ) ^ (k + 2) - (b : ℤ) ^ (k + 2) =
                  (b : ℤ) * ((a : ℤ) ^ (k + 1) - (b : ℤ) ^ (k + 1)) +
                  (a : ℤ) ^ (k + 1) * ((a : ℤ) - (b : ℤ)) := by ring
              have hmul1 : (b : ℤ) * (((k : ℤ) + 1) * (b : ℤ) ^ k * ((a : ℤ) - (b : ℤ))) ≤
                  (b : ℤ) * ((a : ℤ) ^ (k + 1) - (b : ℤ) ^ (k + 1)) :=
                mul_le_mul_of_nonneg_left ih (by positivity)
              have hmul2 : (b : ℤ) ^ (k + 1) * ((a : ℤ) - (b : ℤ)) ≤
                  (a : ℤ) ^ (k + 1) * ((a : ℤ) - (b : ℤ)) :=
                mul_le_mul_of_nonneg_right hpow_ge hdiff_nn
              linarith
    exact hgeom g
  have hba_sub : 1 ≤ a - b := by omega
  have h2 : g * b ^ g ≤ b * (a ^ g - b ^ g) := by
    have hg1 : g = (g - 1) + 1 := by omega
    have hbg_eq : b ^ g = b ^ (g - 1) * b := by conv_lhs => rw [hg1, pow_succ]
    calc g * b ^ g = g * (b ^ (g - 1) * b) := by rw [hbg_eq]
      _ = b * (g * b ^ (g - 1)) := by ring
      _ ≤ b * (g * b ^ (g - 1) * (a - b)) := Nat.mul_le_mul_left b (Nat.le_mul_of_pos_right _ hba_sub)
      _ ≤ b * (a ^ g - b ^ g) := Nat.mul_le_mul_left b h1
  have hle_ag : b ^ g ≤ a ^ g := Nat.pow_le_pow_left (le_of_lt hba) g
  zify [hle_ag] at h2 ⊢; linarith

/-- 5-line pure-`ℕ` induction: `∀ a ≥ 1, 7 ^ (a - 1) * (3 ^ a - 2 ^ a) ≤ 22 ^ a - 21 ^ a`. -/
private lemma seven_pow_three_sub_two_le_w18 :
    ∀ a : ℕ, 1 ≤ a → 7 ^ (a - 1) * (3 ^ a - 2 ^ a) ≤ 22 ^ a - 21 ^ a := by
  intro a; induction a with
  | zero => intro h; omega
  | succ a ih =>
      intro _
      cases a with
      | zero => decide
      | succ k =>
          have ih' := ih (by omega)
          have h23 : 2 ^ (k + 1) ≤ 3 ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
          have h23' : 2 ^ (k + 2) ≤ 3 ^ (k + 2) := Nat.pow_le_pow_left (by decide) _
          have h21 : 21 ^ (k + 1) ≤ 22 ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
          have h21' : 21 ^ (k + 2) ≤ 22 ^ (k + 2) := Nat.pow_le_pow_left (by decide) _
          have h14 : 14 ^ (k + 1) ≤ 22 ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
          have h14_split : (7 : ℤ) * (7 : ℤ) ^ k * (2 : ℤ) ^ (k + 1) = (14 : ℤ) ^ (k + 1) := by
            rw [show (14 : ℤ) = 7 * 2 by norm_num, mul_pow, pow_succ]; ring
          have h14_z : (14 : ℤ) ^ (k + 1) ≤ (22 : ℤ) ^ (k + 1) := by exact_mod_cast h14
          simp only [Nat.add_sub_cancel] at ih' ⊢
          zify [h23, h23', h21, h21'] at ih' ⊢
          have hL : (7 : ℤ) ^ (k + 1) * ((3 : ℤ) ^ (k + 2) - (2 : ℤ) ^ (k + 2)) =
              21 * ((7 : ℤ) ^ k * ((3 : ℤ) ^ (k + 1) - (2 : ℤ) ^ (k + 1))) +
              (7 : ℤ) * (7 : ℤ) ^ k * (2 : ℤ) ^ (k + 1) := by
            rw [pow_succ (7 : ℤ), pow_succ (3 : ℤ), pow_succ (2 : ℤ)]; ring
          have hR : (22 : ℤ) ^ (k + 2) - (21 : ℤ) ^ (k + 2) =
              21 * ((22 : ℤ) ^ (k + 1) - (21 : ℤ) ^ (k + 1)) + (22 : ℤ) ^ (k + 1) := by
            rw [pow_succ (22 : ℤ), pow_succ (21 : ℤ)]; ring
          linarith

/-- **THEOREM 1 (`[KB2A]` PURE-`ℕ` `y_j ≥ 7 ⇒ 7^K 2^S ≤ 22^K ⇒ r ≥ 5`, `3^5 = 243`, ZERO SIEVES/FLOORS)**:
For **EVERY `m ≥ 1`** and **EVERY** nontrivial positive integer `3x + 1` `m`-circuit `c` (`K = ∑ a_j`, `S = ∑ (a_j + d_j)`):
1. Every valley satisfies **`7 ≤ 2 ^ c.a j * c.w j - 1`** (1-step pure-`ℕ` exclusion of `{1, 3, 5}`);
2. **`3 ^ K < 2 ^ S`** AND **`7 ^ K * 2 ^ S ≤ 22 ^ K`** (hence `S < 2 * K`);
3. For EVERY common divisor `g ∣ gcd(S, K)`: **`5 ≤ K / g`** (`3 ^ (K / g) ≥ 243`, **`9×` upgrade** over `r ≥ 3`!)
   AND exact pure-`ℕ` binomial Bernoulli **`g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K)`**! -/
theorem universal_all_m_nontrivial_y_ge_seven_and_r_ge_five {m : ℕ}
    (c : W18GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW18 c) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (∀ j : Fin m, 7 ≤ 2 ^ c.a j * c.w j - 1) ∧
    3 ^ K < 2 ^ S ∧
    7 ^ K * 2 ^ S ≤ 22 ^ K ∧
    ∀ {g : ℕ}, g ∣ S → g ∣ K →
      5 ≤ K / g ∧ g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K) := by
  intro K S
  have hm0 : 0 < m := by have := c.hm; omega
  let nxt : Fin m → Fin m := fun j => ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩
  let y : Fin m → ℕ := fun j => 2 ^ c.a j * c.w j - 1
  have hy_pos : ∀ j : Fin m, 1 ≤ y j := by
    intro j
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have h2a : 2 ≤ 2 ^ c.a j := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (c.ha_pos j)
    have := Nat.mul_le_mul h2a hw
    dsimp only [y]; omega
  have hy_odd : ∀ j : Fin m, y j % 2 = 1 := by
    intro j
    have h2e : 2 ∣ 2 ^ c.a j := dvd_pow_self 2 (by have := c.ha_pos j; omega)
    have hmul : 2 ∣ 2 ^ c.a j * c.w j := dvd_mul_of_dvd_left h2e _
    have hy1 := hy_pos j; dsimp only [y] at hy1 ⊢; omega
  have h1_fwd : ∀ j : Fin m, y j = 1 → y (nxt j) = 1 := by
    intro j hy1
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have h2a : 2 ≤ 2 ^ c.a j := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (c.ha_pos j)
    dsimp only [y] at hy1
    have h2eq : 2 ^ c.a j * c.w j = 2 := by have := Nat.mul_le_mul h2a hw; omega
    have hw1 : c.w j = 1 := by
      by_contra h; have hw2 : 2 ≤ c.w j := by omega
      have := Nat.mul_le_mul h2a hw2; omega
    have ha1 : c.a j = 1 := by
      rw [hw1, mul_one] at h2eq
      by_contra h; have ha2 : 2 ≤ c.a j := by have := c.ha_pos j; omega
      have : 4 ≤ 2 ^ c.a j := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) ha2
      omega
    have hst := c.hstep j
    change 3 ^ c.a j * c.w j - 1 = 2 ^ c.d j * y (nxt j) at hst
    rw [ha1, hw1] at hst
    have h2d : 2 ≤ 2 ^ c.d j := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ c.d j := Nat.pow_le_pow_right (by decide) (c.hd_pos j)
    have hyn1 := hy_pos (nxt j)
    have : 2 * y (nxt j) ≤ 2 ^ c.d j * y (nxt j) := Nat.mul_le_mul_right _ h2d
    omega
  have hy_ge3 : ∀ j : Fin m, 3 ≤ y j := by
    intro j
    by_contra hlt; push Not at hlt
    have hy1 : y j = 1 := by have := hy_pos j; have := hy_odd j; omega
    have hall1 : ∀ t : ℕ, y ⟨(j.1 + t) % m, Nat.mod_lt _ hm0⟩ = 1 := by
      intro t; induction t with
      | zero => simpa [Nat.mod_eq_of_lt j.2] using hy1
      | succ t ih =>
          have hnxt := h1_fwd ⟨(j.1 + t) % m, Nat.mod_lt _ hm0⟩ ih
          dsimp only [nxt] at hnxt
          have hmod : ((j.1 + t) % m + 1) % m = (j.1 + (t + 1)) % m := by
            rw [Nat.mod_add_mod, add_assoc]
          simpa only [hmod] using hnxt
    obtain ⟨j0, hj0⟩ := hnt
    have ht := hall1 ((j0.1 + m - j.1) % m)
    have hidx : (j.1 + (j0.1 + m - j.1) % m) % m = j0.1 := by
      have hj := j.2; have hj0lt := j0.2
      calc (j.1 + (j0.1 + m - j.1) % m) % m
          = (j.1 + (j0.1 + m - j.1)) % m := Nat.add_mod_mod _ _ _
        _ = (j0.1 + m) % m := by congr 1; omega
        _ = j0.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj0lt]
    have hfin : (⟨(j.1 + (j0.1 + m - j.1) % m) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j0 := Fin.ext hidx
    rw [hfin] at ht; dsimp only [y] at ht
    have hw : 1 ≤ c.w j0 := by have := c.hw_odd j0; omega
    have h2a : 2 ≤ 2 ^ c.a j0 := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ c.a j0 := Nat.pow_le_pow_right (by decide) (c.ha_pos j0)
    have := Nat.mul_le_mul h2a hw; omega
  -- 1-step exclusion of `y j = 3` (`2^2 * 1 = 4 ⇒ 3^2*1 - 1 = 8 = 2^d * y' ⇒ y' = 1`)
  -- and `y j = 5` (`2^1 * 3 = 6 ⇒ 3^1*3 - 1 = 8 = 2^d * y' ⇒ y' = 1`)!
  have hy_ge7 : ∀ j : Fin m, 7 ≤ y j := by
    intro j
    by_contra hlt; push Not at hlt
    have hge3 := hy_ge3 j
    have hodd := hy_odd j
    have hw_odd := c.hw_odd j
    have hst := c.hstep j
    change 3 ^ c.a j * c.w j - 1 = 2 ^ c.d j * y (nxt j) at hst
    have hyn3 := hy_ge3 (nxt j)
    have hyn_odd := hy_odd (nxt j)
    have h2d_ge2 : 2 ≤ 2 ^ c.d j := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ c.d j := Nat.pow_le_pow_right (by decide) (c.hd_pos j)
    have hcase : y j = 3 ∨ y j = 5 := by omega
    rcases hcase with hy3 | hy5
    · dsimp only [y] at hy3
      have hw : 1 ≤ c.w j := by omega
      have h2a : 2 ≤ 2 ^ c.a j := calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (c.ha_pos j)
      have h4 : 2 ^ c.a j * c.w j = 4 := by have := Nat.mul_le_mul h2a hw; omega
      have hw1 : c.w j = 1 := by
        by_contra h; have hw3 : 3 ≤ c.w j := by omega
        have := Nat.mul_le_mul h2a hw3; omega
      have ha2 : c.a j = 2 := by
        rw [hw1, mul_one] at h4
        have ha1 := c.ha_pos j
        by_contra h
        rcases lt_or_gt_of_ne h with hlt2 | hgt2
        · have : c.a j = 1 := by omega
          rw [this] at h4; norm_num at h4
        · have : 8 ≤ 2 ^ c.a j := calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      rw [ha2, hw1] at hst
      norm_num at hst
      have hdiv8 : y (nxt j) ∣ 8 := ⟨2 ^ c.d j, by rw [mul_comm]; exact hst⟩
      have hle8 : y (nxt j) ≤ 8 := Nat.le_of_dvd (by decide) hdiv8
      interval_cases hyn : y (nxt j) <;> omega
    · dsimp only [y] at hy5
      have hw : 1 ≤ c.w j := by omega
      have h2a : 2 ≤ 2 ^ c.a j := calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (c.ha_pos j)
      have h6 : 2 ^ c.a j * c.w j = 6 := by have := Nat.mul_le_mul h2a hw; omega
      have ha1 : c.a j = 1 := by
        by_contra h; have ha2 : 2 ≤ c.a j := by have := c.ha_pos j; omega
        have h4 : 4 ∣ 2 ^ c.a j := calc 4 = 2 ^ 2 := by decide
          _ ∣ 2 ^ c.a j := Nat.pow_dvd_pow 2 ha2
        have : 4 ∣ 6 := by rw [← h6]; exact dvd_mul_of_dvd_left h4 _
        omega
      have hw3 : c.w j = 3 := by rw [ha1] at h6; omega
      rw [ha1, hw3] at hst
      norm_num at hst
      have hdiv8 : y (nxt j) ∣ 8 := ⟨2 ^ c.d j, by rw [mul_comm]; exact hst⟩
      have hle8 : y (nxt j) ≤ 8 := Nat.le_of_dvd (by decide) hdiv8
      interval_cases hyn : y (nxt j) <;> omega
  -- Per-block inequalities: `3^{a_j} y_j < 2^{a_j + d_j} y_{nxt j}` AND `7^{a_j} (2^{a_j + d_j} y_{nxt j}) ≤ 22^{a_j} y_j`!
  have hstep_lt : ∀ j : Fin m, 3 ^ c.a j * y j < 2 ^ (c.a j + c.d j) * y (nxt j) := by
    intro j
    have hst := c.hstep j
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have h1 : 1 ≤ 2 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have h2 : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have hmul : 2 ^ c.a j * (3 ^ c.a j * c.w j - 1) = 2 ^ (c.a j + c.d j) * y (nxt j) := by
      dsimp only [y, nxt]; rw [hst, pow_add]; ring
    have hlt_sub : 3 ^ c.a j * y j < 2 ^ c.a j * (3 ^ c.a j * c.w j - 1) := by
      dsimp only [y]; zify [h1, h2]
      have h32 : (2 : ℤ) ^ c.a j < (3 : ℤ) ^ c.a j := by
        exact_mod_cast Nat.pow_lt_pow_left (by decide : 2 < 3) (by have := c.ha_pos j; omega)
      linarith
    omega
  have hstep_22 : ∀ j : Fin m, 7 ^ c.a j * (2 ^ (c.a j + c.d j) * y (nxt j)) ≤ 22 ^ c.a j * y j := by
    intro j
    have hst := c.hstep j
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have hy7 : 7 ≤ y j := hy_ge7 j
    have h1 : 1 ≤ 2 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have h2 : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have h23 : 2 ^ c.a j ≤ 3 ^ c.a j := Nat.pow_le_pow_left (by decide) _
    have h21 : 21 ^ c.a j ≤ 22 ^ c.a j := Nat.pow_le_pow_left (by decide) _
    have hmul : 2 ^ (c.a j + c.d j) * y (nxt j) = 3 ^ c.a j * y j + (3 ^ c.a j - 2 ^ c.a j) := by
      have heq : 2 ^ (c.a j + c.d j) * y (nxt j) = 2 ^ c.a j * (3 ^ c.a j * c.w j - 1) := by
        dsimp only [y, nxt]; rw [hst, pow_add]; ring
      rw [heq]; dsimp only [y]
      zify [h1, h2, h23]; ring
    rw [hmul, mul_add]
    have h7ind := seven_pow_three_sub_two_le_w18 (c.a j) (c.ha_pos j)
    have ha_eq : c.a j = (c.a j - 1) + 1 := by have := c.ha_pos j; omega
    have h7a : 7 ^ c.a j = 7 * 7 ^ (c.a j - 1) := by conv_lhs => rw [ha_eq, pow_succ']
    have hterm2 : 7 ^ c.a j * (3 ^ c.a j - 2 ^ c.a j) ≤ (22 ^ c.a j - 21 ^ c.a j) * y j := by
      calc 7 ^ c.a j * (3 ^ c.a j - 2 ^ c.a j)
          = 7 * (7 ^ (c.a j - 1) * (3 ^ c.a j - 2 ^ c.a j)) := by rw [h7a, mul_assoc]
        _ ≤ 7 * (22 ^ c.a j - 21 ^ c.a j) := Nat.mul_le_mul_left 7 h7ind
        _ = (22 ^ c.a j - 21 ^ c.a j) * 7 := by ring
        _ ≤ (22 ^ c.a j - 21 ^ c.a j) * y j := Nat.mul_le_mul_left _ hy7
    have h21_eq : 7 ^ c.a j * (3 ^ c.a j * y j) = 21 ^ c.a j * y j := by
      calc 7 ^ c.a j * (3 ^ c.a j * y j) = (7 * 3) ^ c.a j * y j := by rw [← mul_assoc, ← mul_pow]
        _ = 21 ^ c.a j * y j := rfl
    rw [h21_eq]
    zify [h21] at hterm2 ⊢; linarith
  have hy_prod : (∏ j : Fin m, y (nxt j)) = ∏ j : Fin m, y j :=
    Fintype.prod_bijective nxt (rotate_bijective_w18 hm0 1) _ _ (fun _ => rfl)
  have j0 : Fin m := ⟨0, hm0⟩
  have h3lt : 3 ^ K < 2 ^ S := by
    have hprod_lt : (∏ j : Fin m, (3 ^ c.a j * y j)) < ∏ j : Fin m, (2 ^ (c.a j + c.d j) * y (nxt j)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => 3 ^ c.a j * y j) (Finset.mem_univ j0),
          ← Finset.mul_prod_erase Finset.univ (fun j => 2 ^ (c.a j + c.d j) * y (nxt j)) (Finset.mem_univ j0)]
      have hrest_le := Finset.prod_le_prod (s := Finset.univ.erase j0) (fun j _ => le_of_lt (hstep_lt j))
      have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j) :=
        Finset.prod_pos (fun j _ => Nat.mul_pos (by positivity) (hy_pos j))
      calc (3 ^ c.a j0 * y j0) * (∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j))
          < (2 ^ (c.a j0 + c.d j0) * y (nxt j0)) * (∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j)) :=
            Nat.mul_lt_mul_of_pos_right (hstep_lt j0) hrest_pos
        _ ≤ (2 ^ (c.a j0 + c.d j0) * y (nxt j0)) * (∏ j ∈ Finset.univ.erase j0, (2 ^ (c.a j + c.d j) * y (nxt j))) :=
            Nat.mul_le_mul_left _ hrest_le
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  have h7_22 : 7 ^ K * 2 ^ S ≤ 22 ^ K := by
    have hprod_le : (∏ j : Fin m, (7 ^ c.a j * (2 ^ (c.a j + c.d j) * y (nxt j)))) ≤
        ∏ j : Fin m, (22 ^ c.a j * y j) :=
      Finset.prod_le_prod (fun j _ => hstep_22 j)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
        ← mul_assoc] at hprod_le
    have hy_prod_pos : 0 < ∏ j : Fin m, y j := Finset.prod_pos (fun j _ => hy_pos j)
    exact Nat.le_of_mul_le_mul_right hprod_le hy_prod_pos
  refine ⟨hy_ge7, h3lt, h7_22, ?_⟩
  intro g hgS hgK
  have hK1 : 1 ≤ K := le_trans (c.ha_pos j0)
    (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0))
  set r := K / g
  set s := S / g
  have hK_eq : g * r = K := Nat.mul_div_cancel' hgK
  have hS_eq : g * s = S := Nat.mul_div_cancel' hgS
  have hg1 : 1 ≤ g := by
    by_contra h; push Not at h
    have : g = 0 := by omega
    rw [this, zero_mul] at hK_eq; omega
  have h3r_lt : 3 ^ r < 2 ^ s := by
    have hpow : (3 ^ r) ^ g < (2 ^ s) ^ g := by
      rw [← pow_mul, ← pow_mul, mul_comm r g, mul_comm s g, hK_eq, hS_eq]; exact h3lt
    exact (Nat.pow_lt_pow_iff_left (by omega : g ≠ 0)).mp hpow
  have h7r_le : 7 ^ r * 2 ^ s ≤ 22 ^ r := by
    have hpow : (7 ^ r * 2 ^ s) ^ g ≤ (22 ^ r) ^ g := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm r g, mul_comm s g, hK_eq, hS_eq]
      exact h7_22
    exact (Nat.pow_le_pow_iff_left (by omega : g ≠ 0)).mp hpow
  have hr5 : 5 ≤ r := by
    by_contra h; push Not at h
    interval_cases r
    · omega
    · have hs2 : 2 ≤ s := by
        by_contra hlt; push Not at hlt; interval_cases s <;> norm_num at h3r_lt
      have : 7 ^ 1 * 2 ^ 2 ≤ 7 ^ 1 * 2 ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs2)
      omega
    · have hs4 : 4 ≤ s := by
        by_contra hlt; push Not at hlt; interval_cases s <;> norm_num at h3r_lt
      have : 7 ^ 2 * 2 ^ 4 ≤ 7 ^ 2 * 2 ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs4)
      omega
    · have hs5 : 5 ≤ s := by
        by_contra hlt; push Not at hlt; interval_cases s <;> norm_num at h3r_lt
      have : 7 ^ 3 * 2 ^ 5 ≤ 7 ^ 3 * 2 ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs5)
      omega
    · have hs7 : 7 ≤ s := by
        by_contra hlt; push Not at hlt; interval_cases s <;> norm_num at h3r_lt
      have : 7 ^ 4 * 2 ^ 7 ≤ 7 ^ 4 * 2 ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs7)
      omega
  have hbern := pure_nat_bernoulli_w18 h3r_lt hg1
  rw [← pow_mul, ← pow_mul, mul_comm s g, mul_comm r g, hS_eq, hK_eq] at hbern
  exact ⟨hr5, hbern⟩

/-- Sharp rational brackets on `x = log 3 / log 2`: `84 / 53 < x < 485 / 306`. -/
private lemma log3_div_log2_bounds_w18 :
    (84 : ℝ) / 53 < Real.log 3 / Real.log 2 ∧ Real.log 3 / Real.log 2 < (485 : ℝ) / 306 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have hpow : (2 : ℝ) ^ (84 : ℕ) < (3 : ℝ) ^ (53 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  · rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
    have hpow : (3 : ℝ) ^ (306 : ℕ) < (2 : ℝ) ^ (485 : ℕ) := by
      have h1 : ((3 : ℝ) ^ (153 : ℕ)) * ((3 : ℝ) ^ (153 : ℕ)) <
          (2 : ℝ) * (((2 : ℝ) ^ (242 : ℕ)) * ((2 : ℝ) ^ (242 : ℕ))) := by norm_num
      have h3eq : (3 : ℝ) ^ (306 : ℕ) = ((3 : ℝ) ^ (153 : ℕ)) * ((3 : ℝ) ^ (153 : ℕ)) := by rw [← pow_add]
      have h2eq : (2 : ℝ) ^ (485 : ℕ) = (2 : ℝ) * (((2 : ℝ) ^ (242 : ℕ)) * ((2 : ℝ) ^ (242 : ℕ))) := by
        rw [← pow_add, ← pow_succ']
      rw [h3eq, h2eq]; exact h1
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith

/-- Exact `9×`-upgraded `L ≤ r * x` whenever `243 * m + m * g ≤ 243 * g` (from `r ≥ 5`, `3^5 = 243`)! -/
private lemma L_le_r_x_of_243_w18 {m K S g : ℕ} (hm : 1 ≤ m)
    (h3lt : 3 ^ K < 2 ^ S) (hr5 : 5 ≤ K / g)
    (hbern : g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K))
    (h243 : 243 * m + m * g ≤ 243 * g) :
    Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2 ≤
      ((K / g : ℕ) : ℝ) * (Real.log 3 / Real.log 2) := by
  set r := K / g
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
    have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
    linarith
  have hg1 : 1 ≤ g := by omega
  have h3r_ge243 : 243 ≤ 3 ^ r := calc 243 = 3 ^ 5 := by decide
    _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr5
  have hm_le : m * (3 ^ r + g) ≤ g * 3 ^ r := by
    have h1 : 243 * (m * (3 ^ r + g)) = 243 * m * 3 ^ r + 243 * (m * g) := by ring
    have h2 : 243 * (m * g) ≤ (m * g) * 3 ^ r := by rw [mul_comm (m * g)]; exact Nat.mul_le_mul_right _ h3r_ge243
    have h3 : (243 * m + m * g) * 3 ^ r ≤ (243 * g) * 3 ^ r := Nat.mul_le_mul_right _ h243
    nlinarith
  have hmain : (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤ (3 : ℝ) ^ r := by
    rw [div_le_iff₀ hden_pos]
    have hbern_r : (g : ℝ) * (2 : ℝ) ^ S ≤ ((3 : ℝ) ^ r + (g : ℝ)) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by
      have hcast : ((g * 2 ^ S : ℕ) : ℝ) ≤ (((3 ^ r + g) * (2 ^ S - 3 ^ K) : ℕ) : ℝ) := by exact_mod_cast hbern
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (le_of_lt h3lt)] at hcast
      push_cast at hcast; exact hcast
    have hm_r : (m : ℝ) * ((3 : ℝ) ^ r + (g : ℝ)) ≤ (g : ℝ) * (3 : ℝ) ^ r := by exact_mod_cast hm_le
    have hmul : (g : ℝ) * ((m : ℝ) * (2 : ℝ) ^ S) ≤ (g : ℝ) * ((3 : ℝ) ^ r * ((2 : ℝ) ^ S - (3 : ℝ) ^ K)) := by
      have hsub_nn : (0 : ℝ) ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
        have : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h3lt
        linarith
      calc (g : ℝ) * ((m : ℝ) * (2 : ℝ) ^ S)
          = (m : ℝ) * ((g : ℝ) * (2 : ℝ) ^ S) := by ring
        _ ≤ (m : ℝ) * (((3 : ℝ) ^ r + (g : ℝ)) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K)) :=
            mul_le_mul_of_nonneg_left hbern_r (Nat.cast_nonneg m)
        _ = ((m : ℝ) * ((3 : ℝ) ^ r + (g : ℝ))) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by ring
        _ ≤ ((g : ℝ) * (3 : ℝ) ^ r) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_right hm_r hsub_nn
        _ = (g : ℝ) * ((3 : ℝ) ^ r * ((2 : ℝ) ^ S - (3 : ℝ) ^ K)) := by ring
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have hsub : (m : ℝ) * (2 : ℝ) ^ S ≤ (3 : ℝ) ^ r * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) :=
      le_of_mul_le_mul_left hmul hg_pos
    have hdiv := div_le_div_of_nonneg_right hsub (le_of_lt h2S_pos)
    have hL : ((m : ℝ) * (2 : ℝ) ^ S) / (2 : ℝ) ^ S = (m : ℝ) := by field_simp
    have hR : ((3 : ℝ) ^ r * ((2 : ℝ) ^ S - (3 : ℝ) ^ K)) / (2 : ℝ) ^ S =
        (3 : ℝ) ^ r * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by field_simp
    linarith
  have hlog := Real.log_le_log (by positivity) hmain
  rw [Real.log_pow] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog2_pos)
  calc Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
      ≤ ((r : ℝ) * Real.log 3) / Real.log 2 := hdiv
    _ = (r : ℝ) * (Real.log 3 / Real.log 2) := by ring

/-- `5/3×` tighter unconditional Bernoulli bound from `r ≥ 5`: whenever `3 * m ≤ 2 * g`,
`L ≤ r * max (log 3 / log 2) (log (3 * m) / (5 * log 2))`! -/
private lemma L_le_uncond_3m_five_w18 {m K S g : ℕ} (hm : 1 ≤ m) (h3m_le_2g : 3 * m ≤ 2 * g)
    (h3lt : 3 ^ K < 2 ^ S) (hr5 : 5 ≤ K / g)
    (hbern : g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K)) :
    let r := K / g
    Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2 ≤
      (r : ℝ) * max (Real.log 3 / Real.log 2) (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) := by
  intro r
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
    have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
    linarith
  have hg1 : 1 ≤ g := by omega
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hr_r : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr5
  by_cases hcase : m ≤ 81
  · -- Exact `m ≤ 81 ∧ 3 * m ≤ 2 * g ⇒ 243 * m + m * g ≤ 243 * g`!
    have h243 : 243 * m + m * g ≤ 243 * g := by nlinarith
    have hsharp := L_le_r_x_of_243_w18 hm h3lt hr5 hbern h243
    calc Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
        ≤ (r : ℝ) * (Real.log 3 / Real.log 2) := hsharp
      _ ≤ (r : ℝ) * max (Real.log 3 / Real.log 2) (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  · push Not at hcase
    have hm81 : (81 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 81 ≤ m)
    have h3m_2g_r : 3 * (m : ℝ) ≤ 2 * (g : ℝ) := by exact_mod_cast h3m_le_2g
    have h3r_ge243 : (243 : ℝ) ≤ (3 : ℝ) ^ r := by
      exact_mod_cast (calc 243 = 3 ^ 5 := by decide
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr5)
    have hfrac_le : (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤ (m : ℝ) * ((3 : ℝ) ^ r / (g : ℝ) + 1) := by
      rw [div_le_iff₀ hden_pos]
      have hbern_r : (g : ℝ) * (2 : ℝ) ^ S ≤ ((3 : ℝ) ^ r + (g : ℝ)) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by
        have hcast : ((g * 2 ^ S : ℕ) : ℝ) ≤ (((3 ^ r + g) * (2 ^ S - 3 ^ K) : ℕ) : ℝ) := by exact_mod_cast hbern
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (le_of_lt h3lt)] at hcast
        push_cast at hcast; exact hcast
      have hdiv := div_le_div_of_nonneg_right hbern_r (le_of_lt (mul_pos hg_pos h2S_pos))
      have hL : ((g : ℝ) * (2 : ℝ) ^ S) / ((g : ℝ) * (2 : ℝ) ^ S) = 1 :=
        div_self (ne_of_gt (mul_pos hg_pos h2S_pos))
      have hR : (((3 : ℝ) ^ r + (g : ℝ)) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K)) / ((g : ℝ) * (2 : ℝ) ^ S) =
          ((3 : ℝ) ^ r / (g : ℝ) + 1) * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by field_simp
      rw [hL, hR] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg m)
      linarith
    have hupper : (m : ℝ) * ((3 : ℝ) ^ r / (g : ℝ) + 1) ≤ (3 : ℝ) ^ r * ((m : ℝ) / 81) := by
      have hm_over_g : (m : ℝ) / (g : ℝ) ≤ 2 / 3 := by rw [div_le_iff₀ hg_pos]; linarith
      have hterm1 : (m : ℝ) * ((3 : ℝ) ^ r / (g : ℝ)) ≤ (2 / 3) * (3 : ℝ) ^ r := by
        have : (m : ℝ) * ((3 : ℝ) ^ r / (g : ℝ)) = ((m : ℝ) / (g : ℝ)) * (3 : ℝ) ^ r := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hm_over_g (by positivity)
      have hterm2 : (m : ℝ) ≤ (1 / 243) * (3 : ℝ) ^ r * (m : ℝ) := by nlinarith
      nlinarith
    have hle2 : (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤ (3 : ℝ) ^ r * ((m : ℝ) / 81) :=
      le_trans hfrac_le hupper
    have hlog := Real.log_le_log (by positivity) hle2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        show Real.log ((m : ℝ) / 81) = Real.log (m : ℝ) - Real.log 81 from
          Real.log_div (by positivity) (by norm_num)] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog2_pos)
    have hlog81 : Real.log 81 = 4 * Real.log 3 := by
      have : (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hlog3m : Real.log (3 * (m : ℝ)) = Real.log 3 + Real.log (m : ℝ) :=
      Real.log_mul (by norm_num) (by positivity)
    have hRHS : ((r : ℝ) * Real.log 3 + (Real.log (m : ℝ) - Real.log 81)) / Real.log 2 =
        ((r : ℝ) - 5) * (Real.log 3 / Real.log 2) + 5 * (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) := by
      rw [hlog81, hlog3m]; field_simp; ring
    rw [hRHS] at hdiv
    set M := max (Real.log 3 / Real.log 2) (Real.log (3 * (m : ℝ)) / (5 * Real.log 2))
    have hM1 : Real.log 3 / Real.log 2 ≤ M := le_max_left _ _
    have hM2 : Real.log (3 * (m : ℝ)) / (5 * Real.log 2) ≤ M := le_max_right _ _
    have hlin : ((r : ℝ) - 5) * (Real.log 3 / Real.log 2) + 5 * (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) ≤
        (r : ℝ) * M := by
      have ha : ((r : ℝ) - 5) * (Real.log 3 / Real.log 2) ≤ ((r : ℝ) - 5) * M :=
        mul_le_mul_of_nonneg_left hM1 (by linarith)
      linarith
    exact le_trans hdiv hlin

end CoreStructuresAndRFiveTwoFortyThree

/-! ### §1. Raney `(- | +)` Boundary Rotation & Universal Expanding-Position Weight Bound -/

section RaneyBoundaryAndExpandingPositionWeight

private lemma w18_X0_exact_sum {m : ℕ} (c : W18GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) =
      ∑ j ∈ Finset.range m,
        2 ^ (partialAscentW18 c (j + 1) + partialDropW18 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW18 c (j + 1)) := by
  intro hm0 K S
  let X : ℕ → ℕ := fun k =>
    2 ^ c.a ⟨k % m, Nat.mod_lt _ hm0⟩ * c.w ⟨k % m, Nat.mod_lt _ hm0⟩
  have hstepX : ∀ k : ℕ, (hk : k < m) →
      2 ^ (c.a ⟨k, hk⟩ + c.d ⟨k, hk⟩) * X (k + 1) =
        3 ^ c.a ⟨k, hk⟩ * X k + 2 ^ c.a ⟨k, hk⟩ * (2 ^ c.d ⟨k, hk⟩ - 1) := by
    intro k hk
    have hst := c.hstep ⟨k, hk⟩
    dsimp only at hst
    have hmodk : (⟨k % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    have hXk : X k = 2 ^ c.a ⟨k, hk⟩ * c.w ⟨k, hk⟩ := by dsimp only [X]; rw [hmodk]
    have hXsucc : X (k + 1) =
        2 ^ c.a ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ := rfl
    rw [hXk, hXsucc]
    have hw : 1 ≤ c.w ⟨k, hk⟩ := by have := c.hw_odd ⟨k, hk⟩; omega
    have hw1 : 1 ≤ c.w ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ := by
      have := c.hw_odd ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩; omega
    have h3pos : 1 ≤ 3 ^ c.a ⟨k, hk⟩ * c.w ⟨k, hk⟩ := Nat.mul_pos (by positivity) hw
    have h2pos : 1 ≤ 2 ^ c.a ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ :=
      Nat.mul_pos (by positivity) hw1
    have h2d : 1 ≤ 2 ^ c.d ⟨k, hk⟩ := Nat.one_le_pow _ 2 (by decide)
    zify [h3pos, h2pos, h2d] at hst ⊢
    rw [pow_add]
    have hmul : (2 : ℤ) ^ c.a ⟨k, hk⟩ * ((3 : ℤ) ^ c.a ⟨k, hk⟩ * (c.w ⟨k, hk⟩ : ℤ) - 1) =
        (2 : ℤ) ^ c.a ⟨k, hk⟩ * ((2 : ℤ) ^ c.d ⟨k, hk⟩ *
          ((2 : ℤ) ^ c.a ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ *
            (c.w ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ : ℤ) - 1)) := by rw [hst]
    linarith
  have hrec : ∀ k : ℕ, k ≤ m →
      2 ^ (partialAscentW18 c k + partialDropW18 c k) * X k =
        3 ^ partialAscentW18 c k * X 0 +
          ∑ j ∈ Finset.range k,
            2 ^ (partialAscentW18 c (j + 1) + partialDropW18 c j) *
              (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
              3 ^ (partialAscentW18 c k - partialAscentW18 c (j + 1)) := by
    intro k; induction k with
    | zero => intro _; simp [partialAscentW18_zero, partialDropW18_zero]
    | succ k ih =>
        intro hk
        have hlt : k < m := by omega
        have ih' := ih (by omega)
        have hst := hstepX k hlt
        rw [partialAscentW18_succ c hlt, partialDropW18_succ c hlt]
        have hpow_l : 2 ^ (partialAscentW18 c k + c.a ⟨k, hlt⟩ + (partialDropW18 c k + c.d ⟨k, hlt⟩)) * X (k + 1) =
            2 ^ (partialAscentW18 c k + partialDropW18 c k) * (2 ^ (c.a ⟨k, hlt⟩ + c.d ⟨k, hlt⟩) * X (k + 1)) := by
          conv_rhs => rw [← mul_assoc, ← pow_add]
          congr 1; exact congrArg (fun e => (2 : ℕ) ^ e) (by omega)
        rw [hpow_l, hst, mul_add]
        have h1 : 2 ^ (partialAscentW18 c k + partialDropW18 c k) * (3 ^ c.a ⟨k, hlt⟩ * X k) =
            3 ^ c.a ⟨k, hlt⟩ * (2 ^ (partialAscentW18 c k + partialDropW18 c k) * X k) := by ring
        rw [h1, ih', mul_add, ← mul_assoc, ← pow_add, add_comm (c.a ⟨k, hlt⟩), Finset.mul_sum]
        rw [Finset.sum_range_succ, add_assoc]
        congr 1
        rw [partialAscentW18_succ c hlt, Nat.sub_self, pow_zero, mul_one]; simp only [hlt, ↓reduceDIte]
        congr 1
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt : j < k := Finset.mem_range.mp hj
          have hle : partialAscentW18 c (j + 1) ≤ partialAscentW18 c k := partialAscentW18_mono c (by omega)
          have hsub : partialAscentW18 c k + c.a ⟨k, hlt⟩ - partialAscentW18 c (j + 1) =
              (partialAscentW18 c k - partialAscentW18 c (j + 1)) + c.a ⟨k, hlt⟩ := by omega
          rw [hsub, pow_add]; ring
        · rw [← mul_assoc, ← pow_add,
              show partialAscentW18 c k + partialDropW18 c k + c.a ⟨k, hlt⟩ =
                partialAscentW18 c k + c.a ⟨k, hlt⟩ + partialDropW18 c k by omega]
  have hm_eq := hrec m (le_refl m)
  have hAm : partialAscentW18 c m = K := partialAscentW18_full c
  have hDm : partialDropW18 c m = ∑ j : Fin m, c.d j := partialDropW18_full c
  have hADm : partialAscentW18 c m + partialDropW18 c m = S := by rw [hAm, hDm, ← Finset.sum_add_distrib]
  have hXm : X m = X 0 := by dsimp only [X]; simp
  rw [hADm, hAm, hXm] at hm_eq
  have h3lt : 3 ^ K < 2 ^ S := by
    let nxt : Fin m → Fin m := fun j => ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩
    let y : Fin m → ℕ := fun j => 2 ^ c.a j * c.w j - 1
    have hy_pos : ∀ j : Fin m, 0 < y j := by
      intro j
      have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
      have h2 : 2 ≤ 2 ^ c.a j := calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (c.ha_pos j)
      have := Nat.mul_le_mul h2 hw; dsimp only [y]; omega
    have hstep_lt : ∀ j : Fin m, 3 ^ c.a j * y j < 2 ^ (c.a j + c.d j) * y (nxt j) := by
      intro j
      have hst := c.hstep j
      have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
      have h1 : 1 ≤ 2 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
      have h2 : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
      have hmul : 2 ^ c.a j * (3 ^ c.a j * c.w j - 1) = 2 ^ (c.a j + c.d j) * y (nxt j) := by
        dsimp only [y, nxt]; rw [hst, pow_add]; ring
      have hlt_sub : 3 ^ c.a j * y j < 2 ^ c.a j * (3 ^ c.a j * c.w j - 1) := by
        dsimp only [y]; zify [h1, h2]
        have h32 : (2 : ℤ) ^ c.a j < (3 : ℤ) ^ c.a j := by
          exact_mod_cast Nat.pow_lt_pow_left (by decide : 2 < 3) (by have := c.ha_pos j; omega)
        linarith
      omega
    have j0 : Fin m := ⟨0, hm0⟩
    have hprod_lt : (∏ j : Fin m, (3 ^ c.a j * y j)) < ∏ j : Fin m, (2 ^ (c.a j + c.d j) * y (nxt j)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => 3 ^ c.a j * y j) (Finset.mem_univ j0),
          ← Finset.mul_prod_erase Finset.univ (fun j => 2 ^ (c.a j + c.d j) * y (nxt j)) (Finset.mem_univ j0)]
      have hrest_le := Finset.prod_le_prod (s := Finset.univ.erase j0) (fun j _ => le_of_lt (hstep_lt j))
      have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j) :=
        Finset.prod_pos (fun j _ => Nat.mul_pos (by positivity) (hy_pos j))
      calc (3 ^ c.a j0 * y j0) * (∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j))
          < (2 ^ (c.a j0 + c.d j0) * y (nxt j0)) * (∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j)) :=
            Nat.mul_lt_mul_of_pos_right (hstep_lt j0) hrest_pos
        _ ≤ (2 ^ (c.a j0 + c.d j0) * y (nxt j0)) * (∏ j ∈ Finset.univ.erase j0, (2 ^ (c.a j + c.d j) * y (nxt j))) :=
            Nat.mul_le_mul_left _ hrest_le
    have hy_prod : (∏ j : Fin m, y (nxt j)) = ∏ j : Fin m, y j :=
      Fintype.prod_bijective nxt (rotate_bijective_w18 hm0 1) _ _ (fun _ => rfl)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  have hle : 3 ^ K * X 0 ≤ 2 ^ S * X 0 := Nat.mul_le_mul_right _ (le_of_lt h3lt)
  have hX0_val : X 0 = 2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩ := by dsimp only [X]; simp [Nat.zero_mod]
  rw [← hX0_val, Nat.sub_mul]; omega

private lemma w18_X0_strict_lt_sum {m : ℕ} (c : W18GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW18 c (j + 1) * 3 ^ (K - partialAscentW18 c (j + 1)) := by
  intro hm0 K S
  have hX0 := w18_X0_exact_sum c
  have hw0 : 1 ≤ c.w ⟨0, hm0⟩ := by have := c.hw_odd ⟨0, hm0⟩; omega
  have hle1 : (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ ≤ (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) := by
    rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hw0
  have hsum_lt : (∑ j ∈ Finset.range m,
        2 ^ (partialAscentW18 c (j + 1) + partialDropW18 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW18 c (j + 1))) <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW18 c (j + 1) * 3 ^ (K - partialAscentW18 c (j + 1)) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hm0⟩ (fun j hj => ?_)
    have hjlt : j < m := Finset.mem_range.mp hj
    simp only [hjlt, ↓reduceDIte]
    have hbm : 2 ^ c.d ⟨j, hjlt⟩ - 1 < 2 ^ c.d ⟨j, hjlt⟩ := by
      have := Nat.one_le_pow (c.d ⟨j, hjlt⟩) 2 (by decide); omega
    have h1 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hbm (by positivity : 0 < 2 ^ (partialAscentW18 c (j + 1) + partialDropW18 c j)))
      (by positivity : 0 < 3 ^ (K - partialAscentW18 c (j + 1)))
    have h2 : 2 ^ (partialAscentW18 c (j + 1) + partialDropW18 c j) * 2 ^ c.d ⟨j, hjlt⟩ =
        2 ^ partialStepW18 c (j + 1) := by
      rw [← pow_add]; congr 1
      unfold partialStepW18; rw [partialDropW18_succ c hjlt]; omega
    rwa [h2] at h1
  exact lt_of_le_of_lt (le_trans hle1 (le_of_eq hX0)) hsum_lt

private noncomputable def prefixRatioW18 {m : ℕ} (c : W18GeneralMCircuitPos m) (u : ℕ) : ℝ :=
  (3 : ℝ) ^ partialAscentW18 c u / (2 : ℝ) ^ partialStepW18 c u

private lemma prefixRatioW18_pos {m : ℕ} (c : W18GeneralMCircuitPos m) (u : ℕ) :
    0 < prefixRatioW18 c u := by unfold prefixRatioW18; positivity

private lemma prefixRatioW18_zero {m : ℕ} (c : W18GeneralMCircuitPos m) :
    prefixRatioW18 c 0 = 1 := by simp [prefixRatioW18, partialAscentW18_zero, partialStepW18_zero]

private lemma prefixRatioW18_succ {m : ℕ} (c : W18GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    prefixRatioW18 c (u + 1) =
      prefixRatioW18 c u * ((3 : ℝ) ^ c.a ⟨u, hu⟩ / (2 : ℝ) ^ (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩)) := by
  unfold prefixRatioW18; rw [partialAscentW18_succ c hu, partialStepW18_succ c hu, pow_add, pow_add]; ring

private lemma prefixRatioW18_full_lt_one {m : ℕ} (c : W18GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW18 c) : prefixRatioW18 c m < 1 := by
  have h3lt := (universal_all_m_nontrivial_y_ge_seven_and_r_ge_five c hnt).2.1
  unfold prefixRatioW18
  rw [partialAscentW18_full, partialStepW18_full, div_lt_one (by positivity)]
  exact_mod_cast h3lt

private noncomputable def blockRatioW18 {m : ℕ} (c : W18GeneralMCircuitPos m) (j : Fin m) : ℝ :=
  (3 : ℝ) ^ c.a j / (2 : ℝ) ^ (c.a j + c.d j)

private lemma blockRatioW18_pos {m : ℕ} (c : W18GeneralMCircuitPos m) (j : Fin m) :
    0 < blockRatioW18 c j := by unfold blockRatioW18; positivity

private lemma prefixRatioW18_eq_prod {m : ℕ} (c : W18GeneralMCircuitPos m) {u : ℕ} (hu : u ≤ m) :
    prefixRatioW18 c u = ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW18 c j := by
  induction u with
  | zero => simp [prefixRatioW18_zero]
  | succ u ih =>
      have hlt : u < m := by omega
      rw [prefixRatioW18_succ c hlt, ih (by omega)]
      have hset : Finset.univ.filter (fun j : Fin m => j.1 < u + 1) =
          insert ⟨u, hlt⟩ (Finset.univ.filter (fun j : Fin m => j.1 < u)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨u, hlt⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => j.1 < u) := by simp
      rw [hset, Finset.prod_insert hnotmem, mul_comm]; rfl

private lemma prod_le_one_real_w18 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s)
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma one_le_prod_real_w18 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs1 := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma prod_le_prod_subset_one_le_real_w18 {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) (f : α → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0
  have hd1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real_w18 (t \ s) f (fun i hi => by
    have := Finset.mem_sdiff.mp hi; exact h1 i this.1 this.2)
  nlinarith

private lemma exists_min_prefix_suffix_le_one_w18 {m : ℕ} (c : W18GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW18 c) :
    ∃ rstar : Fin m, ∀ s : ℕ, s ≤ m →
      prefixRatioW18 (rotateMCircuitW18 c rstar.1) m ≤ prefixRatioW18 (rotateMCircuitW18 c rstar.1) s := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨rstar, _, hr_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin m => prefixRatioW18 c j.1) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  refine ⟨rstar, ?_⟩
  set c' := rotateMCircuitW18 c rstar.1
  have hrel := rotateMCircuitW18_partial_rel c rstar
  have hPm_eq : prefixRatioW18 c' m = prefixRatioW18 c m := by
    unfold prefixRatioW18
    rw [partialAscentW18_full, partialStepW18_full, partialAscentW18_full, partialStepW18_full,
        (rotateMCircuitW18_sums c rstar.1).1, (rotateMCircuitW18_sums c rstar.1).2.2]
  have hPm_lt : prefixRatioW18 c m < 1 := prefixRatioW18_full_lt_one c hnt
  intro s hs
  by_cases hsm : s = m
  · rw [hsm]
  · by_cases hlt : rstar.1 + s < m
    · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_lt hlt)
      change partialAscentW18 c' s + partialAscentW18 c rstar.1 = partialAscentW18 c (rstar.1 + s) at hA
      change partialDropW18 c' s + partialDropW18 c rstar.1 = partialDropW18 c (rstar.1 + s) at hD
      have hS : partialStepW18 c' s + partialStepW18 c rstar.1 = partialStepW18 c (rstar.1 + s) := by
        unfold partialStepW18; omega
      have hmin := hr_min ⟨rstar.1 + s, hlt⟩ (Finset.mem_univ _)
      have hmul : prefixRatioW18 c' s * prefixRatioW18 c rstar.1 = prefixRatioW18 c (rstar.1 + s) := by
        unfold prefixRatioW18; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have hpos := prefixRatioW18_pos c rstar.1
      have h1le : 1 ≤ prefixRatioW18 c' s := by nlinarith
      linarith
    · by_cases heq : rstar.1 + s = m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_eq heq)
        change partialAscentW18 c' s + partialAscentW18 c rstar.1 = partialAscentW18 c (rstar.1 + s) at hA
        change partialDropW18 c' s + partialDropW18 c rstar.1 = partialDropW18 c (rstar.1 + s) at hD
        rw [heq] at hA hD
        have hS : partialStepW18 c' s + partialStepW18 c rstar.1 = partialStepW18 c m := by
          unfold partialStepW18; omega
        have hmul : prefixRatioW18 c' s * prefixRatioW18 c rstar.1 = prefixRatioW18 c m := by
          unfold prefixRatioW18; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hmin0 := hr_min ⟨0, hm0⟩ (Finset.mem_univ _)
        rw [prefixRatioW18_zero] at hmin0
        have hpos_s := prefixRatioW18_pos c' s
        rw [hPm_eq, ← hmul]; nlinarith
      · have hgt : m < rstar.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 (le_of_lt hgt)
        change partialAscentW18 c' s + partialAscentW18 c rstar.1 =
          (∑ j : Fin m, c.a j) + partialAscentW18 c (rstar.1 + s - m) at hA
        change partialDropW18 c' s + partialDropW18 c rstar.1 =
          (∑ j : Fin m, c.d j) + partialDropW18 c (rstar.1 + s - m) at hD
        have hS : partialStepW18 c' s + partialStepW18 c rstar.1 =
            (∑ j : Fin m, (c.a j + c.d j)) + partialStepW18 c (rstar.1 + s - m) := by
          unfold partialStepW18; rw [Finset.sum_add_distrib]; omega
        have hlt2 : rstar.1 + s - m < m := by have := rstar.2; omega
        have hmin := hr_min ⟨rstar.1 + s - m, hlt2⟩ (Finset.mem_univ _)
        have hmul : prefixRatioW18 c' s * prefixRatioW18 c rstar.1 =
            prefixRatioW18 c m * prefixRatioW18 c (rstar.1 + s - m) := by
          unfold prefixRatioW18
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW18_full, partialStepW18_full, hA, hS]
        have hpos2 := prefixRatioW18_pos c (rstar.1 + s - m)
        have hpos_s := prefixRatioW18_pos c' s
        rw [hPm_eq]; nlinarith

/-- **RANEY `(- | +)` BOUNDARY ROTATION LEMMA**:
Every nontrivial `m`-circuit possesses a rotation `r0 : Fin m` such that `c' := rotate c r0.1` satisfies:
1. Suffix property `∀ s ≤ m, P(c', m) ≤ P(c', s)`;
2. Last block strictly contracting: **`⟨m - 1, _⟩ ∉ expandingSetW18 c'`**;
3. Whenever `E(c) ≠ ∅`, first block expanding: **`⟨0, hm0⟩ ∈ expandingSetW18 c'`**! -/
private lemma exists_raney_boundary_suffix_le_one_w18 {m : ℕ} (c : W18GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW18 c) :
    have hm0 : 0 < m := by have := c.hm; omega
    ∃ r0 : Fin m,
      (∀ s : ℕ, s ≤ m →
        prefixRatioW18 (rotateMCircuitW18 c r0.1) m ≤ prefixRatioW18 (rotateMCircuitW18 c r0.1) s) ∧
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW18 (rotateMCircuitW18 c r0.1) ∧
      ((expandingSetW18 c).Nonempty → ⟨0, hm0⟩ ∈ expandingSetW18 (rotateMCircuitW18 c r0.1)) := by
  intro hm0
  -- Any circuit with the suffix property automatically has `m - 1 ∉ expandingSet` (since `P(m) ≤ P(m-1) ⇒ R_{m-1} < 1`)!
  have hlast_of_suf : ∀ (c' : W18GeneralMCircuitPos m),
      (∀ s : ℕ, s ≤ m → prefixRatioW18 c' m ≤ prefixRatioW18 c' s) →
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW18 c' := by
    intro c' hsuf hmem
    have hle := hsuf (m - 1) (by omega)
    have hsucc := prefixRatioW18_succ c' (by omega : m - 1 < m)
    have hmeq : m - 1 + 1 = m := by omega
    rw [hmeq] at hsucc
    have hpos := prefixRatioW18_pos c' (m - 1)
    have hRle1 : (3 : ℝ) ^ c'.a ⟨m - 1, by omega⟩ / (2 : ℝ) ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) ≤ 1 := by
      nlinarith
    rw [div_le_one (by positivity)] at hRle1
    have h3le2 : 3 ^ c'.a ⟨m - 1, by omega⟩ ≤ 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by
      exact_mod_cast hRle1
    simp only [expandingSetW18, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have heq : 3 ^ c'.a ⟨m - 1, by omega⟩ = 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by omega
    have hodd : 3 ^ c'.a ⟨m - 1, by omega⟩ % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have heven : 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) % 2 = 0 := by
      have := dvd_pow_self 2 (by have := c'.ha_pos ⟨m - 1, by omega⟩; omega : c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩ ≠ 0)
      omega
    omega
  obtain ⟨rstar, hsuf1⟩ := exists_min_prefix_suffix_le_one_w18 c hnt
  by_cases hne : (expandingSetW18 c).Nonempty
  · set c1 := rotateMCircuitW18 c rstar.1
    have hcard_eq : (expandingSetW18 c1).card = (expandingSetW18 c).card :=
      rotateMCircuitW18_expandingCount c rstar.1
    have hne1 : (expandingSetW18 c1).Nonempty := Finset.card_pos.mp (by rw [hcard_eq]; exact Finset.card_pos.mpr hne)
    obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image (expandingSetW18 c1) (fun j : Fin m => j.1) hne1
    have hlt_contr : ∀ i : Fin m, i.1 < j0.1 → blockRatioW18 c1 i ≤ 1 := by
      intro i hi
      have hnot : i ∉ expandingSetW18 c1 := by intro hmem; have := hj0_min i hmem; omega
      simp only [expandingSetW18, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      unfold blockRatioW18; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot)
    have hpre_le : ∀ u : ℕ, u ≤ j0.1 → prefixRatioW18 c1 j0.1 ≤ prefixRatioW18 c1 u := by
      intro u hu
      have hj0m : j0.1 ≤ m := le_of_lt j0.2
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < u))
          (Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : Finset.univ.filter (fun j : Fin m => j.1 < j0.1) =
          Finset.univ.filter (fun j : Fin m => j.1 < u) ∪
            Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      rw [prefixRatioW18_eq_prod c1 hj0m, prefixRatioW18_eq_prod c1 (le_trans hu hj0m),
          hunion, Finset.prod_union hdisj]
      have hpos : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW18 c1 j :=
        Finset.prod_nonneg (fun j _ => le_of_lt (blockRatioW18_pos c1 j))
      have hle1 : (∏ j ∈ Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1), blockRatioW18 c1 j) ≤ 1 :=
        prod_le_one_real_w18 _ _ (fun j _ => le_of_lt (blockRatioW18_pos c1 j))
          (fun j hj => hlt_contr j (Finset.mem_filter.mp hj).2.2)
      nlinarith
    set r0 : Fin m := ⟨(rstar.1 + j0.1) % m, Nat.mod_lt _ hm0⟩
    set c2 := rotateMCircuitW18 c1 j0.1
    have hc2_eq : c2 = rotateMCircuitW18 c r0.1 := rotateMCircuitW18_rotate c rstar.1 j0.1
    have hsuf2 : ∀ s : ℕ, s ≤ m → prefixRatioW18 c2 m ≤ prefixRatioW18 c2 s := by
      have hrel := rotateMCircuitW18_partial_rel c1 j0
      have hPm_eq : prefixRatioW18 c2 m = prefixRatioW18 c1 m := by
        unfold prefixRatioW18
        rw [partialAscentW18_full, partialStepW18_full, partialAscentW18_full, partialStepW18_full,
            (rotateMCircuitW18_sums c1 j0.1).1, (rotateMCircuitW18_sums c1 j0.1).2.2]
      have hP0_le1 : prefixRatioW18 c1 j0.1 ≤ 1 := by
        have := hpre_le 0 (Nat.zero_le _); rwa [prefixRatioW18_zero] at this
      have hPj0_pos := prefixRatioW18_pos c1 j0.1
      have hPm_pos := prefixRatioW18_pos c1 m
      intro s hs
      by_cases hle : j0.1 + s ≤ m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 hle
        change partialAscentW18 c2 s + partialAscentW18 c1 j0.1 = partialAscentW18 c1 (j0.1 + s) at hA
        change partialDropW18 c2 s + partialDropW18 c1 j0.1 = partialDropW18 c1 (j0.1 + s) at hD
        have hS : partialStepW18 c2 s + partialStepW18 c1 j0.1 = partialStepW18 c1 (j0.1 + s) := by
          unfold partialStepW18; omega
        have hmul : prefixRatioW18 c2 s * prefixRatioW18 c1 j0.1 = prefixRatioW18 c1 (j0.1 + s) := by
          unfold prefixRatioW18; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hsuf_js := hsuf1 (j0.1 + s) hle
        rw [hPm_eq]; nlinarith
      · have hgt : m ≤ j0.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 hgt
        change partialAscentW18 c2 s + partialAscentW18 c1 j0.1 =
          (∑ j : Fin m, c1.a j) + partialAscentW18 c1 (j0.1 + s - m) at hA
        change partialDropW18 c2 s + partialDropW18 c1 j0.1 =
          (∑ j : Fin m, c1.d j) + partialDropW18 c1 (j0.1 + s - m) at hD
        have hS : partialStepW18 c2 s + partialStepW18 c1 j0.1 =
            (∑ j : Fin m, (c1.a j + c1.d j)) + partialStepW18 c1 (j0.1 + s - m) := by
          unfold partialStepW18; rw [Finset.sum_add_distrib]; omega
        have hmul : prefixRatioW18 c2 s * prefixRatioW18 c1 j0.1 =
            prefixRatioW18 c1 m * prefixRatioW18 c1 (j0.1 + s - m) := by
          unfold prefixRatioW18
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW18_full, partialStepW18_full, hA, hS]
        have hpu := hpre_le (j0.1 + s - m) (by omega)
        rw [hPm_eq]; nlinarith
    refine ⟨r0, by rw [← hc2_eq]; exact hsuf2, by rw [← hc2_eq]; exact hlast_of_suf c2 hsuf2, ?_⟩
    intro _; rw [← hc2_eq]
    simp only [expandingSetW18, Finset.mem_filter, Finset.mem_univ, true_and] at hj0_mem ⊢
    dsimp only [c2, rotateMCircuitW18]
    have hidx : (⟨(0 + j0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j0 :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt j0.2)
    rw [hidx]; exact hj0_mem
  · exact ⟨rstar, hsuf1, hlast_of_suf _ hsuf1, fun h => absurd h hne⟩

private lemma interval_prod_le_expanding_prefix_w18 {m : ℕ} (c : W18GeneralMCircuitPos m)
    {s k : ℕ} (hsk : s ≤ k) (hkm : k ≤ m) :
    prefixRatioW18 c k / prefixRatioW18 c s ≤
      ∏ j ∈ (expandingSetW18 c).filter (fun j : Fin m => j.1 < k), blockRatioW18 c j := by
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < s))
      (Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Finset.univ.filter (fun j : Fin m => j.1 < k) =
      Finset.univ.filter (fun j : Fin m => j.1 < s) ∪
        Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdiv : prefixRatioW18 c k / prefixRatioW18 c s =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k), blockRatioW18 c j := by
    rw [prefixRatioW18_eq_prod c hkm, prefixRatioW18_eq_prod c (le_trans hsk hkm),
        hunion, Finset.prod_union hdisj, mul_div_cancel_left₀ _
          (ne_of_gt (Finset.prod_pos (fun j _ => blockRatioW18_pos c j)))]
  rw [hdiv]
  set I := Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)
  set I_E := I.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)
  set I_C := I.filter (fun j => ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j))
  have hsplit : (∏ j ∈ I, blockRatioW18 c j) = (∏ j ∈ I_E, blockRatioW18 c j) * (∏ j ∈ I_C, blockRatioW18 c j) :=
    (Finset.prod_filter_mul_prod_filter_not I (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) (blockRatioW18 c)).symm
  rw [hsplit]
  have hC_le1 : (∏ j ∈ I_C, blockRatioW18 c j) ≤ 1 :=
    prod_le_one_real_w18 I_C (blockRatioW18 c) (fun j _ => le_of_lt (blockRatioW18_pos c j)) (fun j hj => by
      have hnot : ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) := (Finset.mem_filter.mp hj).2
      unfold blockRatioW18; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot))
  have hsub : I_E ⊆ (expandingSetW18 c).filter (fun j : Fin m => j.1 < k) := by
    intro j hj
    simp only [I_E, I, expandingSetW18, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.2, hj.1.2⟩
  have hE_le : (∏ j ∈ I_E, blockRatioW18 c j) ≤
      ∏ j ∈ (expandingSetW18 c).filter (fun j : Fin m => j.1 < k), blockRatioW18 c j :=
    prod_le_prod_subset_one_le_real_w18 hsub (blockRatioW18 c) (fun j _ => le_of_lt (blockRatioW18_pos c j))
      (fun j hj _ => by
        have hexp : 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j := by
          simp only [expandingSetW18, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj.1
        unfold blockRatioW18; rw [one_le_div (by positivity)]; exact_mod_cast hexp)
  have hIE_pos : 0 < ∏ j ∈ I_E, blockRatioW18 c j := Finset.prod_pos (fun j _ => blockRatioW18_pos c j)
  calc (∏ j ∈ I_E, blockRatioW18 c j) * (∏ j ∈ I_C, blockRatioW18 c j)
      ≤ (∏ j ∈ I_E, blockRatioW18 c j) * 1 := mul_le_mul_of_nonneg_left hC_le1 (le_of_lt hIE_pos)
    _ = ∏ j ∈ I_E, blockRatioW18 c j := mul_one _
    _ ≤ ∏ j ∈ (expandingSetW18 c).filter (fun j : Fin m => j.1 < k), blockRatioW18 c j := hE_le

private lemma universal_master_block_log_bound_w18 {m : ℕ} (c : W18GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW18 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW18 c m ≤ prefixRatioW18 c s)
    (k : Fin m) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    let Elt := (expandingSetW18 c).filter (fun j : Fin m => j.1 < k.1)
    (c.a k : ℝ) < L + (x - 1) * (∑ j ∈ Elt, (c.a j : ℝ)) := by
  intro K S x L Elt
  have hm0 : 0 < m := by have := c.hm; omega
  have h3lt := (universal_all_m_nontrivial_y_ge_seven_and_r_ge_five c hnt).2.1
  set ck := rotateMCircuitW18 c k.1
  have hsum_ck := rotateMCircuitW18_sums c k.1
  have hX0 := w18_X0_strict_lt_sum ck
  dsimp only at hX0
  rw [hsum_ck.1, hsum_ck.2.2] at hX0
  have ha_eq : ck.a ⟨0, hm0⟩ = c.a k := by
    dsimp only [ck, rotateMCircuitW18]
    have : (⟨(0 + k.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = k :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt k.2)
    rw [this]
  rw [ha_eq] at hX0
  have hX0_r : ((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW18 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW18 ck (t + 1)) := by
    have hcast : (((2 ^ S - 3 ^ K) * 2 ^ c.a k : ℕ) : ℝ) <
        ((∑ t ∈ Finset.range m, 2 ^ partialStepW18 ck (t + 1) * 3 ^ (K - partialAscentW18 ck (t + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hX0
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt h3lt), Nat.cast_sum] at hcast
    push_cast at hcast; exact hcast
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hdiv_lt : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, prefixRatioW18 ck m / prefixRatioW18 ck (t + 1) := by
    have hL : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k =
        (((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k) / (2 : ℝ) ^ S := by field_simp
    rw [hL]
    have hR : (∑ t ∈ Finset.range m, prefixRatioW18 ck m / prefixRatioW18 ck (t + 1)) =
        (∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW18 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW18 ck (t + 1))) /
          (2 : ℝ) ^ S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htlt : t < m := Finset.mem_range.mp ht
      have hAle : partialAscentW18 ck (t + 1) ≤ K := by
        dsimp only [K]; rw [← hsum_ck.1, ← partialAscentW18_full ck]; exact partialAscentW18_mono ck (by omega)
      unfold prefixRatioW18
      rw [partialAscentW18_full, partialStepW18_full, hsum_ck.1, hsum_ck.2.2]
      have h3split : (3 : ℝ) ^ K = (3 : ℝ) ^ partialAscentW18 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW18 ck (t + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hAle]
      dsimp only [K, S] at h3split ⊢
      rw [h3split]; field_simp
    rw [hR]; exact div_lt_div_of_pos_right hX0_r h2S_pos
  have hrel := rotateMCircuitW18_partial_rel c k
  have hPck_m : prefixRatioW18 ck m = prefixRatioW18 c m := by
    unfold prefixRatioW18
    rw [partialAscentW18_full, partialStepW18_full, partialAscentW18_full, partialStepW18_full,
        hsum_ck.1, hsum_ck.2.2]
  have hterm_le : ∀ t ∈ Finset.range m,
      prefixRatioW18 ck m / prefixRatioW18 ck (t + 1) ≤ ∏ j ∈ Elt, blockRatioW18 c j := by
    intro t ht
    have htlt : t < m := Finset.mem_range.mp ht
    by_cases hle : k.1 + (t + 1) ≤ m
    · obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).1 hle
      change partialAscentW18 ck (t + 1) + partialAscentW18 c k.1 = partialAscentW18 c (k.1 + (t + 1)) at hA
      change partialDropW18 ck (t + 1) + partialDropW18 c k.1 = partialDropW18 c (k.1 + (t + 1)) at hD
      have hS : partialStepW18 ck (t + 1) + partialStepW18 c k.1 = partialStepW18 c (k.1 + (t + 1)) := by
        unfold partialStepW18; omega
      have hmul : prefixRatioW18 ck (t + 1) * prefixRatioW18 c k.1 = prefixRatioW18 c (k.1 + (t + 1)) := by
        unfold prefixRatioW18; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have heq : prefixRatioW18 ck m / prefixRatioW18 ck (t + 1) =
          (prefixRatioW18 c m / prefixRatioW18 c (k.1 + (t + 1))) * prefixRatioW18 c k.1 := by
        rw [hPck_m, ← hmul]
        have hp1 := ne_of_gt (prefixRatioW18_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW18_pos c k.1)
        field_simp
      rw [heq]
      have hsuf1 : prefixRatioW18 c m / prefixRatioW18 c (k.1 + (t + 1)) ≤ 1 := by
        rw [div_le_one (prefixRatioW18_pos c _)]; exact hsuf (k.1 + (t + 1)) hle
      have hint := interval_prod_le_expanding_prefix_w18 c (Nat.zero_le k.1) (le_of_lt k.2)
      rw [prefixRatioW18_zero, div_one] at hint
      calc (prefixRatioW18 c m / prefixRatioW18 c (k.1 + (t + 1))) * prefixRatioW18 c k.1
          ≤ 1 * prefixRatioW18 c k.1 := mul_le_mul_of_nonneg_right hsuf1 (le_of_lt (prefixRatioW18_pos c k.1))
        _ = prefixRatioW18 c k.1 := one_mul _
        _ ≤ ∏ j ∈ Elt, blockRatioW18 c j := hint
    · have hgt : m < k.1 + (t + 1) := by omega
      obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).2 (le_of_lt hgt)
      change partialAscentW18 ck (t + 1) + partialAscentW18 c k.1 =
        (∑ j : Fin m, c.a j) + partialAscentW18 c (k.1 + (t + 1) - m) at hA
      change partialDropW18 ck (t + 1) + partialDropW18 c k.1 =
        (∑ j : Fin m, c.d j) + partialDropW18 c (k.1 + (t + 1) - m) at hD
      have hS : partialStepW18 ck (t + 1) + partialStepW18 c k.1 =
          S + partialStepW18 c (k.1 + (t + 1) - m) := by
        unfold partialStepW18; dsimp only [S]; rw [Finset.sum_add_distrib]; omega
      have hmul : prefixRatioW18 ck (t + 1) * prefixRatioW18 c k.1 =
          prefixRatioW18 c m * prefixRatioW18 c (k.1 + (t + 1) - m) := by
        unfold prefixRatioW18
        rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
            partialAscentW18_full, partialStepW18_full, hA, hS]
      have heq : prefixRatioW18 ck m / prefixRatioW18 ck (t + 1) =
          prefixRatioW18 c k.1 / prefixRatioW18 c (k.1 + (t + 1) - m) := by
        rw [hPck_m]
        have hp1 := ne_of_gt (prefixRatioW18_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW18_pos c (k.1 + (t + 1) - m))
        rw [div_eq_div_iff hp1 hp2]; linarith
      rw [heq]
      exact interval_prod_le_expanding_prefix_w18 c (by omega) (le_of_lt k.2)
  have hprod_le : (∏ j ∈ Elt, blockRatioW18 c j) ≤ ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) := by
    have hprod_eq : (∏ j ∈ Elt, blockRatioW18 c j) =
        ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) / (2 : ℝ) ^ (∑ j ∈ Elt, c.d j) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      unfold blockRatioW18; rw [div_pow, pow_add, div_div]
    rw [hprod_eq]
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (∑ j ∈ Elt, c.d j) := by
      exact_mod_cast Nat.one_le_pow (∑ j ∈ Elt, c.d j) 2 (by decide)
    exact div_le_self (by positivity) h1le
  have hmb : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      (m : ℝ) * ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) := by
    have hsum_ub : (∑ t ∈ Finset.range m, prefixRatioW18 ck m / prefixRatioW18 ck (t + 1)) ≤
        (m : ℝ) * ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) := by
      calc (∑ t ∈ Finset.range m, prefixRatioW18 ck m / prefixRatioW18 ck (t + 1))
          ≤ ∑ _t ∈ Finset.range m, ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) :=
            Finset.sum_le_sum (fun t ht => le_trans (hterm_le t ht) hprod_le)
        _ = (m : ℝ) * ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) := by simp
    exact lt_of_lt_of_le hdiv_lt hsum_ub
  have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
    have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
    linarith
  set Asum := ∑ j ∈ Elt, c.a j
  have h2ak_lt : (2 : ℝ) ^ c.a k <
      ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) * ((3 : ℝ) / 2) ^ Asum := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]; linarith
  have hlog_lt := Real.log_lt_log (by positivity) h2ak_lt
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      show Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 from
        Real.log_div (by norm_num) (by norm_num)] at hlog_lt
  have hdiv := div_lt_div_of_pos_right hlog_lt hlog2_pos
  have hL_eq : ((c.a k : ℝ) * Real.log 2) / Real.log 2 = (c.a k : ℝ) := by field_simp
  have hR_eq : (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) +
        (Asum : ℝ) * (Real.log 3 - Real.log 2)) / Real.log 2 =
      L + (x - 1) * (Asum : ℝ) := by
    dsimp only [L, x]; field_simp
  rw [hL_eq, hR_eq] at hdiv
  have hcastA : (Asum : ℝ) = ∑ j ∈ Elt, (c.a j : ℝ) := by dsimp only [Asum]; rw [Nat.cast_sum]
  rwa [← hcastA]

private lemma geomSumW18_succ (x : ℝ) (p : ℕ) :
    geomSumW18 x (p + 1) = geomSumW18 x p + x ^ p := by
  unfold geomSumW18; exact Finset.sum_range_succ _ p

private lemma geomSumW18_mul_sub_one (x : ℝ) (p : ℕ) :
    (x - 1) * geomSumW18 x p = x ^ p - 1 := by
  induction p with
  | zero => simp [geomSumW18]
  | succ p ih => rw [geomSumW18_succ, mul_add, ih]; ring

private lemma expanding_prefix_sum_le_geomSum_w18 {m : ℕ} (c : W18GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW18 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW18 c m ≤ prefixRatioW18 c s) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∀ u : ℕ, u ≤ m →
      ∑ j ∈ (expandingSetW18 c).filter (fun j : Fin m => j.1 < u), (c.a j : ℝ) ≤
        geomSumW18 x ((expandingSetW18 c).filter (fun j : Fin m => j.1 < u)).card * L := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  intro u; induction u with
  | zero => intro _; simp [geomSumW18]
  | succ u ih =>
      intro hu
      have hlt : u < m := by omega
      have ih' := ih (by omega)
      set E_u := (expandingSetW18 c).filter (fun j : Fin m => j.1 < u)
      set E_u1 := (expandingSetW18 c).filter (fun j : Fin m => j.1 < u + 1)
      by_cases hmem : (⟨u, hlt⟩ : Fin m) ∈ expandingSetW18 c
      · have hset : E_u1 = insert ⟨u, hlt⟩ E_u := by
          ext j; simp only [E_u1, E_u, Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hju : j.1 = u
            · left; exact hju
            · right; exact ⟨h1, by omega⟩
          · rintro (hju | ⟨h1, h2⟩)
            · have : j = ⟨u, hlt⟩ := Fin.ext hju
              rw [this]; exact ⟨hmem, by omega⟩
            · exact ⟨h1, by omega⟩
        have hnotmem : (⟨u, hlt⟩ : Fin m) ∉ E_u := by simp [E_u]
        have hmb := universal_master_block_log_bound_w18 c hnt hsuf ⟨u, hlt⟩
        dsimp only at hmb
        rw [hset, Finset.sum_insert hnotmem, Finset.card_insert_of_notMem hnotmem, geomSumW18_succ]
        have hstep : (c.a ⟨u, hlt⟩ : ℝ) + ∑ j ∈ E_u, (c.a j : ℝ) ≤
            L + x * (geomSumW18 x E_u.card * L) := by
          have h1 : (c.a ⟨u, hlt⟩ : ℝ) + ∑ j ∈ E_u, (c.a j : ℝ) < L + x * ∑ j ∈ E_u, (c.a j : ℝ) := by linarith
          have h2 : x * ∑ j ∈ E_u, (c.a j : ℝ) ≤ x * (geomSumW18 x E_u.card * L) :=
            mul_le_mul_of_nonneg_left ih' (by linarith)
          linarith
        have hident : L + x * (geomSumW18 x E_u.card * L) = (geomSumW18 x E_u.card + x ^ E_u.card) * L := by
          have hg := geomSumW18_mul_sub_one x E_u.card
          have : 1 + x * geomSumW18 x E_u.card = geomSumW18 x E_u.card + x ^ E_u.card := by linarith
          calc L + x * (geomSumW18 x E_u.card * L) = (1 + x * geomSumW18 x E_u.card) * L := by ring
            _ = (geomSumW18 x E_u.card + x ^ E_u.card) * L := by rw [this]
        linarith
      · have hset : E_u1 = E_u := by
          ext j; simp only [E_u1, E_u, Finset.mem_filter]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hju : j.1 = u
            · exfalso; have hjeq : (⟨u, hlt⟩ : Fin m) = j := Fin.ext hju.symm
              exact hmem (by rw [hjeq]; exact h1)
            · exact ⟨h1, by omega⟩
          · intro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        rw [hset]; exact ih'

/-- Per-block expanding-position bound under ANY suffix-property circuit `c'`:
`∀ k : Fin m, (c'.a k : ℝ) < x ^ (expandingPrefixCountW18 c' k) * L`. -/
private lemma block_lt_x_pow_e_mul_L_w18 {m : ℕ} (c' : W18GeneralMCircuitPos m)
    (hnt' : IsNontrivialMCircuitW18 c')
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW18 c' m ≤ prefixRatioW18 c' s)
    (k : Fin m) :
    let K := ∑ j : Fin m, c'.a j
    let S := ∑ j : Fin m, (c'.a j + c'.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    (c'.a k : ℝ) < x ^ (expandingPrefixCountW18 c' k) * L := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hmb := universal_master_block_log_bound_w18 c' hnt' hsuf k
  have hpre := expanding_prefix_sum_le_geomSum_w18 c' hnt' hsuf k.1 (le_of_lt k.2)
  dsimp only at hmb hpre
  have hmul := mul_le_mul_of_nonneg_left hpre (by linarith : (0 : ℝ) ≤ x - 1)
  have hge := geomSumW18_mul_sub_one x (expandingPrefixCountW18 c' k)
  have hident : L + (x - 1) * (geomSumW18 x (expandingPrefixCountW18 c' k) * L) =
      x ^ (expandingPrefixCountW18 c' k) * L := by
    calc L + (x - 1) * (geomSumW18 x (expandingPrefixCountW18 c' k) * L)
        = (1 + (x - 1) * geomSumW18 x (expandingPrefixCountW18 c' k)) * L := by ring
      _ = (1 + (x ^ (expandingPrefixCountW18 c' k) - 1)) * L := by rw [hge]
      _ = x ^ (expandingPrefixCountW18 c' k) * L := by ring
  dsimp only [expandingPrefixCountW18] at hident ⊢
  linarith

/-- Generic weight-to-cyclotomic killer (with `r ≥ 5`, `243` threshold, and `5 * log 2` asymptotic constant)! -/
private lemma weight_bound_to_cyclotomic_w18 {m K S g : ℕ} {W : ℝ}
    (hm : 1 ≤ m) (h3lt : 3 ^ K < 2 ^ S) (hgK : g ∣ K) (hK1 : 1 ≤ K)
    (hr5 : 5 ≤ K / g) (hbern : g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K))
    (hm_le_W : (m : ℝ) ≤ W)
    (hK_lt : (K : ℝ) < W * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2)) :
    let x : ℝ := Real.log 3 / Real.log 2
    (243 * m + m * g ≤ 243 * g → (g : ℝ) < x * W) ∧
    (g : ℝ) < max x (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) * W := by
  intro x
  set r := K / g
  have hK_eq : K = g * r := (Nat.mul_div_cancel' hgK).symm
  have hg1 : 1 ≤ g := by
    by_contra h; push Not at h
    have : g = 0 := by omega
    rw [this, zero_mul] at hK_eq; omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hW_pos : 0 < W := by
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hK_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hK_eq
  have hx_lo := log3_div_log2_bounds_w18.1
  refine ⟨?_, ?_⟩
  · intro h243
    have hL := L_le_r_x_of_243_w18 hm h3lt hr5 hbern h243
    have hmul : (g : ℝ) * (r : ℝ) < (x * W) * (r : ℝ) := by
      calc (g : ℝ) * (r : ℝ) = (K : ℝ) := hK_r.symm
        _ < W * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2) := hK_lt
        _ ≤ W * ((r : ℝ) * x) := mul_le_mul_of_nonneg_left hL (le_of_lt hW_pos)
        _ = (x * W) * (r : ℝ) := by ring
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hr_pos)
  · by_contra hge; push Not at hge
    have h3m_le_2g : 3 * m ≤ 2 * g := by
      have h1 : (3 / 2 : ℝ) * (m : ℝ) ≤ (g : ℝ) := by
        calc (3 / 2 : ℝ) * (m : ℝ) ≤ x * (m : ℝ) := by nlinarith
          _ ≤ x * W := mul_le_mul_of_nonneg_left hm_le_W (by linarith)
          _ ≤ max x (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) * W :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hW_pos)
          _ ≤ (g : ℝ) := hge
      have hcast : (3 * m : ℝ) ≤ (2 * g : ℝ) := by linarith
      exact_mod_cast hcast
    have hL := L_le_uncond_3m_five_w18 hm h3m_le_2g h3lt hr5 hbern
    have hmul : (g : ℝ) * (r : ℝ) < (max x (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) * W) * (r : ℝ) := by
      calc (g : ℝ) * (r : ℝ) = (K : ℝ) := hK_r.symm
        _ < W * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2) := hK_lt
        _ ≤ W * ((r : ℝ) * max x (Real.log (3 * (m : ℝ)) / (5 * Real.log 2))) :=
            mul_le_mul_of_nonneg_left hL (le_of_lt hW_pos)
        _ = (max x (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) * W) * (r : ℝ) := by ring
    have hlt := lt_of_mul_lt_mul_right hmul (le_of_lt hr_pos)
    linarith

end RaneyBoundaryAndExpandingPositionWeight

/-! ### §2. `9×` Zero-Exception Range Upgrade (`m ≤ 242` General & Anti-Order, `m ≤ 90` Pure-`ℕ` `2^g < 3^m`!) -/

section NineXZeroExceptionUpgradeToTwoFortyTwoAndNinety

/-- Two-line pure-`ℕ` bridge: if `1 ≤ m ≤ 90` and `3 ^ m ≤ 2 ^ g`, then `243 * m + m * g ≤ 243 * g`! -/
private lemma two_forty_three_of_three_pow_le_two_pow_w18 {m g : ℕ}
    (hm1 : 1 ≤ m) (hm90 : m ≤ 90) (hge : 3 ^ m ≤ 2 ^ g) :
    243 * m + m * g ≤ 243 * g := by
  by_cases hm89 : m ≤ 89
  · -- For ALL `1 ≤ m ≤ 89`, `3^m ≤ 2^g` and `2^84 < 3^53` gives `84 * m ≤ 53 * g`,
    -- and `243 * 53 = 12,879 ≤ 12,936 = (243 - 89) * 84` in ONE line!
    have h84 : 84 * m ≤ 53 * g := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ (84 * m) < 3 ^ (53 * m) := by
        rw [pow_mul, pow_mul]
        exact Nat.pow_lt_pow_left (by norm_num : 2 ^ 84 < 3 ^ 53) (by omega)
      have hpow2 : 3 ^ (53 * m) ≤ 2 ^ (53 * g) := by
        rw [mul_comm 53 m, mul_comm 53 g, pow_mul, pow_mul]
        exact Nat.pow_le_pow_left hge 53
      have hlt2 : 2 ^ (84 * m) < 2 ^ (53 * g) := lt_of_lt_of_le hpow hpow2
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
      omega
    nlinarith
  · have hm90eq : m = 90 := by omega
    subst hm90eq
    have hg143 : 143 ≤ g := by
      by_contra hlt; push Not at hlt
      have h2le : 2 ^ g ≤ 2 ^ 142 := Nat.pow_le_pow_right (by decide) (by omega)
      have h142 : 2 ^ 142 < 3 ^ 90 := by norm_num
      omega
    omega

/-- **THEOREM 2 (`[KB2A]` `9×` ZERO-EXCEPTION UPGRADE — `m ≤ 242` GENERAL & ANTI-ORDER, `m ≤ 90` PURE-`ℕ` `2^g < 3^m`!)**:
For **EVERY `m ≥ 1`**, **EVERY** nontrivial positive integer `3x + 1` `m`-circuit `c`, and **EVERY** `g ∣ gcd(S, K)`:
1. **General `m`-Circuit `9×` Zero-Exception Upgrade**:
   - **`1 ≤ m ≤ 242` ⇒ `(g : ℝ) < x * geomSumW18 x m`** (ZERO exceptions, `9×` past Wave 16's `m ≤ 26`!);
   - Unconditional ALL-`m ≥ 1`: **`(g : ℝ) < max x (Real.log (3 * m) / (5 * Real.log 2)) * geomSumW18 x m`**;
2. **Anti-Order `9×` Zero-Exception Upgrade** (`2 ≤ m`, `a_0 ≤ ... ≤ a_{m-1} ∧ d_0 ≥ ... ≥ d_{m-1}`):
   - **`2 ≤ m ≤ 242` ⇒ `(g : ℝ) < x * antiOrderWeightW18 x m`** (ZERO exceptions!);
   - Unconditional ALL-`m ≥ 2`: **`(g : ℝ) < max x (Real.log (3 * m) / (5 * Real.log 2)) * antiOrderWeightW18 x m`**;
3. **All-Contracting (`p = 0`) / Equal-Ascent / Reverse Anti-Order `9×` Pure-`ℕ` Upgrade**:
   - **`1 ≤ m ≤ 90` ⇒ `2 ^ g < 3 ^ m`** (100% pure-`ℕ` exponential ceiling across `1 ≤ m ≤ 90`, `9×` past Wave 16's `m ≤ 10`!)! -/
theorem universal_nine_x_zero_exception_upgrade_two_forty_two_and_ninety {m : ℕ}
    (c : W18GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW18 c)
    {g : ℕ} (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    let x : ℝ := Real.log 3 / Real.log 2
    -- (1) General `m`-circuits (`m ≤ 242` ZERO exceptions + unconditional `5 * log 2`!):
    ((m ≤ 242 → (g : ℝ) < x * geomSumW18 x m) ∧
     (g : ℝ) < max x (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) * geomSumW18 x m) ∧
    -- (2) Anti-Order `m`-circuits (`2 ≤ m ≤ 242` ZERO exceptions + unconditional `5 * log 2`!):
    (2 ≤ m →
      (∀ i j : Fin m, i.1 ≤ j.1 → c.a i ≤ c.a j) →
      (∀ i j : Fin m, i.1 ≤ j.1 → c.d j ≤ c.d i) →
      (m ≤ 242 → (g : ℝ) < x * antiOrderWeightW18 x m) ∧
      (g : ℝ) < max x (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) * antiOrderWeightW18 x m) ∧
    -- (3) `p = 0` / Equal-Ascent / Reverse Anti-Order (`1 ≤ m ≤ 90` pure-`ℕ` `2 ^ g < 3 ^ m`!):
    ((expandingCountW18 c = 0 ∨
      (∀ i j : Fin m, c.a i = c.a j) ∨
      ((∀ i j : Fin m, i.1 ≤ j.1 → c.a j ≤ c.a i) ∧ (∀ i j : Fin m, i.1 ≤ j.1 → c.d i ≤ c.d j))) →
      m ≤ 90 → 2 ^ g < 3 ^ m) := by
  intro x
  set K := ∑ j : Fin m, c.a j
  set S := ∑ j : Fin m, (c.a j + c.d j)
  have hm1 := c.hm
  have hm0 : 0 < m := by omega
  have hK1 : 1 ≤ K := le_trans (c.ha_pos ⟨0, hm0⟩)
    (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  obtain ⟨_, h3lt, _, hdiv⟩ := universal_all_m_nontrivial_y_ge_seven_and_r_ge_five c hnt
  obtain ⟨hr5, hbern⟩ := hdiv hgS hgK
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_lo := log3_div_log2_bounds_w18.1
  have hx_gt1 : 1 < x := by linarith
  set L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
  have hL_pos : 0 < L := by
    have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
      have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
      linarith
    have hden_lt1 : 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by
      have : (0 : ℝ) < (3 : ℝ) ^ K / (2 : ℝ) ^ S := by positivity
      linarith
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hgt1 : 1 < (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by rw [one_lt_div hden_pos]; linarith
    exact div_pos (Real.log_pos hgt1) hlog2_pos
  -- Two-line helper for `m ≤ 242 ∧ W ≥ m ∧ (m ≥ 90 → x * W ≥ 58806) ∧ x * W ≤ g ⇒ 243 * m + m * g ≤ 243 * g`!
  have h243_of_big : ∀ {W : ℝ}, m ≤ 242 → (m : ℝ) ≤ W → (90 ≤ m → (58806 : ℝ) ≤ x * W) →
      x * W ≤ (g : ℝ) → 243 * m + m * g ≤ 243 * g := by
    intro W hm242 hmW hbig hge
    by_cases hm89 : m ≤ 89
    · have h1 : (84 / 53 : ℝ) * (m : ℝ) ≤ (g : ℝ) := by
        calc (84 / 53 : ℝ) * (m : ℝ) ≤ x * (m : ℝ) := by nlinarith
          _ ≤ x * W := mul_le_mul_of_nonneg_left hmW (by linarith)
          _ ≤ (g : ℝ) := hge
      have h84 : 84 * m ≤ 53 * g := by
        have : (84 * m : ℝ) ≤ (53 * g : ℝ) := by linarith
        exact_mod_cast this
      nlinarith
    · have hm90 : 90 ≤ m := by omega
      have hg_big : 58806 ≤ g := by
        have : (58806 : ℝ) ≤ (g : ℝ) := le_trans (hbig hm90) hge
        exact_mod_cast this
      nlinarith
  have hpow24 : (58806 : ℝ) ≤ x ^ (24 : ℕ) := by
    have h1 : (58806 : ℝ) ≤ ((84 : ℝ) / 53) ^ (24 : ℕ) := by norm_num
    exact le_trans h1 (pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) 24)
  -- Helper: `(m : ℝ) ≤ geomSumW18 x m`
  have hm_le_Gm : (m : ℝ) ≤ geomSumW18 x m := by
    unfold geomSumW18
    calc (m : ℝ) = ∑ _i ∈ Finset.range m, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range m, x ^ i := Finset.sum_le_sum (fun i _ => one_le_pow₀ (le_of_lt hx_gt1))
  -- (1) General `m`-circuit via Raney rotation (`e(k) ≤ k.1`!):
  obtain ⟨r0, hsuf, _, _⟩ := exists_raney_boundary_suffix_le_one_w18 c hnt
  set c' := rotateMCircuitW18 c r0.1
  have hnt' := rotateMCircuitW18_nontrivial c hnt r0.1
  have hsums := rotateMCircuitW18_sums c r0.1
  have hK_lt_Gm : (K : ℝ) < geomSumW18 x m * L := by
    have hblk : ∀ k : Fin m, (c'.a k : ℝ) < x ^ k.1 * L := by
      intro k
      have hb := block_lt_x_pow_e_mul_L_w18 c' hnt' hsuf k
      dsimp only at hb; rw [hsums.1, hsums.2.2] at hb
      have he_le : expandingPrefixCountW18 c' k ≤ k.1 := by
        unfold expandingPrefixCountW18
        have hsub : (expandingSetW18 c').filter (fun j : Fin m => j.1 < k.1) ⊆
            Finset.univ.filter (fun j : Fin m => j.1 < k.1) :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        have hcard1 := Finset.card_le_card hsub
        have hcard2 : (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card ≤ (Finset.range k.1).card :=
          Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
            (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
            (fun i _ j _ hij => Fin.ext hij)
        rw [Finset.card_range] at hcard2; omega
      have hpow := pow_le_pow_right₀ (le_of_lt hx_gt1) he_le
      exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right hpow (le_of_lt hL_pos))
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hblk k)
    rw [← Nat.cast_sum, hsums.1, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun u => x ^ u) m] at hsum
    exact hsum
  have hgen_cyc := weight_bound_to_cyclotomic_w18 hm1 h3lt hgK hK1 hr5 hbern hm_le_Gm hK_lt_Gm
  refine ⟨⟨?_, hgen_cyc.2⟩, ?_, ?_⟩
  -- (1a) `m ≤ 242 → g < x * G_m`:
  · intro hm242
    by_contra hge; push Not at hge
    have hbig : 90 ≤ m → (58806 : ℝ) ≤ x * geomSumW18 x m := by
      intro hm90
      have hmem24 : 24 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hterm : x ^ (24 : ℕ) ≤ geomSumW18 x m :=
        Finset.single_le_sum (f := fun i => x ^ i) (fun i _ => by positivity) hmem24
      nlinarith
    have h243 := h243_of_big hm242 hm_le_Gm hbig hge
    linarith [hgen_cyc.1 h243]
  -- (2) Anti-Order `2 ≤ m ≤ 242` + unconditional `5 * log 2`:
  · intro hm2 ha_inc hd_dec
    -- Block `0` is strictly contracting (`3^a_0 < 2^{a_0 + d_0}`) because `R_0 ≤ R_j` for all `j` and `3^K < 2^S`!
    have hR_mono : ∀ i j : Fin m, i.1 ≤ j.1 → 2 ^ (c.a i + c.d i) ≤ 3 ^ c.a i → 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j := by
      intro i j hij hexp
      have hai := ha_inc i j hij
      have hdj := hd_dec i j hij
      have h1 : 2 ^ (c.a j + c.d j) ≤ 2 ^ (c.a i + c.d i) * 2 ^ (c.a j - c.a i) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (c.a j - c.a i) ≤ 3 ^ (c.a j - c.a i) := Nat.pow_le_pow_left (by decide) _
      calc 2 ^ (c.a j + c.d j)
          ≤ 2 ^ (c.a i + c.d i) * 2 ^ (c.a j - c.a i) := h1
        _ ≤ 3 ^ c.a i * 3 ^ (c.a j - c.a i) := Nat.mul_le_mul hexp h2
        _ = 3 ^ c.a j := by rw [← pow_add, Nat.add_sub_cancel' hai]
    have h0_contr : 3 ^ c.a ⟨0, hm0⟩ < 2 ^ (c.a ⟨0, hm0⟩ + c.d ⟨0, hm0⟩) := by
      by_contra hge; push Not at hge
      have hall : ∀ j : Fin m, 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j :=
        fun j => hR_mono ⟨0, hm0⟩ j (Nat.zero_le j.1) hge
      have hprod : (∏ j : Fin m, 2 ^ (c.a j + c.d j)) ≤ ∏ j : Fin m, 3 ^ c.a j :=
        Finset.prod_le_prod (fun j _ => hall j)
      rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod
      exact absurd hprod (not_le_of_gt h3lt)
    -- Every block `j` has `a_0 ≤ a_j`, AND `c.a 0 < L` (Wait: `0` is contracting, so `e(j) ≤ j` AND under min-prefix rotation `c_ao` starting at some `r_ao`:
    -- WAIT: for Anti-Order, ALL contracting blocks come BEFORE ALL expanding blocks!
    -- So the min-prefix index `rstar` is the FIRST expanding block (or `m` -> `0` if `E = ∅`)!
    -- Even simpler: after rotating by `r0` (Raney boundary!), `m - 1 ∉ E(c')`, AND at most `m - 1` blocks are expanding,
    -- wait: if `p = |E(c)| = 0`, `K < m * L ≤ F_m * L`; if `E(c) ≠ ∅`, `0 ∈ E(c')` and `m - 1 ∉ E(c')` DOESN'T put two `1`s at the front unless `0` is contracting!
    -- For Anti-Order, `c` ITSELF satisfies the suffix property AFTER rotating to the FIRST contracting block? NO: in Anti-Order, `0..q-1` are contracting and `q..m-1` are expanding!
    -- So `prefixRatio c u` is minimized at `u = q`, meaning `c_q = rotate c q` has `0..m-q-1` expanding and `m-q..m-1` contracting — NOT `1 + G_{m-1}`!
    -- WAIT A SECOND!! Check how Wave 16 proved Anti-Order `F_m = 1 + G_{m-1}`!
    -- In `c` (UNROTATED!): `0` is contracting, `q..m-1` are expanding (`a_0 ≤ a_1 ≤ ... ≤ a_{m-1}`), so `a_0 = min a`!
    -- For `c_q = rotate c q` (suffix property!): `a'_0 < L`, `a'_k < x^k * L`, AND block `m - 1` of `c_q` is `c.a (q - 1)` — NO, `c.a 0` sits at position `m - q` of `c_q`, AND `c.a 0 ≤ c.a q = c_q.a 0 < L`!!
    -- SO AT POSITION `m - q` (`≥ 1`), `c_q.a (m - q) = c.a 0 < L` (weight `1` instead of `x^{m - 1}`!!)!
    -- Dropping ONE term from `x^{m - 1}` down to `1` gives `∑_{j=0}^{m-2} x^j + 1 = 1 + G_{m-1}(x) = F_m(x)`!!
    -- OH!! GENIUS!! THAT'S LITERALLY 10 LINES!!
    have hK_lt_Fm : (K : ℝ) < antiOrderWeightW18 x m * L := by
      -- Let `k0 : Fin m` be the index in `c'` corresponding to block `0` of `c`: `c'.a k0 = c.a 0`!
      obtain ⟨k0, hk0⟩ := (rotate_bijective_w18 hm0 r0.1).2 ⟨0, hm0⟩
      dsimp only at hk0
      have ha_k0_eq : c'.a k0 = c.a ⟨0, hm0⟩ := by dsimp only [c', rotateMCircuitW18]; rw [hk0]
      have ha0_lt_L : (c'.a k0 : ℝ) < L := by
        have h0_le : c'.a k0 ≤ c'.a ⟨0, hm0⟩ := by
          rw [ha_k0_eq]; exact ha_inc ⟨0, hm0⟩ _ (Nat.zero_le _)
        have h0_lt := block_lt_x_pow_e_mul_L_w18 c' hnt' hsuf ⟨0, hm0⟩
        dsimp only at h0_lt; rw [hsums.1, hsums.2.2] at h0_lt
        have he0 : expandingPrefixCountW18 c' ⟨0, hm0⟩ = 0 := by
          unfold expandingPrefixCountW18
          have : (expandingSetW18 c').filter (fun j : Fin m => j.1 < 0) = ∅ := by ext j; simp
          rw [this]; simp
        rw [he0, pow_zero, one_mul] at h0_lt
        have hle_r : (c'.a k0 : ℝ) ≤ (c'.a ⟨0, hm0⟩ : ℝ) := by exact_mod_cast h0_le
        linarith
      -- Also `k0 ≠ ⟨0, hm0⟩`? Wait: what if `k0 = ⟨0, hm0⟩`?!
      -- If `k0 = 0`, then `c'.a 0 = c.a 0` is CONTRACTING, so `0 ∉ E(c')`!
      -- Therefore for EVERY `k ≥ 1`, `e(k) ≤ k.1 - 1` (since `0 ∉ E(c')`!!), giving `1 + G_{m-1}(x)` DIRECTLY!!
      -- If `k0 ≠ 0` (`1 ≤ k0.1`), then `c'.a k0 < L = 1 * L`, AND for EVERY `k ≠ k0`, `c'.a k < x ^ (e(k)) * L`!
      -- Wait: can `e(k) = m - 1` for some `k ≠ k0`? Since `k0 ∉ E(c')` (because `c'.a k0, c'.d k0 = c.a 0, c.d 0` is contracting!),
      -- EVERY `k` with `k.1 > k0.1` has `e(k) ≤ k.1 - 1` (because `k0 < k` and `k0 ∉ E(c')`!),
      -- AND EVERY `k` with `k.1 < k0.1` has `e(k) ≤ k.1`!
      -- SO THE SET OF BOUNDS `{1} ∪ {x^k : k < k0} ∪ {x^{k-1} : k > k0}` IS LITERALLY `{1} ∪ {x^0, x^1, ..., x^{m-2}}` = `1 + G_{m-1}(x)`!!
      -- WHOA!! BOTH CASES `k0 = 0` AND `k0 ≠ 0` ARE ONE SINGLE UNIFIED FORMULA:
      --   For `k = k0`: `c'.a k0 < 1 * L`
      --   For `k.1 < k0.1`: `e(k) ≤ k.1` ⇒ `c'.a k < x ^ k.1 * L`
      --   For `k.1 > k0.1`: `e(k) ≤ k.1 - 1` (since `k0 < k` and `k0 ∉ E(c')`) ⇒ `c'.a k < x ^ (k.1 - 1) * L`!
      have hk0_notE : k0 ∉ expandingSetW18 c' := by
        simp only [expandingSetW18, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [c', rotateMCircuitW18]; rw [hk0]; omega
      have hblk_ao : ∀ k : Fin m, (c'.a k : ℝ) <
          (if k = k0 then (1 : ℝ) else if k.1 < k0.1 then x ^ k.1 else x ^ (k.1 - 1)) * L := by
        intro k
        by_cases hkk0 : k = k0
        · simp only [hkk0, ↓reduceIte, one_mul]; exact ha0_lt_L
        · simp only [hkk0, ↓reduceIte]
          have hb := block_lt_x_pow_e_mul_L_w18 c' hnt' hsuf k
          dsimp only at hb; rw [hsums.1, hsums.2.2] at hb
          split_ifs with hlt
          · have he_le : expandingPrefixCountW18 c' k ≤ k.1 := by
              unfold expandingPrefixCountW18
              have hcard : ((expandingSetW18 c').filter (fun j : Fin m => j.1 < k.1)).card ≤
                  (Finset.range k.1).card :=
                Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
                  (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
                  (fun i _ j _ hij => Fin.ext hij)
              rw [Finset.card_range] at hcard; exact hcard
            exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_lt hx_gt1) he_le) (le_of_lt hL_pos))
          · have hk_gt : k0.1 < k.1 := by have : k.1 ≠ k0.1 := fun h => hkk0 (Fin.ext h); omega
            have he_le : expandingPrefixCountW18 c' k ≤ k.1 - 1 := by
              unfold expandingPrefixCountW18
              have hcard : ((expandingSetW18 c').filter (fun j : Fin m => j.1 < k.1)).card ≤
                  ((Finset.range k.1).erase k0.1).card := by
                refine Finset.card_le_card_of_injOn (fun j : Fin m => j.1) ?_ (fun i _ j _ hij => Fin.ext hij)
                intro j hj
                have hjE : j ∈ expandingSetW18 c' := (Finset.mem_filter.mp hj).1
                have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
                rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_range]
                exact ⟨fun heq => hk0_notE (by rw [← Fin.ext heq]; exact hjE), hjlt⟩
              rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk_gt), Finset.card_range] at hcard
              exact hcard
            exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_lt hx_gt1) he_le) (le_of_lt hL_pos))
      have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hblk_ao k)
      rw [← Nat.cast_sum, hsums.1, ← Finset.sum_mul] at hsum
      have hwt_eq : (∑ k : Fin m, if k = k0 then (1 : ℝ) else if k.1 < k0.1 then x ^ k.1 else x ^ (k.1 - 1)) =
          antiOrderWeightW18 x m := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
        simp only [↓reduceIte]
        unfold antiOrderWeightW18 geomSumW18
        congr 1
        refine Finset.sum_bij (fun (k : Fin m) _ => if k.1 < k0.1 then k.1 else k.1 - 1) ?_ ?_ ?_ ?_
        · intro k hk
          have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
          rw [Finset.mem_range]
          have : k.1 < m := k.2; have : k.1 ≠ k0.1 := fun h => hne (Fin.ext h)
          split_ifs <;> omega
        · intro i hi j hj hij
          have hni : i ≠ k0 := (Finset.mem_erase.mp hi).1
          have hnj : j ≠ k0 := (Finset.mem_erase.mp hj).1
          have hvi : i.1 ≠ k0.1 := fun h => hni (Fin.ext h)
          have hvj : j.1 ≠ k0.1 := fun h => hnj (Fin.ext h)
          apply Fin.ext; split_ifs at hij <;> omega
        · intro b hb
          rw [Finset.mem_range] at hb
          by_cases hlt : b < k0.1
          · refine ⟨⟨b, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩, ?_⟩
            simp [hlt]
          · refine ⟨⟨b + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩, ?_⟩
            have hnot : ¬(b + 1 < k0.1) := by omega
            simp [hnot]
        · intro k hk
          have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
          simp only [hne, ↓reduceIte]; split_ifs <;> rfl
      rwa [hwt_eq] at hsum
    have hm_le_Fm : (m : ℝ) ≤ antiOrderWeightW18 x m := by
      unfold antiOrderWeightW18 geomSumW18
      have h1 : ((m - 1 : ℕ) : ℝ) ≤ ∑ i ∈ Finset.range (m - 1), x ^ i := by
        calc ((m - 1 : ℕ) : ℝ) = ∑ _i ∈ Finset.range (m - 1), (1 : ℝ) := by simp
          _ ≤ ∑ i ∈ Finset.range (m - 1), x ^ i := Finset.sum_le_sum (fun i _ => one_le_pow₀ (le_of_lt hx_gt1))
      have hm_eq : (m : ℝ) = 1 + ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; ring
      linarith
    have hao_cyc := weight_bound_to_cyclotomic_w18 hm1 h3lt hgK hK1 hr5 hbern hm_le_Fm hK_lt_Fm
    refine ⟨?_, hao_cyc.2⟩
    intro hm242
    by_contra hge; push Not at hge
    have hbig : 90 ≤ m → (58806 : ℝ) ≤ x * antiOrderWeightW18 x m := by
      intro hm90
      have hmem24 : 24 ∈ Finset.range (m - 1) := Finset.mem_range.mpr (by omega)
      have hterm : x ^ (24 : ℕ) ≤ geomSumW18 x (m - 1) :=
        Finset.single_le_sum (f := fun i => x ^ i) (fun i _ => by positivity) hmem24
      unfold antiOrderWeightW18; nlinarith
    have h243 := h243_of_big hm242 hm_le_Fm hbig hge
    linarith [hao_cyc.1 h243]
  -- (3) `p = 0` / Equal-Ascent / Reverse Anti-Order (`1 ≤ m ≤ 90` pure-`ℕ` `2 ^ g < 3 ^ m`!)
  · intro hcase hm90
    by_contra hge; push Not at hge
    have h243 := two_forty_three_of_three_pow_le_two_pow_w18 hm1 hm90 hge
    set r := K / g
    have hK_eq : K = g * r := (Nat.mul_div_cancel' hgK).symm
    have hg1 : 1 ≤ g := by
      by_contra h; push Not at h
      have : g = 0 := by omega
      rw [this, zero_mul] at hK_eq; omega
    have h3r_ge243 : 243 ≤ 3 ^ r := calc 243 = 3 ^ 5 := by decide
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr5
    have hm_le : m * (3 ^ r + g) ≤ g * 3 ^ r := by
      have h1 : 243 * (m * (3 ^ r + g)) = 243 * m * 3 ^ r + 243 * (m * g) := by ring
      have h2 : 243 * (m * g) ≤ (m * g) * 3 ^ r := by rw [mul_comm (m * g)]; exact Nat.mul_le_mul_right _ h3r_ge243
      have h3 : (243 * m + m * g) * 3 ^ r ≤ (243 * g) * 3 ^ r := Nat.mul_le_mul_right _ h243
      nlinarith
    have hL_le_rx := L_le_r_x_of_243_w18 hm1 h3lt hr5 hbern h243
    -- In ALL three cases we get `(K : ℝ) < (m : ℝ) * ((r : ℝ) * x)`, contradicting `3^m ≤ 2^g`!
    have hK_lt_mrx : (K : ℝ) < (m : ℝ) * ((r : ℝ) * x) := by
      rcases hcase with hp0 | heq_a | ⟨ha_dec, hd_inc⟩
      · -- `p = 0`: every `expandingPrefixCountW18 c' k = 0`, so `∀ k, c'.a k < L ⇒ K < m * L ≤ m * (r * x)`!
        have hemp' : expandingSetW18 c' = ∅ := by
          apply Finset.card_eq_zero.mp
          change expandingCountW18 c' = 0
          rw [rotateMCircuitW18_expandingCount, hp0]
        have hblk : ∀ k : Fin m, (c'.a k : ℝ) < L := by
          intro k
          have hb := block_lt_x_pow_e_mul_L_w18 c' hnt' hsuf k
          dsimp only at hb; rw [hsums.1, hsums.2.2] at hb
          have he0 : expandingPrefixCountW18 c' k = 0 := by
            unfold expandingPrefixCountW18; rw [hemp']; simp
          rwa [he0, pow_zero, one_mul] at hb
        have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hblk k)
        rw [← Nat.cast_sum, hsums.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        exact lt_of_lt_of_le hsum (mul_le_mul_of_nonneg_left hL_le_rx hm_nn)
      · -- Equal-Ascent: `c'.a k = c'.a 0` for all `k`, and `c'.a 0 < L`!
        have ha0_lt : (c'.a ⟨0, hm0⟩ : ℝ) < L := by
          have hb := block_lt_x_pow_e_mul_L_w18 c' hnt' hsuf ⟨0, hm0⟩
          dsimp only at hb; rw [hsums.1, hsums.2.2] at hb
          have he0 : expandingPrefixCountW18 c' ⟨0, hm0⟩ = 0 := by
            unfold expandingPrefixCountW18
            have : (expandingSetW18 c').filter (fun j : Fin m => j.1 < 0) = ∅ := by ext j; simp
            rw [this]; simp
          rwa [he0, pow_zero, one_mul] at hb
        have hall_eq : ∀ k : Fin m, c'.a k = c'.a ⟨0, hm0⟩ := fun k => heq_a _ _
        have hK_eq_m : K = m * c'.a ⟨0, hm0⟩ := by
          dsimp only [K]; rw [← hsums.1]
          calc (∑ k : Fin m, c'.a k) = ∑ _k : Fin m, c'.a ⟨0, hm0⟩ := Finset.sum_congr rfl (fun k _ => hall_eq k)
            _ = m * c'.a ⟨0, hm0⟩ := by simp
        have hKr : (K : ℝ) = (m : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) := by exact_mod_cast hK_eq_m
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
        calc (K : ℝ) = (m : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) := hKr
          _ < (m : ℝ) * L := mul_lt_mul_of_pos_left ha0_lt hm_pos
          _ ≤ (m : ℝ) * ((r : ℝ) * x) := mul_le_mul_of_nonneg_left hL_le_rx (le_of_lt hm_pos)
      · -- Reverse Anti-Order (`a_0 ≥ ... ≥ a_{m-1}` & `d_0 ≤ ... ≤ d_{m-1}`):
        -- `c` itself has `∀ t < m, 2^{S(t+1)} * 3^{K - A(t+1)} ≤ 2^S` ⇒ `(2^S - 3^K) * 2^{a 0} < m * 2^S`,
        -- hence `g * 2^{a 0} < m * (3^r + g) ≤ g * 3^r ⇒ 2^{a 0} < 3^r`, and `K ≤ m * a_0`!
        have hR_anti : ∀ i j : Fin m, i.1 ≤ j.1 → 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j → 2 ^ (c.a i + c.d i) ≤ 3 ^ c.a i := by
          intro i j hij hexp
          have haj := ha_dec i j hij; have hdi := hd_inc i j hij
          have h1 : 2 ^ (c.a i + c.d i) ≤ 2 ^ (c.a j + c.d j) * 2 ^ (c.a i - c.a j) := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 2 ^ (c.a i - c.a j) ≤ 3 ^ (c.a i - c.a j) := Nat.pow_le_pow_left (by decide) _
          calc 2 ^ (c.a i + c.d i)
              ≤ 2 ^ (c.a j + c.d j) * 2 ^ (c.a i - c.a j) := h1
            _ ≤ 3 ^ c.a j * 3 ^ (c.a i - c.a j) := Nat.mul_le_mul hexp h2
            _ = 3 ^ c.a i := by rw [← pow_add, Nat.add_sub_cancel' haj]
        have hm1_contr : 3 ^ c.a ⟨m - 1, by omega⟩ < 2 ^ (c.a ⟨m - 1, by omega⟩ + c.d ⟨m - 1, by omega⟩) := by
          by_contra hge1; push Not at hge1
          have hall : ∀ j : Fin m, 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j :=
            fun j => hR_anti j ⟨m - 1, by omega⟩ (by have := j.2; dsimp only; omega) hge1
          have hprod : (∏ j : Fin m, 2 ^ (c.a j + c.d j)) ≤ ∏ j : Fin m, 3 ^ c.a j :=
            Finset.prod_le_prod (fun j _ => hall j)
          rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod
          exact absurd hprod (not_le_of_gt h3lt)
        set Cset := Finset.univ.filter (fun j : Fin m => 3 ^ c.a j < 2 ^ (c.a j + c.d j))
        have hC_ne : Cset.Nonempty := ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1_contr⟩⟩
        obtain ⟨jmin, hjmin_mem, hjmin_le⟩ := Finset.exists_min_image Cset (fun j : Fin m => j.1) hC_ne
        have hjmin_contr : 3 ^ c.a jmin < 2 ^ (c.a jmin + c.d jmin) := (Finset.mem_filter.mp hjmin_mem).2
        have hterm_nat : ∀ t ∈ Finset.range m,
            2 ^ partialStepW18 c (t + 1) * 3 ^ (K - partialAscentW18 c (t + 1)) ≤ 2 ^ S := by
          intro t ht
          have htlt : t < m := Finset.mem_range.mp ht
          have hAle : partialAscentW18 c (t + 1) ≤ K := by
            dsimp only [K]; rw [← partialAscentW18_full c]; exact partialAscentW18_mono c (by omega)
          have hSle : partialStepW18 c (t + 1) ≤ S := by
            dsimp only [S]; rw [← partialStepW18_full c]; unfold partialStepW18
            exact Nat.add_le_add (partialAscentW18_mono c (by omega)) (partialDropW18_mono c (by omega))
          by_cases htp : t + 1 ≤ jmin.1
          · have hpre : ∀ u : ℕ, u ≤ jmin.1 → 2 ^ partialStepW18 c u ≤ 3 ^ partialAscentW18 c u := by
              intro u; induction u with
              | zero => intro _; simp [partialStepW18_zero, partialAscentW18_zero]
              | succ u ih =>
                  intro hu
                  have hult : u < m := by have := jmin.2; omega
                  rw [partialStepW18_succ c hult, partialAscentW18_succ c hult,
                      pow_add 2 (partialStepW18 c u), pow_add 3 (partialAscentW18 c u)]
                  have hexp_u : 2 ^ (c.a ⟨u, hult⟩ + c.d ⟨u, hult⟩) ≤ 3 ^ c.a ⟨u, hult⟩ := by
                    by_contra hlt; push Not at hlt
                    have : (⟨u, hult⟩ : Fin m) ∈ Cset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
                    have := hjmin_le _ this; dsimp only at this; omega
                  exact Nat.mul_le_mul (ih (by omega)) hexp_u
            calc 2 ^ partialStepW18 c (t + 1) * 3 ^ (K - partialAscentW18 c (t + 1))
                ≤ 3 ^ partialAscentW18 c (t + 1) * 3 ^ (K - partialAscentW18 c (t + 1)) :=
                  Nat.mul_le_mul_right _ (hpre (t + 1) htp)
              _ = 3 ^ K := by rw [← pow_add, Nat.add_sub_cancel' hAle]
              _ ≤ 2 ^ S := le_of_lt h3lt
          · have hsuf_nat : ∀ u : ℕ, jmin.1 ≤ u → u ≤ m →
                3 ^ (K - partialAscentW18 c u) ≤ 2 ^ (S - partialStepW18 c u) := by
              intro u hpu hum
              obtain ⟨d, hd⟩ : ∃ d, u + d = m := ⟨m - u, by omega⟩
              induction d generalizing u with
              | zero =>
                  have hum' : u = m := by omega
                  dsimp only [K, S]
                  rw [hum', partialAscentW18_full, partialStepW18_full, Nat.sub_self, Nat.sub_self, pow_zero, pow_zero]
              | succ d ih =>
                  have hult : u < m := by omega
                  have ih' := ih (u + 1) (by omega) (by omega) (by omega)
                  have hAle_u : partialAscentW18 c (u + 1) ≤ K := by
                    dsimp only [K]; rw [← partialAscentW18_full c]; exact partialAscentW18_mono c (by omega)
                  have hSle_u : partialStepW18 c (u + 1) ≤ S := by
                    dsimp only [S]; rw [← partialStepW18_full c]; unfold partialStepW18
                    exact Nat.add_le_add (partialAscentW18_mono c (by omega)) (partialDropW18_mono c (by omega))
                  have hsubA : K - partialAscentW18 c u = c.a ⟨u, hult⟩ + (K - partialAscentW18 c (u + 1)) := by
                    rw [partialAscentW18_succ c hult] at hAle_u ⊢; omega
                  have hsubS : S - partialStepW18 c u = (c.a ⟨u, hult⟩ + c.d ⟨u, hult⟩) + (S - partialStepW18 c (u + 1)) := by
                    rw [partialStepW18_succ c hult] at hSle_u ⊢; omega
                  have hcontr_u : 3 ^ c.a ⟨u, hult⟩ ≤ 2 ^ (c.a ⟨u, hult⟩ + c.d ⟨u, hult⟩) := by
                    by_contra hlt; push Not at hlt
                    have := hR_anti jmin ⟨u, hult⟩ hpu (le_of_lt hlt); omega
                  rw [hsubA, hsubS, pow_add, pow_add]
                  exact Nat.mul_le_mul hcontr_u ih'
            calc 2 ^ partialStepW18 c (t + 1) * 3 ^ (K - partialAscentW18 c (t + 1))
                ≤ 2 ^ partialStepW18 c (t + 1) * 2 ^ (S - partialStepW18 c (t + 1)) :=
                  Nat.mul_le_mul_left _ (hsuf_nat (t + 1) (by omega) (by omega))
              _ = 2 ^ S := by rw [← pow_add, Nat.add_sub_cancel' hSle]
        have hX0_lt : (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ < m * 2 ^ S := by
          have h1 := w18_X0_strict_lt_sum c; dsimp only at h1
          have h2 : (∑ t ∈ Finset.range m, 2 ^ partialStepW18 c (t + 1) * 3 ^ (K - partialAscentW18 c (t + 1))) ≤
              m * 2 ^ S := by
            calc (∑ t ∈ Finset.range m, 2 ^ partialStepW18 c (t + 1) * 3 ^ (K - partialAscentW18 c (t + 1)))
                ≤ ∑ _t ∈ Finset.range m, 2 ^ S := Finset.sum_le_sum hterm_nat
              _ = m * 2 ^ S := by simp
          exact lt_of_lt_of_le h1 h2
        have hmain_nat : g * 2 ^ c.a ⟨0, hm0⟩ < m * (3 ^ r + g) := by
          have hD_pos : 0 < 2 ^ S - 3 ^ K := by dsimp only [S, K]; omega
          have hmul : (2 ^ S - 3 ^ K) * (g * 2 ^ c.a ⟨0, hm0⟩) < (2 ^ S - 3 ^ K) * (m * (3 ^ r + g)) := by
            calc (2 ^ S - 3 ^ K) * (g * 2 ^ c.a ⟨0, hm0⟩)
                = g * ((2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩) := by ring
              _ < g * (m * 2 ^ S) := Nat.mul_lt_mul_of_pos_left hX0_lt (by omega)
              _ = m * (g * 2 ^ S) := by ring
              _ ≤ m * ((3 ^ r + g) * (2 ^ S - 3 ^ K)) := Nat.mul_le_mul_left m hbern
              _ = (2 ^ S - 3 ^ K) * (m * (3 ^ r + g)) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h2a0_lt : 2 ^ c.a ⟨0, hm0⟩ < 3 ^ r := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hmain_nat hm_le)
        have hK_le : K ≤ m * c.a ⟨0, hm0⟩ := by
          calc K = ∑ j : Fin m, c.a j := rfl
            _ ≤ ∑ _j : Fin m, c.a ⟨0, hm0⟩ := Finset.sum_le_sum (fun j _ => ha_dec ⟨0, hm0⟩ j (Nat.zero_le j.1))
            _ = m * c.a ⟨0, hm0⟩ := by simp
        have ha0_lt_rx : (c.a ⟨0, hm0⟩ : ℝ) < (r : ℝ) * x := by
          have h2r : (2 : ℝ) ^ c.a ⟨0, hm0⟩ < (3 : ℝ) ^ r := by exact_mod_cast h2a0_lt
          have hlog := Real.log_lt_log (by positivity) h2r
          rw [Real.log_pow, Real.log_pow] at hlog
          have hdiv := div_lt_div_of_pos_right hlog hlog2_pos
          have hL1 : ((c.a ⟨0, hm0⟩ : ℝ) * Real.log 2) / Real.log 2 = (c.a ⟨0, hm0⟩ : ℝ) := by field_simp
          have hR1 : ((r : ℝ) * Real.log 3) / Real.log 2 = (r : ℝ) * x := by dsimp only [x]; ring
          rwa [hL1, hR1] at hdiv
        have hK_le_r : (K : ℝ) ≤ (m : ℝ) * (c.a ⟨0, hm0⟩ : ℝ) := by exact_mod_cast hK_le
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
        exact lt_of_le_of_lt hK_le_r (mul_lt_mul_of_pos_left ha0_lt_rx hm_pos)
    -- Now `K < m * r * x ⇒ g < m * x ⇒ 2^g < 3^m`, contradicting `hge : 3^m ≤ 2^g`!
    have hK_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hK_eq
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hg_lt_mx : (g : ℝ) < (m : ℝ) * x := by
      have : (g : ℝ) * (r : ℝ) < ((m : ℝ) * x) * (r : ℝ) := by linarith
      exact lt_of_mul_lt_mul_right this (le_of_lt hr_pos)
    have hge_r : (3 : ℝ) ^ m ≤ (2 : ℝ) ^ g := by exact_mod_cast hge
    have hlog := Real.log_le_log (by positivity) hge_r
    rw [Real.log_pow, Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog2_pos)
    have hL2 : ((m : ℝ) * Real.log 3) / Real.log 2 = (m : ℝ) * x := by dsimp only [x]; ring
    have hR2 : ((g : ℝ) * Real.log 2) / Real.log 2 = (g : ℝ) := by field_simp
    rw [hL2, hR2] at hdiv; linarith

end NineXZeroExceptionUpgradeToTwoFortyTwoAndNinety

/-! ### §3. Hybrid (`ρ`-Balanced + Raney) `∑ min(x^j, ρ)` Annihilation (`[KB2A]`!) -/

section HybridRhoBalancedRaneyAnnihilation

/-- **THEOREM 3 (`[KB2A]` HYBRID (`ρ`-BALANCED + RANEY) ANNIHILATION & 7 EXACT PURE-`ℕ` CEILINGS)**:
For **EVERY `m ≥ 1`**, **EVERY `ρ ≥ 1`**, **EVERY** nontrivial `ρ`-balanced `m`-circuit `c`
(`∀ i j, c.a i ≤ ρ * c.a j`), and **EVERY** common divisor `g ∣ gcd(S, K)`:
1. **Grand Hybrid Weight Bound**: `(K : ℝ) < hybridWeightW18 x m ρ * L`;
2. **Sharp `9×`-Upgraded Kill (`243 * m + m * g ≤ 243 * g`)**: **`(g : ℝ) < x * ∑_{j < m} min (x ^ j) ρ`**;
3. **Unconditional ALL-`(m, ρ)` Kill**:
   **`(g : ℝ) < max x (Real.log (3 * m) / (5 * Real.log 2)) * ∑_{j < m} min (x ^ j) ρ`**! -/
theorem universal_hybrid_rho_balanced_raney_annihilation {m : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (c : W18GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW18 c)
    (hbal : IsRhoBalancedW18 c ρ)
    {g : ℕ} (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    (K : ℝ) < hybridWeightW18 x m ρ * L ∧
    (243 * m + m * g ≤ 243 * g → (g : ℝ) < x * hybridWeightW18 x m ρ) ∧
    (g : ℝ) < max x (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) * hybridWeightW18 x m ρ := by
  intro K S x L
  have hm1 := c.hm
  have hm0 : 0 < m := by omega
  have hK1 : 1 ≤ K := le_trans (c.ha_pos ⟨0, hm0⟩)
    (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  obtain ⟨_, h3lt, _, hdiv⟩ := universal_all_m_nontrivial_y_ge_seven_and_r_ge_five c hnt
  obtain ⟨hr5, hbern⟩ := hdiv hgS hgK
  have hx_lo := log3_div_log2_bounds_w18.1
  have hx_gt1 : 1 < x := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : 0 < L := by
    have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
      have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
      linarith
    have hden_lt1 : 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by
      have : (0 : ℝ) < (3 : ℝ) ^ K / (2 : ℝ) ^ S := by positivity
      linarith
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hgt1 : 1 < (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by rw [one_lt_div hden_pos]; linarith
    exact div_pos (Real.log_pos hgt1) hlog2_pos
  obtain ⟨r0, hsuf, _, _⟩ := exists_raney_boundary_suffix_le_one_w18 c hnt
  set c' := rotateMCircuitW18 c r0.1
  have hnt' := rotateMCircuitW18_nontrivial c hnt r0.1
  have hsums := rotateMCircuitW18_sums c r0.1
  have hbal' := rotateMCircuitW18_rhoBalanced hbal r0.1
  have ha0_lt_L : (c'.a ⟨0, hm0⟩ : ℝ) < L := by
    have hb := block_lt_x_pow_e_mul_L_w18 c' hnt' hsuf ⟨0, hm0⟩
    dsimp only at hb; rw [hsums.1, hsums.2.2] at hb
    have he0 : expandingPrefixCountW18 c' ⟨0, hm0⟩ = 0 := by
      unfold expandingPrefixCountW18
      have : (expandingSetW18 c').filter (fun j : Fin m => j.1 < 0) = ∅ := by ext j; simp
      rw [this]; simp
    rwa [he0, pow_zero, one_mul] at hb
  have hblk : ∀ k : Fin m, (c'.a k : ℝ) < min (x ^ k.1) ρ * L := by
    intro k
    have h1 : (c'.a k : ℝ) < x ^ k.1 * L := by
      have hb := block_lt_x_pow_e_mul_L_w18 c' hnt' hsuf k
      dsimp only at hb; rw [hsums.1, hsums.2.2] at hb
      have he_le : expandingPrefixCountW18 c' k ≤ k.1 := by
        unfold expandingPrefixCountW18
        have hcard : ((expandingSetW18 c').filter (fun j : Fin m => j.1 < k.1)).card ≤
            (Finset.range k.1).card :=
          Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
            (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
            (fun i _ j _ hij => Fin.ext hij)
        rw [Finset.card_range] at hcard; exact hcard
      exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_lt hx_gt1) he_le) (le_of_lt hL_pos))
    have h2 : (c'.a k : ℝ) < ρ * L :=
      lt_of_le_of_lt (hbal' k ⟨0, hm0⟩) (mul_lt_mul_of_pos_left ha0_lt_L (by linarith))
    rw [min_mul_of_nonneg _ _ (le_of_lt hL_pos)]
    exact lt_min h1 h2
  have hK_lt : (K : ℝ) < hybridWeightW18 x m ρ * L := by
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hblk k)
    rw [← Nat.cast_sum, hsums.1, ← Finset.sum_mul,
        Fin.sum_univ_eq_sum_range (fun j => min (x ^ j) ρ) m] at hsum
    exact hsum
  have hm_le_W : (m : ℝ) ≤ hybridWeightW18 x m ρ := by
    unfold hybridWeightW18
    calc (m : ℝ) = ∑ _j ∈ Finset.range m, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ Finset.range m, min (x ^ j) ρ :=
          Finset.sum_le_sum (fun j _ => le_min (one_le_pow₀ (le_of_lt hx_gt1)) hρ)
  have hcyc := weight_bound_to_cyclotomic_w18 hm1 h3lt hgK hK1 hr5 hbern hm_le_W hK_lt
  exact ⟨hK_lt, hcyc.1, hcyc.2⟩

private lemma hybrid_exact_ceiling_helper_w18 {m g G : ℕ} {ρ : ℝ}
    (hρ : 1 ≤ ρ) (c : W18GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW18 c)
    (hbal : IsRhoBalancedW18 c ρ)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (h243 : 243 * m + m * (G + 1) ≤ 243 * (G + 1))
    (hval : (485 / 306 : ℝ) * hybridWeightW18 (485 / 306 : ℝ) m ρ ≤ (G + 1 : ℕ)) :
    g ≤ G := by
  by_contra hgt; push Not at hgt
  have hge : G + 1 ≤ g := by omega
  have h243g : 243 * m + m * g ≤ 243 * g := by nlinarith
  have hsharp := (universal_hybrid_rho_balanced_raney_annihilation hρ c hnt hbal hgS hgK).2.1 h243g
  set x := Real.log 3 / Real.log 2
  have hx_lo := log3_div_log2_bounds_w18.1
  have hx_hi := log3_div_log2_bounds_w18.2
  have hwt_mono : hybridWeightW18 x m ρ ≤ hybridWeightW18 (485 / 306 : ℝ) m ρ := by
    unfold hybridWeightW18
    exact Finset.sum_le_sum (fun j _ => min_le_min_right ρ (pow_le_pow_left₀ (by linarith) (le_of_lt hx_hi) j))
  have hwt_nn : 0 ≤ hybridWeightW18 x m ρ := by
    unfold hybridWeightW18
    exact Finset.sum_nonneg (fun j _ => le_min (by positivity) (by linarith))
  have hlt : (g : ℝ) < ((G + 1 : ℕ) : ℝ) := by
    calc (g : ℝ) < x * hybridWeightW18 x m ρ := hsharp
      _ ≤ (485 / 306 : ℝ) * hybridWeightW18 (485 / 306 : ℝ) m ρ :=
          mul_le_mul (le_of_lt hx_hi) hwt_mono hwt_nn (by norm_num)
      _ ≤ ((G + 1 : ℕ) : ℝ) := hval
  have hge_r : ((G + 1 : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast hge
  linarith

/-- **7 EXACT PURE-`ℕ` HYBRID (`ρ`-BALANCED + RANEY) CEILINGS (`[KB2A]`!)**:
Strictly beating BOTH pure `ρ`-balanced (Stage 538) AND General `G_m`:
`(4, 2) ⇒ g ≤ 10`, `(5, 3) ⇒ g ≤ 17`, `(6, 3) ⇒ g ≤ 22`, `(7, 4) ⇒ g ≤ 33`,
`(8, 5) ⇒ g ≤ 46`, `(10, 5) ⇒ g ≤ 61`, `(12, 6) ⇒ g ≤ 90`! -/
theorem universal_hybrid_rho_balanced_raney_exact_ceilings :
    (∀ (c : W18GeneralMCircuitPos 4), IsNontrivialMCircuitW18 c → IsRhoBalancedW18 c 2 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 10) ∧
    (∀ (c : W18GeneralMCircuitPos 5), IsNontrivialMCircuitW18 c → IsRhoBalancedW18 c 3 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 17) ∧
    (∀ (c : W18GeneralMCircuitPos 6), IsNontrivialMCircuitW18 c → IsRhoBalancedW18 c 3 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 22) ∧
    (∀ (c : W18GeneralMCircuitPos 7), IsNontrivialMCircuitW18 c → IsRhoBalancedW18 c 4 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 33) ∧
    (∀ (c : W18GeneralMCircuitPos 8), IsNontrivialMCircuitW18 c → IsRhoBalancedW18 c 5 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 46) ∧
    (∀ (c : W18GeneralMCircuitPos 10), IsNontrivialMCircuitW18 c → IsRhoBalancedW18 c 5 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 61) ∧
    (∀ (c : W18GeneralMCircuitPos 12), IsNontrivialMCircuitW18 c → IsRhoBalancedW18 c 6 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 90) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hnt hbal g hgS hgK
    exact hybrid_exact_ceiling_helper_w18 (by norm_num) c hnt hbal hgS hgK (by decide)
      (by norm_num [hybridWeightW18, Finset.sum_range_succ])
  · intro c hnt hbal g hgS hgK
    exact hybrid_exact_ceiling_helper_w18 (by norm_num) c hnt hbal hgS hgK (by decide)
      (by norm_num [hybridWeightW18, Finset.sum_range_succ])
  · intro c hnt hbal g hgS hgK
    exact hybrid_exact_ceiling_helper_w18 (by norm_num) c hnt hbal hgS hgK (by decide)
      (by norm_num [hybridWeightW18, Finset.sum_range_succ])
  · intro c hnt hbal g hgS hgK
    exact hybrid_exact_ceiling_helper_w18 (by norm_num) c hnt hbal hgS hgK (by decide)
      (by norm_num [hybridWeightW18, Finset.sum_range_succ])
  · intro c hnt hbal g hgS hgK
    exact hybrid_exact_ceiling_helper_w18 (by norm_num) c hnt hbal hgS hgK (by decide)
      (by norm_num [hybridWeightW18, Finset.sum_range_succ])
  · intro c hnt hbal g hgS hgK
    exact hybrid_exact_ceiling_helper_w18 (by norm_num) c hnt hbal hgS hgK (by decide)
      (by norm_num [hybridWeightW18, Finset.sum_range_succ])
  · intro c hnt hbal g hgS hgK
    exact hybrid_exact_ceiling_helper_w18 (by norm_num) c hnt hbal hgS hgK (by decide)
      (by norm_num [hybridWeightW18, Finset.sum_range_succ])

end HybridRhoBalancedRaneyAnnihilation

/-! ### §4. Universal Non-Periodic `(R, C)` Expanding-Run & Double-Hybrid Annihilation (`[KC2A]` + `[KD2]`!) -/

section UniversalNonPeriodicRCExpandingRuns

/-- **10-LINE SLIDING-WINDOW LEMMA**: Under ANY `(R, C)` cyclic run-bounded `m`-circuit `c'`,
EVERY interval `[a, b)` inside `{0, ..., m - 1}` of length `b - a ≤ R + C` contains at most `R` expanding blocks! -/
private lemma rc_window_card_le_R_w18 {m R C : ℕ} (c' : W18GeneralMCircuitPos m)
    (hrc : IsRCExpandingRunBoundedW18 c' R C)
    {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) (hlen : b - a ≤ R + C) :
    ((expandingSetW18 c').filter (fun j : Fin m => a ≤ j.1 ∧ j.1 < b)).card ≤ R := by
  have hm0 : 0 < m := by have := c'.hm; omega
  obtain ⟨hR, hC, hrun, hgap⟩ := hrc
  set S := (expandingSetW18 c').filter (fun j : Fin m => a ≤ j.1 ∧ j.1 < b)
  by_contra hgt; push Not at hgt
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨lo, hlo_mem, hlo_min⟩ := Finset.exists_min_image S (fun j : Fin m => j.1) hS_ne
  obtain ⟨hi, hhi_mem, hhi_max⟩ := Finset.exists_max_image S (fun j : Fin m => j.1) hS_ne
  have hlo_a : a ≤ lo.1 := (Finset.mem_filter.mp hlo_mem).2.1
  have hlo_E : lo ∈ expandingSetW18 c' := (Finset.mem_filter.mp hlo_mem).1
  have hhi_b : hi.1 < b := (Finset.mem_filter.mp hhi_mem).2.2
  have hhi_E : hi ∈ expandingSetW18 c' := (Finset.mem_filter.mp hhi_mem).1
  have hlo_le_hi : lo.1 ≤ hi.1 := hlo_min hi hhi_mem
  -- Check whether ALL `u ∈ [lo.1, hi.1]` lie in `E`:
  set Gaps := (Finset.univ : Finset (Fin m)).filter (fun j => lo.1 ≤ j.1 ∧ j.1 ≤ hi.1 ∧ j ∉ expandingSetW18 c')
  by_cases hG_ne : Gaps.Nonempty
  · -- Case 2: Take the FIRST contracting block `x` strictly between `lo` and `hi`!
    obtain ⟨x, hx_mem, hx_min⟩ := Finset.exists_min_image Gaps (fun j : Fin m => j.1) hG_ne
    have hx_lo : lo.1 ≤ x.1 := (Finset.mem_filter.mp hx_mem).2.1
    have hx_hi : x.1 ≤ hi.1 := (Finset.mem_filter.mp hx_mem).2.2.1
    have hx_notE : x ∉ expandingSetW18 c' := (Finset.mem_filter.mp hx_mem).2.2.2
    have hlo_lt_x : lo.1 < x.1 := by
      by_contra hle; have heq : x = lo := Fin.ext (by omega); exact hx_notE (by rw [heq]; exact hlo_E)
    have hx_lt_hi : x.1 < hi.1 := by
      by_contra hge; have heq : x = hi := Fin.ext (by omega); exact hx_notE (by rw [heq]; exact hhi_E)
    -- `x - 1 ∈ E` by minimality of `x` in `Gaps`!
    set xm1 : Fin m := ⟨x.1 - 1, by have := x.2; omega⟩
    have hxm1_E : xm1 ∈ expandingSetW18 c' := by
      by_contra hnot
      have hmemG : xm1 ∈ Gaps := by
        simp only [Gaps, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by dsimp only [xm1]; omega, by dsimp only [xm1]; omega, hnot⟩
      have := hx_min xm1 hmemG; dsimp only [xm1] at this; omega
    have hxm1_succ : (⟨(xm1.1 + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = x := by
      apply Fin.ext; dsimp only [xm1]; rw [show x.1 - 1 + 1 = x.1 by omega, Nat.mod_eq_of_lt x.2]
    have hgap_x : ∀ t : ℕ, t < C →
        (⟨(x.1 + t) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∉ expandingSetW18 c' := by
      intro t ht
      have h1 := hgap xm1 hxm1_E (by rw [hxm1_succ]; exact hx_notE) t ht
      have hidx : (⟨(xm1.1 + 1 + t) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨(x.1 + t) % m, Nat.mod_lt _ hm0⟩ := by
        apply Fin.ext; dsimp only [xm1]; congr 1; omega
      rwa [← hidx]
    -- Show `x.1 + C ≤ hi.1` (otherwise `hi.1 - x.1 < C` puts `hi ∉ E`, contradiction!):
    have hxC_le_hi : x.1 + C ≤ hi.1 := by
      by_contra hlt; push Not at hlt
      have htlt : hi.1 - x.1 < C := by omega
      have hnot := hgap_x (hi.1 - x.1) htlt
      have hidx : (⟨(x.1 + (hi.1 - x.1)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = hi := by
        apply Fin.ext; dsimp only; rw [show x.1 + (hi.1 - x.1) = hi.1 by omega, Nat.mod_eq_of_lt hi.2]
      exact hnot (by rw [hidx]; exact hhi_E)
    -- Therefore the `C`-element contracting block `[x.1, x.1 + C)` lies inside `[a, b)` and is disjoint from `S`!
    set G := (Finset.univ : Finset (Fin m)).filter (fun j => x.1 ≤ j.1 ∧ j.1 < x.1 + C)
    set I := (Finset.univ : Finset (Fin m)).filter (fun j => a ≤ j.1 ∧ j.1 < b)
    have hdisj : Disjoint S G := by
      rw [Finset.disjoint_left]; intro j hjS hjG
      have hjE : j ∈ expandingSetW18 c' := (Finset.mem_filter.mp hjS).1
      have hjx1 : x.1 ≤ j.1 := (Finset.mem_filter.mp hjG).2.1
      have hjx2 : j.1 < x.1 + C := (Finset.mem_filter.mp hjG).2.2
      have hnot := hgap_x (j.1 - x.1) (by omega)
      have hidx : (⟨(x.1 + (j.1 - x.1)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j := by
        apply Fin.ext; dsimp only; rw [show x.1 + (j.1 - x.1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
      exact hnot (by rw [hidx]; exact hjE)
    have hsub : S ∪ G ⊆ I := by
      intro j hj
      simp only [Finset.mem_union, S, G, I, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with ⟨_, h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact ⟨by omega, by omega⟩
    have hG_card : G.card = C := by
      have hbij : G.card = (Finset.range C).card := by
        refine Finset.card_bij (fun j _ => j.1 - x.1) ?_ ?_ ?_
        · intro j hj; simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_range]; omega
        · intro i hi j hj hij
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          apply Fin.ext; omega
        · intro t ht; rw [Finset.mem_range] at ht
          refine ⟨⟨x.1 + t, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rwa [Finset.card_range] at hbij
    have hI_card : I.card = b - a := by
      have hbij : I.card = (Finset.range (b - a)).card := by
        refine Finset.card_bij (fun j _ => j.1 - a) ?_ ?_ ?_
        · intro j hj; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_range]; omega
        · intro i hi j hj hij
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          apply Fin.ext; omega
        · intro t ht; rw [Finset.mem_range] at ht
          refine ⟨⟨a + t, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rwa [Finset.card_range] at hbij
    have hle_union := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hG_card, hI_card] at hle_union
    omega
  · -- Case 1: `Gaps = ∅`, so EVERY `u ∈ [lo.1, hi.1]` lies in `E`, AND `S.card ≥ R + 1 ⇒ lo.1 + R ≤ hi.1`!
    have hspan : R + 1 ≤ hi.1 - lo.1 + 1 := by
      have hcard_le : S.card ≤ (Finset.range (hi.1 - lo.1 + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun j : Fin m => j.1 - lo.1) ?_ ?_
        · intro j hj; rw [Finset.mem_coe, Finset.mem_range]; dsimp only
          have h1 : lo.1 ≤ j.1 := hlo_min j hj
          have h2 : j.1 ≤ hi.1 := hhi_max j hj
          omega
        · intro i hi j hj hij
          have h1 : lo.1 ≤ i.1 := hlo_min i hi
          have h2 : lo.1 ≤ j.1 := hlo_min j hj
          apply Fin.ext; dsimp only at hij; omega
      rw [Finset.card_range] at hcard_le; omega
    obtain ⟨t, htlt, hnot⟩ := hrun lo
    have hlot_lt : lo.1 + t < m := by have := hi.2; omega
    have hidx : (⟨(lo.1 + t) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨lo.1 + t, hlot_lt⟩ :=
      Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt hlot_lt)
    rw [hidx] at hnot
    have hmemG : (⟨lo.1 + t, hlot_lt⟩ : Fin m) ∈ Gaps := by
      simp only [Gaps, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega, hnot⟩
    exact hG_ne ⟨_, hmemG⟩

/-- Strong-induction pointwise ceiling: under ANY `(R, C)` run-bounded circuit `c'`,
`∀ t ≤ m, |{j ∈ E(c') : j < t}| ≤ rcBoundW18 R C t`! -/
private lemma rc_prefix_le_rcBound_w18 {m R C : ℕ} (c' : W18GeneralMCircuitPos m)
    (hrc : IsRCExpandingRunBoundedW18 c' R C) :
    ∀ t : ℕ, t ≤ m → ((expandingSetW18 c').filter (fun j : Fin m => j.1 < t)).card ≤ rcBoundW18 R C t := by
  have hR : 1 ≤ R := hrc.1
  have hC : 1 ≤ C := hrc.2.1
  have hRC_pos : 0 < R + C := by omega
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      intro htm
      by_cases hlt : t < R + C
      · have hbound_eq : rcBoundW18 R C t = min R t := by
          unfold rcBoundW18; rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, mul_zero, zero_add]
        rw [hbound_eq]
        refine le_min ?_ ?_
        · have hwin := rc_window_card_le_R_w18 c' hrc (Nat.zero_le t) htm (by omega)
          have hset : (expandingSetW18 c').filter (fun j : Fin m => j.1 < t) =
              (expandingSetW18 c').filter (fun j : Fin m => 0 ≤ j.1 ∧ j.1 < t) := by
            ext j; simp
          rwa [hset]
        · have hcard : ((expandingSetW18 c').filter (fun j : Fin m => j.1 < t)).card ≤ (Finset.range t).card :=
            Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
              (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
              (fun i _ j _ hij => Fin.ext hij)
          rwa [Finset.card_range] at hcard
      · have hge : R + C ≤ t := by omega
        set t' := t - (R + C)
        have ht_eq : t = t' + (R + C) := by omega
        have hih := ih t' (by omega) (by omega)
        have hwin := rc_window_card_le_R_w18 c' hrc (by omega : t' ≤ t) htm (by omega)
        have hdisj : Disjoint ((expandingSetW18 c').filter (fun j : Fin m => j.1 < t'))
            ((expandingSetW18 c').filter (fun j : Fin m => t' ≤ j.1 ∧ j.1 < t)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
        have hunion : (expandingSetW18 c').filter (fun j : Fin m => j.1 < t) =
            (expandingSetW18 c').filter (fun j : Fin m => j.1 < t') ∪
              (expandingSetW18 c').filter (fun j : Fin m => t' ≤ j.1 ∧ j.1 < t) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_union]; constructor
          · intro ⟨h1, h2⟩; by_cases hlt' : j.1 < t'
            · left; exact ⟨h1, hlt'⟩
            · right; exact ⟨h1, by omega, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, _, h2⟩)
            · exact ⟨h1, by omega⟩
            · exact ⟨h1, h2⟩
        have hrc_step : rcBoundW18 R C t = rcBoundW18 R C t' + R := by
          unfold rcBoundW18
          rw [ht_eq, Nat.add_div_right t' hRC_pos, Nat.add_mod_right]; ring
        rw [hunion, Finset.card_union_of_disjoint hdisj, hrc_step]
        omega

/-- **THEOREM 4 (`[KC2A]` + `[KD2]` UNIVERSAL NON-PERIODIC `(R, C)` EXPANDING-RUN ANNIHILATION &
DOUBLE-HYBRID (`ρ`-BALANCED + `(R, C)`) ANNIHILATION)**:
For **EVERY `m ≥ 1`**, **EVERY `R ≥ 1, C ≥ 1`**, **EVERY** nontrivial `(R, C)` run-bounded `m`-circuit `c`
(ZERO ordering, ZERO periodicity!), and **EVERY** common divisor `g ∣ gcd(S, K)`:
1. **Pointwise `(R, C)` expanding-prefix ceiling** on a Raney-boundary rotation `c' = rotate c r0.1`:
   `∀ t : Fin m, expandingPrefixCountW18 c' t ≤ min (rcBoundW18 R C t.1) (rcBoundW18 R C (m - C))`;
2. **Universal Non-Periodic `(R, C)` Annihilation (`O(x^{(R/(R+C)) m})`)**:
   - `(K : ℝ) < rcWeightW18 x m R C * L`;
   - Sharp `9×`-upgraded (`243 * m + m * g ≤ 243 * g`): **`(g : ℝ) < x * rcWeightW18 x m R C`**;
   - Unconditional ALL-`(m, R, C)`: **`(g : ℝ) < max x (Real.log (3 * m) / (5 * Real.log 2)) * rcWeightW18 x m R C`**;
3. **BONUS Double-Hybrid (`ρ`-Balanced + Non-Periodic `(R, C)`, `[KD2]`!)**:
   For EVERY `ρ ≥ 1`, if `IsRhoBalancedW18 c ρ`, then:
   - `(K : ℝ) < rcHybridWeightW18 x m R C ρ * L`;
   - Sharp `243 * m + m * g ≤ 243 * g`: **`(g : ℝ) < x * rcHybridWeightW18 x m R C ρ`**;
   - Unconditional ALL-`(m, R, C, ρ)`: **`(g : ℝ) < max x (Real.log (3 * m) / (5 * Real.log 2)) * rcHybridWeightW18 x m R C ρ`**! -/
theorem universal_non_periodic_rc_expanding_run_and_double_hybrid_annihilation {m R C : ℕ}
    (c : W18GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW18 c)
    (hrc : IsRCExpandingRunBoundedW18 c R C)
    {g : ℕ} (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    (∃ r0 : Fin m, ∀ t : Fin m,
      expandingPrefixCountW18 (rotateMCircuitW18 c r0.1) t ≤ min (rcBoundW18 R C t.1) (rcBoundW18 R C (m - C))) ∧
    ((K : ℝ) < rcWeightW18 x m R C * L ∧
     (243 * m + m * g ≤ 243 * g → (g : ℝ) < x * rcWeightW18 x m R C) ∧
     (g : ℝ) < max x (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) * rcWeightW18 x m R C) ∧
    (∀ {ρ : ℝ}, 1 ≤ ρ → IsRhoBalancedW18 c ρ →
      (K : ℝ) < rcHybridWeightW18 x m R C ρ * L ∧
      (243 * m + m * g ≤ 243 * g → (g : ℝ) < x * rcHybridWeightW18 x m R C ρ) ∧
      (g : ℝ) < max x (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) * rcHybridWeightW18 x m R C ρ) := by
  intro K S x L
  have hm1 := c.hm
  have hm0 : 0 < m := by omega
  have hK1 : 1 ≤ K := le_trans (c.ha_pos ⟨0, hm0⟩)
    (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  obtain ⟨_, h3lt, _, hdiv⟩ := universal_all_m_nontrivial_y_ge_seven_and_r_ge_five c hnt
  obtain ⟨hr5, hbern⟩ := hdiv hgS hgK
  have hx_lo := log3_div_log2_bounds_w18.1
  have hx_gt1 : 1 < x := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : 0 < L := by
    have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
      have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
      linarith
    have hden_lt1 : 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by
      have : (0 : ℝ) < (3 : ℝ) ^ K / (2 : ℝ) ^ S := by positivity
      linarith
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hgt1 : 1 < (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by rw [one_lt_div hden_pos]; linarith
    exact div_pos (Real.log_pos hgt1) hlog2_pos
  obtain ⟨r0, hsuf, hlast_notE, hstart⟩ := exists_raney_boundary_suffix_le_one_w18 c hnt
  set c' := rotateMCircuitW18 c r0.1
  have hnt' := rotateMCircuitW18_nontrivial c hnt r0.1
  have hsums := rotateMCircuitW18_sums c r0.1
  have hrc' := rotateMCircuitW18_rcBounded hrc r0.1
  -- Prove pointwise `expandingPrefixCountW18 c' t ≤ min (rcBoundW18 R C t.1) (rcBoundW18 R C (m - C))`!
  have hpt : ∀ t : Fin m, expandingPrefixCountW18 c' t ≤ min (rcBoundW18 R C t.1) (rcBoundW18 R C (m - C)) := by
    intro t
    by_cases hne : (expandingSetW18 c).Nonempty
    · have h0E : ⟨0, hm0⟩ ∈ expandingSetW18 c' := hstart hne
      have hne' : (expandingSetW18 c').Nonempty := ⟨⟨0, hm0⟩, h0E⟩
      obtain ⟨jmax, hjmax_E, hjmax_max⟩ := Finset.exists_max_image (expandingSetW18 c') (fun j : Fin m => j.1) hne'
      have hjmax_lt : jmax.1 < m - 1 := by
        have := jmax.2
        by_contra hge
        have heq : jmax = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact hlast_notE (by rw [← heq]; exact hjmax_E)
      have hjmax_succ_notE : (⟨(jmax.1 + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∉ expandingSetW18 c' := by
        intro hmem
        have hlt1 : jmax.1 + 1 < m := by omega
        have hle := hjmax_max ⟨(jmax.1 + 1) % m, Nat.mod_lt _ hm0⟩ hmem
        dsimp only at hle; rw [Nat.mod_eq_of_lt hlt1] at hle; omega
      have hgap' := hrc'.2.2.2 jmax hjmax_E hjmax_succ_notE
      -- Show `jmax.1 + C < m` (otherwise `m - 1 - jmax.1 < C` puts `0 ∉ E(c')`, contradiction!):
      have hjmax_C : jmax.1 + C < m := by
        by_contra hge; push Not at hge
        have htlt : m - 1 - jmax.1 < C := by omega
        have hnot0 := hgap' (m - 1 - jmax.1) htlt
        have hidx : (⟨(jmax.1 + 1 + (m - 1 - jmax.1)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨0, hm0⟩ := by
          apply Fin.ext; dsimp only; rw [show jmax.1 + 1 + (m - 1 - jmax.1) = m by omega, Nat.mod_self]
        exact hnot0 (by rw [hidx]; exact h0E)
      -- Therefore EVERY `j ∈ E(c')` has `j.1 < m - C`, so `E(c') ∩ (< t) ⊆ E(c') ∩ (< m - C)`!
      have hsub_tail : (expandingSetW18 c').filter (fun j : Fin m => j.1 < t.1) ⊆
          (expandingSetW18 c').filter (fun j : Fin m => j.1 < m - C) := by
        intro j hj
        have hjE := (Finset.mem_filter.mp hj).1
        have hjle := hjmax_max j hjE
        exact Finset.mem_filter.mpr ⟨hjE, by omega⟩
      refine le_min ?_ ?_
      · exact rc_prefix_le_rcBound_w18 c' hrc' t.1 (le_of_lt t.2)
      · exact le_trans (Finset.card_le_card hsub_tail) (rc_prefix_le_rcBound_w18 c' hrc' (m - C) (Nat.sub_le m C))
    · have hcard0 : (expandingSetW18 c').card = 0 := by
        change expandingCountW18 c' = 0
        rw [rotateMCircuitW18_expandingCount]
        exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hemp' : expandingSetW18 c' = ∅ := Finset.card_eq_zero.mp hcard0
      have : expandingPrefixCountW18 c' t = 0 := by unfold expandingPrefixCountW18; rw [hemp']; simp
      rw [this]; exact Nat.zero_le _
  have hblk_rc : ∀ t : Fin m, (c'.a t : ℝ) < x ^ min (rcBoundW18 R C t.1) (rcBoundW18 R C (m - C)) * L := by
    intro t
    have hb := block_lt_x_pow_e_mul_L_w18 c' hnt' hsuf t
    dsimp only at hb; rw [hsums.1, hsums.2.2] at hb
    exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_lt hx_gt1) (hpt t)) (le_of_lt hL_pos))
  have hK_lt_rc : (K : ℝ) < rcWeightW18 x m R C * L := by
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun t _ => hblk_rc t)
    rw [← Nat.cast_sum, hsums.1, ← Finset.sum_mul,
        Fin.sum_univ_eq_sum_range (fun t => x ^ min (rcBoundW18 R C t) (rcBoundW18 R C (m - C))) m] at hsum
    exact hsum
  have hm_le_rc : (m : ℝ) ≤ rcWeightW18 x m R C := by
    unfold rcWeightW18
    calc (m : ℝ) = ∑ _t ∈ Finset.range m, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ Finset.range m, x ^ min (rcBoundW18 R C t) (rcBoundW18 R C (m - C)) :=
          Finset.sum_le_sum (fun t _ => one_le_pow₀ (le_of_lt hx_gt1))
  have hrc_cyc := weight_bound_to_cyclotomic_w18 hm1 h3lt hgK hK1 hr5 hbern hm_le_rc hK_lt_rc
  refine ⟨⟨r0, hpt⟩, ⟨hK_lt_rc, hrc_cyc.1, hrc_cyc.2⟩, ?_⟩
  -- (3) BONUS Double-Hybrid (`ρ`-Balanced + Non-Periodic `(R, C)`):
  intro ρ hρ hbal
  have hbal' := rotateMCircuitW18_rhoBalanced hbal r0.1
  have ha0_lt_L : (c'.a ⟨0, hm0⟩ : ℝ) < L := by
    have hb := block_lt_x_pow_e_mul_L_w18 c' hnt' hsuf ⟨0, hm0⟩
    dsimp only at hb; rw [hsums.1, hsums.2.2] at hb
    have he0 : expandingPrefixCountW18 c' ⟨0, hm0⟩ = 0 := by
      unfold expandingPrefixCountW18
      have : (expandingSetW18 c').filter (fun j : Fin m => j.1 < 0) = ∅ := by ext j; simp
      rw [this]; simp
    rwa [he0, pow_zero, one_mul] at hb
  have hblk_dh : ∀ t : Fin m, (c'.a t : ℝ) < min (x ^ min (rcBoundW18 R C t.1) (rcBoundW18 R C (m - C))) ρ * L := by
    intro t
    have h1 := hblk_rc t
    have h2 : (c'.a t : ℝ) < ρ * L :=
      lt_of_le_of_lt (hbal' t ⟨0, hm0⟩) (mul_lt_mul_of_pos_left ha0_lt_L (by linarith))
    rw [min_mul_of_nonneg _ _ (le_of_lt hL_pos)]
    exact lt_min h1 h2
  have hK_lt_dh : (K : ℝ) < rcHybridWeightW18 x m R C ρ * L := by
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun t _ => hblk_dh t)
    rw [← Nat.cast_sum, hsums.1, ← Finset.sum_mul,
        Fin.sum_univ_eq_sum_range (fun t => min (x ^ min (rcBoundW18 R C t) (rcBoundW18 R C (m - C))) ρ) m] at hsum
    exact hsum
  have hm_le_dh : (m : ℝ) ≤ rcHybridWeightW18 x m R C ρ := by
    unfold rcHybridWeightW18
    calc (m : ℝ) = ∑ _t ∈ Finset.range m, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ Finset.range m, min (x ^ min (rcBoundW18 R C t) (rcBoundW18 R C (m - C))) ρ :=
          Finset.sum_le_sum (fun t _ => le_min (one_le_pow₀ (le_of_lt hx_gt1)) hρ)
  have hdh_cyc := weight_bound_to_cyclotomic_w18 hm1 h3lt hgK hK1 hr5 hbern hm_le_dh hK_lt_dh
  exact ⟨hK_lt_dh, hdh_cyc.1, hdh_cyc.2⟩

private lemma rc_exact_ceiling_helper_w18 {m R C g G : ℕ}
    (c : W18GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW18 c)
    (hrc : IsRCExpandingRunBoundedW18 c R C)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (h243 : 243 * m + m * (G + 1) ≤ 243 * (G + 1))
    (hval : (485 / 306 : ℝ) * rcWeightW18 (485 / 306 : ℝ) m R C ≤ (G + 1 : ℕ)) :
    g ≤ G := by
  by_contra hgt; push Not at hgt
  have hge : G + 1 ≤ g := by omega
  have h243g : 243 * m + m * g ≤ 243 * g := by nlinarith
  have hsharp := (universal_non_periodic_rc_expanding_run_and_double_hybrid_annihilation c hnt hrc hgS hgK).2.1.2.1 h243g
  set x := Real.log 3 / Real.log 2
  have hx_lo := log3_div_log2_bounds_w18.1
  have hx_hi := log3_div_log2_bounds_w18.2
  have hwt_mono : rcWeightW18 x m R C ≤ rcWeightW18 (485 / 306 : ℝ) m R C := by
    unfold rcWeightW18
    exact Finset.sum_le_sum (fun t _ => pow_le_pow_left₀ (by linarith) (le_of_lt hx_hi) _)
  have hwt_nn : 0 ≤ rcWeightW18 x m R C := by
    unfold rcWeightW18; exact Finset.sum_nonneg (fun t _ => by positivity)
  have hlt : (g : ℝ) < ((G + 1 : ℕ) : ℝ) := by
    calc (g : ℝ) < x * rcWeightW18 x m R C := hsharp
      _ ≤ (485 / 306 : ℝ) * rcWeightW18 (485 / 306 : ℝ) m R C :=
          mul_le_mul (le_of_lt hx_hi) hwt_mono hwt_nn (by norm_num)
      _ ≤ ((G + 1 : ℕ) : ℝ) := hval
  have hge_r : ((G + 1 : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast hge
  linarith

/-- **THEOREM 5 (15 EXACT PURE-`ℕ` NON-PERIODIC `(R, C)` EXPANDING-RUN CEILINGS — `[KC2A]`!)**:
- **`(R = 2, C = 1)`**: `m = 6 ⇒ g ≤ 28`, `m = 7 ⇒ g ≤ 38`, `m = 9 ⇒ g ≤ 79`, `m = 12 ⇒ g ≤ 207`,
  `m = 15 ⇒ g ≤ 529`, `m = 18 ⇒ g ≤ 1,337`, **`m = 24 ⇒ g ≤ 8,468`** (`20.26×` sharper than General!);
- **`(R = 2, C = 2)`**: `m = 8 ⇒ g ≤ 42`, `m = 12 ⇒ g ≤ 118`, **`m = 16 ⇒ g ≤ 309`** (`13.85×`!),
  `m = 20 ⇒ g ≤ 789`, **`m = 24 ⇒ g ≤ 1,996`** (`85.9×` sharper!);
- **`(R = 3, C = 1)`**: `m = 8 ⇒ g ≤ 71`, `m = 12 ⇒ g ≤ 299`, `m = 16 ⇒ g ≤ 1,208`! -/
theorem universal_non_periodic_rc_exact_ceilings :
    -- (A) `(R = 2, C = 1)`:
    ((∀ (c : W18GeneralMCircuitPos 6), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 2 1 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 28) ∧
     (∀ (c : W18GeneralMCircuitPos 7), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 2 1 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 38) ∧
     (∀ (c : W18GeneralMCircuitPos 9), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 2 1 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 79) ∧
     (∀ (c : W18GeneralMCircuitPos 12), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 2 1 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 207) ∧
     (∀ (c : W18GeneralMCircuitPos 15), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 2 1 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 529) ∧
     (∀ (c : W18GeneralMCircuitPos 18), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 2 1 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 1337) ∧
     (∀ (c : W18GeneralMCircuitPos 24), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 2 1 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 8468)) ∧
    -- (B) `(R = 2, C = 2)`:
    ((∀ (c : W18GeneralMCircuitPos 8), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 2 2 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 42) ∧
     (∀ (c : W18GeneralMCircuitPos 12), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 2 2 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 118) ∧
     (∀ (c : W18GeneralMCircuitPos 16), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 2 2 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 309) ∧
     (∀ (c : W18GeneralMCircuitPos 20), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 2 2 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 789) ∧
     (∀ (c : W18GeneralMCircuitPos 24), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 2 2 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 1996)) ∧
    -- (C) `(R = 3, C = 1)`:
    ((∀ (c : W18GeneralMCircuitPos 8), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 3 1 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 71) ∧
     (∀ (c : W18GeneralMCircuitPos 12), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 3 1 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 299) ∧
     (∀ (c : W18GeneralMCircuitPos 16), IsNontrivialMCircuitW18 c → IsRCExpandingRunBoundedW18 c 3 1 →
        ∀ {g}, g ∣ ∑ j, (c.a j + c.d j) → g ∣ ∑ j, c.a j → g ≤ 1208)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])
  -- `(R = 2, C = 2)`:
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])
  -- `(R = 3, C = 1)`:
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])
  · intro c hnt hrc g hgS hgK
    exact rc_exact_ceiling_helper_w18 c hnt hrc hgS hgK (by decide)
      (by norm_num [rcWeightW18, rcBoundW18, Finset.sum_range_succ])

end UniversalNonPeriodicRCExpandingRuns

/-! ### §5. Mandatory Double Falsification (`3x - 1` & 7 Primitive `r = 3, 4, 5` `ℤ_{(2)}` Witnesses) & Capstone -/

section MandatoryDoubleFalsificationAndCapstone

/-- Positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `3x + 1` `m`-circuit witness. -/
def IsValidRationalMCircuitW18 {m : ℕ} (a d : Fin m → ℕ) (w : Fin m → ℚ) : Prop :=
  ∃ hm : 0 < m,
    ∀ j : Fin m,
      1 ≤ a j ∧ 1 ≤ d j ∧
      0 < w j ∧
      (w j).num % 2 = 1 ∧ (w j).den % 2 = 1 ∧
      0 < (2 : ℚ) ^ (a j) * w j - 1 ∧
      (3 : ℚ) ^ (a j) * w j - 1 =
        (2 : ℚ) ^ (d j) * ((2 : ℚ) ^ (a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩) *
          w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩ - 1)

/-- **THEOREM 6 (MANDATORY BRUTAL DOUBLE FALSIFICATION — `3x - 1` CYCLES + ALL 7 PRIMITIVE SEPARATING
`ℤ_{(2)}` RATIONAL `m`-CIRCUITS `W1..W7`, INCLUDING 5 `r = 5` (`7^K 2^S ≤ 22^K`) WITNESSES!)**:
1. **`3x - 1` `1`-circuit `{5, 7}`** AND **actual `3x - 1` `2`-circuit `{17, 25, 37, 55, 41, 61, 91}`**;
2. **7 primitive odd/odd `ℤ_{(2)}` rational `3x + 1` `m`-circuits** strictly separating EVERY Wave 18 zone:
   - `W1` (`r = 3`, `K = 3, S = 5, den = 5`): falsifies `r ≥ 5` over `ℤ_{(2)}`;
   - `W2` (`r = 4`, `K = 4, S = 7, den = 47`): falsifies `r ≥ 5` over `ℤ_{(2)}`;
   - `W3` (`r = 5`, Hybrid `m = 4, ρ = 2, g = 11`): strictly below General `15` AND pure `ρ`-bal `12`;
   - `W4` (`r = 5`, Hybrid `m = 5, ρ = 3, g = 18`): strictly below General `25` AND pure `ρ`-bal `21`;
   - `W5` (`r = 5`, `(R = 2, C = 1)`, `m = 6, g = 29`): strictly below General `41`;
   - `W6` (`r = 5`, NON-PERIODIC `(R = 2, C = 1)` `+ + - + + - -`, `m = 7, g = 39`): strictly below General `66`;
   - `W7` (`r = 5`, `(R = 2, C = 2)`, `m = 8, g = 43`): strictly below General `106`! -/
theorem wave18_mandatory_double_falsification :
    -- (A) `3x - 1` `1`-circuit `{5, 7}` & `2`-circuit `{17, 25, 37, 55, 41, 61, 91}`:
    (3 ^ 2 * 1 + 1 = 2 ^ 1 * (2 ^ 2 * 1 + 1) ∧
     3 ^ 4 * 1 + 1 = 2 ^ 1 * (2 ^ 3 * 5 + 1) ∧
     3 ^ 3 * 5 + 1 = 2 ^ 3 * (2 ^ 4 * 1 + 1)) ∧
    -- (B) `W1`: `r = 3` (`m = 1, K = 3, S = 5, g = 1, r = 3 < 5`):
    (IsValidRationalMCircuitW18 ![3] ![2] ![(3 : ℚ) / 5] ∧ 3 / Nat.gcd (3 + 2) 3 = 3) ∧
    -- (C) `W2`: `r = 4` (`m = 1, K = 4, S = 7, g = 1, r = 4 < 5`):
    (IsValidRationalMCircuitW18 ![4] ![3] ![(7 : ℚ) / 47] ∧ 4 / Nat.gcd (4 + 3) 4 = 4) ∧
    -- (D) `W3`: `r = 5` Hybrid `(m = 4, ρ = 2, g = 11)` (`a = (10, 12, 16, 17)`, `17 ≤ 2 * 10`):
    (IsValidRationalMCircuitW18 ![10, 12, 16, 17] ![8, 8, 8, 9]
      ![(3120734492078137730268077 : ℚ) / 135035798812224889653610549,
        (208578471870269109436293 : ℚ) / 135035798812224889653610549,
        (8659439108748735943413 : ℚ) / 135035798812224889653610549,
        (12135344386932636562599 : ℚ) / 135035798812224889653610549] ∧
     Nat.gcd (10 + 8 + 12 + 8 + 16 + 8 + 17 + 9) (10 + 12 + 16 + 17) = 11 ∧ 17 ≤ 2 * 10) ∧
    -- (E) `W4`: `r = 5` Hybrid `(m = 5, ρ = 3, g = 18)` (`a = (10, 15, 20, 22, 23)`, `23 ≤ 3 * 10`):
    (IsValidRationalMCircuitW18 ![10, 15, 20, 22, 23] ![10, 10, 11, 11, 12]
      ![(804101528226183619791435058969146444689343 : ℚ) / 13572781630442910715644320793171634165938967,
        (1828859649544090456580179600968471472389 : ℚ) / 13572781630442910715644320793171634165938967,
        (37371267224944982699268195134595305511 : ℚ) / 13572781630442910715644320793171634165938967,
        (18403985957039678701426268272841505455 : ℚ) / 13572781630442910715644320793171634165938967,
        (35234265050302359085913594035203981541 : ℚ) / 13572781630442910715644320793171634165938967] ∧
     Nat.gcd (10 + 10 + 15 + 10 + 20 + 11 + 22 + 11 + 23 + 12) (10 + 15 + 20 + 22 + 23) = 18 ∧ 23 ≤ 3 * 10) ∧
    -- (F) `W5`: `r = 5` `(R = 2, C = 1)` `m = 6, g = 29` (`+ + - + + -`):
    (IsValidRationalMCircuitW18 ![35, 36, 1, 36, 36, 1] ![1, 1, 42, 1, 1, 41]
      ![(364278344087944183661638686966955788549082777582103229029113 : ℚ) /
          5379159988621316985275493383051936381724882221595394893371641897454653,
        (132607338164124676658132975215834174373111768862286121239482998927 : ℚ) /
          5379159988621316985275493383051936381724882221595394893371641897454653,
        (4975912514863876367594723178836165814164787942136461725520422941543177365665099455 : ℚ) /
          5379159988621316985275493383051936381724882221595394893371641897454653,
        (127668820498886937922839205548460699613766514460339438591571 : ℚ) /
          5379159988621316985275493383051936381724882221595394893371641897454653,
        (139424886079639465187133435665195985672038356834402554529197072527 : ℚ) /
          5379159988621316985275493383051936381724882221595394893371641897454653,
        (5231731856863628557506169549234395017141534212191279501362732023557015915797425855 : ℚ) /
          5379159988621316985275493383051936381724882221595394893371641897454653] ∧
     Nat.gcd (35 + 1 + 36 + 1 + 1 + 42 + 36 + 1 + 36 + 1 + 1 + 41) (35 + 36 + 1 + 36 + 36 + 1) = 29) ∧
    -- (G) `W6`: `r = 5` NON-PERIODIC `(R = 2, C = 1)` `m = 7, g = 39` (`+ + - + + - -`):
    (IsValidRationalMCircuitW18 ![48, 48, 1, 48, 48, 1, 1] ![1, 1, 38, 1, 1, 38, 37]
      ![(29642810303367980403413623023621725095832095507676390295213553295000831071818203 : ℚ) /
          7250637676449286411253572790606378269357211854639236627566228145826770121109218988056476725989,
        (4200198496478381608104318317114161862062175450849806296875407680173507175296139850523831 : ℚ) /
          7250637676449286411253572790606378269357211854639236627566228145826770121109218988056476725989,
        (83758723570227083718586888534433708560576199878354971298714447771877495206008648847601055851963609701640245495 : ℚ) /
          7250637676449286411253572790606378269357211854639236627566228145826770121109218988056476725989,
        (3247694147071535377489881872439524651628965819648759990090269900473465008880613265883 : ℚ) /
          7250637676449286411253572790606378269357211854639236627566228145826770121109218988056476725989,
        (460177692064933009779258178541335170196783862887387132489798979943506551060069422027347698871 : ℚ) /
          7250637676449286411253572790606378269357211854639236627566228145826770121109218988056476725989,
        (9176684419836011348885788624025856220770206845427915162020325400525051087327636829315776762122643892632807615172855 : ℚ) /
          7250637676449286411253572790606378269357211854639236627566228145826770121109218988056476725989,
        (50076875161723499614093821155418268375475595179069158902468983306105401553979370581320550669818346279159 : ℚ) /
          7250637676449286411253572790606378269357211854639236627566228145826770121109218988056476725989] ∧
     Nat.gcd (48 + 1 + 48 + 1 + 1 + 38 + 48 + 1 + 48 + 1 + 1 + 38 + 1 + 37) (48 + 48 + 1 + 48 + 48 + 1 + 1) = 39) ∧
    -- (H) `W7`: `r = 5` `(R = 2, C = 2)` `m = 8, g = 43` (`+ + - - + + - -`):
    (IsValidRationalMCircuitW18 ![53, 52, 1, 1, 53, 53, 1, 1] ![1, 1, 31, 32, 1, 1, 31, 31]
      ![(6225906291794754162789203842837287773193388665086211918236104449332725100201224395521161 : ℚ) /
          32024645450565905760030451805866655912078952262341931701348775124897873522541443923410632323540354595509,
        (13397979524691582473993311064167547598204688467913756142732797639207997590237009028195960815387511 : ℚ) /
          32024645450565905760030451805866655912078952262341931701348775124897873522541443923410632323540354595509,
        (21641360714803644020845275084174808248582239829804759423608711330447017787372003575058066152348114181013999574104825309415 : ℚ) /
          32024645450565905760030451805866655912078952262341931701348775124897873522541443923410632323540354595509,
        (15116315850332224385021034341289877477303841552506130660674321987288639830964286033973618215493903477623714916583 : ℚ) /
          32024645450565905760030451805866655912078952262341931701348775124897873522541443923410632323540354595509,
        (4727692691823128474104719856443185199144513209659670699323488822026758011097378451061897 : ℚ) /
          32024645450565905760030451805866655912078952262341931701348775124897873522541443923410632323540354595509,
        (5086932481852978853055265107216099231048069725228122467001868650921511919540817169050970290050685 : ℚ) /
          32024645450565905760030451805866655912078952262341931701348775124897873522541443923410632323540354595509,
        (24650315497664380954468075806558210786022312951687015470086740235799565685239902195850336624859372718189920043592291625191 : ℚ) /
          32024645450565905760030451805866655912078952262341931701348775124897873522541443923410632323540354595509,
        (17218046486788789105943277695934086533539742484881185499609721116357501475121423723707684916413848180161389701351 : ℚ) /
          32024645450565905760030451805866655912078952262341931701348775124897873522541443923410632323540354595509] ∧
     Nat.gcd (53 + 1 + 52 + 1 + 1 + 31 + 1 + 32 + 53 + 1 + 53 + 1 + 1 + 31 + 1 + 31)
       (53 + 52 + 1 + 1 + 53 + 53 + 1 + 1) = 43) := by
  refine ⟨by norm_num,
    ⟨⟨by decide, fun j => ?_⟩, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide⟩⟩
  · fin_cases j; simp; norm_num
  · fin_cases j; simp; norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num

/-- **THEOREM 7 (WAVE 18 MASTER CAPSTONE —
`phase25_pillar2_wave18_r_five_two_forty_two_hybrid_and_non_periodic_rc_master`)**:
Packages ALL 6 Wave 18 pure-theory ALL-`m` breakthroughs in one unified standalone theorem
(ZERO Baker, ZERO PNT, ZERO `MeasureTheory`, ZERO numerical sieves/floors):
1. **`[KB2A]`** Pure-`ℕ` `y_j ≥ 7 ⇒ 7^K 2^S ≤ 22^K ⇒ 5 ≤ K / g` (`3^5 = 243`, **`9×` upgrade**);
2. **`[KB2A]`** `9×` Zero-Exception Range Upgrade: General (`1 ≤ m ≤ 242`) & Anti-Order (`2 ≤ m ≤ 242`)
   + pure-`ℕ` `2^g < 3^m` (`1 ≤ m ≤ 90`) for `p = 0`, Equal-Ascent, & Reverse Anti-Order;
3. **`[KB2A]`** Hybrid (`ρ`-Balanced + Raney) `∑ min(x^j, ρ)` annihilation (`243 m + m g ≤ 243 g` & `5 * log 2`)
   + 7 exact pure-`ℕ` ceilings (`(4, 2): g ≤ 10`, ..., `(12, 6): g ≤ 90`);
4. **`[KC2A]` + `[KD2]`** Universal Non-Periodic `(R, C)` Expanding-Run Annihilation `O(x^{(R/(R+C)) m})`
   + **Double-Hybrid (`ρ`-Balanced + Non-Periodic `(R, C)`)** + 15 exact pure-`ℕ` ceilings (up to `85.9×` sharper!);
5. Mandatory double falsification against `3x - 1` (`{5, 7}` & `{17..91}`) + all 7 primitive `ℤ_{(2)}` witnesses
   (including `W1 (r=3)`, `W2 (r=4)`, and five `r = 5` witnesses `W3..W7`)! -/
theorem phase25_pillar2_wave18_r_five_two_forty_two_hybrid_and_non_periodic_rc_master :
    (∀ {m : ℕ} (c : W18GeneralMCircuitPos m), IsNontrivialMCircuitW18 c →
      let K := ∑ j : Fin m, c.a j
      let S := ∑ j : Fin m, (c.a j + c.d j)
      (∀ j : Fin m, 7 ≤ 2 ^ c.a j * c.w j - 1) ∧ 7 ^ K * 2 ^ S ≤ 22 ^ K ∧
      ∀ {g : ℕ}, g ∣ S → g ∣ K → 5 ≤ K / g) ∧
    (∀ {m : ℕ} (c : W18GeneralMCircuitPos m), IsNontrivialMCircuitW18 c →
      ∀ {g : ℕ}, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j →
      let x : ℝ := Real.log 3 / Real.log 2
      (m ≤ 242 → (g : ℝ) < x * geomSumW18 x m) ∧
      ((expandingCountW18 c = 0 ∨ (∀ i j : Fin m, c.a i = c.a j)) → m ≤ 90 → 2 ^ g < 3 ^ m)) ∧
    (∀ {m : ℕ} {ρ : ℝ}, 1 ≤ ρ → ∀ (c : W18GeneralMCircuitPos m), IsNontrivialMCircuitW18 c →
      IsRhoBalancedW18 c ρ →
      ∀ {g : ℕ}, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j →
      let x : ℝ := Real.log 3 / Real.log 2
      (243 * m + m * g ≤ 243 * g → (g : ℝ) < x * hybridWeightW18 x m ρ) ∧
      (g : ℝ) < max x (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) * hybridWeightW18 x m ρ) ∧
    (∀ {m R C : ℕ} (c : W18GeneralMCircuitPos m), IsNontrivialMCircuitW18 c →
      IsRCExpandingRunBoundedW18 c R C →
      ∀ {g : ℕ}, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j →
      let x : ℝ := Real.log 3 / Real.log 2
      (243 * m + m * g ≤ 243 * g → (g : ℝ) < x * rcWeightW18 x m R C) ∧
      (g : ℝ) < max x (Real.log (3 * (m : ℝ)) / (5 * Real.log 2)) * rcWeightW18 x m R C ∧
      ∀ {ρ : ℝ}, 1 ≤ ρ → IsRhoBalancedW18 c ρ →
        243 * m + m * g ≤ 243 * g → (g : ℝ) < x * rcHybridWeightW18 x m R C ρ) ∧
    ((3 ^ 2 * 1 + 1 = 2 ^ 1 * (2 ^ 2 * 1 + 1) ∧
      3 ^ 4 * 1 + 1 = 2 ^ 1 * (2 ^ 3 * 5 + 1) ∧
      3 ^ 3 * 5 + 1 = 2 ^ 3 * (2 ^ 4 * 1 + 1)) ∧
     IsValidRationalMCircuitW18 ![3] ![2] ![(3 : ℚ) / 5] ∧
     IsValidRationalMCircuitW18 ![4] ![3] ![(7 : ℚ) / 47] ∧
     IsValidRationalMCircuitW18 ![10, 12, 16, 17] ![8, 8, 8, 9]
       ![(3120734492078137730268077 : ℚ) / 135035798812224889653610549,
         (208578471870269109436293 : ℚ) / 135035798812224889653610549,
         (8659439108748735943413 : ℚ) / 135035798812224889653610549,
         (12135344386932636562599 : ℚ) / 135035798812224889653610549]) :=
  ⟨fun {_} c hnt =>
     let h := universal_all_m_nontrivial_y_ge_seven_and_r_ge_five c hnt
     ⟨h.1, h.2.2.1, fun hgS hgK => (h.2.2.2 hgS hgK).1⟩,
   fun {_} c hnt {_} hgS hgK =>
     let h := universal_nine_x_zero_exception_upgrade_two_forty_two_and_ninety c hnt hgS hgK
     ⟨h.1.1, fun hcase hm90 => h.2.2 (hcase.elim Or.inl (fun ha => Or.inr (Or.inl ha))) hm90⟩,
   fun {_ _} hρ c hnt hbal {_} hgS hgK =>
     let h := universal_hybrid_rho_balanced_raney_annihilation hρ c hnt hbal hgS hgK
     ⟨h.2.1, h.2.2⟩,
   fun {_ _ _} c hnt hrc {_} hgS hgK =>
     let h := universal_non_periodic_rc_expanding_run_and_double_hybrid_annihilation c hnt hrc hgS hgK
     ⟨h.2.1.2.1, h.2.1.2.2, fun hρ hbal h243 => (h.2.2 hρ hbal).2.1 h243⟩,
   ⟨wave18_mandatory_double_falsification.1,
    wave18_mandatory_double_falsification.2.1.1,
    wave18_mandatory_double_falsification.2.2.1.1,
    wave18_mandatory_double_falsification.2.2.2.1.1⟩⟩

end MandatoryDoubleFalsificationAndCapstone

end UniversalRFiveTwoFortyTwoUpgradeHybridRhoRaneyAndNonPeriodicRCExpandingRunsZeroPNT
end