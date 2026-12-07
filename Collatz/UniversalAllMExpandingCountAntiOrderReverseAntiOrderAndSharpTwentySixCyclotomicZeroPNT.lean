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
# Phase 25 Pillar 2 Wave 16: Universal ALL-`m` Expanding-Block-Count `H(m, p)` Cyclotomic
# Annihilation (`m ≤ 26` Zero-Exception General Upgrade!), `7`-Line Universal ALL-`m` Anti-Order
# (`[JW2A]`, `m = 3: g ≥ 6`, `m = 4: g ≥ 10`, `m = 5: g ≥ 16`), & Universal ALL-`m` Reverse
# Anti-Order Linear-`m` Exponential Annihilation (`2 ^ g < 3 ^ m` for `1 ≤ m ≤ 10`)

100% standalone pure-Mathlib module on `HEAD` — ZERO Baker, ZERO PNT, ZERO `MeasureTheory`,
ZERO `2^{71}`, ZERO numerical `2^X - 3^Y` prime sieves or floors!

## Main Results
- **§0 (`CoreStructuresAndNontrivialBernoulli`)**:
  * **Theorem 1 (`universal_all_m_nontrivial_S_lt_two_K_r_ge_three_and_bernoulli`)**:
    For EVERY `m ≥ 1` and EVERY nontrivial positive integer `3x + 1` `m`-circuit (`∃ j, 2^{a_j} w_j ≠ 2`):
    (1) every valley satisfies `3 ≤ 2^{a_j} w_j - 1`;
    (2) **`3 ^ K < 2 ^ S`** AND **`S < 2 * K`** (pure-`ℕ` telescoping!);
    (3) for EVERY common divisor `g ∣ S, g ∣ K`: **`3 ≤ K / g`** (`r ≥ 3` ALWAYS!) AND the exact
        pure-`ℕ` binomial Bernoulli inequality **`g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K)`**!
- **§1 (`MinPrefixArcMasterBound`)**:
  Universal min-prefix cyclic rotation + `m`-circuit exact block upper bound
  `(1 - 3^K / 2^S) * 2^{a_k} < m * P(c, k)` (`∀ k : Fin m`) + 10-line expanding-block induction.
- **§2 (`UniversalAllMExpandingCountAndSharpTwentySix`)**:
  * **Theorem 2 (`universal_all_m_expanding_count_and_sharp_twenty_six_cyclotomic_annihilation`)**:
    For EVERY `m ≥ 1`, EVERY nontrivial `m`-circuit with `p := |{j : 2^{a_j + d_j} ≤ 3^{a_j}}|` expanding
    blocks (`0 ≤ p < m`), and EVERY `g ∣ gcd(S, K)`, let `x := log 3 / log 2` and
    `H(m, p) := G_p(x) + (m - p) * x ^ p` (LINEAR in `m` for every fixed `p`!):
    (1) Sharp ALL-`(m, p)` kill whenever `27 * m + m * g ≤ 27 * g`: **`(g : ℝ) < x * H(m, p)`**;
    (2) Unconditional ALL-`(m, p)` kill: **`(g : ℝ) < max x (log (3 * m) / (3 * log 2)) * H(m, p)`**;
    (3) **Sharp General `m`-Circuit Upgrade (`m ≤ 13 → m ≤ 26`!)**: for ALL `1 ≤ m ≤ 26`,
        **`(g : ℝ) < x * G_m(x)`** (ZERO exceptions, ZERO `+ 3/5` penalty!), and for ALL `m ≥ 2`,
        **`(g : ℝ) < max x (log (2 * m) / (3 * log 2)) * G_m(x)`**!
  * **Theorem 3 (`universal_all_m_small_expanding_count_exact_ceilings`)**:
    Exact pure-`ℕ` ceilings for `p = 0` (`1 ≤ m ≤ 10 ⇒ 2 ^ g < 3 ^ m`), `p ≤ 1` (`m = 2..10 ⇒ g ≤ 4, 6, 9, 11, 14, 16, 19, 21, 24`),
    and `p ≤ 2` (`m = 3..10 ⇒ g ≤ 8, 12, 16, 20, 24, 27, 31, 35`)!
- **§3 (`UniversalAllMAntiOrderCyclotomic` — `[JW2A]`)**:
  * **Theorem 4 (`universal_all_m_anti_order_cyclotomic_annihilation_and_exact_ceilings`)**:
    For EVERY `m ≥ 2`, EVERY nontrivial Anti-Order `m`-circuit (`a_0 ≤ ... ≤ a_{m-1}` and
    `d_0 ≥ ... ≥ d_{m-1}`), and EVERY `g ∣ gcd(S, K)` (`F_m(x) := 1 + G_{m-1}(x)`):
    (1) Sharp ZERO-EXCEPTION kill for ALL `2 ≤ m ≤ 26`: **`(g : ℝ) < x * F_m(x)`**;
    (2) Unconditional ALL-`m ≥ 2` kill: **`(g : ℝ) < max x (log (2 * m) / (3 * log 2)) * F_m(x)`**;
    (3) Exact pure-`ℕ` Anti-Order ceilings: `m = 2 ⇒ g ≤ 3`, **`m = 3 ⇒ g ≤ 5` (beats Wave 15 `g ≥ 8` by 2 full integers!)**,
        **`m = 4 ⇒ g ≤ 9`**, **`m = 5 ⇒ g ≤ 15`**, **`m = 6 ⇒ g ≤ 25`**, **`m = 7 ⇒ g ≤ 41`**, **`m = 8 ⇒ g ≤ 66`**!
- **§4 (`UniversalAllMReverseAntiOrderLinear`)**:
  * **Theorem 5 (`universal_all_m_reverse_anti_order_linear_cyclotomic_annihilation`)**:
    For EVERY `m ≥ 1`, EVERY nontrivial Reverse Anti-Order `m`-circuit (`a_0 ≥ ... ≥ a_{m-1}` and
    `d_0 ≤ ... ≤ d_{m-1}`), and EVERY `g ∣ gcd(S, K)`:
    (1) Exact pure-`ℕ` block bound `g * 2 ^ (c.a 0) < m * (3 ^ (K / g) + g)`;
    (2) **Pure-`ℕ` Linear-`m` Exponential Ceiling (`1 ≤ m ≤ 10`)**: **`2 ^ g < 3 ^ m`**
        (kills `m = 2: g ≥ 4`, **`m = 3: g ≥ 5`**, **`m = 4: g ≥ 7`**, **`m = 5: g ≥ 8`**, ..., `m = 10: g ≥ 16`!);
    (3) Unconditional ALL-`m ≥ 1` linear-up-to-log ceiling: **`(g : ℝ) < m * max x (log (3 * m) / (3 * log 2))`**!
- **§5 (`MandatoryDoubleFalsificationAndCapstone`)**:
  * **Theorem 6 (`wave16_mandatory_double_falsification`)**: `3x - 1` `{5, 7}` & `{17..91}` +
    **7 explicit positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `m`-circuits** (`W1..W7`)
    strictly separating EVERY SINGLE annihilated zone!
  * **Theorem 7 (`phase25_pillar2_wave16_all_m_expanding_anti_order_and_reverse_anti_order_master`)**.
-/

@[expose] public section
namespace UniversalAllMExpandingCountAntiOrderReverseAntiOrderAndSharpTwentySixCyclotomicZeroPNT

/-! ### §0. Core Structures, Nontriviality (`S < 2 K`, `r ≥ 3`), & Pure-`ℕ` Binomial Bernoulli -/

section CoreStructuresAndNontrivialBernoulli

/-- General positive integer `3x + 1` `m`-circuit (`m ≥ 1`). -/
structure W16GeneralMCircuitPos (m : ℕ) where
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

/-- A positive `m`-circuit is nontrivial iff at least one valley `L_j = 2^{a_j} w_j - 1` is `≠ 1`
(i.e. `2^{a_j} w_j ≠ 2`, excluding only the trivial `{1}` cycle `(a_j, d_j, w_j) = (1, 1, 1)`). -/
def IsNontrivialMCircuitW16 {m : ℕ} (c : W16GeneralMCircuitPos m) : Prop :=
  ∃ j : Fin m, 2 ^ c.a j * c.w j ≠ 2

/-- Set of expanding blocks `E(c) = {j : Fin m | 2^{a_j + d_j} ≤ 3^{a_j}}` (ratio `R_j ≥ 1`). -/
def expandingSetW16 {m : ℕ} (c : W16GeneralMCircuitPos m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)

/-- Number of expanding blocks `p = |E(c)|`. -/
def expandingCountW16 {m : ℕ} (c : W16GeneralMCircuitPos m) : ℕ :=
  (expandingSetW16 c).card

/-- Geometric sum `G_p(x) = ∑_{k < p} x ^ k` (equals `(x ^ p - 1) / (x - 1)` for `x ≠ 1`). -/
def geomSumW16 (x : ℝ) (p : ℕ) : ℝ :=
  ∑ k ∈ Finset.range p, x ^ k

/-- Expanding-block-count weight `H(m, p; x) = G_p(x) + (m - p) * x ^ p`. -/
def expandingWeightW16 (x : ℝ) (m p : ℕ) : ℝ :=
  geomSumW16 x p + ((m - p : ℕ) : ℝ) * x ^ p

/-- Anti-order weight `F_m(x) = 1 + G_{m - 1}(x)`. -/
def antiOrderWeightW16 (x : ℝ) (m : ℕ) : ℝ :=
  1 + geomSumW16 x (m - 1)

/-- Cyclic rotation of a `W16GeneralMCircuitPos m` by shift `r : ℕ`. -/
def rotateMCircuitW16 {m : ℕ} (c : W16GeneralMCircuitPos m) (r : ℕ) : W16GeneralMCircuitPos m where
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

/-- Partial ascent sum `A(c, u) = ∑_{j < u} c.a j`. -/
def partialAscentW16 {m : ℕ} (c : W16GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.a ⟨j, h⟩ else 0

/-- Partial drop sum `D(c, u) = ∑_{j < u} c.d j`. -/
def partialDropW16 {m : ℕ} (c : W16GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.d ⟨j, h⟩ else 0

/-- Partial total-step sum `S(c, u) = A(c, u) + D(c, u)`. -/
def partialStepW16 {m : ℕ} (c : W16GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  partialAscentW16 c u + partialDropW16 c u

private lemma partialAscentW16_zero {m : ℕ} (c : W16GeneralMCircuitPos m) :
    partialAscentW16 c 0 = 0 := by simp [partialAscentW16]

private lemma partialDropW16_zero {m : ℕ} (c : W16GeneralMCircuitPos m) :
    partialDropW16 c 0 = 0 := by simp [partialDropW16]

private lemma partialStepW16_zero {m : ℕ} (c : W16GeneralMCircuitPos m) :
    partialStepW16 c 0 = 0 := by simp [partialStepW16, partialAscentW16_zero, partialDropW16_zero]

private lemma partialAscentW16_succ {m : ℕ} (c : W16GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialAscentW16 c (u + 1) = partialAscentW16 c u + c.a ⟨u, hu⟩ := by
  simp only [partialAscentW16, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialDropW16_succ {m : ℕ} (c : W16GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialDropW16 c (u + 1) = partialDropW16 c u + c.d ⟨u, hu⟩ := by
  simp only [partialDropW16, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialStepW16_succ {m : ℕ} (c : W16GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialStepW16 c (u + 1) = partialStepW16 c u + (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩) := by
  unfold partialStepW16
  rw [partialAscentW16_succ c hu, partialDropW16_succ c hu]; omega

private lemma partialAscentW16_full {m : ℕ} (c : W16GeneralMCircuitPos m) :
    partialAscentW16 c m = ∑ j : Fin m, c.a j := by
  unfold partialAscentW16
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialDropW16_full {m : ℕ} (c : W16GeneralMCircuitPos m) :
    partialDropW16 c m = ∑ j : Fin m, c.d j := by
  unfold partialDropW16
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialStepW16_full {m : ℕ} (c : W16GeneralMCircuitPos m) :
    partialStepW16 c m = ∑ j : Fin m, (c.a j + c.d j) := by
  unfold partialStepW16
  rw [partialAscentW16_full, partialDropW16_full, Finset.sum_add_distrib]

private lemma partialAscentW16_mono {m : ℕ} (c : W16GeneralMCircuitPos m) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    partialAscentW16 c u₁ ≤ partialAscentW16 c u₂ := by
  unfold partialAscentW16
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma partialDropW16_mono {m : ℕ} (c : W16GeneralMCircuitPos m) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    partialDropW16 c u₁ ≤ partialDropW16 c u₂ := by
  unfold partialDropW16
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma rotate_bijective_w16 {m : ℕ} (hm0 : 0 < m) (r : ℕ) :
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

private lemma rotateMCircuitW16_sums {m : ℕ} (c : W16GeneralMCircuitPos m) (r : ℕ) :
    (∑ j : Fin m, (rotateMCircuitW16 c r).a j) = (∑ j : Fin m, c.a j) ∧
    (∑ j : Fin m, (rotateMCircuitW16 c r).d j) = (∑ j : Fin m, c.d j) ∧
    (∑ j : Fin m, ((rotateMCircuitW16 c r).a j + (rotateMCircuitW16 c r).d j)) =
      (∑ j : Fin m, (c.a j + c.d j)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hbij := rotate_bijective_w16 hm0 r
  exact ⟨Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)⟩

private lemma rotateMCircuitW16_nontrivial {m : ℕ} (c : W16GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW16 c) (r : ℕ) :
    IsNontrivialMCircuitW16 (rotateMCircuitW16 c r) := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨j, hj⟩ := hnt
  obtain ⟨k, hk⟩ := (rotate_bijective_w16 hm0 r).2 j
  dsimp only at hk
  refine ⟨k, ?_⟩
  dsimp only [rotateMCircuitW16]
  rw [hk]; exact hj

private lemma rotateMCircuitW16_expandingCount {m : ℕ} (c : W16GeneralMCircuitPos m) (r : ℕ) :
    expandingCountW16 (rotateMCircuitW16 c r) = expandingCountW16 c := by
  have hm0 : 0 < m := by have := c.hm; omega
  let g : Fin m → Fin m := fun j => ⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩
  have hbij : Function.Bijective g := rotate_bijective_w16 hm0 r
  unfold expandingCountW16 expandingSetW16
  refine Finset.card_bij (fun j _ => g j) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro i _ j _ hij; exact hbij.1 hij
  · intro j hj
    obtain ⟨i, rfl⟩ := hbij.2 j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩

private lemma rotateMCircuitW16_partial_rel {m : ℕ} (c : W16GeneralMCircuitPos m) (rstar : Fin m) :
    let c' := rotateMCircuitW16 c rstar.1
    ∀ u, u ≤ m →
      (rstar.1 + u ≤ m →
        partialAscentW16 c' u + partialAscentW16 c rstar.1 = partialAscentW16 c (rstar.1 + u) ∧
        partialDropW16 c' u + partialDropW16 c rstar.1 = partialDropW16 c (rstar.1 + u)) ∧
      (m ≤ rstar.1 + u →
        partialAscentW16 c' u + partialAscentW16 c rstar.1 =
          (∑ j : Fin m, c.a j) + partialAscentW16 c (rstar.1 + u - m) ∧
        partialDropW16 c' u + partialDropW16 c rstar.1 =
          (∑ j : Fin m, c.d j) + partialDropW16 c (rstar.1 + u - m)) := by
  intro c' u
  have hm0 : 0 < m := by have := c.hm; omega
  induction u with
  | zero =>
      intro _
      exact ⟨fun _ => by simp [partialAscentW16_zero, partialDropW16_zero],
        fun hge => by have := rstar.2; omega⟩
  | succ u ih =>
      intro hu
      have ih' := ih (by omega)
      have hlt : u < m := by omega
      rw [partialAscentW16_succ c' hlt, partialDropW16_succ c' hlt]
      constructor
      · intro hle
        obtain ⟨h1A, h1D⟩ := ih'.1 (by omega)
        have hlt2 : rstar.1 + u < m := by omega
        have hmod : (u + rstar.1) % m = rstar.1 + u := by rw [add_comm]; exact Nat.mod_eq_of_lt hlt2
        have hfin : (⟨(u + rstar.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨rstar.1 + u, hlt2⟩ := Fin.ext hmod
        have ha_eq : c'.a ⟨u, hlt⟩ = c.a ⟨rstar.1 + u, hlt2⟩ := by dsimp only [c', rotateMCircuitW16]; rw [hfin]
        have hd_eq : c'.d ⟨u, hlt⟩ = c.d ⟨rstar.1 + u, hlt2⟩ := by dsimp only [c', rotateMCircuitW16]; rw [hfin]
        rw [show rstar.1 + (u + 1) = (rstar.1 + u) + 1 by omega,
            partialAscentW16_succ c hlt2, partialDropW16_succ c hlt2, ha_eq, hd_eq]
        exact ⟨by omega, by omega⟩
      · intro hge
        by_cases hprev : rstar.1 + u < m
        · obtain ⟨h1A, h1D⟩ := ih'.1 (by omega)
          have hmod : (u + rstar.1) % m = rstar.1 + u := by rw [add_comm]; exact Nat.mod_eq_of_lt hprev
          have hfin : (⟨(u + rstar.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨rstar.1 + u, hprev⟩ := Fin.ext hmod
          have ha_eq : c'.a ⟨u, hlt⟩ = c.a ⟨rstar.1 + u, hprev⟩ := by dsimp only [c', rotateMCircuitW16]; rw [hfin]
          have hd_eq : c'.d ⟨u, hlt⟩ = c.d ⟨rstar.1 + u, hprev⟩ := by dsimp only [c', rotateMCircuitW16]; rw [hfin]
          have hsuA : partialAscentW16 c (rstar.1 + u) + c.a ⟨rstar.1 + u, hprev⟩ = ∑ j : Fin m, c.a j := by
            rw [← partialAscentW16_succ c hprev, show rstar.1 + u + 1 = m by omega, partialAscentW16_full c]
          have hsuD : partialDropW16 c (rstar.1 + u) + c.d ⟨rstar.1 + u, hprev⟩ = ∑ j : Fin m, c.d j := by
            rw [← partialDropW16_succ c hprev, show rstar.1 + u + 1 = m by omega, partialDropW16_full c]
          rw [show rstar.1 + (u + 1) - m = 0 by omega, partialAscentW16_zero, partialDropW16_zero, ha_eq, hd_eq]
          exact ⟨by omega, by omega⟩
        · obtain ⟨h2A, h2D⟩ := ih'.2 (by omega)
          have hlt3 : rstar.1 + u - m < m := by have := rstar.2; omega
          have hmod : (u + rstar.1) % m = rstar.1 + u - m := by
            rw [show u + rstar.1 = (rstar.1 + u - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt3]
          have hfin : (⟨(u + rstar.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨rstar.1 + u - m, hlt3⟩ := Fin.ext hmod
          have ha_eq : c'.a ⟨u, hlt⟩ = c.a ⟨rstar.1 + u - m, hlt3⟩ := by dsimp only [c', rotateMCircuitW16]; rw [hfin]
          have hd_eq : c'.d ⟨u, hlt⟩ = c.d ⟨rstar.1 + u - m, hlt3⟩ := by dsimp only [c', rotateMCircuitW16]; rw [hfin]
          rw [show rstar.1 + (u + 1) - m = (rstar.1 + u - m) + 1 by omega,
              partialAscentW16_succ c hlt3, partialDropW16_succ c hlt3, ha_eq, hd_eq]
          exact ⟨by omega, by omega⟩

/-- Pure-`ℕ` binomial Bernoulli inequality: for `a ≥ 1`, `g ≥ 1`, `a ^ g + g * a ^ (g - 1) ≤ (a + 1) ^ g`,
stated multiplication-clean as `a * (a + 1) ^ g ≥ (a + g) * a ^ g`. -/
private lemma pure_nat_bernoulli_mul_w16 (a g : ℕ) :
    (a + g) * a ^ g ≤ a * (a + 1) ^ g := by
  induction g with
  | zero => simp
  | succ g ih =>
      have hstep : (a + (g + 1)) * a ^ (g + 1) ≤ (a + 1) * ((a + g) * a ^ g) := by
        rw [pow_succ, show a + (g + 1) = a + g + 1 by omega]
        have heq : (a + 1) * ((a + g) * a ^ g) = (a + g + 1) * (a ^ g * a) + g * a ^ g := by ring
        rw [heq]; exact Nat.le_add_right _ _
      calc (a + (g + 1)) * a ^ (g + 1)
          ≤ (a + 1) * ((a + g) * a ^ g) := hstep
        _ ≤ (a + 1) * (a * (a + 1) ^ g) := Nat.mul_le_mul_left _ ih
        _ = a * (a + 1) ^ (g + 1) := by rw [pow_succ]; ring

/-- **THEOREM 1 (UNIVERSAL ALL-`m` NONTRIVIAL `S < 2 K`, `r ≥ 3`, & PURE-`ℕ` BERNOULLI LAW)**:
For **EVERY `m ≥ 1`** and **EVERY** nontrivial positive integer `3x + 1` `m`-circuit `c`
(`IsNontrivialMCircuitW16 c`):
1. Every valley satisfies **`3 ≤ 2 ^ (c.a j) * c.w j - 1`** (if any valley were `1`, all valleys would be `1`);
2. **`3 ^ K < 2 ^ S`** AND **`S < 2 * K`** (pure-`ℕ` product telescoping!);
3. For **EVERY** common divisor `g ∣ S, g ∣ K`:
   - **`3 ≤ K / g`** (`r ≥ 3` ALWAYS, ruling out `r ∈ {1, 2}` unconditionally!), AND
   - **Pure-`ℕ` Binomial Bernoulli**: **`g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K)`**! -/
theorem universal_all_m_nontrivial_S_lt_two_K_r_ge_three_and_bernoulli {m : ℕ}
    (c : W16GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW16 c) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (∀ j : Fin m, 3 ≤ 2 ^ c.a j * c.w j - 1) ∧
    3 ^ K < 2 ^ S ∧
    S < 2 * K ∧
    (∀ {g : ℕ}, g ∣ S → g ∣ K →
      3 ≤ K / g ∧ g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K)) := by
  intro K S
  have hm0 : 0 < m := by have := c.hm; omega
  let nxt : Fin m → Fin m := fun j => ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩
  let y : Fin m → ℕ := fun j => 2 ^ c.a j * c.w j - 1
  -- (1) Every valley `y j` is odd and `≥ 1`; if `y j = 1` then `y (nxt j) = 1`, contradicting `hnt`!
  have hy_ge1 : ∀ j : Fin m, 2 ≤ 2 ^ c.a j * c.w j := by
    intro j
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have h2 : 2 ≤ 2 ^ c.a j := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (c.ha_pos j)
    exact Nat.mul_le_mul h2 hw
  have hy_prop : ∀ j : Fin m, 2 ^ c.a j * c.w j = 2 → 2 ^ c.a (nxt j) * c.w (nxt j) = 2 := by
    intro j hj2
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have ha1 : c.a j = 1 := by
      by_contra h
      have : 4 ≤ 2 ^ c.a j := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (by have := c.ha_pos j; omega)
      have := Nat.mul_le_mul this hw; omega
    have hw1 : c.w j = 1 := by rw [ha1] at hj2; omega
    have hst := c.hstep j
    rw [ha1, hw1] at hst
    have h2d : 2 ≤ 2 ^ c.d j := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ c.d j := Nat.pow_le_pow_right (by decide) (c.hd_pos j)
    have hyn : 1 ≤ 2 ^ c.a (nxt j) * c.w (nxt j) - 1 := by have := hy_ge1 (nxt j); omega
    have hprod : 2 ^ c.d j * (2 ^ c.a (nxt j) * c.w (nxt j) - 1) = 2 := by
      dsimp only [nxt]; omega
    have : 2 * (2 ^ c.a (nxt j) * c.w (nxt j) - 1) ≤ 2 := by
      calc 2 * (2 ^ c.a (nxt j) * c.w (nxt j) - 1)
          ≤ 2 ^ c.d j * (2 ^ c.a (nxt j) * c.w (nxt j) - 1) := Nat.mul_le_mul_right _ h2d
        _ = 2 := hprod
    have hge := hy_ge1 (nxt j)
    omega
  have hy_ne2 : ∀ j : Fin m, 2 ^ c.a j * c.w j ≠ 2 := by
    intro j hj2
    have hiter : ∀ k : ℕ, 2 ^ c.a ⟨(j.1 + k) % m, Nat.mod_lt _ hm0⟩ *
        c.w ⟨(j.1 + k) % m, Nat.mod_lt _ hm0⟩ = 2 := by
      intro k; induction k with
      | zero =>
          have hfin : (⟨(j.1 + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j := Fin.ext (by simp [Nat.mod_eq_of_lt j.2])
          rw [hfin]; exact hj2
      | succ k ih =>
          have hstep := hy_prop ⟨(j.1 + k) % m, Nat.mod_lt _ hm0⟩ ih
          have hmod : ((j.1 + k) % m + 1) % m = (j.1 + (k + 1)) % m := by
            rw [Nat.mod_add_mod, add_assoc]
          have hfin : nxt ⟨(j.1 + k) % m, Nat.mod_lt _ hm0⟩ = ⟨(j.1 + (k + 1)) % m, Nat.mod_lt _ hm0⟩ :=
            Fin.ext hmod
          rwa [hfin] at hstep
    obtain ⟨j1, hj1⟩ := hnt
    have hspec := hiter (j1.1 + m - j.1)
    have hmod : (j.1 + (j1.1 + m - j.1)) % m = j1.1 := by
      have := j.2; have := j1.2
      rw [show j.1 + (j1.1 + m - j.1) = j1.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j1.2]
    have hfin : (⟨(j.1 + (j1.1 + m - j.1)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j1 := Fin.ext hmod
    rw [hfin] at hspec
    exact hj1 hspec
  have hy_ge3 : ∀ j : Fin m, 3 ≤ y j := by
    intro j
    have hge := hy_ge1 j
    have hne := hy_ne2 j
    have heven : 2 ∣ 2 ^ c.a j * c.w j := dvd_mul_of_dvd_left (dvd_pow_self 2 (by have := c.ha_pos j; omega)) _
    dsimp only [y]; omega
  -- (2) Telescoping products for BOTH `3 ^ K < 2 ^ S` AND `2 ^ S < 4 ^ K` (`S < 2 * K`)!
  have hbij : Function.Bijective nxt := rotate_bijective_w16 hm0 1
  have hy_prod : (∏ j : Fin m, y (nxt j)) = ∏ j : Fin m, y j :=
    Fintype.prod_bijective nxt hbij _ _ (fun _ => rfl)
  have hstep_low : ∀ j : Fin m, 3 ^ c.a j * y j < 2 ^ (c.a j + c.d j) * y (nxt j) := by
    intro j
    have hst := c.hstep j
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have h1 : 1 ≤ 2 ^ c.a j * c.w j := by have := hy_ge1 j; omega
    have h2 : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have hmul : 2 ^ c.a j * (3 ^ c.a j * c.w j - 1) = 2 ^ (c.a j + c.d j) * y (nxt j) := by
      dsimp only [y, nxt]; rw [hst, pow_add]; ring
    have hlt_sub : 3 ^ c.a j * y j < 2 ^ c.a j * (3 ^ c.a j * c.w j - 1) := by
      dsimp only [y]; zify [h1, h2]
      have h32 : (2 : ℤ) ^ c.a j < (3 : ℤ) ^ c.a j := by
        exact_mod_cast Nat.pow_lt_pow_left (by decide : 2 < 3) (by have := c.ha_pos j; omega)
      linarith
    omega
  have hstep_high : ∀ j : Fin m, 2 ^ (c.a j + c.d j) * y (nxt j) < 4 ^ c.a j * y j := by
    intro j
    have hst := c.hstep j
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have h1 : 1 ≤ 2 ^ c.a j * c.w j := by have := hy_ge1 j; omega
    have h2 : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have hmul : 2 ^ (c.a j + c.d j) * y (nxt j) = 2 ^ c.a j * (3 ^ c.a j * c.w j - 1) := by
      dsimp only [y, nxt]; rw [hst, pow_add]; ring
    rw [hmul]
    have hy3 : 3 ≤ y j := hy_ge3 j
    -- `2^a * (3^a * w - 1) = 3^a * (y + 1) - 2^a < 4^a * y` since `y ≥ 3`!
    have hrel : 2 ^ c.a j * (3 ^ c.a j * c.w j - 1) + 2 ^ c.a j = 3 ^ c.a j * (y j + 1) := by
      dsimp only [y]; zify [h1, h2]; ring
    have hdiff : 3 ^ c.a j * (y j + 1) < 4 ^ c.a j * y j + 2 ^ c.a j := by
      by_cases ha1 : c.a j = 1
      · rw [ha1]; omega
      · have ha2 : 2 ≤ c.a j := by have := c.ha_pos j; omega
        have h34 : 4 * 3 ^ c.a j ≤ 3 * 4 ^ c.a j := by
          have hpow : 3 ^ (c.a j - 1) ≤ 4 ^ (c.a j - 1) := Nat.pow_le_pow_left (by decide) _
          have h1' : 4 * 3 ^ c.a j = 12 * 3 ^ (c.a j - 1) := by
            conv_lhs => rw [show c.a j = (c.a j - 1) + 1 by omega, pow_succ]
            ring
          have h2' : 3 * 4 ^ c.a j = 12 * 4 ^ (c.a j - 1) := by
            conv_lhs => rw [show c.a j = (c.a j - 1) + 1 by omega, pow_succ]
            ring
          rw [h1', h2']; exact Nat.mul_le_mul_left 12 hpow
        have h3le4 : 3 ^ c.a j ≤ 4 ^ c.a j := Nat.pow_le_pow_left (by decide) _
        have hmul_y : 3 * (4 ^ c.a j - 3 ^ c.a j) ≤ y j * (4 ^ c.a j - 3 ^ c.a j) :=
          Nat.mul_le_mul_right _ hy3
        have hpos2 : 0 < 2 ^ c.a j := by positivity
        zify [h3le4] at hmul_y h34 hpos2 ⊢
        linarith
    omega
  have hprod_strict : ∀ (f g : Fin m → ℕ), (∀ j, 0 < f j) → (∀ j, f j < g j) →
      (∏ j : Fin m, f j) < ∏ j : Fin m, g j := by
    intro f g hf hfg
    have j0 : Fin m := ⟨0, hm0⟩
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j0),
        ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j0)]
    have hrest_le := Finset.prod_le_prod (s := Finset.univ.erase j0) (fun j _ => le_of_lt (hfg j))
    have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase j0, f j := Finset.prod_pos (fun j _ => hf j)
    calc f j0 * ∏ j ∈ Finset.univ.erase j0, f j
        < g j0 * ∏ j ∈ Finset.univ.erase j0, f j := Nat.mul_lt_mul_of_pos_right (hfg j0) hrest_pos
      _ ≤ g j0 * ∏ j ∈ Finset.univ.erase j0, g j := Nat.mul_le_mul_left _ hrest_le
  have h3lt2 : 3 ^ K < 2 ^ S := by
    have hp := hprod_strict (fun j => 3 ^ c.a j * y j) (fun j => 2 ^ (c.a j + c.d j) * y (nxt j))
      (fun j => Nat.mul_pos (by positivity) (by have := hy_ge3 j; omega)) hstep_low
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hp
    exact Nat.lt_of_mul_lt_mul_right hp
  have h2lt4 : 2 ^ S < 4 ^ K := by
    have hp := hprod_strict (fun j => 2 ^ (c.a j + c.d j) * y (nxt j)) (fun j => 4 ^ c.a j * y j)
      (fun j => Nat.mul_pos (by positivity) (by have := hy_ge3 (nxt j); omega)) hstep_high
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hp
    exact Nat.lt_of_mul_lt_mul_right hp
  have hS_lt_2K : S < 2 * K := by
    have h4eq : 4 ^ K = 2 ^ (2 * K) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [h4eq] at h2lt4
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2lt4
  refine ⟨hy_ge3, h3lt2, hS_lt_2K, ?_⟩
  -- (3) For every common divisor `g ∣ S, g ∣ K`, `r = K / g ≥ 3` AND pure-`ℕ` Bernoulli!
  intro g hgS hgK
  set r := K / g
  set s := S / g
  have hK_eq : K = g * r := (Nat.mul_div_cancel' hgK).symm
  have hS_eq : S = g * s := (Nat.mul_div_cancel' hgS).symm
  have hK_pos : 1 ≤ K :=
    le_trans (c.ha_pos ⟨0, hm0⟩) (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have hg_pos : 1 ≤ g := by
    by_contra h; push Not at h
    have hg0 : g = 0 := by omega
    rw [hg0, zero_mul] at hK_eq; omega
  have hr_pos : 1 ≤ r := by
    by_contra h; push Not at h
    have hr0 : r = 0 := Nat.lt_one_iff.mp h
    rw [hr0, mul_zero] at hK_eq; omega
  have h3r_lt_2s : 3 ^ r < 2 ^ s := by
    by_contra h; push Not at h
    have : 2 ^ S ≤ 3 ^ K := by
      rw [hS_eq, hK_eq, mul_comm g s, mul_comm g r, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left h g
    omega
  have hs_lt_2r : s < 2 * r := by
    rw [hS_eq, hK_eq] at hS_lt_2K
    have : g * s < g * (2 * r) := by linarith only [hS_lt_2K]
    exact Nat.lt_of_mul_lt_mul_left this
  have hr_ge3 : 3 ≤ r := by
    by_contra h; push Not at h
    have h12 : r = 1 ∨ r = 2 := by omega
    rcases h12 with hr1 | hr2
    · rw [hr1] at h3r_lt_2s hs_lt_2r
      have hs1 : s ≤ 1 := by omega
      have h2le : 2 ^ s ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hs1
      omega
    · rw [hr2] at h3r_lt_2s hs_lt_2r
      have hs3 : s ≤ 3 := by omega
      have h2le : 2 ^ s ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hs3
      omega
  refine ⟨hr_ge3, ?_⟩
  -- Pure-`ℕ` binomial Bernoulli: `g * 2^S ≤ (3^r + g) * (2^S - 3^K)`!
  have hbern := pure_nat_bernoulli_mul_w16 (3 ^ r) g
  have hpow2 : (3 ^ r + 1) ^ g ≤ 2 ^ S := by
    rw [hS_eq, mul_comm g s, pow_mul]
    exact Nat.pow_le_pow_left (by omega : 3 ^ r + 1 ≤ 2 ^ s) g
  have hpow3 : (3 ^ r) ^ g = 3 ^ K := by rw [← pow_mul, mul_comm r g, hK_eq]
  have hineq : (3 ^ r + g) * 3 ^ K ≤ 3 ^ r * 2 ^ S := by
    calc (3 ^ r + g) * 3 ^ K = (3 ^ r + g) * (3 ^ r) ^ g := by rw [hpow3]
      _ ≤ 3 ^ r * (3 ^ r + 1) ^ g := hbern
      _ ≤ 3 ^ r * 2 ^ S := Nat.mul_le_mul_left _ hpow2
  zify [le_of_lt h3lt2] at hineq ⊢
  nlinarith

end CoreStructuresAndNontrivialBernoulli

/-! ### §1. Universal Min-Prefix Arc Master Bound & Expanding-Block Induction -/

section MinPrefixArcMasterBound

/-- Exact integer `X_0 = 2^{a 0} * w 0` circuit identity for `W16GeneralMCircuitPos m`. -/
private lemma w16_X0_exact_sum {m : ℕ} (c : W16GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) =
      ∑ j ∈ Finset.range m,
        2 ^ (partialAscentW16 c (j + 1) + partialDropW16 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW16 c (j + 1)) := by
  intro hm0 K S
  let X : ℕ → ℕ := fun u =>
    let idx : Fin m := ⟨u % m, Nat.mod_lt u hm0⟩
    2 ^ c.a idx * c.w idx
  have hX_step : ∀ j : Fin m,
      let jn : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩
      2 ^ (c.a j + c.d j) * (2 ^ c.a jn * c.w jn) =
        3 ^ c.a j * (2 ^ c.a j * c.w j) + 2 ^ c.a j * (2 ^ c.d j - 1) := by
    intro j jn
    have hst := c.hstep j
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have hwn : 1 ≤ c.w jn := by have := c.hw_odd jn; omega
    have h1 : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have h2 : 1 ≤ 2 ^ c.a jn * c.w jn := Nat.mul_pos (by positivity) hwn
    have h3 : 1 ≤ 2 ^ c.d j := Nat.one_le_pow (c.d j) 2 (by decide)
    dsimp only [jn] at h2 ⊢
    zify [h1, h2, h3] at hst ⊢
    rw [pow_add]; linear_combination -((2 : ℤ) ^ c.a j) * hst
  have hrec : ∀ k, k ≤ m →
      2 ^ (partialAscentW16 c k + partialDropW16 c k) * X k =
        3 ^ partialAscentW16 c k * X 0 +
          ∑ j ∈ Finset.range k,
            2 ^ (partialAscentW16 c (j + 1) + partialDropW16 c j) *
              (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
              3 ^ (partialAscentW16 c k - partialAscentW16 c (j + 1)) := by
    intro k; induction k with
    | zero => intro _; simp [partialAscentW16_zero, partialDropW16_zero]
    | succ k ih =>
        intro hk
        have hlt : k < m := by omega
        have ih' := ih (by omega)
        have hst := hX_step ⟨k, hlt⟩
        have hXk : X k = 2 ^ c.a ⟨k, hlt⟩ * c.w ⟨k, hlt⟩ := by
          dsimp only [X]; rw [show (⟨k % m, Nat.mod_lt k hm0⟩ : Fin m) = ⟨k, hlt⟩ from Fin.ext (Nat.mod_eq_of_lt hlt)]
        have hXk1 : X (k + 1) = 2 ^ c.a ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ := rfl
        dsimp only at hst
        rw [← hXk, ← hXk1] at hst
        rw [partialAscentW16_succ c hlt, partialDropW16_succ c hlt]
        have hpow_l : 2 ^ (partialAscentW16 c k + c.a ⟨k, hlt⟩ + (partialDropW16 c k + c.d ⟨k, hlt⟩)) * X (k + 1) =
            2 ^ (partialAscentW16 c k + partialDropW16 c k) * (2 ^ (c.a ⟨k, hlt⟩ + c.d ⟨k, hlt⟩) * X (k + 1)) := by
          conv_rhs => rw [← mul_assoc, ← pow_add]
          congr 1; exact congrArg (fun e => (2 : ℕ) ^ e) (by omega)
        rw [hpow_l, hst, mul_add]
        have h1 : 2 ^ (partialAscentW16 c k + partialDropW16 c k) * (3 ^ c.a ⟨k, hlt⟩ * X k) =
            3 ^ c.a ⟨k, hlt⟩ * (2 ^ (partialAscentW16 c k + partialDropW16 c k) * X k) := by ring
        rw [h1, ih', mul_add, ← mul_assoc, ← pow_add, add_comm (c.a ⟨k, hlt⟩), Finset.mul_sum]
        rw [Finset.sum_range_succ, add_assoc]
        congr 1
        rw [partialAscentW16_succ c hlt, Nat.sub_self, pow_zero, mul_one]; simp only [hlt, ↓reduceDIte]
        congr 1
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt : j < k := Finset.mem_range.mp hj
          have hle : partialAscentW16 c (j + 1) ≤ partialAscentW16 c k := partialAscentW16_mono c (by omega)
          have hsub : partialAscentW16 c k + c.a ⟨k, hlt⟩ - partialAscentW16 c (j + 1) =
              (partialAscentW16 c k - partialAscentW16 c (j + 1)) + c.a ⟨k, hlt⟩ := by omega
          rw [hsub, pow_add]; ring
        · rw [← mul_assoc, ← pow_add,
              show partialAscentW16 c k + partialDropW16 c k + c.a ⟨k, hlt⟩ =
                partialAscentW16 c k + c.a ⟨k, hlt⟩ + partialDropW16 c k by omega]
  have hm_eq := hrec m (le_refl m)
  have hAm : partialAscentW16 c m = K := partialAscentW16_full c
  have hDm : partialDropW16 c m = ∑ j : Fin m, c.d j := partialDropW16_full c
  have hADm : partialAscentW16 c m + partialDropW16 c m = S := by rw [hAm, hDm, ← Finset.sum_add_distrib]
  have hXm : X m = X 0 := by dsimp only [X]; simp
  rw [hADm, hAm, hXm] at hm_eq
  -- Note `3 ^ K < 2 ^ S` holds for EVERY `W16GeneralMCircuitPos m` (even trivial `{1}` has `3^m < 4^m`)!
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
      Fintype.prod_bijective nxt (rotate_bijective_w16 hm0 1) _ _ (fun _ => rfl)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  have hle : 3 ^ K * X 0 ≤ 2 ^ S * X 0 := Nat.mul_le_mul_right _ (le_of_lt h3lt)
  have hX0_val : X 0 = 2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩ := by dsimp only [X]; simp [Nat.zero_mod]
  rw [← hX0_val, Nat.sub_mul]; omega

/-- Strict integer sum upper bound on `(2^S - 3^K) * 2^{a 0}`:
`(2^S - 3^K) * 2^{a 0} < ∑_{j < m} 2^{S(c, j+1)} * 3^{K - A(c, j+1)}`. -/
private lemma w16_X0_strict_lt_sum {m : ℕ} (c : W16GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW16 c (j + 1) * 3 ^ (K - partialAscentW16 c (j + 1)) := by
  intro hm0 K S
  have hX0 := w16_X0_exact_sum c
  have hw0 : 1 ≤ c.w ⟨0, hm0⟩ := by have := c.hw_odd ⟨0, hm0⟩; omega
  have hle1 : (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ ≤ (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) := by
    rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hw0
  have hsum_lt : (∑ j ∈ Finset.range m,
        2 ^ (partialAscentW16 c (j + 1) + partialDropW16 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW16 c (j + 1))) <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW16 c (j + 1) * 3 ^ (K - partialAscentW16 c (j + 1)) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hm0⟩ (fun j hj => ?_)
    have hjlt : j < m := Finset.mem_range.mp hj
    simp only [hjlt, ↓reduceDIte]
    have hbm : 2 ^ c.d ⟨j, hjlt⟩ - 1 < 2 ^ c.d ⟨j, hjlt⟩ := by
      have := Nat.one_le_pow (c.d ⟨j, hjlt⟩) 2 (by decide); omega
    have h1 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hbm (by positivity : 0 < 2 ^ (partialAscentW16 c (j + 1) + partialDropW16 c j)))
      (by positivity : 0 < 3 ^ (K - partialAscentW16 c (j + 1)))
    have h2 : 2 ^ (partialAscentW16 c (j + 1) + partialDropW16 c j) * 2 ^ c.d ⟨j, hjlt⟩ =
        2 ^ partialStepW16 c (j + 1) := by
      rw [← pow_add]; congr 1
      unfold partialStepW16; rw [partialDropW16_succ c hjlt]; omega
    rwa [h2] at h1
  exact lt_of_le_of_lt (le_trans hle1 (le_of_eq hX0)) hsum_lt

/-- Real prefix product `P(c, u) = 3^{A(c, u)} / 2^{S(c, u)}`. -/
private noncomputable def prefixRatioW16 {m : ℕ} (c : W16GeneralMCircuitPos m) (u : ℕ) : ℝ :=
  (3 : ℝ) ^ partialAscentW16 c u / (2 : ℝ) ^ partialStepW16 c u

private lemma prefixRatioW16_pos {m : ℕ} (c : W16GeneralMCircuitPos m) (u : ℕ) :
    0 < prefixRatioW16 c u := by
  unfold prefixRatioW16; positivity

private lemma prefixRatioW16_zero {m : ℕ} (c : W16GeneralMCircuitPos m) :
    prefixRatioW16 c 0 = 1 := by
  simp [prefixRatioW16, partialAscentW16_zero, partialStepW16_zero]

private lemma prefixRatioW16_succ {m : ℕ} (c : W16GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    prefixRatioW16 c (u + 1) =
      prefixRatioW16 c u * ((3 : ℝ) ^ c.a ⟨u, hu⟩ / (2 : ℝ) ^ (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩)) := by
  unfold prefixRatioW16
  rw [partialAscentW16_succ c hu, partialStepW16_succ c hu, pow_add, pow_add]
  ring

private lemma prefixRatioW16_full_lt_one {m : ℕ} (c : W16GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW16 c) :
    prefixRatioW16 c m < 1 := by
  have h3lt := (universal_all_m_nontrivial_S_lt_two_K_r_ge_three_and_bernoulli c hnt).2.1
  unfold prefixRatioW16
  rw [partialAscentW16_full, partialStepW16_full, div_lt_one (by positivity)]
  exact_mod_cast h3lt

/-- Min-prefix cyclic rotation suffix property: EVERY nontrivial `m`-circuit possesses a rotation `rstar`
such that EVERY suffix product of `c' := rotate c rstar` is `≤ 1`, equivalently
`∀ s ≤ m, prefixRatioW16 c' m ≤ prefixRatioW16 c' s`! -/
private lemma exists_min_prefix_suffix_le_one_w16 {m : ℕ} (c : W16GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW16 c) :
    ∃ rstar : Fin m, ∀ s : ℕ, s ≤ m →
      prefixRatioW16 (rotateMCircuitW16 c rstar.1) m ≤ prefixRatioW16 (rotateMCircuitW16 c rstar.1) s := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨rstar, _, hr_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin m => prefixRatioW16 c j.1) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  refine ⟨rstar, ?_⟩
  set c' := rotateMCircuitW16 c rstar.1
  have hrel := rotateMCircuitW16_partial_rel c rstar
  have hPm_eq : prefixRatioW16 c' m = prefixRatioW16 c m := by
    unfold prefixRatioW16
    rw [partialAscentW16_full, partialStepW16_full, partialAscentW16_full, partialStepW16_full,
        (rotateMCircuitW16_sums c rstar.1).1, (rotateMCircuitW16_sums c rstar.1).2.2]
  have hPm_lt : prefixRatioW16 c m < 1 := prefixRatioW16_full_lt_one c hnt
  intro s hs
  by_cases hsm : s = m
  · rw [hsm]
  · by_cases hlt : rstar.1 + s < m
    · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_lt hlt)
      change partialAscentW16 c' s + partialAscentW16 c rstar.1 = partialAscentW16 c (rstar.1 + s) at hA
      change partialDropW16 c' s + partialDropW16 c rstar.1 = partialDropW16 c (rstar.1 + s) at hD
      have hS : partialStepW16 c' s + partialStepW16 c rstar.1 = partialStepW16 c (rstar.1 + s) := by
        unfold partialStepW16; omega
      have hmin := hr_min ⟨rstar.1 + s, hlt⟩ (Finset.mem_univ _)
      have hmul : prefixRatioW16 c' s * prefixRatioW16 c rstar.1 = prefixRatioW16 c (rstar.1 + s) := by
        unfold prefixRatioW16
        rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have hpos := prefixRatioW16_pos c rstar.1
      have h1le : 1 ≤ prefixRatioW16 c' s := by nlinarith
      linarith
    · by_cases heq : rstar.1 + s = m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_eq heq)
        change partialAscentW16 c' s + partialAscentW16 c rstar.1 = partialAscentW16 c (rstar.1 + s) at hA
        change partialDropW16 c' s + partialDropW16 c rstar.1 = partialDropW16 c (rstar.1 + s) at hD
        rw [heq] at hA hD
        have hS : partialStepW16 c' s + partialStepW16 c rstar.1 = partialStepW16 c m := by
          unfold partialStepW16; omega
        have hmul : prefixRatioW16 c' s * prefixRatioW16 c rstar.1 = prefixRatioW16 c m := by
          unfold prefixRatioW16
          rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hmin0 := hr_min ⟨0, hm0⟩ (Finset.mem_univ _)
        rw [prefixRatioW16_zero] at hmin0
        have hpos_s := prefixRatioW16_pos c' s
        rw [hPm_eq, ← hmul]
        nlinarith
      · have hgt : m < rstar.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 (le_of_lt hgt)
        change partialAscentW16 c' s + partialAscentW16 c rstar.1 =
          (∑ j : Fin m, c.a j) + partialAscentW16 c (rstar.1 + s - m) at hA
        change partialDropW16 c' s + partialDropW16 c rstar.1 =
          (∑ j : Fin m, c.d j) + partialDropW16 c (rstar.1 + s - m) at hD
        have hS : partialStepW16 c' s + partialStepW16 c rstar.1 =
            (∑ j : Fin m, (c.a j + c.d j)) + partialStepW16 c (rstar.1 + s - m) := by
          unfold partialStepW16; rw [Finset.sum_add_distrib]; omega
        have hlt2 : rstar.1 + s - m < m := by have := rstar.2; omega
        have hmin := hr_min ⟨rstar.1 + s - m, hlt2⟩ (Finset.mem_univ _)
        have hmul : prefixRatioW16 c' s * prefixRatioW16 c rstar.1 =
            prefixRatioW16 c m * prefixRatioW16 c (rstar.1 + s - m) := by
          unfold prefixRatioW16
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW16_full, partialStepW16_full, hA, hS]
        have hpos2 := prefixRatioW16_pos c (rstar.1 + s - m)
        have hpos_s := prefixRatioW16_pos c' s
        rw [hPm_eq]
        nlinarith

/-- Per-block ratio `R_j = 3^{a_j} / 2^{a_j + d_j}`. -/
private noncomputable def blockRatioW16 {m : ℕ} (c : W16GeneralMCircuitPos m) (j : Fin m) : ℝ :=
  (3 : ℝ) ^ c.a j / (2 : ℝ) ^ (c.a j + c.d j)

private lemma blockRatioW16_pos {m : ℕ} (c : W16GeneralMCircuitPos m) (j : Fin m) :
    0 < blockRatioW16 c j := by
  unfold blockRatioW16; positivity

private lemma prefixRatioW16_eq_prod {m : ℕ} (c : W16GeneralMCircuitPos m) {u : ℕ} (hu : u ≤ m) :
    prefixRatioW16 c u = ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW16 c j := by
  induction u with
  | zero => simp [prefixRatioW16_zero]
  | succ u ih =>
      have hlt : u < m := by omega
      rw [prefixRatioW16_succ c hlt, ih (by omega)]
      have hset : Finset.univ.filter (fun j : Fin m => j.1 < u + 1) =
          insert ⟨u, hlt⟩ (Finset.univ.filter (fun j : Fin m => j.1 < u)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨u, hlt⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => j.1 < u) := by
        simp
      rw [hset, Finset.prod_insert hnotmem, mul_comm]; rfl

private lemma prod_le_one_real_w16 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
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

private lemma one_le_prod_real_w16 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs1 := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma prod_le_prod_real_w16 {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s)
      have hale := hle a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have hsle := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma prod_le_prod_subset_one_le_real_w16 {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) (f : α → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0
  have hd1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real_w16 (t \ s) f (fun i hi => by
    have := Finset.mem_sdiff.mp hi; exact h1 i this.1 this.2)
  nlinarith

/-- Any interval product `∏_{s ≤ j < k} R_j` is bounded above by the expanding-block prefix product
`∏_{j < k, j ∈ E(c)} R_j`! -/
private lemma interval_prod_le_expanding_prefix_w16 {m : ℕ} (c : W16GeneralMCircuitPos m)
    {s k : ℕ} (hsk : s ≤ k) (hkm : k ≤ m) :
    prefixRatioW16 c k / prefixRatioW16 c s ≤
      ∏ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k), blockRatioW16 c j := by
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < s))
      (Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Finset.univ.filter (fun j : Fin m => j.1 < k) =
      Finset.univ.filter (fun j : Fin m => j.1 < s) ∪
        Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdiv : prefixRatioW16 c k / prefixRatioW16 c s =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k), blockRatioW16 c j := by
    rw [prefixRatioW16_eq_prod c hkm, prefixRatioW16_eq_prod c (le_trans hsk hkm),
        hunion, Finset.prod_union hdisj, mul_div_cancel_left₀ _
          (ne_of_gt (Finset.prod_pos (fun j _ => blockRatioW16_pos c j)))]
  rw [hdiv]
  set I := Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)
  set I_E := I.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)
  set I_C := I.filter (fun j => ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j))
  have hsplit : (∏ j ∈ I, blockRatioW16 c j) = (∏ j ∈ I_E, blockRatioW16 c j) * (∏ j ∈ I_C, blockRatioW16 c j) := by
    exact (Finset.prod_filter_mul_prod_filter_not I (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) (blockRatioW16 c)).symm
  rw [hsplit]
  have hC_le1 : (∏ j ∈ I_C, blockRatioW16 c j) ≤ 1 :=
    prod_le_one_real_w16 I_C (blockRatioW16 c) (fun j _ => le_of_lt (blockRatioW16_pos c j)) (fun j hj => by
      have hnot : ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) := (Finset.mem_filter.mp hj).2
      unfold blockRatioW16
      rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot))
  have hsub : I_E ⊆ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k) := by
    intro j hj
    simp only [I_E, I, expandingSetW16, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.2, hj.1.2⟩
  have hE_le : (∏ j ∈ I_E, blockRatioW16 c j) ≤
      ∏ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k), blockRatioW16 c j :=
    prod_le_prod_subset_one_le_real_w16 hsub (blockRatioW16 c) (fun j _ => le_of_lt (blockRatioW16_pos c j))
      (fun j hj _ => by
        have hexp : 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j := by
          simp only [expandingSetW16, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hj.1
        unfold blockRatioW16
        rw [one_le_div (by positivity)]
        exact_mod_cast hexp)
  have hIE_pos : 0 < ∏ j ∈ I_E, blockRatioW16 c j := Finset.prod_pos (fun j _ => blockRatioW16_pos c j)
  calc (∏ j ∈ I_E, blockRatioW16 c j) * (∏ j ∈ I_C, blockRatioW16 c j)
      ≤ (∏ j ∈ I_E, blockRatioW16 c j) * 1 := mul_le_mul_of_nonneg_left hC_le1 (le_of_lt hIE_pos)
    _ = ∏ j ∈ I_E, blockRatioW16 c j := mul_one _
    _ ≤ ∏ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k), blockRatioW16 c j := hE_le

/-- Universal master block bound: whenever `c` satisfies the suffix property
`∀ s ≤ m, prefixRatioW16 c m ≤ prefixRatioW16 c s`, EVERY block `k : Fin m` satisfies
`(1 - 3^K / 2^S) * 2^{a_k} < m * (3 / 2)^{∑_{j < k, j ∈ E(c)} a_j}`! -/
private lemma universal_master_block_bound_w16 {m : ℕ} (c : W16GeneralMCircuitPos m)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW16 c m ≤ prefixRatioW16 c s)
    (k : Fin m) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      (m : ℝ) * ((3 : ℝ) / 2) ^ (∑ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k.1), c.a j) := by
  intro K S
  have hm0 : 0 < m := by have := c.hm; omega
  set ck := rotateMCircuitW16 c k.1
  have hsum_ck := rotateMCircuitW16_sums c k.1
  have hX0 := w16_X0_strict_lt_sum ck
  dsimp only at hX0
  rw [hsum_ck.1, hsum_ck.2.2] at hX0
  have ha_eq : ck.a ⟨0, hm0⟩ = c.a k := by
    dsimp only [ck, rotateMCircuitW16]
    have : (⟨(0 + k.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = k := Fin.ext (by simp [Nat.mod_eq_of_lt k.2])
    rw [this]
  rw [ha_eq] at hX0
  have h3lt : 3 ^ K < 2 ^ S := by
    by_contra h; push Not at h
    have : 2 ^ S - 3 ^ K = 0 := Nat.sub_eq_zero_of_le h
    -- Actually wait: `hX0` doesn't contradict `0 < ...`, prove `3^K < 2^S` from `hsuf 0`?
    -- Better: `hX0` uses `2^S - 3^K`; wait we only need `3^K ≤ 2^S` to cast!
    have hP0 := hsuf 0 (Nat.zero_le m)
    rw [prefixRatioW16_zero] at hP0
    unfold prefixRatioW16 at hP0
    rw [partialAscentW16_full, partialStepW16_full, div_le_one (by positivity)] at hP0
    have hle : 3 ^ K ≤ 2 ^ S := by exact_mod_cast hP0
    -- Can `3^K = 2^S`? No, since `K ≥ 1` (`3^K` odd, `2^S` even)!
    have hK1 : 1 ≤ K := le_trans (c.ha_pos ⟨0, hm0⟩)
      (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    have hS1 : 1 ≤ S := by
      have hle_s : c.a ⟨0, hm0⟩ + c.d ⟨0, hm0⟩ ≤ S :=
        Finset.single_le_sum (f := fun j => c.a j + c.d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hm0⟩ : Fin m))
      have := c.ha_pos ⟨0, hm0⟩; omega
    have hodd : 3 ^ K % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have heven : 2 ^ S % 2 = 0 := by have := dvd_pow_self 2 (by omega : S ≠ 0); omega
    omega
  have hX0_r : ((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW16 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW16 ck (t + 1)) := by
    have hcast : (((2 ^ S - 3 ^ K) * 2 ^ c.a k : ℕ) : ℝ) <
        ((∑ t ∈ Finset.range m, 2 ^ partialStepW16 ck (t + 1) * 3 ^ (K - partialAscentW16 ck (t + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hX0
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt h3lt), Nat.cast_sum] at hcast
    push_cast at hcast; exact hcast
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hdiv_lt : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, prefixRatioW16 ck m / prefixRatioW16 ck (t + 1) := by
    have hL : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k =
        (((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k) / (2 : ℝ) ^ S := by
      field_simp
    rw [hL]
    have hR : (∑ t ∈ Finset.range m, prefixRatioW16 ck m / prefixRatioW16 ck (t + 1)) =
        (∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW16 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW16 ck (t + 1))) /
          (2 : ℝ) ^ S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htlt : t < m := Finset.mem_range.mp ht
      have hAle : partialAscentW16 ck (t + 1) ≤ K := by
        dsimp only [K]; rw [← hsum_ck.1, ← partialAscentW16_full ck]; exact partialAscentW16_mono ck (by omega)
      unfold prefixRatioW16
      rw [partialAscentW16_full, partialStepW16_full, hsum_ck.1, hsum_ck.2.2]
      have h3split : (3 : ℝ) ^ K = (3 : ℝ) ^ partialAscentW16 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW16 ck (t + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hAle]
      dsimp only [K, S] at h3split ⊢
      rw [h3split]; field_simp
    rw [hR]
    exact div_lt_div_of_pos_right hX0_r h2S_pos
  -- Bound EVERY summand `P(ck, m) / P(ck, t + 1) ≤ ∏_{j < k, j ∈ E(c)} R_j ≤ (3/2)^{∑_{j < k, j ∈ E(c)} a_j}`!
  have hrel := rotateMCircuitW16_partial_rel c k
  have hPck_m : prefixRatioW16 ck m = prefixRatioW16 c m := by
    unfold prefixRatioW16
    rw [partialAscentW16_full, partialStepW16_full, partialAscentW16_full, partialStepW16_full,
        hsum_ck.1, hsum_ck.2.2]
  have hterm_le : ∀ t ∈ Finset.range m,
      prefixRatioW16 ck m / prefixRatioW16 ck (t + 1) ≤
        ∏ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k.1), blockRatioW16 c j := by
    intro t ht
    have htlt : t < m := Finset.mem_range.mp ht
    by_cases hle : k.1 + (t + 1) ≤ m
    · obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).1 hle
      change partialAscentW16 ck (t + 1) + partialAscentW16 c k.1 = partialAscentW16 c (k.1 + (t + 1)) at hA
      change partialDropW16 ck (t + 1) + partialDropW16 c k.1 = partialDropW16 c (k.1 + (t + 1)) at hD
      have hS : partialStepW16 ck (t + 1) + partialStepW16 c k.1 = partialStepW16 c (k.1 + (t + 1)) := by
        unfold partialStepW16; omega
      have hmul : prefixRatioW16 ck (t + 1) * prefixRatioW16 c k.1 = prefixRatioW16 c (k.1 + (t + 1)) := by
        unfold prefixRatioW16; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have heq : prefixRatioW16 ck m / prefixRatioW16 ck (t + 1) =
          (prefixRatioW16 c m / prefixRatioW16 c (k.1 + (t + 1))) * prefixRatioW16 c k.1 := by
        rw [hPck_m, ← hmul]
        have hp1 := ne_of_gt (prefixRatioW16_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW16_pos c k.1)
        field_simp
      rw [heq]
      have hsuf1 : prefixRatioW16 c m / prefixRatioW16 c (k.1 + (t + 1)) ≤ 1 := by
        rw [div_le_one (prefixRatioW16_pos c _)]; exact hsuf (k.1 + (t + 1)) hle
      have hint := interval_prod_le_expanding_prefix_w16 c (Nat.zero_le k.1) (le_of_lt k.2)
      rw [prefixRatioW16_zero, div_one] at hint
      calc (prefixRatioW16 c m / prefixRatioW16 c (k.1 + (t + 1))) * prefixRatioW16 c k.1
          ≤ 1 * prefixRatioW16 c k.1 := mul_le_mul_of_nonneg_right hsuf1 (le_of_lt (prefixRatioW16_pos c k.1))
        _ = prefixRatioW16 c k.1 := one_mul _
        _ ≤ ∏ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k.1), blockRatioW16 c j := hint
    · have hgt : m < k.1 + (t + 1) := by omega
      obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).2 (le_of_lt hgt)
      change partialAscentW16 ck (t + 1) + partialAscentW16 c k.1 =
        (∑ j : Fin m, c.a j) + partialAscentW16 c (k.1 + (t + 1) - m) at hA
      change partialDropW16 ck (t + 1) + partialDropW16 c k.1 =
        (∑ j : Fin m, c.d j) + partialDropW16 c (k.1 + (t + 1) - m) at hD
      have hS : partialStepW16 ck (t + 1) + partialStepW16 c k.1 =
          S + partialStepW16 c (k.1 + (t + 1) - m) := by
        unfold partialStepW16; dsimp only [S]; rw [Finset.sum_add_distrib]; omega
      have hmul : prefixRatioW16 ck (t + 1) * prefixRatioW16 c k.1 =
          prefixRatioW16 c m * prefixRatioW16 c (k.1 + (t + 1) - m) := by
        unfold prefixRatioW16
        rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
            partialAscentW16_full, partialStepW16_full, hA, hS]
      have heq : prefixRatioW16 ck m / prefixRatioW16 ck (t + 1) =
          prefixRatioW16 c k.1 / prefixRatioW16 c (k.1 + (t + 1) - m) := by
        rw [hPck_m]
        have hp1 := ne_of_gt (prefixRatioW16_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW16_pos c (k.1 + (t + 1) - m))
        rw [div_eq_div_iff hp1 hp2]; linarith
      rw [heq]
      exact interval_prod_le_expanding_prefix_w16 c (by omega) (le_of_lt k.2)
  have hprod_le : (∏ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k.1), blockRatioW16 c j) ≤
      ((3 : ℝ) / 2) ^ (∑ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k.1), c.a j) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine prod_le_prod_real_w16 _ _ _ (fun j _ => le_of_lt (blockRatioW16_pos c j)) (fun j _ => ?_)
    unfold blockRatioW16
    rw [div_pow, pow_add]
    have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ c.d j := by exact_mod_cast Nat.one_le_pow (c.d j) 2 (by decide)
    have hden : (2 : ℝ) ^ c.a j ≤ (2 : ℝ) ^ c.a j * (2 : ℝ) ^ c.d j := by
      have hp : (0 : ℝ) < (2 : ℝ) ^ c.a j := by positivity
      nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hsum_ub : (∑ t ∈ Finset.range m, prefixRatioW16 ck m / prefixRatioW16 ck (t + 1)) ≤
      (m : ℝ) * ((3 : ℝ) / 2) ^ (∑ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k.1), c.a j) := by
    calc (∑ t ∈ Finset.range m, prefixRatioW16 ck m / prefixRatioW16 ck (t + 1))
        ≤ ∑ _t ∈ Finset.range m, ((3 : ℝ) / 2) ^ (∑ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k.1), c.a j) :=
          Finset.sum_le_sum (fun t ht => le_trans (hterm_le t ht) hprod_le)
      _ = (m : ℝ) * ((3 : ℝ) / 2) ^ (∑ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k.1), c.a j) := by
          simp
  exact lt_of_lt_of_le hdiv_lt hsum_ub

/-- Logarithmic form of the universal master block bound (`x = log 3 / log 2`,
`L = log (m / (1 - 3^K / 2^S)) / log 2`). -/
private lemma universal_master_block_log_bound_w16 {m : ℕ} (c : W16GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW16 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW16 c m ≤ prefixRatioW16 c s)
    (k : Fin m) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    (c.a k : ℝ) < L + (x - 1) * ∑ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k.1), (c.a j : ℝ) := by
  intro K S x L
  have hm0 : 0 < m := by have := c.hm; omega
  have h3lt := (universal_all_m_nontrivial_S_lt_two_K_r_ge_three_and_bernoulli c hnt).2.1
  have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
    have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
    linarith
  have hmb := universal_master_block_bound_w16 c hsuf k
  dsimp only at hmb
  set Esum := ∑ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k.1), c.a j
  have h2ak_lt : (2 : ℝ) ^ c.a k < ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) * ((3 : ℝ) / 2) ^ Esum := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]; linarith
  have hlog_lt : Real.log ((2 : ℝ) ^ c.a k) <
      Real.log (((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) * ((3 : ℝ) / 2) ^ Esum) :=
    Real.log_lt_log (by positivity) h2ak_lt
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      show Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 from Real.log_div (by norm_num) (by norm_num)] at hlog_lt
  have hdiv := div_lt_div_of_pos_right hlog_lt hlog2_pos
  have hL_eq : ((c.a k : ℝ) * Real.log 2) / Real.log 2 = (c.a k : ℝ) := by field_simp
  have hR_eq : (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) +
        (Esum : ℝ) * (Real.log 3 - Real.log 2)) / Real.log 2 =
      L + (x - 1) * (Esum : ℝ) := by
    dsimp only [L, x]; field_simp
  rw [hL_eq, hR_eq] at hdiv
  have hcast : (Esum : ℝ) = ∑ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < k.1), (c.a j : ℝ) := by
    dsimp only [Esum]; rw [Nat.cast_sum]
  rwa [← hcast]

private lemma geomSumW16_succ (x : ℝ) (p : ℕ) :
    geomSumW16 x (p + 1) = geomSumW16 x p + x ^ p := by
  unfold geomSumW16; exact Finset.sum_range_succ _ p

private lemma geomSumW16_mul_sub_one (x : ℝ) (p : ℕ) :
    (x - 1) * geomSumW16 x p = x ^ p - 1 := by
  induction p with
  | zero => simp [geomSumW16]
  | succ p ih => rw [geomSumW16_succ, mul_add, ih]; ring

/-- 10-line inductive expanding-block sum bound: for ANY `c` with the suffix property
`∀ s ≤ m, P(c, m) ≤ P(c, s)`, `∀ u ≤ m`,
`∑_{j ∈ E(c), j < u} a_j ≤ geomSumW16 x |{j ∈ E(c) : j < u}| * L` (with strict `<` when non-empty)! -/
private lemma expanding_prefix_sum_le_geomSum_w16 {m : ℕ} (c : W16GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW16 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW16 c m ≤ prefixRatioW16 c s) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∀ u : ℕ, u ≤ m →
      ∑ j ∈ (expandingSetW16 c).filter (fun j : Fin m => j.1 < u), (c.a j : ℝ) ≤
        geomSumW16 x ((expandingSetW16 c).filter (fun j : Fin m => j.1 < u)).card * L := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  intro u; induction u with
  | zero => intro _; simp [geomSumW16]
  | succ u ih =>
      intro hu
      have hlt : u < m := by omega
      have ih' := ih (by omega)
      set E_u := (expandingSetW16 c).filter (fun j : Fin m => j.1 < u)
      set E_u1 := (expandingSetW16 c).filter (fun j : Fin m => j.1 < u + 1)
      by_cases hmem : (⟨u, hlt⟩ : Fin m) ∈ expandingSetW16 c
      · have hset : E_u1 = insert ⟨u, hlt⟩ E_u := by
          ext j; simp only [E_u1, E_u, Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hju : j.1 = u
            · left; exact hju
            · right; exact ⟨h1, by omega⟩
          · rintro (hju | ⟨h1, h2⟩)
            · have : j = ⟨u, hlt⟩ := Fin.ext hju
              rw [this]; exact ⟨hmem, by dsimp only; omega⟩
            · exact ⟨h1, by omega⟩
        have hnotmem : (⟨u, hlt⟩ : Fin m) ∉ E_u := by simp [E_u]
        rw [hset, Finset.sum_insert hnotmem, Finset.card_insert_of_notMem hnotmem, geomSumW16_succ]
        have hbk := universal_master_block_log_bound_w16 c hnt hsuf ⟨u, hlt⟩
        dsimp only at hbk
        have hstep_u : (c.a ⟨u, hlt⟩ : ℝ) < x ^ E_u.card * L := by
          have h1 : (x - 1) * ∑ j ∈ E_u, (c.a j : ℝ) ≤ (x - 1) * (geomSumW16 x E_u.card * L) :=
            mul_le_mul_of_nonneg_left ih' (by linarith)
          have h2 : L + (x - 1) * (geomSumW16 x E_u.card * L) = x ^ E_u.card * L := by
            have hgs := geomSumW16_mul_sub_one x E_u.card
            calc L + (x - 1) * (geomSumW16 x E_u.card * L)
                = L + ((x - 1) * geomSumW16 x E_u.card) * L := by ring
              _ = L + (x ^ E_u.card - 1) * L := by rw [hgs]
              _ = x ^ E_u.card * L := by ring
          linarith
        linarith
      · have hset : E_u1 = E_u := by
          ext j; simp only [E_u1, E_u, Finset.mem_filter]
          constructor
          · intro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            by_contra hge
            have : j = ⟨u, hlt⟩ := Fin.ext (by dsimp only; omega)
            exact hmem (this ▸ h1)
          · intro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        rw [hset]; exact ih'

/-- Universal `K < expandingWeightW16 x m p * L` bound for EVERY nontrivial `m`-circuit! -/
private lemma universal_K_lt_expandingWeight_mul_L_w16 {m : ℕ} (c : W16GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW16 c) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    expandingCountW16 c < m ∧ (K : ℝ) < expandingWeightW16 x m (expandingCountW16 c) * L := by
  intro K S x L
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨rstar, hsuf⟩ := exists_min_prefix_suffix_le_one_w16 c hnt
  set c' := rotateMCircuitW16 c rstar.1
  have hnt' := rotateMCircuitW16_nontrivial c hnt rstar.1
  have hsums := rotateMCircuitW16_sums c rstar.1
  have hp_eq : expandingCountW16 c' = expandingCountW16 c := rotateMCircuitW16_expandingCount c rstar.1
  set E := expandingSetW16 c'
  set p := E.card
  -- Strictly `< m` expanding blocks because `∏ R_j = 3^K / 2^S < 1`!
  have hp_lt : p < m := by
    by_contra hge; push Not at hge
    have hcard_univ : (Finset.univ : Finset (Fin m)).card = m := by simp
    have hE_univ : E = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ E) (by omega)
    have hall : ∀ j : Fin m, 2 ^ (c'.a j + c'.d j) ≤ 3 ^ c'.a j := by
      intro j
      have : j ∈ E := by rw [hE_univ]; exact Finset.mem_univ j
      exact (Finset.mem_filter.mp this).2
    have hprod_le : (∏ j : Fin m, 2 ^ (c'.a j + c'.d j)) ≤ ∏ j : Fin m, 3 ^ c'.a j :=
      Finset.prod_le_prod (fun j _ => hall j)
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsums.1, hsums.2.2] at hprod_le
    have h3lt := (universal_all_m_nontrivial_S_lt_two_K_r_ge_three_and_bernoulli c hnt).2.1
    omega
  refine ⟨by rw [← hp_eq]; exact hp_lt, ?_⟩
  rw [← hp_eq]
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  -- Sum over `E`: `≤ G_p * L`
  have hE_eq : E.filter (fun j : Fin m => j.1 < m) = E := by
    ext j; simp
  have hE_sum : ∑ j ∈ E, (c'.a j : ℝ) ≤ geomSumW16 x p * L := by
    have h := expanding_prefix_sum_le_geomSum_w16 c' hnt' hsuf m (le_refl m)
    rw [hsums.1, hsums.2.2, hE_eq] at h
    exact h
  -- Sum over `Eᶜ`: non-empty since `p < m`, and EVERY `k ∈ Eᶜ` satisfies `(c'.a k : ℝ) < x ^ p * L`!
  set Ec := Finset.univ.filter (fun j : Fin m => j ∉ E)
  have hEc_card : Ec.card = m - p := by
    have hdisj : Disjoint E Ec := by
      rw [Finset.disjoint_left]; intro j hj h2; exact (Finset.mem_filter.mp h2).2 hj
    have hunion : E ∪ Ec = Finset.univ := by
      ext j; simp only [Ec, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (j ∈ E)
    have hsum_card := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum_card
    omega
  have hEc_nonempty : Ec.Nonempty := Finset.card_pos.mp (by omega)
  have hEc_lt : ∀ k ∈ Ec, (c'.a k : ℝ) < x ^ p * L := by
    intro k _
    have hbk := universal_master_block_log_bound_w16 c' hnt' hsuf k
    dsimp only at hbk
    rw [hsums.1, hsums.2.2] at hbk
    have hsub : E.filter (fun j : Fin m => j.1 < k.1) ⊆ E := Finset.filter_subset _ _
    have hsub_le : ∑ j ∈ E.filter (fun j : Fin m => j.1 < k.1), (c'.a j : ℝ) ≤ ∑ j ∈ E, (c'.a j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    have hgs := geomSumW16_mul_sub_one x p
    have h1 : (x - 1) * ∑ j ∈ E.filter (fun j : Fin m => j.1 < k.1), (c'.a j : ℝ) ≤
        (x - 1) * (geomSumW16 x p * L) :=
      mul_le_mul_of_nonneg_left (le_trans hsub_le hE_sum) (by linarith)
    have h2 : L + (x - 1) * (geomSumW16 x p * L) = x ^ p * L := by
      calc L + (x - 1) * (geomSumW16 x p * L) = L + ((x - 1) * geomSumW16 x p) * L := by ring
        _ = L + (x ^ p - 1) * L := by rw [hgs]
        _ = x ^ p * L := by ring
    linarith
  have hEc_sum_lt : ∑ k ∈ Ec, (c'.a k : ℝ) < ((m - p : ℕ) : ℝ) * x ^ p * L := by
    calc ∑ k ∈ Ec, (c'.a k : ℝ)
        < ∑ _k ∈ Ec, (x ^ p * L) := Finset.sum_lt_sum_of_nonempty hEc_nonempty hEc_lt
      _ = (Ec.card : ℝ) * (x ^ p * L) := by simp
      _ = ((m - p : ℕ) : ℝ) * x ^ p * L := by rw [hEc_card]; ring
  have hK_split : (K : ℝ) = ∑ j ∈ E, (c'.a j : ℝ) + ∑ j ∈ Ec, (c'.a j : ℝ) := by
    have hdisj : Disjoint E Ec := by
      rw [Finset.disjoint_left]; intro j hj h2; exact (Finset.mem_filter.mp h2).2 hj
    have hunion : E ∪ Ec = Finset.univ := by
      ext j; simp only [Ec, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (j ∈ E)
    dsimp only [K]
    rw [← hsums.1, Nat.cast_sum, ← hunion, Finset.sum_union hdisj]
  change (K : ℝ) < (geomSumW16 x p + ((m - p : ℕ) : ℝ) * x ^ p) * L
  rw [hK_split]; linarith

/-- Shared rational bounds on `x = Real.log 3 / Real.log 2`: `3 / 2 < x < 485 / 306`! -/
private lemma log3_div_log2_bounds_w16 :
    (3 : ℝ) / 2 < Real.log 3 / Real.log 2 ∧
    Real.log 3 / Real.log 2 < (485 : ℝ) / 306 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have h : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  · rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
    have hpow_nat : 3 ^ 306 < 2 ^ 485 := by
      have h : 3 ^ 153 * 3 ^ 153 < 2 * (2 ^ 242 * 2 ^ 242) := by norm_num
      have h1 : 3 ^ 306 = 3 ^ 153 * 3 ^ 153 := by rw [← pow_add]
      have h2 : 2 ^ 485 = 2 * (2 ^ 242 * 2 ^ 242) := by rw [← pow_add, ← pow_succ']
      omega
    have hpow_r : (3 : ℝ) ^ 306 < (2 : ℝ) ^ 485 := by exact_mod_cast hpow_nat
    have h : Real.log ((3 : ℝ) ^ 306) < Real.log ((2 : ℝ) ^ 485) :=
      Real.log_lt_log (by positivity) hpow_r
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

/-- Universal `L`-upper-bound lemmas from pure-`ℕ` Bernoulli `r ≥ 3` (`3^r ≥ 27`)! -/
private lemma L_le_sharp_w16 {m K S g : ℕ}
    (hm : 1 ≤ m) (hg : 1 ≤ g) (h3lt : 3 ^ K < 2 ^ S)
    (hr3 : 3 ≤ K / g)
    (hbern : g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K))
    (h27 : 27 * m + m * g ≤ 27 * g) :
    Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2 ≤
      ((K / g : ℕ) : ℝ) * (Real.log 3 / Real.log 2) := by
  set r := K / g
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h3r_ge27 : 27 ≤ 3 ^ r := calc 27 = 3 ^ 3 := by decide
    _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr3
  have hm_le : m * (3 ^ r + g) ≤ g * 3 ^ r := by
    have h1 : 27 * (m * (3 ^ r + g)) = 27 * m * 3 ^ r + 27 * (m * g) := by ring
    have h2 : 27 * (m * g) ≤ (m * g) * 3 ^ r := by rw [mul_comm (m * g)]; exact Nat.mul_le_mul_right _ h3r_ge27
    have h3 : (27 * m + m * g) * 3 ^ r ≤ (27 * g) * 3 ^ r := Nat.mul_le_mul_right _ h27
    nlinarith
  have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
    have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
    linarith
  have hbern_r : (g : ℝ) * (2 : ℝ) ^ S ≤ ((3 : ℝ) ^ r + (g : ℝ)) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by
    have hc : ((g * 2 ^ S : ℕ) : ℝ) ≤ (((3 ^ r + g) * (2 ^ S - 3 ^ K) : ℕ) : ℝ) := by exact_mod_cast hbern
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (le_of_lt h3lt)] at hc
    push_cast at hc; exact hc
  have hfrac_le : (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤ (3 : ℝ) ^ r := by
    have hm_r : (m : ℝ) * ((3 : ℝ) ^ r + (g : ℝ)) ≤ (g : ℝ) * (3 : ℝ) ^ r := by exact_mod_cast hm_le
    rw [div_le_iff₀ hden_pos]
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have h1 : (g : ℝ) ≤ ((3 : ℝ) ^ r + (g : ℝ)) * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by
      have : ((2 : ℝ) ^ S - (3 : ℝ) ^ K) = (2 : ℝ) ^ S * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by field_simp
      rw [this] at hbern_r
      nlinarith
    have h2 : (m : ℝ) * (g : ℝ) ≤ (m : ℝ) * ((3 : ℝ) ^ r + (g : ℝ)) * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    have h3 : (m : ℝ) * (g : ℝ) ≤ (g : ℝ) * (3 : ℝ) ^ r * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by
      nlinarith
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
    nlinarith
  have hlog_le : Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) ≤ Real.log ((3 : ℝ) ^ r) :=
    Real.log_le_log (div_pos (by exact_mod_cast hm) hden_pos) hfrac_le
  rw [Real.log_pow] at hlog_le
  have hdiv := div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2_pos)
  calc Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
      ≤ ((r : ℝ) * Real.log 3) / Real.log 2 := hdiv
    _ = (r : ℝ) * (Real.log 3 / Real.log 2) := by ring

private lemma L_le_uncond_2m_w16 {m K S g : ℕ}
    (hm : 1 ≤ m) (h2m_le_g : 2 * m ≤ g) (h3lt : 3 ^ K < 2 ^ S)
    (hr3 : 3 ≤ K / g)
    (hbern : g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K)) :
    Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2 ≤
      ((K / g : ℕ) : ℝ) * max (Real.log 3 / Real.log 2) (Real.log (2 * (m : ℝ)) / (3 * Real.log 2)) := by
  set r := K / g
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
    have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
    linarith
  have hbern_r : (g : ℝ) * (2 : ℝ) ^ S ≤ ((3 : ℝ) ^ r + (g : ℝ)) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by
    have hc : ((g * 2 ^ S : ℕ) : ℝ) ≤ (((3 ^ r + g) * (2 ^ S - 3 ^ K) : ℕ) : ℝ) := by exact_mod_cast hbern
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (le_of_lt h3lt)] at hc
    push_cast at hc; exact hc
  have hfrac_le : (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤ (3 : ℝ) ^ r / 2 + (m : ℝ) := by
    have h1 : (g : ℝ) ≤ ((3 : ℝ) ^ r + (g : ℝ)) * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by
      have : ((2 : ℝ) ^ S - (3 : ℝ) ^ K) = (2 : ℝ) ^ S * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by field_simp
      rw [this] at hbern_r
      have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
      nlinarith
    have h2m_r : 2 * (m : ℝ) ≤ (g : ℝ) := by exact_mod_cast h2m_le_g
    have h3r_nn : (0 : ℝ) ≤ (3 : ℝ) ^ r := by positivity
    rw [div_le_iff₀ hden_pos]
    have h3 : (m : ℝ) * ((3 : ℝ) ^ r + (g : ℝ)) ≤ (g : ℝ) * ((3 : ℝ) ^ r / 2 + (m : ℝ)) := by nlinarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  by_cases hcmp : 2 * (m : ℝ) ≤ (3 : ℝ) ^ r
  · have hle3 : (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤ (3 : ℝ) ^ r := by linarith
    have hlog := Real.log_le_log (div_pos (by exact_mod_cast hm) hden_pos) hle3
    rw [Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog2_pos)
    calc Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
        ≤ (r : ℝ) * (Real.log 3 / Real.log 2) := by linarith [show ((r : ℝ) * Real.log 3) / Real.log 2 = (r : ℝ) * (Real.log 3 / Real.log 2) by ring]
      _ ≤ (r : ℝ) * max (Real.log 3 / Real.log 2) (Real.log (2 * (m : ℝ)) / (3 * Real.log 2)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg r)
  · have hle2m : (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤ 2 * (m : ℝ) := by linarith
    have hlog := Real.log_le_log (div_pos (by exact_mod_cast hm) hden_pos) hle2m
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog2_pos)
    have h2m_ge1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hlog2m_nn : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg h2m_ge1
    have hr3_r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
    have hstep : Real.log (2 * (m : ℝ)) / Real.log 2 ≤ (r : ℝ) * (Real.log (2 * (m : ℝ)) / (3 * Real.log 2)) := by
      have heq : Real.log (2 * (m : ℝ)) / Real.log 2 = 3 * (Real.log (2 * (m : ℝ)) / (3 * Real.log 2)) := by field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_right hr3_r (div_nonneg hlog2m_nn (by positivity))
    calc Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
        ≤ Real.log (2 * (m : ℝ)) / Real.log 2 := hdiv
      _ ≤ (r : ℝ) * (Real.log (2 * (m : ℝ)) / (3 * Real.log 2)) := hstep
      _ ≤ (r : ℝ) * max (Real.log 3 / Real.log 2) (Real.log (2 * (m : ℝ)) / (3 * Real.log 2)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg r)

private lemma L_le_uncond_3m_w16 {m K S g : ℕ}
    (hm : 1 ≤ m) (h3m_le_2g : 3 * m ≤ 2 * g) (h3lt : 3 ^ K < 2 ^ S)
    (hr3 : 3 ≤ K / g)
    (hbern : g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K)) :
    Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2 ≤
      ((K / g : ℕ) : ℝ) * max (Real.log 3 / Real.log 2) (Real.log (3 * (m : ℝ)) / (3 * Real.log 2)) := by
  set r := K / g
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
    have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
    linarith
  have hbern_r : (g : ℝ) * (2 : ℝ) ^ S ≤ ((3 : ℝ) ^ r + (g : ℝ)) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by
    have hc : ((g * 2 ^ S : ℕ) : ℝ) ≤ (((3 ^ r + g) * (2 ^ S - 3 ^ K) : ℕ) : ℝ) := by exact_mod_cast hbern
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (le_of_lt h3lt)] at hc
    push_cast at hc; exact hc
  have hfrac_le : (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤ 2 * (3 : ℝ) ^ r / 3 + (m : ℝ) := by
    have h1 : (g : ℝ) ≤ ((3 : ℝ) ^ r + (g : ℝ)) * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by
      have : ((2 : ℝ) ^ S - (3 : ℝ) ^ K) = (2 : ℝ) ^ S * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by field_simp
      rw [this] at hbern_r
      have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
      nlinarith
    have h3m_r : 3 * (m : ℝ) ≤ 2 * (g : ℝ) := by exact_mod_cast h3m_le_2g
    have h3r_nn : (0 : ℝ) ≤ (3 : ℝ) ^ r := by positivity
    rw [div_le_iff₀ hden_pos]
    have h3 : (m : ℝ) * ((3 : ℝ) ^ r + (g : ℝ)) ≤ (g : ℝ) * (2 * (3 : ℝ) ^ r / 3 + (m : ℝ)) := by nlinarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  by_cases hcmp : 3 * (m : ℝ) ≤ (3 : ℝ) ^ r
  · have hle3 : (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤ (3 : ℝ) ^ r := by linarith
    have hlog := Real.log_le_log (div_pos (by exact_mod_cast hm) hden_pos) hle3
    rw [Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog2_pos)
    calc Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
        ≤ (r : ℝ) * (Real.log 3 / Real.log 2) := by linarith [show ((r : ℝ) * Real.log 3) / Real.log 2 = (r : ℝ) * (Real.log 3 / Real.log 2) by ring]
      _ ≤ (r : ℝ) * max (Real.log 3 / Real.log 2) (Real.log (3 * (m : ℝ)) / (3 * Real.log 2)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg r)
  · have hle3m : (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤ 3 * (m : ℝ) := by linarith
    have hlog := Real.log_le_log (div_pos (by exact_mod_cast hm) hden_pos) hle3m
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog2_pos)
    have h3m_ge1 : (1 : ℝ) ≤ 3 * (m : ℝ) := by
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hlog3m_nn : 0 ≤ Real.log (3 * (m : ℝ)) := Real.log_nonneg h3m_ge1
    have hr3_r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
    have hstep : Real.log (3 * (m : ℝ)) / Real.log 2 ≤ (r : ℝ) * (Real.log (3 * (m : ℝ)) / (3 * Real.log 2)) := by
      have heq : Real.log (3 * (m : ℝ)) / Real.log 2 = 3 * (Real.log (3 * (m : ℝ)) / (3 * Real.log 2)) := by field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_right hr3_r (div_nonneg hlog3m_nn (by positivity))
    calc Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
        ≤ Real.log (3 * (m : ℝ)) / Real.log 2 := hdiv
      _ ≤ (r : ℝ) * (Real.log (3 * (m : ℝ)) / (3 * Real.log 2)) := hstep
      _ ≤ (r : ℝ) * max (Real.log 3 / Real.log 2) (Real.log (3 * (m : ℝ)) / (3 * Real.log 2)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg r)

end MinPrefixArcMasterBound

/-! ### §2. Universal ALL-`m`, ALL-`p` Expanding-Block-Count `H(m, p)` Annihilation & `m ≤ 26` Sharp Upgrade -/

section UniversalAllMExpandingCountAndSharpTwentySix

private lemma geomSumW16_mono_x {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (p : ℕ) :
    geomSumW16 x p ≤ geomSumW16 y p := by
  unfold geomSumW16
  exact Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ hx hxy k)

private lemma expandingWeightW16_mono_p {x : ℝ} (hx : 1 ≤ x) {m p : ℕ} (hp : p < m) :
    expandingWeightW16 x m p ≤ expandingWeightW16 x m (p + 1) := by
  unfold expandingWeightW16
  rw [geomSumW16_succ]
  have hsub : ((m - p : ℕ) : ℝ) = ((m - (p + 1) : ℕ) : ℝ) + 1 := by
    have : m - p = (m - (p + 1)) + 1 := by omega
    rw [this]; push_cast; ring
  rw [hsub]
  have hxp_le : x ^ p ≤ x ^ (p + 1) := by
    rw [pow_succ]; have : 0 ≤ x ^ p := pow_nonneg (by linarith) p; nlinarith
  have hm_nn : (0 : ℝ) ≤ ((m - (p + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma expandingWeightW16_le_geomSum {x : ℝ} (hx : 1 ≤ x) {m p : ℕ} (hm : 1 ≤ m) (hp : p < m) :
    expandingWeightW16 x m p ≤ geomSumW16 x m := by
  have hle : expandingWeightW16 x m p ≤ expandingWeightW16 x m (m - 1) := by
    have hstep : ∀ d : ℕ, p + d ≤ m - 1 → expandingWeightW16 x m p ≤ expandingWeightW16 x m (p + d) := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
          intro hd
          exact le_trans (ih (by omega)) (expandingWeightW16_mono_p hx (by omega))
    simpa [Nat.add_sub_cancel' (by omega : p ≤ m - 1)] using hstep (m - 1 - p) (by omega)
  have htop : expandingWeightW16 x m (m - 1) = geomSumW16 x m := by
    unfold expandingWeightW16
    have hsub : m - (m - 1) = 1 := by omega
    rw [hsub, Nat.cast_one, one_mul, ← geomSumW16_succ, Nat.sub_add_cancel hm]
  linarith

private lemma expandingWeightW16_ge_m {x : ℝ} (hx : 1 ≤ x) {m p : ℕ} (hp : p ≤ m) :
    (m : ℝ) ≤ expandingWeightW16 x m p := by
  have hstep : ∀ k : ℕ, k ≤ p → (m : ℝ) ≤ expandingWeightW16 x m k := by
    intro k; induction k with
    | zero => intro _; simp [expandingWeightW16, geomSumW16]
    | succ k ih =>
        intro hk
        exact le_trans (ih (by omega)) (expandingWeightW16_mono_p hx (by omega))
  exact hstep p (le_refl p)

/-- Key algebraic check: for ALL `2 ≤ m ≤ 26`, `(27 - m) * (3 / 2) * antiOrderWeightW16 (3 / 2) m ≥ 27 * m`,
so ANY integer `g ≥ (log 3 / log 2) * antiOrderWeightW16 x m` (or `≥ x * G_m`) satisfies `27 * m + m * g ≤ 27 * g`! -/
private lemma antiOrder_twenty_seven_check_w16 {m : ℕ} (hm2 : 2 ≤ m) (hm26 : m ≤ 26) :
    (27 : ℝ) * (m : ℝ) ≤ ((27 - m : ℕ) : ℝ) * ((3 / 2 : ℝ) * antiOrderWeightW16 (3 / 2) m) := by
  have hF_closed : antiOrderWeightW16 (3 / 2) m = 2 * ((3 / 2 : ℝ) ^ (m - 1)) - 1 := by
    unfold antiOrderWeightW16
    have hgs := geomSumW16_mul_sub_one (3 / 2 : ℝ) (m - 1)
    linarith
  rw [hF_closed]
  by_cases hm12 : m ≤ 12
  · interval_cases m <;> norm_num
  · have hm13 : 13 ≤ m := by omega
    have h27m : (1 : ℝ) ≤ ((27 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 27 - m)
    have hind : ∀ k : ℕ, 13 ≤ k → (27 : ℝ) * (k : ℝ) ≤ (3 / 2 : ℝ) * (2 * ((3 / 2 : ℝ) ^ (k - 1)) - 1) := by
      intro k hk
      obtain ⟨t, rfl⟩ : ∃ t, k = 13 + t := ⟨k - 13, by omega⟩
      clear hk
      induction t with
      | zero => norm_num
      | succ t ih =>
          have hexp : 13 + (t + 1) - 1 = (13 + t - 1) + 1 := by omega
          rw [hexp, pow_succ]; push_cast at ih ⊢; linarith
    have hcore := hind m hm13
    have hpos : (0 : ℝ) ≤ (3 / 2 : ℝ) * (2 * ((3 / 2 : ℝ) ^ (m - 1)) - 1) := by linarith
    nlinarith

/-- For ALL `m ≥ 2` and `g : ℕ`, if `x * antiOrderWeightW16 x m ≤ g`, then `2 * m ≤ g`! -/
private lemma two_mul_m_le_g_of_antiOrder_w16 {m g : ℕ} (hm2 : 2 ≤ m)
    (hg : (Real.log 3 / Real.log 2) * antiOrderWeightW16 (Real.log 3 / Real.log 2) m ≤ (g : ℝ)) :
    2 * m ≤ g := by
  have hx_lo := log3_div_log2_bounds_w16.1
  have hF_mono : antiOrderWeightW16 (3 / 2) m ≤ antiOrderWeightW16 (Real.log 3 / Real.log 2) m := by
    unfold antiOrderWeightW16
    linarith [geomSumW16_mono_x (by norm_num : (0 : ℝ) ≤ 3 / 2) (le_of_lt hx_lo) (m - 1)]
  have hF_pos : (0 : ℝ) < antiOrderWeightW16 (3 / 2) m := by
    unfold antiOrderWeightW16 geomSumW16
    have : 0 ≤ ∑ k ∈ Finset.range (m - 1), (3 / 2 : ℝ) ^ k :=
      Finset.sum_nonneg (fun k _ => by positivity)
    linarith
  have hg_gt : (3 / 2 : ℝ) * antiOrderWeightW16 (3 / 2) m < (g : ℝ) := by nlinarith
  have hF_closed : antiOrderWeightW16 (3 / 2) m = 2 * ((3 / 2 : ℝ) ^ (m - 1)) - 1 := by
    unfold antiOrderWeightW16
    have hgs := geomSumW16_mul_sub_one (3 / 2 : ℝ) (m - 1)
    linarith
  rw [hF_closed] at hg_gt
  by_cases hm3 : m ≤ 3
  · interval_cases m
    · norm_num at hg_gt; omega
    · have : (5 : ℝ) < (g : ℝ) := by norm_num at hg_gt; linarith
      have : 5 < g := by exact_mod_cast this
      omega
  · have hm4 : 4 ≤ m := by omega
    have hind : ∀ k : ℕ, 4 ≤ k → 2 * (k : ℝ) ≤ (3 / 2 : ℝ) * (2 * ((3 / 2 : ℝ) ^ (k - 1)) - 1) := by
      intro k hk
      obtain ⟨t, rfl⟩ : ∃ t, k = 4 + t := ⟨k - 4, by omega⟩
      clear hk
      induction t with
      | zero => norm_num
      | succ t ih =>
          have hexp : 4 + (t + 1) - 1 = (4 + t - 1) + 1 := by omega
          rw [hexp, pow_succ]; push_cast at ih ⊢; linarith
    have h2m_lt : (2 * (m : ℝ)) < (g : ℝ) := lt_of_le_of_lt (hind m hm4) hg_gt
    have : 2 * m < g := by exact_mod_cast h2m_lt
    omega

/-- **THEOREM 2 (UNIVERSAL ALL-`m`, ALL-`p` EXPANDING-BLOCK-COUNT `H(m, p)` CYCLOTOMIC ANNIHILATION
& `m ≤ 26` ZERO-EXCEPTION GENERAL UPGRADE)**:
For **EVERY `m ≥ 1`**, **EVERY** nontrivial positive integer `3x + 1` `m`-circuit `c`
(`p := expandingCountW16 c`, `x := log 3 / log 2`, `H := expandingWeightW16 x m p = G_p + (m - p) x^p`),
and **EVERY** common divisor `g ∣ gcd(S, K)`:
1. **`p < m`** (strictly fewer than `m` expanding blocks);
2. **Sharp ALL-`(m, p)` kill whenever `27 * m + m * g ≤ 27 * g`**: **`(g : ℝ) < x * H(m, p)`**;
3. **Unconditional ALL-`(m, p)` kill**: **`(g : ℝ) < max x (log (3 * m) / (3 * log 2)) * H(m, p)`**;
4. **Sharp General `m`-Circuit Upgrade (`m ≤ 13 → m ≤ 26`!)**: for ALL `1 ≤ m ≤ 26`,
   **`(g : ℝ) < x * G_m(x)`** (ZERO exceptions, ZERO `+ 3/5` penalty!), AND for ALL `m ≥ 2`,
   **`(g : ℝ) < max x (log (2 * m) / (3 * log 2)) * G_m(x)`**! -/
theorem universal_all_m_expanding_count_and_sharp_twenty_six_cyclotomic_annihilation {m : ℕ}
    (c : W16GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW16 c)
    {g : ℕ} (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    let x : ℝ := Real.log 3 / Real.log 2
    let p : ℕ := expandingCountW16 c
    let H : ℝ := expandingWeightW16 x m p
    p < m ∧
    (27 * m + m * g ≤ 27 * g → (g : ℝ) < x * H) ∧
    (g : ℝ) < max x (Real.log (3 * (m : ℝ)) / (3 * Real.log 2)) * H ∧
    (m ≤ 26 → (g : ℝ) < x * geomSumW16 x m) ∧
    (2 ≤ m → (g : ℝ) < max x (Real.log (2 * (m : ℝ)) / (3 * Real.log 2)) * geomSumW16 x m) := by
  intro x p H
  set K := ∑ j : Fin m, c.a j
  set S := ∑ j : Fin m, (c.a j + c.d j)
  have hm := c.hm
  have hm0 : 0 < m := by omega
  obtain ⟨_, h3lt, _, hdiv⟩ := universal_all_m_nontrivial_S_lt_two_K_r_ge_three_and_bernoulli c hnt
  obtain ⟨hr3, hbern⟩ := hdiv hgS hgK
  set r := K / g
  have hK_eq : K = g * r := (Nat.mul_div_cancel' hgK).symm
  have hK_pos : 1 ≤ K :=
    le_trans (c.ha_pos ⟨0, hm0⟩) (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have hg1 : 1 ≤ g := by
    by_contra h; push Not at h
    have : g = 0 := by omega
    rw [this, zero_mul] at hK_eq; omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hx_lo := log3_div_log2_bounds_w16.1
  obtain ⟨hp_lt, hK_lt⟩ := universal_K_lt_expandingWeight_mul_L_w16 c hnt
  have hH_pos : (0 : ℝ) < H := by
    have hge := expandingWeightW16_ge_m (by linarith : (1 : ℝ) ≤ x) (le_of_lt hp_lt)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    linarith
  have hH_le_Gm : H ≤ geomSumW16 x m := expandingWeightW16_le_geomSum (by linarith : (1 : ℝ) ≤ x) hm hp_lt
  have hK_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hK_eq
  have hsharp : 27 * m + m * g ≤ 27 * g → (g : ℝ) < x * H := by
    intro h27
    have hL := L_le_sharp_w16 hm hg1 h3lt hr3 hbern h27
    have hmul : (g : ℝ) * (r : ℝ) < H * ((r : ℝ) * x) :=
      lt_of_lt_of_le (by rw [← hK_r]; exact hK_lt) (mul_le_mul_of_nonneg_left hL (le_of_lt hH_pos))
    nlinarith
  refine ⟨hp_lt, hsharp, ?_, ?_, ?_⟩
  -- Unconditional ALL-`(m, p)` with `log(3m) / (3 log 2)`:
  · by_contra hge; push Not at hge
    have hH_ge_m : (m : ℝ) ≤ H := expandingWeightW16_ge_m (by linarith : (1 : ℝ) ≤ x) (le_of_lt hp_lt)
    have hx_le_max : x ≤ max x (Real.log (3 * (m : ℝ)) / (3 * Real.log 2)) := le_max_left _ _
    have h3m_le_2g : 3 * m ≤ 2 * g := by
      have : (3 / 2 : ℝ) * (m : ℝ) ≤ (g : ℝ) := by
        calc (3 / 2 : ℝ) * (m : ℝ) ≤ x * (m : ℝ) := by nlinarith
          _ ≤ max x (Real.log (3 * (m : ℝ)) / (3 * Real.log 2)) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right hx_le_max (Nat.cast_nonneg m)
          _ ≤ max x (Real.log (3 * (m : ℝ)) / (3 * Real.log 2)) * H :=
              mul_le_mul_of_nonneg_left hH_ge_m (by linarith)
          _ ≤ (g : ℝ) := hge
      have hcast : (3 * m : ℝ) ≤ (2 * g : ℝ) := by linarith
      exact_mod_cast hcast
    have hL := L_le_uncond_3m_w16 hm h3m_le_2g h3lt hr3 hbern
    have hmul : (g : ℝ) * (r : ℝ) < H * ((r : ℝ) * max x (Real.log (3 * (m : ℝ)) / (3 * Real.log 2))) :=
      lt_of_lt_of_le (by rw [← hK_r]; exact hK_lt) (mul_le_mul_of_nonneg_left hL (le_of_lt hH_pos))
    nlinarith
  -- Sharp `m ≤ 26 → g < x * G_m(x)`!
  · intro hm26
    by_contra hge; push Not at hge
    have h27 : 27 * m + m * g ≤ 27 * g := by
      by_cases hm1 : m = 1
      · subst hm1
        have hG1 : geomSumW16 x 1 = 1 := by simp [geomSumW16]
        rw [hG1, mul_one] at hge
        have : (1 : ℝ) < (g : ℝ) := by linarith
        have : 1 < g := by exact_mod_cast this
        omega
      · have hm2 : 2 ≤ m := by omega
        have hF_le_G : antiOrderWeightW16 (3 / 2) m ≤ geomSumW16 x m := by
          have h1 : antiOrderWeightW16 (3 / 2) m ≤ geomSumW16 (3 / 2) m := by
            unfold antiOrderWeightW16
            rw [show m = (m - 1) + 1 by omega, geomSumW16_succ, Nat.add_sub_cancel]
            have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
            linarith
          exact le_trans h1 (geomSumW16_mono_x (by norm_num : (0 : ℝ) ≤ 3 / 2) (le_of_lt hx_lo) m)
        have hcheck := antiOrder_twenty_seven_check_w16 hm2 hm26
        have hF_nn : (0 : ℝ) ≤ antiOrderWeightW16 (3 / 2) m := by
          unfold antiOrderWeightW16 geomSumW16
          have : 0 ≤ ∑ k ∈ Finset.range (m - 1), (3 / 2 : ℝ) ^ k := Finset.sum_nonneg (fun k _ => by positivity)
          linarith
        have hg_ge : (3 / 2 : ℝ) * antiOrderWeightW16 (3 / 2) m ≤ (g : ℝ) := by nlinarith
        have h27_r : (27 : ℝ) * (m : ℝ) ≤ ((27 - m : ℕ) : ℝ) * (g : ℝ) := by
          have h27m_nn : (0 : ℝ) ≤ ((27 - m : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
        have h27_nat : 27 * m ≤ (27 - m) * g := by exact_mod_cast h27_r
        have : (27 - m) * g + m * g = 27 * g := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
        omega
    have hlt := hsharp h27
    have : x * H ≤ x * geomSumW16 x m := mul_le_mul_of_nonneg_left hH_le_Gm (by linarith)
    linarith
  -- Unconditional `m ≥ 2 → g < max x (log (2m) / (3 log 2)) * G_m(x)`!
  · intro hm2
    by_contra hge; push Not at hge
    have hF_le_G : antiOrderWeightW16 x m ≤ geomSumW16 x m := by
      unfold antiOrderWeightW16
      rw [show m = (m - 1) + 1 by omega, geomSumW16_succ, Nat.add_sub_cancel]
      have : (1 : ℝ) ≤ x ^ (m - 1) := one_le_pow₀ (by linarith)
      linarith
    have hx_le_max : x ≤ max x (Real.log (2 * (m : ℝ)) / (3 * Real.log 2)) := le_max_left _ _
    have hG_pos : (0 : ℝ) < geomSumW16 x m := lt_of_lt_of_le hH_pos hH_le_Gm
    have hg_ao : x * antiOrderWeightW16 x m ≤ (g : ℝ) := by
      calc x * antiOrderWeightW16 x m ≤ x * geomSumW16 x m := mul_le_mul_of_nonneg_left hF_le_G (by linarith)
        _ ≤ max x (Real.log (2 * (m : ℝ)) / (3 * Real.log 2)) * geomSumW16 x m :=
            mul_le_mul_of_nonneg_right hx_le_max (le_of_lt hG_pos)
        _ ≤ (g : ℝ) := hge
    have h2m_le_g : 2 * m ≤ g := two_mul_m_le_g_of_antiOrder_w16 hm2 hg_ao
    have hL := L_le_uncond_2m_w16 hm h2m_le_g h3lt hr3 hbern
    have hmul : (g : ℝ) * (r : ℝ) < H * ((r : ℝ) * max x (Real.log (2 * (m : ℝ)) / (3 * Real.log 2))) :=
      lt_of_lt_of_le (by rw [← hK_r]; exact hK_lt) (mul_le_mul_of_nonneg_left hL (le_of_lt hH_pos))
    have hH_mul : H * ((r : ℝ) * max x (Real.log (2 * (m : ℝ)) / (3 * Real.log 2))) ≤
        geomSumW16 x m * ((r : ℝ) * max x (Real.log (2 * (m : ℝ)) / (3 * Real.log 2))) :=
      mul_le_mul_of_nonneg_right hH_le_Gm (mul_nonneg (le_of_lt hr_pos) (by linarith))
    nlinarith

/-- Helper: numeric ceiling for `p ≤ 1` (`m = 2..10`) and `p ≤ 2` (`m = 3..10`) via `x < 485 / 306`! -/
private lemma expanding_ceiling_step_w16 {m p g G : ℕ}
    (c : W16GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW16 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hp_le : expandingCountW16 c ≤ p) (hpm : p < m)
    (h27 : 27 * m + m * G ≤ 27 * G)
    (hbound : (485 : ℝ) / 306 * expandingWeightW16 (485 / 306) m p ≤ (G : ℝ)) :
    g < G := by
  by_contra hge; push Not at hge
  have h27g : 27 * m + m * g ≤ 27 * g := by
    have : m * (g - G) ≤ 27 * (g - G) := by
      have hm_le27 : m ≤ 27 := by nlinarith
      exact Nat.mul_le_mul_right _ hm_le27
    zify [hge] at this h27 ⊢; linarith
  have hthm := (universal_all_m_expanding_count_and_sharp_twenty_six_cyclotomic_annihilation c hnt hgS hgK).2.1 h27g
  set x := Real.log 3 / Real.log 2
  have hx_lo := log3_div_log2_bounds_w16.1
  have hx_hi := log3_div_log2_bounds_w16.2
  -- Monotonicity in `p` (`expandingCountW16 c ≤ p`) and in `x` (`x < 485 / 306`):
  have hH_le_p : expandingWeightW16 x m (expandingCountW16 c) ≤ expandingWeightW16 x m p := by
    have hstep : ∀ d : ℕ, expandingCountW16 c + d ≤ p →
        expandingWeightW16 x m (expandingCountW16 c) ≤ expandingWeightW16 x m (expandingCountW16 c + d) := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
          intro hd
          exact le_trans (ih (by omega)) (expandingWeightW16_mono_p (by linarith : 1 ≤ x) (by omega))
    simpa [Nat.add_sub_cancel' hp_le] using hstep (p - expandingCountW16 c) (by omega)
  have hH_le_x : expandingWeightW16 x m p ≤ expandingWeightW16 (485 / 306) m p := by
    unfold expandingWeightW16
    have h1 := geomSumW16_mono_x (by linarith : 0 ≤ x) (le_of_lt hx_hi) p
    have h2 : x ^ p ≤ (485 / 306 : ℝ) ^ p := pow_le_pow_left₀ (by linarith) (le_of_lt hx_hi) p
    have hmn : (0 : ℝ) ≤ ((m - p : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hH_nn : 0 ≤ expandingWeightW16 (485 / 306) m p := by
    unfold expandingWeightW16 geomSumW16
    have : 0 ≤ ∑ k ∈ Finset.range p, (485 / 306 : ℝ) ^ k := Finset.sum_nonneg (fun k _ => by positivity)
    have : (0 : ℝ) ≤ ((m - p : ℕ) : ℝ) * (485 / 306 : ℝ) ^ p := by positivity
    linarith
  have hg_r : (G : ℝ) ≤ (g : ℝ) := by exact_mod_cast hge
  have hprod : x * expandingWeightW16 x m (expandingCountW16 c) ≤ (485 / 306 : ℝ) * expandingWeightW16 (485 / 306) m p := by
    nlinarith
  linarith

/-- Pure-`ℕ` threshold check: for `1 ≤ k ≤ 10`, `3 ^ k ≤ 2 ^ g ⇒ 27 * k + k * g ≤ 27 * g`! -/
private lemma twenty_seven_of_three_pow_le_two_pow_w16 {k g : ℕ}
    (hk1 : 1 ≤ k) (hk10 : k ≤ 10) (hpow : 3 ^ k ≤ 2 ^ g) :
    27 * k + k * g ≤ 27 * g := by
  have hge_of : ∀ b : ℕ, 2 ^ b < 3 ^ k → b + 1 ≤ g := by
    intro b hb
    by_contra h; push Not at h
    have hle : 2 ^ g ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k
  · have := hge_of 1 (by decide); omega
  · have := hge_of 3 (by decide); omega
  · have := hge_of 4 (by decide); omega
  · have := hge_of 6 (by decide); omega
  · have := hge_of 7 (by decide); omega
  · have := hge_of 9 (by decide); omega
  · have := hge_of 11 (by decide); omega
  · have := hge_of 12 (by decide); omega
  · have := hge_of 14 (by decide); omega
  · have := hge_of 15 (by decide); omega

/-- **THEOREM 3 (EXACT PURE-`ℕ` SMALL-`p` EXPANDING-BLOCK CEILINGS FOR `p = 0`, `p ≤ 1`, & `p ≤ 2`)**:
For EVERY nontrivial `m`-circuit `c` and EVERY `g ∣ gcd(S, K)`:
1. **`p = 0` (All-Contracting, `1 ≤ m ≤ 10`)**: **`2 ^ g < 3 ^ m`** (pure exponential linear ceiling!);
2. **`p ≤ 1` (At Most ONE Expanding Block, ANY order!)**:
   `m = 2 ⇒ g ≤ 4`, **`m = 3 ⇒ g ≤ 6`**, **`m = 4 ⇒ g ≤ 9`**, **`m = 5 ⇒ g ≤ 11`**,
   **`m = 6 ⇒ g ≤ 14`**, **`m = 7 ⇒ g ≤ 16`**, **`m = 8 ⇒ g ≤ 19`**, **`m = 9 ⇒ g ≤ 21`**, **`m = 10 ⇒ g ≤ 24`**;
3. **`p ≤ 2` (At Most TWO Expanding Blocks, ANY order!)**:
   `m = 3 ⇒ g ≤ 8`, **`m = 4 ⇒ g ≤ 12`**, **`m = 5 ⇒ g ≤ 16`**, **`m = 6 ⇒ g ≤ 20`**,
   **`m = 7 ⇒ g ≤ 24`**, **`m = 8 ⇒ g ≤ 27`**, **`m = 9 ⇒ g ≤ 31`**, **`m = 10 ⇒ g ≤ 35`**! -/
theorem universal_all_m_small_expanding_count_exact_ceilings :
    -- (1) `p = 0` (All-Contracting): `1 ≤ m ≤ 10 ⇒ 2 ^ g < 3 ^ m`!
    (∀ {m : ℕ} (c : W16GeneralMCircuitPos m), IsNontrivialMCircuitW16 c →
      m ≤ 10 → expandingCountW16 c = 0 →
      ∀ {g : ℕ}, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j → 2 ^ g < 3 ^ m) ∧
    -- (2) `p ≤ 1` (Single-Expanding-Block, ANY order!, `m = 2..10`):
    (∀ {m : ℕ} (c : W16GeneralMCircuitPos m), IsNontrivialMCircuitW16 c →
      expandingCountW16 c ≤ 1 →
      ∀ {g : ℕ}, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j →
      (m = 2 → g ≤ 4) ∧ (m = 3 → g ≤ 6) ∧ (m = 4 → g ≤ 9) ∧ (m = 5 → g ≤ 11) ∧
      (m = 6 → g ≤ 14) ∧ (m = 7 → g ≤ 16) ∧ (m = 8 → g ≤ 19) ∧ (m = 9 → g ≤ 21) ∧ (m = 10 → g ≤ 24)) ∧
    -- (3) `p ≤ 2` (`≤ 2` Expanding Blocks, ANY order!, `m = 3..10`):
    (∀ {m : ℕ} (c : W16GeneralMCircuitPos m), IsNontrivialMCircuitW16 c →
      expandingCountW16 c ≤ 2 →
      ∀ {g : ℕ}, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j →
      (m = 3 → g ≤ 8) ∧ (m = 4 → g ≤ 12) ∧ (m = 5 → g ≤ 16) ∧ (m = 6 → g ≤ 20) ∧
      (m = 7 → g ≤ 24) ∧ (m = 8 → g ≤ 27) ∧ (m = 9 → g ≤ 31) ∧ (m = 10 → g ≤ 35)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m c hnt hm10 hp0 g hgS hgK
    by_contra hge; push Not at hge
    have h27 : 27 * m + m * g ≤ 27 * g := twenty_seven_of_three_pow_le_two_pow_w16 c.hm hm10 hge
    have hlt := (universal_all_m_expanding_count_and_sharp_twenty_six_cyclotomic_annihilation c hnt hgS hgK).2.1 h27
    rw [hp0] at hlt
    simp only [expandingWeightW16, geomSumW16, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, pow_zero, mul_one] at hlt
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_le : Real.log ((3 : ℝ) ^ m) ≤ Real.log ((2 : ℝ) ^ g) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hge)
    rw [Real.log_pow, Real.log_pow] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2_pos)
    have hL : ((m : ℝ) * Real.log 3) / Real.log 2 = (Real.log 3 / Real.log 2) * (m : ℝ) := by ring
    have hR : ((g : ℝ) * Real.log 2) / Real.log 2 = (g : ℝ) := by field_simp
    rw [hL, hR] at hdiv; linarith
  · intro m c hnt hp1 g hgS hgK
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 1) (G := 5) c hnt hgS hgK hp1 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 1) (G := 7) c hnt hgS hgK hp1 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 1) (G := 10) c hnt hgS hgK hp1 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 1) (G := 12) c hnt hgS hgK hp1 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 1) (G := 15) c hnt hgS hgK hp1 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 1) (G := 17) c hnt hgS hgK hp1 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 1) (G := 20) c hnt hgS hgK hp1 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 1) (G := 22) c hnt hgS hgK hp1 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 1) (G := 25) c hnt hgS hgK hp1 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16]); omega
  · intro m c hnt hp2 g hgS hgK
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 2) (G := 9) c hnt hgS hgK hp2 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16, Finset.sum_range_succ]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 2) (G := 13) c hnt hgS hgK hp2 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16, Finset.sum_range_succ]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 2) (G := 17) c hnt hgS hgK hp2 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16, Finset.sum_range_succ]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 2) (G := 21) c hnt hgS hgK hp2 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16, Finset.sum_range_succ]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 2) (G := 25) c hnt hgS hgK hp2 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16, Finset.sum_range_succ]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 2) (G := 28) c hnt hgS hgK hp2 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16, Finset.sum_range_succ]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 2) (G := 32) c hnt hgS hgK hp2 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16, Finset.sum_range_succ]); omega
    · rintro rfl; have := expanding_ceiling_step_w16 (p := 2) (G := 36) c hnt hgS hgK hp2 (by decide) (by decide) (by norm_num [expandingWeightW16, geomSumW16, Finset.sum_range_succ]); omega

end UniversalAllMExpandingCountAndSharpTwentySix

/-! ### §3. `7`-Line Universal ALL-`m` Single-Valley / Anti-Order Cyclotomic Annihilation (`[JW2A]` + `[JX2A]`) -/

section UniversalAllMAntiOrderCyclotomic

/-- Single-Valley Ascending-Head property (strictly weaker than Anti-Order `a_0 ≤ ... ≤ a_{m-1} ∧ d_0 ≥ ... ≥ d_{m-1}`!):
there exists a cut `jstar` (`1 ≤ jstar ≤ m`) such that all blocks `< jstar` are contracting (`3^{a_j} < 2^{a_j + d_j}`),
all blocks `≥ jstar` are expanding (`2^{a_j + d_j} ≤ 3^{a_j}`), AND (when `jstar < m`) `∀ j < jstar, a_j ≤ a_{jstar}`! -/
def IsSingleValleyAscendingHeadW16 {m : ℕ} (c : W16GeneralMCircuitPos m) : Prop :=
  ∃ jstar : ℕ, 1 ≤ jstar ∧ jstar ≤ m ∧
    (∀ j : Fin m, j.1 < jstar → 3 ^ c.a j < 2 ^ (c.a j + c.d j)) ∧
    (∀ j : Fin m, jstar ≤ j.1 → 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) ∧
    (∀ (hj : jstar < m) (j : Fin m), j.1 < jstar → c.a j ≤ c.a ⟨jstar, hj⟩)

/-- Every Anti-Order `m`-circuit (`a_0 ≤ ... ≤ a_{m-1}` and `d_0 ≥ ... ≥ d_{m-1}`) automatically satisfies
`IsSingleValleyAscendingHeadW16`! -/
private lemma antiOrder_implies_singleValley_w16 {m : ℕ} (c : W16GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW16 c)
    (ha_inc : ∀ i j : Fin m, i.1 ≤ j.1 → c.a i ≤ c.a j)
    (hd_dec : ∀ i j : Fin m, i.1 ≤ j.1 → c.d j ≤ c.d i) :
    IsSingleValleyAscendingHeadW16 c := by
  have hm0 : 0 < m := by have := c.hm; omega
  -- Ratio monotonicity: `i ≤ j` and `i` expanding ⇒ `j` expanding!
  have hR_mono : ∀ i j : Fin m, i.1 ≤ j.1 → 2 ^ (c.a i + c.d i) ≤ 3 ^ c.a i → 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j := by
    intro i j hij hexp
    have hai : c.a i ≤ c.a j := ha_inc i j hij
    have hdj : c.d j ≤ c.d i := hd_dec i j hij
    have h1 : 2 ^ (c.a j + c.d j) ≤ 2 ^ (c.a i + c.d i) * 2 ^ (c.a j - c.a i) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (c.a j - c.a i) ≤ 3 ^ (c.a j - c.a i) := Nat.pow_le_pow_left (by decide) _
    calc 2 ^ (c.a j + c.d j)
        ≤ 2 ^ (c.a i + c.d i) * 2 ^ (c.a j - c.a i) := h1
      _ ≤ 3 ^ c.a i * 3 ^ (c.a j - c.a i) := Nat.mul_le_mul hexp h2
      _ = 3 ^ c.a j := by rw [← pow_add, Nat.add_sub_cancel' hai]
  -- Block `0` MUST be contracting (otherwise all blocks expanding, contradicting `3^K < 2^S`)!
  have h0_contr : 3 ^ c.a ⟨0, hm0⟩ < 2 ^ (c.a ⟨0, hm0⟩ + c.d ⟨0, hm0⟩) := by
    by_contra hge; push Not at hge
    have hall : ∀ j : Fin m, 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j :=
      fun j => hR_mono ⟨0, hm0⟩ j (Nat.zero_le j.1) hge
    have hprod : (∏ j : Fin m, 2 ^ (c.a j + c.d j)) ≤ ∏ j : Fin m, 3 ^ c.a j :=
      Finset.prod_le_prod (fun j _ => hall j)
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod
    have h3lt := (universal_all_m_nontrivial_S_lt_two_K_r_ge_three_and_bernoulli c hnt).2.1
    omega
  by_cases hE_empty : (expandingSetW16 c).Nonempty
  · obtain ⟨jmin, hjmin_mem, hjmin_le⟩ := Finset.exists_min_image (expandingSetW16 c) (fun j : Fin m => j.1) hE_empty
    have hjmin_exp : 2 ^ (c.a jmin + c.d jmin) ≤ 3 ^ c.a jmin := (Finset.mem_filter.mp hjmin_mem).2
    have hjmin_pos : 1 ≤ jmin.1 := by
      by_contra h; push Not at h
      have : jmin = ⟨0, hm0⟩ := Fin.ext (by dsimp only; omega)
      rw [this] at hjmin_exp; omega
    refine ⟨jmin.1, hjmin_pos, le_of_lt jmin.2, ?_, ?_, ?_⟩
    · intro j hj
      by_contra hge; push Not at hge
      have : j ∈ expandingSetW16 c := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩
      have := hjmin_le j this; omega
    · intro j hj; exact hR_mono jmin j hj hjmin_exp
    · intro _ j hj; exact ha_inc j ⟨jmin.1, jmin.2⟩ (le_of_lt hj)
  · rw [Finset.not_nonempty_iff_eq_empty] at hE_empty
    refine ⟨m, c.hm, le_refl m, ?_, ?_, ?_⟩
    · intro j _
      by_contra hge; push Not at hge
      have : j ∈ expandingSetW16 c := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩
      rw [hE_empty] at this; exact Finset.notMem_empty j this
    · intro j hj; have := j.2; omega
    · intro hm_lt; omega

/-- Core `7`-line bound: for EVERY nontrivial Single-Valley Ascending-Head `m`-circuit (`m ≥ 2`),
`K < antiOrderWeightW16 x m * L`! -/
private lemma singleValley_K_lt_antiOrderWeight_mul_L_w16 {m : ℕ} (hm2 : 2 ≤ m)
    (c : W16GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW16 c)
    (hsv : IsSingleValleyAscendingHeadW16 c) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    (K : ℝ) < antiOrderWeightW16 x m * L := by
  intro K S x L
  have hm0 : 0 < m := by omega
  have hx_lo := log3_div_log2_bounds_w16.1
  have hL_pos : 0 < L := by
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h3lt := (universal_all_m_nontrivial_S_lt_two_K_r_ge_three_and_bernoulli c hnt).2.1
    have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
      have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
      linarith
    have hden_lt1 : 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by
      have : (0 : ℝ) < (3 : ℝ) ^ K / (2 : ℝ) ^ S := by positivity
      linarith
    have hgt1 : (1 : ℝ) < (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by
      rw [one_lt_div hden_pos]
      have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    exact div_pos (Real.log_pos hgt1) hlog2_pos
  obtain ⟨jstar, hj1, hjm, hcontr, hexp, ha_head⟩ := hsv
  by_cases hj_eq_m : jstar = m
  · -- All blocks contracting (`p = 0`): `K < m * L ≤ F_m * L`!
    have hp0 : expandingCountW16 c = 0 := by
      unfold expandingCountW16
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have h1 : 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j := (Finset.mem_filter.mp hj).2
      have h2 := hcontr j (by rw [hj_eq_m]; exact j.2)
      omega
    have hK_lt := (universal_K_lt_expandingWeight_mul_L_w16 c hnt).2
    rw [hp0] at hK_lt
    simp only [expandingWeightW16, geomSumW16, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, pow_zero, mul_one] at hK_lt
    have hm_le_F : (m : ℝ) ≤ antiOrderWeightW16 x m := by
      unfold antiOrderWeightW16 geomSumW16
      have h1 : ((m - 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range (m - 1), x ^ k := by
        calc ((m - 1 : ℕ) : ℝ) = ∑ _k ∈ Finset.range (m - 1), (1 : ℝ) := by simp
          _ ≤ ∑ k ∈ Finset.range (m - 1), x ^ k :=
              Finset.sum_le_sum (fun k _ => one_le_pow₀ (by linarith))
      have hm_eq : (m : ℝ) = 1 + ((m - 1 : ℕ) : ℝ) := by
        have hmn : m = 1 + (m - 1) := by omega
        exact_mod_cast hmn
      linarith
    calc (K : ℝ) < (m : ℝ) * L := hK_lt
      _ ≤ antiOrderWeightW16 x m * L := mul_le_mul_of_nonneg_right hm_le_F (le_of_lt hL_pos)
  · -- `1 ≤ jstar < m`: rotate by `jstar`! First `p := m - jstar` blocks are expanding, last `jstar` are contracting!
    have hj_lt : jstar < m := by omega
    set p := m - jstar
    set c' := rotateMCircuitW16 c jstar
    have hnt' := rotateMCircuitW16_nontrivial c hnt jstar
    have hsums := rotateMCircuitW16_sums c jstar
    -- Prove suffix property `∀ s ≤ m, P(c', m) ≤ P(c', s)` directly (no min-search needed!):
    have hR_ge1 : ∀ i : Fin m, i.1 < p → 1 ≤ blockRatioW16 c' i := by
      intro i hi
      unfold blockRatioW16; rw [one_le_div (by positivity)]
      dsimp only [c', rotateMCircuitW16]
      have hmod : (i.1 + jstar) % m = i.1 + jstar := Nat.mod_eq_of_lt (by omega)
      have hge := hexp ⟨(i.1 + jstar) % m, Nat.mod_lt _ hm0⟩ (by dsimp only; rw [hmod]; omega)
      exact_mod_cast hge
    have hR_le1 : ∀ i : Fin m, p ≤ i.1 → blockRatioW16 c' i ≤ 1 := by
      intro i hi
      unfold blockRatioW16; rw [div_le_one (by positivity)]
      dsimp only [c', rotateMCircuitW16]
      have hi_lt := i.2
      have hmod : (i.1 + jstar) % m = i.1 + jstar - m := by
        calc (i.1 + jstar) % m = ((i.1 + jstar - m) + m) % m := by congr 1; omega
          _ = (i.1 + jstar - m) % m := Nat.add_mod_right _ _
          _ = i.1 + jstar - m := Nat.mod_eq_of_lt (by omega)
      have hlt := hcontr ⟨(i.1 + jstar) % m, Nat.mod_lt _ hm0⟩ (by dsimp only; rw [hmod]; omega)
      exact_mod_cast le_of_lt hlt
    have hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW16 c' m ≤ prefixRatioW16 c' s := by
      intro s hs
      by_cases hsp : s ≤ p
      · -- `P(c', s) ≥ 1 > P(c', m)`!
        have h1le : 1 ≤ prefixRatioW16 c' s := by
          rw [prefixRatioW16_eq_prod c' hs]
          exact one_le_prod_real_w16 _ _ (fun i hi => hR_ge1 i (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega))
        have hPm_lt := prefixRatioW16_full_lt_one c' hnt'
        linarith
      · -- `p < s ≤ m`: `P(c', m) / P(c', s) = ∏_{s ≤ i < m} R'_i ≤ 1`!
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => i.1 < s))
            (Finset.univ.filter (fun i : Fin m => s ≤ i.1)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        have hunion : Finset.univ.filter (fun i : Fin m => i.1 < m) =
            Finset.univ.filter (fun i : Fin m => i.1 < s) ∪ Finset.univ.filter (fun i : Fin m => s ≤ i.1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, i.2, true_iff]
          exact lt_or_ge i.1 s
        rw [prefixRatioW16_eq_prod c' (le_refl m), prefixRatioW16_eq_prod c' hs,
            hunion, Finset.prod_union hdisj]
        have htail_le1 : (∏ i ∈ Finset.univ.filter (fun i : Fin m => s ≤ i.1), blockRatioW16 c' i) ≤ 1 :=
          prod_le_one_real_w16 _ _ (fun i _ => le_of_lt (blockRatioW16_pos c' i))
            (fun i hi => hR_le1 i (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega))
        have hpos_s : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < s), blockRatioW16 c' i :=
          Finset.prod_pos (fun i _ => blockRatioW16_pos c' i)
        nlinarith
    -- Expanding set of `c'` is EXACTLY `{i : Fin m | i.1 < p}`!
    have hE_eq : expandingSetW16 c' = Finset.univ.filter (fun i : Fin m => i.1 < p) := by
      ext i; simp only [expandingSetW16, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hexp_i
        by_contra hge; push Not at hge
        dsimp only [c', rotateMCircuitW16] at hexp_i
        have hi_lt := i.2
        have hmod : (i.1 + jstar) % m = i.1 + jstar - m := by
          calc (i.1 + jstar) % m = ((i.1 + jstar - m) + m) % m := by congr 1; omega
            _ = (i.1 + jstar - m) % m := Nat.add_mod_right _ _
            _ = i.1 + jstar - m := Nat.mod_eq_of_lt (by omega)
        have hlt := hcontr ⟨(i.1 + jstar) % m, Nat.mod_lt _ hm0⟩ (by dsimp only; rw [hmod]; omega)
        omega
      · intro hi
        dsimp only [c', rotateMCircuitW16]
        have hmod : (i.1 + jstar) % m = i.1 + jstar := Nat.mod_eq_of_lt (by omega)
        exact hexp ⟨(i.1 + jstar) % m, Nat.mod_lt _ hm0⟩ (by dsimp only; rw [hmod]; omega)
    -- (A) `c'.a 0 < L` (at `k = 0`, `E_lt 0 = ∅`), and `c'.a 0 = c.a jstar`!
    have ha0_lt : (c'.a ⟨0, hm0⟩ : ℝ) < L := by
      have hbk := universal_master_block_log_bound_w16 c' hnt' hsuf ⟨0, hm0⟩
      dsimp only at hbk
      rw [hsums.1, hsums.2.2] at hbk
      have hempty : (expandingSetW16 c').filter (fun j : Fin m => j.1 < 0) = ∅ := by ext j; simp
      rw [hempty, Finset.sum_empty, mul_zero, add_zero] at hbk
      exact hbk
    -- (B) Sum over expanding blocks `i < p` is `≤ geomSumW16 x p * L`!
    have hE_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < p), (c'.a i : ℝ) ≤ geomSumW16 x p * L := by
      have h := expanding_prefix_sum_le_geomSum_w16 c' hnt' hsuf p (by omega)
      rw [hsums.1, hsums.2.2, hE_eq] at h
      have hff : (Finset.univ.filter (fun i : Fin m => i.1 < p)).filter (fun i : Fin m => i.1 < p) =
          Finset.univ.filter (fun i : Fin m => i.1 < p) := by ext i; simp
      have hcard : (Finset.univ.filter (fun i : Fin m => i.1 < p)).card = p := by
        have hbij : (Finset.univ.filter (fun i : Fin m => i.1 < p)).card = (Finset.range p).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i _ j _ hij; exact Fin.ext hij
          · intro n hn
            have hnlt : n < p := Finset.mem_range.mp hn
            exact ⟨⟨n, by omega⟩, by simp [hnlt], rfl⟩
        rw [hbij, Finset.card_range]
      rw [hff, hcard] at h
      exact h
    -- (C) Sum over contracting blocks `p ≤ i` (i.e. original `j < jstar`): each `c'.a i ≤ c'.a 0 < L`!
    set Cset := Finset.univ.filter (fun i : Fin m => p ≤ i.1)
    have hC_card : Cset.card = jstar := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => i.1 < p)) Cset := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : Finset.univ.filter (fun i : Fin m => i.1 < p) ∪ Cset = Finset.univ := by
        ext i; simp only [Cset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge i.1 p
      have hsum_c := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum_c
      have hcard_p : (Finset.univ.filter (fun i : Fin m => i.1 < p)).card = p := by
        have hbij : (Finset.univ.filter (fun i : Fin m => i.1 < p)).card = (Finset.range p).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i _ j _ hij; exact Fin.ext hij
          · intro n hn; have hnlt : n < p := Finset.mem_range.mp hn; exact ⟨⟨n, by omega⟩, by simp [hnlt], rfl⟩
        rw [hbij, Finset.card_range]
      omega
    have hC_nonempty : Cset.Nonempty := Finset.card_pos.mp (by omega)
    have hC_lt : ∀ i ∈ Cset, (c'.a i : ℝ) < L := by
      intro i hi
      have hip : p ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hle : c'.a i ≤ c'.a ⟨0, hm0⟩ := by
        dsimp only [c', rotateMCircuitW16]
        have hi_lt := i.2
        have hmod0 : (0 + jstar) % m = jstar := by rw [zero_add]; exact Nat.mod_eq_of_lt hj_lt
        have hmodi : (i.1 + jstar) % m = i.1 + jstar - m := by
          calc (i.1 + jstar) % m = ((i.1 + jstar - m) + m) % m := by congr 1; omega
            _ = (i.1 + jstar - m) % m := Nat.add_mod_right _ _
            _ = i.1 + jstar - m := Nat.mod_eq_of_lt (by omega)
        have hfin0 : (⟨(0 + jstar) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨jstar, hj_lt⟩ := Fin.ext hmod0
        rw [hfin0]
        exact ha_head hj_lt ⟨(i.1 + jstar) % m, Nat.mod_lt _ hm0⟩ (by dsimp only; rw [hmodi]; omega)
      have hle_r : (c'.a i : ℝ) ≤ (c'.a ⟨0, hm0⟩ : ℝ) := by exact_mod_cast hle
      linarith
    have hC_sum_lt : ∑ i ∈ Cset, (c'.a i : ℝ) < (jstar : ℝ) * L := by
      calc ∑ i ∈ Cset, (c'.a i : ℝ) < ∑ _i ∈ Cset, L := Finset.sum_lt_sum_of_nonempty hC_nonempty hC_lt
        _ = (Cset.card : ℝ) * L := by simp
        _ = (jstar : ℝ) * L := by rw [hC_card]
    -- (D) Combine: `K < (jstar + G_p) * L ≤ (1 + G_{m-1}) * L = F_m * L`!
    have hK_split : (K : ℝ) = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < p), (c'.a i : ℝ) + ∑ i ∈ Cset, (c'.a i : ℝ) := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => i.1 < p)) Cset := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : Finset.univ.filter (fun i : Fin m => i.1 < p) ∪ Cset = Finset.univ := by
        ext i; simp only [Cset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge i.1 p
      calc (K : ℝ) = ((∑ i : Fin m, c'.a i : ℕ) : ℝ) := by dsimp only [K]; rw [hsums.1]
        _ = ∑ i ∈ (Finset.univ : Finset (Fin m)), (c'.a i : ℝ) := Nat.cast_sum _ _
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < p) ∪ Cset, (c'.a i : ℝ) := by rw [hunion]
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < p), (c'.a i : ℝ) + ∑ i ∈ Cset, (c'.a i : ℝ) :=
            Finset.sum_union hdisj
    have hw_le : (jstar : ℝ) + geomSumW16 x p ≤ antiOrderWeightW16 x m := by
      -- Since `jstar = m - p ≥ 1`, `((m - p) + G_p) ≤ (1 + G_{m - 1})`!
      have hstep : ∀ d : ℕ, p + d ≤ m - 1 →
          ((m - p : ℕ) : ℝ) + geomSumW16 x p ≤ ((m - (p + d) : ℕ) : ℝ) + geomSumW16 x (p + d) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
            intro hd
            have ih' := ih (by omega)
            rw [show p + (d + 1) = (p + d) + 1 by omega, geomSumW16_succ]
            have hsub : ((m - (p + d) : ℕ) : ℝ) = ((m - ((p + d) + 1) : ℕ) : ℝ) + 1 := by
              have : m - (p + d) = (m - ((p + d) + 1)) + 1 := by omega
              rw [this]; push_cast; ring
            have h1le : (1 : ℝ) ≤ x ^ (p + d) := one_le_pow₀ (by linarith)
            linarith
      have hfin := hstep (m - 1 - p) (by omega)
      rw [Nat.add_sub_cancel' (by omega : p ≤ m - 1)] at hfin
      have hsub1 : m - (m - 1) = 1 := by omega
      have hsub2 : m - p = jstar := by omega
      rw [hsub1, hsub2, Nat.cast_one] at hfin
      exact hfin
    calc (K : ℝ) < (jstar : ℝ) * L + geomSumW16 x p * L := by linarith
      _ = ((jstar : ℝ) + geomSumW16 x p) * L := by ring
      _ ≤ antiOrderWeightW16 x m * L := mul_le_mul_of_nonneg_right hw_le (le_of_lt hL_pos)

/-- Helper: numeric ceiling for Anti-Order `m = 2..8` via `x < 485 / 306`! -/
private lemma antiOrder_ceiling_step_w16 {m g G : ℕ}
    (hlt : (g : ℝ) < (Real.log 3 / Real.log 2) * antiOrderWeightW16 (Real.log 3 / Real.log 2) m)
    (hbound : (485 : ℝ) / 306 * antiOrderWeightW16 (485 / 306) m ≤ (G : ℝ)) :
    g < G := by
  have hx_lo := log3_div_log2_bounds_w16.1
  have hx_hi := log3_div_log2_bounds_w16.2
  have hF_mono : antiOrderWeightW16 (Real.log 3 / Real.log 2) m ≤ antiOrderWeightW16 (485 / 306) m := by
    unfold antiOrderWeightW16
    linarith [geomSumW16_mono_x (by linarith : 0 ≤ Real.log 3 / Real.log 2) (le_of_lt hx_hi) (m - 1)]
  have hF_nn : 0 ≤ antiOrderWeightW16 (485 / 306) m := by
    unfold antiOrderWeightW16 geomSumW16
    have : 0 ≤ ∑ k ∈ Finset.range (m - 1), (485 / 306 : ℝ) ^ k := Finset.sum_nonneg (fun k _ => by positivity)
    linarith
  have hg_lt : (g : ℝ) < (G : ℝ) := by nlinarith
  exact_mod_cast hg_lt

/-- **THEOREM 4 (`[JW2A]` + `[JX2A]` — `7`-LINE UNIVERSAL ALL-`m` SINGLE-VALLEY / ANTI-ORDER
CYCLOTOMIC ANNIHILATION & EXACT PURE-`ℕ` CEILINGS `m = 2..8`)**:
For **EVERY `m ≥ 2`**, **EVERY** nontrivial Single-Valley Ascending-Head `m`-circuit `c`
(in particular EVERY Anti-Order `m`-circuit `a_0 ≤ ... ≤ a_{m-1} ∧ d_0 ≥ ... ≥ d_{m-1}`!),
and **EVERY** common divisor `g ∣ gcd(S, K)` (`x := log 3 / log 2`, `F_m := 1 + G_{m-1}(x)`):
1. **Sharp ZERO-EXCEPTION kill for ALL `2 ≤ m ≤ 26`**: **`(g : ℝ) < x * F_m(x)`**;
2. **Unconditional ALL-`m ≥ 2` kill**: **`(g : ℝ) < max x (log (2 * m) / (3 * log 2)) * F_m(x)`**;
3. **Exact Pure-`ℕ` Anti-Order `gcd(S, K)` Ceilings (`m = 2..8`)**:
   - `m = 2 ⇒ g ≤ 3` (`g ≥ 4` KILLED);
   - **`m = 3 ⇒ g ≤ 5` (`g ≥ 6` KILLED — beats Wave 15 `[JV2A]` `g ≥ 8` by TWO full integers!)**;
   - **`m = 4 ⇒ g ≤ 9` (`g ≥ 10` KILLED)**;
   - **`m = 5 ⇒ g ≤ 15` (`g ≥ 16` KILLED)**;
   - **`m = 6 ⇒ g ≤ 25` (`g ≥ 26` KILLED)**;
   - **`m = 7 ⇒ g ≤ 41` (`g ≥ 42` KILLED)**;
   - **`m = 8 ⇒ g ≤ 66` (`g ≥ 67` KILLED)**! -/
theorem universal_all_m_anti_order_cyclotomic_annihilation_and_exact_ceilings {m : ℕ}
    (hm2 : 2 ≤ m) (c : W16GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW16 c)
    (hao : IsSingleValleyAscendingHeadW16 c ∨
      ((∀ i j : Fin m, i.1 ≤ j.1 → c.a i ≤ c.a j) ∧ (∀ i j : Fin m, i.1 ≤ j.1 → c.d j ≤ c.d i)))
    {g : ℕ} (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    let x : ℝ := Real.log 3 / Real.log 2
    let Fm : ℝ := antiOrderWeightW16 x m
    (m ≤ 26 → (g : ℝ) < x * Fm) ∧
    (g : ℝ) < max x (Real.log (2 * (m : ℝ)) / (3 * Real.log 2)) * Fm ∧
    ((m = 2 → g ≤ 3) ∧ (m = 3 → g ≤ 5) ∧ (m = 4 → g ≤ 9) ∧ (m = 5 → g ≤ 15) ∧
     (m = 6 → g ≤ 25) ∧ (m = 7 → g ≤ 41) ∧ (m = 8 → g ≤ 66)) := by
  intro x Fm
  have hsv : IsSingleValleyAscendingHeadW16 c := by
    rcases hao with h | ⟨ha, hd⟩
    · exact h
    · exact antiOrder_implies_singleValley_w16 c hnt ha hd
  set K := ∑ j : Fin m, c.a j
  set S := ∑ j : Fin m, (c.a j + c.d j)
  have hm := c.hm
  have hm0 : 0 < m := by omega
  obtain ⟨_, h3lt, _, hdiv⟩ := universal_all_m_nontrivial_S_lt_two_K_r_ge_three_and_bernoulli c hnt
  obtain ⟨hr3, hbern⟩ := hdiv hgS hgK
  set r := K / g
  have hK_eq : K = g * r := (Nat.mul_div_cancel' hgK).symm
  have hK_pos : 1 ≤ K :=
    le_trans (c.ha_pos ⟨0, hm0⟩) (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have hg1 : 1 ≤ g := by
    by_contra h; push Not at h
    have : g = 0 := by omega
    rw [this, zero_mul] at hK_eq; omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hK_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hK_eq
  have hx_lo := log3_div_log2_bounds_w16.1
  have hF_pos : (0 : ℝ) < Fm := by
    unfold Fm antiOrderWeightW16 geomSumW16
    have : 0 ≤ ∑ k ∈ Finset.range (m - 1), x ^ k := Finset.sum_nonneg (fun k _ => by positivity)
    linarith
  have hK_lt := singleValley_K_lt_antiOrderWeight_mul_L_w16 hm2 c hnt hsv
  dsimp only at hK_lt
  have hsharp26 : m ≤ 26 → (g : ℝ) < x * Fm := by
    intro hm26
    by_contra hge; push Not at hge
    have hF_mono : antiOrderWeightW16 (3 / 2) m ≤ Fm := by
      unfold Fm antiOrderWeightW16
      linarith [geomSumW16_mono_x (by norm_num : (0 : ℝ) ≤ 3 / 2) (le_of_lt hx_lo) (m - 1)]
    have hF_nn : 0 ≤ antiOrderWeightW16 (3 / 2) m := by
      unfold antiOrderWeightW16 geomSumW16
      have : 0 ≤ ∑ k ∈ Finset.range (m - 1), (3 / 2 : ℝ) ^ k := Finset.sum_nonneg (fun k _ => by positivity)
      linarith
    have hcheck := antiOrder_twenty_seven_check_w16 hm2 hm26
    have hg_ge : (3 / 2 : ℝ) * antiOrderWeightW16 (3 / 2) m ≤ (g : ℝ) := by nlinarith
    have h27m_nn : (0 : ℝ) ≤ ((27 - m : ℕ) : ℝ) := Nat.cast_nonneg _
    have h27_r : (27 : ℝ) * (m : ℝ) ≤ ((27 - m : ℕ) : ℝ) * (g : ℝ) := by nlinarith
    have h27_nat : 27 * m ≤ (27 - m) * g := by exact_mod_cast h27_r
    have h27 : 27 * m + m * g ≤ 27 * g := by
      have : (27 - m) * g + m * g = 27 * g := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hL := L_le_sharp_w16 hm hg1 h3lt hr3 hbern h27
    have hmul : (g : ℝ) * (r : ℝ) < Fm * ((r : ℝ) * x) :=
      lt_of_lt_of_le (by rw [← hK_r]; exact hK_lt) (mul_le_mul_of_nonneg_left hL (le_of_lt hF_pos))
    nlinarith
  refine ⟨hsharp26, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hge; push Not at hge
    have hx_le_max : x ≤ max x (Real.log (2 * (m : ℝ)) / (3 * Real.log 2)) := le_max_left _ _
    have hg_ao : x * Fm ≤ (g : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hx_le_max (le_of_lt hF_pos)) hge
    have h2m_le_g : 2 * m ≤ g := two_mul_m_le_g_of_antiOrder_w16 hm2 hg_ao
    have hL := L_le_uncond_2m_w16 hm h2m_le_g h3lt hr3 hbern
    have hmul : (g : ℝ) * (r : ℝ) < Fm * ((r : ℝ) * max x (Real.log (2 * (m : ℝ)) / (3 * Real.log 2))) :=
      lt_of_lt_of_le (by rw [← hK_r]; exact hK_lt) (mul_le_mul_of_nonneg_left hL (le_of_lt hF_pos))
    nlinarith
  · rintro rfl; have := antiOrder_ceiling_step_w16 (G := 4) (hsharp26 (by decide)) (by norm_num [antiOrderWeightW16, geomSumW16]); omega
  · rintro rfl; have := antiOrder_ceiling_step_w16 (G := 6) (hsharp26 (by decide)) (by norm_num [antiOrderWeightW16, geomSumW16, Finset.sum_range_succ]); omega
  · rintro rfl; have := antiOrder_ceiling_step_w16 (G := 10) (hsharp26 (by decide)) (by norm_num [antiOrderWeightW16, geomSumW16, Finset.sum_range_succ]); omega
  · rintro rfl; have := antiOrder_ceiling_step_w16 (G := 16) (hsharp26 (by decide)) (by norm_num [antiOrderWeightW16, geomSumW16, Finset.sum_range_succ]); omega
  · rintro rfl; have := antiOrder_ceiling_step_w16 (G := 26) (hsharp26 (by decide)) (by norm_num [antiOrderWeightW16, geomSumW16, Finset.sum_range_succ]); omega
  · rintro rfl; have := antiOrder_ceiling_step_w16 (G := 42) (hsharp26 (by decide)) (by norm_num [antiOrderWeightW16, geomSumW16, Finset.sum_range_succ]); omega
  · rintro rfl; have := antiOrder_ceiling_step_w16 (G := 67) (hsharp26 (by decide)) (by norm_num [antiOrderWeightW16, geomSumW16, Finset.sum_range_succ]); omega

end UniversalAllMAntiOrderCyclotomic

/-! ### §4. Universal ALL-`m` Reverse Anti-Order Linear-`m` Exponential Annihilation (`2 ^ g < 3 ^ m`) -/

section UniversalAllMReverseAntiOrderLinear

/-- Prefix-Expanding Max-Head property (strictly weaker than Reverse Anti-Order
`a_0 ≥ ... ≥ a_{m-1} ∧ d_0 ≤ ... ≤ d_{m-1}`!):
there exists a prefix length `p < m` such that all blocks `< p` are expanding (`2^{a_j + d_j} ≤ 3^{a_j}`),
all blocks `≥ p` are contracting (`3^{a_j} < 2^{a_j + d_j}`), AND `∀ j, c.a j ≤ c.a 0`! -/
def IsPrefixExpandingMaxHeadW16 {m : ℕ} (c : W16GeneralMCircuitPos m) : Prop :=
  ∃ p : ℕ, p < m ∧
    (∀ j : Fin m, j.1 < p → 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) ∧
    (∀ j : Fin m, p ≤ j.1 → 3 ^ c.a j < 2 ^ (c.a j + c.d j)) ∧
    (∀ j : Fin m, c.a j ≤ c.a ⟨0, by have := c.hm; omega⟩)

/-- Every Reverse Anti-Order `m`-circuit (`a_0 ≥ ... ≥ a_{m-1}` and `d_0 ≤ ... ≤ d_{m-1}`) automatically
satisfies `IsPrefixExpandingMaxHeadW16`! -/
private lemma reverseAntiOrder_implies_prefixExpanding_w16 {m : ℕ} (c : W16GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW16 c)
    (ha_dec : ∀ i j : Fin m, i.1 ≤ j.1 → c.a j ≤ c.a i)
    (hd_inc : ∀ i j : Fin m, i.1 ≤ j.1 → c.d i ≤ c.d j) :
    IsPrefixExpandingMaxHeadW16 c := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hR_anti : ∀ i j : Fin m, i.1 ≤ j.1 → 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j → 2 ^ (c.a i + c.d i) ≤ 3 ^ c.a i := by
    intro i j hij hexp
    have haj : c.a j ≤ c.a i := ha_dec i j hij
    have hdi : c.d i ≤ c.d j := hd_inc i j hij
    have h1 : 2 ^ (c.a i + c.d i) ≤ 2 ^ (c.a j + c.d j) * 2 ^ (c.a i - c.a j) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (c.a i - c.a j) ≤ 3 ^ (c.a i - c.a j) := Nat.pow_le_pow_left (by decide) _
    calc 2 ^ (c.a i + c.d i)
        ≤ 2 ^ (c.a j + c.d j) * 2 ^ (c.a i - c.a j) := h1
      _ ≤ 3 ^ c.a j * 3 ^ (c.a i - c.a j) := Nat.mul_le_mul hexp h2
      _ = 3 ^ c.a i := by rw [← pow_add, Nat.add_sub_cancel' haj]
  -- At least one block is contracting (`3^K < 2^S`), so block `m - 1` MUST be contracting!
  have hm1_contr : 3 ^ c.a ⟨m - 1, by omega⟩ < 2 ^ (c.a ⟨m - 1, by omega⟩ + c.d ⟨m - 1, by omega⟩) := by
    by_contra hge; push Not at hge
    have hall : ∀ j : Fin m, 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j :=
      fun j => hR_anti j ⟨m - 1, by omega⟩ (by have := j.2; dsimp only; omega) hge
    have hprod : (∏ j : Fin m, 2 ^ (c.a j + c.d j)) ≤ ∏ j : Fin m, 3 ^ c.a j :=
      Finset.prod_le_prod (fun j _ => hall j)
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod
    have h3lt := (universal_all_m_nontrivial_S_lt_two_K_r_ge_three_and_bernoulli c hnt).2.1
    omega
  set Cset := Finset.univ.filter (fun j : Fin m => 3 ^ c.a j < 2 ^ (c.a j + c.d j))
  have hC_ne : Cset.Nonempty := ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1_contr⟩⟩
  obtain ⟨jmin, hjmin_mem, hjmin_le⟩ := Finset.exists_min_image Cset (fun j : Fin m => j.1) hC_ne
  have hjmin_contr : 3 ^ c.a jmin < 2 ^ (c.a jmin + c.d jmin) := (Finset.mem_filter.mp hjmin_mem).2
  refine ⟨jmin.1, jmin.2, ?_, ?_, fun j => ha_dec ⟨0, hm0⟩ j (Nat.zero_le j.1)⟩
  · intro j hj
    by_contra hlt; push Not at hlt
    have : j ∈ Cset := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
    have := hjmin_le j this; omega
  · intro j hj
    by_contra hge; push Not at hge
    have := hR_anti jmin j hj hge; omega

/-- **THEOREM 5 (UNIVERSAL ALL-`m` REVERSE ANTI-ORDER LINEAR-`m` EXPONENTIAL ANNIHILATION)**:
For **EVERY `m ≥ 1`**, **EVERY** nontrivial Prefix-Expanding Max-Head `m`-circuit `c`
(in particular EVERY Reverse Anti-Order `m`-circuit `a_0 ≥ ... ≥ a_{m-1} ∧ d_0 ≤ ... ≤ d_{m-1}`!),
and **EVERY** common divisor `g ∣ gcd(S, K)`:
1. **Exact pure-`ℕ` block bound**: **`g * 2 ^ (c.a 0) < m * (3 ^ (K / g) + g)`**;
2. **Sharp PURE-`ℕ` Linear-`m` Exponential Ceiling (`1 ≤ m ≤ 10`)**: **`2 ^ g < 3 ^ m`**
   (kills `m = 2: g ≥ 4`, **`m = 3: g ≥ 5`**, **`m = 4: g ≥ 7`**, **`m = 5: g ≥ 8`**,
   `m = 6: g ≥ 10`, `m = 7: g ≥ 12`, `m = 8: g ≥ 13`, `m = 9: g ≥ 15`, `m = 10: g ≥ 16` —
   EXPONENTIALLY stronger than both General `m`-circuits and Anti-Order `m`-circuits!!);
3. **Unconditional ALL-`m ≥ 1` Linear-up-to-Log Ceiling**:
   **`(g : ℝ) < (m : ℝ) * max (Real.log 3 / Real.log 2) (Real.log (3 * m) / (3 * Real.log 2))`**! -/
theorem universal_all_m_reverse_anti_order_linear_cyclotomic_annihilation {m : ℕ}
    (c : W16GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW16 c)
    (hrao : IsPrefixExpandingMaxHeadW16 c ∨
      ((∀ i j : Fin m, i.1 ≤ j.1 → c.a j ≤ c.a i) ∧ (∀ i j : Fin m, i.1 ≤ j.1 → c.d i ≤ c.d j)))
    {g : ℕ} (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    g * 2 ^ c.a ⟨0, hm0⟩ < m * (3 ^ (K / g) + g) ∧
    (m ≤ 10 → 2 ^ g < 3 ^ m) ∧
    (g : ℝ) < (m : ℝ) * max (Real.log 3 / Real.log 2) (Real.log (3 * (m : ℝ)) / (3 * Real.log 2)) := by
  intro hm0 K
  have hpe : IsPrefixExpandingMaxHeadW16 c := by
    rcases hrao with h | ⟨ha, hd⟩
    · exact h
    · exact reverseAntiOrder_implies_prefixExpanding_w16 c hnt ha hd
  obtain ⟨p, hpm, hexp, hcontr, ha0_max⟩ := hpe
  set S := ∑ j : Fin m, (c.a j + c.d j)
  have hm := c.hm
  obtain ⟨_, h3lt, _, hdiv⟩ := universal_all_m_nontrivial_S_lt_two_K_r_ge_three_and_bernoulli c hnt
  obtain ⟨hr3, hbern⟩ := hdiv hgS hgK
  set r := K / g
  have hK_eq : K = g * r := (Nat.mul_div_cancel' hgK).symm
  have hK_pos : 1 ≤ K :=
    le_trans (c.ha_pos ⟨0, hm0⟩) (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have hg1 : 1 ≤ g := by
    by_contra h; push Not at h
    have : g = 0 := by omega
    rw [this, zero_mul] at hK_eq; omega
  -- Pure-`ℕ` term bound: `∀ t < m, 2^{S(t+1)} * 3^{K - A(t+1)} ≤ 2^S`!
  have hterm_nat : ∀ t ∈ Finset.range m,
      2 ^ partialStepW16 c (t + 1) * 3 ^ (K - partialAscentW16 c (t + 1)) ≤ 2 ^ S := by
    intro t ht
    have htlt : t < m := Finset.mem_range.mp ht
    have hAle : partialAscentW16 c (t + 1) ≤ K := by
      dsimp only [K]; rw [← partialAscentW16_full c]; exact partialAscentW16_mono c (by omega)
    have hSle : partialStepW16 c (t + 1) ≤ S := by
      dsimp only [S]; rw [← partialStepW16_full c]; unfold partialStepW16
      exact Nat.add_le_add (partialAscentW16_mono c (by omega)) (partialDropW16_mono c (by omega))
    by_cases htp : t + 1 ≤ p
    · -- Prefix `0..t` are ALL expanding ⇒ `2^{S(t+1)} ≤ 3^{A(t+1)}`!
      have hpre : ∀ u : ℕ, u ≤ p → 2 ^ partialStepW16 c u ≤ 3 ^ partialAscentW16 c u := by
        intro u; induction u with
        | zero => intro _; simp [partialStepW16_zero, partialAscentW16_zero]
        | succ u ih =>
            intro hu
            have hult : u < m := by omega
            rw [partialStepW16_succ c hult, partialAscentW16_succ c hult,
                pow_add 2 (partialStepW16 c u), pow_add 3 (partialAscentW16 c u)]
            exact Nat.mul_le_mul (ih (by omega)) (hexp ⟨u, hult⟩ (by dsimp only; omega))
      calc 2 ^ partialStepW16 c (t + 1) * 3 ^ (K - partialAscentW16 c (t + 1))
          ≤ 3 ^ partialAscentW16 c (t + 1) * 3 ^ (K - partialAscentW16 c (t + 1)) :=
            Nat.mul_le_mul_right _ (hpre (t + 1) htp)
        _ = 3 ^ K := by rw [← pow_add, Nat.add_sub_cancel' hAle]
        _ ≤ 2 ^ S := le_of_lt h3lt
    · -- Suffix `(t+1)..(m-1)` are ALL contracting ⇒ `3^{K - A(t+1)} ≤ 2^{S - S(t+1)}`!
      have hsuf_nat : ∀ u : ℕ, p ≤ u → u ≤ m → 3 ^ (K - partialAscentW16 c u) ≤ 2 ^ (S - partialStepW16 c u) := by
        intro u hpu hum
        obtain ⟨d, hd⟩ : ∃ d, u + d = m := ⟨m - u, by omega⟩
        induction d generalizing u with
        | zero =>
            have hum' : u = m := by omega
            dsimp only [K, S]
            rw [hum', partialAscentW16_full, partialStepW16_full, Nat.sub_self, Nat.sub_self, pow_zero, pow_zero]
        | succ d ih =>
            have hult : u < m := by omega
            have ih' := ih (u + 1) (by omega) (by omega) (by omega)
            have hAle_u : partialAscentW16 c (u + 1) ≤ K := by
              dsimp only [K]; rw [← partialAscentW16_full c]; exact partialAscentW16_mono c (by omega)
            have hSle_u : partialStepW16 c (u + 1) ≤ S := by
              dsimp only [S]; rw [← partialStepW16_full c]; unfold partialStepW16
              exact Nat.add_le_add (partialAscentW16_mono c (by omega)) (partialDropW16_mono c (by omega))
            have hsubA : K - partialAscentW16 c u = c.a ⟨u, hult⟩ + (K - partialAscentW16 c (u + 1)) := by
              rw [partialAscentW16_succ c hult] at hAle_u ⊢; omega
            have hsubS : S - partialStepW16 c u = (c.a ⟨u, hult⟩ + c.d ⟨u, hult⟩) + (S - partialStepW16 c (u + 1)) := by
              rw [partialStepW16_succ c hult] at hSle_u ⊢; omega
            rw [hsubA, hsubS, pow_add, pow_add]
            exact Nat.mul_le_mul (le_of_lt (hcontr ⟨u, hult⟩ hpu)) ih'
      calc 2 ^ partialStepW16 c (t + 1) * 3 ^ (K - partialAscentW16 c (t + 1))
          ≤ 2 ^ partialStepW16 c (t + 1) * 2 ^ (S - partialStepW16 c (t + 1)) :=
            Nat.mul_le_mul_left _ (hsuf_nat (t + 1) (by omega) (by omega))
        _ = 2 ^ S := by rw [← pow_add, Nat.add_sub_cancel' hSle]
  -- Combine with `w16_X0_strict_lt_sum`: `(2^S - 3^K) * 2^{a 0} < m * 2^S`!
  have hX0_lt : (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ < m * 2 ^ S := by
    have h1 := w16_X0_strict_lt_sum c
    dsimp only at h1
    have h2 : (∑ t ∈ Finset.range m, 2 ^ partialStepW16 c (t + 1) * 3 ^ (K - partialAscentW16 c (t + 1))) ≤
        m * 2 ^ S := by
      calc (∑ t ∈ Finset.range m, 2 ^ partialStepW16 c (t + 1) * 3 ^ (K - partialAscentW16 c (t + 1)))
          ≤ ∑ _t ∈ Finset.range m, 2 ^ S := Finset.sum_le_sum hterm_nat
        _ = m * 2 ^ S := by simp
    exact lt_of_lt_of_le h1 h2
  -- Multiply by `g` and apply pure-`ℕ` Bernoulli `g * 2^S ≤ (3^r + g) * (2^S - 3^K)`!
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
  -- `K ≤ m * c.a 0` since `c.a 0 = max_j c.a j`!
  have hK_le : K ≤ m * c.a ⟨0, hm0⟩ := by
    calc K = ∑ j : Fin m, c.a j := rfl
      _ ≤ ∑ _j : Fin m, c.a ⟨0, hm0⟩ := Finset.sum_le_sum (fun j _ => ha0_max j)
      _ = m * c.a ⟨0, hm0⟩ := by simp
  refine ⟨hmain_nat, ?_, ?_⟩
  -- (2) Sharp 100% pure-`ℕ` `2 ^ g < 3 ^ m` for `1 ≤ m ≤ 10`!
  · intro hm10
    by_contra hge; push Not at hge
    have h27 : 27 * m + m * g ≤ 27 * g := twenty_seven_of_three_pow_le_two_pow_w16 hm hm10 hge
    have h3r_ge27 : 27 ≤ 3 ^ r := calc 27 = 3 ^ 3 := by decide
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr3
    have hm_le : m * (3 ^ r + g) ≤ g * 3 ^ r := by
      have h1 : 27 * (m * (3 ^ r + g)) = 27 * m * 3 ^ r + 27 * (m * g) := by ring
      have h2 : 27 * (m * g) ≤ (m * g) * 3 ^ r := by rw [mul_comm (m * g)]; exact Nat.mul_le_mul_right _ h3r_ge27
      have h3 : (27 * m + m * g) * 3 ^ r ≤ (27 * g) * 3 ^ r := Nat.mul_le_mul_right _ h27
      nlinarith
    have h2a0_lt : 2 ^ c.a ⟨0, hm0⟩ < 3 ^ r := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hmain_nat hm_le)
    have hpow : (2 ^ g) ^ r < (3 ^ m) ^ r := by
      calc (2 ^ g) ^ r = 2 ^ K := by rw [← pow_mul, hK_eq]
        _ ≤ 2 ^ (m * c.a ⟨0, hm0⟩) := Nat.pow_le_pow_right (by decide) hK_le
        _ = (2 ^ c.a ⟨0, hm0⟩) ^ m := by rw [mul_comm, pow_mul]
        _ < (3 ^ r) ^ m := Nat.pow_lt_pow_left h2a0_lt (by omega)
        _ = (3 ^ m) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hlt := (Nat.pow_lt_pow_iff_left (by omega : r ≠ 0)).mp hpow
    omega
  -- (3) Unconditional ALL-`m ≥ 1`: `(g : ℝ) < m * max x (log (3 m) / (3 log 2))`!
  · by_contra hge; push Not at hge
    set x := Real.log 3 / Real.log 2
    have hx_lo := log3_div_log2_bounds_w16.1
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h3m_le_2g : 3 * m ≤ 2 * g := by
      have : (3 / 2 : ℝ) * (m : ℝ) ≤ (g : ℝ) := by
        calc (3 / 2 : ℝ) * (m : ℝ) ≤ (m : ℝ) * x := by nlinarith
          _ ≤ (m : ℝ) * max x (Real.log (3 * (m : ℝ)) / (3 * Real.log 2)) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg m)
          _ ≤ (g : ℝ) := hge
      have hcast : (3 * m : ℝ) ≤ (2 * g : ℝ) := by linarith
      exact_mod_cast hcast
    have hL := L_le_uncond_3m_w16 hm h3m_le_2g h3lt hr3 hbern
    have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
      have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
      linarith
    have h2a0_lt : (2 : ℝ) ^ c.a ⟨0, hm0⟩ < (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by
      have hc : ((2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ : ℝ) < (m : ℝ) * (2 : ℝ) ^ S := by
        have h : (((2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ : ℕ) : ℝ) < ((m * 2 ^ S : ℕ) : ℝ) := by exact_mod_cast hX0_lt
        rw [Nat.cast_mul, Nat.cast_sub (le_of_lt h3lt), Nat.cast_mul] at h
        push_cast at h; exact h
      rw [lt_div_iff₀ hden_pos]
      have heq : (2 : ℝ) ^ S * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) = (2 : ℝ) ^ S - (3 : ℝ) ^ K := by field_simp
      rw [← heq] at hc
      have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
      have hmul' : (2 : ℝ) ^ S * ((2 : ℝ) ^ c.a ⟨0, hm0⟩ * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) < (2 : ℝ) ^ S * (m : ℝ) := by
        linarith
      exact lt_of_mul_lt_mul_left hmul' (le_of_lt h2S_pos)
    have ha0_lt : (c.a ⟨0, hm0⟩ : ℝ) < Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2 := by
      have hlog := Real.log_lt_log (by positivity) h2a0_lt
      rw [Real.log_pow] at hlog
      have hdiv := div_lt_div_of_pos_right hlog hlog2_pos
      have hL_eq : ((c.a ⟨0, hm0⟩ : ℝ) * Real.log 2) / Real.log 2 = (c.a ⟨0, hm0⟩ : ℝ) := by field_simp
      rwa [hL_eq] at hdiv
    have hK_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hK_eq
    have hK_le_r : (K : ℝ) ≤ (m : ℝ) * (c.a ⟨0, hm0⟩ : ℝ) := by exact_mod_cast hK_le
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    have hmul : (g : ℝ) * (r : ℝ) < (m : ℝ) * ((r : ℝ) * max x (Real.log (3 * (m : ℝ)) / (3 * Real.log 2))) := by
      calc (g : ℝ) * (r : ℝ) = (K : ℝ) := hK_r.symm
        _ ≤ (m : ℝ) * (c.a ⟨0, hm0⟩ : ℝ) := hK_le_r
        _ < (m : ℝ) * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2) :=
            mul_lt_mul_of_pos_left ha0_lt hm_pos
        _ ≤ (m : ℝ) * ((r : ℝ) * max x (Real.log (3 * (m : ℝ)) / (3 * Real.log 2))) :=
            mul_le_mul_of_nonneg_left hL (le_of_lt hm_pos)
    nlinarith

end UniversalAllMReverseAntiOrderLinear

/-! ### §5. Mandatory Double Falsification (`3x - 1` & 7 Sharp Separating `ℤ_{(2)}` Witnesses) & Master Capstone -/

section MandatoryDoubleFalsificationAndCapstone

/-- Positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `3x + 1` `m`-circuit witness. -/
def IsValidRationalMCircuitW16 {m : ℕ} (a d : Fin m → ℕ) (w : Fin m → ℚ) : Prop :=
  ∃ hm : 0 < m,
    ∀ j : Fin m,
      1 ≤ a j ∧ 1 ≤ d j ∧
      0 < w j ∧
      (w j).num % 2 = 1 ∧ (w j).den % 2 = 1 ∧
      0 < (2 : ℚ) ^ (a j) * w j - 1 ∧
      (3 : ℚ) ^ (a j) * w j - 1 =
        (2 : ℚ) ^ (d j) * ((2 : ℚ) ^ (a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩) *
          w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩ - 1)

/-- **THEOREM 6 (MANDATORY BRUTAL DOUBLE FALSIFICATION — `3x - 1` CYCLES + ALL 7 SHARP SEPARATING
`ℤ_{(2)}` RATIONAL `m`-CIRCUITS `W1..W7`)**:
1. **`3x - 1` `1`-circuit `{5, 7}`** AND **actual `3x - 1` `2`-circuit `{17, 25, 37, 55, 41, 61, 91}`**;
2. **7 explicit positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `3x + 1` `m`-circuits**
   (all with `S < 2 K`!) strictly separating EVERY SINGLE annihilated zone of Theorems 1–5:
   - `W1` (`p = 0` All-Contracting, `m = 3, g = 5`): `a = (4, 5, 6), d = (3, 3, 4)`;
   - `W2` (`p = 1` Single-Expanding, `m = 3, g = 7 < 9`): `a = (6, 9, 6), d = (4, 5, 5)`;
   - `W3` (`[JW2A]` Anti-Order `p = 2`, `m = 3, g = 6 < 7 < 8 < 9`): `a = (2, 8, 8), d = (6, 3, 3)`;
   - `W4` (`[JW2A]` Anti-Order `p = 2`, `m = 4, g = 10 < 13 < 15`): `a = (5, 7, 9, 9), d = (6, 6, 4, 4)`;
   - `W5` (`[JW2A]` Anti-Order `p = 2`, `m = 5, g = 16 < 17 < 25`): `a = (7, 8, 9, 12, 12), d = (8, 7, 7, 5, 5)`;
   - `W6` (Reverse Anti-Order `p = 1`, `m = 3, g = 5 < 6`): `a = (7, 4, 4), d = (3, 3, 4)`;
   - `W7` (Reverse Anti-Order `p = 2`, `m = 4, g = 7 < 10`): `a = (7, 7, 4, 3), d = (3, 3, 4, 4)`! -/
theorem wave16_mandatory_double_falsification :
    -- (A) `3x - 1` `1`-circuit `{5, 7}` & `2`-circuit `{17, 25, 37, 55, 41, 61, 91}`:
    (3 ^ 2 * 1 + 1 = 2 ^ 1 * (2 ^ 2 * 1 + 1) ∧
     3 ^ 4 * 1 + 1 = 2 ^ 1 * (2 ^ 3 * 5 + 1) ∧
     3 ^ 3 * 5 + 1 = 2 ^ 3 * (2 ^ 4 * 1 + 1)) ∧
    -- (B) `W1`: `p = 0` All-Contracting `m = 3, g = 5` (`3^3 ≤ 2^5`, `S < 2K`):
    (IsValidRationalMCircuitW16 ![4, 5, 6] ![3, 3, 4]
      ![(4512477 : ℚ) / 19205525, (1952927 : ℚ) / 19205525, (1189453 : ℚ) / 19205525] ∧
     Nat.gcd (4 + 3 + 5 + 3 + 6 + 4) (4 + 5 + 6) = 5 ∧ 3 ^ 3 ≤ 2 ^ 5) ∧
    -- (C) `W2`: `p = 1` Single-Expanding `m = 3, g = 7` (strictly below General `g = 9`!):
    (IsValidRationalMCircuitW16 ![6, 9, 6] ![4, 5, 5]
      ![(920458309 : ℚ) / 23899385165, (125671983 : ℚ) / 23899385165, (1569571573 : ℚ) / 23899385165] ∧
     Nat.gcd (6 + 4 + 9 + 5 + 6 + 5) (6 + 9 + 6) = 7 ∧ 2 ^ (9 + 5) ≤ 3 ^ 9) ∧
    -- (D) `W3`: `[JW2A]` Anti-Order `p = 2`, `m = 3, g = 6` (strictly below `p=1` `7`, `[JV2A]` `8`, Gen `9`!):
    (IsValidRationalMCircuitW16 ![2, 8, 8] ![6, 3, 3]
      ![(105694069 : ℚ) / 19609181, (133461 : ℚ) / 19609181, (494581 : ℚ) / 19609181] ∧
     Nat.gcd (2 + 6 + 8 + 3 + 8 + 3) (2 + 8 + 8) = 6 ∧ 2 ≤ 8 ∧ 3 ≤ 6) ∧
    -- (E) `W4`: `[JW2A]` Anti-Order `p = 2`, `m = 4, g = 10` (strictly below `p=2` `13` & Gen `15`!):
    (IsValidRationalMCircuitW16 ![5, 7, 9, 9] ![6, 6, 4, 4]
      ![(365564922125853 : ℚ) / 920008774747975, (17919046494837 : ℚ) / 920008774747975,
        (2964767684733 : ℚ) / 920008774747975, (8808063227517 : ℚ) / 920008774747975] ∧
     Nat.gcd (5 + 6 + 7 + 6 + 9 + 4 + 9 + 4) (5 + 7 + 9 + 9) = 10) ∧
    -- (F) `W5`: `[JW2A]` Anti-Order `p = 2`, `m = 5, g = 16` (strictly below `p=2` `17` & Gen `25`!):
    (IsValidRationalMCircuitW16 ![7, 8, 9, 12, 12] ![8, 7, 7, 5, 5]
      ![(255870575644379064937117 : ℚ) / 1129159376537756664842815,
        (12932198943349990303839 : ℚ) / 1129159376537756664842815,
        (3482839936639623761269 : ℚ) / 1129159376537756664842815,
        (404273947321267721039 : ℚ) / 1129159376537756664842815,
        (1906217128837831844687 : ℚ) / 1129159376537756664842815] ∧
     Nat.gcd (7 + 8 + 8 + 7 + 9 + 7 + 12 + 5 + 12 + 5) (7 + 8 + 9 + 12 + 12) = 16) ∧
    -- (G) `W6`: Reverse Anti-Order `p = 1`, `m = 3, g = 5` (strictly below Anti-Order `6`!):
    (IsValidRationalMCircuitW16 ![7, 4, 4] ![3, 3, 4]
      ![(364263 : ℚ) / 19205525, (7274077 : ℚ) / 19205525, (5653429 : ℚ) / 19205525] ∧
     Nat.gcd (7 + 3 + 4 + 3 + 4 + 4) (7 + 4 + 4) = 5 ∧ 3 ^ 3 ≤ 2 ^ 5) ∧
    -- (H) `W7`: Reverse Anti-Order `p = 2`, `m = 4, g = 7` (strictly below Anti-Order `10`!):
    (IsValidRationalMCircuitW16 ![7, 7, 4, 3] ![3, 3, 4, 4]
      ![(353899599 : ℚ) / 23899385165, (919213007 : ℚ) / 23899385165,
        (17012613613 : ℚ) / 23899385165, (13566503751 : ℚ) / 23899385165] ∧
     Nat.gcd (7 + 3 + 7 + 3 + 4 + 4 + 3 + 4) (7 + 7 + 4 + 3) = 7 ∧ 3 ^ 4 ≤ 2 ^ 7) := by
  refine ⟨by norm_num,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide⟩⟩
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num

/-- **THEOREM 7 (WAVE 16 MASTER CAPSTONE —
`phase25_pillar2_wave16_all_m_expanding_anti_order_and_reverse_anti_order_master`)**:
Packages ALL 6 Wave 16 pure-theory ALL-`m` breakthroughs in one unified standalone theorem
(ZERO Baker, ZERO PNT, ZERO `MeasureTheory`, ZERO numerical sieves/floors):
1. Universal ALL-`m` nontrivial `S < 2 K`, `r = K / g ≥ 3`, & pure-`ℕ` binomial Bernoulli;
2. Universal ALL-`m`, ALL-`p` Expanding-Block-Count `H(m, p) = G_p + (m - p) x^p` annihilation +
   **`m ≤ 26` ZERO-EXCEPTION General `m`-Circuit upgrade** (`g < x * G_m`);
3. Exact pure-`ℕ` small-`p` ceilings (`p = 0`: `2^g < 3^m` for `m ≤ 10`; `p ≤ 1`: `m = 2..10`; `p ≤ 2`: `m = 3..10`);
4. **`[JW2A]` + `[JX2A]`** Universal ALL-`m ≥ 2` Single-Valley / Anti-Order annihilation (`2 ≤ m ≤ 26` sharp `g < x * F_m`,
   unconditional `max(x, log(2m)/(3 log 2)) * F_m`, exact `m = 2..8`: `3, 5, 9, 15, 25, 41, 66`);
5. Universal ALL-`m ≥ 1` Reverse Anti-Order **LINEAR-`m`** exponential annihilation (`2^g < 3^m` for `1 ≤ m ≤ 10`,
   unconditional `m * max(x, log(3m)/(3 log 2))`);
6. Mandatory double falsification against `3x - 1` (`{5, 7}` & `{17..91}`) + all 7 sharp separating `ℤ_{(2)}` witnesses! -/
theorem phase25_pillar2_wave16_all_m_expanding_anti_order_and_reverse_anti_order_master :
    (∀ {m : ℕ} (c : W16GeneralMCircuitPos m), IsNontrivialMCircuitW16 c →
      let K := ∑ j : Fin m, c.a j
      let S := ∑ j : Fin m, (c.a j + c.d j)
      S < 2 * K ∧ ∀ {g : ℕ}, g ∣ S → g ∣ K → 3 ≤ K / g ∧ g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K)) ∧
    (∀ {m : ℕ} (c : W16GeneralMCircuitPos m), IsNontrivialMCircuitW16 c →
      ∀ {g : ℕ}, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j →
      let x : ℝ := Real.log 3 / Real.log 2
      (g : ℝ) < max x (Real.log (3 * (m : ℝ)) / (3 * Real.log 2)) * expandingWeightW16 x m (expandingCountW16 c) ∧
      (m ≤ 26 → (g : ℝ) < x * geomSumW16 x m)) ∧
    (∀ {m : ℕ}, 2 ≤ m → ∀ (c : W16GeneralMCircuitPos m), IsNontrivialMCircuitW16 c →
      (IsSingleValleyAscendingHeadW16 c ∨
        ((∀ i j : Fin m, i.1 ≤ j.1 → c.a i ≤ c.a j) ∧ (∀ i j : Fin m, i.1 ≤ j.1 → c.d j ≤ c.d i))) →
      ∀ {g : ℕ}, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j →
      let x : ℝ := Real.log 3 / Real.log 2
      (m ≤ 26 → (g : ℝ) < x * antiOrderWeightW16 x m) ∧
      (g : ℝ) < max x (Real.log (2 * (m : ℝ)) / (3 * Real.log 2)) * antiOrderWeightW16 x m ∧
      (m = 3 → g ≤ 5) ∧ (m = 4 → g ≤ 9) ∧ (m = 5 → g ≤ 15)) ∧
    (∀ {m : ℕ} (c : W16GeneralMCircuitPos m), IsNontrivialMCircuitW16 c →
      (IsPrefixExpandingMaxHeadW16 c ∨
        ((∀ i j : Fin m, i.1 ≤ j.1 → c.a j ≤ c.a i) ∧ (∀ i j : Fin m, i.1 ≤ j.1 → c.d i ≤ c.d j))) →
      ∀ {g : ℕ}, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j →
      (m ≤ 10 → 2 ^ g < 3 ^ m) ∧
      (g : ℝ) < (m : ℝ) * max (Real.log 3 / Real.log 2) (Real.log (3 * (m : ℝ)) / (3 * Real.log 2))) ∧
    ((3 ^ 2 * 1 + 1 = 2 ^ 1 * (2 ^ 2 * 1 + 1) ∧
      3 ^ 4 * 1 + 1 = 2 ^ 1 * (2 ^ 3 * 5 + 1) ∧
      3 ^ 3 * 5 + 1 = 2 ^ 3 * (2 ^ 4 * 1 + 1)) ∧
     IsValidRationalMCircuitW16 ![2, 8, 8] ![6, 3, 3]
       ![(105694069 : ℚ) / 19609181, (133461 : ℚ) / 19609181, (494581 : ℚ) / 19609181] ∧
     IsValidRationalMCircuitW16 ![7, 7, 4, 3] ![3, 3, 4, 4]
       ![(353899599 : ℚ) / 23899385165, (919213007 : ℚ) / 23899385165,
         (17012613613 : ℚ) / 23899385165, (13566503751 : ℚ) / 23899385165]) :=
  ⟨fun {_} c hnt =>
     let h := universal_all_m_nontrivial_S_lt_two_K_r_ge_three_and_bernoulli c hnt
     ⟨h.2.2.1, h.2.2.2⟩,
   fun {_} c hnt {_} hgS hgK =>
     let h := universal_all_m_expanding_count_and_sharp_twenty_six_cyclotomic_annihilation c hnt hgS hgK
     ⟨h.2.2.1, h.2.2.2.1⟩,
   fun {_} hm2 c hnt hao {_} hgS hgK =>
     let h := universal_all_m_anti_order_cyclotomic_annihilation_and_exact_ceilings hm2 c hnt hao hgS hgK
     ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
   fun {_} c hnt hrao {_} hgS hgK =>
     let h := universal_all_m_reverse_anti_order_linear_cyclotomic_annihilation c hnt hrao hgS hgK
     ⟨h.2.1, h.2.2⟩,
   ⟨wave16_mandatory_double_falsification.1,
    wave16_mandatory_double_falsification.2.2.2.1.1,
    wave16_mandatory_double_falsification.2.2.2.2.2.2.2.1⟩⟩

end MandatoryDoubleFalsificationAndCapstone

end UniversalAllMExpandingCountAntiOrderReverseAntiOrderAndSharpTwentySixCyclotomicZeroPNT
end