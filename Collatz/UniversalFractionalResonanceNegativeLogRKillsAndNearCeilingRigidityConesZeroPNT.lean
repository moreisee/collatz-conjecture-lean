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
# Phase 25 Pillar 2 Wave 19 (`[KE2A]` + `[KF2A]`++):
# Universal Fractional-Resonance Negative-Log Bernoulli `r`-Kill Theorem (Up to `K ≤ 1,964,460`,
# ZERO Baker/Sieves/Floors!) & Universal ALL-`m` Near-Ceiling Structural Freezing,
# Forced Strict Cyclic Monotonicity, & Ultra-Razor Two-Sided Ratio Cones

100% standalone pure-Mathlib module on `HEAD` — ZERO Baker, ZERO PNT, ZERO `MeasureTheory`,
ZERO `2^{71}`, ZERO numerical `2^X - 3^Y` prime sieves or floors!

## Main Results
- **§0 (`CoreStructuresAndRFiveBernoulli`)**:
  Reused pure-`ℕ` `y_j ≥ 7 ⇒ 7^K 2^S ≤ 22^K ⇒ 5 ≤ K / g` (`3^5 = 243`) + exact binomial Bernoulli,
  sharp rational brackets `84 / 53 < x < 485 / 306` & `x < 1539 / 971`, Raney `(- | +)` boundary
  rotation, and negative-log Bernoulli ceiling `L < r * x - p / q`.
- **§1 (`UniversalFractionalResonanceNegativeLogRKills` — `[KE2A]`!)**:
  * **Theorem 1 (`universal_fractional_resonance_negative_log_bernoulli_r_kill`)**:
    For EVERY `m ≥ 1`, EVERY nontrivial `m`-circuit `c`, EVERY `g ∣ gcd(S, K)`, EVERY positive weight
    `W > 0` with `(K : ℝ) < W * L`, and EVERY `p, q ≥ 1` with `(((m : ℝ) / g + m / 3^(K/g)) ^ q) * 2 ^ p < 1`:
    **`W * ((p : ℝ) / q) < (x * W - (g : ℝ)) * ((K / g : ℕ) : ℝ)`**!
  * **Theorem 2 (`universal_fractional_resonance_ten_flagship_r_kills`)**:
    10 flagship pure-`ℕ` total `r`-kills (ZERO Baker, ZERO Sieves, ZERO Floors!):
    - **General `m`-circuits** (ZERO ordering, ZERO symmetry, ZERO spacing!):
      `m = 4, g = 14 ⇒ 42 ≤ K / 14` (`K ≤ 574`), `m = 5, g = 24 ⇒ 89 ≤ K / 24` (`K ≤ 2,112`),
      `m = 6, g = 40 ⇒ 284 ≤ K / 40` (`K ≤ 11,320`), `m = 7, g = 65 ⇒ 357 ≤ K / 65` (`K ≤ 23,140`),
      `m = 8, g = 105 ⇒ 1,252 ≤ K / 105` (`K ≤ 131,355`), `m = 9, g = 168 ⇒ 1,410 ≤ K / 168` (`K ≤ 236,712`);
    - **Alternating `q = 2` & `q = 3`-Spaced `m`-circuits**:
      `Alt m = 8, g = 37 ⇒ 263 ≤ K / 37` (`K ≤ 9,694`), `Alt m = 10, g = 63 ⇒ 2,050 ≤ K / 63` (`K ≤ 129,087`),
      `Alt m = 12, g = 104 ⇒ 6,517 ≤ K / 104` (`K ≤ 677,664`), and
      **`q = 3, m = 12, g = 60 ⇒ 32,742 ≤ K / 60` (`r ≤ 32,741`, `K ≤ 1,964,460` — NEARLY TWO MILLION ODD STEPS KILLED!)**!
- **§2 (`UniversalNearCeilingRigidityAndForcedMonotonicity` — `[KF2A]`++!)**:
  * **Theorem 3 (`universal_all_m_near_ceiling_structural_freezing_and_forced_monotonicity`)**:
    For EVERY `m ≥ 2`, EVERY completely arbitrary nontrivial `m`-circuit `c` (ZERO ordering/symmetry!),
    and EVERY `g ∣ gcd(S, K)` with `243 * m + m * g ≤ 243 * g` (`r := K / g`, `ε := x * G_m(x) - g`):
    1. **ALL-`m` Blockwise Structural Freezing**: on the Raney rotation `c'`, EVERY block `j : Fin m` is
       pinned in **`((x ^ (j.1 + 1) - ε) * r, x ^ (j.1 + 1) * r)`**;
    2. **ALL-`m` Forced Strict Cyclic Monotonicity & Maximally Expanding Rigidity** whenever `ε ≤ x * (x - 1)`:
       - **`∀ i j : Fin m, i.1 < j.1 → c'.a i < c'.a j`** (strict cyclic ordering FORCED automatically!);
       - **`expandingCountW19 c = m - 1`** (`E(c') = {0, ..., m - 2}`, unique contracting block `m - 1`!);
       - **Exact Two-Sided Exponential Ratio Cone**: `((x^m - ε) / x) a'_0 < a'_{m-1} < (x^m / (x - ε)) a'_0`!
  * **Theorem 4 (`universal_all_r_near_ceiling_pure_nat_ratio_cones`)**:
    ALL-`r` (`∀ K ≥ 1`) pure-`ℕ` forced-monotonicity, exact expanding count, & razor-thin two-sided ratio cones
    across General `m = 4..9` (`g = 14, 24, 40, 65, 105, 168`), **Alt `m = 10, g = 63`** (`9967 a'_0 < 1000 a'_9 < 10339 a'_0`,
    `3.7%`-wide!), and **`q = 3, m = 12, g = 60`** (`6307 a'_0 < 1000 a'_{11} < 6322 a'_0`, **`0.24%`-wide!**)!
- **§3 (`MandatoryDoubleFalsificationAndCapstone`)**:
  * **Theorem 5 (`wave19_mandatory_double_falsification`)**: `3x - 1` `{5, 7}` & `{17..91}` +
    **6 `r = 5` (`7^K 2^S ≤ 22^K`) odd/odd `ℤ_{(2)}` rational `m`-circuits (`W1..W6`)** strictly separating
    `Gen(4,14)`, `Gen(5,24)`, `Gen(6,40)`, `Alt(8,37)`, `Alt(10,63)`, & `q = 3 (12, 60)`!
  * **Theorem 6 (`phase25_pillar2_wave19_fractional_resonance_and_near_ceiling_rigidity_master`)**.
-/

@[expose] public section
namespace UniversalFractionalResonanceNegativeLogRKillsAndNearCeilingRigidityConesZeroPNT

/-! ### §0. Core Structures, `r ≥ 5` Bernoulli, Raney Boundary Rotation, & `q`-Spaced Block Bounds -/

section CoreStructuresAndRFiveBernoulli

/-- General positive integer `3x + 1` `m`-circuit (`m ≥ 1`). -/
structure W19GeneralMCircuitPos (m : ℕ) where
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

private lemma w19_eq {m : ℕ} {c1 c2 : W19GeneralMCircuitPos m}
    (ha : c1.a = c2.a) (hd : c1.d = c2.d) (hw : c1.w = c2.w) : c1 = c2 := by
  cases c1; cases c2; simp only at ha hd hw; subst ha; subst hd; subst hw; rfl

/-- A positive `m`-circuit is nontrivial iff at least one valley `2^{a_j} w_j - 1 ≠ 1`. -/
def IsNontrivialMCircuitW19 {m : ℕ} (c : W19GeneralMCircuitPos m) : Prop :=
  ∃ j : Fin m, 2 ^ c.a j * c.w j ≠ 2

/-- Set of expanding blocks `E(c) = {j : Fin m | 2^{a_j + d_j} ≤ 3^{a_j}}`. -/
def expandingSetW19 {m : ℕ} (c : W19GeneralMCircuitPos m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)

/-- Number of expanding blocks `p = |E(c)|`. -/
def expandingCountW19 {m : ℕ} (c : W19GeneralMCircuitPos m) : ℕ :=
  (expandingSetW19 c).card

/-- Number of expanding blocks strictly preceding block `k`. -/
def expandingPrefixCountW19 {m : ℕ} (c : W19GeneralMCircuitPos m) (k : Fin m) : ℕ :=
  ((expandingSetW19 c).filter (fun j : Fin m => j.1 < k.1)).card

/-- Geometric sum `G_k(x) = ∑_{i < k} x ^ i`. -/
def geomSumW19 (x : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, x ^ i

/-- `q`-spaced expanding weight `(1 + (q - 1) * x) * G_k(x)` for `m = q * k`. -/
def qSpacedWeightW19 (x : ℝ) (q k : ℕ) : ℝ :=
  (1 + ((q - 1 : ℕ) : ℝ) * x) * geomSumW19 x k

/-- `q`-spaced expanding predicate: at most `1`-in-`q` residue class mod `q` contains expanding blocks. -/
def IsQSpacedExpandingW19 {q k : ℕ} (c : W19GeneralMCircuitPos (q * k)) : Prop :=
  ∃ r0 : ℕ, r0 < q ∧ ∀ j : Fin (q * k), j.1 % q ≠ r0 → 3 ^ c.a j < 2 ^ (c.a j + c.d j)

/-- Cyclic rotation of a `W19GeneralMCircuitPos m` by shift `r : ℕ`. -/
def rotateMCircuitW19 {m : ℕ} (c : W19GeneralMCircuitPos m) (r : ℕ) : W19GeneralMCircuitPos m where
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

private lemma rotateMCircuitW19_rotate {m : ℕ} (c : W19GeneralMCircuitPos m) (r1 r2 : ℕ) :
    rotateMCircuitW19 (rotateMCircuitW19 c r1) r2 = rotateMCircuitW19 c ((r1 + r2) % m) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hidx : ∀ j : Fin m, (⟨((j.1 + r2) % m + r1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
      ⟨(j.1 + (r1 + r2) % m) % m, Nat.mod_lt _ hm0⟩ := by
    intro j; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
  refine w19_eq ?_ ?_ ?_
  · funext j; dsimp only [rotateMCircuitW19]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW19]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW19]; rw [hidx j]

/-- Partial ascent sum `A(c, u) = ∑_{j < u} c.a j`. -/
def partialAscentW19 {m : ℕ} (c : W19GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.a ⟨j, h⟩ else 0

/-- Partial drop sum `D(c, u) = ∑_{j < u} c.d j`. -/
def partialDropW19 {m : ℕ} (c : W19GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.d ⟨j, h⟩ else 0

/-- Partial total-step sum `S(c, u) = A(c, u) + D(c, u)`. -/
def partialStepW19 {m : ℕ} (c : W19GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  partialAscentW19 c u + partialDropW19 c u

private lemma partialAscentW19_zero {m : ℕ} (c : W19GeneralMCircuitPos m) :
    partialAscentW19 c 0 = 0 := by simp [partialAscentW19]

private lemma partialDropW19_zero {m : ℕ} (c : W19GeneralMCircuitPos m) :
    partialDropW19 c 0 = 0 := by simp [partialDropW19]

private lemma partialStepW19_zero {m : ℕ} (c : W19GeneralMCircuitPos m) :
    partialStepW19 c 0 = 0 := by simp [partialStepW19, partialAscentW19_zero, partialDropW19_zero]

private lemma partialAscentW19_succ {m : ℕ} (c : W19GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialAscentW19 c (u + 1) = partialAscentW19 c u + c.a ⟨u, hu⟩ := by
  simp only [partialAscentW19, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialDropW19_succ {m : ℕ} (c : W19GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialDropW19 c (u + 1) = partialDropW19 c u + c.d ⟨u, hu⟩ := by
  simp only [partialDropW19, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialStepW19_succ {m : ℕ} (c : W19GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialStepW19 c (u + 1) = partialStepW19 c u + (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩) := by
  unfold partialStepW19; rw [partialAscentW19_succ c hu, partialDropW19_succ c hu]; omega

private lemma partialAscentW19_full {m : ℕ} (c : W19GeneralMCircuitPos m) :
    partialAscentW19 c m = ∑ j : Fin m, c.a j := by
  unfold partialAscentW19; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialDropW19_full {m : ℕ} (c : W19GeneralMCircuitPos m) :
    partialDropW19 c m = ∑ j : Fin m, c.d j := by
  unfold partialDropW19; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialStepW19_full {m : ℕ} (c : W19GeneralMCircuitPos m) :
    partialStepW19 c m = ∑ j : Fin m, (c.a j + c.d j) := by
  unfold partialStepW19; rw [partialAscentW19_full, partialDropW19_full, Finset.sum_add_distrib]

private lemma partialAscentW19_mono {m : ℕ} (c : W19GeneralMCircuitPos m) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    partialAscentW19 c u₁ ≤ partialAscentW19 c u₂ := by
  unfold partialAscentW19; exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma rotate_bijective_w19 {m : ℕ} (hm0 : 0 < m) (r : ℕ) :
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

private lemma rotateMCircuitW19_sums {m : ℕ} (c : W19GeneralMCircuitPos m) (r : ℕ) :
    (∑ j : Fin m, (rotateMCircuitW19 c r).a j) = (∑ j : Fin m, c.a j) ∧
    (∑ j : Fin m, (rotateMCircuitW19 c r).d j) = (∑ j : Fin m, c.d j) ∧
    (∑ j : Fin m, ((rotateMCircuitW19 c r).a j + (rotateMCircuitW19 c r).d j)) =
      (∑ j : Fin m, (c.a j + c.d j)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hbij := rotate_bijective_w19 hm0 r
  exact ⟨Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)⟩

private lemma rotateMCircuitW19_nontrivial {m : ℕ} (c : W19GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW19 c) (r : ℕ) :
    IsNontrivialMCircuitW19 (rotateMCircuitW19 c r) := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨j, hj⟩ := hnt
  obtain ⟨k, hk⟩ := (rotate_bijective_w19 hm0 r).2 j
  dsimp only at hk
  refine ⟨k, ?_⟩; dsimp only [rotateMCircuitW19]; rw [hk]; exact hj

private lemma rotateMCircuitW19_expandingCount {m : ℕ} (c : W19GeneralMCircuitPos m) (r : ℕ) :
    expandingCountW19 (rotateMCircuitW19 c r) = expandingCountW19 c := by
  have hm0 : 0 < m := by have := c.hm; omega
  unfold expandingCountW19 expandingSetW19
  refine Finset.card_bij (fun j _ => (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m)) ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  · intro i _ k _ hik; exact (rotate_bijective_w19 hm0 r).1 hik
  · intro j hj
    obtain ⟨k, hk⟩ := (rotate_bijective_w19 hm0 r).2 j
    dsimp only at hk; refine ⟨k, ?_, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    dsimp only [rotateMCircuitW19]; rw [hk]; exact hj

private lemma rotateMCircuitW19_partial_rel {m : ℕ} (c : W19GeneralMCircuitPos m) (r : Fin m) :
    ∀ u : ℕ, u ≤ m →
      (r.1 + u ≤ m →
        partialAscentW19 (rotateMCircuitW19 c r.1) u + partialAscentW19 c r.1 =
          partialAscentW19 c (r.1 + u) ∧
        partialDropW19 (rotateMCircuitW19 c r.1) u + partialDropW19 c r.1 =
          partialDropW19 c (r.1 + u)) ∧
      (m ≤ r.1 + u →
        partialAscentW19 (rotateMCircuitW19 c r.1) u + partialAscentW19 c r.1 =
          (∑ j : Fin m, c.a j) + partialAscentW19 c (r.1 + u - m) ∧
        partialDropW19 (rotateMCircuitW19 c r.1) u + partialDropW19 c r.1 =
          (∑ j : Fin m, c.d j) + partialDropW19 c (r.1 + u - m)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  intro u; induction u with
  | zero =>
      intro _; refine ⟨fun _ => ?_, fun h => ?_⟩
      · simp [partialAscentW19_zero, partialDropW19_zero]
      · have := r.2; omega
  | succ u ih =>
      intro hu; have hult : u < m := by omega
      have ih' := ih (by omega)
      refine ⟨fun hle => ?_, fun hge => ?_⟩
      · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
        have hrult : r.1 + u < m := by omega
        have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
          apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
        have ha_eq : (rotateMCircuitW19 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW19]; rw [hidx]
        have hd_eq : (rotateMCircuitW19 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW19]; rw [hidx]
        constructor
        · rw [partialAscentW19_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialAscentW19_succ c hrult, ha_eq]; omega
        · rw [partialDropW19_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialDropW19_succ c hrult, hd_eq]; omega
      · by_cases heq : r.1 + u = m - 1
        · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
          have hrult : r.1 + u < m := by omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
            apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
          have ha_eq : (rotateMCircuitW19 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW19]; rw [hidx]
          have hd_eq : (rotateMCircuitW19 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW19]; rw [hidx]
          have hsub0 : r.1 + (u + 1) - m = 0 := by omega
          have hsum_m : (r.1 + u) + 1 = m := by omega
          have hfullA : partialAscentW19 c m = partialAscentW19 c (r.1 + u) + c.a ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialAscentW19 c) hsum_m.symm]; exact partialAscentW19_succ c hrult
          have hfullD : partialDropW19 c m = partialDropW19 c (r.1 + u) + c.d ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialDropW19 c) hsum_m.symm]; exact partialDropW19_succ c hrult
          constructor
          · rw [partialAscentW19_succ _ hult, hsub0, partialAscentW19_zero, add_zero, ← partialAscentW19_full c,
                hfullA, ha_eq]; omega
          · rw [partialDropW19_succ _ hult, hsub0, partialDropW19_zero, add_zero, ← partialDropW19_full c,
                hfullD, hd_eq]; omega
        · have hge' : m ≤ r.1 + u := by omega
          obtain ⟨ihA, ihD⟩ := ih'.2 hge'
          have hlt2 : r.1 + u - m < m := by have := r.2; omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u - m, hlt2⟩ := by
            apply Fin.ext; dsimp only
            calc (u + r.1) % m = ((r.1 + u - m) + m) % m := by congr 1; omega
              _ = (r.1 + u - m) % m := Nat.add_mod_right _ _
              _ = r.1 + u - m := Nat.mod_eq_of_lt hlt2
          have ha_eq : (rotateMCircuitW19 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW19]; rw [hidx]
          have hd_eq : (rotateMCircuitW19 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW19]; rw [hidx]
          have hsub_s : r.1 + (u + 1) - m = (r.1 + u - m) + 1 := by omega
          constructor
          · rw [partialAscentW19_succ _ hult, hsub_s, partialAscentW19_succ c hlt2, ha_eq]; omega
          · rw [partialDropW19_succ _ hult, hsub_s, partialDropW19_succ c hlt2, hd_eq]; omega

private lemma pure_nat_bernoulli_w19 {a b g : ℕ} (hba : b < a) (hg : 1 ≤ g) :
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
              zify [hle, hle2, le_of_lt hba] at ih ⊢; push_cast at ih ⊢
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

private lemma seven_pow_three_sub_two_le_w19 :
    ∀ a : ℕ, 1 ≤ a → 7 ^ (a - 1) * (3 ^ a - 2 ^ a) ≤ 22 ^ a - 21 ^ a := by
  intro a; induction a with
  | zero => intro h; omega
  | succ a ih =>
      intro _; cases a with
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

private lemma w19_nontrivial_r_ge_five_and_bernoulli {m : ℕ}
    (c : W19GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW19 c) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    3 ^ K < 2 ^ S ∧
    ∀ {g : ℕ}, g ∣ S → g ∣ K →
      5 ≤ K / g ∧ g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K) := by
  intro K S
  have hm0 : 0 < m := by have := c.hm; omega
  let nxt : Fin m → Fin m := fun j => ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩
  let y : Fin m → ℕ := fun j => 2 ^ c.a j * c.w j - 1
  have hy_pos : ∀ j : Fin m, 1 ≤ y j := by
    intro j; have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have h2a : 2 ≤ 2 ^ c.a j := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (c.ha_pos j)
    have := Nat.mul_le_mul h2a hw; dsimp only [y]; omega
  have hy_odd : ∀ j : Fin m, y j % 2 = 1 := by
    intro j; have h2e : 2 ∣ 2 ^ c.a j := dvd_pow_self 2 (by have := c.ha_pos j; omega)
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
    have hst := c.hstep j; change 3 ^ c.a j * c.w j - 1 = 2 ^ c.d j * y (nxt j) at hst
    rw [ha1, hw1] at hst
    have h2d : 2 ≤ 2 ^ c.d j := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ c.d j := Nat.pow_le_pow_right (by decide) (c.hd_pos j)
    have hyn1 := hy_pos (nxt j)
    have : 2 * y (nxt j) ≤ 2 ^ c.d j * y (nxt j) := Nat.mul_le_mul_right _ h2d
    omega
  have hy_ge3 : ∀ j : Fin m, 3 ≤ y j := by
    intro j; by_contra hlt; push Not at hlt
    have hy1 : y j = 1 := by have := hy_pos j; have := hy_odd j; omega
    have hall1 : ∀ t : ℕ, y ⟨(j.1 + t) % m, Nat.mod_lt _ hm0⟩ = 1 := by
      intro t; induction t with
      | zero => simpa [Nat.mod_eq_of_lt j.2] using hy1
      | succ t ih =>
          have hnxt := h1_fwd ⟨(j.1 + t) % m, Nat.mod_lt _ hm0⟩ ih; dsimp only [nxt] at hnxt
          have hmod : ((j.1 + t) % m + 1) % m = (j.1 + (t + 1)) % m := by rw [Nat.mod_add_mod, add_assoc]
          simpa only [hmod] using hnxt
    obtain ⟨j0, hj0⟩ := hnt
    have ht := hall1 ((j0.1 + m - j.1) % m)
    have hidx : (j.1 + (j0.1 + m - j.1) % m) % m = j0.1 := by
      have hj := j.2; have hj0lt := j0.2
      calc (j.1 + (j0.1 + m - j.1) % m) % m = (j.1 + (j0.1 + m - j.1)) % m := Nat.add_mod_mod _ _ _
        _ = (j0.1 + m) % m := by congr 1; omega
        _ = j0.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj0lt]
    have hfin : (⟨(j.1 + (j0.1 + m - j.1) % m) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j0 := Fin.ext hidx
    rw [hfin] at ht; dsimp only [y] at ht
    have hw : 1 ≤ c.w j0 := by have := c.hw_odd j0; omega
    have h2a : 2 ≤ 2 ^ c.a j0 := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ c.a j0 := Nat.pow_le_pow_right (by decide) (c.ha_pos j0)
    have := Nat.mul_le_mul h2a hw; omega
  have hy_ge7 : ∀ j : Fin m, 7 ≤ y j := by
    intro j; by_contra hlt; push Not at hlt
    have hge3 := hy_ge3 j; have hodd := hy_odd j; have hw_odd := c.hw_odd j
    have hst := c.hstep j; change 3 ^ c.a j * c.w j - 1 = 2 ^ c.d j * y (nxt j) at hst
    have hyn3 := hy_ge3 (nxt j); have hyn_odd := hy_odd (nxt j)
    have hcase : y j = 3 ∨ y j = 5 := by omega
    rcases hcase with hy3 | hy5
    · dsimp only [y] at hy3; have hw : 1 ≤ c.w j := by omega
      have h2a : 2 ≤ 2 ^ c.a j := calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (c.ha_pos j)
      have h4 : 2 ^ c.a j * c.w j = 4 := by have := Nat.mul_le_mul h2a hw; omega
      have hw1 : c.w j = 1 := by
        by_contra h; have hw3 : 3 ≤ c.w j := by omega
        have := Nat.mul_le_mul h2a hw3; omega
      have ha2 : c.a j = 2 := by
        rw [hw1, mul_one] at h4; have ha1 := c.ha_pos j; by_contra h
        rcases lt_or_gt_of_ne h with hlt2 | hgt2
        · have : c.a j = 1 := by omega
          rw [this] at h4; norm_num at h4
        · have : 8 ≤ 2 ^ c.a j := calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      rw [ha2, hw1] at hst; norm_num at hst
      have hdiv8 : y (nxt j) ∣ 8 := ⟨2 ^ c.d j, by rw [mul_comm]; exact hst⟩
      have hle8 : y (nxt j) ≤ 8 := Nat.le_of_dvd (by decide) hdiv8
      interval_cases hyn : y (nxt j) <;> omega
    · dsimp only [y] at hy5; have hw : 1 ≤ c.w j := by omega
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
      rw [ha1, hw3] at hst; norm_num at hst
      have hdiv8 : y (nxt j) ∣ 8 := ⟨2 ^ c.d j, by rw [mul_comm]; exact hst⟩
      have hle8 : y (nxt j) ≤ 8 := Nat.le_of_dvd (by decide) hdiv8
      interval_cases hyn : y (nxt j) <;> omega
  have hstep_lt : ∀ j : Fin m, 3 ^ c.a j * y j < 2 ^ (c.a j + c.d j) * y (nxt j) := by
    intro j; have hst := c.hstep j; have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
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
    intro j; have hst := c.hstep j; have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have hy7 : 7 ≤ y j := hy_ge7 j
    have h1 : 1 ≤ 2 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have h2 : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have h23 : 2 ^ c.a j ≤ 3 ^ c.a j := Nat.pow_le_pow_left (by decide) _
    have h21 : 21 ^ c.a j ≤ 22 ^ c.a j := Nat.pow_le_pow_left (by decide) _
    have hmul : 2 ^ (c.a j + c.d j) * y (nxt j) = 3 ^ c.a j * y j + (3 ^ c.a j - 2 ^ c.a j) := by
      have heq : 2 ^ (c.a j + c.d j) * y (nxt j) = 2 ^ c.a j * (3 ^ c.a j * c.w j - 1) := by
        dsimp only [y, nxt]; rw [hst, pow_add]; ring
      rw [heq]; dsimp only [y]; zify [h1, h2, h23]; ring
    rw [hmul, mul_add]
    have h7ind := seven_pow_three_sub_two_le_w19 (c.a j) (c.ha_pos j)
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
    rw [h21_eq]; zify [h21] at hterm2 ⊢; linarith
  have hy_prod : (∏ j : Fin m, y (nxt j)) = ∏ j : Fin m, y j :=
    Fintype.prod_bijective nxt (rotate_bijective_w19 hm0 1) _ _ (fun _ => rfl)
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
    exact Nat.le_of_mul_le_mul_right hprod_le (Finset.prod_pos (fun j _ => hy_pos j))
  refine ⟨h3lt, ?_⟩
  intro g hgS hgK
  have hK1 : 1 ≤ K := le_trans (c.ha_pos j0)
    (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0))
  set r := K / g; set s := S / g
  have hK_eq : g * r = K := Nat.mul_div_cancel' hgK
  have hS_eq : g * s = S := Nat.mul_div_cancel' hgS
  have hg1 : 1 ≤ g := by
    by_contra h; push Not at h; have : g = 0 := by omega
    rw [this, zero_mul] at hK_eq; omega
  have h3r_lt : 3 ^ r < 2 ^ s := by
    have hpow : (3 ^ r) ^ g < (2 ^ s) ^ g := by
      rw [← pow_mul, ← pow_mul, mul_comm r g, mul_comm s g, hK_eq, hS_eq]; exact h3lt
    exact (Nat.pow_lt_pow_iff_left (by omega : g ≠ 0)).mp hpow
  have h7r_le : 7 ^ r * 2 ^ s ≤ 22 ^ r := by
    have hpow : (7 ^ r * 2 ^ s) ^ g ≤ (22 ^ r) ^ g := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm r g, mul_comm s g, hK_eq, hS_eq]; exact h7_22
    exact (Nat.pow_le_pow_iff_left (by omega : g ≠ 0)).mp hpow
  have hr5 : 5 ≤ r := by
    by_contra h; push Not at h
    interval_cases r
    · omega
    · have hs2 : 2 ≤ s := by by_contra hlt; push Not at hlt; interval_cases s <;> norm_num at h3r_lt
      have := Nat.mul_le_mul_left (7 ^ 1) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs2); omega
    · have hs4 : 4 ≤ s := by by_contra hlt; push Not at hlt; interval_cases s <;> norm_num at h3r_lt
      have := Nat.mul_le_mul_left (7 ^ 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs4); omega
    · have hs5 : 5 ≤ s := by by_contra hlt; push Not at hlt; interval_cases s <;> norm_num at h3r_lt
      have := Nat.mul_le_mul_left (7 ^ 3) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs5); omega
    · have hs7 : 7 ≤ s := by by_contra hlt; push Not at hlt; interval_cases s <;> norm_num at h3r_lt
      have := Nat.mul_le_mul_left (7 ^ 4) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs7); omega
  have hbern := pure_nat_bernoulli_w19 h3r_lt hg1
  rw [← pow_mul, ← pow_mul, mul_comm s g, mul_comm r g, hS_eq, hK_eq] at hbern
  exact ⟨hr5, hbern⟩

private lemma log3_div_log2_sharp_bounds_w19 :
    (84 : ℝ) / 53 < Real.log 3 / Real.log 2 ∧
    Real.log 3 / Real.log 2 < (485 : ℝ) / 306 ∧
    Real.log 3 / Real.log 2 < (1539 : ℝ) / 971 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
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
  · rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
    have hpow : (3 : ℝ) ^ (971 : ℕ) < (2 : ℝ) ^ (1539 : ℕ) := by
      have hnum : (2 : ℝ) * ((3 : ℝ) * (((3 : ℝ) ^ (194 : ℕ)) ^ (5 : ℕ))) <
          (((2 : ℝ) ^ (220 : ℕ)) ^ (7 : ℕ)) := by norm_num
      have h3eq : (3 : ℝ) * (((3 : ℝ) ^ (194 : ℕ)) ^ (5 : ℕ)) = (3 : ℝ) ^ (971 : ℕ) := by
        rw [← pow_mul, ← pow_succ']
      have h2eq : (((2 : ℝ) ^ (220 : ℕ)) ^ (7 : ℕ)) = (2 : ℝ) * (2 : ℝ) ^ (1539 : ℕ) := by
        rw [← pow_mul, ← pow_succ']
      rw [h3eq, h2eq] at hnum; exact lt_of_mul_lt_mul_left hnum (by norm_num)
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith

private lemma L_le_r_x_of_243_w19 {m K S g : ℕ} (hm : 1 ≤ m)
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
      calc (g : ℝ) * ((m : ℝ) * (2 : ℝ) ^ S) = (m : ℝ) * ((g : ℝ) * (2 : ℝ) ^ S) := by ring
        _ ≤ (m : ℝ) * (((3 : ℝ) ^ r + (g : ℝ)) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K)) :=
            mul_le_mul_of_nonneg_left hbern_r (Nat.cast_nonneg m)
        _ = ((m : ℝ) * ((3 : ℝ) ^ r + (g : ℝ))) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by ring
        _ ≤ ((g : ℝ) * (3 : ℝ) ^ r) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := mul_le_mul_of_nonneg_right hm_r hsub_nn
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

private lemma L_lt_rx_minus_frac_w19 {m K S g p q : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (h3lt : 3 ^ K < 2 ^ S)
    (hbern : g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K))
    (hfrac_pow : (((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ (K / g)) ^ q) * (2 : ℝ) ^ p < 1) :
    Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2 <
      ((K / g : ℕ) : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ) / (q : ℝ) := by
  set r := K / g
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
    have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
    linarith
  have hle_bernoulli : (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤
      (3 : ℝ) ^ r * ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) := by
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
    have hid : (m : ℝ) * ((3 : ℝ) ^ r / (g : ℝ) + 1) =
        (3 : ℝ) ^ r * ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) := by field_simp
    calc (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
      _ ≤ (m : ℝ) * (((3 : ℝ) ^ r / (g : ℝ) + 1) * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) := hmul
      _ = ((m : ℝ) * ((3 : ℝ) ^ r / (g : ℝ) + 1)) * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by ring
      _ = (3 : ℝ) ^ r * ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by rw [hid]
  set α := (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r
  have hα_pos : 0 < α := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  have hlog_α : Real.log α < -((p : ℝ) / (q : ℝ)) * Real.log 2 := by
    have hlog := Real.log_lt_log (by positivity) hfrac_pow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_one] at hlog
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hlt_q : (q : ℝ) * Real.log α < -((p : ℝ) * Real.log 2) := by linarith
    have hdiv_q := div_lt_div_of_pos_right hlt_q hq_pos
    have hL_q : ((q : ℝ) * Real.log α) / (q : ℝ) = Real.log α := by field_simp
    have hR_q : (-((p : ℝ) * Real.log 2)) / (q : ℝ) = -((p : ℝ) / (q : ℝ)) * Real.log 2 := by field_simp
    rwa [hL_q, hR_q] at hdiv_q
  change (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤ (3 : ℝ) ^ r * α at hle_bernoulli
  have hlog_main := Real.log_le_log (by positivity) hle_bernoulli
  rw [Real.log_mul (by positivity) (ne_of_gt hα_pos), Real.log_pow] at hlog_main
  have hlt : Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) <
      (r : ℝ) * Real.log 3 - ((p : ℝ) / (q : ℝ)) * Real.log 2 := by linarith
  have hdiv := div_lt_div_of_pos_right hlt hlog2_pos
  have hRHS : ((r : ℝ) * Real.log 3 - ((p : ℝ) / (q : ℝ)) * Real.log 2) / Real.log 2 =
      (r : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ) / (q : ℝ) := by field_simp
  rwa [hRHS] at hdiv

private lemma w19_X0_exact_sum {m : ℕ} (c : W19GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) =
      ∑ j ∈ Finset.range m,
        2 ^ (partialAscentW19 c (j + 1) + partialDropW19 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW19 c (j + 1)) := by
  intro hm0 K S
  let X : ℕ → ℕ := fun k =>
    2 ^ c.a ⟨k % m, Nat.mod_lt _ hm0⟩ * c.w ⟨k % m, Nat.mod_lt _ hm0⟩
  have hstepX : ∀ k : ℕ, (hk : k < m) →
      2 ^ (c.a ⟨k, hk⟩ + c.d ⟨k, hk⟩) * X (k + 1) =
        3 ^ c.a ⟨k, hk⟩ * X k + 2 ^ c.a ⟨k, hk⟩ * (2 ^ c.d ⟨k, hk⟩ - 1) := by
    intro k hk; have hst := c.hstep ⟨k, hk⟩; dsimp only at hst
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
    zify [h3pos, h2pos, h2d] at hst ⊢; rw [pow_add]
    have hmul : (2 : ℤ) ^ c.a ⟨k, hk⟩ * ((3 : ℤ) ^ c.a ⟨k, hk⟩ * (c.w ⟨k, hk⟩ : ℤ) - 1) =
        (2 : ℤ) ^ c.a ⟨k, hk⟩ * ((2 : ℤ) ^ c.d ⟨k, hk⟩ *
          ((2 : ℤ) ^ c.a ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ *
            (c.w ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ : ℤ) - 1)) := by rw [hst]
    linarith
  have hrec : ∀ k : ℕ, k ≤ m →
      2 ^ (partialAscentW19 c k + partialDropW19 c k) * X k =
        3 ^ partialAscentW19 c k * X 0 +
          ∑ j ∈ Finset.range k,
            2 ^ (partialAscentW19 c (j + 1) + partialDropW19 c j) *
              (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
              3 ^ (partialAscentW19 c k - partialAscentW19 c (j + 1)) := by
    intro k; induction k with
    | zero => intro _; simp [partialAscentW19_zero, partialDropW19_zero]
    | succ k ih =>
        intro hk; have hlt : k < m := by omega
        have ih' := ih (by omega); have hst := hstepX k hlt
        rw [partialAscentW19_succ c hlt, partialDropW19_succ c hlt]
        have hpow_l : 2 ^ (partialAscentW19 c k + c.a ⟨k, hlt⟩ + (partialDropW19 c k + c.d ⟨k, hlt⟩)) * X (k + 1) =
            2 ^ (partialAscentW19 c k + partialDropW19 c k) * (2 ^ (c.a ⟨k, hlt⟩ + c.d ⟨k, hlt⟩) * X (k + 1)) := by
          conv_rhs => rw [← mul_assoc, ← pow_add]
          congr 1; exact congrArg (fun e => (2 : ℕ) ^ e) (by omega)
        rw [hpow_l, hst, mul_add]
        have h1 : 2 ^ (partialAscentW19 c k + partialDropW19 c k) * (3 ^ c.a ⟨k, hlt⟩ * X k) =
            3 ^ c.a ⟨k, hlt⟩ * (2 ^ (partialAscentW19 c k + partialDropW19 c k) * X k) := by ring
        rw [h1, ih', mul_add, ← mul_assoc, ← pow_add, add_comm (c.a ⟨k, hlt⟩), Finset.mul_sum]
        rw [Finset.sum_range_succ, add_assoc]
        congr 1
        rw [partialAscentW19_succ c hlt, Nat.sub_self, pow_zero, mul_one]; simp only [hlt, ↓reduceDIte]
        congr 1
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt : j < k := Finset.mem_range.mp hj
          have hle : partialAscentW19 c (j + 1) ≤ partialAscentW19 c k := partialAscentW19_mono c (by omega)
          have hsub : partialAscentW19 c k + c.a ⟨k, hlt⟩ - partialAscentW19 c (j + 1) =
              (partialAscentW19 c k - partialAscentW19 c (j + 1)) + c.a ⟨k, hlt⟩ := by omega
          rw [hsub, pow_add]; ring
        · rw [← mul_assoc, ← pow_add,
              show partialAscentW19 c k + partialDropW19 c k + c.a ⟨k, hlt⟩ =
                partialAscentW19 c k + c.a ⟨k, hlt⟩ + partialDropW19 c k by omega]
  have hm_eq := hrec m (le_refl m)
  have hAm : partialAscentW19 c m = K := partialAscentW19_full c
  have hDm : partialDropW19 c m = ∑ j : Fin m, c.d j := partialDropW19_full c
  have hADm : partialAscentW19 c m + partialDropW19 c m = S := by rw [hAm, hDm, ← Finset.sum_add_distrib]
  have hXm : X m = X 0 := by dsimp only [X]; simp
  rw [hADm, hAm, hXm] at hm_eq
  have h3lt : 3 ^ K < 2 ^ S := by
    let nxt : Fin m → Fin m := fun j => ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩
    let y : Fin m → ℕ := fun j => 2 ^ c.a j * c.w j - 1
    have hy_pos : ∀ j : Fin m, 0 < y j := by
      intro j; have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
      have h2 : 2 ≤ 2 ^ c.a j := calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (c.ha_pos j)
      have := Nat.mul_le_mul h2 hw; dsimp only [y]; omega
    have hstep_lt : ∀ j : Fin m, 3 ^ c.a j * y j < 2 ^ (c.a j + c.d j) * y (nxt j) := by
      intro j; have hst := c.hstep j; have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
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
      Fintype.prod_bijective nxt (rotate_bijective_w19 hm0 1) _ _ (fun _ => rfl)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  have hle : 3 ^ K * X 0 ≤ 2 ^ S * X 0 := Nat.mul_le_mul_right _ (le_of_lt h3lt)
  have hX0_val : X 0 = 2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩ := by dsimp only [X]; simp [Nat.zero_mod]
  rw [← hX0_val, Nat.sub_mul]; omega

private lemma w19_X0_strict_lt_sum {m : ℕ} (c : W19GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW19 c (j + 1) * 3 ^ (K - partialAscentW19 c (j + 1)) := by
  intro hm0 K S
  have hX0 := w19_X0_exact_sum c
  have hw0 : 1 ≤ c.w ⟨0, hm0⟩ := by have := c.hw_odd ⟨0, hm0⟩; omega
  have hle1 : (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ ≤ (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) := by
    rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hw0
  have hsum_lt : (∑ j ∈ Finset.range m,
        2 ^ (partialAscentW19 c (j + 1) + partialDropW19 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW19 c (j + 1))) <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW19 c (j + 1) * 3 ^ (K - partialAscentW19 c (j + 1)) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hm0⟩ (fun j hj => ?_)
    have hjlt : j < m := Finset.mem_range.mp hj; simp only [hjlt, ↓reduceDIte]
    have hbm : 2 ^ c.d ⟨j, hjlt⟩ - 1 < 2 ^ c.d ⟨j, hjlt⟩ := by
      have := Nat.one_le_pow (c.d ⟨j, hjlt⟩) 2 (by decide); omega
    have h1 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hbm (by positivity : 0 < 2 ^ (partialAscentW19 c (j + 1) + partialDropW19 c j)))
      (by positivity : 0 < 3 ^ (K - partialAscentW19 c (j + 1)))
    have h2 : 2 ^ (partialAscentW19 c (j + 1) + partialDropW19 c j) * 2 ^ c.d ⟨j, hjlt⟩ =
        2 ^ partialStepW19 c (j + 1) := by
      rw [← pow_add]; congr 1; unfold partialStepW19; rw [partialDropW19_succ c hjlt]; omega
    rwa [h2] at h1
  exact lt_of_le_of_lt (le_trans hle1 (le_of_eq hX0)) hsum_lt

private noncomputable def prefixRatioW19 {m : ℕ} (c : W19GeneralMCircuitPos m) (u : ℕ) : ℝ :=
  (3 : ℝ) ^ partialAscentW19 c u / (2 : ℝ) ^ partialStepW19 c u

private lemma prefixRatioW19_pos {m : ℕ} (c : W19GeneralMCircuitPos m) (u : ℕ) :
    0 < prefixRatioW19 c u := by unfold prefixRatioW19; positivity

private lemma prefixRatioW19_zero {m : ℕ} (c : W19GeneralMCircuitPos m) :
    prefixRatioW19 c 0 = 1 := by simp [prefixRatioW19, partialAscentW19_zero, partialStepW19_zero]

private lemma prefixRatioW19_succ {m : ℕ} (c : W19GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    prefixRatioW19 c (u + 1) =
      prefixRatioW19 c u * ((3 : ℝ) ^ c.a ⟨u, hu⟩ / (2 : ℝ) ^ (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩)) := by
  unfold prefixRatioW19; rw [partialAscentW19_succ c hu, partialStepW19_succ c hu, pow_add, pow_add]; ring

private lemma prefixRatioW19_full_lt_one {m : ℕ} (c : W19GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW19 c) : prefixRatioW19 c m < 1 := by
  have h3lt := (w19_nontrivial_r_ge_five_and_bernoulli c hnt).1
  unfold prefixRatioW19; rw [partialAscentW19_full, partialStepW19_full, div_lt_one (by positivity)]
  exact_mod_cast h3lt

private noncomputable def blockRatioW19 {m : ℕ} (c : W19GeneralMCircuitPos m) (j : Fin m) : ℝ :=
  (3 : ℝ) ^ c.a j / (2 : ℝ) ^ (c.a j + c.d j)

private lemma blockRatioW19_pos {m : ℕ} (c : W19GeneralMCircuitPos m) (j : Fin m) :
    0 < blockRatioW19 c j := by unfold blockRatioW19; positivity

private lemma prefixRatioW19_eq_prod {m : ℕ} (c : W19GeneralMCircuitPos m) {u : ℕ} (hu : u ≤ m) :
    prefixRatioW19 c u = ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW19 c j := by
  induction u with
  | zero => simp [prefixRatioW19_zero]
  | succ u ih =>
      have hlt : u < m := by omega
      rw [prefixRatioW19_succ c hlt, ih (by omega)]
      have hset : Finset.univ.filter (fun j : Fin m => j.1 < u + 1) =
          insert ⟨u, hlt⟩ (Finset.univ.filter (fun j : Fin m => j.1 < u)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨u, hlt⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => j.1 < u) := by simp
      rw [hset, Finset.prod_insert hnotmem, mul_comm]; rfl

private lemma prod_le_one_real_w19 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s); have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma one_le_prod_real_w19 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs1 := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma prod_le_prod_subset_one_le_real_w19 {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) (f : α → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0
  have hd1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real_w19 (t \ s) f (fun i hi => by
    have := Finset.mem_sdiff.mp hi; exact h1 i this.1 this.2)
  nlinarith

private lemma exists_min_prefix_suffix_le_one_w19 {m : ℕ} (c : W19GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW19 c) :
    ∃ rstar : Fin m, ∀ s : ℕ, s ≤ m →
      prefixRatioW19 (rotateMCircuitW19 c rstar.1) m ≤ prefixRatioW19 (rotateMCircuitW19 c rstar.1) s := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨rstar, _, hr_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin m => prefixRatioW19 c j.1) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  refine ⟨rstar, ?_⟩
  set c' := rotateMCircuitW19 c rstar.1
  have hrel := rotateMCircuitW19_partial_rel c rstar
  have hPm_eq : prefixRatioW19 c' m = prefixRatioW19 c m := by
    unfold prefixRatioW19
    rw [partialAscentW19_full, partialStepW19_full, partialAscentW19_full, partialStepW19_full,
        (rotateMCircuitW19_sums c rstar.1).1, (rotateMCircuitW19_sums c rstar.1).2.2]
  have hPm_lt : prefixRatioW19 c m < 1 := prefixRatioW19_full_lt_one c hnt
  intro s hs
  by_cases hsm : s = m
  · rw [hsm]
  · by_cases hlt : rstar.1 + s < m
    · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_lt hlt)
      change partialAscentW19 c' s + partialAscentW19 c rstar.1 = partialAscentW19 c (rstar.1 + s) at hA
      change partialDropW19 c' s + partialDropW19 c rstar.1 = partialDropW19 c (rstar.1 + s) at hD
      have hS : partialStepW19 c' s + partialStepW19 c rstar.1 = partialStepW19 c (rstar.1 + s) := by
        unfold partialStepW19; omega
      have hmin := hr_min ⟨rstar.1 + s, hlt⟩ (Finset.mem_univ _)
      have hmul : prefixRatioW19 c' s * prefixRatioW19 c rstar.1 = prefixRatioW19 c (rstar.1 + s) := by
        unfold prefixRatioW19; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have hpos := prefixRatioW19_pos c rstar.1
      have h1le : 1 ≤ prefixRatioW19 c' s := by nlinarith
      linarith
    · by_cases heq : rstar.1 + s = m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_eq heq)
        change partialAscentW19 c' s + partialAscentW19 c rstar.1 = partialAscentW19 c (rstar.1 + s) at hA
        change partialDropW19 c' s + partialDropW19 c rstar.1 = partialDropW19 c (rstar.1 + s) at hD
        rw [heq] at hA hD
        have hS : partialStepW19 c' s + partialStepW19 c rstar.1 = partialStepW19 c m := by
          unfold partialStepW19; omega
        have hmul : prefixRatioW19 c' s * prefixRatioW19 c rstar.1 = prefixRatioW19 c m := by
          unfold prefixRatioW19; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hmin0 := hr_min ⟨0, hm0⟩ (Finset.mem_univ _)
        rw [prefixRatioW19_zero] at hmin0
        have hpos_s := prefixRatioW19_pos c' s
        rw [hPm_eq, ← hmul]; nlinarith
      · have hgt : m < rstar.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 (le_of_lt hgt)
        change partialAscentW19 c' s + partialAscentW19 c rstar.1 =
          (∑ j : Fin m, c.a j) + partialAscentW19 c (rstar.1 + s - m) at hA
        change partialDropW19 c' s + partialDropW19 c rstar.1 =
          (∑ j : Fin m, c.d j) + partialDropW19 c (rstar.1 + s - m) at hD
        have hS : partialStepW19 c' s + partialStepW19 c rstar.1 =
            (∑ j : Fin m, (c.a j + c.d j)) + partialStepW19 c (rstar.1 + s - m) := by
          unfold partialStepW19; rw [Finset.sum_add_distrib]; omega
        have hlt2 : rstar.1 + s - m < m := by have := rstar.2; omega
        have hmin := hr_min ⟨rstar.1 + s - m, hlt2⟩ (Finset.mem_univ _)
        have hmul : prefixRatioW19 c' s * prefixRatioW19 c rstar.1 =
            prefixRatioW19 c m * prefixRatioW19 c (rstar.1 + s - m) := by
          unfold prefixRatioW19
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW19_full, partialStepW19_full, hA, hS]
        have hpos2 := prefixRatioW19_pos c (rstar.1 + s - m)
        have hpos_s := prefixRatioW19_pos c' s
        rw [hPm_eq]; nlinarith

private lemma exists_raney_boundary_suffix_le_one_w19 {m : ℕ} (c : W19GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW19 c) :
    have hm0 : 0 < m := by have := c.hm; omega
    ∃ r0 : Fin m,
      (∀ s : ℕ, s ≤ m →
        prefixRatioW19 (rotateMCircuitW19 c r0.1) m ≤ prefixRatioW19 (rotateMCircuitW19 c r0.1) s) ∧
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW19 (rotateMCircuitW19 c r0.1) ∧
      ((expandingSetW19 c).Nonempty → ⟨0, hm0⟩ ∈ expandingSetW19 (rotateMCircuitW19 c r0.1)) := by
  intro hm0
  have hlast_of_suf : ∀ (c' : W19GeneralMCircuitPos m),
      (∀ s : ℕ, s ≤ m → prefixRatioW19 c' m ≤ prefixRatioW19 c' s) →
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW19 c' := by
    intro c' hsuf hmem
    have hle := hsuf (m - 1) (by omega)
    have hsucc := prefixRatioW19_succ c' (by omega : m - 1 < m)
    have hmeq : m - 1 + 1 = m := by omega
    rw [hmeq] at hsucc
    have hpos := prefixRatioW19_pos c' (m - 1)
    have hRle1 : (3 : ℝ) ^ c'.a ⟨m - 1, by omega⟩ / (2 : ℝ) ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) ≤ 1 := by
      nlinarith
    rw [div_le_one (by positivity)] at hRle1
    have h3le2 : 3 ^ c'.a ⟨m - 1, by omega⟩ ≤ 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by
      exact_mod_cast hRle1
    simp only [expandingSetW19, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have heq : 3 ^ c'.a ⟨m - 1, by omega⟩ = 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by omega
    have hodd : 3 ^ c'.a ⟨m - 1, by omega⟩ % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have heven : 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) % 2 = 0 := by
      have := dvd_pow_self 2 (by have := c'.ha_pos ⟨m - 1, by omega⟩; omega : c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩ ≠ 0)
      omega
    omega
  obtain ⟨rstar, hsuf1⟩ := exists_min_prefix_suffix_le_one_w19 c hnt
  by_cases hne : (expandingSetW19 c).Nonempty
  · set c1 := rotateMCircuitW19 c rstar.1
    have hcard_eq : (expandingSetW19 c1).card = (expandingSetW19 c).card :=
      rotateMCircuitW19_expandingCount c rstar.1
    have hne1 : (expandingSetW19 c1).Nonempty := Finset.card_pos.mp (by rw [hcard_eq]; exact Finset.card_pos.mpr hne)
    obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image (expandingSetW19 c1) (fun j : Fin m => j.1) hne1
    have hlt_contr : ∀ i : Fin m, i.1 < j0.1 → blockRatioW19 c1 i ≤ 1 := by
      intro i hi; have hnot : i ∉ expandingSetW19 c1 := by intro hmem; have := hj0_min i hmem; omega
      simp only [expandingSetW19, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      unfold blockRatioW19; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot)
    have hpre_le : ∀ u : ℕ, u ≤ j0.1 → prefixRatioW19 c1 j0.1 ≤ prefixRatioW19 c1 u := by
      intro u hu; have hj0m : j0.1 ≤ m := le_of_lt j0.2
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < u))
          (Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : Finset.univ.filter (fun j : Fin m => j.1 < j0.1) =
          Finset.univ.filter (fun j : Fin m => j.1 < u) ∪
            Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      rw [prefixRatioW19_eq_prod c1 hj0m, prefixRatioW19_eq_prod c1 (le_trans hu hj0m),
          hunion, Finset.prod_union hdisj]
      have hpos : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW19 c1 j :=
        Finset.prod_nonneg (fun j _ => le_of_lt (blockRatioW19_pos c1 j))
      have hle1 : (∏ j ∈ Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1), blockRatioW19 c1 j) ≤ 1 :=
        prod_le_one_real_w19 _ _ (fun j _ => le_of_lt (blockRatioW19_pos c1 j))
          (fun j hj => hlt_contr j (Finset.mem_filter.mp hj).2.2)
      nlinarith
    set r0 : Fin m := ⟨(rstar.1 + j0.1) % m, Nat.mod_lt _ hm0⟩
    set c2 := rotateMCircuitW19 c1 j0.1
    have hc2_eq : c2 = rotateMCircuitW19 c r0.1 := rotateMCircuitW19_rotate c rstar.1 j0.1
    have hsuf2 : ∀ s : ℕ, s ≤ m → prefixRatioW19 c2 m ≤ prefixRatioW19 c2 s := by
      have hrel := rotateMCircuitW19_partial_rel c1 j0
      have hPm_eq : prefixRatioW19 c2 m = prefixRatioW19 c1 m := by
        unfold prefixRatioW19
        rw [partialAscentW19_full, partialStepW19_full, partialAscentW19_full, partialStepW19_full,
            (rotateMCircuitW19_sums c1 j0.1).1, (rotateMCircuitW19_sums c1 j0.1).2.2]
      have hP0_le1 : prefixRatioW19 c1 j0.1 ≤ 1 := by
        have := hpre_le 0 (Nat.zero_le _); rwa [prefixRatioW19_zero] at this
      have hPj0_pos := prefixRatioW19_pos c1 j0.1
      have hPm_pos := prefixRatioW19_pos c1 m
      intro s hs
      by_cases hle : j0.1 + s ≤ m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 hle
        change partialAscentW19 c2 s + partialAscentW19 c1 j0.1 = partialAscentW19 c1 (j0.1 + s) at hA
        change partialDropW19 c2 s + partialDropW19 c1 j0.1 = partialDropW19 c1 (j0.1 + s) at hD
        have hS : partialStepW19 c2 s + partialStepW19 c1 j0.1 = partialStepW19 c1 (j0.1 + s) := by
          unfold partialStepW19; omega
        have hmul : prefixRatioW19 c2 s * prefixRatioW19 c1 j0.1 = prefixRatioW19 c1 (j0.1 + s) := by
          unfold prefixRatioW19; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hsuf_js := hsuf1 (j0.1 + s) hle
        rw [hPm_eq]; nlinarith
      · have hgt : m ≤ j0.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 hgt
        change partialAscentW19 c2 s + partialAscentW19 c1 j0.1 =
          (∑ j : Fin m, c1.a j) + partialAscentW19 c1 (j0.1 + s - m) at hA
        change partialDropW19 c2 s + partialDropW19 c1 j0.1 =
          (∑ j : Fin m, c1.d j) + partialDropW19 c1 (j0.1 + s - m) at hD
        have hS : partialStepW19 c2 s + partialStepW19 c1 j0.1 =
            (∑ j : Fin m, (c1.a j + c1.d j)) + partialStepW19 c1 (j0.1 + s - m) := by
          unfold partialStepW19; rw [Finset.sum_add_distrib]; omega
        have hmul : prefixRatioW19 c2 s * prefixRatioW19 c1 j0.1 =
            prefixRatioW19 c1 m * prefixRatioW19 c1 (j0.1 + s - m) := by
          unfold prefixRatioW19
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW19_full, partialStepW19_full, hA, hS]
        have hpu := hpre_le (j0.1 + s - m) (by omega)
        rw [hPm_eq]; nlinarith
    refine ⟨r0, by rw [← hc2_eq]; exact hsuf2, by rw [← hc2_eq]; exact hlast_of_suf c2 hsuf2, ?_⟩
    intro _; rw [← hc2_eq]
    simp only [expandingSetW19, Finset.mem_filter, Finset.mem_univ, true_and] at hj0_mem ⊢
    dsimp only [c2, rotateMCircuitW19]
    have hidx : (⟨(0 + j0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j0 :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt j0.2)
    rw [hidx]; exact hj0_mem
  · exact ⟨rstar, hsuf1, hlast_of_suf _ hsuf1, fun h => absurd h hne⟩

private lemma interval_prod_le_expanding_prefix_w19 {m : ℕ} (c : W19GeneralMCircuitPos m)
    {s k : ℕ} (hsk : s ≤ k) (hkm : k ≤ m) :
    prefixRatioW19 c k / prefixRatioW19 c s ≤
      ∏ j ∈ (expandingSetW19 c).filter (fun j : Fin m => j.1 < k), blockRatioW19 c j := by
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < s))
      (Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Finset.univ.filter (fun j : Fin m => j.1 < k) =
      Finset.univ.filter (fun j : Fin m => j.1 < s) ∪
        Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdiv : prefixRatioW19 c k / prefixRatioW19 c s =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k), blockRatioW19 c j := by
    rw [prefixRatioW19_eq_prod c hkm, prefixRatioW19_eq_prod c (le_trans hsk hkm),
        hunion, Finset.prod_union hdisj, mul_div_cancel_left₀ _
          (ne_of_gt (Finset.prod_pos (fun j _ => blockRatioW19_pos c j)))]
  rw [hdiv]
  set I := Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)
  set I_E := I.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)
  set I_C := I.filter (fun j => ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j))
  have hsplit : (∏ j ∈ I, blockRatioW19 c j) = (∏ j ∈ I_E, blockRatioW19 c j) * (∏ j ∈ I_C, blockRatioW19 c j) :=
    (Finset.prod_filter_mul_prod_filter_not I (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) (blockRatioW19 c)).symm
  rw [hsplit]
  have hC_le1 : (∏ j ∈ I_C, blockRatioW19 c j) ≤ 1 :=
    prod_le_one_real_w19 I_C (blockRatioW19 c) (fun j _ => le_of_lt (blockRatioW19_pos c j)) (fun j hj => by
      have hnot : ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) := (Finset.mem_filter.mp hj).2
      unfold blockRatioW19; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot))
  have hsub : I_E ⊆ (expandingSetW19 c).filter (fun j : Fin m => j.1 < k) := by
    intro j hj; simp only [I_E, I, expandingSetW19, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.2, hj.1.2⟩
  have hE_le : (∏ j ∈ I_E, blockRatioW19 c j) ≤
      ∏ j ∈ (expandingSetW19 c).filter (fun j : Fin m => j.1 < k), blockRatioW19 c j :=
    prod_le_prod_subset_one_le_real_w19 hsub (blockRatioW19 c) (fun j _ => le_of_lt (blockRatioW19_pos c j))
      (fun j hj _ => by
        have hexp : 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j := by
          simp only [expandingSetW19, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj.1
        unfold blockRatioW19; rw [one_le_div (by positivity)]; exact_mod_cast hexp)
  have hIE_pos : 0 < ∏ j ∈ I_E, blockRatioW19 c j := Finset.prod_pos (fun j _ => blockRatioW19_pos c j)
  calc (∏ j ∈ I_E, blockRatioW19 c j) * (∏ j ∈ I_C, blockRatioW19 c j)
      ≤ (∏ j ∈ I_E, blockRatioW19 c j) * 1 := mul_le_mul_of_nonneg_left hC_le1 (le_of_lt hIE_pos)
    _ = ∏ j ∈ I_E, blockRatioW19 c j := mul_one _
    _ ≤ ∏ j ∈ (expandingSetW19 c).filter (fun j : Fin m => j.1 < k), blockRatioW19 c j := hE_le

private lemma universal_master_block_log_bound_w19 {m : ℕ} (c : W19GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW19 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW19 c m ≤ prefixRatioW19 c s)
    (k : Fin m) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    let Elt := (expandingSetW19 c).filter (fun j : Fin m => j.1 < k.1)
    (c.a k : ℝ) < L + (x - 1) * (∑ j ∈ Elt, (c.a j : ℝ)) := by
  intro K S x L Elt
  have hm0 : 0 < m := by have := c.hm; omega
  have h3lt := (w19_nontrivial_r_ge_five_and_bernoulli c hnt).1
  set ck := rotateMCircuitW19 c k.1
  have hsum_ck := rotateMCircuitW19_sums c k.1
  have hX0 := w19_X0_strict_lt_sum ck; dsimp only at hX0; rw [hsum_ck.1, hsum_ck.2.2] at hX0
  have ha_eq : ck.a ⟨0, hm0⟩ = c.a k := by
    dsimp only [ck, rotateMCircuitW19]
    have : (⟨(0 + k.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = k :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt k.2)
    rw [this]
  rw [ha_eq] at hX0
  have hX0_r : ((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW19 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW19 ck (t + 1)) := by
    have hcast : (((2 ^ S - 3 ^ K) * 2 ^ c.a k : ℕ) : ℝ) <
        ((∑ t ∈ Finset.range m, 2 ^ partialStepW19 ck (t + 1) * 3 ^ (K - partialAscentW19 ck (t + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hX0
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt h3lt), Nat.cast_sum] at hcast
    push_cast at hcast; exact hcast
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hdiv_lt : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, prefixRatioW19 ck m / prefixRatioW19 ck (t + 1) := by
    have hL : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k =
        (((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k) / (2 : ℝ) ^ S := by field_simp
    rw [hL]
    have hR : (∑ t ∈ Finset.range m, prefixRatioW19 ck m / prefixRatioW19 ck (t + 1)) =
        (∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW19 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW19 ck (t + 1))) /
          (2 : ℝ) ^ S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htlt : t < m := Finset.mem_range.mp ht
      have hAle : partialAscentW19 ck (t + 1) ≤ K := by
        dsimp only [K]; rw [← hsum_ck.1, ← partialAscentW19_full ck]; exact partialAscentW19_mono ck (by omega)
      unfold prefixRatioW19
      rw [partialAscentW19_full, partialStepW19_full, hsum_ck.1, hsum_ck.2.2]
      have h3split : (3 : ℝ) ^ K = (3 : ℝ) ^ partialAscentW19 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW19 ck (t + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hAle]
      dsimp only [K, S] at h3split ⊢; rw [h3split]; field_simp
    rw [hR]; exact div_lt_div_of_pos_right hX0_r h2S_pos
  have hrel := rotateMCircuitW19_partial_rel c k
  have hPck_m : prefixRatioW19 ck m = prefixRatioW19 c m := by
    unfold prefixRatioW19
    rw [partialAscentW19_full, partialStepW19_full, partialAscentW19_full, partialStepW19_full,
        hsum_ck.1, hsum_ck.2.2]
  have hterm_le : ∀ t ∈ Finset.range m,
      prefixRatioW19 ck m / prefixRatioW19 ck (t + 1) ≤ ∏ j ∈ Elt, blockRatioW19 c j := by
    intro t ht; have htlt : t < m := Finset.mem_range.mp ht
    by_cases hle : k.1 + (t + 1) ≤ m
    · obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).1 hle
      change partialAscentW19 ck (t + 1) + partialAscentW19 c k.1 = partialAscentW19 c (k.1 + (t + 1)) at hA
      change partialDropW19 ck (t + 1) + partialDropW19 c k.1 = partialDropW19 c (k.1 + (t + 1)) at hD
      have hS : partialStepW19 ck (t + 1) + partialStepW19 c k.1 = partialStepW19 c (k.1 + (t + 1)) := by
        unfold partialStepW19; omega
      have hmul : prefixRatioW19 ck (t + 1) * prefixRatioW19 c k.1 = prefixRatioW19 c (k.1 + (t + 1)) := by
        unfold prefixRatioW19; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have heq : prefixRatioW19 ck m / prefixRatioW19 ck (t + 1) =
          (prefixRatioW19 c m / prefixRatioW19 c (k.1 + (t + 1))) * prefixRatioW19 c k.1 := by
        rw [hPck_m, ← hmul]
        have hp1 := ne_of_gt (prefixRatioW19_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW19_pos c k.1)
        field_simp
      rw [heq]
      have hsuf1 : prefixRatioW19 c m / prefixRatioW19 c (k.1 + (t + 1)) ≤ 1 := by
        rw [div_le_one (prefixRatioW19_pos c _)]; exact hsuf (k.1 + (t + 1)) hle
      have hint := interval_prod_le_expanding_prefix_w19 c (Nat.zero_le k.1) (le_of_lt k.2)
      rw [prefixRatioW19_zero, div_one] at hint
      calc (prefixRatioW19 c m / prefixRatioW19 c (k.1 + (t + 1))) * prefixRatioW19 c k.1
          ≤ 1 * prefixRatioW19 c k.1 := mul_le_mul_of_nonneg_right hsuf1 (le_of_lt (prefixRatioW19_pos c k.1))
        _ = prefixRatioW19 c k.1 := one_mul _
        _ ≤ ∏ j ∈ Elt, blockRatioW19 c j := hint
    · have hgt : m < k.1 + (t + 1) := by omega
      obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).2 (le_of_lt hgt)
      change partialAscentW19 ck (t + 1) + partialAscentW19 c k.1 =
        (∑ j : Fin m, c.a j) + partialAscentW19 c (k.1 + (t + 1) - m) at hA
      change partialDropW19 ck (t + 1) + partialDropW19 c k.1 =
        (∑ j : Fin m, c.d j) + partialDropW19 c (k.1 + (t + 1) - m) at hD
      have hS : partialStepW19 ck (t + 1) + partialStepW19 c k.1 =
          S + partialStepW19 c (k.1 + (t + 1) - m) := by
        unfold partialStepW19; dsimp only [S]; rw [Finset.sum_add_distrib]; omega
      have hmul : prefixRatioW19 ck (t + 1) * prefixRatioW19 c k.1 =
          prefixRatioW19 c m * prefixRatioW19 c (k.1 + (t + 1) - m) := by
        unfold prefixRatioW19
        rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
            partialAscentW19_full, partialStepW19_full, hA, hS]
      have heq : prefixRatioW19 ck m / prefixRatioW19 ck (t + 1) =
          prefixRatioW19 c k.1 / prefixRatioW19 c (k.1 + (t + 1) - m) := by
        rw [hPck_m]
        have hp1 := ne_of_gt (prefixRatioW19_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW19_pos c (k.1 + (t + 1) - m))
        rw [div_eq_div_iff hp1 hp2]; linarith
      rw [heq]; exact interval_prod_le_expanding_prefix_w19 c (by omega) (le_of_lt k.2)
  have hprod_le : (∏ j ∈ Elt, blockRatioW19 c j) ≤ ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) := by
    have hprod_eq : (∏ j ∈ Elt, blockRatioW19 c j) =
        ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) / (2 : ℝ) ^ (∑ j ∈ Elt, c.d j) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_); unfold blockRatioW19; rw [div_pow, pow_add, div_div]
    rw [hprod_eq]
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (∑ j ∈ Elt, c.d j) := by
      exact_mod_cast Nat.one_le_pow (∑ j ∈ Elt, c.d j) 2 (by decide)
    exact div_le_self (by positivity) h1le
  have hmb : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      (m : ℝ) * ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) := by
    have hsum_ub : (∑ t ∈ Finset.range m, prefixRatioW19 ck m / prefixRatioW19 ck (t + 1)) ≤
        (m : ℝ) * ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) := by
      calc (∑ t ∈ Finset.range m, prefixRatioW19 ck m / prefixRatioW19 ck (t + 1))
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
      L + (x - 1) * (Asum : ℝ) := by dsimp only [L, x]; field_simp
  rw [hL_eq, hR_eq] at hdiv
  have hcastA : (Asum : ℝ) = ∑ j ∈ Elt, (c.a j : ℝ) := by dsimp only [Asum]; rw [Nat.cast_sum]
  rwa [← hcastA]

private lemma geomSumW19_succ (x : ℝ) (p : ℕ) :
    geomSumW19 x (p + 1) = geomSumW19 x p + x ^ p := by
  unfold geomSumW19; exact Finset.sum_range_succ _ p

private lemma geomSumW19_mul_sub_one (x : ℝ) (p : ℕ) :
    (x - 1) * geomSumW19 x p = x ^ p - 1 := by
  induction p with
  | zero => simp [geomSumW19]
  | succ p ih => rw [geomSumW19_succ, mul_add, ih]; ring

private lemma expanding_prefix_sum_le_geomSum_w19 {m : ℕ} (c : W19GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW19 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW19 c m ≤ prefixRatioW19 c s) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∀ u : ℕ, u ≤ m →
      ∑ j ∈ (expandingSetW19 c).filter (fun j : Fin m => j.1 < u), (c.a j : ℝ) ≤
        geomSumW19 x ((expandingSetW19 c).filter (fun j : Fin m => j.1 < u)).card * L := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  intro u; induction u with
  | zero => intro _; simp [geomSumW19]
  | succ u ih =>
      intro hu
      have hlt : u < m := by omega
      have ih' := ih (by omega)
      set E_u := (expandingSetW19 c).filter (fun j : Fin m => j.1 < u)
      set E_u1 := (expandingSetW19 c).filter (fun j : Fin m => j.1 < u + 1)
      by_cases hmem : (⟨u, hlt⟩ : Fin m) ∈ expandingSetW19 c
      · have hset : E_u1 = insert ⟨u, hlt⟩ E_u := by
          ext j; simp only [E_u1, E_u, Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · intro ⟨h1, h2⟩; by_cases hju : j.1 = u
            · left; exact hju
            · right; exact ⟨h1, by omega⟩
          · rintro (hju | ⟨h1, h2⟩)
            · have : j = ⟨u, hlt⟩ := Fin.ext hju; rw [this]; exact ⟨hmem, by omega⟩
            · exact ⟨h1, by omega⟩
        have hnotmem : (⟨u, hlt⟩ : Fin m) ∉ E_u := by simp [E_u]
        have hmb := universal_master_block_log_bound_w19 c hnt hsuf ⟨u, hlt⟩; dsimp only at hmb
        rw [hset, Finset.sum_insert hnotmem, Finset.card_insert_of_notMem hnotmem, geomSumW19_succ]
        have hstep : (c.a ⟨u, hlt⟩ : ℝ) + ∑ j ∈ E_u, (c.a j : ℝ) ≤
            L + x * (geomSumW19 x E_u.card * L) := by
          have h1 : (c.a ⟨u, hlt⟩ : ℝ) + ∑ j ∈ E_u, (c.a j : ℝ) < L + x * ∑ j ∈ E_u, (c.a j : ℝ) := by linarith
          have h2 : x * ∑ j ∈ E_u, (c.a j : ℝ) ≤ x * (geomSumW19 x E_u.card * L) :=
            mul_le_mul_of_nonneg_left ih' (by linarith)
          linarith
        have hident : L + x * (geomSumW19 x E_u.card * L) = (geomSumW19 x E_u.card + x ^ E_u.card) * L := by
          have hg := geomSumW19_mul_sub_one x E_u.card
          have : 1 + x * geomSumW19 x E_u.card = geomSumW19 x E_u.card + x ^ E_u.card := by linarith
          calc L + x * (geomSumW19 x E_u.card * L) = (1 + x * geomSumW19 x E_u.card) * L := by ring
            _ = (geomSumW19 x E_u.card + x ^ E_u.card) * L := by rw [this]
        linarith
      · have hset : E_u1 = E_u := by
          ext j; simp only [E_u1, E_u, Finset.mem_filter]; constructor
          · intro ⟨h1, h2⟩; by_cases hju : j.1 = u
            · exfalso; have hjeq : (⟨u, hlt⟩ : Fin m) = j := Fin.ext hju.symm
              exact hmem (by rw [hjeq]; exact h1)
            · exact ⟨h1, by omega⟩
          · intro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        rw [hset]; exact ih'

private lemma block_lt_x_pow_e_mul_L_w19 {m : ℕ} (c' : W19GeneralMCircuitPos m)
    (hnt' : IsNontrivialMCircuitW19 c')
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW19 c' m ≤ prefixRatioW19 c' s)
    (k : Fin m) :
    let K := ∑ j : Fin m, c'.a j
    let S := ∑ j : Fin m, (c'.a j + c'.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    (c'.a k : ℝ) < x ^ (expandingPrefixCountW19 c' k) * L := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hmb := universal_master_block_log_bound_w19 c' hnt' hsuf k
  have hpre := expanding_prefix_sum_le_geomSum_w19 c' hnt' hsuf k.1 (le_of_lt k.2)
  dsimp only at hmb hpre
  have hmul := mul_le_mul_of_nonneg_left hpre (by linarith : (0 : ℝ) ≤ x - 1)
  have hge := geomSumW19_mul_sub_one x (expandingPrefixCountW19 c' k)
  have hident : L + (x - 1) * (geomSumW19 x (expandingPrefixCountW19 c' k) * L) =
      x ^ (expandingPrefixCountW19 c' k) * L := by
    calc L + (x - 1) * (geomSumW19 x (expandingPrefixCountW19 c' k) * L)
        = (1 + (x - 1) * geomSumW19 x (expandingPrefixCountW19 c' k)) * L := by ring
      _ = (1 + (x ^ (expandingPrefixCountW19 c' k) - 1)) * L := by rw [hge]
      _ = x ^ (expandingPrefixCountW19 c' k) * L := by ring
  dsimp only [expandingPrefixCountW19] at hident ⊢; linarith

private lemma q_spaced_sum_identity_w19 (x : ℝ) {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    (∑ u ∈ Finset.range (q * k), if u % q = 0 then x ^ (u / q) else x ^ (u / q + 1)) =
      qSpacedWeightW19 x q k := by
  induction k with
  | zero => simp [qSpacedWeightW19, geomSumW19]
  | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have hblock : (∑ t ∈ Finset.range q,
            if (q * k + t) % q = 0 then x ^ ((q * k + t) / q) else x ^ ((q * k + t) / q + 1)) =
          (1 + ((q - 1 : ℕ) : ℝ) * x) * x ^ k := by
        have hq0 : 0 < q := by omega
        have hsplit : Finset.range q = insert 0 ((Finset.range q).erase 0) :=
          (Finset.insert_erase (Finset.mem_range.mpr hq0)).symm
        rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
        have h0 : (if (q * k + 0) % q = 0 then x ^ ((q * k + 0) / q) else x ^ ((q * k + 0) / q + 1)) = x ^ k := by
          simp [Nat.mul_div_right k hq0]
        rw [h0]
        have hrest : (∑ t ∈ (Finset.range q).erase 0,
              if (q * k + t) % q = 0 then x ^ ((q * k + t) / q) else x ^ ((q * k + t) / q + 1)) =
            ∑ _t ∈ (Finset.range q).erase 0, x ^ (k + 1) := by
          refine Finset.sum_congr rfl (fun t ht => ?_)
          have htne : t ≠ 0 := (Finset.mem_erase.mp ht).1
          have htlt : t < q := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
          have hmod : (q * k + t) % q = t := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt htlt]
          have hdiv : (q * k + t) / q = k := by rw [Nat.mul_add_div hq0, Nat.div_eq_of_lt htlt, add_zero]
          simp [hmod, htne, hdiv]
        rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hq0),
            Finset.card_range, nsmul_eq_mul, pow_succ]; ring
      rw [hblock]; unfold qSpacedWeightW19; rw [geomSumW19_succ]; ring

/-- Per-block & total weight bound for any `q`-spaced expanding `(q * k)`-circuit on its Raney rotation `c'`! -/
private lemma q_spaced_block_bounds_w19 {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (c : W19GeneralMCircuitPos (q * k)) (hnt : IsNontrivialMCircuitW19 c)
    (hqs : IsQSpacedExpandingW19 c) :
    let K := ∑ j : Fin (q * k), c.a j
    let S := ∑ j : Fin (q * k), (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log (((q * k : ℕ) : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∃ r_rot : Fin (q * k),
      let c' := rotateMCircuitW19 c r_rot.1
      (∀ u : Fin (q * k), (c'.a u : ℝ) < (if u.1 % q = 0 then x ^ (u.1 / q) else x ^ (u.1 / q + 1)) * L) ∧
      (K : ℝ) < qSpacedWeightW19 x q k * L := by
  intro K S x L
  let m := q * k
  have hm0 : 0 < m := Nat.mul_pos (by omega) (by omega)
  have hm1 : 1 ≤ m := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by linarith [log3_div_log2_sharp_bounds_w19.1]
  have h3lt := (w19_nontrivial_r_ge_five_and_bernoulli c hnt).1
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
  obtain ⟨r_rot, hsuf, _, hstart⟩ := exists_raney_boundary_suffix_le_one_w19 c hnt
  refine ⟨r_rot, ?_⟩
  set c' := rotateMCircuitW19 c r_rot.1
  have hnt' := rotateMCircuitW19_nontrivial c hnt r_rot.1
  have hsums := rotateMCircuitW19_sums c r_rot.1
  have he_le : ∀ u : Fin (q * k), expandingPrefixCountW19 c' u ≤
      if u.1 % q = 0 then u.1 / q else u.1 / q + 1 := by
    intro u
    by_cases hne : (expandingSetW19 c).Nonempty
    · have h0mem : ⟨0, hm0⟩ ∈ expandingSetW19 c' := hstart hne
      obtain ⟨r0, hr0lt, hqs_all⟩ := hqs
      have hc_exp_mod : ∀ j : Fin (q * k), j ∈ expandingSetW19 c → j.1 % q = r0 := by
        intro j hj; by_contra hne_mod
        have hcontr := hqs_all j hne_mod
        simp only [expandingSetW19, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
      have hrrot_mod : r_rot.1 % q = r0 := by
        have hmem_c : r_rot ∈ expandingSetW19 c := by
          simp only [expandingSetW19, Finset.mem_filter, Finset.mem_univ, true_and] at h0mem ⊢
          dsimp only [c', rotateMCircuitW19] at h0mem
          have hidx : (⟨(0 + r_rot.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = r_rot :=
            Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt r_rot.2)
          rwa [hidx] at h0mem
        exact hc_exp_mod r_rot hmem_c
      have hc'_exp_mod : ∀ j : Fin (q * k), j ∈ expandingSetW19 c' → j.1 % q = 0 := by
        intro j hj
        have hmem_c : (⟨(j.1 + r_rot.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW19 c := by
          simp only [expandingSetW19, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
        have hmod := hc_exp_mod _ hmem_c; dsimp only at hmod
        have hdiv_qm : q ∣ m := dvd_mul_right q k
        rw [Nat.mod_mod_of_dvd _ hdiv_qm, Nat.add_mod, hrrot_mod] at hmod
        have hjq : j.1 % q < q := Nat.mod_lt j.1 (by omega)
        by_cases hsum : j.1 % q + r0 < q
        · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
        · have hsublt : j.1 % q + r0 - q < q := by omega
          rw [show j.1 % q + r0 = (j.1 % q + r0 - q) + q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hsublt] at hmod; omega
      unfold expandingPrefixCountW19
      set S_u := (expandingSetW19 c').filter (fun j : Fin (q * k) => j.1 < u.1)
      set B := if u.1 % q = 0 then u.1 / q else u.1 / q + 1
      have hcard : S_u.card ≤ (Finset.range B).card := by
        refine Finset.card_le_card_of_injOn (fun j : Fin (q * k) => j.1 / q) ?_ ?_
        · intro j hj
          have hj0 : j.1 % q = 0 := hc'_exp_mod j (Finset.mem_filter.mp hj).1
          have hjlt : j.1 < u.1 := (Finset.mem_filter.mp hj).2
          have hjeq : j.1 = q * (j.1 / q) := by have := Nat.div_add_mod j.1 q; omega
          have hueq : u.1 = q * (u.1 / q) + u.1 % q := (Nat.div_add_mod u.1 q).symm
          rw [Finset.mem_coe, Finset.mem_range]; dsimp only [B]; split_ifs with h0
          · exact Nat.lt_of_mul_lt_mul_left (by omega : q * (j.1 / q) < q * (u.1 / q))
          · have humod : u.1 % q < q := Nat.mod_lt u.1 (by omega)
            exact Nat.lt_of_mul_lt_mul_left (by nlinarith : q * (j.1 / q) < q * (u.1 / q + 1))
        · intro i hi j hj hij
          have hi0 : i.1 % q = 0 := hc'_exp_mod i (Finset.mem_filter.mp hi).1
          have hj0 : j.1 % q = 0 := hc'_exp_mod j (Finset.mem_filter.mp hj).1
          apply Fin.ext
          have h1 := Nat.div_add_mod i.1 q; have h2 := Nat.div_add_mod j.1 q
          dsimp only at hij; rw [hi0, add_zero] at h1; rw [hj0, add_zero] at h2
          rw [← h1, ← h2, hij]
      rwa [Finset.card_range] at hcard
    · have hcard0 : (expandingSetW19 c').card = 0 := by
        change expandingCountW19 c' = 0
        rw [rotateMCircuitW19_expandingCount]
        exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hemp' : expandingSetW19 c' = ∅ := Finset.card_eq_zero.mp hcard0
      have : expandingPrefixCountW19 c' u = 0 := by unfold expandingPrefixCountW19; rw [hemp']; simp
      rw [this]; exact Nat.zero_le _
  have hblk : ∀ u : Fin (q * k), (c'.a u : ℝ) < (if u.1 % q = 0 then x ^ (u.1 / q) else x ^ (u.1 / q + 1)) * L := by
    intro u
    have hb := block_lt_x_pow_e_mul_L_w19 c' hnt' hsuf u
    dsimp only at hb; rw [hsums.1, hsums.2.2] at hb
    have hpow : x ^ expandingPrefixCountW19 c' u ≤ if u.1 % q = 0 then x ^ (u.1 / q) else x ^ (u.1 / q + 1) := by
      have h1 := pow_le_pow_right₀ (le_of_lt hx_gt1) (he_le u)
      split_ifs at h1 ⊢ <;> exact h1
    exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right hpow (le_of_lt hL_pos))
  refine ⟨hblk, ?_⟩
  have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun u _ => hblk u)
  rw [← Nat.cast_sum, hsums.1, ← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun u : ℕ => if u % q = 0 then x ^ (u / q) else x ^ (u / q + 1)) m,
      q_spaced_sum_identity_w19 x (by omega) k] at hsum
  exact hsum

end CoreStructuresAndRFiveBernoulli

/-! ### §1. Universal Fractional-Resonance Negative-Log Bernoulli `r`-Kill Theorem (`[KE2A]`!) -/

section UniversalFractionalResonanceNegativeLogRKills

/-- **THEOREM 1 (`[KE2A]` 1-LINE UNIVERSAL FRACTIONAL-RESONANCE NEGATIVE-LOG BERNOULLI `r`-KILL LAW)**:
For **EVERY `m ≥ 1`**, **EVERY** nontrivial positive integer `3x + 1` `m`-circuit `c`,
**EVERY** common divisor `g ∣ gcd(S, K)`, **EVERY** positive weight `W > 0` satisfying `(K : ℝ) < W * L`,
and **EVERY** `p, q ≥ 1` with `(((m : ℝ) / g + m / 3 ^ (K / g)) ^ q) * 2 ^ p < 1`:
**`W * ((p : ℝ) / q) < (x * W - (g : ℝ)) * ((K / g : ℕ) : ℝ)`**!
Whenever `g` sits just below `x * W` (tiny fractional slack `x * W - g > 0`), the negative log term
`-p / q` annihilates ALL `r = K / g ≤ W * (p / q) / (x * W - g)` with **ZERO Baker, ZERO Sieves, ZERO Floors**! -/
theorem universal_fractional_resonance_negative_log_bernoulli_r_kill {m g p q : ℕ} {W : ℝ}
    (c : W19GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW19 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq : 1 ≤ q) (hW_pos : 0 < W)
    (hK_lt : ((∑ j : Fin m, c.a j : ℕ) : ℝ) <
      W * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ (∑ j : Fin m, c.a j) / (2 : ℝ) ^ (∑ j : Fin m, (c.a j + c.d j)))) / Real.log 2))
    (hfrac_pow : (((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ ((∑ j : Fin m, c.a j) / g)) ^ q) * (2 : ℝ) ^ p < 1) :
    let K := ∑ j : Fin m, c.a j
    let x : ℝ := Real.log 3 / Real.log 2
    W * ((p : ℝ) / (q : ℝ)) < (x * W - (g : ℝ)) * ((K / g : ℕ) : ℝ) := by
  intro K x
  set S := ∑ j : Fin m, (c.a j + c.d j)
  set r := K / g
  have hm1 := c.hm; have hm0 : 0 < m := by omega
  have hK1 : 1 ≤ K := le_trans (c.ha_pos ⟨0, hm0⟩)
    (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have hK_eq : K = g * r := (Nat.mul_div_cancel' hgK).symm
  have hg1 : 1 ≤ g := by
    by_contra h; push Not at h; have : g = 0 := by omega
    rw [this, zero_mul] at hK_eq; omega
  obtain ⟨h3lt, hdiv⟩ := w19_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨_, hbern⟩ := hdiv hgS hgK
  have hL := L_lt_rx_minus_frac_w19 hm1 hg1 hq h3lt hbern hfrac_pow
  have hK_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hK_eq
  have hmul : (g : ℝ) * (r : ℝ) < W * ((r : ℝ) * x - (p : ℝ) / (q : ℝ)) := by
    calc (g : ℝ) * (r : ℝ) = (K : ℝ) := hK_r.symm
      _ < W * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2) := hK_lt
      _ < W * ((r : ℝ) * x - (p : ℝ) / (q : ℝ)) := mul_lt_mul_of_pos_left hL hW_pos
  linarith

/-- Two-branch (`5 ≤ r ≤ 10` via `q_1 = 1`, `11 ≤ r ≤ Rmax` via `q_2 ≤ 20`) pure-`ℕ` resonance `r`-kill engine! -/
private lemma two_branch_resonance_r_kill_helper_w19 {m g p1 p2 q2 Rmax : ℕ} {W Wlo Whi xhi : ℝ}
    (c : W19GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW19 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq2 : 1 ≤ q2) (hWlo_pos : 0 < Wlo) (hW_lo : Wlo ≤ W) (hW_hi : W ≤ Whi)
    (hx_hi : Real.log 3 / Real.log 2 < xhi)
    (hK_lt : ((∑ j : Fin m, c.a j : ℕ) : ℝ) <
      W * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ (∑ j : Fin m, c.a j) / (2 : ℝ) ^ (∑ j : Fin m, (c.a j + c.d j)))) / Real.log 2))
    (ha1 : ((m : ℝ) / (g : ℝ) + (m : ℝ) / 243) * (2 : ℝ) ^ p1 < 1)
    (hb1 : (xhi * Whi - (g : ℝ)) * (10 : ℝ) ≤ Wlo * (p1 : ℝ))
    (ha2 : (((m : ℝ) / (g : ℝ) + (m : ℝ) / 177147) ^ q2) * (2 : ℝ) ^ p2 < 1)
    (hb2 : (xhi * Whi - (g : ℝ)) * (Rmax : ℝ) ≤ Wlo * ((p2 : ℝ) / (q2 : ℝ))) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set K := ∑ j : Fin m, c.a j
  set r := K / g
  have hm1 := c.hm; have hm0 : 0 < m := by omega
  obtain ⟨_, hdiv⟩ := w19_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hxW_lt : (Real.log 3 / Real.log 2) * W ≤ xhi * Whi :=
    mul_le_mul (le_of_lt hx_hi) hW_hi (le_of_lt hW_pos) (by linarith [log3_div_log2_sharp_bounds_w19.1])
  by_contra hlt; push Not at hlt
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  by_cases hr10 : r ≤ 10
  · have hpow5 : (243 : ℝ) ≤ (3 : ℝ) ^ r := by
      exact_mod_cast (calc 243 = 3 ^ 5 := by decide
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr5)
    have hα_le : (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r ≤ (m : ℝ) / (g : ℝ) + (m : ℝ) / 243 := by
      have := div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) hpow5; linarith
    have hfp : (((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ (1 : ℕ)) * (2 : ℝ) ^ p1 < 1 := by
      rw [pow_one]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hα_le (by positivity)) ha1
    have hkill := universal_fractional_resonance_negative_log_bernoulli_r_kill c hnt hgS hgK (by decide) hW_pos hK_lt hfp
    dsimp only at hkill; rw [Nat.cast_one, div_one] at hkill
    have hr10_r : (r : ℝ) ≤ 10 := by exact_mod_cast hr10
    have h1 : Wlo * (p1 : ℝ) ≤ W * (p1 : ℝ) := mul_le_mul_of_nonneg_right hW_lo (Nat.cast_nonneg p1)
    have h2 : ((Real.log 3 / Real.log 2) * W - (g : ℝ)) * (r : ℝ) ≤ (xhi * Whi - (g : ℝ)) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hr_nn
    have h3 : 0 < (xhi * Whi - (g : ℝ)) * (r : ℝ) := by
      have : (0 : ℝ) ≤ Wlo * (p1 : ℝ) := mul_nonneg (le_of_lt hWlo_pos) (Nat.cast_nonneg p1)
      linarith
    have hdiff_pos : 0 < xhi * Whi - (g : ℝ) := by nlinarith only [h3, hr_nn]
    have h4 : (xhi * Whi - (g : ℝ)) * (r : ℝ) ≤ (xhi * Whi - (g : ℝ)) * 10 :=
      mul_le_mul_of_nonneg_left hr10_r (le_of_lt hdiff_pos)
    linarith
  · have hr11 : 11 ≤ r := by omega
    have hpow11 : (177147 : ℝ) ≤ (3 : ℝ) ^ r := by
      exact_mod_cast (calc 177147 = 3 ^ 11 := by decide
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr11)
    have hα_le : (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r ≤ (m : ℝ) / (g : ℝ) + (m : ℝ) / 177147 := by
      have := div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) hpow11; linarith
    have hα_nn : (0 : ℝ) ≤ (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r := by positivity
    have hfp : (((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ q2) * (2 : ℝ) ^ p2 < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα_nn hα_le q2) (by positivity)) ha2
    have hkill := universal_fractional_resonance_negative_log_bernoulli_r_kill c hnt hgS hgK hq2 hW_pos hK_lt hfp
    dsimp only at hkill
    have hr_le : (r : ℝ) ≤ (Rmax : ℝ) := by exact_mod_cast (by omega : r ≤ Rmax)
    have h1 : Wlo * ((p2 : ℝ) / (q2 : ℝ)) ≤ W * ((p2 : ℝ) / (q2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hW_lo (by positivity)
    have h2 : ((Real.log 3 / Real.log 2) * W - (g : ℝ)) * (r : ℝ) ≤ (xhi * Whi - (g : ℝ)) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hr_nn
    have h3 : 0 < (xhi * Whi - (g : ℝ)) * (r : ℝ) := by
      have : (0 : ℝ) ≤ Wlo * ((p2 : ℝ) / (q2 : ℝ)) := mul_nonneg (le_of_lt hWlo_pos) (by positivity)
      linarith
    have hdiff_pos : 0 < xhi * Whi - (g : ℝ) := by nlinarith only [h3, hr_nn]
    have h4 : (xhi * Whi - (g : ℝ)) * (r : ℝ) ≤ (xhi * Whi - (g : ℝ)) * (Rmax : ℝ) :=
      mul_le_mul_of_nonneg_left hr_le (le_of_lt hdiff_pos)
    linarith

private lemma general_K_lt_Gm_L_w19 {m : ℕ} (c : W19GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW19 c) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    (K : ℝ) < geomSumW19 x m * L := by
  intro K S x L
  have hm1 := c.hm; have hm0 : 0 < m := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by linarith [log3_div_log2_sharp_bounds_w19.1]
  have h3lt := (w19_nontrivial_r_ge_five_and_bernoulli c hnt).1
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
  obtain ⟨r0, hsuf, _, _⟩ := exists_raney_boundary_suffix_le_one_w19 c hnt
  set c' := rotateMCircuitW19 c r0.1
  have hnt' := rotateMCircuitW19_nontrivial c hnt r0.1
  have hsums := rotateMCircuitW19_sums c r0.1
  have hblk : ∀ k : Fin m, (c'.a k : ℝ) < x ^ k.1 * L := by
    intro k
    have hb := block_lt_x_pow_e_mul_L_w19 c' hnt' hsuf k
    dsimp only at hb; rw [hsums.1, hsums.2.2] at hb
    have he_le : expandingPrefixCountW19 c' k ≤ k.1 := by
      unfold expandingPrefixCountW19
      have hcard : ((expandingSetW19 c').filter (fun j : Fin m => j.1 < k.1)).card ≤ (Finset.range k.1).card :=
        Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
          (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
          (fun i _ j _ hij => Fin.ext hij)
      rwa [Finset.card_range] at hcard
    exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_lt hx_gt1) he_le) (le_of_lt hL_pos))
  have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hblk k)
  rw [← Nat.cast_sum, hsums.1, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun u => x ^ u) m] at hsum
  exact hsum

private lemma geomSumW19_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) :
    geomSumW19 x m ≤ geomSumW19 y m := by
  unfold geomSumW19; exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ hx hxy i)

private lemma qSpacedWeightW19_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (q k : ℕ) :
    qSpacedWeightW19 x q k ≤ qSpacedWeightW19 y q k := by
  unfold qSpacedWeightW19
  have hq1_nn : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : 1 + ((q - 1 : ℕ) : ℝ) * x ≤ 1 + ((q - 1 : ℕ) : ℝ) * y := by nlinarith
  have h2 := geomSumW19_mono hx hxy k
  have hG_nn : 0 ≤ geomSumW19 x k := by unfold geomSumW19; exact Finset.sum_nonneg (fun _ _ => pow_nonneg hx _)
  exact mul_le_mul h1 h2 hG_nn (by nlinarith)

/-- **THEOREM 2 (10 FLAGSHIP ZERO-BAKER / ZERO-SIEVE / ZERO-FLOOR FRACTIONAL-RESONANCE `r`-KILLS — `[KE2A]`++)**:
Unconditional pure-`ℕ` lower bounds on `r = K / g` (killing up to **`K ≤ 1,964,460`** with ZERO Baker,
ZERO sieves, ZERO floors!):
- **General `m`-circuits** (ZERO ordering, ZERO symmetry, ZERO spacing!):
  * `m = 4, g = 14 ⇒ 42 ≤ K / 14` (`K ≤ 574`);
  * `m = 5, g = 24 ⇒ 89 ≤ K / 24` (`K ≤ 2,112`);
  * `m = 6, g = 40 ⇒ 284 ≤ K / 40` (`K ≤ 11,320`);
  * `m = 7, g = 65 ⇒ 357 ≤ K / 65` (`K ≤ 23,140`);
  * `m = 8, g = 105 ⇒ 1,252 ≤ K / 105` (`K ≤ 131,355`);
  * `m = 9, g = 168 ⇒ 1,410 ≤ K / 168` (`K ≤ 236,712`);
- **Alternating `q = 2` & `q = 3`-Spaced `m`-circuits**:
  * `Alt m = 8, g = 37 ⇒ 263 ≤ K / 37` (`K ≤ 9,694`);
  * `Alt m = 10, g = 63 ⇒ 2,050 ≤ K / 63` (`K ≤ 129,087`);
  * `Alt m = 12, g = 104 ⇒ 6,517 ≤ K / 104` (`K ≤ 677,664`);
  * **`q = 3, m = 12, g = 60 ⇒ 32,742 ≤ K / 60` (`r ≤ 32,741`, `K ≤ 1,964,460`!!)**! -/
theorem universal_fractional_resonance_ten_flagship_r_kills :
    -- (A) Completely General `m`-circuits (`m = 4..9`):
    ((∀ (c : W19GeneralMCircuitPos 4), IsNontrivialMCircuitW19 c →
        14 ∣ ∑ j, (c.a j + c.d j) → 14 ∣ ∑ j, c.a j → 42 ≤ (∑ j, c.a j) / 14) ∧
     (∀ (c : W19GeneralMCircuitPos 5), IsNontrivialMCircuitW19 c →
        24 ∣ ∑ j, (c.a j + c.d j) → 24 ∣ ∑ j, c.a j → 89 ≤ (∑ j, c.a j) / 24) ∧
     (∀ (c : W19GeneralMCircuitPos 6), IsNontrivialMCircuitW19 c →
        40 ∣ ∑ j, (c.a j + c.d j) → 40 ∣ ∑ j, c.a j → 284 ≤ (∑ j, c.a j) / 40) ∧
     (∀ (c : W19GeneralMCircuitPos 7), IsNontrivialMCircuitW19 c →
        65 ∣ ∑ j, (c.a j + c.d j) → 65 ∣ ∑ j, c.a j → 357 ≤ (∑ j, c.a j) / 65) ∧
     (∀ (c : W19GeneralMCircuitPos 8), IsNontrivialMCircuitW19 c →
        105 ∣ ∑ j, (c.a j + c.d j) → 105 ∣ ∑ j, c.a j → 1252 ≤ (∑ j, c.a j) / 105) ∧
     (∀ (c : W19GeneralMCircuitPos 9), IsNontrivialMCircuitW19 c →
        168 ∣ ∑ j, (c.a j + c.d j) → 168 ∣ ∑ j, c.a j → 1410 ≤ (∑ j, c.a j) / 168)) ∧
    -- (B) Alternating `q = 2` & `q = 3`-Spaced `m`-circuits (up to `K ≤ 1,964,460`!):
    ((∀ (c : W19GeneralMCircuitPos (2 * 4)), IsNontrivialMCircuitW19 c → IsQSpacedExpandingW19 c →
        37 ∣ ∑ j, (c.a j + c.d j) → 37 ∣ ∑ j, c.a j → 263 ≤ (∑ j, c.a j) / 37) ∧
     (∀ (c : W19GeneralMCircuitPos (2 * 5)), IsNontrivialMCircuitW19 c → IsQSpacedExpandingW19 c →
        63 ∣ ∑ j, (c.a j + c.d j) → 63 ∣ ∑ j, c.a j → 2050 ≤ (∑ j, c.a j) / 63) ∧
     (∀ (c : W19GeneralMCircuitPos (2 * 6)), IsNontrivialMCircuitW19 c → IsQSpacedExpandingW19 c →
        104 ∣ ∑ j, (c.a j + c.d j) → 104 ∣ ∑ j, c.a j → 6517 ≤ (∑ j, c.a j) / 104) ∧
     (∀ (c : W19GeneralMCircuitPos (3 * 4)), IsNontrivialMCircuitW19 c → IsQSpacedExpandingW19 c →
        60 ∣ ∑ j, (c.a j + c.d j) → 60 ∣ ∑ j, c.a j → 32742 ≤ (∑ j, c.a j) / 60)) := by
  have hx_lo := log3_div_log2_sharp_bounds_w19.1
  have hx_hi1 := log3_div_log2_sharp_bounds_w19.2.1
  have hx_hi2 := log3_div_log2_sharp_bounds_w19.2.2
  have hx_nn : (0 : ℝ) ≤ Real.log 3 / Real.log 2 := by linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro c hnt hgS hgK
    exact two_branch_resonance_r_kill_helper_w19 (p1 := 1) (p2 := 9) (q2 := 5) (Rmax := 41)
      (Wlo := geomSumW19 (84 / 53 : ℝ) 4) (Whi := geomSumW19 (485 / 306 : ℝ) 4) (xhi := 485 / 306)
      c hnt hgS hgK (by decide) (by norm_num [geomSumW19, Finset.sum_range_succ])
      (geomSumW19_mono (by norm_num) (le_of_lt hx_lo) 4) (geomSumW19_mono hx_nn (le_of_lt hx_hi1) 4)
      hx_hi1 (general_K_lt_Gm_L_w19 c hnt) (by norm_num)
      (by norm_num [geomSumW19, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [geomSumW19, Finset.sum_range_succ])
  · intro c hnt hgS hgK
    exact two_branch_resonance_r_kill_helper_w19 (p1 := 2) (p2 := 9) (q2 := 4) (Rmax := 88)
      (Wlo := geomSumW19 (84 / 53 : ℝ) 5) (Whi := geomSumW19 (485 / 306 : ℝ) 5) (xhi := 485 / 306)
      c hnt hgS hgK (by decide) (by norm_num [geomSumW19, Finset.sum_range_succ])
      (geomSumW19_mono (by norm_num) (le_of_lt hx_lo) 5) (geomSumW19_mono hx_nn (le_of_lt hx_hi1) 5)
      hx_hi1 (general_K_lt_Gm_L_w19 c hnt) (by norm_num)
      (by norm_num [geomSumW19, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [geomSumW19, Finset.sum_range_succ])
  · intro c hnt hgS hgK
    exact two_branch_resonance_r_kill_helper_w19 (p1 := 2) (p2 := 41) (q2 := 15) (Rmax := 283)
      (Wlo := geomSumW19 (84 / 53 : ℝ) 6) (Whi := geomSumW19 (485 / 306 : ℝ) 6) (xhi := 485 / 306)
      c hnt hgS hgK (by decide) (by norm_num [geomSumW19, Finset.sum_range_succ])
      (geomSumW19_mono (by norm_num) (le_of_lt hx_lo) 6) (geomSumW19_mono hx_nn (le_of_lt hx_hi1) 6)
      hx_hi1 (general_K_lt_Gm_L_w19 c hnt) (by norm_num)
      (by norm_num [geomSumW19, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [geomSumW19, Finset.sum_range_succ])
  · intro c hnt hgS hgK
    exact two_branch_resonance_r_kill_helper_w19 (p1 := 2) (p2 := 45) (q2 := 14) (Rmax := 356)
      (Wlo := geomSumW19 (84 / 53 : ℝ) 7) (Whi := geomSumW19 (485 / 306 : ℝ) 7) (xhi := 485 / 306)
      c hnt hgS hgK (by decide) (by norm_num [geomSumW19, Finset.sum_range_succ])
      (geomSumW19_mono (by norm_num) (le_of_lt hx_lo) 7) (geomSumW19_mono hx_nn (le_of_lt hx_hi1) 7)
      hx_hi1 (general_K_lt_Gm_L_w19 c hnt) (by norm_num)
      (by norm_num [geomSumW19, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [geomSumW19, Finset.sum_range_succ])
  · intro c hnt hgS hgK
    exact two_branch_resonance_r_kill_helper_w19 (p1 := 3) (p2 := 63) (q2 := 17) (Rmax := 1251)
      (Wlo := geomSumW19 (84 / 53 : ℝ) 8) (Whi := geomSumW19 (1539 / 971 : ℝ) 8) (xhi := 1539 / 971)
      c hnt hgS hgK (by decide) (by norm_num [geomSumW19, Finset.sum_range_succ])
      (geomSumW19_mono (by norm_num) (le_of_lt hx_lo) 8) (geomSumW19_mono hx_nn (le_of_lt hx_hi2) 8)
      hx_hi2 (general_K_lt_Gm_L_w19 c hnt) (by norm_num)
      (by norm_num [geomSumW19, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [geomSumW19, Finset.sum_range_succ])
  · intro c hnt hgS hgK
    exact two_branch_resonance_r_kill_helper_w19 (p1 := 3) (p2 := 59) (q2 := 14) (Rmax := 1409)
      (Wlo := geomSumW19 (84 / 53 : ℝ) 9) (Whi := geomSumW19 (1539 / 971 : ℝ) 9) (xhi := 1539 / 971)
      c hnt hgS hgK (by decide) (by norm_num [geomSumW19, Finset.sum_range_succ])
      (geomSumW19_mono (by norm_num) (le_of_lt hx_lo) 9) (geomSumW19_mono hx_nn (le_of_lt hx_hi2) 9)
      hx_hi2 (general_K_lt_Gm_L_w19 c hnt) (by norm_num)
      (by norm_num [geomSumW19, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [geomSumW19, Finset.sum_range_succ])
  -- (B) Alternating `q = 2` & `q = 3`-Spaced:
  · intro c hnt hqs hgS hgK
    obtain ⟨_, _, hK_lt⟩ := q_spaced_block_bounds_w19 (by decide) (by decide) c hnt hqs
    exact two_branch_resonance_r_kill_helper_w19 (p1 := 2) (p2 := 11) (q2 := 5) (Rmax := 262)
      (Wlo := qSpacedWeightW19 (84 / 53 : ℝ) 2 4) (Whi := qSpacedWeightW19 (485 / 306 : ℝ) 2 4) (xhi := 485 / 306)
      c hnt hgS hgK (by decide) (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])
      (qSpacedWeightW19_mono (by norm_num) (le_of_lt hx_lo) 2 4) (qSpacedWeightW19_mono hx_nn (le_of_lt hx_hi1) 2 4)
      hx_hi1 hK_lt (by norm_num)
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])
  · intro c hnt hqs hgS hgK
    obtain ⟨_, _, hK_lt⟩ := q_spaced_block_bounds_w19 (by decide) (by decide) c hnt hqs
    exact two_branch_resonance_r_kill_helper_w19 (p1 := 2) (p2 := 53) (q2 := 20) (Rmax := 2049)
      (Wlo := qSpacedWeightW19 (84 / 53 : ℝ) 2 5) (Whi := qSpacedWeightW19 (1539 / 971 : ℝ) 2 5) (xhi := 1539 / 971)
      c hnt hgS hgK (by decide) (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])
      (qSpacedWeightW19_mono (by norm_num) (le_of_lt hx_lo) 2 5) (qSpacedWeightW19_mono hx_nn (le_of_lt hx_hi2) 2 5)
      hx_hi2 hK_lt (by norm_num)
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])
  · intro c hnt hqs hgS hgK
    obtain ⟨_, _, hK_lt⟩ := q_spaced_block_bounds_w19 (by decide) (by decide) c hnt hqs
    exact two_branch_resonance_r_kill_helper_w19 (p1 := 2) (p2 := 28) (q2 := 9) (Rmax := 6516)
      (Wlo := qSpacedWeightW19 (84 / 53 : ℝ) 2 6) (Whi := qSpacedWeightW19 (1539 / 971 : ℝ) 2 6) (xhi := 1539 / 971)
      c hnt hgS hgK (by decide) (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])
      (qSpacedWeightW19_mono (by norm_num) (le_of_lt hx_lo) 2 6) (qSpacedWeightW19_mono hx_nn (le_of_lt hx_hi2) 2 6)
      hx_hi2 hK_lt (by norm_num)
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])
  · intro c hnt hqs hgS hgK
    obtain ⟨_, _, hK_lt⟩ := q_spaced_block_bounds_w19 (by decide) (by decide) c hnt hqs
    exact two_branch_resonance_r_kill_helper_w19 (p1 := 2) (p2 := 44) (q2 := 19) (Rmax := 32741)
      (Wlo := qSpacedWeightW19 (84 / 53 : ℝ) 3 4) (Whi := qSpacedWeightW19 (1539 / 971 : ℝ) 3 4) (xhi := 1539 / 971)
      c hnt hgS hgK (by decide) (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])
      (qSpacedWeightW19_mono (by norm_num) (le_of_lt hx_lo) 3 4) (qSpacedWeightW19_mono hx_nn (le_of_lt hx_hi2) 3 4)
      hx_hi2 hK_lt (by norm_num)
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])

end UniversalFractionalResonanceNegativeLogRKills

/-! ### §2. Universal ALL-`m` Near-Ceiling Structural Freezing, Forced Strict Cyclic Monotonicity, & Ultra-Razor Cones -/

section UniversalNearCeilingRigidityAndForcedMonotonicity

/-- **5-LINE GENERIC BLOCKWISE STRUCTURAL-FREEZING LEMMA**:
Given ANY `a : Fin m → ℕ`, `w : Fin m → ℝ` (`w j ≥ 0`), `W = ∑ j, w j`, `L ≤ r * x`, `∑ j, a j = g * r`,
and `∀ j, (a j : ℝ) < w j * L`, EVERY SINGLE BLOCK `j : Fin m` is simultaneously pinned in:
`((x * w j) - (x * W - (g : ℝ))) * (r : ℝ) < (a j : ℝ) < (x * w j) * (r : ℝ)`! -/
private lemma blockwise_structural_freezing_w19 {m g r : ℕ} {x L : ℝ}
    (hm2 : 2 ≤ m) (a : Fin m → ℕ) (w : Fin m → ℝ)
    (hw_nn : ∀ j : Fin m, 0 ≤ w j) (hsum_a : ∑ j : Fin m, a j = g * r)
    (hL_le : L ≤ (r : ℝ) * x) (hblk : ∀ j : Fin m, (a j : ℝ) < w j * L) (j : Fin m) :
    let W := ∑ i : Fin m, w i
    (x * w j - (x * W - (g : ℝ))) * (r : ℝ) < (a j : ℝ) ∧ (a j : ℝ) < (x * w j) * (r : ℝ) := by
  intro W
  have hub : (a j : ℝ) < (x * w j) * (r : ℝ) := by
    calc (a j : ℝ) < w j * L := hblk j
      _ ≤ w j * ((r : ℝ) * x) := mul_le_mul_of_nonneg_left hL_le (hw_nn j)
      _ = (x * w j) * (r : ℝ) := by ring
  refine ⟨?_, hub⟩
  have hne : (Finset.univ.erase j).Nonempty := by
    have hcard : (Finset.univ.erase j).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    exact Finset.card_pos.mp (by omega)
  have hsum_rest_lt : (∑ i ∈ Finset.univ.erase j, (a i : ℝ)) < ∑ i ∈ Finset.univ.erase j, (w i * L) :=
    Finset.sum_lt_sum_of_nonempty hne (fun i _ => hblk i)
  have hrest_a : (a j : ℝ) + ∑ i ∈ Finset.univ.erase j, (a i : ℝ) = (g : ℝ) * (r : ℝ) := by
    rw [Finset.add_sum_erase Finset.univ (fun i => (a i : ℝ)) (Finset.mem_univ j), ← Nat.cast_sum, hsum_a, Nat.cast_mul]
  have hrest_w : w j + ∑ i ∈ Finset.univ.erase j, w i = W :=
    Finset.add_sum_erase Finset.univ w (Finset.mem_univ j)
  have hW_sub_nn : 0 ≤ ∑ i ∈ Finset.univ.erase j, w i := Finset.sum_nonneg (fun i _ => hw_nn i)
  rw [← Finset.sum_mul] at hsum_rest_lt
  have hrest_le : (∑ i ∈ Finset.univ.erase j, w i) * L ≤ (∑ i ∈ Finset.univ.erase j, w i) * ((r : ℝ) * x) :=
    mul_le_mul_of_nonneg_left hL_le hW_sub_nn
  have hrest_eq : (∑ i ∈ Finset.univ.erase j, w i) * ((r : ℝ) * x) = (x * W - x * w j) * (r : ℝ) := by
    have : ∑ i ∈ Finset.univ.erase j, w i = W - w j := by linarith
    rw [this]; ring
  linarith

/-- **THEOREM 3 (`[KF2A]`++ UNIVERSAL ALL-`m` NEAR-CEILING STRUCTURAL FREEZING, FORCED STRICT CYCLIC
MONOTONICITY, & MAXIMALLY EXPANDING RIGIDITY)**:
For **EVERY `m ≥ 2`**, **EVERY** completely arbitrary nontrivial positive integer `3x + 1` `m`-circuit `c`
(ZERO ordering, ZERO symmetry!), and **EVERY** `g ∣ gcd(S, K)` with `243 * m + m * g ≤ 243 * g`
(`r := K / g`, `x := log 3 / log 2`, `ε := x * G_m(x) - g`):
There exists a cyclic rotation `r0 : Fin m` (`c' := rotateMCircuitW19 c r0.1`) such that:
1. **Universal ALL-`m` Blockwise Structural Freezing**:
   `∀ j : Fin m, (x ^ (j.1 + 1) - ε) * (r : ℝ) < (c'.a j : ℝ) ∧ (c'.a j : ℝ) < x ^ (j.1 + 1) * (r : ℝ)`;
2. **Whenever `ε ≤ x * (x - 1)`** (true whenever `frac(x * G_m(x)) ≤ 0.927`, incl. ALL `m = 4..9`!):
   - **FORCED STRICT CYCLIC MONOTONICITY**: **`∀ i j : Fin m, i.1 < j.1 → c'.a i < c'.a j`** (`a'_0 < a'_1 < ... < a'_{m-1}`!);
   - **FORCED MAXIMALLY EXPANDING PATTERN**: **`expandingCountW19 c = m - 1`** (`E(c') = {0, ..., m - 2}`!);
   - **EXACT TWO-SIDED EXPONENTIAL GLOBAL RATIO CONE**:
     `((x ^ m - ε) / x) * (c'.a ⟨0, hm0⟩ : ℝ) < (c'.a ⟨m - 1, _⟩ : ℝ)` AND
     `(c'.a ⟨m - 1, _⟩ : ℝ) < (x ^ m / (x - ε)) * (c'.a ⟨0, hm0⟩ : ℝ)`! -/
theorem universal_all_m_near_ceiling_structural_freezing_and_forced_monotonicity {m : ℕ}
    (hm2 : 2 ≤ m) (c : W19GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW19 c)
    {g : ℕ} (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (h243 : 243 * m + m * g ≤ 243 * g) :
    have hm0 : 0 < m := by omega
    let K := ∑ j : Fin m, c.a j
    let r := K / g
    let x : ℝ := Real.log 3 / Real.log 2
    let eps : ℝ := x * geomSumW19 x m - (g : ℝ)
    ∃ r0 : Fin m,
      let c' := rotateMCircuitW19 c r0.1
      (∀ j : Fin m, (x ^ (j.1 + 1) - eps) * (r : ℝ) < (c'.a j : ℝ) ∧
        (c'.a j : ℝ) < x ^ (j.1 + 1) * (r : ℝ)) ∧
      (eps ≤ x * (x - 1) →
        (∀ i j : Fin m, i.1 < j.1 → c'.a i < c'.a j) ∧
        expandingCountW19 c = m - 1 ∧
        (x ^ m - eps) * (c'.a ⟨0, hm0⟩ : ℝ) < x * (c'.a ⟨m - 1, by omega⟩ : ℝ) ∧
        (x - eps) * (c'.a ⟨m - 1, by omega⟩ : ℝ) < x ^ m * (c'.a ⟨0, hm0⟩ : ℝ)) := by
  intro hm0 K r x eps
  set S := ∑ j : Fin m, (c.a j + c.d j)
  have hm1 : 1 ≤ m := by omega
  have hK1 : 1 ≤ K := le_trans (c.ha_pos ⟨0, hm0⟩)
    (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  obtain ⟨h3lt, hdiv⟩ := w19_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, hbern⟩ := hdiv hgS hgK
  have hK_eq : K = g * r := (Nat.mul_div_cancel' hgK).symm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (show 0 < r from Nat.lt_of_lt_of_le (by decide) hr5)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_lo := log3_div_log2_sharp_bounds_w19.1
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
  have hL_le_rx : L ≤ (r : ℝ) * x := L_le_r_x_of_243_w19 hm1 h3lt hr5 hbern h243
  obtain ⟨r0, hsuf, hlast_notE, _⟩ := exists_raney_boundary_suffix_le_one_w19 c hnt
  refine ⟨r0, ?_⟩
  set c' := rotateMCircuitW19 c r0.1
  have hnt' := rotateMCircuitW19_nontrivial c hnt r0.1
  have hsums := rotateMCircuitW19_sums c r0.1
  have hblk_gen : ∀ j : Fin m, (c'.a j : ℝ) < x ^ j.1 * L := by
    intro j
    have hb := block_lt_x_pow_e_mul_L_w19 c' hnt' hsuf j
    dsimp only at hb; rw [hsums.1, hsums.2.2] at hb
    have he_le : expandingPrefixCountW19 c' j ≤ j.1 := by
      unfold expandingPrefixCountW19
      have hcard : ((expandingSetW19 c').filter (fun i : Fin m => i.1 < j.1)).card ≤ (Finset.range j.1).card :=
        Finset.card_le_card_of_injOn (fun i : Fin m => i.1)
          (fun i hi => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hi).2)
          (fun i _ k _ hik => Fin.ext hik)
      rwa [Finset.card_range] at hcard
    exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_lt hx_gt1) he_le) (le_of_lt hL_pos))
  have hsum_c' : ∑ j : Fin m, c'.a j = g * r := by rw [hsums.1]; exact hK_eq
  have hW_eq : (∑ i : Fin m, x ^ i.1) = geomSumW19 x m := by
    unfold geomSumW19; exact Fin.sum_univ_eq_sum_range (fun i => x ^ i) m
  have hfreeze : ∀ j : Fin m,
      (x ^ (j.1 + 1) - eps) * (r : ℝ) < (c'.a j : ℝ) ∧ (c'.a j : ℝ) < x ^ (j.1 + 1) * (r : ℝ) := by
    intro j
    have hf := blockwise_structural_freezing_w19 hm2 c'.a (fun i => x ^ i.1) (fun _ => by positivity)
      hsum_c' hL_le_rx hblk_gen j
    dsimp only at hf; rw [hW_eq] at hf
    have hpow : x * x ^ j.1 = x ^ (j.1 + 1) := by rw [pow_succ']
    rw [hpow] at hf; exact hf
  refine ⟨hfreeze, ?_⟩
  intro heps
  -- (2a) Forced strict cyclic monotonicity `∀ i j, i.1 < j.1 → c'.a i < c'.a j`!
  have hmono : ∀ i j : Fin m, i.1 < j.1 → c'.a i < c'.a j := by
    intro i j hij
    have hi_ub := (hfreeze i).2
    have hj_lb := (hfreeze j).1
    have hgap : x ^ (i.1 + 1) ≤ x ^ (j.1 + 1) - eps := by
      have hi1_le_j : i.1 + 1 ≤ j.1 := by omega
      have hpow_ge : x ^ (i.1 + 1) ≤ x ^ j.1 := pow_le_pow_right₀ (le_of_lt hx_gt1) hi1_le_j
      have hx_le_xj : x ≤ x ^ j.1 := by
        calc x = x ^ (1 : ℕ) := (pow_one x).symm
          _ ≤ x ^ j.1 := pow_le_pow_right₀ (le_of_lt hx_gt1) (by omega)
      have hdiff : x * (x - 1) ≤ x ^ j.1 * (x - 1) := mul_le_mul_of_nonneg_right hx_le_xj (by linarith)
      have hstep : x ^ (j.1 + 1) - x ^ j.1 = x ^ j.1 * (x - 1) := by rw [pow_succ]; ring
      linarith
    have hlt_r : (c'.a i : ℝ) < (c'.a j : ℝ) := by
      calc (c'.a i : ℝ) < x ^ (i.1 + 1) * (r : ℝ) := hi_ub
        _ ≤ (x ^ (j.1 + 1) - eps) * (r : ℝ) := mul_le_mul_of_nonneg_right hgap (le_of_lt hr_pos)
        _ < (c'.a j : ℝ) := hj_lb
    exact_mod_cast hlt_r
  -- (2b) Forced maximally expanding pattern: `∀ j : Fin m, j.1 < m - 1 → j ∈ expandingSetW19 c'`!
  have hall_exp : ∀ j0 : Fin m, j0.1 < m - 1 → j0 ∈ expandingSetW19 c' := by
    intro j0 hj0_lt
    by_contra hj0_notE
    -- If `j0 ∉ E(c')`, then for EVERY `k > j0`, `e(k) ≤ k.1 - 1`, giving `K < (G_m - x^{m-1} + x^{j0}) * L`!
    have hblk_drop : ∀ k : Fin m, (c'.a k : ℝ) < (if k.1 ≤ j0.1 then x ^ k.1 else x ^ (k.1 - 1)) * L := by
      intro k
      have hb := block_lt_x_pow_e_mul_L_w19 c' hnt' hsuf k
      dsimp only at hb; rw [hsums.1, hsums.2.2] at hb
      split_ifs with hle
      · have he_le : expandingPrefixCountW19 c' k ≤ k.1 := by
          unfold expandingPrefixCountW19
          have hcard : ((expandingSetW19 c').filter (fun i : Fin m => i.1 < k.1)).card ≤ (Finset.range k.1).card :=
            Finset.card_le_card_of_injOn (fun i : Fin m => i.1)
              (fun i hi => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hi).2)
              (fun i _ l _ hil => Fin.ext hil)
          rwa [Finset.card_range] at hcard
        exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_lt hx_gt1) he_le) (le_of_lt hL_pos))
      · have hk_gt : j0.1 < k.1 := by omega
        have he_le : expandingPrefixCountW19 c' k ≤ k.1 - 1 := by
          unfold expandingPrefixCountW19
          have hcard : ((expandingSetW19 c').filter (fun i : Fin m => i.1 < k.1)).card ≤
              ((Finset.range k.1).erase j0.1).card := by
            refine Finset.card_le_card_of_injOn (fun i : Fin m => i.1) ?_ (fun i _ l _ hil => Fin.ext hil)
            intro i hi
            have hiE := (Finset.mem_filter.mp hi).1; have hilt := (Finset.mem_filter.mp hi).2
            rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_range]
            exact ⟨fun heq => hj0_notE (by rw [← Fin.ext heq]; exact hiE), hilt⟩
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk_gt), Finset.card_range] at hcard
          exact hcard
        exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_lt hx_gt1) he_le) (le_of_lt hL_pos))
    have hsum_drop := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hblk_drop k)
    rw [← Nat.cast_sum, hsums.1, ← Finset.sum_mul] at hsum_drop
    -- Evaluate `∑ k : Fin m, (if k.1 ≤ j0.1 then x ^ k.1 else x ^ (k.1 - 1)) = G_m(x) - x^{m - 1} + x^{j0.1}`!
    have hwt_drop : (∑ k : Fin m, if k.1 ≤ j0.1 then x ^ k.1 else x ^ (k.1 - 1)) =
        geomSumW19 x m - x ^ (m - 1) + x ^ j0.1 := by
      rw [Fin.sum_univ_eq_sum_range (fun u => if u ≤ j0.1 then x ^ u else x ^ (u - 1)) m]
      have hsplit1 : (∑ u ∈ Finset.range m, if u ≤ j0.1 then x ^ u else x ^ (u - 1)) =
          (∑ u ∈ Finset.range (j0.1 + 1), x ^ u) + ∑ u ∈ Finset.Ico (j0.1 + 1) m, x ^ (u - 1) := by
        have hm_split : m = (j0.1 + 1) + (m - (j0.1 + 1)) := by have := j0.2; omega
        rw [show Finset.range m = Finset.range ((j0.1 + 1) + (m - (j0.1 + 1))) from congrArg Finset.range hm_split,
          Finset.sum_range_add]
        have hA : (∑ u ∈ Finset.range (j0.1 + 1), if u ≤ j0.1 then x ^ u else x ^ (u - 1)) =
            ∑ u ∈ Finset.range (j0.1 + 1), x ^ u :=
          Finset.sum_congr rfl (fun u hu => by have := Finset.mem_range.mp hu; simp [show u ≤ j0.1 by omega])
        have hB : (∑ u ∈ Finset.range (m - (j0.1 + 1)), if j0.1 + 1 + u ≤ j0.1 then x ^ (j0.1 + 1 + u) else x ^ (j0.1 + 1 + u - 1)) =
            ∑ u ∈ Finset.Ico (j0.1 + 1) m, x ^ (u - 1) := by
          refine Finset.sum_bij (fun u _ => j0.1 + 1 + u) ?_ ?_ ?_ ?_
          · intro u hu; rw [Finset.mem_range] at hu; rw [Finset.mem_Ico]; omega
          · intro u1 _ u2 _ h; omega
          · intro v hv; rw [Finset.mem_Ico] at hv; exact ⟨v - (j0.1 + 1), Finset.mem_range.mpr (by omega), by omega⟩
          · intro u _; have hnot : ¬(j0.1 + 1 + u ≤ j0.1) := by omega
            simp only [hnot, ↓reduceIte]
        rw [hA, hB]
      have hIco : (∑ u ∈ Finset.Ico (j0.1 + 1) m, x ^ (u - 1)) = ∑ v ∈ Finset.Ico j0.1 (m - 1), x ^ v := by
        refine Finset.sum_bij (fun u _ => u - 1) ?_ ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_Ico] at hu ⊢; omega
        · intro u1 h1 u2 h2 h; rw [Finset.mem_Ico] at h1 h2; omega
        · intro v hv; rw [Finset.mem_Ico] at hv; exact ⟨v + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro _ _; rfl
      have hGm_split : geomSumW19 x m = (∑ u ∈ Finset.range (j0.1), x ^ u) + (∑ v ∈ Finset.Ico j0.1 (m - 1), x ^ v) + x ^ (m - 1) := by
        unfold geomSumW19
        have hm_sub : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_sub, Finset.sum_range_succ]
        congr 1
        rw [Finset.sum_range_add_sum_Ico (f := fun v => x ^ v) (by omega : j0.1 ≤ m - 1)]
      rw [hsplit1, hIco, Finset.sum_range_succ, hGm_split]; ring
    rw [hwt_drop] at hsum_drop
    have hdrop_nn : 0 ≤ geomSumW19 x m - x ^ (m - 1) + x ^ j0.1 := by
      have : x ^ (m - 1) ≤ geomSumW19 x m :=
        Finset.single_le_sum (f := fun i => x ^ i) (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
      have : (0 : ℝ) ≤ x ^ j0.1 := by positivity
      linarith
    have hK_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hK_eq
    have hlt_bad : (g : ℝ) * (r : ℝ) < (x * geomSumW19 x m - x ^ m + x ^ (j0.1 + 1)) * (r : ℝ) := by
      calc (g : ℝ) * (r : ℝ) = (K : ℝ) := hK_r.symm
        _ < (geomSumW19 x m - x ^ (m - 1) + x ^ j0.1) * L := hsum_drop
        _ ≤ (geomSumW19 x m - x ^ (m - 1) + x ^ j0.1) * ((r : ℝ) * x) := mul_le_mul_of_nonneg_left hL_le_rx hdrop_nn
        _ = (x * geomSumW19 x m - x ^ m + x ^ (j0.1 + 1)) * (r : ℝ) := by
            have hxm : x ^ (m - 1) * x = x ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm1]
            have hxj : x ^ j0.1 * x = x ^ (j0.1 + 1) := by rw [← pow_succ]
            nlinarith
    have hlt_eps : x ^ m - x ^ (j0.1 + 1) < eps := by
      have := lt_of_mul_lt_mul_right hlt_bad (le_of_lt hr_pos); linarith
    have hgap_big : x * (x - 1) ≤ x ^ m - x ^ (j0.1 + 1) := by
      have hj_le : j0.1 + 1 ≤ m - 1 := by omega
      have hpow1 : x ^ (j0.1 + 1) ≤ x ^ (m - 1) := pow_le_pow_right₀ (le_of_lt hx_gt1) hj_le
      have hxm1 : x ≤ x ^ (m - 1) := by
        calc x = x ^ (1 : ℕ) := (pow_one x).symm
          _ ≤ x ^ (m - 1) := pow_le_pow_right₀ (le_of_lt hx_gt1) (by omega)
      have hstep : x ^ m - x ^ (m - 1) = x ^ (m - 1) * (x - 1) := by
        have : x ^ m = x ^ (m - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hm1]
        linarith
      have : x * (x - 1) ≤ x ^ (m - 1) * (x - 1) := mul_le_mul_of_nonneg_right hxm1 (by linarith)
      linarith
    linarith
  have hE_eq : expandingSetW19 c' = Finset.univ.erase ⟨m - 1, by omega⟩ := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; constructor
    · intro hjE heq; exact hlast_notE (by rw [← heq]; exact hjE)
    · intro hne; exact hall_exp j (by have := j.2; have : j.1 ≠ m - 1 := fun h => hne (Fin.ext h); omega)
  have hexp_cnt : expandingCountW19 c = m - 1 := by
    rw [← rotateMCircuitW19_expandingCount c r0.1]
    unfold expandingCountW19
    rw [hE_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  -- (2c) Two-sided exponential ratio cone between `c'.a 0` and `c'.a (m - 1)`!
  have h0 := hfreeze ⟨0, hm0⟩
  have hm1f := hfreeze ⟨m - 1, by omega⟩
  dsimp only at h0 hm1f
  rw [Nat.sub_add_cancel hm1] at hm1f
  rw [pow_one] at h0
  have hratio_lo : (x ^ m - eps) * (c'.a ⟨0, hm0⟩ : ℝ) < x * (c'.a ⟨m - 1, by omega⟩ : ℝ) := by
    have hxeps_pos : 0 < x ^ m - eps := by
      have : x ^ (2 : ℕ) ≤ x ^ m := pow_le_pow_right₀ (le_of_lt hx_gt1) hm2
      nlinarith
    have h1 : (x ^ m - eps) * (c'.a ⟨0, hm0⟩ : ℝ) < (x ^ m - eps) * (x * (r : ℝ)) :=
      mul_lt_mul_of_pos_left h0.2 hxeps_pos
    have h2 : x * ((x ^ m - eps) * (r : ℝ)) < x * (c'.a ⟨m - 1, by omega⟩ : ℝ) :=
      mul_lt_mul_of_pos_left hm1f.1 (by linarith)
    linarith
  have hratio_hi : (x - eps) * (c'.a ⟨m - 1, by omega⟩ : ℝ) < x ^ m * (c'.a ⟨0, hm0⟩ : ℝ) := by
    have hxeps_pos : 0 < x - eps := by
      have hx_hi := log3_div_log2_sharp_bounds_w19.2.1; nlinarith
    have h1 : (x - eps) * (c'.a ⟨m - 1, by omega⟩ : ℝ) < (x - eps) * (x ^ m * (r : ℝ)) :=
      mul_lt_mul_of_pos_left hm1f.2 hxeps_pos
    have h2 : x ^ m * ((x - eps) * (r : ℝ)) < x ^ m * (c'.a ⟨0, hm0⟩ : ℝ) :=
      mul_lt_mul_of_pos_left h0.1 (by positivity)
    linarith
  exact ⟨hmono, hexp_cnt, hratio_lo, hratio_hi⟩

/-- Helper turning `universal_all_m_near_ceiling_structural_freezing_and_forced_monotonicity` into pure-`ℕ` ratio cones! -/
private lemma general_near_ceiling_nat_cone_helper_w19 {m g Lnum Unum : ℕ}
    (hm2 : 2 ≤ m) (c : W19GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW19 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (h243 : 243 * m + m * g ≤ 243 * g)
    (heps_ok : (485 / 306 : ℝ) * geomSumW19 (485 / 306 : ℝ) m - (g : ℝ) ≤ (84 / 53 : ℝ) * ((84 / 53 : ℝ) - 1))
    (hlo : (Lnum : ℝ) * (485 / 306 : ℝ) ≤
      1000 * ((84 / 53 : ℝ) ^ m - ((485 / 306 : ℝ) * geomSumW19 (485 / 306 : ℝ) m - (g : ℝ))))
    (hhi : 1000 * (485 / 306 : ℝ) ^ m ≤
      (Unum : ℝ) * ((84 / 53 : ℝ) - ((485 / 306 : ℝ) * geomSumW19 (485 / 306 : ℝ) m - (g : ℝ)))) :
    have hm0 : 0 < m := by omega
    ∃ r0 : Fin m,
      let c' := rotateMCircuitW19 c r0.1
      (∀ i j : Fin m, i.1 < j.1 → c'.a i < c'.a j) ∧
      expandingCountW19 c = m - 1 ∧
      Lnum * c'.a ⟨0, hm0⟩ < 1000 * c'.a ⟨m - 1, by omega⟩ ∧
      1000 * c'.a ⟨m - 1, by omega⟩ < Unum * c'.a ⟨0, hm0⟩ := by
  intro hm0
  obtain ⟨r0, _, hrig⟩ := universal_all_m_near_ceiling_structural_freezing_and_forced_monotonicity hm2 c hnt hgS hgK h243
  set x := Real.log 3 / Real.log 2
  have hx_lo := log3_div_log2_sharp_bounds_w19.1
  have hx_hi := log3_div_log2_sharp_bounds_w19.2.1
  have hx_nn : 0 ≤ x := by linarith
  have hGm_hi : geomSumW19 x m ≤ geomSumW19 (485 / 306 : ℝ) m := geomSumW19_mono hx_nn (le_of_lt hx_hi) m
  have hGm_nn : 0 ≤ geomSumW19 x m := by unfold geomSumW19; exact Finset.sum_nonneg (fun _ _ => by positivity)
  have heps_hi : x * geomSumW19 x m - (g : ℝ) ≤ (485 / 306 : ℝ) * geomSumW19 (485 / 306 : ℝ) m - (g : ℝ) := by
    have := mul_le_mul (le_of_lt hx_hi) hGm_hi hGm_nn (by norm_num); linarith
  have hxx_lo : (84 / 53 : ℝ) * ((84 / 53 : ℝ) - 1) ≤ x * (x - 1) := by nlinarith only [hx_lo]
  obtain ⟨hmono, hexp, hrat_lo, hrat_hi⟩ := hrig (by linarith)
  set c' := rotateMCircuitW19 c r0.1
  have ha0_pos : (0 : ℝ) < (c'.a ⟨0, hm0⟩ : ℝ) := by exact_mod_cast (by have := c'.ha_pos ⟨0, hm0⟩; omega : 0 < c'.a ⟨0, hm0⟩)
  have ham1_pos : (0 : ℝ) < (c'.a ⟨m - 1, by omega⟩ : ℝ) := by
    exact_mod_cast (by have := c'.ha_pos ⟨m - 1, by omega⟩; omega : 0 < c'.a ⟨m - 1, by omega⟩)
  have hxm_lo : (84 / 53 : ℝ) ^ m ≤ x ^ m := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) m
  have hxm_hi : x ^ m ≤ (485 / 306 : ℝ) ^ m := pow_le_pow_left₀ hx_nn (le_of_lt hx_hi) m
  have hlo_nat : Lnum * c'.a ⟨0, hm0⟩ < 1000 * c'.a ⟨m - 1, by omega⟩ := by
    have h1 : (Lnum : ℝ) * (485 / 306 : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) <
        1000 * ((485 / 306 : ℝ) * (c'.a ⟨m - 1, by omega⟩ : ℝ)) := by
      have ha : (Lnum : ℝ) * (485 / 306 : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) ≤
          1000 * ((x ^ m - (x * geomSumW19 x m - (g : ℝ))) * (c'.a ⟨0, hm0⟩ : ℝ)) := by
        have hcoef : (Lnum : ℝ) * (485 / 306 : ℝ) ≤ 1000 * (x ^ m - (x * geomSumW19 x m - (g : ℝ))) := by linarith
        nlinarith only [hcoef, ha0_pos]
      have hb : x * (c'.a ⟨m - 1, by omega⟩ : ℝ) ≤ (485 / 306 : ℝ) * (c'.a ⟨m - 1, by omega⟩ : ℝ) :=
        mul_le_mul_of_nonneg_right (le_of_lt hx_hi) (le_of_lt ham1_pos)
      linarith
    have h2 : (Lnum : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) < 1000 * (c'.a ⟨m - 1, by omega⟩ : ℝ) := by linarith
    exact_mod_cast h2
  have hhi_nat : 1000 * c'.a ⟨m - 1, by omega⟩ < Unum * c'.a ⟨0, hm0⟩ := by
    have hden_pos : (0 : ℝ) < (84 / 53 : ℝ) - ((485 / 306 : ℝ) * geomSumW19 (485 / 306 : ℝ) m - (g : ℝ)) := by linarith
    have h1 : (Unum : ℝ) * ((x - (x * geomSumW19 x m - (g : ℝ))) * (c'.a ⟨m - 1, by omega⟩ : ℝ)) <
        (Unum : ℝ) * (x ^ m * (c'.a ⟨0, hm0⟩ : ℝ)) := by
      have hUpos : (0 : ℝ) < (Unum : ℝ) := by
        have : (0 : ℝ) < 1000 * (485 / 306 : ℝ) ^ m := by positivity
        nlinarith only [this, hhi, hden_pos]
      exact mul_lt_mul_of_pos_left hrat_hi hUpos
    have h2 : 1000 * (485 / 306 : ℝ) ^ m * (c'.a ⟨m - 1, by omega⟩ : ℝ) <
        (485 / 306 : ℝ) ^ m * ((Unum : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ)) := by
      have hca : 1000 * (485 / 306 : ℝ) ^ m ≤ (Unum : ℝ) * (x - (x * geomSumW19 x m - (g : ℝ))) := by
        have : (84 / 53 : ℝ) - ((485 / 306 : ℝ) * geomSumW19 (485 / 306 : ℝ) m - (g : ℝ)) ≤
            x - (x * geomSumW19 x m - (g : ℝ)) := by linarith
        nlinarith only [hhi, this, Nat.cast_nonneg (α := ℝ) Unum]
      have hcb : (Unum : ℝ) * (x ^ m * (c'.a ⟨0, hm0⟩ : ℝ)) ≤
          (485 / 306 : ℝ) ^ m * ((Unum : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ)) := by
        have hnn : (0 : ℝ) ≤ (Unum : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) := mul_nonneg (Nat.cast_nonneg _) (le_of_lt ha0_pos)
        nlinarith only [hxm_hi, hnn]
      nlinarith only [hca, h1, hcb, ham1_pos]
    have hpow_pos : (0 : ℝ) < (485 / 306 : ℝ) ^ m := by positivity
    have h3 : (485 / 306 : ℝ) ^ m * (1000 * (c'.a ⟨m - 1, by omega⟩ : ℝ)) <
        (485 / 306 : ℝ) ^ m * ((Unum : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ)) := by linarith
    have h4 := lt_of_mul_lt_mul_left h3 (le_of_lt hpow_pos)
    exact_mod_cast h4
  exact ⟨r0, hmono, hexp, hlo_nat, hhi_nat⟩

/-- Helper turning `q`-spaced blockwise structural freezing into pure-`ℕ` ultra-razor cones! -/
private lemma q_spaced_near_ceiling_nat_cone_helper_w19 {q k g Lnum Unum Alo Ahi : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k)
    (c : W19GeneralMCircuitPos (q * k)) (hnt : IsNontrivialMCircuitW19 c)
    (hqs : IsQSpacedExpandingW19 c)
    (hgS : g ∣ ∑ j : Fin (q * k), (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin (q * k), c.a j)
    (h243 : 243 * (q * k) + (q * k) * g ≤ 243 * g)
    (hAlo : (Alo : ℝ) ≤ 1000 * ((84 / 53 : ℝ) ^ (k + 1) - ((1539 / 971 : ℝ) * qSpacedWeightW19 (1539 / 971 : ℝ) q k - (g : ℝ))))
    (hAhi : 1000 * (1539 / 971 : ℝ) ^ (k + 1) ≤ (Ahi : ℝ))
    (hlo : (Lnum : ℝ) * (1539 / 971 : ℝ) ≤
      1000 * ((84 / 53 : ℝ) ^ (k + 1) - ((1539 / 971 : ℝ) * qSpacedWeightW19 (1539 / 971 : ℝ) q k - (g : ℝ))))
    (hhi : 1000 * (1539 / 971 : ℝ) ^ (k + 1) ≤
      (Unum : ℝ) * ((84 / 53 : ℝ) - ((1539 / 971 : ℝ) * qSpacedWeightW19 (1539 / 971 : ℝ) q k - (g : ℝ))))
    (hden_pos : (0 : ℝ) < (84 / 53 : ℝ) - ((1539 / 971 : ℝ) * qSpacedWeightW19 (1539 / 971 : ℝ) q k - (g : ℝ))) :
    have hm0 : 0 < q * k := Nat.mul_pos (by omega) (by omega)
    let K := ∑ j : Fin (q * k), c.a j
    ∃ r0 : Fin (q * k),
      let c' := rotateMCircuitW19 c r0.1
      Alo * (K / g) < 1000 * c'.a ⟨q * k - 1, by omega⟩ ∧
      1000 * c'.a ⟨q * k - 1, by omega⟩ < Ahi * (K / g) ∧
      Lnum * c'.a ⟨0, hm0⟩ < 1000 * c'.a ⟨q * k - 1, by omega⟩ ∧
      1000 * c'.a ⟨q * k - 1, by omega⟩ < Unum * c'.a ⟨0, hm0⟩ := by
  intro hm0 K
  let m := q * k
  have hm2 : 2 ≤ m := Nat.le_trans hq (Nat.le_mul_of_pos_right q hk)
  set S := ∑ j : Fin (q * k), (c.a j + c.d j)
  set r := K / g
  have hK_eq : K = g * r := (Nat.mul_div_cancel' hgK).symm
  obtain ⟨h3lt, hdiv⟩ := w19_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, hbern⟩ := hdiv hgS hgK
  have hL_le_rx := L_le_r_x_of_243_w19 (by omega : 1 ≤ m) h3lt hr5 hbern h243
  obtain ⟨r0, hblk, _⟩ := q_spaced_block_bounds_w19 hq hk c hnt hqs
  refine ⟨r0, ?_⟩
  set c' := rotateMCircuitW19 c r0.1
  have hsums := rotateMCircuitW19_sums c r0.1
  have hsum_c' : ∑ j : Fin (q * k), c'.a j = g * r := by rw [hsums.1]; exact hK_eq
  set x := Real.log 3 / Real.log 2
  let wf : Fin (q * k) → ℝ := fun u => if u.1 % q = 0 then x ^ (u.1 / q) else x ^ (u.1 / q + 1)
  have hx_lo := log3_div_log2_sharp_bounds_w19.1
  have hx_hi2 := log3_div_log2_sharp_bounds_w19.2.2
  have hx_nn : 0 ≤ x := by linarith
  have hw_nn : ∀ u : Fin (q * k), 0 ≤ wf u := by intro u; dsimp only [wf]; split_ifs <;> positivity
  have hW_eq : (∑ u : Fin (q * k), wf u) = qSpacedWeightW19 x q k := by
    dsimp only [wf]
    rw [Fin.sum_univ_eq_sum_range (fun u : ℕ => if u % q = 0 then x ^ (u / q) else x ^ (u / q + 1)) m,
        q_spaced_sum_identity_w19 x (by omega) k]
  have hf0 := blockwise_structural_freezing_w19 hm2 c'.a wf hw_nn hsum_c' hL_le_rx hblk ⟨0, hm0⟩
  have hfm := blockwise_structural_freezing_w19 hm2 c'.a wf hw_nn hsum_c' hL_le_rx hblk ⟨q * k - 1, by omega⟩
  dsimp only at hf0 hfm
  rw [hW_eq] at hf0 hfm
  have hwf0 : wf ⟨0, hm0⟩ = 1 := by dsimp only [wf]; simp
  have hwfm : wf ⟨q * k - 1, by omega⟩ = x ^ k := by
    dsimp only [wf]
    have hqkm1 : q * k - 1 = q * (k - 1) + (q - 1) := by
      have : k = (k - 1) + 1 := by omega
      calc q * k - 1 = q * ((k - 1) + 1) - 1 := by rw [← this]
        _ = q * (k - 1) + (q - 1) := by rw [mul_add, mul_one]; omega
    have hmod : (q * k - 1) % q = q - 1 := by
      rw [hqkm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : q - 1 < q)]
    have hdivq : (q * k - 1) / q = k - 1 := by
      rw [hqkm1, Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt (by omega : q - 1 < q), add_zero]
    have hne0 : (q * k - 1) % q ≠ 0 := by rw [hmod]; omega
    simp only [hne0, ↓reduceIte, hdivq, Nat.sub_add_cancel hk]
  rw [hwf0, mul_one] at hf0
  rw [hwfm, show x * x ^ k = x ^ (k + 1) by rw [pow_succ']] at hfm
  set eps := x * qSpacedWeightW19 x q k - (g : ℝ)
  have hwt_hi : qSpacedWeightW19 x q k ≤ qSpacedWeightW19 (1539 / 971 : ℝ) q k :=
    qSpacedWeightW19_mono hx_nn (le_of_lt hx_hi2) q k
  have hwt_nn : 0 ≤ qSpacedWeightW19 x q k := by
    rw [← hW_eq]; exact Finset.sum_nonneg (fun u _ => hw_nn u)
  have heps_hi : eps ≤ (1539 / 971 : ℝ) * qSpacedWeightW19 (1539 / 971 : ℝ) q k - (g : ℝ) := by
    have := mul_le_mul (le_of_lt hx_hi2) hwt_hi hwt_nn (by norm_num); dsimp only [eps]; linarith
  have hxkp1_lo : (84 / 53 : ℝ) ^ (k + 1) ≤ x ^ (k + 1) := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) (k + 1)
  have hxkp1_hi : x ^ (k + 1) ≤ (1539 / 971 : ℝ) ^ (k + 1) := pow_le_pow_left₀ hx_nn (le_of_lt hx_hi2) (k + 1)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (show 0 < r from Nat.lt_of_lt_of_le (by decide) hr5)
  have ha0_pos : (0 : ℝ) < (c'.a ⟨0, hm0⟩ : ℝ) := by exact_mod_cast (by have := c'.ha_pos ⟨0, hm0⟩; omega : 0 < c'.a ⟨0, hm0⟩)
  have ham_pos : (0 : ℝ) < (c'.a ⟨q * k - 1, by omega⟩ : ℝ) := by
    exact_mod_cast (by have := c'.ha_pos ⟨q * k - 1, by omega⟩; omega : 0 < c'.a ⟨q * k - 1, by omega⟩)
  have hAlo_nat : Alo * r < 1000 * c'.a ⟨q * k - 1, by omega⟩ := by
    have h1 : (Alo : ℝ) * (r : ℝ) < 1000 * (c'.a ⟨q * k - 1, by omega⟩ : ℝ) := by
      have hc : (Alo : ℝ) ≤ 1000 * (x ^ (k + 1) - eps) := by linarith
      nlinarith only [hc, hfm.1, hr_pos]
    exact_mod_cast h1
  have hAhi_nat : 1000 * c'.a ⟨q * k - 1, by omega⟩ < Ahi * r := by
    have h1 : 1000 * (c'.a ⟨q * k - 1, by omega⟩ : ℝ) < (Ahi : ℝ) * (r : ℝ) := by
      have hc : 1000 * x ^ (k + 1) ≤ (Ahi : ℝ) := by linarith
      nlinarith only [hc, hfm.2, hr_pos]
    exact_mod_cast h1
  have hlo_nat : Lnum * c'.a ⟨0, hm0⟩ < 1000 * c'.a ⟨q * k - 1, by omega⟩ := by
    have hxeps_pos : 0 < x ^ (k + 1) - eps := by
      have : (84 / 53 : ℝ) ≤ (84 / 53 : ℝ) ^ (k + 1) := by
        calc (84 / 53 : ℝ) = (84 / 53 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ (84 / 53 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hrat_lo : (x ^ (k + 1) - eps) * (c'.a ⟨0, hm0⟩ : ℝ) < x * (c'.a ⟨q * k - 1, by omega⟩ : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hf0.2 hxeps_pos
      have h2 := mul_lt_mul_of_pos_left hfm.1 (by linarith : 0 < x)
      linarith
    have h1 : (Lnum : ℝ) * (1539 / 971 : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) <
        1000 * ((1539 / 971 : ℝ) * (c'.a ⟨q * k - 1, by omega⟩ : ℝ)) := by
      have hca : (Lnum : ℝ) * (1539 / 971 : ℝ) ≤ 1000 * (x ^ (k + 1) - eps) := by linarith
      have hcb : x * (c'.a ⟨q * k - 1, by omega⟩ : ℝ) ≤ (1539 / 971 : ℝ) * (c'.a ⟨q * k - 1, by omega⟩ : ℝ) :=
        mul_le_mul_of_nonneg_right (le_of_lt hx_hi2) (le_of_lt ham_pos)
      nlinarith only [hca, hrat_lo, hcb, ha0_pos]
    have h2 : (Lnum : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) < 1000 * (c'.a ⟨q * k - 1, by omega⟩ : ℝ) := by linarith
    exact_mod_cast h2
  have hhi_nat : 1000 * c'.a ⟨q * k - 1, by omega⟩ < Unum * c'.a ⟨0, hm0⟩ := by
    have hxeps_pos : 0 < x - eps := by linarith
    have hrat_hi : (x - eps) * (c'.a ⟨q * k - 1, by omega⟩ : ℝ) < x ^ (k + 1) * (c'.a ⟨0, hm0⟩ : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hfm.2 hxeps_pos
      have h2 := mul_lt_mul_of_pos_left hf0.1 (by positivity : 0 < x ^ (k + 1))
      linarith
    have hUpos : (0 : ℝ) < (Unum : ℝ) := by
      have : (0 : ℝ) < 1000 * (1539 / 971 : ℝ) ^ (k + 1) := by positivity
      nlinarith only [this, hhi, hden_pos]
    have h1 := mul_lt_mul_of_pos_left hrat_hi hUpos
    have hca : 1000 * (1539 / 971 : ℝ) ^ (k + 1) ≤ (Unum : ℝ) * (x - eps) := by
      have : (84 / 53 : ℝ) - ((1539 / 971 : ℝ) * qSpacedWeightW19 (1539 / 971 : ℝ) q k - (g : ℝ)) ≤ x - eps := by linarith
      nlinarith only [hhi, this, Nat.cast_nonneg (α := ℝ) Unum]
    have hcb : (Unum : ℝ) * (x ^ (k + 1) * (c'.a ⟨0, hm0⟩ : ℝ)) ≤
        (1539 / 971 : ℝ) ^ (k + 1) * ((Unum : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ)) := by
      have hnn : (0 : ℝ) ≤ (Unum : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) := mul_nonneg (le_of_lt hUpos) (le_of_lt ha0_pos)
      nlinarith only [hxkp1_hi, hnn]
    have hpow_pos : (0 : ℝ) < (1539 / 971 : ℝ) ^ (k + 1) := by positivity
    have h3 : (1539 / 971 : ℝ) ^ (k + 1) * (1000 * (c'.a ⟨q * k - 1, by omega⟩ : ℝ)) <
        (1539 / 971 : ℝ) ^ (k + 1) * ((Unum : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ)) := by
      nlinarith only [hca, h1, hcb, ham_pos]
    have h4 := lt_of_mul_lt_mul_left h3 (le_of_lt hpow_pos)
    exact_mod_cast h4
  exact ⟨hAlo_nat, hAhi_nat, hlo_nat, hhi_nat⟩

/-- **THEOREM 4 (ALL-`r` PURE-`ℕ` FORCED STRICT CYCLIC MONOTONICITY, EXACT EXPANDING COUNT, & ULTRA-RAZOR
TWO-SIDED GLOBAL RATIO CONES ACROSS 8 FLAGSHIP NEAR-CEILING CONFIGURATIONS — `[KF2A]`++!)**:
Unconditional ALL-`r` (`∀ K ≥ 1`, ZERO ordering, ZERO symmetry!) pure-`ℕ` structural freezing:
- **General `m = 4..9`** (`g = 14, 24, 40, 65, 105, 168`): EVERY surviving circuit has `expandingCount = m - 1`,
  forced strict cyclic monotonicity `a'_0 < a'_1 < ... < a'_{m-1}`, AND exact pure-`ℕ` two-sided ratio cones:
  * `(4, 14)`: `(3735/1000, 5280/1000)`; `(5, 24)`: `(6062/1000, 8384/1000)`;
  * `(6, 40)`: `(9845/1000, 11834/1000)`; `(7, 65)`: `(15614/1000, 20722/1000)`;
  * `(8, 105)`: `(24994/1000, 28714/1000)`; `(9, 168)`: `(39609/1000, 49911/1000)`;
- **Alt `q = 2, m = 10, g = 63`**: ALL-`r` **`3.7%`-wide razor cone** `9967 a'_0 < 1000 a'_9 < 10339 a'_0`
  AND **`0.38%`-wide amplitude lock** `15795 (K/63) < 1000 a'_9 < 15855 (K/63)`;
- **`q = 3, m = 12, g = 60`**: ALL-`r` **`0.24%`-wide ULTRA-RAZOR CONE** `6307 a'_0 < 1000 a'_{11} < 6322 a'_0`
  AND **`0.06%`-wide amplitude lock** `9997 (K/60) < 1000 a'_{11} < 10003 (K/60)`! -/
theorem universal_all_r_near_ceiling_pure_nat_ratio_cones :
    -- (A) Completely General `m = 4..9` (`g = 14, 24, 40, 65, 105, 168`):
    ((∀ (c : W19GeneralMCircuitPos 4), IsNontrivialMCircuitW19 c →
        14 ∣ ∑ j, (c.a j + c.d j) → 14 ∣ ∑ j, c.a j →
        ∃ r0 : Fin 4, let c' := rotateMCircuitW19 c r0.1
          (∀ i j : Fin 4, i.1 < j.1 → c'.a i < c'.a j) ∧ expandingCountW19 c = 3 ∧
          3735 * c'.a 0 < 1000 * c'.a 3 ∧ 1000 * c'.a 3 < 5280 * c'.a 0) ∧
     (∀ (c : W19GeneralMCircuitPos 5), IsNontrivialMCircuitW19 c →
        24 ∣ ∑ j, (c.a j + c.d j) → 24 ∣ ∑ j, c.a j →
        ∃ r0 : Fin 5, let c' := rotateMCircuitW19 c r0.1
          (∀ i j : Fin 5, i.1 < j.1 → c'.a i < c'.a j) ∧ expandingCountW19 c = 4 ∧
          6062 * c'.a 0 < 1000 * c'.a 4 ∧ 1000 * c'.a 4 < 8384 * c'.a 0) ∧
     (∀ (c : W19GeneralMCircuitPos 6), IsNontrivialMCircuitW19 c →
        40 ∣ ∑ j, (c.a j + c.d j) → 40 ∣ ∑ j, c.a j →
        ∃ r0 : Fin 6, let c' := rotateMCircuitW19 c r0.1
          (∀ i j : Fin 6, i.1 < j.1 → c'.a i < c'.a j) ∧ expandingCountW19 c = 5 ∧
          9845 * c'.a 0 < 1000 * c'.a 5 ∧ 1000 * c'.a 5 < 11834 * c'.a 0) ∧
     (∀ (c : W19GeneralMCircuitPos 7), IsNontrivialMCircuitW19 c →
        65 ∣ ∑ j, (c.a j + c.d j) → 65 ∣ ∑ j, c.a j →
        ∃ r0 : Fin 7, let c' := rotateMCircuitW19 c r0.1
          (∀ i j : Fin 7, i.1 < j.1 → c'.a i < c'.a j) ∧ expandingCountW19 c = 6 ∧
          15614 * c'.a 0 < 1000 * c'.a 6 ∧ 1000 * c'.a 6 < 20722 * c'.a 0) ∧
     (∀ (c : W19GeneralMCircuitPos 8), IsNontrivialMCircuitW19 c →
        105 ∣ ∑ j, (c.a j + c.d j) → 105 ∣ ∑ j, c.a j →
        ∃ r0 : Fin 8, let c' := rotateMCircuitW19 c r0.1
          (∀ i j : Fin 8, i.1 < j.1 → c'.a i < c'.a j) ∧ expandingCountW19 c = 7 ∧
          24994 * c'.a 0 < 1000 * c'.a 7 ∧ 1000 * c'.a 7 < 28714 * c'.a 0) ∧
     (∀ (c : W19GeneralMCircuitPos 9), IsNontrivialMCircuitW19 c →
        168 ∣ ∑ j, (c.a j + c.d j) → 168 ∣ ∑ j, c.a j →
        ∃ r0 : Fin 9, let c' := rotateMCircuitW19 c r0.1
          (∀ i j : Fin 9, i.1 < j.1 → c'.a i < c'.a j) ∧ expandingCountW19 c = 8 ∧
          39609 * c'.a 0 < 1000 * c'.a 8 ∧ 1000 * c'.a 8 < 49911 * c'.a 0)) ∧
    -- (B) Alt `q = 2, m = 10, g = 63` (`3.7%`-wide cone!) & `q = 3, m = 12, g = 60` (`0.24%`-wide ULTRA-RAZOR CONE!):
    ((∀ (c : W19GeneralMCircuitPos (2 * 5)), IsNontrivialMCircuitW19 c → IsQSpacedExpandingW19 c →
        63 ∣ ∑ j, (c.a j + c.d j) → 63 ∣ ∑ j, c.a j →
        ∃ r0 : Fin (2 * 5), let c' := rotateMCircuitW19 c r0.1
          15795 * ((∑ j, c.a j) / 63) < 1000 * c'.a ⟨9, by decide⟩ ∧
          1000 * c'.a ⟨9, by decide⟩ < 15855 * ((∑ j, c.a j) / 63) ∧
          9967 * c'.a ⟨0, by decide⟩ < 1000 * c'.a ⟨9, by decide⟩ ∧
          1000 * c'.a ⟨9, by decide⟩ < 10339 * c'.a ⟨0, by decide⟩) ∧
     (∀ (c : W19GeneralMCircuitPos (3 * 4)), IsNontrivialMCircuitW19 c → IsQSpacedExpandingW19 c →
        60 ∣ ∑ j, (c.a j + c.d j) → 60 ∣ ∑ j, c.a j →
        ∃ r0 : Fin (3 * 4), let c' := rotateMCircuitW19 c r0.1
          9997 * ((∑ j, c.a j) / 60) < 1000 * c'.a ⟨11, by decide⟩ ∧
          1000 * c'.a ⟨11, by decide⟩ < 10003 * ((∑ j, c.a j) / 60) ∧
          6307 * c'.a ⟨0, by decide⟩ < 1000 * c'.a ⟨11, by decide⟩ ∧
          1000 * c'.a ⟨11, by decide⟩ < 6322 * c'.a ⟨0, by decide⟩)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro c hnt hgS hgK
    exact general_near_ceiling_nat_cone_helper_w19 (Lnum := 3735) (Unum := 5280) (by decide) c hnt hgS hgK (by decide)
      (by norm_num [geomSumW19, Finset.sum_range_succ])
      (by norm_num [geomSumW19, Finset.sum_range_succ])
      (by norm_num [geomSumW19, Finset.sum_range_succ])
  · intro c hnt hgS hgK
    exact general_near_ceiling_nat_cone_helper_w19 (Lnum := 6062) (Unum := 8384) (by decide) c hnt hgS hgK (by decide)
      (by norm_num [geomSumW19, Finset.sum_range_succ])
      (by norm_num [geomSumW19, Finset.sum_range_succ])
      (by norm_num [geomSumW19, Finset.sum_range_succ])
  · intro c hnt hgS hgK
    exact general_near_ceiling_nat_cone_helper_w19 (Lnum := 9845) (Unum := 11834) (by decide) c hnt hgS hgK (by decide)
      (by norm_num [geomSumW19, Finset.sum_range_succ])
      (by norm_num [geomSumW19, Finset.sum_range_succ])
      (by norm_num [geomSumW19, Finset.sum_range_succ])
  · intro c hnt hgS hgK
    exact general_near_ceiling_nat_cone_helper_w19 (Lnum := 15614) (Unum := 20722) (by decide) c hnt hgS hgK (by decide)
      (by norm_num [geomSumW19, Finset.sum_range_succ])
      (by norm_num [geomSumW19, Finset.sum_range_succ])
      (by norm_num [geomSumW19, Finset.sum_range_succ])
  · intro c hnt hgS hgK
    exact general_near_ceiling_nat_cone_helper_w19 (Lnum := 24994) (Unum := 28714) (by decide) c hnt hgS hgK (by decide)
      (by norm_num [geomSumW19, Finset.sum_range_succ])
      (by norm_num [geomSumW19, Finset.sum_range_succ])
      (by norm_num [geomSumW19, Finset.sum_range_succ])
  · intro c hnt hgS hgK
    exact general_near_ceiling_nat_cone_helper_w19 (Lnum := 39609) (Unum := 49911) (by decide) c hnt hgS hgK (by decide)
      (by norm_num [geomSumW19, Finset.sum_range_succ])
      (by norm_num [geomSumW19, Finset.sum_range_succ])
      (by norm_num [geomSumW19, Finset.sum_range_succ])
  -- Alt `q = 2, m = 10, g = 63`:
  · intro c hnt hqs hgS hgK
    exact q_spaced_near_ceiling_nat_cone_helper_w19 (Lnum := 9967) (Unum := 10339) (Alo := 15795) (Ahi := 15855)
      (by decide) (by decide) c hnt hqs hgS hgK (by decide)
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])
      (by norm_num)
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])
  -- `q = 3, m = 12, g = 60`:
  · intro c hnt hqs hgS hgK
    exact q_spaced_near_ceiling_nat_cone_helper_w19 (Lnum := 6307) (Unum := 6322) (Alo := 9997) (Ahi := 10003)
      (by decide) (by decide) c hnt hqs hgS hgK (by decide)
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])
      (by norm_num)
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])
      (by norm_num [qSpacedWeightW19, geomSumW19, Finset.sum_range_succ])

end UniversalNearCeilingRigidityAndForcedMonotonicity

/-! ### §3. Mandatory Double Falsification (`3x - 1` & 6 `r = 5` `ℤ_{(2)}` Witnesses) & Master Capstone -/

section MandatoryDoubleFalsificationAndCapstone

/-- Positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `3x + 1` `m`-circuit witness. -/
def IsValidRationalMCircuitW19 {m : ℕ} (a d : Fin m → ℕ) (w : Fin m → ℚ) : Prop :=
  ∃ hm : 0 < m,
    ∀ j : Fin m,
      1 ≤ a j ∧ 1 ≤ d j ∧
      0 < w j ∧
      (w j).num % 2 = 1 ∧ (w j).den % 2 = 1 ∧
      0 < (2 : ℚ) ^ (a j) * w j - 1 ∧
      (3 : ℚ) ^ (a j) * w j - 1 =
        (2 : ℚ) ^ (d j) * ((2 : ℚ) ^ (a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩) *
          w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩ - 1)

/-- **THEOREM 5 (MANDATORY BRUTAL DOUBLE FALSIFICATION — `3x - 1` CYCLES + ALL 6 `r = 5` (`7^K 2^S ≤ 22^K`)
SEPARATING `ℤ_{(2)}` RATIONAL `m`-CIRCUITS `W1..W6`)**:
1. **`3x - 1` `1`-circuit `{5, 7}`** AND **actual `3x - 1` `2`-circuit `{17, 25, 37, 55, 41, 61, 91}`**;
2. **6 explicit odd/odd `ℤ_{(2)}` rational `3x + 1` `m`-circuits** (ALL at `r = 5`, satisfying `7^K 2^S ≤ 22^K`!)
   strictly separating BOTH the fractional-resonance `r`-kills AND the forced strict monotonicity / ultra-razor cones:
   - `W1` (`Gen m = 4, g = 14, r = 5 ≤ 41`, ratio `18/17 < 3.735`);
   - `W2` (`Gen m = 5, g = 24, r = 5 ≤ 88`, ratio `25/23 < 6.062`);
   - `W3` (`Gen m = 6, g = 40, r = 5 ≤ 283`, ratio `34/33 < 9.845`);
   - `W4` (`Alt m = 8, g = 37, r = 5 ≤ 262`);
   - `W5` (`Alt m = 10, g = 63, r = 5 ≤ 2,049`, `a_9 = 1 < 15.795 * 5`);
   - `W6` (`q = 3, m = 12, g = 60, r = 5 ≤ 32,741`, `a_{11} = 1 < 9.997 * 5`)! -/
theorem wave19_mandatory_double_falsification :
    -- (A) `3x - 1` `1`-circuit `{5, 7}` & `2`-circuit `{17, 25, 37, 55, 41, 61, 91}`:
    (3 ^ 2 * 1 + 1 = 2 ^ 1 * (2 ^ 2 * 1 + 1) ∧
     3 ^ 4 * 1 + 1 = 2 ^ 1 * (2 ^ 3 * 5 + 1) ∧
     3 ^ 3 * 5 + 1 = 2 ^ 3 * (2 ^ 4 * 1 + 1)) ∧
    -- (B) `W1`: `Gen m = 4, g = 14, r = 5 ≤ 41` (violates both `r ≥ 42` & ratio `> 3.735`!):
    (IsValidRationalMCircuitW19 ![17, 18, 17, 18] ![10, 11, 10, 11]
      ![(945818538679 : ℚ) / 22026048938928229, (538959385149 : ℚ) / 22026048938928229,
        (945818538679 : ℚ) / 22026048938928229, (538959385149 : ℚ) / 22026048938928229] ∧
     Nat.gcd (17 + 10 + 18 + 11 + 17 + 10 + 18 + 11) (17 + 18 + 17 + 18) = 14 ∧ 1000 * 18 < 3735 * 17) ∧
    -- (C) `W2`: `Gen m = 5, g = 24, r = 5 ≤ 88` (violates both `r ≥ 89` & ratio `> 6.062`!):
    (IsValidRationalMCircuitW19 ![25, 24, 24, 24, 23] ![15, 14, 14, 14, 15]
      ![(64870045625439680968635405436627654695863511663427 : ℚ) /
          640013062210321364774658513385437339481554259560883343785,
        (138124885346639262339449268397870388270182324603337 : ℚ) /
          640013062210321364774658513385437339481554259560883343785,
        (180064967364648658231998149782952951425211346815433 : ℚ) /
          640013062210321364774658513385437339481554259560883343785,
        (223157255340832516845639667118821790642613095598537 : ℚ) /
          640013062210321364774658513385437339481554259560883343785,
        (534866806894389332770296211202436788988139183136091 : ℚ) /
          640013062210321364774658513385437339481554259560883343785] ∧
     Nat.gcd (25 + 15 + 24 + 14 + 24 + 14 + 24 + 14 + 23 + 15) (25 + 24 + 24 + 24 + 23) = 24 ∧ 1000 * 25 < 6062 * 23) ∧
    -- (D) `W3`: `Gen m = 6, g = 40, r = 5 ≤ 283` (violates both `r ≥ 284` & ratio `> 9.845`!):
    (IsValidRationalMCircuitW19 ![34, 33, 33, 33, 33, 34] ![20, 20, 20, 20, 20, 20]
      ![(35305875702367797966655350456239294520001804441349135000586516530473434495237196629 : ℚ) /
          165886744749005349273280743603882260556405416381663705008644491892073368947169699958188681853,
        (84681950066547339871693809078723357796607869281974114202312315647048693206880264703 : ℚ) /
          165886744749005349273280743603882260556405416381663705008644491892073368947169699958188681853,
        (71575721204326142367733330750017862655232725462445602742247934708807471044475396607 : ℚ) /
          165886744749005349273280743603882260556405416381663705008644491892073368947169699958188681853,
        (63486822759465347823425391503265954156574411045756015975599142763539865779892560383 : ℚ) /
          165886744749005349273280743603882260556405416381663705008644491892073368947169699958188681853,
        (58494518814592643427853740810936723614108314641953123135701423386117162134827606527 : ℚ) /
          165886744749005349273280743603882260556405416381663705008644491892073368947169699958188681853,
        (27706685072738677318057726258586394950882278119446440678347374908811984325743446869 : ℚ) /
          165886744749005349273280743603882260556405416381663705008644491892073368947169699958188681853] ∧
     Nat.gcd (34 + 20 + 33 + 20 + 33 + 20 + 33 + 20 + 33 + 20 + 34 + 20) (34 + 33 + 33 + 33 + 33 + 34) = 40 ∧ 1000 * 34 < 9845 * 33) ∧
    -- (E) `W4`: `Alt m = 8, g = 37, r = 5 ≤ 262`:
    (IsValidRationalMCircuitW19 ![45, 1, 46, 1, 45, 1, 45, 1] ![1, 27, 1, 27, 1, 27, 1, 26]
      ![(9728629586134627900737132941000556269275586824977356935635971691803175136773 : ℚ) /
          108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293,
        (7185353528111890649286980275810280258212076460981466143413029209039896186192299411287321221799583 : ℚ) /
          108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293,
        (3828529583968181321134032624589462221196083023059823849742579936487070797655 : ℚ) /
          108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293,
        (8483005225193144552319570462674739128017397972991100866099107339552245391226545770401353900236447 : ℚ) /
          108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293,
        (8481424474052571936144035816727761902796737285378879946864427083990232837637 : ℚ) /
          108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293,
        (6264195050537096985373207973905352221591227459059828789786799125299316835478298535353964475981471 : ℚ) /
          108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293,
        (7071870482825016289834510336127931142151863934422512745358099968348772478469 : ℚ) /
          108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293,
        (5223129233823844479963420376734449528765264705415565663097947704287196054088205141422370312429215 : ℚ) /
          108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293] ∧
     Nat.gcd (45 + 1 + 1 + 27 + 46 + 1 + 1 + 27 + 45 + 1 + 1 + 27 + 45 + 1 + 1 + 26)
       (45 + 1 + 46 + 1 + 45 + 1 + 45 + 1) = 37) ∧
    -- (F) `W5`: `Alt m = 10, g = 63, r = 5 ≤ 2,049`:
    (IsValidRationalMCircuitW19 ![62, 1, 62, 1, 62, 1, 62, 1, 62, 1] ![1, 37, 1, 37, 1, 37, 1, 37, 1, 36]
      ![(29273489547800636054192615101759555561773883779430495424590775685379519454578458202449798734748821628343520692047173458224313145361231 : ℚ) /
          50410006624234137761830465175656547723876870049284762912184984489761301290291596135502005542505658373505729852097873495240590992188395467393715927719109,
        (2792108539562186439634463114065146529225268048224017159501270265597030654058110374362114669019879020184330852189863338564915809350605784589963389400055272957348247 : ℚ) /
          50410006624234137761830465175656547723876870049284762912184984489761301290291596135502005542505658373505729852097873495240590992188395467393715927719109,
        (24146439359287193266248813132122695825135831025726403083420435924037026290826879014803269385962975611778226280665947154351774640243535 : ℚ) /
          50410006624234137761830465175656547723876870049284762912184984489761301290291596135502005542505658373505729852097873495240590992188395467393715927719109,
        (2303089948503122980104855208317060667416355795764072944178836369295392788737268625477638921550928206412031498465353148761289149554486515320522967499662343198542231 : ℚ) /
          50410006624234137761830465175656547723876870049284762912184984489761301290291596135502005542505658373505729852097873495240590992188395467393715927719109,
        (21831833468810653721287888533019912457949661262235578057057436676622000371726768227276294141727979342539013254060636738278359552623439 : ℚ) /
          50410006624234137761830465175656547723876870049284762912184984489761301290291596135502005542505658373505729852097873495240590992188395467393715927719109,
        (2082322593045260839961814229669994193165204246348165741755120977609752340797313040686337467242039745917988185241064156104798046215954037655474322257861538439825815 : ℚ) /
          50410006624234137761830465175656547723876870049284762912184984489761301290291596135502005542505658373505729852097873495240590992188395467393715927719109,
        (20786905053592225667022742080465547791750938508811633524578871275882855900389019137550190147561575869266352761876413315966922855940943 : ℚ) /
          50410006624234137761830465175656547723876870049284762912184984489761301290291596135502005542505658373505729852097873495240590992188395467393715927719109,
        (1982657209914721595995440719583605695266496801399214523872319106467844149430890013895010625566270301496408262019561850105551049143633644349533234726102454339438999 : ℚ) /
          50410006624234137761830465175656547723876870049284762912184984489761301290291596135502005542505658373505729852097873495240590992188395467393715927719109,
        (20315172307458888782646374215234659256223594271300264386325958856270037469228051389108114071841484955490809462063147345047892259636047 : ℚ) /
          50410006624234137761830465175656547723876870049284762912184984489761301290291596135502005542505658373505729852097873495240590992188395467393715927719109,
        (1937663290528605092102155223642026930616475659378436047294791544587501880284954379850693646790639644623819737709397556253302012728177834879778266429096504411621783 : ℚ) /
          50410006624234137761830465175656547723876870049284762912184984489761301290291596135502005542505658373505729852097873495240590992188395467393715927719109] ∧
     Nat.gcd (62 + 1 + 1 + 37 + 62 + 1 + 1 + 37 + 62 + 1 + 1 + 37 + 62 + 1 + 1 + 37 + 62 + 1 + 1 + 36)
       (62 + 1 + 62 + 1 + 62 + 1 + 62 + 1 + 62 + 1) = 63) ∧
    -- (G) `W6`: `q = 3, m = 12, g = 60, r = 5 ≤ 32,741` (separates `K ≤ 1,964,460` & `0.24%` ultra-razor cone!):
    (IsValidRationalMCircuitW19 ![73, 1, 1, 73, 1, 1, 73, 1, 1, 73, 1, 1] ![1, 22, 22, 1, 22, 22, 1, 22, 22, 1, 22, 22]
      ![(140737505132541 : ℚ) / 720961208071558163784123067661483269,
        (2377943059938038780978023879375640262820124578903 : ℚ) / 720961208071558163784123067661483269,
        (850419068782791404854618629499155980375127 : ℚ) / 720961208071558163784123067661483269,
        (140737505132541 : ℚ) / 720961208071558163784123067661483269,
        (2377943059938038780978023879375640262820124578903 : ℚ) / 720961208071558163784123067661483269,
        (850419068782791404854618629499155980375127 : ℚ) / 720961208071558163784123067661483269,
        (140737505132541 : ℚ) / 720961208071558163784123067661483269,
        (2377943059938038780978023879375640262820124578903 : ℚ) / 720961208071558163784123067661483269,
        (850419068782791404854618629499155980375127 : ℚ) / 720961208071558163784123067661483269,
        (140737505132541 : ℚ) / 720961208071558163784123067661483269,
        (2377943059938038780978023879375640262820124578903 : ℚ) / 720961208071558163784123067661483269,
        (850419068782791404854618629499155980375127 : ℚ) / 720961208071558163784123067661483269] ∧
     Nat.gcd (73 + 1 + 1 + 22 + 1 + 22 + 73 + 1 + 1 + 22 + 1 + 22 + 73 + 1 + 1 + 22 + 1 + 22 + 73 + 1 + 1 + 22 + 1 + 22)
       (73 + 1 + 1 + 73 + 1 + 1 + 73 + 1 + 1 + 73 + 1 + 1) = 60) := by
  refine ⟨by norm_num,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide⟩⟩
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num

/-- **THEOREM 6 (WAVE 19 MASTER CAPSTONE —
`phase25_pillar2_wave19_fractional_resonance_and_near_ceiling_rigidity_master`)**:
Packages ALL 5 Wave 19 pure-theory breakthroughs in one unified standalone theorem
(ZERO Baker, ZERO PNT, ZERO `MeasureTheory`, ZERO numerical sieves/floors):
1. **`[KE2A]`** 1-Line Universal Fractional-Resonance Negative-Log Bernoulli `r`-Kill Law;
2. **`[KE2A]`** 10 flagship pure-`ℕ` total `r`-kills up to **`r ≤ 32,741` (`K ≤ 1,964,460`!!)**;
3. **`[KF2A]`++** Universal ALL-`m` Near-Ceiling Blockwise Structural Freezing, **Forced Strict Cyclic Monotonicity**,
   & **Forced Maximally Expanding Rigidity (`expandingCount = m - 1`)**;
4. **`[KF2A]`++** ALL-`r` pure-`ℕ` ultra-razor two-sided ratio cones across General `m = 4..9`,
   Alt `m = 10, g = 63` (`3.7%`-wide!), & `q = 3, m = 12, g = 60` (`0.24%`-wide!);
5. Mandatory double falsification against `3x - 1` (`{5, 7}` & `{17..91}`) + all 6 `r = 5` `ℤ_{(2)}` witnesses! -/
theorem phase25_pillar2_wave19_fractional_resonance_and_near_ceiling_rigidity_master :
    (∀ (c : W19GeneralMCircuitPos 6), IsNontrivialMCircuitW19 c →
      40 ∣ ∑ j, (c.a j + c.d j) → 40 ∣ ∑ j, c.a j →
      284 ≤ (∑ j, c.a j) / 40 ∧
      ∃ r0 : Fin 6, let c' := rotateMCircuitW19 c r0.1
        (∀ i j : Fin 6, i.1 < j.1 → c'.a i < c'.a j) ∧ expandingCountW19 c = 5 ∧
        9845 * c'.a 0 < 1000 * c'.a 5 ∧ 1000 * c'.a 5 < 11834 * c'.a 0) ∧
    (∀ (c : W19GeneralMCircuitPos 9), IsNontrivialMCircuitW19 c →
      168 ∣ ∑ j, (c.a j + c.d j) → 168 ∣ ∑ j, c.a j →
      1410 ≤ (∑ j, c.a j) / 168 ∧
      ∃ r0 : Fin 9, let c' := rotateMCircuitW19 c r0.1
        (∀ i j : Fin 9, i.1 < j.1 → c'.a i < c'.a j) ∧ expandingCountW19 c = 8 ∧
        39609 * c'.a 0 < 1000 * c'.a 8 ∧ 1000 * c'.a 8 < 49911 * c'.a 0) ∧
    (∀ (c : W19GeneralMCircuitPos (2 * 5)), IsNontrivialMCircuitW19 c → IsQSpacedExpandingW19 c →
      63 ∣ ∑ j, (c.a j + c.d j) → 63 ∣ ∑ j, c.a j →
      2050 ≤ (∑ j, c.a j) / 63 ∧
      ∃ r0 : Fin (2 * 5), let c' := rotateMCircuitW19 c r0.1
        9967 * c'.a ⟨0, by decide⟩ < 1000 * c'.a ⟨9, by decide⟩ ∧
        1000 * c'.a ⟨9, by decide⟩ < 10339 * c'.a ⟨0, by decide⟩) ∧
    (∀ (c : W19GeneralMCircuitPos (3 * 4)), IsNontrivialMCircuitW19 c → IsQSpacedExpandingW19 c →
      60 ∣ ∑ j, (c.a j + c.d j) → 60 ∣ ∑ j, c.a j →
      32742 ≤ (∑ j, c.a j) / 60 ∧
      ∃ r0 : Fin (3 * 4), let c' := rotateMCircuitW19 c r0.1
        6307 * c'.a ⟨0, by decide⟩ < 1000 * c'.a ⟨11, by decide⟩ ∧
        1000 * c'.a ⟨11, by decide⟩ < 6322 * c'.a ⟨0, by decide⟩) ∧
    ((3 ^ 2 * 1 + 1 = 2 ^ 1 * (2 ^ 2 * 1 + 1) ∧
      3 ^ 4 * 1 + 1 = 2 ^ 1 * (2 ^ 3 * 5 + 1) ∧
      3 ^ 3 * 5 + 1 = 2 ^ 3 * (2 ^ 4 * 1 + 1)) ∧
     IsValidRationalMCircuitW19 ![17, 18, 17, 18] ![10, 11, 10, 11]
       ![(945818538679 : ℚ) / 22026048938928229, (538959385149 : ℚ) / 22026048938928229,
         (945818538679 : ℚ) / 22026048938928229, (538959385149 : ℚ) / 22026048938928229] ∧
     IsValidRationalMCircuitW19 ![73, 1, 1, 73, 1, 1, 73, 1, 1, 73, 1, 1] ![1, 22, 22, 1, 22, 22, 1, 22, 22, 1, 22, 22]
       ![(140737505132541 : ℚ) / 720961208071558163784123067661483269,
         (2377943059938038780978023879375640262820124578903 : ℚ) / 720961208071558163784123067661483269,
         (850419068782791404854618629499155980375127 : ℚ) / 720961208071558163784123067661483269,
         (140737505132541 : ℚ) / 720961208071558163784123067661483269,
         (2377943059938038780978023879375640262820124578903 : ℚ) / 720961208071558163784123067661483269,
         (850419068782791404854618629499155980375127 : ℚ) / 720961208071558163784123067661483269,
         (140737505132541 : ℚ) / 720961208071558163784123067661483269,
         (2377943059938038780978023879375640262820124578903 : ℚ) / 720961208071558163784123067661483269,
         (850419068782791404854618629499155980375127 : ℚ) / 720961208071558163784123067661483269,
         (140737505132541 : ℚ) / 720961208071558163784123067661483269,
         (2377943059938038780978023879375640262820124578903 : ℚ) / 720961208071558163784123067661483269,
         (850419068782791404854618629499155980375127 : ℚ) / 720961208071558163784123067661483269]) :=
  ⟨fun c hnt hgS hgK =>
     ⟨universal_fractional_resonance_ten_flagship_r_kills.1.2.2.1 c hnt hgS hgK,
      universal_all_r_near_ceiling_pure_nat_ratio_cones.1.2.2.1 c hnt hgS hgK⟩,
   fun c hnt hgS hgK =>
     ⟨universal_fractional_resonance_ten_flagship_r_kills.1.2.2.2.2.2 c hnt hgS hgK,
      universal_all_r_near_ceiling_pure_nat_ratio_cones.1.2.2.2.2.2 c hnt hgS hgK⟩,
   fun c hnt hqs hgS hgK =>
     let ⟨r0, _, _, hlo, hhi⟩ := universal_all_r_near_ceiling_pure_nat_ratio_cones.2.1 c hnt hqs hgS hgK
     ⟨universal_fractional_resonance_ten_flagship_r_kills.2.2.1 c hnt hqs hgS hgK, ⟨r0, hlo, hhi⟩⟩,
   fun c hnt hqs hgS hgK =>
     let ⟨r0, _, _, hlo, hhi⟩ := universal_all_r_near_ceiling_pure_nat_ratio_cones.2.2 c hnt hqs hgS hgK
     ⟨universal_fractional_resonance_ten_flagship_r_kills.2.2.2.2 c hnt hqs hgS hgK, ⟨r0, hlo, hhi⟩⟩,
   ⟨wave19_mandatory_double_falsification.1,
    wave19_mandatory_double_falsification.2.1.1,
    wave19_mandatory_double_falsification.2.2.2.2.2.2.1⟩⟩

end MandatoryDoubleFalsificationAndCapstone

end UniversalFractionalResonanceNegativeLogRKillsAndNearCeilingRigidityConesZeroPNT
end