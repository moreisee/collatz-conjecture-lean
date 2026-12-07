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
# Phase 25 Pillar 2 Wave 20 (`[KG2A]` + `[KH2A]`++):
# Universal Exact Propagated `-d_j`-Bonus Theorem FOR EVERY `m`-Circuit in Existence,
# 28 Pure-Algebra Total `r`-Kills Beyond `K ≤ 10,000,000` (`12.1M` at `δ = 2`!),
# & Exact `-G_j(x)`-Shifted ALL-`m` Structural Freezing (ZERO Baker/Sieves/Floors!)

100% standalone pure-Mathlib module on `HEAD` — ZERO Baker, ZERO PNT, ZERO `MeasureTheory`,
ZERO `2^{71}`, ZERO numerical `2^X - 3^Y` prime sieves or floors!

## Main Results
- **§0 (`CoreStructuresAndRFiveBernoulli`)**:
  Reused pure-`ℕ` `y_j ≥ 7 ⇒ 7^K 2^S ≤ 22^K ⇒ 5 ≤ K / g` (`3^5 = 243`) + exact binomial Bernoulli,
  ultra-sharp pure-`ℕ` rational brackets `84 / 53 < 1054 / 665 < x < 2593 / 1636 < 485 / 306`,
  Raney `(- | +)` boundary rotation, exact `-d_j`-retaining master block log bound,
  and universal `(R, C)` sliding-window prefix bounds.
- **§1 (`UniversalPropagatedDropBonus` — `[KG2A]` + `[KH2A]`++!)**:
  * **Theorem 1 (`universal_exact_propagated_drop_bonus_all_m_circuits`)**:
    For **EVERY `m ≥ 1`**, **EVERY** nontrivial positive `3x + 1` `m`-circuit `c`, and **EVERY**
    real `δ ≥ 0` with `∀ j ∈ expandingSetW20 c, δ ≤ (c.d j : ℝ)` (in particular **`δ = 1`
    UNCONDITIONALLY** for every `m`-circuit via `c.hd_pos`!):
    1. **Pointwise Exact `-d_j`-Bonus Block Ceiling**:
       `∀ k : Fin m, (c'.a k : ℝ) < x ^ (e k) * L - δ * geomSumW20 x (e k)`;
    2. **Global Exact Propagated `-d_j`-Bonus Ceiling**:
       `(K : ℝ) < W(E) * L - δ * ((W(E) - m) / (x - 1))` (`W(E) = ∑ k, x ^ (e k)`);
    3. **Universal Upper-Envelope Transfer (ZERO forced-`E` assumptions required!)**:
       For ANY upper weight `W* ≥ W(E)` with `δ * W* ≤ (x - 1) * K` (or `m ≥ 4` when `δ = 1`):
       `(K : ℝ) < W* * L - δ * ((W* - m) / (x - 1))`!
  * **Theorem 2 (`universal_propagated_bonus_fractional_resonance_r_kill`)**:
    1-line Propagated-Bonus Fractional-Resonance `r`-Kill Law:
    `W * (p / q) + δ * E_bon < (x * W - g) * (K / g)`!
- **§2 (`TwentyTwoUnconditionalAndSixDeltaTwoRKills` — UP TO `K ≤ 12,109,304`!)**:
  * **Theorem 3 (`universal_propagated_bonus_twenty_two_flagship_r_kills`)**:
    22 UNCONDITIONAL (`δ = 1`, ZERO forced-`E`, ZERO Baker/Sieves/Floors!) total `r`-kills:
    - **11 General `m`-circuits (`m = 2..13`)**:
      `Gen(2, 4) ⇒ 37 ≤ K / 4 (K ≤ 144)`, `Gen(3, 8) ⇒ 138 ≤ K / 8 (K ≤ 1,096)`,
      `Gen(4, 14) ⇒ 65 ≤ K / 14 (K ≤ 896)`, `Gen(5, 24) ⇒ 135 ≤ K / 24 (K ≤ 3,216)`,
      `Gen(6, 40) ⇒ 420 ≤ K / 40 (K ≤ 16,760)`, `Gen(7, 65) ⇒ 515 ≤ K / 65 (K ≤ 33,410)`,
      `Gen(8, 105) ⇒ 1,763 ≤ K / 105 (K ≤ 185,010)`, `Gen(9, 168) ⇒ 1,936 ≤ K / 168 (K ≤ 325,080)`,
      `Gen(10, 268) ⇒ 2,974 ≤ K / 268 (K ≤ 796,764)`,
      **`Gen(12, 678) ⇒ 12,802 ≤ K / 678 (K ≤ 8,679,078!)`**,
      **`Gen(13, 1076) ⇒ 9,311 ≤ K / 1076 (K ≤ 10,017,560 — OVER TEN MILLION ODD STEPS!)`**;
    - **6 `q`-Spaced Circuits (`[KG2A]` + `[KH2A]`)**:
      `Alt(8, 37) ⇒ 400 ≤ K / 37 (K ≤ 14,763)`, `Alt(10, 63) ⇒ 3,048 ≤ K / 63 (K ≤ 191,961)`,
      `Alt(12, 104) ⇒ 9,510 ≤ K / 104 (K ≤ 988,936)`,
      **`Alt(18, 435) ⇒ 18,185 ≤ K / 435 (K ≤ 7,910,040!)`**,
      **`Q3(12, 60) ⇒ 50,982 ≤ K / 60 (r ≤ 50,981, K ≤ 3,058,860 — OVER 3 MILLION ODD STEPS!)`**,
      **`Q4(28, 376) ⇒ 6,073 ≤ K / 376 (K ≤ 2,283,072!)`**;
    - **5 Non-Periodic `(R, C)` Expanding-Run Circuits (`[KC2A]` + `[KG2A]` Grand Fusion!)**:
      `NP(2, 1) m = 6 (g = 28) ⇒ 161 ≤ K / 28`, `NP(2, 1) m = 12 (g = 207) ⇒ 1,733 ≤ K / 207`,
      **`NP(2, 1) m = 15 (g = 529) ⇒ 14,198 ≤ K / 529 (K ≤ 7,510,213!)`**,
      `NP(2, 2) m = 8 (g = 42) ⇒ 269 ≤ K / 42`,
      **`NP(2, 2) m = 20 (g = 789) ⇒ 3,613 ≤ K / 789 (K ≤ 2,849,868!)`**!
  * **Theorem 4 (`universal_drop_amplified_delta_two_super_r_kills`)**:
    6 Drop-Amplified (`δ = 2`, every expanding drop `d_j ≥ 2`) super-kills pushing
    **`Gen(13, 1076) ⇒ K ≤ 12,109,304`**, **`Gen(12, 678) ⇒ K ≤ 10,608,666`**,
    **`Alt(18, 435) ⇒ K ≤ 9,952,800`**, **`NP(2, 1) m = 15 ⇒ K ≤ 9,322,567`**,
    **`Q3(12, 60) ⇒ r ≤ 68,070 (K ≤ 4,084,200)`**, and **`Alt(12, 104) ⇒ K ≤ 1,295,424`**!
- **§3 (`UniversalExactMinusDropStructuralFreezing`)**:
  * **Theorem 5 (`universal_all_m_exact_minus_drop_structural_freezing_and_monotonicity`)**:
    ALL-`m ≥ 2` exact `-G_j(x)`-shifted blockwise structural freezing
    `(x ^ (j + 1) - ε) * r + (E(m) - G_j(x)) < a'_j < x ^ (j + 1) * r - G_j(x)`,
    instant pure-algebra `E(m) < ε * r` lower bound (WITHOUT negative-log resonance!),
    sharper finite-`r` strict cyclic monotonicity `ε * r ≤ x * (x - 1) * r + E(m - 1) ⇒ a'_0 < ... < a'_{m-1}`,
    and ALL-`r` forced `expandingCount = m - 1` whenever `ε ≤ x * (x - 1)`!
- **§4 (`MandatoryDoubleFalsificationAndCapstone`)**:
  * **Theorem 6 (`wave20_mandatory_double_falsification`)**:
    `3x - 1` (`{5, 7}` & `{17..91}`) + **8 explicit `r = 5` (`7^K 2^S ≤ 22^K`), `d_j ≥ 2`-on-`E`
    odd/odd `ℤ_{(2)}` rational witnesses (`W1..W8`)** strictly separating `Gen(2,4)`, `Gen(3,8)`,
    `Gen(4,14)`, `Gen(5,24)`, `Gen(6,40)`, `Alt(8,37)`, `Q3(12,60)`, and genuinely non-periodic
    `NP(2, 1) m = 6, g = 28`!
  * **Theorem 7 (`phase25_pillar2_wave20_propagated_drop_bonus_ten_million_r_kills_master`)**.
-/

@[expose] public section
namespace UniversalPropagatedDropBonusAllMCircuitsThreeMillionRKillsAndExactMinusDropFreezingZeroPNT

/-! ### §0. Core Structures, `r ≥ 5` Bernoulli, Raney Boundary Rotation, & `-d_j`-Retaining Master Bound -/

section CoreStructuresAndRFiveBernoulli

/-- General positive integer `3x + 1` `m`-circuit (`m ≥ 1`). -/
structure W20GeneralMCircuitPos (m : ℕ) where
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

private lemma w20_eq {m : ℕ} {c1 c2 : W20GeneralMCircuitPos m}
    (ha : c1.a = c2.a) (hd : c1.d = c2.d) (hw : c1.w = c2.w) : c1 = c2 := by
  cases c1; cases c2; simp only at ha hd hw; subst ha; subst hd; subst hw; rfl

/-- A positive `m`-circuit is nontrivial iff at least one valley `2^{a_j} w_j - 1 ≠ 1`. -/
def IsNontrivialMCircuitW20 {m : ℕ} (c : W20GeneralMCircuitPos m) : Prop :=
  ∃ j : Fin m, 2 ^ c.a j * c.w j ≠ 2

/-- Set of expanding blocks `E(c) = {j : Fin m | 2^{a_j + d_j} ≤ 3^{a_j}}`. -/
def expandingSetW20 {m : ℕ} (c : W20GeneralMCircuitPos m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)

/-- Number of expanding blocks `p = |E(c)|`. -/
def expandingCountW20 {m : ℕ} (c : W20GeneralMCircuitPos m) : ℕ :=
  (expandingSetW20 c).card

/-- Number of expanding blocks strictly preceding block `k`. -/
def expandingPrefixCountW20 {m : ℕ} (c : W20GeneralMCircuitPos m) (k : Fin m) : ℕ :=
  ((expandingSetW20 c).filter (fun j : Fin m => j.1 < k.1)).card

/-- Geometric sum `G_k(x) = ∑_{i < k} x ^ i`. -/
def geomSumW20 (x : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, x ^ i

/-- `q`-spaced expanding weight `(1 + (q - 1) * x) * G_k(x)` for `m = q * k`. -/
def qSpacedWeightW20 (x : ℝ) (q k : ℕ) : ℝ :=
  (1 + ((q - 1 : ℕ) : ℝ) * x) * geomSumW20 x k

/-- `q`-spaced expanding predicate: at most `1`-in-`q` residue class mod `q` contains expanding blocks. -/
def IsQSpacedExpandingW20 {q k : ℕ} (c : W20GeneralMCircuitPos (q * k)) : Prop :=
  ∃ r0 : ℕ, r0 < q ∧ ∀ j : Fin (q * k), j.1 % q ≠ r0 → 3 ^ c.a j < 2 ^ (c.a j + c.d j)


/-- Cumulative geometric drop-bonus sum `E(m) = ∑_{k < m} G_k(x) = (G_m(x) - m) / (x - 1)`. -/
def geomBonusW20 (x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, geomSumW20 x k

/-- `q`-spaced propagated `-d_j`-bonus `(q - 1) * k + (1 + (q - 1) * x) * E(k) = (W_q(x, q, k) - q * k) / (x - 1)`. -/
def qSpacedBonusW20 (x : ℝ) (q k : ℕ) : ℝ :=
  ((q - 1 : ℕ) : ℝ) * (k : ℝ) + (1 + ((q - 1 : ℕ) : ℝ) * x) * geomBonusW20 x k

/-- Canonical `(R, C)` expanding-prefix envelope `E*(R, C, t) = R * (t / (R + C)) + min R (t % (R + C))`. -/
def rcBoundW20 (R C t : ℕ) : ℕ :=
  R * (t / (R + C)) + min R (t % (R + C))

/-- Universal non-periodic `(R, C)` expanding-run weight `∑_{t < m} x ^ min(E*(t), E*(m - C))`. -/
def rcWeightW20 (x : ℝ) (m R C : ℕ) : ℝ :=
  ∑ t ∈ Finset.range m, x ^ min (rcBoundW20 R C t) (rcBoundW20 R C (m - C))

/-- Universal non-periodic `(R, C)` propagated `-d_j`-bonus `∑_{t < m} G_{min(E*(t), E*(m - C))}(x)`. -/
def rcBonusW20 (x : ℝ) (m R C : ℕ) : ℝ :=
  ∑ t ∈ Finset.range m, geomSumW20 x (min (rcBoundW20 R C t) (rcBoundW20 R C (m - C)))

/-- Cyclic `(R, C)` run-bounded expanding predicate (ZERO ordering, ZERO periodicity!):
every maximal cyclic expanding run has length `≤ R`, and every cyclic contracting gap following
an expanding block has length `≥ C`! -/
def IsRCExpandingRunBoundedW20 {m : ℕ} (c : W20GeneralMCircuitPos m) (R C : ℕ) : Prop :=
  1 ≤ R ∧ 1 ≤ C ∧
  (∀ i : Fin m, ∃ t : ℕ, t < R + 1 ∧
    (⟨(i.1 + t) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) ∉ expandingSetW20 c) ∧
  (∀ i : Fin m, i ∈ expandingSetW20 c →
    (⟨(i.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) ∉ expandingSetW20 c →
    ∀ t : ℕ, t < C →
      (⟨(i.1 + 1 + t) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) ∉ expandingSetW20 c)

/-- Cyclic rotation of a `W20GeneralMCircuitPos m` by shift `r : ℕ`. -/
def rotateMCircuitW20 {m : ℕ} (c : W20GeneralMCircuitPos m) (r : ℕ) : W20GeneralMCircuitPos m where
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

private lemma rotateMCircuitW20_rotate {m : ℕ} (c : W20GeneralMCircuitPos m) (r1 r2 : ℕ) :
    rotateMCircuitW20 (rotateMCircuitW20 c r1) r2 = rotateMCircuitW20 c ((r1 + r2) % m) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hidx : ∀ j : Fin m, (⟨((j.1 + r2) % m + r1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
      ⟨(j.1 + (r1 + r2) % m) % m, Nat.mod_lt _ hm0⟩ := by
    intro j; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
  refine w20_eq ?_ ?_ ?_
  · funext j; dsimp only [rotateMCircuitW20]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW20]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW20]; rw [hidx j]

/-- Partial ascent sum `A(c, u) = ∑_{j < u} c.a j`. -/
def partialAscentW20 {m : ℕ} (c : W20GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.a ⟨j, h⟩ else 0

/-- Partial drop sum `D(c, u) = ∑_{j < u} c.d j`. -/
def partialDropW20 {m : ℕ} (c : W20GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.d ⟨j, h⟩ else 0

/-- Partial total-step sum `S(c, u) = A(c, u) + D(c, u)`. -/
def partialStepW20 {m : ℕ} (c : W20GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  partialAscentW20 c u + partialDropW20 c u

private lemma partialAscentW20_zero {m : ℕ} (c : W20GeneralMCircuitPos m) :
    partialAscentW20 c 0 = 0 := by simp [partialAscentW20]

private lemma partialDropW20_zero {m : ℕ} (c : W20GeneralMCircuitPos m) :
    partialDropW20 c 0 = 0 := by simp [partialDropW20]

private lemma partialStepW20_zero {m : ℕ} (c : W20GeneralMCircuitPos m) :
    partialStepW20 c 0 = 0 := by simp [partialStepW20, partialAscentW20_zero, partialDropW20_zero]

private lemma partialAscentW20_succ {m : ℕ} (c : W20GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialAscentW20 c (u + 1) = partialAscentW20 c u + c.a ⟨u, hu⟩ := by
  simp only [partialAscentW20, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialDropW20_succ {m : ℕ} (c : W20GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialDropW20 c (u + 1) = partialDropW20 c u + c.d ⟨u, hu⟩ := by
  simp only [partialDropW20, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialStepW20_succ {m : ℕ} (c : W20GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialStepW20 c (u + 1) = partialStepW20 c u + (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩) := by
  unfold partialStepW20; rw [partialAscentW20_succ c hu, partialDropW20_succ c hu]; omega

private lemma partialAscentW20_full {m : ℕ} (c : W20GeneralMCircuitPos m) :
    partialAscentW20 c m = ∑ j : Fin m, c.a j := by
  unfold partialAscentW20; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialDropW20_full {m : ℕ} (c : W20GeneralMCircuitPos m) :
    partialDropW20 c m = ∑ j : Fin m, c.d j := by
  unfold partialDropW20; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialStepW20_full {m : ℕ} (c : W20GeneralMCircuitPos m) :
    partialStepW20 c m = ∑ j : Fin m, (c.a j + c.d j) := by
  unfold partialStepW20; rw [partialAscentW20_full, partialDropW20_full, Finset.sum_add_distrib]

private lemma partialAscentW20_mono {m : ℕ} (c : W20GeneralMCircuitPos m) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    partialAscentW20 c u₁ ≤ partialAscentW20 c u₂ := by
  unfold partialAscentW20; exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma rotate_bijective_w20 {m : ℕ} (hm0 : 0 < m) (r : ℕ) :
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

private lemma rotateMCircuitW20_sums {m : ℕ} (c : W20GeneralMCircuitPos m) (r : ℕ) :
    (∑ j : Fin m, (rotateMCircuitW20 c r).a j) = (∑ j : Fin m, c.a j) ∧
    (∑ j : Fin m, (rotateMCircuitW20 c r).d j) = (∑ j : Fin m, c.d j) ∧
    (∑ j : Fin m, ((rotateMCircuitW20 c r).a j + (rotateMCircuitW20 c r).d j)) =
      (∑ j : Fin m, (c.a j + c.d j)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hbij := rotate_bijective_w20 hm0 r
  exact ⟨Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)⟩

private lemma rotateMCircuitW20_nontrivial {m : ℕ} (c : W20GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW20 c) (r : ℕ) :
    IsNontrivialMCircuitW20 (rotateMCircuitW20 c r) := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨j, hj⟩ := hnt
  obtain ⟨k, hk⟩ := (rotate_bijective_w20 hm0 r).2 j
  dsimp only at hk
  refine ⟨k, ?_⟩; dsimp only [rotateMCircuitW20]; rw [hk]; exact hj

private lemma rotateMCircuitW20_expandingCount {m : ℕ} (c : W20GeneralMCircuitPos m) (r : ℕ) :
    expandingCountW20 (rotateMCircuitW20 c r) = expandingCountW20 c := by
  have hm0 : 0 < m := by have := c.hm; omega
  unfold expandingCountW20 expandingSetW20
  refine Finset.card_bij (fun j _ => (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m)) ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  · intro i _ k _ hik; exact (rotate_bijective_w20 hm0 r).1 hik
  · intro j hj
    obtain ⟨k, hk⟩ := (rotate_bijective_w20 hm0 r).2 j
    dsimp only at hk; refine ⟨k, ?_, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    dsimp only [rotateMCircuitW20]; rw [hk]; exact hj

private lemma rotateMCircuitW20_partial_rel {m : ℕ} (c : W20GeneralMCircuitPos m) (r : Fin m) :
    ∀ u : ℕ, u ≤ m →
      (r.1 + u ≤ m →
        partialAscentW20 (rotateMCircuitW20 c r.1) u + partialAscentW20 c r.1 =
          partialAscentW20 c (r.1 + u) ∧
        partialDropW20 (rotateMCircuitW20 c r.1) u + partialDropW20 c r.1 =
          partialDropW20 c (r.1 + u)) ∧
      (m ≤ r.1 + u →
        partialAscentW20 (rotateMCircuitW20 c r.1) u + partialAscentW20 c r.1 =
          (∑ j : Fin m, c.a j) + partialAscentW20 c (r.1 + u - m) ∧
        partialDropW20 (rotateMCircuitW20 c r.1) u + partialDropW20 c r.1 =
          (∑ j : Fin m, c.d j) + partialDropW20 c (r.1 + u - m)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  intro u; induction u with
  | zero =>
      intro _; refine ⟨fun _ => ?_, fun h => ?_⟩
      · simp [partialAscentW20_zero, partialDropW20_zero]
      · have := r.2; omega
  | succ u ih =>
      intro hu; have hult : u < m := by omega
      have ih' := ih (by omega)
      refine ⟨fun hle => ?_, fun hge => ?_⟩
      · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
        have hrult : r.1 + u < m := by omega
        have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
          apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
        have ha_eq : (rotateMCircuitW20 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW20]; rw [hidx]
        have hd_eq : (rotateMCircuitW20 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW20]; rw [hidx]
        constructor
        · rw [partialAscentW20_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialAscentW20_succ c hrult, ha_eq]; omega
        · rw [partialDropW20_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialDropW20_succ c hrult, hd_eq]; omega
      · by_cases heq : r.1 + u = m - 1
        · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
          have hrult : r.1 + u < m := by omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
            apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
          have ha_eq : (rotateMCircuitW20 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW20]; rw [hidx]
          have hd_eq : (rotateMCircuitW20 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW20]; rw [hidx]
          have hsub0 : r.1 + (u + 1) - m = 0 := by omega
          have hsum_m : (r.1 + u) + 1 = m := by omega
          have hfullA : partialAscentW20 c m = partialAscentW20 c (r.1 + u) + c.a ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialAscentW20 c) hsum_m.symm]; exact partialAscentW20_succ c hrult
          have hfullD : partialDropW20 c m = partialDropW20 c (r.1 + u) + c.d ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialDropW20 c) hsum_m.symm]; exact partialDropW20_succ c hrult
          constructor
          · rw [partialAscentW20_succ _ hult, hsub0, partialAscentW20_zero, add_zero, ← partialAscentW20_full c,
                hfullA, ha_eq]; omega
          · rw [partialDropW20_succ _ hult, hsub0, partialDropW20_zero, add_zero, ← partialDropW20_full c,
                hfullD, hd_eq]; omega
        · have hge' : m ≤ r.1 + u := by omega
          obtain ⟨ihA, ihD⟩ := ih'.2 hge'
          have hlt2 : r.1 + u - m < m := by have := r.2; omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u - m, hlt2⟩ := by
            apply Fin.ext; dsimp only
            calc (u + r.1) % m = ((r.1 + u - m) + m) % m := by congr 1; omega
              _ = (r.1 + u - m) % m := Nat.add_mod_right _ _
              _ = r.1 + u - m := Nat.mod_eq_of_lt hlt2
          have ha_eq : (rotateMCircuitW20 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW20]; rw [hidx]
          have hd_eq : (rotateMCircuitW20 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW20]; rw [hidx]
          have hsub_s : r.1 + (u + 1) - m = (r.1 + u - m) + 1 := by omega
          constructor
          · rw [partialAscentW20_succ _ hult, hsub_s, partialAscentW20_succ c hlt2, ha_eq]; omega
          · rw [partialDropW20_succ _ hult, hsub_s, partialDropW20_succ c hlt2, hd_eq]; omega

private lemma pure_nat_bernoulli_w20 {a b g : ℕ} (hba : b < a) (hg : 1 ≤ g) :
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

private lemma seven_pow_three_sub_two_le_w20 :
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

private lemma w20_nontrivial_r_ge_five_and_bernoulli {m : ℕ}
    (c : W20GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW20 c) :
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
    have h7ind := seven_pow_three_sub_two_le_w20 (c.a j) (c.ha_pos j)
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
    Fintype.prod_bijective nxt (rotate_bijective_w20 hm0 1) _ _ (fun _ => rfl)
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
  have hbern := pure_nat_bernoulli_w20 h3r_lt hg1
  rw [← pow_mul, ← pow_mul, mul_comm s g, mul_comm r g, hS_eq, hK_eq] at hbern
  exact ⟨hr5, hbern⟩


private lemma log3_div_log2_sharp_bounds_w20 :
    (84 : ℝ) / 53 < Real.log 3 / Real.log 2 ∧
    (1054 : ℝ) / 665 < Real.log 3 / Real.log 2 ∧
    Real.log 3 / Real.log 2 < (2593 : ℝ) / 1636 ∧
    Real.log 3 / Real.log 2 < (485 : ℝ) / 306 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (1054 : ℝ) / 665 < Real.log 3 / Real.log 2 := by
    have hpow_nat : (2 : ℕ) ^ 1054 < 3 ^ 665 := by
      rw [show (2 : ℕ) ^ 1054 = (2 ^ 200) ^ 5 * 2 ^ 54 by rw [← pow_mul, ← pow_add],
          show (3 : ℕ) ^ 665 = (3 ^ 200) ^ 3 * 3 ^ 65 by rw [← pow_mul, ← pow_add]]
      norm_num
    have hpow : (2 : ℝ) ^ 1054 < (3 : ℝ) ^ 665 := by exact_mod_cast hpow_nat
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    push_cast at hlog; linarith
  have hhi : Real.log 3 / Real.log 2 < (2593 : ℝ) / 1636 := by
    have hpow_nat : (3 : ℕ) ^ 1636 < 2 ^ 2593 := by
      rw [show (3 : ℕ) ^ 1636 = (3 ^ 200) ^ 8 * 3 ^ 36 by rw [← pow_mul, ← pow_add],
          show (2 : ℕ) ^ 2593 = (2 ^ 200) ^ 12 * 2 ^ 193 by rw [← pow_mul, ← pow_add]]
      norm_num
    have hpow : (3 : ℝ) ^ 1636 < (2 : ℝ) ^ 2593 := by exact_mod_cast hpow_nat
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
    push_cast at hlog; linarith
  refine ⟨by linarith, hlo, hhi, by linarith⟩

private lemma L_le_r_x_of_243_w20 {m K S g : ℕ} (hm : 1 ≤ m)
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

private lemma L_lt_rx_minus_frac_w20 {m K S g p q : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 1 ≤ q)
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

private lemma w20_X0_exact_sum {m : ℕ} (c : W20GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) =
      ∑ j ∈ Finset.range m,
        2 ^ (partialAscentW20 c (j + 1) + partialDropW20 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW20 c (j + 1)) := by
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
      2 ^ (partialAscentW20 c k + partialDropW20 c k) * X k =
        3 ^ partialAscentW20 c k * X 0 +
          ∑ j ∈ Finset.range k,
            2 ^ (partialAscentW20 c (j + 1) + partialDropW20 c j) *
              (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
              3 ^ (partialAscentW20 c k - partialAscentW20 c (j + 1)) := by
    intro k; induction k with
    | zero => intro _; simp [partialAscentW20_zero, partialDropW20_zero]
    | succ k ih =>
        intro hk; have hlt : k < m := by omega
        have ih' := ih (by omega); have hst := hstepX k hlt
        rw [partialAscentW20_succ c hlt, partialDropW20_succ c hlt]
        have hpow_l : 2 ^ (partialAscentW20 c k + c.a ⟨k, hlt⟩ + (partialDropW20 c k + c.d ⟨k, hlt⟩)) * X (k + 1) =
            2 ^ (partialAscentW20 c k + partialDropW20 c k) * (2 ^ (c.a ⟨k, hlt⟩ + c.d ⟨k, hlt⟩) * X (k + 1)) := by
          conv_rhs => rw [← mul_assoc, ← pow_add]
          congr 1; exact congrArg (fun e => (2 : ℕ) ^ e) (by omega)
        rw [hpow_l, hst, mul_add]
        have h1 : 2 ^ (partialAscentW20 c k + partialDropW20 c k) * (3 ^ c.a ⟨k, hlt⟩ * X k) =
            3 ^ c.a ⟨k, hlt⟩ * (2 ^ (partialAscentW20 c k + partialDropW20 c k) * X k) := by ring
        rw [h1, ih', mul_add, ← mul_assoc, ← pow_add, add_comm (c.a ⟨k, hlt⟩), Finset.mul_sum]
        rw [Finset.sum_range_succ, add_assoc]
        congr 1
        rw [partialAscentW20_succ c hlt, Nat.sub_self, pow_zero, mul_one]; simp only [hlt, ↓reduceDIte]
        congr 1
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt : j < k := Finset.mem_range.mp hj
          have hle : partialAscentW20 c (j + 1) ≤ partialAscentW20 c k := partialAscentW20_mono c (by omega)
          have hsub : partialAscentW20 c k + c.a ⟨k, hlt⟩ - partialAscentW20 c (j + 1) =
              (partialAscentW20 c k - partialAscentW20 c (j + 1)) + c.a ⟨k, hlt⟩ := by omega
          rw [hsub, pow_add]; ring
        · rw [← mul_assoc, ← pow_add,
              show partialAscentW20 c k + partialDropW20 c k + c.a ⟨k, hlt⟩ =
                partialAscentW20 c k + c.a ⟨k, hlt⟩ + partialDropW20 c k by omega]
  have hm_eq := hrec m (le_refl m)
  have hAm : partialAscentW20 c m = K := partialAscentW20_full c
  have hDm : partialDropW20 c m = ∑ j : Fin m, c.d j := partialDropW20_full c
  have hADm : partialAscentW20 c m + partialDropW20 c m = S := by rw [hAm, hDm, ← Finset.sum_add_distrib]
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
      Fintype.prod_bijective nxt (rotate_bijective_w20 hm0 1) _ _ (fun _ => rfl)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  have hle : 3 ^ K * X 0 ≤ 2 ^ S * X 0 := Nat.mul_le_mul_right _ (le_of_lt h3lt)
  have hX0_val : X 0 = 2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩ := by dsimp only [X]; simp [Nat.zero_mod]
  rw [← hX0_val, Nat.sub_mul]; omega

private lemma w20_X0_strict_lt_sum {m : ℕ} (c : W20GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW20 c (j + 1) * 3 ^ (K - partialAscentW20 c (j + 1)) := by
  intro hm0 K S
  have hX0 := w20_X0_exact_sum c
  have hw0 : 1 ≤ c.w ⟨0, hm0⟩ := by have := c.hw_odd ⟨0, hm0⟩; omega
  have hle1 : (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ ≤ (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) := by
    rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hw0
  have hsum_lt : (∑ j ∈ Finset.range m,
        2 ^ (partialAscentW20 c (j + 1) + partialDropW20 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW20 c (j + 1))) <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW20 c (j + 1) * 3 ^ (K - partialAscentW20 c (j + 1)) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hm0⟩ (fun j hj => ?_)
    have hjlt : j < m := Finset.mem_range.mp hj; simp only [hjlt, ↓reduceDIte]
    have hbm : 2 ^ c.d ⟨j, hjlt⟩ - 1 < 2 ^ c.d ⟨j, hjlt⟩ := by
      have := Nat.one_le_pow (c.d ⟨j, hjlt⟩) 2 (by decide); omega
    have h1 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hbm (by positivity : 0 < 2 ^ (partialAscentW20 c (j + 1) + partialDropW20 c j)))
      (by positivity : 0 < 3 ^ (K - partialAscentW20 c (j + 1)))
    have h2 : 2 ^ (partialAscentW20 c (j + 1) + partialDropW20 c j) * 2 ^ c.d ⟨j, hjlt⟩ =
        2 ^ partialStepW20 c (j + 1) := by
      rw [← pow_add]; congr 1; unfold partialStepW20; rw [partialDropW20_succ c hjlt]; omega
    rwa [h2] at h1
  exact lt_of_le_of_lt (le_trans hle1 (le_of_eq hX0)) hsum_lt

private noncomputable def prefixRatioW20 {m : ℕ} (c : W20GeneralMCircuitPos m) (u : ℕ) : ℝ :=
  (3 : ℝ) ^ partialAscentW20 c u / (2 : ℝ) ^ partialStepW20 c u

private lemma prefixRatioW20_pos {m : ℕ} (c : W20GeneralMCircuitPos m) (u : ℕ) :
    0 < prefixRatioW20 c u := by unfold prefixRatioW20; positivity

private lemma prefixRatioW20_zero {m : ℕ} (c : W20GeneralMCircuitPos m) :
    prefixRatioW20 c 0 = 1 := by simp [prefixRatioW20, partialAscentW20_zero, partialStepW20_zero]

private lemma prefixRatioW20_succ {m : ℕ} (c : W20GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    prefixRatioW20 c (u + 1) =
      prefixRatioW20 c u * ((3 : ℝ) ^ c.a ⟨u, hu⟩ / (2 : ℝ) ^ (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩)) := by
  unfold prefixRatioW20; rw [partialAscentW20_succ c hu, partialStepW20_succ c hu, pow_add, pow_add]; ring

private lemma prefixRatioW20_full_lt_one {m : ℕ} (c : W20GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW20 c) : prefixRatioW20 c m < 1 := by
  have h3lt := (w20_nontrivial_r_ge_five_and_bernoulli c hnt).1
  unfold prefixRatioW20; rw [partialAscentW20_full, partialStepW20_full, div_lt_one (by positivity)]
  exact_mod_cast h3lt

private noncomputable def blockRatioW20 {m : ℕ} (c : W20GeneralMCircuitPos m) (j : Fin m) : ℝ :=
  (3 : ℝ) ^ c.a j / (2 : ℝ) ^ (c.a j + c.d j)

private lemma blockRatioW20_pos {m : ℕ} (c : W20GeneralMCircuitPos m) (j : Fin m) :
    0 < blockRatioW20 c j := by unfold blockRatioW20; positivity

private lemma prefixRatioW20_eq_prod {m : ℕ} (c : W20GeneralMCircuitPos m) {u : ℕ} (hu : u ≤ m) :
    prefixRatioW20 c u = ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW20 c j := by
  induction u with
  | zero => simp [prefixRatioW20_zero]
  | succ u ih =>
      have hlt : u < m := by omega
      rw [prefixRatioW20_succ c hlt, ih (by omega)]
      have hset : Finset.univ.filter (fun j : Fin m => j.1 < u + 1) =
          insert ⟨u, hlt⟩ (Finset.univ.filter (fun j : Fin m => j.1 < u)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨u, hlt⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => j.1 < u) := by simp
      rw [hset, Finset.prod_insert hnotmem, mul_comm]; rfl

private lemma prod_le_one_real_w20 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s); have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma one_le_prod_real_w20 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs1 := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma prod_le_prod_subset_one_le_real_w20 {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) (f : α → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0
  have hd1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real_w20 (t \ s) f (fun i hi => by
    have := Finset.mem_sdiff.mp hi; exact h1 i this.1 this.2)
  nlinarith

private lemma exists_min_prefix_suffix_le_one_w20 {m : ℕ} (c : W20GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW20 c) :
    ∃ rstar : Fin m, ∀ s : ℕ, s ≤ m →
      prefixRatioW20 (rotateMCircuitW20 c rstar.1) m ≤ prefixRatioW20 (rotateMCircuitW20 c rstar.1) s := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨rstar, _, hr_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin m => prefixRatioW20 c j.1) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  refine ⟨rstar, ?_⟩
  set c' := rotateMCircuitW20 c rstar.1
  have hrel := rotateMCircuitW20_partial_rel c rstar
  have hPm_eq : prefixRatioW20 c' m = prefixRatioW20 c m := by
    unfold prefixRatioW20
    rw [partialAscentW20_full, partialStepW20_full, partialAscentW20_full, partialStepW20_full,
        (rotateMCircuitW20_sums c rstar.1).1, (rotateMCircuitW20_sums c rstar.1).2.2]
  have hPm_lt : prefixRatioW20 c m < 1 := prefixRatioW20_full_lt_one c hnt
  intro s hs
  by_cases hsm : s = m
  · rw [hsm]
  · by_cases hlt : rstar.1 + s < m
    · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_lt hlt)
      change partialAscentW20 c' s + partialAscentW20 c rstar.1 = partialAscentW20 c (rstar.1 + s) at hA
      change partialDropW20 c' s + partialDropW20 c rstar.1 = partialDropW20 c (rstar.1 + s) at hD
      have hS : partialStepW20 c' s + partialStepW20 c rstar.1 = partialStepW20 c (rstar.1 + s) := by
        unfold partialStepW20; omega
      have hmin := hr_min ⟨rstar.1 + s, hlt⟩ (Finset.mem_univ _)
      have hmul : prefixRatioW20 c' s * prefixRatioW20 c rstar.1 = prefixRatioW20 c (rstar.1 + s) := by
        unfold prefixRatioW20; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have hpos := prefixRatioW20_pos c rstar.1
      have h1le : 1 ≤ prefixRatioW20 c' s := by nlinarith
      linarith
    · by_cases heq : rstar.1 + s = m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_eq heq)
        change partialAscentW20 c' s + partialAscentW20 c rstar.1 = partialAscentW20 c (rstar.1 + s) at hA
        change partialDropW20 c' s + partialDropW20 c rstar.1 = partialDropW20 c (rstar.1 + s) at hD
        rw [heq] at hA hD
        have hS : partialStepW20 c' s + partialStepW20 c rstar.1 = partialStepW20 c m := by
          unfold partialStepW20; omega
        have hmul : prefixRatioW20 c' s * prefixRatioW20 c rstar.1 = prefixRatioW20 c m := by
          unfold prefixRatioW20; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hmin0 := hr_min ⟨0, hm0⟩ (Finset.mem_univ _)
        rw [prefixRatioW20_zero] at hmin0
        have hpos_s := prefixRatioW20_pos c' s
        rw [hPm_eq, ← hmul]; nlinarith
      · have hgt : m < rstar.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 (le_of_lt hgt)
        change partialAscentW20 c' s + partialAscentW20 c rstar.1 =
          (∑ j : Fin m, c.a j) + partialAscentW20 c (rstar.1 + s - m) at hA
        change partialDropW20 c' s + partialDropW20 c rstar.1 =
          (∑ j : Fin m, c.d j) + partialDropW20 c (rstar.1 + s - m) at hD
        have hS : partialStepW20 c' s + partialStepW20 c rstar.1 =
            (∑ j : Fin m, (c.a j + c.d j)) + partialStepW20 c (rstar.1 + s - m) := by
          unfold partialStepW20; rw [Finset.sum_add_distrib]; omega
        have hlt2 : rstar.1 + s - m < m := by have := rstar.2; omega
        have hmin := hr_min ⟨rstar.1 + s - m, hlt2⟩ (Finset.mem_univ _)
        have hmul : prefixRatioW20 c' s * prefixRatioW20 c rstar.1 =
            prefixRatioW20 c m * prefixRatioW20 c (rstar.1 + s - m) := by
          unfold prefixRatioW20
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW20_full, partialStepW20_full, hA, hS]
        have hpos2 := prefixRatioW20_pos c (rstar.1 + s - m)
        have hpos_s := prefixRatioW20_pos c' s
        rw [hPm_eq]; nlinarith

private lemma exists_raney_boundary_suffix_le_one_w20 {m : ℕ} (c : W20GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW20 c) :
    have hm0 : 0 < m := by have := c.hm; omega
    ∃ r0 : Fin m,
      (∀ s : ℕ, s ≤ m →
        prefixRatioW20 (rotateMCircuitW20 c r0.1) m ≤ prefixRatioW20 (rotateMCircuitW20 c r0.1) s) ∧
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW20 (rotateMCircuitW20 c r0.1) ∧
      ((expandingSetW20 c).Nonempty → ⟨0, hm0⟩ ∈ expandingSetW20 (rotateMCircuitW20 c r0.1)) := by
  intro hm0
  have hlast_of_suf : ∀ (c' : W20GeneralMCircuitPos m),
      (∀ s : ℕ, s ≤ m → prefixRatioW20 c' m ≤ prefixRatioW20 c' s) →
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW20 c' := by
    intro c' hsuf hmem
    have hle := hsuf (m - 1) (by omega)
    have hsucc := prefixRatioW20_succ c' (by omega : m - 1 < m)
    have hmeq : m - 1 + 1 = m := by omega
    rw [hmeq] at hsucc
    have hpos := prefixRatioW20_pos c' (m - 1)
    have hRle1 : (3 : ℝ) ^ c'.a ⟨m - 1, by omega⟩ / (2 : ℝ) ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) ≤ 1 := by
      nlinarith
    rw [div_le_one (by positivity)] at hRle1
    have h3le2 : 3 ^ c'.a ⟨m - 1, by omega⟩ ≤ 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by
      exact_mod_cast hRle1
    simp only [expandingSetW20, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have heq : 3 ^ c'.a ⟨m - 1, by omega⟩ = 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by omega
    have hodd : 3 ^ c'.a ⟨m - 1, by omega⟩ % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have heven : 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) % 2 = 0 := by
      have := dvd_pow_self 2 (by have := c'.ha_pos ⟨m - 1, by omega⟩; omega : c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩ ≠ 0)
      omega
    omega
  obtain ⟨rstar, hsuf1⟩ := exists_min_prefix_suffix_le_one_w20 c hnt
  by_cases hne : (expandingSetW20 c).Nonempty
  · set c1 := rotateMCircuitW20 c rstar.1
    have hcard_eq : (expandingSetW20 c1).card = (expandingSetW20 c).card :=
      rotateMCircuitW20_expandingCount c rstar.1
    have hne1 : (expandingSetW20 c1).Nonempty := Finset.card_pos.mp (by rw [hcard_eq]; exact Finset.card_pos.mpr hne)
    obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image (expandingSetW20 c1) (fun j : Fin m => j.1) hne1
    have hlt_contr : ∀ i : Fin m, i.1 < j0.1 → blockRatioW20 c1 i ≤ 1 := by
      intro i hi; have hnot : i ∉ expandingSetW20 c1 := by intro hmem; have := hj0_min i hmem; omega
      simp only [expandingSetW20, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      unfold blockRatioW20; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot)
    have hpre_le : ∀ u : ℕ, u ≤ j0.1 → prefixRatioW20 c1 j0.1 ≤ prefixRatioW20 c1 u := by
      intro u hu; have hj0m : j0.1 ≤ m := le_of_lt j0.2
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < u))
          (Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : Finset.univ.filter (fun j : Fin m => j.1 < j0.1) =
          Finset.univ.filter (fun j : Fin m => j.1 < u) ∪
            Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      rw [prefixRatioW20_eq_prod c1 hj0m, prefixRatioW20_eq_prod c1 (le_trans hu hj0m),
          hunion, Finset.prod_union hdisj]
      have hpos : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW20 c1 j :=
        Finset.prod_nonneg (fun j _ => le_of_lt (blockRatioW20_pos c1 j))
      have hle1 : (∏ j ∈ Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1), blockRatioW20 c1 j) ≤ 1 :=
        prod_le_one_real_w20 _ _ (fun j _ => le_of_lt (blockRatioW20_pos c1 j))
          (fun j hj => hlt_contr j (Finset.mem_filter.mp hj).2.2)
      nlinarith
    set r0 : Fin m := ⟨(rstar.1 + j0.1) % m, Nat.mod_lt _ hm0⟩
    set c2 := rotateMCircuitW20 c1 j0.1
    have hc2_eq : c2 = rotateMCircuitW20 c r0.1 := rotateMCircuitW20_rotate c rstar.1 j0.1
    have hsuf2 : ∀ s : ℕ, s ≤ m → prefixRatioW20 c2 m ≤ prefixRatioW20 c2 s := by
      have hrel := rotateMCircuitW20_partial_rel c1 j0
      have hPm_eq : prefixRatioW20 c2 m = prefixRatioW20 c1 m := by
        unfold prefixRatioW20
        rw [partialAscentW20_full, partialStepW20_full, partialAscentW20_full, partialStepW20_full,
            (rotateMCircuitW20_sums c1 j0.1).1, (rotateMCircuitW20_sums c1 j0.1).2.2]
      have hP0_le1 : prefixRatioW20 c1 j0.1 ≤ 1 := by
        have := hpre_le 0 (Nat.zero_le _); rwa [prefixRatioW20_zero] at this
      have hPj0_pos := prefixRatioW20_pos c1 j0.1
      have hPm_pos := prefixRatioW20_pos c1 m
      intro s hs
      by_cases hle : j0.1 + s ≤ m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 hle
        change partialAscentW20 c2 s + partialAscentW20 c1 j0.1 = partialAscentW20 c1 (j0.1 + s) at hA
        change partialDropW20 c2 s + partialDropW20 c1 j0.1 = partialDropW20 c1 (j0.1 + s) at hD
        have hS : partialStepW20 c2 s + partialStepW20 c1 j0.1 = partialStepW20 c1 (j0.1 + s) := by
          unfold partialStepW20; omega
        have hmul : prefixRatioW20 c2 s * prefixRatioW20 c1 j0.1 = prefixRatioW20 c1 (j0.1 + s) := by
          unfold prefixRatioW20; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hsuf_js := hsuf1 (j0.1 + s) hle
        rw [hPm_eq]; nlinarith
      · have hgt : m ≤ j0.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 hgt
        change partialAscentW20 c2 s + partialAscentW20 c1 j0.1 =
          (∑ j : Fin m, c1.a j) + partialAscentW20 c1 (j0.1 + s - m) at hA
        change partialDropW20 c2 s + partialDropW20 c1 j0.1 =
          (∑ j : Fin m, c1.d j) + partialDropW20 c1 (j0.1 + s - m) at hD
        have hS : partialStepW20 c2 s + partialStepW20 c1 j0.1 =
            (∑ j : Fin m, (c1.a j + c1.d j)) + partialStepW20 c1 (j0.1 + s - m) := by
          unfold partialStepW20; rw [Finset.sum_add_distrib]; omega
        have hmul : prefixRatioW20 c2 s * prefixRatioW20 c1 j0.1 =
            prefixRatioW20 c1 m * prefixRatioW20 c1 (j0.1 + s - m) := by
          unfold prefixRatioW20
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW20_full, partialStepW20_full, hA, hS]
        have hpu := hpre_le (j0.1 + s - m) (by omega)
        rw [hPm_eq]; nlinarith
    refine ⟨r0, by rw [← hc2_eq]; exact hsuf2, by rw [← hc2_eq]; exact hlast_of_suf c2 hsuf2, ?_⟩
    intro _; rw [← hc2_eq]
    simp only [expandingSetW20, Finset.mem_filter, Finset.mem_univ, true_and] at hj0_mem ⊢
    dsimp only [c2, rotateMCircuitW20]
    have hidx : (⟨(0 + j0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j0 :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt j0.2)
    rw [hidx]; exact hj0_mem
  · exact ⟨rstar, hsuf1, hlast_of_suf _ hsuf1, fun h => absurd h hne⟩

private lemma interval_prod_le_expanding_prefix_w20 {m : ℕ} (c : W20GeneralMCircuitPos m)
    {s k : ℕ} (hsk : s ≤ k) (hkm : k ≤ m) :
    prefixRatioW20 c k / prefixRatioW20 c s ≤
      ∏ j ∈ (expandingSetW20 c).filter (fun j : Fin m => j.1 < k), blockRatioW20 c j := by
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < s))
      (Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Finset.univ.filter (fun j : Fin m => j.1 < k) =
      Finset.univ.filter (fun j : Fin m => j.1 < s) ∪
        Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdiv : prefixRatioW20 c k / prefixRatioW20 c s =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k), blockRatioW20 c j := by
    rw [prefixRatioW20_eq_prod c hkm, prefixRatioW20_eq_prod c (le_trans hsk hkm),
        hunion, Finset.prod_union hdisj, mul_div_cancel_left₀ _
          (ne_of_gt (Finset.prod_pos (fun j _ => blockRatioW20_pos c j)))]
  rw [hdiv]
  set I := Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)
  set I_E := I.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)
  set I_C := I.filter (fun j => ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j))
  have hsplit : (∏ j ∈ I, blockRatioW20 c j) = (∏ j ∈ I_E, blockRatioW20 c j) * (∏ j ∈ I_C, blockRatioW20 c j) :=
    (Finset.prod_filter_mul_prod_filter_not I (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) (blockRatioW20 c)).symm
  rw [hsplit]
  have hC_le1 : (∏ j ∈ I_C, blockRatioW20 c j) ≤ 1 :=
    prod_le_one_real_w20 I_C (blockRatioW20 c) (fun j _ => le_of_lt (blockRatioW20_pos c j)) (fun j hj => by
      have hnot : ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) := (Finset.mem_filter.mp hj).2
      unfold blockRatioW20; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot))
  have hsub : I_E ⊆ (expandingSetW20 c).filter (fun j : Fin m => j.1 < k) := by
    intro j hj; simp only [I_E, I, expandingSetW20, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.2, hj.1.2⟩
  have hE_le : (∏ j ∈ I_E, blockRatioW20 c j) ≤
      ∏ j ∈ (expandingSetW20 c).filter (fun j : Fin m => j.1 < k), blockRatioW20 c j :=
    prod_le_prod_subset_one_le_real_w20 hsub (blockRatioW20 c) (fun j _ => le_of_lt (blockRatioW20_pos c j))
      (fun j hj _ => by
        have hexp : 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j := by
          simp only [expandingSetW20, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj.1
        unfold blockRatioW20; rw [one_le_div (by positivity)]; exact_mod_cast hexp)
  have hIE_pos : 0 < ∏ j ∈ I_E, blockRatioW20 c j := Finset.prod_pos (fun j _ => blockRatioW20_pos c j)
  calc (∏ j ∈ I_E, blockRatioW20 c j) * (∏ j ∈ I_C, blockRatioW20 c j)
      ≤ (∏ j ∈ I_E, blockRatioW20 c j) * 1 := mul_le_mul_of_nonneg_left hC_le1 (le_of_lt hIE_pos)
    _ = ∏ j ∈ I_E, blockRatioW20 c j := mul_one _
    _ ≤ ∏ j ∈ (expandingSetW20 c).filter (fun j : Fin m => j.1 < k), blockRatioW20 c j := hE_le

private lemma universal_master_block_log_bound_with_drop_w20 {m : ℕ} (c : W20GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW20 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW20 c m ≤ prefixRatioW20 c s)
    (k : Fin m) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    let Elt := (expandingSetW20 c).filter (fun j : Fin m => j.1 < k.1)
    (c.a k : ℝ) < L + (x - 1) * (∑ j ∈ Elt, (c.a j : ℝ)) - ∑ j ∈ Elt, (c.d j : ℝ) := by
  intro K S x L Elt
  have hm0 : 0 < m := by have := c.hm; omega
  have h3lt := (w20_nontrivial_r_ge_five_and_bernoulli c hnt).1
  set ck := rotateMCircuitW20 c k.1
  have hsum_ck := rotateMCircuitW20_sums c k.1
  have hX0 := w20_X0_strict_lt_sum ck; dsimp only at hX0; rw [hsum_ck.1, hsum_ck.2.2] at hX0
  have ha_eq : ck.a ⟨0, hm0⟩ = c.a k := by
    dsimp only [ck, rotateMCircuitW20]
    have : (⟨(0 + k.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = k :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt k.2)
    rw [this]
  rw [ha_eq] at hX0
  have hX0_r : ((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW20 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW20 ck (t + 1)) := by
    have hcast : (((2 ^ S - 3 ^ K) * 2 ^ c.a k : ℕ) : ℝ) <
        ((∑ t ∈ Finset.range m, 2 ^ partialStepW20 ck (t + 1) * 3 ^ (K - partialAscentW20 ck (t + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hX0
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt h3lt), Nat.cast_sum] at hcast
    push_cast at hcast; exact hcast
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hdiv_lt : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, prefixRatioW20 ck m / prefixRatioW20 ck (t + 1) := by
    have hL : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k =
        (((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k) / (2 : ℝ) ^ S := by field_simp
    rw [hL]
    have hR : (∑ t ∈ Finset.range m, prefixRatioW20 ck m / prefixRatioW20 ck (t + 1)) =
        (∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW20 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW20 ck (t + 1))) /
          (2 : ℝ) ^ S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htlt : t < m := Finset.mem_range.mp ht
      have hAle : partialAscentW20 ck (t + 1) ≤ K := by
        dsimp only [K]; rw [← hsum_ck.1, ← partialAscentW20_full ck]; exact partialAscentW20_mono ck (by omega)
      unfold prefixRatioW20
      rw [partialAscentW20_full, partialStepW20_full, hsum_ck.1, hsum_ck.2.2]
      have h3split : (3 : ℝ) ^ K = (3 : ℝ) ^ partialAscentW20 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW20 ck (t + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hAle]
      dsimp only [K, S] at h3split ⊢; rw [h3split]; field_simp
    rw [hR]; exact div_lt_div_of_pos_right hX0_r h2S_pos
  have hrel := rotateMCircuitW20_partial_rel c k
  have hPck_m : prefixRatioW20 ck m = prefixRatioW20 c m := by
    unfold prefixRatioW20
    rw [partialAscentW20_full, partialStepW20_full, partialAscentW20_full, partialStepW20_full,
        hsum_ck.1, hsum_ck.2.2]
  have hterm_le : ∀ t ∈ Finset.range m,
      prefixRatioW20 ck m / prefixRatioW20 ck (t + 1) ≤ ∏ j ∈ Elt, blockRatioW20 c j := by
    intro t ht; have htlt : t < m := Finset.mem_range.mp ht
    by_cases hle : k.1 + (t + 1) ≤ m
    · obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).1 hle
      change partialAscentW20 ck (t + 1) + partialAscentW20 c k.1 = partialAscentW20 c (k.1 + (t + 1)) at hA
      change partialDropW20 ck (t + 1) + partialDropW20 c k.1 = partialDropW20 c (k.1 + (t + 1)) at hD
      have hS : partialStepW20 ck (t + 1) + partialStepW20 c k.1 = partialStepW20 c (k.1 + (t + 1)) := by
        unfold partialStepW20; omega
      have hmul : prefixRatioW20 ck (t + 1) * prefixRatioW20 c k.1 = prefixRatioW20 c (k.1 + (t + 1)) := by
        unfold prefixRatioW20; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have heq : prefixRatioW20 ck m / prefixRatioW20 ck (t + 1) =
          (prefixRatioW20 c m / prefixRatioW20 c (k.1 + (t + 1))) * prefixRatioW20 c k.1 := by
        rw [hPck_m, ← hmul]
        have hp1 := ne_of_gt (prefixRatioW20_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW20_pos c k.1)
        field_simp
      rw [heq]
      have hsuf1 : prefixRatioW20 c m / prefixRatioW20 c (k.1 + (t + 1)) ≤ 1 := by
        rw [div_le_one (prefixRatioW20_pos c _)]; exact hsuf (k.1 + (t + 1)) hle
      have hint := interval_prod_le_expanding_prefix_w20 c (Nat.zero_le k.1) (le_of_lt k.2)
      rw [prefixRatioW20_zero, div_one] at hint
      calc (prefixRatioW20 c m / prefixRatioW20 c (k.1 + (t + 1))) * prefixRatioW20 c k.1
          ≤ 1 * prefixRatioW20 c k.1 := mul_le_mul_of_nonneg_right hsuf1 (le_of_lt (prefixRatioW20_pos c k.1))
        _ = prefixRatioW20 c k.1 := one_mul _
        _ ≤ ∏ j ∈ Elt, blockRatioW20 c j := hint
    · have hgt : m < k.1 + (t + 1) := by omega
      obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).2 (le_of_lt hgt)
      change partialAscentW20 ck (t + 1) + partialAscentW20 c k.1 =
        (∑ j : Fin m, c.a j) + partialAscentW20 c (k.1 + (t + 1) - m) at hA
      change partialDropW20 ck (t + 1) + partialDropW20 c k.1 =
        (∑ j : Fin m, c.d j) + partialDropW20 c (k.1 + (t + 1) - m) at hD
      have hS : partialStepW20 ck (t + 1) + partialStepW20 c k.1 =
          S + partialStepW20 c (k.1 + (t + 1) - m) := by
        unfold partialStepW20; dsimp only [S]; rw [Finset.sum_add_distrib]; omega
      have hmul : prefixRatioW20 ck (t + 1) * prefixRatioW20 c k.1 =
          prefixRatioW20 c m * prefixRatioW20 c (k.1 + (t + 1) - m) := by
        unfold prefixRatioW20
        rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
            partialAscentW20_full, partialStepW20_full, hA, hS]
      have heq : prefixRatioW20 ck m / prefixRatioW20 ck (t + 1) =
          prefixRatioW20 c k.1 / prefixRatioW20 c (k.1 + (t + 1) - m) := by
        rw [hPck_m]
        have hp1 := ne_of_gt (prefixRatioW20_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW20_pos c (k.1 + (t + 1) - m))
        rw [div_eq_div_iff hp1 hp2]; linarith
      rw [heq]; exact interval_prod_le_expanding_prefix_w20 c (by omega) (le_of_lt k.2)
  have hprod_eq : (∏ j ∈ Elt, blockRatioW20 c j) =
      ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) / (2 : ℝ) ^ (∑ j ∈ Elt, c.d j) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_); unfold blockRatioW20; rw [div_pow, pow_add, div_div]
  set Asum := ∑ j ∈ Elt, c.a j
  set Dsum := ∑ j ∈ Elt, c.d j
  have hmb : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
    have hsum_ub : (∑ t ∈ Finset.range m, prefixRatioW20 ck m / prefixRatioW20 ck (t + 1)) ≤
        (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
      calc (∑ t ∈ Finset.range m, prefixRatioW20 ck m / prefixRatioW20 ck (t + 1))
          ≤ ∑ _t ∈ Finset.range m, (∏ j ∈ Elt, blockRatioW20 c j) :=
            Finset.sum_le_sum (fun t ht => hterm_le t ht)
        _ = (m : ℝ) * (∏ j ∈ Elt, blockRatioW20 c j) := by simp
        _ = (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by rw [hprod_eq]
    exact lt_of_lt_of_le hdiv_lt hsum_ub
  have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
    have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
    linarith
  have h2ak_lt : (2 : ℝ) ^ c.a k <
      ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]; linarith
  have hlog_lt := Real.log_lt_log (by positivity) h2ak_lt
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      show Real.log (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) =
          Real.log (((3 : ℝ) / 2) ^ Asum) - Real.log ((2 : ℝ) ^ Dsum) from
        Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow,
      show Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 from
        Real.log_div (by norm_num) (by norm_num)] at hlog_lt
  have hdiv := div_lt_div_of_pos_right hlog_lt hlog2_pos
  have hL_eq : ((c.a k : ℝ) * Real.log 2) / Real.log 2 = (c.a k : ℝ) := by field_simp
  have hR_eq : (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) +
        ((Asum : ℝ) * (Real.log 3 - Real.log 2) - (Dsum : ℝ) * Real.log 2)) / Real.log 2 =
      L + (x - 1) * (Asum : ℝ) - (Dsum : ℝ) := by dsimp only [L, x]; field_simp; ring
  rw [hL_eq, hR_eq] at hdiv
  have hcastA : (Asum : ℝ) = ∑ j ∈ Elt, (c.a j : ℝ) := by dsimp only [Asum]; rw [Nat.cast_sum]
  have hcastD : (Dsum : ℝ) = ∑ j ∈ Elt, (c.d j : ℝ) := by dsimp only [Dsum]; rw [Nat.cast_sum]
  rw [hcastA, hcastD] at hdiv; exact hdiv


private lemma geomSumW20_succ (x : ℝ) (p : ℕ) :
    geomSumW20 x (p + 1) = geomSumW20 x p + x ^ p := by
  unfold geomSumW20; exact Finset.sum_range_succ _ p

private lemma geomSumW20_mul_sub_one (x : ℝ) (p : ℕ) :
    (x - 1) * geomSumW20 x p = x ^ p - 1 := by
  induction p with
  | zero => simp [geomSumW20]
  | succ p ih => rw [geomSumW20_succ, mul_add, ih]; ring

private lemma geomSumW20_eq_div {x : ℝ} (hx : x ≠ 1) (p : ℕ) :
    geomSumW20 x p = (x ^ p - 1) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact geomSumW20_mul_sub_one x p

private lemma geomSumW20_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (p : ℕ) :
    geomSumW20 x p ≤ geomSumW20 y p := by
  unfold geomSumW20
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ hx hxy i)

private lemma geomSumW20_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    0 ≤ geomSumW20 x p := by
  unfold geomSumW20
  exact Finset.sum_nonneg (fun i _ => pow_nonneg hx i)

private lemma geomSumW20_le_of_le {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    geomSumW20 x a ≤ geomSumW20 x b := by
  unfold geomSumW20
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun i _ _ => pow_nonneg hx i)

private lemma geomBonusW20_succ (x : ℝ) (m : ℕ) :
    geomBonusW20 x (m + 1) = geomBonusW20 x m + geomSumW20 x m := by
  unfold geomBonusW20; exact Finset.sum_range_succ _ m

private lemma geomBonusW20_mul_sub_one (x : ℝ) (m : ℕ) :
    (x - 1) * geomBonusW20 x m = geomSumW20 x m - (m : ℝ) := by
  induction m with
  | zero => simp [geomBonusW20, geomSumW20]
  | succ m ih =>
      rw [geomBonusW20_succ, geomSumW20_succ, mul_add, ih, geomSumW20_mul_sub_one]
      push_cast; ring

private lemma geomBonusW20_eq_div {x : ℝ} (hx : x ≠ 1) (m : ℕ) :
    geomBonusW20 x m = (geomSumW20 x m - (m : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact geomBonusW20_mul_sub_one x m

private lemma geomBonusW20_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) :
    geomBonusW20 x m ≤ geomBonusW20 y m := by
  unfold geomBonusW20
  exact Finset.sum_le_sum (fun i _ => geomSumW20_mono hx hxy i)

private lemma geomBonusW20_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ geomBonusW20 x m := by
  unfold geomBonusW20
  exact Finset.sum_nonneg (fun i _ => geomSumW20_nonneg hx i)

private lemma qSpacedWeightW20_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (q k : ℕ) :
    qSpacedWeightW20 x q k ≤ qSpacedWeightW20 y q k := by
  unfold qSpacedWeightW20
  have hy : 0 ≤ y := le_trans hx hxy
  have h1 : 1 + ((q - 1 : ℕ) : ℝ) * x ≤ 1 + ((q - 1 : ℕ) : ℝ) * y := by
    have : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hxy, this]
  exact mul_le_mul h1 (geomSumW20_mono hx hxy k) (geomSumW20_nonneg hx k) (by positivity)

private lemma qSpacedBonusW20_mul_sub_one (x : ℝ) {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    (x - 1) * qSpacedBonusW20 x q k = qSpacedWeightW20 x q k - ((q * k : ℕ) : ℝ) := by
  unfold qSpacedBonusW20 qSpacedWeightW20
  have hgb := geomBonusW20_mul_sub_one x k
  have hq_cast : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by
    have : q - 1 + 1 = q := by omega
    exact_mod_cast this
  have hqk : ((q * k : ℕ) : ℝ) = (q : ℝ) * (k : ℝ) := Nat.cast_mul q k
  rw [hqk]
  calc (x - 1) * (((q - 1 : ℕ) : ℝ) * (k : ℝ) + (1 + ((q - 1 : ℕ) : ℝ) * x) * geomBonusW20 x k)
      = (x - 1) * (((q - 1 : ℕ) : ℝ) * (k : ℝ)) + (1 + ((q - 1 : ℕ) : ℝ) * x) * ((x - 1) * geomBonusW20 x k) := by ring
    _ = (x - 1) * (((q - 1 : ℕ) : ℝ) * (k : ℝ)) + (1 + ((q - 1 : ℕ) : ℝ) * x) * (geomSumW20 x k - (k : ℝ)) := by rw [hgb]
    _ = (1 + ((q - 1 : ℕ) : ℝ) * x) * geomSumW20 x k - (((q - 1 : ℕ) : ℝ) + 1) * (k : ℝ) := by ring
    _ = (1 + ((q - 1 : ℕ) : ℝ) * x) * geomSumW20 x k - (q : ℝ) * (k : ℝ) := by rw [hq_cast]

private lemma qSpacedBonusW20_eq_div {x : ℝ} (hx : x ≠ 1) {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    qSpacedBonusW20 x q k = (qSpacedWeightW20 x q k - ((q * k : ℕ) : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact qSpacedBonusW20_mul_sub_one x hq k

private lemma qSpacedBonusW20_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (q k : ℕ) :
    qSpacedBonusW20 x q k ≤ qSpacedBonusW20 y q k := by
  unfold qSpacedBonusW20
  have hy : 0 ≤ y := le_trans hx hxy
  have h1 : 1 + ((q - 1 : ℕ) : ℝ) * x ≤ 1 + ((q - 1 : ℕ) : ℝ) * y := by
    have : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hxy, this]
  have h2 := mul_le_mul h1 (geomBonusW20_mono hx hxy k) (geomBonusW20_nonneg hx k) (by positivity)
  linarith

private lemma qSpacedBonusW20_nonneg {x : ℝ} (hx : 0 ≤ x) (q k : ℕ) :
    0 ≤ qSpacedBonusW20 x q k := by
  unfold qSpacedBonusW20
  have := geomBonusW20_nonneg hx k
  positivity

private lemma rcBonusW20_nonneg {x : ℝ} (hx : 0 ≤ x) (m R C : ℕ) :
    0 ≤ rcBonusW20 x m R C := by
  unfold rcBonusW20
  exact Finset.sum_nonneg (fun _ _ => geomSumW20_nonneg hx _)

private lemma rcWeightW20_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m R C : ℕ) :
    rcWeightW20 x m R C ≤ rcWeightW20 y m R C := by
  unfold rcWeightW20
  exact Finset.sum_le_sum (fun t _ => pow_le_pow_left₀ hx hxy _)

private lemma rcBonusW20_mul_sub_one (x : ℝ) (m R C : ℕ) :
    (x - 1) * rcBonusW20 x m R C = rcWeightW20 x m R C - (m : ℝ) := by
  unfold rcBonusW20 rcWeightW20
  rw [Finset.mul_sum]
  calc ∑ t ∈ Finset.range m, (x - 1) * geomSumW20 x (min (rcBoundW20 R C t) (rcBoundW20 R C (m - C)))
      = ∑ t ∈ Finset.range m, (x ^ min (rcBoundW20 R C t) (rcBoundW20 R C (m - C)) - 1) :=
        Finset.sum_congr rfl (fun t _ => geomSumW20_mul_sub_one x _)
    _ = (∑ t ∈ Finset.range m, x ^ min (rcBoundW20 R C t) (rcBoundW20 R C (m - C))) - ∑ _t ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_sub_distrib _ _
    _ = (∑ t ∈ Finset.range m, x ^ min (rcBoundW20 R C t) (rcBoundW20 R C (m - C))) - (m : ℝ) := by simp

private lemma rcBonusW20_eq_div {x : ℝ} (hx : x ≠ 1) (m R C : ℕ) :
    rcBonusW20 x m R C = (rcWeightW20 x m R C - (m : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact rcBonusW20_mul_sub_one x m R C

private lemma rcBonusW20_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m R C : ℕ) :
    rcBonusW20 x m R C ≤ rcBonusW20 y m R C := by
  unfold rcBonusW20
  exact Finset.sum_le_sum (fun t _ => geomSumW20_mono hx hxy _)

private lemma rcWeightW20_2_1_closed (x : ℝ) (k : ℕ) :
    rcWeightW20 x (3 * k) 2 1 = (1 + x + x ^ 2) * geomSumW20 (x ^ 2) k := by
  induction k with
  | zero => simp [rcWeightW20, geomSumW20]
  | succ k ih =>
      unfold rcWeightW20 at ih ⊢
      have hsub1 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
      have hcap : rcBoundW20 2 1 (3 * (k + 1) - 1) = 2 * k + 2 := by
        rw [hsub1]; unfold rcBoundW20
        have hdiv : (3 * k + 2) / 3 = k := by omega
        have hmod : (3 * k + 2) % 3 = 2 := by omega
        rw [show 2 + 1 = 3 by rfl, hdiv, hmod]; omega
      have hcap_old : ∀ t < 3 * k,
          min (rcBoundW20 2 1 t) (rcBoundW20 2 1 (3 * k - 1)) = rcBoundW20 2 1 t := by
        intro t ht
        apply min_eq_left
        unfold rcBoundW20
        have : 2 + 1 = 3 := rfl
        rw [this]; omega
      have hcap_new : ∀ t < 3 * (k + 1),
          min (rcBoundW20 2 1 t) (rcBoundW20 2 1 (3 * (k + 1) - 1)) = rcBoundW20 2 1 t := by
        intro t ht
        apply min_eq_left
        rw [hcap]; unfold rcBoundW20
        have : 2 + 1 = 3 := rfl
        rw [this]; omega
      have hsum_old : (∑ t ∈ Finset.range (3 * k), x ^ min (rcBoundW20 2 1 t) (rcBoundW20 2 1 (3 * k - 1))) =
          ∑ t ∈ Finset.range (3 * k), x ^ rcBoundW20 2 1 t :=
        Finset.sum_congr rfl (fun t ht => by rw [hcap_old t (Finset.mem_range.mp ht)])
      rw [hsum_old] at ih
      have hsum_new : (∑ t ∈ Finset.range (3 * (k + 1)), x ^ min (rcBoundW20 2 1 t) (rcBoundW20 2 1 (3 * (k + 1) - 1))) =
          ∑ t ∈ Finset.range (3 * (k + 1)), x ^ rcBoundW20 2 1 t :=
        Finset.sum_congr rfl (fun t ht => by rw [hcap_new t (Finset.mem_range.mp ht)])
      rw [hsum_new, show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, geomSumW20_succ]
      have hb0 : rcBoundW20 2 1 (3 * k) = 2 * k := by
        unfold rcBoundW20; rw [show 2 + 1 = 3 by rfl]; omega
      have hb1 : rcBoundW20 2 1 (3 * k + 1) = 2 * k + 1 := by
        unfold rcBoundW20; rw [show 2 + 1 = 3 by rfl]; omega
      have hb2 : rcBoundW20 2 1 (3 * k + 1 + 1) = 2 * k + 2 := by
        unfold rcBoundW20; rw [show 2 + 1 = 3 by rfl]; omega
      rw [hb0, hb1, hb2, ← pow_mul]; ring

private lemma rcWeightW20_2_2_closed (x : ℝ) (k : ℕ) :
    rcWeightW20 x (4 * k) 2 2 = (1 + x + 2 * x ^ 2) * geomSumW20 (x ^ 2) k := by
  induction k with
  | zero => simp [rcWeightW20, geomSumW20]
  | succ k ih =>
      unfold rcWeightW20 at ih ⊢
      have hsub2 : 4 * (k + 1) - 2 = 4 * k + 2 := by omega
      have hcap : rcBoundW20 2 2 (4 * (k + 1) - 2) = 2 * k + 2 := by
        rw [hsub2]; unfold rcBoundW20; rw [show 2 + 2 = 4 by rfl]; omega
      have hcap_old : ∀ t < 4 * k,
          min (rcBoundW20 2 2 t) (rcBoundW20 2 2 (4 * k - 2)) = rcBoundW20 2 2 t := by
        intro t ht
        apply min_eq_left
        unfold rcBoundW20; rw [show 2 + 2 = 4 by rfl]; omega
      have hcap_new : ∀ t < 4 * (k + 1),
          min (rcBoundW20 2 2 t) (rcBoundW20 2 2 (4 * (k + 1) - 2)) = rcBoundW20 2 2 t := by
        intro t ht
        apply min_eq_left
        rw [hcap]; unfold rcBoundW20; rw [show 2 + 2 = 4 by rfl]; omega
      have hsum_old : (∑ t ∈ Finset.range (4 * k), x ^ min (rcBoundW20 2 2 t) (rcBoundW20 2 2 (4 * k - 2))) =
          ∑ t ∈ Finset.range (4 * k), x ^ rcBoundW20 2 2 t :=
        Finset.sum_congr rfl (fun t ht => by rw [hcap_old t (Finset.mem_range.mp ht)])
      rw [hsum_old] at ih
      have hsum_new : (∑ t ∈ Finset.range (4 * (k + 1)), x ^ min (rcBoundW20 2 2 t) (rcBoundW20 2 2 (4 * (k + 1) - 2))) =
          ∑ t ∈ Finset.range (4 * (k + 1)), x ^ rcBoundW20 2 2 t :=
        Finset.sum_congr rfl (fun t ht => by rw [hcap_new t (Finset.mem_range.mp ht)])
      rw [hsum_new, show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          ih, geomSumW20_succ]
      have hb0 : rcBoundW20 2 2 (4 * k) = 2 * k := by
        unfold rcBoundW20; rw [show 2 + 2 = 4 by rfl]; omega
      have hb1 : rcBoundW20 2 2 (4 * k + 1) = 2 * k + 1 := by
        unfold rcBoundW20; rw [show 2 + 2 = 4 by rfl]; omega
      have hb2 : rcBoundW20 2 2 (4 * k + 1 + 1) = 2 * k + 2 := by
        unfold rcBoundW20; rw [show 2 + 2 = 4 by rfl]; omega
      have hb3 : rcBoundW20 2 2 (4 * k + 1 + 1 + 1) = 2 * k + 2 := by
        unfold rcBoundW20; rw [show 2 + 2 = 4 by rfl]; omega
      rw [hb0, hb1, hb2, hb3, ← pow_mul]; ring

private lemma rotateMCircuitW20_rcBounded {m R C : ℕ} {c : W20GeneralMCircuitPos m}
    (hrc : IsRCExpandingRunBoundedW20 c R C) (r : ℕ) :
    IsRCExpandingRunBoundedW20 (rotateMCircuitW20 c r) R C := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨hR, hC, hrun, hgap⟩ := hrc
  have hmem_iff : ∀ j : Fin m, j ∈ expandingSetW20 (rotateMCircuitW20 c r) ↔
      (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW20 c := by
    intro j; simp only [expandingSetW20, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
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

private lemma rc_window_card_le_R_w20 {m R C : ℕ} (c' : W20GeneralMCircuitPos m)
    (hrc : IsRCExpandingRunBoundedW20 c' R C)
    {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) (hlen : b - a ≤ R + C) :
    ((expandingSetW20 c').filter (fun j : Fin m => a ≤ j.1 ∧ j.1 < b)).card ≤ R := by
  have hm0 : 0 < m := by have := c'.hm; omega
  obtain ⟨hR, hC, hrun, hgap⟩ := hrc
  set S := (expandingSetW20 c').filter (fun j : Fin m => a ≤ j.1 ∧ j.1 < b)
  by_contra hgt; push Not at hgt
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨lo, hlo_mem, hlo_min⟩ := Finset.exists_min_image S (fun j : Fin m => j.1) hS_ne
  obtain ⟨hi, hhi_mem, hhi_max⟩ := Finset.exists_max_image S (fun j : Fin m => j.1) hS_ne
  have hlo_a : a ≤ lo.1 := (Finset.mem_filter.mp hlo_mem).2.1
  have hlo_E : lo ∈ expandingSetW20 c' := (Finset.mem_filter.mp hlo_mem).1
  have hhi_b : hi.1 < b := (Finset.mem_filter.mp hhi_mem).2.2
  have hhi_E : hi ∈ expandingSetW20 c' := (Finset.mem_filter.mp hhi_mem).1
  have hlo_le_hi : lo.1 ≤ hi.1 := hlo_min hi hhi_mem
  -- Check whether ALL `u ∈ [lo.1, hi.1]` lie in `E`:
  set Gaps := (Finset.univ : Finset (Fin m)).filter (fun j => lo.1 ≤ j.1 ∧ j.1 ≤ hi.1 ∧ j ∉ expandingSetW20 c')
  by_cases hG_ne : Gaps.Nonempty
  · -- Case 2: Take the FIRST contracting block `x` strictly between `lo` and `hi`!
    obtain ⟨x, hx_mem, hx_min⟩ := Finset.exists_min_image Gaps (fun j : Fin m => j.1) hG_ne
    have hx_lo : lo.1 ≤ x.1 := (Finset.mem_filter.mp hx_mem).2.1
    have hx_hi : x.1 ≤ hi.1 := (Finset.mem_filter.mp hx_mem).2.2.1
    have hx_notE : x ∉ expandingSetW20 c' := (Finset.mem_filter.mp hx_mem).2.2.2
    have hlo_lt_x : lo.1 < x.1 := by
      by_contra hle; have heq : x = lo := Fin.ext (by omega); exact hx_notE (by rw [heq]; exact hlo_E)
    have hx_lt_hi : x.1 < hi.1 := by
      by_contra hge; have heq : x = hi := Fin.ext (by omega); exact hx_notE (by rw [heq]; exact hhi_E)
    -- `x - 1 ∈ E` by minimality of `x` in `Gaps`!
    set xm1 : Fin m := ⟨x.1 - 1, by have := x.2; omega⟩
    have hxm1_E : xm1 ∈ expandingSetW20 c' := by
      by_contra hnot
      have hmemG : xm1 ∈ Gaps := by
        simp only [Gaps, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by dsimp only [xm1]; omega, by dsimp only [xm1]; omega, hnot⟩
      have := hx_min xm1 hmemG; dsimp only [xm1] at this; omega
    have hxm1_succ : (⟨(xm1.1 + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = x := by
      apply Fin.ext; dsimp only [xm1]; rw [show x.1 - 1 + 1 = x.1 by omega, Nat.mod_eq_of_lt x.2]
    have hgap_x : ∀ t : ℕ, t < C →
        (⟨(x.1 + t) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∉ expandingSetW20 c' := by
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
      have hjE : j ∈ expandingSetW20 c' := (Finset.mem_filter.mp hjS).1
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
`∀ t ≤ m, |{j ∈ E(c') : j < t}| ≤ rcBoundW20 R C t`! -/
private lemma rc_prefix_le_rcBound_w20 {m R C : ℕ} (c' : W20GeneralMCircuitPos m)
    (hrc : IsRCExpandingRunBoundedW20 c' R C) :
    ∀ t : ℕ, t ≤ m → ((expandingSetW20 c').filter (fun j : Fin m => j.1 < t)).card ≤ rcBoundW20 R C t := by
  have hR : 1 ≤ R := hrc.1
  have hC : 1 ≤ C := hrc.2.1
  have hRC_pos : 0 < R + C := by omega
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      intro htm
      by_cases hlt : t < R + C
      · have hbound_eq : rcBoundW20 R C t = min R t := by
          unfold rcBoundW20; rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, mul_zero, zero_add]
        rw [hbound_eq]
        refine le_min ?_ ?_
        · have hwin := rc_window_card_le_R_w20 c' hrc (Nat.zero_le t) htm (by omega)
          have hset : (expandingSetW20 c').filter (fun j : Fin m => j.1 < t) =
              (expandingSetW20 c').filter (fun j : Fin m => 0 ≤ j.1 ∧ j.1 < t) := by
            ext j; simp
          rwa [hset]
        · have hcard : ((expandingSetW20 c').filter (fun j : Fin m => j.1 < t)).card ≤ (Finset.range t).card :=
            Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
              (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
              (fun i _ j _ hij => Fin.ext hij)
          rwa [Finset.card_range] at hcard
      · have hge : R + C ≤ t := by omega
        set t' := t - (R + C)
        have ht_eq : t = t' + (R + C) := by omega
        have hih := ih t' (by omega) (by omega)
        have hwin := rc_window_card_le_R_w20 c' hrc (by omega : t' ≤ t) htm (by omega)
        have hdisj : Disjoint ((expandingSetW20 c').filter (fun j : Fin m => j.1 < t'))
            ((expandingSetW20 c').filter (fun j : Fin m => t' ≤ j.1 ∧ j.1 < t)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
        have hunion : (expandingSetW20 c').filter (fun j : Fin m => j.1 < t) =
            (expandingSetW20 c').filter (fun j : Fin m => j.1 < t') ∪
              (expandingSetW20 c').filter (fun j : Fin m => t' ≤ j.1 ∧ j.1 < t) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_union]; constructor
          · intro ⟨h1, h2⟩; by_cases hlt' : j.1 < t'
            · left; exact ⟨h1, hlt'⟩
            · right; exact ⟨h1, by omega, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, _, h2⟩)
            · exact ⟨h1, by omega⟩
            · exact ⟨h1, h2⟩
        have hrc_step : rcBoundW20 R C t = rcBoundW20 R C t' + R := by
          unfold rcBoundW20
          rw [ht_eq, Nat.add_div_right t' hRC_pos, Nat.add_mod_right]; ring
        rw [hunion, Finset.card_union_of_disjoint hdisj, hrc_step]
        omega

private lemma q_spaced_sum_identity_w20 (x : ℝ) {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    (∑ u ∈ Finset.range (q * k), if u % q = 0 then x ^ (u / q) else x ^ (u / q + 1)) =
      qSpacedWeightW20 x q k := by
  induction k with
  | zero => simp [qSpacedWeightW20, geomSumW20]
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
      rw [hblock]; unfold qSpacedWeightW20; rw [geomSumW20_succ]; ring


/-- **12-LINE EXACT PROPAGATED `-d_j`-BONUS INDUCTION**:
Under Raney suffix optimality (`∀ s ≤ m, P(c, m) ≤ P(c, s)`) and expanding drop floor
`∀ j ∈ E(c), δ ≤ (c.d j : ℝ)` (`δ = 1` unconditionally via `c.hd_pos`!),
every expanding prefix satisfies
`∑_{j ∈ E_u} a_j ≤ geomSum(x, |E_u|) * L - δ * geomBonus(x, |E_u|)`! -/
private lemma expanding_prefix_sum_le_propagated_bonus_w20 {m : ℕ} {δ : ℝ}
    (c : W20GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW20 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW20 c m ≤ prefixRatioW20 c s)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW20 c → δ ≤ (c.d j : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∀ u : ℕ, u ≤ m →
      ∑ j ∈ (expandingSetW20 c).filter (fun j : Fin m => j.1 < u), (c.a j : ℝ) ≤
        geomSumW20 x ((expandingSetW20 c).filter (fun j : Fin m => j.1 < u)).card * L -
          δ * geomBonusW20 x ((expandingSetW20 c).filter (fun j : Fin m => j.1 < u)).card := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  intro u; induction u with
  | zero => intro _; simp [geomSumW20, geomBonusW20]
  | succ u ih =>
      intro hu
      have hlt : u < m := by omega
      have ih' := ih (by omega)
      set E_u := (expandingSetW20 c).filter (fun j : Fin m => j.1 < u)
      set E_u1 := (expandingSetW20 c).filter (fun j : Fin m => j.1 < u + 1)
      by_cases hmem : (⟨u, hlt⟩ : Fin m) ∈ expandingSetW20 c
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
        have hmb := universal_master_block_log_bound_with_drop_w20 c hnt hsuf ⟨u, hlt⟩; dsimp only at hmb
        change (c.a ⟨u, hlt⟩ : ℝ) < L + (x - 1) * (∑ j ∈ E_u, (c.a j : ℝ)) - ∑ j ∈ E_u, (c.d j : ℝ) at hmb
        have hD_ge : δ * (E_u.card : ℝ) ≤ ∑ j ∈ E_u, (c.d j : ℝ) := by
          calc δ * (E_u.card : ℝ) = ∑ _j ∈ E_u, δ := by simp [mul_comm]
            _ ≤ ∑ j ∈ E_u, (c.d j : ℝ) :=
              Finset.sum_le_sum (fun j hj => hδ j (Finset.mem_filter.mp hj).1)
        have hmul := mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ x - 1)
        have hgs := geomSumW20_mul_sub_one x E_u.card
        have hgb := geomBonusW20_mul_sub_one x E_u.card
        have ha_lt : (c.a ⟨u, hlt⟩ : ℝ) < x ^ E_u.card * L - δ * geomSumW20 x E_u.card := by
          have h1 : (x - 1) * (geomSumW20 x E_u.card * L - δ * geomBonusW20 x E_u.card) =
              x ^ E_u.card * L - L - δ * geomSumW20 x E_u.card + δ * (E_u.card : ℝ) := by
            calc (x - 1) * (geomSumW20 x E_u.card * L - δ * geomBonusW20 x E_u.card)
                = ((x - 1) * geomSumW20 x E_u.card) * L - δ * ((x - 1) * geomBonusW20 x E_u.card) := by ring
              _ = (x ^ E_u.card - 1) * L - δ * (geomSumW20 x E_u.card - (E_u.card : ℝ)) := by rw [hgs, hgb]
              _ = x ^ E_u.card * L - L - δ * geomSumW20 x E_u.card + δ * (E_u.card : ℝ) := by ring
          linarith
        rw [hset, Finset.sum_insert hnotmem, Finset.card_insert_of_notMem hnotmem,
            geomSumW20_succ, geomBonusW20_succ]
        linarith
      · have hset : E_u1 = E_u := by
          ext j; simp only [E_u1, E_u, Finset.mem_filter]; constructor
          · intro ⟨h1, h2⟩; by_cases hju : j.1 = u
            · exfalso; have hjeq : (⟨u, hlt⟩ : Fin m) = j := Fin.ext hju.symm
              exact hmem (by rw [hjeq]; exact h1)
            · exact ⟨h1, by omega⟩
          · intro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        rw [hset]; exact ih'

/-- Pointwise exact `-d_j`-bonus block ceiling:
`∀ k : Fin m, (c'.a k : ℝ) < x ^ e(k) * L - δ * geomSum(x, e(k))`! -/
private lemma block_lt_x_pow_e_sub_bonus_w20 {m : ℕ} {δ : ℝ} (c' : W20GeneralMCircuitPos m)
    (hnt' : IsNontrivialMCircuitW20 c')
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW20 c' m ≤ prefixRatioW20 c' s)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW20 c' → δ ≤ (c'.d j : ℝ))
    (k : Fin m) :
    let K := ∑ j : Fin m, c'.a j
    let S := ∑ j : Fin m, (c'.a j + c'.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    (c'.a k : ℝ) < x ^ (expandingPrefixCountW20 c' k) * L - δ * geomSumW20 x (expandingPrefixCountW20 c' k) := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hmb := universal_master_block_log_bound_with_drop_w20 c' hnt' hsuf k
  have hpre := expanding_prefix_sum_le_propagated_bonus_w20 c' hnt' hsuf hδ k.1 (le_of_lt k.2)
  dsimp only at hmb hpre
  set E_k := (expandingSetW20 c').filter (fun j : Fin m => j.1 < k.1)
  change (c'.a k : ℝ) < L + (x - 1) * (∑ j ∈ E_k, (c'.a j : ℝ)) - ∑ j ∈ E_k, (c'.d j : ℝ) at hmb
  change ∑ j ∈ E_k, (c'.a j : ℝ) ≤ geomSumW20 x E_k.card * L - δ * geomBonusW20 x E_k.card at hpre
  have hD_ge : δ * (E_k.card : ℝ) ≤ ∑ j ∈ E_k, (c'.d j : ℝ) := by
    calc δ * (E_k.card : ℝ) = ∑ _j ∈ E_k, δ := by simp [mul_comm]
      _ ≤ ∑ j ∈ E_k, (c'.d j : ℝ) :=
        Finset.sum_le_sum (fun j hj => hδ j (Finset.mem_filter.mp hj).1)
  have hmul := mul_le_mul_of_nonneg_left hpre (by linarith : (0 : ℝ) ≤ x - 1)
  have hgs := geomSumW20_mul_sub_one x E_k.card
  have hgb := geomBonusW20_mul_sub_one x E_k.card
  have h1 : (x - 1) * (geomSumW20 x E_k.card * L - δ * geomBonusW20 x E_k.card) =
      x ^ E_k.card * L - L - δ * geomSumW20 x E_k.card + δ * (E_k.card : ℝ) := by
    calc (x - 1) * (geomSumW20 x E_k.card * L - δ * geomBonusW20 x E_k.card)
        = ((x - 1) * geomSumW20 x E_k.card) * L - δ * ((x - 1) * geomBonusW20 x E_k.card) := by ring
      _ = (x ^ E_k.card - 1) * L - δ * (geomSumW20 x E_k.card - (E_k.card : ℝ)) := by rw [hgs, hgb]
      _ = x ^ E_k.card * L - L - δ * geomSumW20 x E_k.card + δ * (E_k.card : ℝ) := by ring
  change (c'.a k : ℝ) < x ^ E_k.card * L - δ * geomSumW20 x E_k.card
  linarith

private lemma rotateMCircuitW20_expanding_drop_ge {m : ℕ} {δ : ℝ} (c : W20GeneralMCircuitPos m)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW20 c → δ ≤ (c.d j : ℝ)) (r : ℕ) :
    ∀ j : Fin m, j ∈ expandingSetW20 (rotateMCircuitW20 c r) → δ ≤ ((rotateMCircuitW20 c r).d j : ℝ) := by
  intro j hj
  have hm0 : 0 < m := by have := c.hm; omega
  have hmem : (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW20 c := by
    simp only [expandingSetW20, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  exact hδ _ hmem

/-- Pointwise `q`-spaced expanding-prefix ceiling on the Raney-boundary rotation `c'`. -/
private lemma q_spaced_prefix_le_w20 {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (c : W20GeneralMCircuitPos (q * k)) (hqs : IsQSpacedExpandingW20 c)
    {r_rot : Fin (q * k)}
    (hstart : (expandingSetW20 c).Nonempty →
      ⟨0, Nat.mul_pos (by omega) (by omega)⟩ ∈ expandingSetW20 (rotateMCircuitW20 c r_rot.1)) :
    let c' := rotateMCircuitW20 c r_rot.1
    ∀ u : Fin (q * k), expandingPrefixCountW20 c' u ≤ if u.1 % q = 0 then u.1 / q else u.1 / q + 1 := by
  intro c' u
  let m := q * k
  have hm0 : 0 < m := Nat.mul_pos (by omega) (by omega)
  by_cases hne : (expandingSetW20 c).Nonempty
  · have h0mem : ⟨0, hm0⟩ ∈ expandingSetW20 c' := hstart hne
    obtain ⟨r0, hr0lt, hqs_all⟩ := hqs
    have hc_exp_mod : ∀ j : Fin (q * k), j ∈ expandingSetW20 c → j.1 % q = r0 := by
      intro j hj; by_contra hne_mod
      have hcontr := hqs_all j hne_mod
      simp only [expandingSetW20, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
    have hrrot_mod : r_rot.1 % q = r0 := by
      have hmem_c : r_rot ∈ expandingSetW20 c := by
        simp only [expandingSetW20, Finset.mem_filter, Finset.mem_univ, true_and] at h0mem ⊢
        dsimp only [c', rotateMCircuitW20] at h0mem
        have hidx : (⟨(0 + r_rot.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = r_rot :=
          Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt r_rot.2)
        rwa [hidx] at h0mem
      exact hc_exp_mod r_rot hmem_c
    have hc'_exp_mod : ∀ j : Fin (q * k), j ∈ expandingSetW20 c' → j.1 % q = 0 := by
      intro j hj
      have hmem_c : (⟨(j.1 + r_rot.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW20 c := by
        simp only [expandingSetW20, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
      have hmod := hc_exp_mod _ hmem_c; dsimp only at hmod
      have hdiv_qm : q ∣ m := dvd_mul_right q k
      rw [Nat.mod_mod_of_dvd _ hdiv_qm, Nat.add_mod, hrrot_mod] at hmod
      have hjq : j.1 % q < q := Nat.mod_lt j.1 (by omega)
      by_cases hsum : j.1 % q + r0 < q
      · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
      · have hsublt : j.1 % q + r0 - q < q := by omega
        rw [show j.1 % q + r0 = (j.1 % q + r0 - q) + q by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hsublt] at hmod; omega
    unfold expandingPrefixCountW20
    set S_u := (expandingSetW20 c').filter (fun j : Fin (q * k) => j.1 < u.1)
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
  · have hcard0 : (expandingSetW20 c').card = 0 := by
      change expandingCountW20 c' = 0
      rw [rotateMCircuitW20_expandingCount]
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    have hemp' : expandingSetW20 c' = ∅ := Finset.card_eq_zero.mp hcard0
    have : expandingPrefixCountW20 c' u = 0 := by unfold expandingPrefixCountW20; rw [hemp']; simp
    rw [this]; exact Nat.zero_le _

/-- Pointwise `(R, C)` expanding-prefix ceiling on the Raney-boundary rotation `c'`. -/
private lemma rc_prefix_min_le_w20 {m R C : ℕ}
    (c : W20GeneralMCircuitPos m) (hrc : IsRCExpandingRunBoundedW20 c R C)
    {r0 : Fin m}
    (hlast_notE : ⟨m - 1, by have := c.hm; omega⟩ ∉ expandingSetW20 (rotateMCircuitW20 c r0.1))
    (hstart : (expandingSetW20 c).Nonempty →
      ⟨0, by have := c.hm; omega⟩ ∈ expandingSetW20 (rotateMCircuitW20 c r0.1)) :
    let c' := rotateMCircuitW20 c r0.1
    ∀ t : Fin m, expandingPrefixCountW20 c' t ≤ min (rcBoundW20 R C t.1) (rcBoundW20 R C (m - C)) := by
  intro c' t
  have hm0 : 0 < m := by have := c.hm; omega
  have hrc' := rotateMCircuitW20_rcBounded hrc r0.1
  by_cases hne : (expandingSetW20 c).Nonempty
  · have h0E : ⟨0, hm0⟩ ∈ expandingSetW20 c' := hstart hne
    have hne' : (expandingSetW20 c').Nonempty := ⟨⟨0, hm0⟩, h0E⟩
    obtain ⟨jmax, hjmax_E, hjmax_max⟩ := Finset.exists_max_image (expandingSetW20 c') (fun j : Fin m => j.1) hne'
    have hjmax_lt : jmax.1 < m - 1 := by
      have := jmax.2
      by_contra hge
      have heq : jmax = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      exact hlast_notE (by rw [← heq]; exact hjmax_E)
    have hjmax_succ_notE : (⟨(jmax.1 + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∉ expandingSetW20 c' := by
      intro hmem
      have hlt1 : jmax.1 + 1 < m := by omega
      have hle := hjmax_max ⟨(jmax.1 + 1) % m, Nat.mod_lt _ hm0⟩ hmem
      dsimp only at hle; rw [Nat.mod_eq_of_lt hlt1] at hle; omega
    have hgap' := hrc'.2.2.2 jmax hjmax_E hjmax_succ_notE
    have hjmax_C : jmax.1 + C < m := by
      by_contra hge; push Not at hge
      have htlt : m - 1 - jmax.1 < C := by omega
      have hnot0 := hgap' (m - 1 - jmax.1) htlt
      have hidx : (⟨(jmax.1 + 1 + (m - 1 - jmax.1)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨0, hm0⟩ := by
        apply Fin.ext; dsimp only; rw [show jmax.1 + 1 + (m - 1 - jmax.1) = m by omega, Nat.mod_self]
      exact hnot0 (by rw [hidx]; exact h0E)
    have hsub_tail : (expandingSetW20 c').filter (fun j : Fin m => j.1 < t.1) ⊆
        (expandingSetW20 c').filter (fun j : Fin m => j.1 < m - C) := by
      intro j hj
      have hjE := (Finset.mem_filter.mp hj).1
      have hjle := hjmax_max j hjE
      exact Finset.mem_filter.mpr ⟨hjE, by omega⟩
    refine le_min ?_ ?_
    · exact rc_prefix_le_rcBound_w20 c' hrc' t.1 (le_of_lt t.2)
    · exact le_trans (Finset.card_le_card hsub_tail) (rc_prefix_le_rcBound_w20 c' hrc' (m - C) (Nat.sub_le m C))
  · have hcard0 : (expandingSetW20 c').card = 0 := by
      change expandingCountW20 c' = 0
      rw [rotateMCircuitW20_expandingCount]
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    have hemp' : expandingSetW20 c' = ∅ := Finset.card_eq_zero.mp hcard0
    have : expandingPrefixCountW20 c' t = 0 := by unfold expandingPrefixCountW20; rw [hemp']; simp
    rw [this]; exact Nat.zero_le _

end CoreStructuresAndRFiveBernoulli


/-! ### §1. Universal Exact Propagated `-d_j`-Bonus Theorem & Fractional-Resonance `r`-Kill Law (`[KG2A]` + `[KH2A]`++!) -/

section UniversalPropagatedDropBonus

/-- **THEOREM 1 (`[KG2A]` + `[KH2A]`++ UNIVERSAL EXACT PROPAGATED `-d_j`-BONUS THEOREM FOR EVERY `m`-CIRCUIT!)**:
For **EVERY `m ≥ 1`**, **EVERY** nontrivial positive `3x + 1` `m`-circuit `c`, and **EVERY**
real `δ ≥ 0` with `∀ j ∈ expandingSetW20 c, δ ≤ (c.d j : ℝ)` (in particular **`δ = 1`
UNCONDITIONALLY** for every `m`-circuit via `c.hd_pos`!):
there exists a Raney-boundary rotation `r0 : Fin m` (`c' := rotateMCircuitW20 c r0.1`,
`m - 1 ∉ E(c')`, and `0 ∈ E(c')` whenever `E(c) ≠ ∅`) such that:
1. **Pointwise Exact `-d_j`-Bonus Block Ceiling**:
   `∀ k : Fin m, (c'.a k : ℝ) < x ^ e(k) * L - δ * geomSumW20 x (e k)`;
2. **Global Exact Propagated `-d_j`-Bonus Ceiling**:
   `(K : ℝ) < W(E) * L - δ * ((W(E) - m) / (x - 1))` where `W(E) = ∑ k : Fin m, x ^ e(k)`;
3. **Universal Upper-Envelope Transfer (NO FORCED-`E` ASSUMPTION NEEDED!)**:
   For **ANY** upper weight `W* ≥ W(E)` satisfying `δ * W* ≤ (x - 1) * K` (which holds
   AUTOMATICALLY for `δ = 1` whenever `m ≥ 4`, OR whenever `W* ≤ 5 * (x - 1) * g`!),
   **`(K : ℝ) < W* * L - δ * ((W* - m) / (x - 1))`**! -/
theorem universal_exact_propagated_drop_bonus_all_m_circuits {m : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (c : W20GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW20 c)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW20 c → δ ≤ (c.d j : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∃ r0 : Fin m,
      let c' := rotateMCircuitW20 c r0.1
      let W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW20 c' k)
      (⟨m - 1, by have := c.hm; omega⟩ ∉ expandingSetW20 c') ∧
      ((expandingSetW20 c).Nonempty → ⟨0, by have := c.hm; omega⟩ ∈ expandingSetW20 c') ∧
      (∀ k : Fin m, (c'.a k : ℝ) < x ^ (expandingPrefixCountW20 c' k) * L - δ * geomSumW20 x (expandingPrefixCountW20 c' k)) ∧
      ((K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1))) ∧
      (∀ W_star : ℝ, W_E ≤ W_star → δ * W_star ≤ (x - 1) * (K : ℝ) →
        (K : ℝ) < W_star * L - δ * ((W_star - (m : ℝ)) / (x - 1))) := by
  intro K S x L
  have hm1 := c.hm
  have hm0 : 0 < m := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_lo := log3_div_log2_sharp_bounds_w20.1
  have hx_gt1 : 1 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  have hxm1_ne : x - 1 ≠ 0 := ne_of_gt hxm1_pos
  have h3lt := (w20_nontrivial_r_ge_five_and_bernoulli c hnt).1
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
  obtain ⟨r0, hsuf, hlast_notE, hstart⟩ := exists_raney_boundary_suffix_le_one_w20 c hnt
  refine ⟨r0, hlast_notE, hstart, ?_⟩
  set c' := rotateMCircuitW20 c r0.1
  set W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW20 c' k)
  have hnt' := rotateMCircuitW20_nontrivial c hnt r0.1
  have hsums := rotateMCircuitW20_sums c r0.1
  have hδ' := rotateMCircuitW20_expanding_drop_ge c hδ r0.1
  have hpt : ∀ k : Fin m,
      (c'.a k : ℝ) < x ^ (expandingPrefixCountW20 c' k) * L - δ * geomSumW20 x (expandingPrefixCountW20 c' k) := by
    intro k
    have hb := block_lt_x_pow_e_sub_bonus_w20 c' hnt' hsuf hδ' k
    dsimp only at hb; rw [hsums.1, hsums.2.2] at hb; exact hb
  have hbon_sum : (∑ k : Fin m, geomSumW20 x (expandingPrefixCountW20 c' k)) = (W_E - (m : ℝ)) / (x - 1) := by
    rw [eq_div_iff hxm1_ne, mul_comm, Finset.mul_sum]
    calc ∑ k : Fin m, (x - 1) * geomSumW20 x (expandingPrefixCountW20 c' k)
        = ∑ k : Fin m, (x ^ (expandingPrefixCountW20 c' k) - 1) :=
          Finset.sum_congr rfl (fun k _ => geomSumW20_mul_sub_one x _)
      _ = (∑ k : Fin m, x ^ (expandingPrefixCountW20 c' k)) - ∑ _k : Fin m, (1 : ℝ) :=
          Finset.sum_sub_distrib _ _
      _ = W_E - (m : ℝ) := by simp [W_E]
  have hglob : (K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1)) := by
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hpt k)
    rw [← Nat.cast_sum, hsums.1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hbon_sum] at hsum
    exact hsum
  have hWE_pos : 0 < W_E := by
    have h1 : (m : ℝ) ≤ W_E := by
      calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
        _ ≤ ∑ k : Fin m, x ^ (expandingPrefixCountW20 c' k) :=
          Finset.sum_le_sum (fun k _ => one_le_pow₀ (le_of_lt hx_gt1))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    linarith
  have hWE_ge_m : (m : ℝ) ≤ W_E := by
    calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
      _ ≤ ∑ k : Fin m, x ^ (expandingPrefixCountW20 c' k) :=
        Finset.sum_le_sum (fun k _ => one_le_pow₀ (le_of_lt hx_gt1))
  refine ⟨hpt, hglob, ?_⟩
  intro W_star hWE_le hδW_le
  have hWstar_pos : 0 < W_star := lt_of_lt_of_le hWE_pos hWE_le
  -- First show `K < W_star * L`, hence `δ / (x - 1) < L`!
  have hbon_nn : 0 ≤ δ * ((W_E - (m : ℝ)) / (x - 1)) :=
    mul_nonneg hδ_nn (div_nonneg (by linarith) (le_of_lt hxm1_pos))
  have hK_lt_WstarL : (K : ℝ) < W_star * L := by
    calc (K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1)) := hglob
      _ ≤ W_E * L := by linarith
      _ ≤ W_star * L := mul_le_mul_of_nonneg_right hWE_le (le_of_lt hL_pos)
  have hL_ge : δ / (x - 1) ≤ L := by
    have h1 : W_star * (δ / (x - 1)) ≤ (K : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hxm1_pos]; nlinarith only [hδW_le]
    have h2 : W_star * (δ / (x - 1)) < W_star * L := lt_of_le_of_lt h1 hK_lt_WstarL
    exact le_of_lt (lt_of_mul_lt_mul_left h2 (le_of_lt hWstar_pos))
  have hrew : ∀ W : ℝ, W * L - δ * ((W - (m : ℝ)) / (x - 1)) =
      W * (L - δ / (x - 1)) + δ * ((m : ℝ) / (x - 1)) := by
    intro W; field_simp; ring
  rw [hrew W_E] at hglob
  rw [hrew W_star]
  have hmono : W_E * (L - δ / (x - 1)) ≤ W_star * (L - δ / (x - 1)) :=
    mul_le_mul_of_nonneg_right hWE_le (by linarith)
  linarith

/-- Negative-log Bernoulli ceiling `L < r * x - p / q` whenever `((m / g + m / 3 ^ r) ^ q) * 2 ^ p < 1`. -/
private lemma neg_log_bernoulli_bound_w20 {m g p q K S : ℕ}
    (hm : 1 ≤ m) (h3lt : 3 ^ K < 2 ^ S) (hgK : g ∣ K) (hK1 : 1 ≤ K) (hq : 1 ≤ q)
    (hbern : g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K))
    (hfrac : (((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ (K / g)) ^ q) * (2 : ℝ) ^ p < 1) :
    Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2 <
      ((K / g : ℕ) : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ) / (q : ℝ) := by
  set r := K / g
  have hK_eq : g * r = K := Nat.mul_div_cancel' hgK
  have hg1 : 1 ≤ g := by
    by_contra h; push Not at h; have : g = 0 := by omega
    rw [this, zero_mul] at hK_eq; omega
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
    have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
    linarith
  have hinv_le : 1 / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤ ((3 : ℝ) ^ r + (g : ℝ)) / (g : ℝ) := by
    have hbern_r : (g : ℝ) * (2 : ℝ) ^ S ≤ ((3 : ℝ) ^ r + (g : ℝ)) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by
      have hsub : ((2 ^ S - 3 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
        rw [Nat.cast_sub (le_of_lt h3lt)]; push_cast; rfl
      have hb : ((g * 2 ^ S : ℕ) : ℝ) ≤ (((3 ^ r + g) * (2 ^ S - 3 ^ K) : ℕ) : ℝ) := by exact_mod_cast hbern
      push_cast at hb; rw [hsub] at hb; exact hb
    have h1 : (g : ℝ) ≤ ((3 : ℝ) ^ r + (g : ℝ)) * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by
      have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
      have := div_le_div_of_nonneg_right hbern_r (le_of_lt h2S_pos)
      have hL : ((g : ℝ) * (2 : ℝ) ^ S) / (2 : ℝ) ^ S = (g : ℝ) := by field_simp
      have hR : (((3 : ℝ) ^ r + (g : ℝ)) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K)) / (2 : ℝ) ^ S =
          ((3 : ℝ) ^ r + (g : ℝ)) * (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by field_simp
      rwa [hL, hR] at this
    rw [div_le_div_iff₀ hden_pos hg_pos]; linarith
  have harg_le : (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤
      (3 : ℝ) ^ r * ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) := by
    have hmul := mul_le_mul_of_nonneg_left hinv_le (le_of_lt hm_pos)
    have hL : (m : ℝ) * (1 / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) = (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by ring
    have hR : (m : ℝ) * (((3 : ℝ) ^ r + (g : ℝ)) / (g : ℝ)) =
        (3 : ℝ) ^ r * ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) := by
      have h3r_ne : (3 : ℝ) ^ r ≠ 0 := by positivity
      have hg_ne : (g : ℝ) ≠ 0 := ne_of_gt hg_pos
      field_simp
    rwa [hL, hR] at hmul
  set α : ℝ := (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hlog_α : Real.log α / Real.log 2 < -((p : ℝ) / (q : ℝ)) := by
    have hlog := Real.log_lt_log (by positivity) hfrac
    rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    have hdiv := div_lt_div_of_pos_right hlog (mul_pos hq_pos hlog2_pos)
    have h0 : (0 : ℝ) / ((q : ℝ) * Real.log 2) = 0 := zero_div _
    rw [h0] at hdiv
    have hLHS : ((q : ℝ) * Real.log α + (p : ℝ) * Real.log 2) / ((q : ℝ) * Real.log 2) =
        Real.log α / Real.log 2 + (p : ℝ) / (q : ℝ) := by
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
      have hl_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
      field_simp
    rw [hLHS] at hdiv; linarith
  have hlog_arg : Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) ≤
      (r : ℝ) * Real.log 3 + Real.log α := by
    have h1 := Real.log_le_log (div_pos hm_pos hden_pos) harg_le
    rw [Real.log_mul (by positivity) (ne_of_gt hα_pos), Real.log_pow] at h1
    exact h1
  have hdiv2 := div_le_div_of_nonneg_right hlog_arg (le_of_lt hlog2_pos)
  have hsplit : ((r : ℝ) * Real.log 3 + Real.log α) / Real.log 2 =
      (r : ℝ) * (Real.log 3 / Real.log 2) + Real.log α / Real.log 2 := by ring
  rw [hsplit] at hdiv2; linarith

/-- **THEOREM 2 (`[KG2A]` + `[KH2A]` UNIVERSAL PROPAGATED-BONUS FRACTIONAL-RESONANCE `r`-KILL LAW)**:
For **EVERY `m ≥ 1`**, **EVERY** nontrivial positive `3x + 1` `m`-circuit `c`, **EVERY**
common divisor `g ∣ gcd(S, K)`, **EVERY** `W > 0`, `E_bon : ℝ`, `δ ≥ 0` with
`(K : ℝ) < W * L - δ * E_bon`, and **EVERY** `p, q ≥ 1` with `(((m : ℝ) / g + m / 3 ^ (K / g)) ^ q) * 2 ^ p < 1`:
**`W * ((p : ℝ) / q) + δ * E_bon < (x * W - (g : ℝ)) * ((K / g : ℕ) : ℝ)`**! -/
theorem universal_propagated_bonus_fractional_resonance_r_kill {m g p q : ℕ} {W E_bon δ : ℝ}
    (c : W20GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW20 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq : 1 ≤ q) (hW_pos : 0 < W)
    (hK_lt : ((∑ j : Fin m, c.a j : ℕ) : ℝ) <
      W * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ (∑ j : Fin m, c.a j) /
        (2 : ℝ) ^ (∑ j : Fin m, (c.a j + c.d j)))) / Real.log 2) - δ * E_bon)
    (hfrac : (((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ ((∑ j : Fin m, c.a j) / g)) ^ q) * (2 : ℝ) ^ p < 1) :
    let K := ∑ j : Fin m, c.a j
    let x : ℝ := Real.log 3 / Real.log 2
    W * ((p : ℝ) / (q : ℝ)) + δ * E_bon < (x * W - (g : ℝ)) * ((K / g : ℕ) : ℝ) := by
  intro K x
  have hm1 := c.hm
  have hm0 : 0 < m := by omega
  have hK1 : 1 ≤ K := le_trans (c.ha_pos ⟨0, hm0⟩)
    (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  obtain ⟨h3lt, hdiv⟩ := w20_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨_, hbern⟩ := hdiv hgS hgK
  have hL_lt := neg_log_bernoulli_bound_w20 hm1 h3lt hgK hK1 hq hbern hfrac
  have hK_eq : (K : ℝ) = (g : ℝ) * ((K / g : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hgK).symm
  have hmul : W * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ (∑ j : Fin m, (c.a j + c.d j)))) / Real.log 2) <
      W * (((K / g : ℕ) : ℝ) * x - (p : ℝ) / (q : ℝ)) :=
    mul_lt_mul_of_pos_left hL_lt hW_pos
  have hcomb : (g : ℝ) * ((K / g : ℕ) : ℝ) < W * (((K / g : ℕ) : ℝ) * x - (p : ℝ) / (q : ℝ)) - δ * E_bon := by
    rw [← hK_eq]; linarith
  linarith

/-- Reusable two-branch pure-`ℕ` propagated-bonus `r`-kill certificate engine:
Branch 1 (`5 ≤ r ≤ 10`, `q₁ = 1`, `3^r ≥ 243`) + Branch 2 (`11 ≤ r ≤ Rmax`, `q₂ ≥ 1`, `3^r ≥ 177147`) ⇒ `Rmax + 1 ≤ K / g`! -/
private lemma two_branch_propagated_bonus_r_kill_helper_w20
    {m g p1 p2 q2 Rmax : ℕ} {W Wlo Whi E_bon Elo δ xhi : ℝ}
    (c : W20GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW20 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq2 : 1 ≤ q2) (hδ_nn : 0 ≤ δ) (hWlo_pos : 0 < Wlo) (hW_lo : Wlo ≤ W) (hW_hi : W ≤ Whi)
    (hElo_nn : 0 ≤ Elo) (hE_lo : Elo ≤ E_bon)
    (hx_hi : Real.log 3 / Real.log 2 < xhi)
    (hK_lt : ((∑ j : Fin m, c.a j : ℕ) : ℝ) <
      W * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ (∑ j : Fin m, c.a j) /
        (2 : ℝ) ^ (∑ j : Fin m, (c.a j + c.d j)))) / Real.log 2) - δ * E_bon)
    (ha1 : ((m : ℝ) / (g : ℝ) + (m : ℝ) / 243) * (2 : ℝ) ^ p1 < 1)
    (hb1 : (xhi * Whi - (g : ℝ)) * 10 ≤ Wlo * (p1 : ℝ) + δ * Elo)
    (ha2 : (((m : ℝ) / (g : ℝ) + (m : ℝ) / 177147) ^ q2) * (2 : ℝ) ^ p2 < 1)
    (hb2 : (xhi * Whi - (g : ℝ)) * (Rmax : ℝ) ≤ Wlo * ((p2 : ℝ) / (q2 : ℝ)) + δ * Elo) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set K := ∑ j : Fin m, c.a j
  set r := K / g
  have hm1 := c.hm
  obtain ⟨_, hdiv⟩ := w20_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hxW_lt : (Real.log 3 / Real.log 2) * W ≤ xhi * Whi :=
    mul_le_mul (le_of_lt hx_hi) hW_hi (le_of_lt hW_pos) (by linarith [log3_div_log2_sharp_bounds_w20.1])
  have hδE_le : δ * Elo ≤ δ * E_bon := mul_le_mul_of_nonneg_left hE_lo hδ_nn
  have hδElo_nn : 0 ≤ δ * Elo := mul_nonneg hδ_nn hElo_nn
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
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill c hnt hgS hgK (by decide) hW_pos hK_lt hfp
    dsimp only at hkill; rw [Nat.cast_one, div_one] at hkill
    have hr10_r : (r : ℝ) ≤ 10 := by exact_mod_cast hr10
    have h1 : Wlo * (p1 : ℝ) ≤ W * (p1 : ℝ) := mul_le_mul_of_nonneg_right hW_lo (Nat.cast_nonneg p1)
    have h2 : ((Real.log 3 / Real.log 2) * W - (g : ℝ)) * (r : ℝ) ≤ (xhi * Whi - (g : ℝ)) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hr_nn
    have h3 : 0 < (xhi * Whi - (g : ℝ)) * (r : ℝ) := by
      have : 0 ≤ Wlo * (p1 : ℝ) := mul_nonneg (le_of_lt hWlo_pos) (Nat.cast_nonneg p1)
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
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill c hnt hgS hgK hq2 hW_pos hK_lt hfp
    dsimp only at hkill
    have hrR_r : (r : ℝ) ≤ (Rmax : ℝ) := by exact_mod_cast (by omega : r ≤ Rmax)
    have h1 : Wlo * ((p2 : ℝ) / (q2 : ℝ)) ≤ W * ((p2 : ℝ) / (q2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hW_lo (by positivity)
    have h2 : ((Real.log 3 / Real.log 2) * W - (g : ℝ)) * (r : ℝ) ≤ (xhi * Whi - (g : ℝ)) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hr_nn
    have h3 : 0 < (xhi * Whi - (g : ℝ)) * (r : ℝ) := by
      have : 0 ≤ Wlo * ((p2 : ℝ) / (q2 : ℝ)) := mul_nonneg (le_of_lt hWlo_pos) (by positivity)
      linarith
    have hdiff_pos : 0 < xhi * Whi - (g : ℝ) := by nlinarith only [h3, hr_nn]
    have h4 : (xhi * Whi - (g : ℝ)) * (r : ℝ) ≤ (xhi * Whi - (g : ℝ)) * (Rmax : ℝ) :=
      mul_le_mul_of_nonneg_left hrR_r (le_of_lt hdiff_pos)
    linarith

/-- Specialization wrapper for ANY General `m`-circuit with expanding drop floor `δ ≥ 0`. -/
private lemma gen_propagated_r_kill_w20 {m g p1 p2 q2 Rmax : ℕ} {δ : ℝ}
    (c : W20GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW20 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq2 : 1 ≤ q2) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW20 c → δ ≤ (c.d j : ℝ))
    (hwk : δ * geomSumW20 (2593 / 1636 : ℝ) m ≤ 5 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (ha1 : ((m : ℝ) / (g : ℝ) + (m : ℝ) / 243) * (2 : ℝ) ^ p1 < 1)
    (hb1 : ((2593 / 1636 : ℝ) * geomSumW20 (2593 / 1636 : ℝ) m - (g : ℝ)) * 10 ≤
      geomSumW20 (1054 / 665 : ℝ) m * (p1 : ℝ) + δ * geomBonusW20 (1054 / 665 : ℝ) m)
    (ha2 : (((m : ℝ) / (g : ℝ) + (m : ℝ) / 177147) ^ q2) * (2 : ℝ) ^ p2 < 1)
    (hb2 : ((2593 / 1636 : ℝ) * geomSumW20 (2593 / 1636 : ℝ) m - (g : ℝ)) * (Rmax : ℝ) ≤
      geomSumW20 (1054 / 665 : ℝ) m * ((p2 : ℝ) / (q2 : ℝ)) + δ * geomBonusW20 (1054 / 665 : ℝ) m) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  have hx_lo := log3_div_log2_sharp_bounds_w20.2.1
  have hx_hi := log3_div_log2_sharp_bounds_w20.2.2.1
  have hx_gt1 : 1 < x := by linarith
  have hm1 := c.hm
  obtain ⟨_, hdiv⟩ := w20_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  obtain ⟨r0, _, _, _, _, htrans⟩ := universal_exact_propagated_drop_bonus_all_m_circuits hδ_nn c hnt hδ
  set c' := rotateMCircuitW20 c r0.1
  have hWE_le : (∑ k : Fin m, x ^ (expandingPrefixCountW20 c' k)) ≤ geomSumW20 x m := by
    unfold geomSumW20
    rw [← Fin.sum_univ_eq_sum_range (fun i => x ^ i) m]
    refine Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) ?_)
    unfold expandingPrefixCountW20
    have hcard : ((expandingSetW20 c').filter (fun j : Fin m => j.1 < k.1)).card ≤ (Finset.range k.1).card :=
      Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
        (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
        (fun i _ j _ hij => Fin.ext hij)
    rwa [Finset.card_range] at hcard
  have hW_hi : geomSumW20 x m ≤ geomSumW20 (2593 / 1636 : ℝ) m := geomSumW20_mono (by linarith) (le_of_lt hx_hi) m
  have hW_lo : geomSumW20 (1054 / 665 : ℝ) m ≤ geomSumW20 x m := geomSumW20_mono (by norm_num) (le_of_lt hx_lo) m
  have hWlo_pos : 0 < geomSumW20 (1054 / 665 : ℝ) m := by
    have h1 : (m : ℝ) ≤ geomSumW20 (1054 / 665 : ℝ) m := by
      unfold geomSumW20
      calc (m : ℝ) = ∑ _i ∈ Finset.range m, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ Finset.range m, (1054 / 665 : ℝ) ^ i :=
          Finset.sum_le_sum (fun i _ => one_le_pow₀ (by norm_num))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hK_ge_5g : 5 * (g : ℝ) ≤ (K : ℝ) := by
    have hK_eq : g * (K / g) = K := Nat.mul_div_cancel' hgK
    have hnat : 5 * g ≤ K := calc 5 * g ≤ (K / g) * g := Nat.mul_le_mul_right g hr5
      _ = g * (K / g) := mul_comm _ _
      _ = K := hK_eq
    exact_mod_cast hnat
  have hδW_le : δ * geomSumW20 x m ≤ (x - 1) * (K : ℝ) := by
    calc δ * geomSumW20 x m ≤ δ * geomSumW20 (2593 / 1636 : ℝ) m := mul_le_mul_of_nonneg_left hW_hi hδ_nn
      _ ≤ 5 * ((1054 / 665 : ℝ) - 1) * (g : ℝ) := hwk
      _ = ((1054 / 665 : ℝ) - 1) * (5 * (g : ℝ)) := by ring
      _ ≤ (x - 1) * (K : ℝ) :=
        mul_le_mul (by linarith) hK_ge_5g (by positivity) (by linarith)
  have hK_lt := htrans (geomSumW20 x m) hWE_le hδW_le
  rw [← geomBonusW20_eq_div (ne_of_gt hx_gt1) m] at hK_lt
  exact two_branch_propagated_bonus_r_kill_helper_w20 c hnt hgS hgK hq2 hδ_nn hWlo_pos hW_lo hW_hi
    (geomBonusW20_nonneg (by norm_num) m) (geomBonusW20_mono (by norm_num) (le_of_lt hx_lo) m) hx_hi hK_lt ha1 hb1 ha2 hb2

/-- Specialization wrapper for ANY `q`-Spaced `(q * k)`-circuit with expanding drop floor `δ ≥ 0`. -/
private lemma qsp_propagated_r_kill_w20 {q k g p1 p2 q2 Rmax : ℕ} {δ : ℝ}
    (hq : 2 ≤ q) (hk : 1 ≤ k)
    (c : W20GeneralMCircuitPos (q * k)) (hnt : IsNontrivialMCircuitW20 c)
    (hqs : IsQSpacedExpandingW20 c)
    (hgS : g ∣ ∑ j : Fin (q * k), (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin (q * k), c.a j)
    (hq2 : 1 ≤ q2) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ j : Fin (q * k), j ∈ expandingSetW20 c → δ ≤ (c.d j : ℝ))
    (hwk : δ * qSpacedWeightW20 (2593 / 1636 : ℝ) q k ≤ 5 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (ha1 : (((q * k : ℕ) : ℝ) / (g : ℝ) + ((q * k : ℕ) : ℝ) / 243) * (2 : ℝ) ^ p1 < 1)
    (hb1 : ((2593 / 1636 : ℝ) * qSpacedWeightW20 (2593 / 1636 : ℝ) q k - (g : ℝ)) * 10 ≤
      qSpacedWeightW20 (1054 / 665 : ℝ) q k * (p1 : ℝ) + δ * qSpacedBonusW20 (1054 / 665 : ℝ) q k)
    (ha2 : ((((q * k : ℕ) : ℝ) / (g : ℝ) + ((q * k : ℕ) : ℝ) / 177147) ^ q2) * (2 : ℝ) ^ p2 < 1)
    (hb2 : ((2593 / 1636 : ℝ) * qSpacedWeightW20 (2593 / 1636 : ℝ) q k - (g : ℝ)) * (Rmax : ℝ) ≤
      qSpacedWeightW20 (1054 / 665 : ℝ) q k * ((p2 : ℝ) / (q2 : ℝ)) + δ * qSpacedBonusW20 (1054 / 665 : ℝ) q k) :
    Rmax + 1 ≤ (∑ j : Fin (q * k), c.a j) / g := by
  let m := q * k
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin (q * k), c.a j
  have hx_lo := log3_div_log2_sharp_bounds_w20.2.1
  have hx_hi := log3_div_log2_sharp_bounds_w20.2.2.1
  have hx_gt1 : 1 < x := by linarith
  have hm0 : 0 < m := Nat.mul_pos (by omega) (by omega)
  obtain ⟨_, hdiv⟩ := w20_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  obtain ⟨r0, _, hstart, _, _, htrans⟩ := universal_exact_propagated_drop_bonus_all_m_circuits hδ_nn c hnt hδ
  set c' := rotateMCircuitW20 c r0.1
  have hpre := q_spaced_prefix_le_w20 hq hk c hqs hstart
  have hWE_le : (∑ u : Fin (q * k), x ^ (expandingPrefixCountW20 c' u)) ≤ qSpacedWeightW20 x q k := by
    rw [← q_spaced_sum_identity_w20 x (by omega) k,
        ← Fin.sum_univ_eq_sum_range (fun u : ℕ => if u % q = 0 then x ^ (u / q) else x ^ (u / q + 1)) m]
    refine Finset.sum_le_sum (fun u _ => ?_)
    have h1 := pow_le_pow_right₀ (le_of_lt hx_gt1) (hpre u)
    split_ifs at h1 ⊢ <;> exact h1
  have hW_hi := qSpacedWeightW20_mono (by linarith) (le_of_lt hx_hi) q k
  have hW_lo := qSpacedWeightW20_mono (by norm_num) (le_of_lt hx_lo) q k
  have hWlo_pos : 0 < qSpacedWeightW20 (1054 / 665 : ℝ) q k := by
    unfold qSpacedWeightW20
    have hg_pos : 0 < geomSumW20 (1054 / 665 : ℝ) k := by
      have h1 : (k : ℝ) ≤ geomSumW20 (1054 / 665 : ℝ) k := by
        unfold geomSumW20
        calc (k : ℝ) = ∑ _i ∈ Finset.range k, (1 : ℝ) := by simp
          _ ≤ ∑ i ∈ Finset.range k, (1054 / 665 : ℝ) ^ i :=
            Finset.sum_le_sum (fun i _ => one_le_pow₀ (by norm_num))
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      linarith
    positivity
  have hK_ge_5g : 5 * (g : ℝ) ≤ (K : ℝ) := by
    have hK_eq : g * (K / g) = K := Nat.mul_div_cancel' hgK
    have hnat : 5 * g ≤ K := calc 5 * g ≤ (K / g) * g := Nat.mul_le_mul_right g hr5
      _ = g * (K / g) := mul_comm _ _
      _ = K := hK_eq
    exact_mod_cast hnat
  have hδW_le : δ * qSpacedWeightW20 x q k ≤ (x - 1) * (K : ℝ) := by
    calc δ * qSpacedWeightW20 x q k ≤ δ * qSpacedWeightW20 (2593 / 1636 : ℝ) q k := mul_le_mul_of_nonneg_left hW_hi hδ_nn
      _ ≤ 5 * ((1054 / 665 : ℝ) - 1) * (g : ℝ) := hwk
      _ = ((1054 / 665 : ℝ) - 1) * (5 * (g : ℝ)) := by ring
      _ ≤ (x - 1) * (K : ℝ) := mul_le_mul (by linarith) hK_ge_5g (by positivity) (by linarith)
  have hK_lt := htrans (qSpacedWeightW20 x q k) hWE_le hδW_le
  rw [← qSpacedBonusW20_eq_div (ne_of_gt hx_gt1) (by omega) k] at hK_lt
  exact two_branch_propagated_bonus_r_kill_helper_w20 c hnt hgS hgK hq2 hδ_nn hWlo_pos hW_lo hW_hi
    (qSpacedBonusW20_nonneg (by norm_num) q k) (qSpacedBonusW20_mono (by norm_num) (le_of_lt hx_lo) q k) hx_hi hK_lt ha1 hb1 ha2 hb2

/-- Specialization wrapper for ANY Non-Periodic `(R, C)` Expanding-Run `m`-circuit with drop floor `δ ≥ 0`. -/
private lemma rc_propagated_r_kill_w20 {m R C g p1 p2 q2 Rmax : ℕ} {δ : ℝ}
    (c : W20GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW20 c)
    (hrc : IsRCExpandingRunBoundedW20 c R C)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq2 : 1 ≤ q2) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW20 c → δ ≤ (c.d j : ℝ))
    (hwk : δ * rcWeightW20 (2593 / 1636 : ℝ) m R C ≤ 5 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (ha1 : ((m : ℝ) / (g : ℝ) + (m : ℝ) / 243) * (2 : ℝ) ^ p1 < 1)
    (hb1 : ((2593 / 1636 : ℝ) * rcWeightW20 (2593 / 1636 : ℝ) m R C - (g : ℝ)) * 10 ≤
      rcWeightW20 (1054 / 665 : ℝ) m R C * (p1 : ℝ) + δ * rcBonusW20 (1054 / 665 : ℝ) m R C)
    (ha2 : (((m : ℝ) / (g : ℝ) + (m : ℝ) / 177147) ^ q2) * (2 : ℝ) ^ p2 < 1)
    (hb2 : ((2593 / 1636 : ℝ) * rcWeightW20 (2593 / 1636 : ℝ) m R C - (g : ℝ)) * (Rmax : ℝ) ≤
      rcWeightW20 (1054 / 665 : ℝ) m R C * ((p2 : ℝ) / (q2 : ℝ)) + δ * rcBonusW20 (1054 / 665 : ℝ) m R C) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  have hx_lo := log3_div_log2_sharp_bounds_w20.2.1
  have hx_hi := log3_div_log2_sharp_bounds_w20.2.2.1
  have hx_gt1 : 1 < x := by linarith
  have hm1 := c.hm
  obtain ⟨_, hdiv⟩ := w20_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  obtain ⟨r0, hlast_notE, hstart, _, _, htrans⟩ := universal_exact_propagated_drop_bonus_all_m_circuits hδ_nn c hnt hδ
  set c' := rotateMCircuitW20 c r0.1
  have hpre := rc_prefix_min_le_w20 c hrc hlast_notE hstart
  have hWE_le : (∑ t : Fin m, x ^ (expandingPrefixCountW20 c' t)) ≤ rcWeightW20 x m R C := by
    unfold rcWeightW20
    rw [← Fin.sum_univ_eq_sum_range (fun t => x ^ min (rcBoundW20 R C t) (rcBoundW20 R C (m - C))) m]
    exact Finset.sum_le_sum (fun t _ => pow_le_pow_right₀ (le_of_lt hx_gt1) (hpre t))
  have hW_hi := rcWeightW20_mono (by linarith) (le_of_lt hx_hi) m R C
  have hW_lo := rcWeightW20_mono (by norm_num) (le_of_lt hx_lo) m R C
  have hWlo_pos : 0 < rcWeightW20 (1054 / 665 : ℝ) m R C := by
    have h1 : (m : ℝ) ≤ rcWeightW20 (1054 / 665 : ℝ) m R C := by
      unfold rcWeightW20
      calc (m : ℝ) = ∑ _t ∈ Finset.range m, (1 : ℝ) := by simp
        _ ≤ ∑ t ∈ Finset.range m, (1054 / 665 : ℝ) ^ min (rcBoundW20 R C t) (rcBoundW20 R C (m - C)) :=
          Finset.sum_le_sum (fun t _ => one_le_pow₀ (by norm_num))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hK_ge_5g : 5 * (g : ℝ) ≤ (K : ℝ) := by
    have hK_eq : g * (K / g) = K := Nat.mul_div_cancel' hgK
    have hnat : 5 * g ≤ K := calc 5 * g ≤ (K / g) * g := Nat.mul_le_mul_right g hr5
      _ = g * (K / g) := mul_comm _ _
      _ = K := hK_eq
    exact_mod_cast hnat
  have hδW_le : δ * rcWeightW20 x m R C ≤ (x - 1) * (K : ℝ) := by
    calc δ * rcWeightW20 x m R C ≤ δ * rcWeightW20 (2593 / 1636 : ℝ) m R C := mul_le_mul_of_nonneg_left hW_hi hδ_nn
      _ ≤ 5 * ((1054 / 665 : ℝ) - 1) * (g : ℝ) := hwk
      _ = ((1054 / 665 : ℝ) - 1) * (5 * (g : ℝ)) := by ring
      _ ≤ (x - 1) * (K : ℝ) := mul_le_mul (by linarith) hK_ge_5g (by positivity) (by linarith)
  have hK_lt := htrans (rcWeightW20 x m R C) hWE_le hδW_le
  rw [← rcBonusW20_eq_div (ne_of_gt hx_gt1) m R C] at hK_lt
  exact two_branch_propagated_bonus_r_kill_helper_w20 c hnt hgS hgK hq2 hδ_nn hWlo_pos hW_lo hW_hi
    (rcBonusW20_nonneg (by norm_num) m R C) (rcBonusW20_mono (by norm_num) (le_of_lt hx_lo) m R C) hx_hi hK_lt ha1 hb1 ha2 hb2

end UniversalPropagatedDropBonus


/-! ### §2. 22 Unconditional (`δ = 1`, `K ≤ 10,017,560`!) & 6 Drop-Amplified (`δ = 2`, `K ≤ 12,109,304`!) Total `r`-Kills -/

section TwentyTwoUnconditionalAndSixDeltaTwoRKills

/-- **THEOREM 3 (`[KG2A]` + `[KH2A]`++ 22 UNCONDITIONAL PURE-ALGEBRA TOTAL `r`-KILLS — BEYOND `10,000,000` ODD STEPS!)**:
ZERO Baker, ZERO Sieves, ZERO Floors, ZERO forced-`E` assumptions!
Every single bound below follows from `δ = 1` (`c.hd_pos`) in Theorem 1 + Theorem 2:
- **11 General `m`-Circuits (`m = 2..13`, ZERO ordering/symmetry/spacing!)**:
  `Gen(2, 4) ⇒ r ≥ 37 (K ≤ 144)`, `Gen(3, 8) ⇒ r ≥ 138 (K ≤ 1,096)`,
  `Gen(4, 14) ⇒ r ≥ 65 (K ≤ 896)`, `Gen(5, 24) ⇒ r ≥ 135 (K ≤ 3,216)`,
  `Gen(6, 40) ⇒ r ≥ 420 (K ≤ 16,760)`, `Gen(7, 65) ⇒ r ≥ 515 (K ≤ 33,410)`,
  `Gen(8, 105) ⇒ r ≥ 1,763 (K ≤ 185,010)`, `Gen(9, 168) ⇒ r ≥ 1,936 (K ≤ 325,080)`,
  `Gen(10, 268) ⇒ r ≥ 2,974 (K ≤ 796,764)`,
  **`Gen(12, 678) ⇒ r ≥ 12,802 (K ≤ 8,679,078!!)`**,
  **`Gen(13, 1076) ⇒ r ≥ 9,311 (K ≤ 10,017,560!!)`**;
- **6 `q`-Spaced Circuits (`[KG2A]` + `[KH2A]`)**:
  `Alt(8, 37) ⇒ r ≥ 400 (K ≤ 14,763)`, `Alt(10, 63) ⇒ r ≥ 3,048 (K ≤ 191,961)`,
  `Alt(12, 104) ⇒ r ≥ 9,510 (K ≤ 988,936)`, **`Alt(18, 435) ⇒ r ≥ 18,185 (K ≤ 7,910,040!!)`**,
  **`Q3(12, 60) ⇒ r ≥ 50,982 (r ≤ 50,981, K ≤ 3,058,860!!)`**,
  **`Q4(28, 376) ⇒ r ≥ 6,073 (K ≤ 2,283,072!!)`**;
- **5 Non-Periodic `(R, C)` Expanding-Run Circuits (`[KC2A]` + `[KG2A]` Grand Fusion!)**:
  `NP(2, 1) m = 6 (g = 28) ⇒ r ≥ 161`, `NP(2, 1) m = 12 (g = 207) ⇒ r ≥ 1,733`,
  **`NP(2, 1) m = 15 (g = 529) ⇒ r ≥ 14,198 (K ≤ 7,510,213!!)`**,
  `NP(2, 2) m = 8 (g = 42) ⇒ r ≥ 269`,
  **`NP(2, 2) m = 20 (g = 789) ⇒ r ≥ 3,613 (K ≤ 2,849,868!!)`**! -/
theorem universal_propagated_bonus_twenty_two_flagship_r_kills :
    -- (1-11) General m-circuits (m = 2..10, 12, 13):
    (∀ c : W20GeneralMCircuitPos 2, IsNontrivialMCircuitW20 c →
      4 ∣ ∑ j : Fin 2, (c.a j + c.d j) → 4 ∣ ∑ j : Fin 2, c.a j → 37 ≤ (∑ j : Fin 2, c.a j) / 4) ∧
    (∀ c : W20GeneralMCircuitPos 3, IsNontrivialMCircuitW20 c →
      8 ∣ ∑ j : Fin 3, (c.a j + c.d j) → 8 ∣ ∑ j : Fin 3, c.a j → 138 ≤ (∑ j : Fin 3, c.a j) / 8) ∧
    (∀ c : W20GeneralMCircuitPos 4, IsNontrivialMCircuitW20 c →
      14 ∣ ∑ j : Fin 4, (c.a j + c.d j) → 14 ∣ ∑ j : Fin 4, c.a j → 65 ≤ (∑ j : Fin 4, c.a j) / 14) ∧
    (∀ c : W20GeneralMCircuitPos 5, IsNontrivialMCircuitW20 c →
      24 ∣ ∑ j : Fin 5, (c.a j + c.d j) → 24 ∣ ∑ j : Fin 5, c.a j → 135 ≤ (∑ j : Fin 5, c.a j) / 24) ∧
    (∀ c : W20GeneralMCircuitPos 6, IsNontrivialMCircuitW20 c →
      40 ∣ ∑ j : Fin 6, (c.a j + c.d j) → 40 ∣ ∑ j : Fin 6, c.a j → 420 ≤ (∑ j : Fin 6, c.a j) / 40) ∧
    (∀ c : W20GeneralMCircuitPos 7, IsNontrivialMCircuitW20 c →
      65 ∣ ∑ j : Fin 7, (c.a j + c.d j) → 65 ∣ ∑ j : Fin 7, c.a j → 515 ≤ (∑ j : Fin 7, c.a j) / 65) ∧
    (∀ c : W20GeneralMCircuitPos 8, IsNontrivialMCircuitW20 c →
      105 ∣ ∑ j : Fin 8, (c.a j + c.d j) → 105 ∣ ∑ j : Fin 8, c.a j → 1763 ≤ (∑ j : Fin 8, c.a j) / 105) ∧
    (∀ c : W20GeneralMCircuitPos 9, IsNontrivialMCircuitW20 c →
      168 ∣ ∑ j : Fin 9, (c.a j + c.d j) → 168 ∣ ∑ j : Fin 9, c.a j → 1936 ≤ (∑ j : Fin 9, c.a j) / 168) ∧
    (∀ c : W20GeneralMCircuitPos 10, IsNontrivialMCircuitW20 c →
      268 ∣ ∑ j : Fin 10, (c.a j + c.d j) → 268 ∣ ∑ j : Fin 10, c.a j → 2974 ≤ (∑ j : Fin 10, c.a j) / 268) ∧
    (∀ c : W20GeneralMCircuitPos 12, IsNontrivialMCircuitW20 c →
      678 ∣ ∑ j : Fin 12, (c.a j + c.d j) → 678 ∣ ∑ j : Fin 12, c.a j → 12802 ≤ (∑ j : Fin 12, c.a j) / 678) ∧
    (∀ c : W20GeneralMCircuitPos 13, IsNontrivialMCircuitW20 c →
      1076 ∣ ∑ j : Fin 13, (c.a j + c.d j) → 1076 ∣ ∑ j : Fin 13, c.a j → 9311 ≤ (∑ j : Fin 13, c.a j) / 1076) ∧
    -- (12-17) q-Spaced circuits (Alt 8, 10, 12, 18; Q3 12; Q4 28):
    (∀ c : W20GeneralMCircuitPos (2 * 4), IsNontrivialMCircuitW20 c → IsQSpacedExpandingW20 c →
      37 ∣ ∑ j : Fin (2 * 4), (c.a j + c.d j) → 37 ∣ ∑ j : Fin (2 * 4), c.a j →
        400 ≤ (∑ j : Fin (2 * 4), c.a j) / 37) ∧
    (∀ c : W20GeneralMCircuitPos (2 * 5), IsNontrivialMCircuitW20 c → IsQSpacedExpandingW20 c →
      63 ∣ ∑ j : Fin (2 * 5), (c.a j + c.d j) → 63 ∣ ∑ j : Fin (2 * 5), c.a j →
        3048 ≤ (∑ j : Fin (2 * 5), c.a j) / 63) ∧
    (∀ c : W20GeneralMCircuitPos (2 * 6), IsNontrivialMCircuitW20 c → IsQSpacedExpandingW20 c →
      104 ∣ ∑ j : Fin (2 * 6), (c.a j + c.d j) → 104 ∣ ∑ j : Fin (2 * 6), c.a j →
        9510 ≤ (∑ j : Fin (2 * 6), c.a j) / 104) ∧
    (∀ c : W20GeneralMCircuitPos (2 * 9), IsNontrivialMCircuitW20 c → IsQSpacedExpandingW20 c →
      435 ∣ ∑ j : Fin (2 * 9), (c.a j + c.d j) → 435 ∣ ∑ j : Fin (2 * 9), c.a j →
        18185 ≤ (∑ j : Fin (2 * 9), c.a j) / 435) ∧
    (∀ c : W20GeneralMCircuitPos (3 * 4), IsNontrivialMCircuitW20 c → IsQSpacedExpandingW20 c →
      60 ∣ ∑ j : Fin (3 * 4), (c.a j + c.d j) → 60 ∣ ∑ j : Fin (3 * 4), c.a j →
        50982 ≤ (∑ j : Fin (3 * 4), c.a j) / 60) ∧
    (∀ c : W20GeneralMCircuitPos (4 * 7), IsNontrivialMCircuitW20 c → IsQSpacedExpandingW20 c →
      376 ∣ ∑ j : Fin (4 * 7), (c.a j + c.d j) → 376 ∣ ∑ j : Fin (4 * 7), c.a j →
        6073 ≤ (∑ j : Fin (4 * 7), c.a j) / 376) ∧
    -- (18-22) Non-Periodic (2, 1) and (2, 2) expanding-run circuits:
    (∀ c : W20GeneralMCircuitPos 6, IsNontrivialMCircuitW20 c → IsRCExpandingRunBoundedW20 c 2 1 →
      28 ∣ ∑ j : Fin 6, (c.a j + c.d j) → 28 ∣ ∑ j : Fin 6, c.a j → 161 ≤ (∑ j : Fin 6, c.a j) / 28) ∧
    (∀ c : W20GeneralMCircuitPos 12, IsNontrivialMCircuitW20 c → IsRCExpandingRunBoundedW20 c 2 1 →
      207 ∣ ∑ j : Fin 12, (c.a j + c.d j) → 207 ∣ ∑ j : Fin 12, c.a j → 1733 ≤ (∑ j : Fin 12, c.a j) / 207) ∧
    (∀ c : W20GeneralMCircuitPos 15, IsNontrivialMCircuitW20 c → IsRCExpandingRunBoundedW20 c 2 1 →
      529 ∣ ∑ j : Fin 15, (c.a j + c.d j) → 529 ∣ ∑ j : Fin 15, c.a j → 14198 ≤ (∑ j : Fin 15, c.a j) / 529) ∧
    (∀ c : W20GeneralMCircuitPos 8, IsNontrivialMCircuitW20 c → IsRCExpandingRunBoundedW20 c 2 2 →
      42 ∣ ∑ j : Fin 8, (c.a j + c.d j) → 42 ∣ ∑ j : Fin 8, c.a j → 269 ≤ (∑ j : Fin 8, c.a j) / 42) ∧
    (∀ c : W20GeneralMCircuitPos 20, IsNontrivialMCircuitW20 c → IsRCExpandingRunBoundedW20 c 2 2 →
      789 ∣ ∑ j : Fin 20, (c.a j + c.d j) → 789 ∣ ∑ j : Fin 20, c.a j → 3613 ≤ (∑ j : Fin 20, c.a j) / 789) := by
  have hne_lo : (1054 / 665 : ℝ) ≠ 1 := by norm_num
  have hne_hi : (2593 / 1636 : ℝ) ≠ 1 := by norm_num
  have hne_lo2 : ((1054 / 665 : ℝ) ^ 2) ≠ 1 := by norm_num
  have hne_hi2 : ((2593 / 1636 : ℝ) ^ 2) ≠ 1 := by norm_num
  have hδ1 : ∀ {m : ℕ} (c : W20GeneralMCircuitPos m),
      ∀ j : Fin m, j ∈ expandingSetW20 c → (1 : ℝ) ≤ (c.d j : ℝ) := fun c j _ => by exact_mod_cast c.hd_pos j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hnt hgS hgK
    exact gen_propagated_r_kill_w20 (p1 := 0) (p2 := 28) (q2 := 29) (Rmax := 36) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hgS hgK
    exact gen_propagated_r_kill_w20 (p1 := 1) (p2 := 24) (q2 := 17) (Rmax := 137) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hgS hgK
    exact gen_propagated_r_kill_w20 (p1 := 1) (p2 := 9) (q2 := 5) (Rmax := 64) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hgS hgK
    exact gen_propagated_r_kill_w20 (p1 := 2) (p2 := 52) (q2 := 23) (Rmax := 134) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hgS hgK
    exact gen_propagated_r_kill_w20 (p1 := 2) (p2 := 41) (q2 := 15) (Rmax := 419) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hgS hgK
    exact gen_propagated_r_kill_w20 (p1 := 2) (p2 := 45) (q2 := 14) (Rmax := 514) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hgS hgK
    exact gen_propagated_r_kill_w20 (p1 := 3) (p2 := 63) (q2 := 17) (Rmax := 1762) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hgS hgK
    exact gen_propagated_r_kill_w20 (p1 := 3) (p2 := 59) (q2 := 14) (Rmax := 1935) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hgS hgK
    exact gen_propagated_r_kill_w20 (p1 := 3) (p2 := 90) (q2 := 19) (Rmax := 2973) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hgS hgK
    exact gen_propagated_r_kill_w20 (p1 := 3) (p2 := 93) (q2 := 16) (Rmax := 12801) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hgS hgK
    exact gen_propagated_r_kill_w20 (p1 := 3) (p2 := 89) (q2 := 14) (Rmax := 9310) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  -- q-Spaced kills (Alt 8, 10, 12, 18; Q3 12; Q4 28):
  · intro c hnt hqs hgS hgK
    exact qsp_propagated_r_kill_w20 (p1 := 2) (p2 := 53) (q2 := 24) (Rmax := 399) (δ := 1)
      (by decide) (by decide) c hnt hqs hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [qSpacedWeightW20, geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 2), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 2), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hqs hgS hgK
    exact qsp_propagated_r_kill_w20 (p1 := 2) (p2 := 61) (q2 := 23) (Rmax := 3047) (δ := 1)
      (by decide) (by decide) c hnt hqs hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [qSpacedWeightW20, geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 2), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 2), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hqs hgS hgK
    exact qsp_propagated_r_kill_w20 (p1 := 2) (p2 := 28) (q2 := 9) (Rmax := 9509) (δ := 1)
      (by decide) (by decide) c hnt hqs hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [qSpacedWeightW20, geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 2), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 2), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hqs hgS hgK
    exact qsp_propagated_r_kill_w20 (p1 := 3) (p2 := 78) (q2 := 17) (Rmax := 18184) (δ := 1)
      (by decide) (by decide) c hnt hqs hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [qSpacedWeightW20, geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 2), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 2), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hqs hgS hgK
    exact qsp_propagated_r_kill_w20 (p1 := 2) (p2 := 44) (q2 := 19) (Rmax := 50981) (δ := 1)
      (by decide) (by decide) c hnt hqs hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [qSpacedWeightW20, geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 3), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 3), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hqs hgS hgK
    exact qsp_propagated_r_kill_w20 (p1 := 2) (p2 := 71) (q2 := 19) (Rmax := 6072) (δ := 1)
      (by decide) (by decide) c hnt hqs hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [qSpacedWeightW20, geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 4), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 4), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  -- Non-Periodic (2, 1) and (2, 2) kills:
  · intro c hnt hrc hgS hgK
    exact rc_propagated_r_kill_w20 (p1 := 2) (p2 := 11) (q2 := 5) (Rmax := 160) (δ := 1)
      c hnt hrc hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [show (6 : ℕ) = 3 * 2 by rfl, rcWeightW20_2_1_closed, geomSumW20_eq_div hne_hi2]; norm_num)
      (by norm_num)
      (by rw [rcBonusW20_eq_div hne_lo, show (6 : ℕ) = 3 * 2 by rfl, rcWeightW20_2_1_closed, rcWeightW20_2_1_closed, geomSumW20_eq_div hne_lo2, geomSumW20_eq_div hne_hi2]; norm_num)
      (by norm_num)
      (by rw [rcBonusW20_eq_div hne_lo, show (6 : ℕ) = 3 * 2 by rfl, rcWeightW20_2_1_closed, rcWeightW20_2_1_closed, geomSumW20_eq_div hne_lo2, geomSumW20_eq_div hne_hi2]; norm_num)
  · intro c hnt hrc hgS hgK
    exact rc_propagated_r_kill_w20 (p1 := 3) (p2 := 78) (q2 := 19) (Rmax := 1732) (δ := 1)
      c hnt hrc hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [show (12 : ℕ) = 3 * 4 by rfl, rcWeightW20_2_1_closed, geomSumW20_eq_div hne_hi2]; norm_num)
      (by norm_num)
      (by rw [rcBonusW20_eq_div hne_lo, show (12 : ℕ) = 3 * 4 by rfl, rcWeightW20_2_1_closed, rcWeightW20_2_1_closed, geomSumW20_eq_div hne_lo2, geomSumW20_eq_div hne_hi2]; norm_num)
      (by norm_num)
      (by rw [rcBonusW20_eq_div hne_lo, show (12 : ℕ) = 3 * 4 by rfl, rcWeightW20_2_1_closed, rcWeightW20_2_1_closed, geomSumW20_eq_div hne_lo2, geomSumW20_eq_div hne_hi2]; norm_num)
  · intro c hnt hrc hgS hgK
    exact rc_propagated_r_kill_w20 (p1 := 3) (p2 := 77) (q2 := 15) (Rmax := 14197) (δ := 1)
      c hnt hrc hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [show (15 : ℕ) = 3 * 5 by rfl, rcWeightW20_2_1_closed, geomSumW20_eq_div hne_hi2]; norm_num)
      (by norm_num)
      (by rw [rcBonusW20_eq_div hne_lo, show (15 : ℕ) = 3 * 5 by rfl, rcWeightW20_2_1_closed, rcWeightW20_2_1_closed, geomSumW20_eq_div hne_lo2, geomSumW20_eq_div hne_hi2]; norm_num)
      (by norm_num)
      (by rw [rcBonusW20_eq_div hne_lo, show (15 : ℕ) = 3 * 5 by rfl, rcWeightW20_2_1_closed, rcWeightW20_2_1_closed, geomSumW20_eq_div hne_lo2, geomSumW20_eq_div hne_hi2]; norm_num)
  · intro c hnt hrc hgS hgK
    exact rc_propagated_r_kill_w20 (p1 := 2) (p2 := 31) (q2 := 13) (Rmax := 268) (δ := 1)
      c hnt hrc hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [show (8 : ℕ) = 4 * 2 by rfl, rcWeightW20_2_2_closed, geomSumW20_eq_div hne_hi2]; norm_num)
      (by norm_num)
      (by simp only [rcBonusW20_eq_div hne_lo, show rcWeightW20 (1054 / 665 : ℝ) 8 2 2 = rcWeightW20 (1054 / 665 : ℝ) (4 * 2) 2 2 from rfl, show rcWeightW20 (2593 / 1636 : ℝ) 8 2 2 = rcWeightW20 (2593 / 1636 : ℝ) (4 * 2) 2 2 from rfl, rcWeightW20_2_2_closed, geomSumW20_eq_div hne_lo2, geomSumW20_eq_div hne_hi2]; norm_num)
      (by norm_num)
      (by simp only [rcBonusW20_eq_div hne_lo, show rcWeightW20 (1054 / 665 : ℝ) 8 2 2 = rcWeightW20 (1054 / 665 : ℝ) (4 * 2) 2 2 from rfl, show rcWeightW20 (2593 / 1636 : ℝ) 8 2 2 = rcWeightW20 (2593 / 1636 : ℝ) (4 * 2) 2 2 from rfl, rcWeightW20_2_2_closed, geomSumW20_eq_div hne_lo2, geomSumW20_eq_div hne_hi2]; norm_num)
  · intro c hnt hrc hgS hgK
    exact rc_propagated_r_kill_w20 (p1 := 3) (p2 := 90) (q2 := 17) (Rmax := 3612) (δ := 1)
      c hnt hrc hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [show (20 : ℕ) = 4 * 5 by rfl, rcWeightW20_2_2_closed, geomSumW20_eq_div hne_hi2]; norm_num)
      (by norm_num)
      (by rw [rcBonusW20_eq_div hne_lo, show (20 : ℕ) = 4 * 5 by rfl, rcWeightW20_2_2_closed, rcWeightW20_2_2_closed, geomSumW20_eq_div hne_lo2, geomSumW20_eq_div hne_hi2]; norm_num)
      (by norm_num)
      (by rw [rcBonusW20_eq_div hne_lo, show (20 : ℕ) = 4 * 5 by rfl, rcWeightW20_2_2_closed, rcWeightW20_2_2_closed, geomSumW20_eq_div hne_lo2, geomSumW20_eq_div hne_hi2]; norm_num)

/-- **THEOREM 4 (`δ = 2` DROP-AMPLIFIED SUPER-`r`-KILLS — BEYOND `12,100,000` ODD STEPS!)**:
Whenever every expanding block satisfies `2 ≤ c.d j` (`4 ∣` every expanding drop), Theorem 1 doubles
the propagated `-d_j`-bonus (`δ = 2`), shattering:
- `Gen(12, 678) ⇒ 15,648 ≤ K / 678 (K ≤ 10,608,666!)`;
- **`Gen(13, 1076) ⇒ 11,255 ≤ K / 1076 (K ≤ 12,109,304!!)`**;
- `Alt(12, 104) ⇒ 12,457 ≤ K / 104 (K ≤ 1,295,424!)`;
- `Alt(18, 435) ⇒ 22,881 ≤ K / 435 (K ≤ 9,952,800!)`;
- **`Q3(12, 60) ⇒ 68,071 ≤ K / 60 (r ≤ 68,070, K ≤ 4,084,200!!)`**;
- `NP(2, 1) m = 15 (g = 529) ⇒ 17,624 ≤ K / 529 (K ≤ 9,322,567!)`! -/
theorem universal_drop_amplified_delta_two_super_r_kills :
    (∀ c : W20GeneralMCircuitPos 12, IsNontrivialMCircuitW20 c →
      (∀ j : Fin 12, j ∈ expandingSetW20 c → 2 ≤ c.d j) →
      678 ∣ ∑ j : Fin 12, (c.a j + c.d j) → 678 ∣ ∑ j : Fin 12, c.a j → 15648 ≤ (∑ j : Fin 12, c.a j) / 678) ∧
    (∀ c : W20GeneralMCircuitPos 13, IsNontrivialMCircuitW20 c →
      (∀ j : Fin 13, j ∈ expandingSetW20 c → 2 ≤ c.d j) →
      1076 ∣ ∑ j : Fin 13, (c.a j + c.d j) → 1076 ∣ ∑ j : Fin 13, c.a j → 11255 ≤ (∑ j : Fin 13, c.a j) / 1076) ∧
    (∀ c : W20GeneralMCircuitPos (2 * 6), IsNontrivialMCircuitW20 c → IsQSpacedExpandingW20 c →
      (∀ j : Fin (2 * 6), j ∈ expandingSetW20 c → 2 ≤ c.d j) →
      104 ∣ ∑ j : Fin (2 * 6), (c.a j + c.d j) → 104 ∣ ∑ j : Fin (2 * 6), c.a j →
        12457 ≤ (∑ j : Fin (2 * 6), c.a j) / 104) ∧
    (∀ c : W20GeneralMCircuitPos (2 * 9), IsNontrivialMCircuitW20 c → IsQSpacedExpandingW20 c →
      (∀ j : Fin (2 * 9), j ∈ expandingSetW20 c → 2 ≤ c.d j) →
      435 ∣ ∑ j : Fin (2 * 9), (c.a j + c.d j) → 435 ∣ ∑ j : Fin (2 * 9), c.a j →
        22881 ≤ (∑ j : Fin (2 * 9), c.a j) / 435) ∧
    (∀ c : W20GeneralMCircuitPos (3 * 4), IsNontrivialMCircuitW20 c → IsQSpacedExpandingW20 c →
      (∀ j : Fin (3 * 4), j ∈ expandingSetW20 c → 2 ≤ c.d j) →
      60 ∣ ∑ j : Fin (3 * 4), (c.a j + c.d j) → 60 ∣ ∑ j : Fin (3 * 4), c.a j →
        68071 ≤ (∑ j : Fin (3 * 4), c.a j) / 60) ∧
    (∀ c : W20GeneralMCircuitPos 15, IsNontrivialMCircuitW20 c → IsRCExpandingRunBoundedW20 c 2 1 →
      (∀ j : Fin 15, j ∈ expandingSetW20 c → 2 ≤ c.d j) →
      529 ∣ ∑ j : Fin 15, (c.a j + c.d j) → 529 ∣ ∑ j : Fin 15, c.a j →
        17624 ≤ (∑ j : Fin 15, c.a j) / 529) := by
  have hne_lo : (1054 / 665 : ℝ) ≠ 1 := by norm_num
  have hne_hi : (2593 / 1636 : ℝ) ≠ 1 := by norm_num
  have hne_lo2 : ((1054 / 665 : ℝ) ^ 2) ≠ 1 := by norm_num
  have hne_hi2 : ((2593 / 1636 : ℝ) ^ 2) ≠ 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hnt hd2 hgS hgK
    exact gen_propagated_r_kill_w20 (p1 := 3) (p2 := 93) (q2 := 16) (Rmax := 15647) (δ := 2)
      c hnt hgS hgK (by decide) (by norm_num) (fun j hj => by exact_mod_cast hd2 j hj)
      (by rw [geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hd2 hgS hgK
    exact gen_propagated_r_kill_w20 (p1 := 3) (p2 := 89) (q2 := 14) (Rmax := 11254) (δ := 2)
      c hnt hgS hgK (by decide) (by norm_num) (fun j hj => by exact_mod_cast hd2 j hj)
      (by rw [geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by rw [geomBonusW20_eq_div hne_lo, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hqs hd2 hgS hgK
    exact qsp_propagated_r_kill_w20 (p1 := 2) (p2 := 28) (q2 := 9) (Rmax := 12456) (δ := 2)
      (by decide) (by decide) c hnt hqs hgS hgK (by decide) (by norm_num) (fun j hj => by exact_mod_cast hd2 j hj)
      (by rw [qSpacedWeightW20, geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 2), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 2), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hqs hd2 hgS hgK
    exact qsp_propagated_r_kill_w20 (p1 := 3) (p2 := 78) (q2 := 17) (Rmax := 22880) (δ := 2)
      (by decide) (by decide) c hnt hqs hgS hgK (by decide) (by norm_num) (fun j hj => by exact_mod_cast hd2 j hj)
      (by rw [qSpacedWeightW20, geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 2), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 2), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hqs hd2 hgS hgK
    exact qsp_propagated_r_kill_w20 (p1 := 2) (p2 := 44) (q2 := 19) (Rmax := 68070) (δ := 2)
      (by decide) (by decide) c hnt hqs hgS hgK (by decide) (by norm_num) (fun j hj => by exact_mod_cast hd2 j hj)
      (by rw [qSpacedWeightW20, geomSumW20_eq_div hne_hi]; norm_num) (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 3), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
      (by norm_num)
      (by simp only [qSpacedBonusW20_eq_div hne_lo (by decide : 1 ≤ 3), qSpacedWeightW20, geomSumW20_eq_div hne_lo, geomSumW20_eq_div hne_hi]; norm_num)
  · intro c hnt hrc hd2 hgS hgK
    exact rc_propagated_r_kill_w20 (p1 := 3) (p2 := 77) (q2 := 15) (Rmax := 17623) (δ := 2)
      c hnt hrc hgS hgK (by decide) (by norm_num) (fun j hj => by exact_mod_cast hd2 j hj)
      (by rw [show (15 : ℕ) = 3 * 5 by rfl, rcWeightW20_2_1_closed, geomSumW20_eq_div hne_hi2]; norm_num)
      (by norm_num)
      (by rw [rcBonusW20_eq_div hne_lo, show (15 : ℕ) = 3 * 5 by rfl, rcWeightW20_2_1_closed, rcWeightW20_2_1_closed, geomSumW20_eq_div hne_lo2, geomSumW20_eq_div hne_hi2]; norm_num)
      (by norm_num)
      (by rw [rcBonusW20_eq_div hne_lo, show (15 : ℕ) = 3 * 5 by rfl, rcWeightW20_2_1_closed, rcWeightW20_2_1_closed, geomSumW20_eq_div hne_lo2, geomSumW20_eq_div hne_hi2]; norm_num)

end TwentyTwoUnconditionalAndSixDeltaTwoRKills


/-! ### §3. Universal ALL-`m ≥ 2` Exact `-G_j(x)`-Shifted Structural Freezing & Sharper Monotonicity -/

section UniversalExactMinusDropStructuralFreezing

/-- **THEOREM 5 (UNIVERSAL ALL-`m ≥ 2` EXACT `-G_j(x)`-SHIFTED BLOCKWISE STRUCTURAL FREEZING,
PURE-ALGEBRA `E(m) < ε * r` LOWER BOUND, & SHARPER FINITE-`r` CYCLIC MONOTONICITY)**:
For **EVERY `m ≥ 2`**, **EVERY** completely arbitrary nontrivial `m`-circuit `c`, and **EVERY**
common divisor `g ∣ gcd(S, K)` with `243 * m + m * g ≤ 243 * g` and `geomSumW20 x m ≤ (x - 1) * K`
(which holds automatically whenever `m ≥ 4` OR `geomSumW20 x m ≤ 5 * (x - 1) * g`!),
on the Raney-boundary rotation `c' := rotateMCircuitW20 c r0.1` (`r := K / g`, `ε := x * G_m(x) - g`,
`E(m) := geomBonusW20 x m`):
1. **Exact `-G_j(x)`-Shifted Pointwise Freezing** (shrinking Wave 19's window width by an extra exact `E(m)`!):
   `∀ j : Fin m, (x ^ (j.1 + 1) - ε) * r + (E(m) - G_j(x)) < c'.a j ∧ c'.a j < x ^ (j.1 + 1) * r - G_j(x)`;
2. **Instant Pure-Algebra `r`-Lower Bound (WITHOUT negative-log resonance!)**:
   **`E(m) < ε * r`**;
3. **Sharper Finite-`r` Forced Strict Cyclic Monotonicity** (using exact `E(m) - G_{m - 1}(x) = E(m - 1)`!):
   Whenever `ε * r ≤ x * (x - 1) * r + E(m - 1)` (in particular ALWAYS when `ε ≤ x * (x - 1)`!):
   **`∀ i j : Fin m, i.1 < j.1 → c'.a i < c'.a j`**;
4. **ALL-`r` Forced Maximally Expanding Pattern**:
   Whenever `ε ≤ x * (x - 1)`: **`expandingCountW20 c = m - 1`** (`E(c') = {0, ..., m - 2}`)! -/
theorem universal_all_m_exact_minus_drop_structural_freezing_and_monotonicity {m : ℕ}
    (hm2 : 2 ≤ m) (c : W20GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW20 c)
    {g : ℕ} (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (h243 : 243 * m + m * g ≤ 243 * g)
    (hwk : geomSumW20 (Real.log 3 / Real.log 2) m ≤
      (Real.log 3 / Real.log 2 - 1) * ((∑ j : Fin m, c.a j : ℕ) : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let r := K / g
    let x : ℝ := Real.log 3 / Real.log 2
    let eps : ℝ := x * geomSumW20 x m - (g : ℝ)
    ∃ r0 : Fin m,
      let c' := rotateMCircuitW20 c r0.1
      (∀ j : Fin m,
        (x ^ (j.1 + 1) - eps) * (r : ℝ) + (geomBonusW20 x m - geomSumW20 x j.1) < (c'.a j : ℝ) ∧
        (c'.a j : ℝ) < x ^ (j.1 + 1) * (r : ℝ) - geomSumW20 x j.1) ∧
      (geomBonusW20 x m < eps * (r : ℝ)) ∧
      (eps * (r : ℝ) ≤ x * (x - 1) * (r : ℝ) + geomBonusW20 x (m - 1) →
        ∀ i j : Fin m, i.1 < j.1 → c'.a i < c'.a j) ∧
      (eps ≤ x * (x - 1) → expandingCountW20 c = m - 1) := by
  intro K r x eps
  set S := ∑ j : Fin m, (c.a j + c.d j)
  have hm0 : 0 < m := by omega
  have hm1 : 1 ≤ m := by omega
  have hK1 : 1 ≤ K := le_trans (c.ha_pos ⟨0, hm0⟩)
    (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  obtain ⟨h3lt, hdiv⟩ := w20_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, hbern⟩ := hdiv hgS hgK
  have hK_eq : K = g * r := (Nat.mul_div_cancel' hgK).symm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (show 0 < r from Nat.lt_of_lt_of_le (by decide) hr5)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_lo := log3_div_log2_sharp_bounds_w20.1
  have hx_gt1 : 1 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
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
  have hL_le_rx : L ≤ (r : ℝ) * x := L_le_r_x_of_243_w20 hm1 h3lt hr5 hbern h243
  obtain ⟨r0, hsuf, hlast_notE, _⟩ := exists_raney_boundary_suffix_le_one_w20 c hnt
  refine ⟨r0, ?_⟩
  set c' := rotateMCircuitW20 c r0.1
  have hnt' := rotateMCircuitW20_nontrivial c hnt r0.1
  have hsums := rotateMCircuitW20_sums c r0.1
  have hδ1' : ∀ j : Fin m, j ∈ expandingSetW20 c' → (1 : ℝ) ≤ (c'.d j : ℝ) :=
    fun j _ => by exact_mod_cast c'.hd_pos j
  -- Prove `1 / (x - 1) < L` from `hwk : G_m(x) ≤ (x - 1) * K` and `K < G_m(x) * L`!
  have hGm_pos : 0 < geomSumW20 x m := by
    have h1 : (m : ℝ) ≤ geomSumW20 x m := by
      unfold geomSumW20
      calc (m : ℝ) = ∑ _i ∈ Finset.range m, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ Finset.range m, x ^ i := Finset.sum_le_sum (fun i _ => one_le_pow₀ (le_of_lt hx_gt1))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    linarith
  have he_le_idx : ∀ k : Fin m, expandingPrefixCountW20 c' k ≤ k.1 := by
    intro k; unfold expandingPrefixCountW20
    have hcard : ((expandingSetW20 c').filter (fun i : Fin m => i.1 < k.1)).card ≤ (Finset.range k.1).card :=
      Finset.card_le_card_of_injOn (fun i : Fin m => i.1)
        (fun i hi => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hi).2)
        (fun i _ l _ hil => Fin.ext hil)
    rwa [Finset.card_range] at hcard
  have hL_gt_inv : 1 / (x - 1) < L := by
    have hblk_plain : ∀ k : Fin m, (c'.a k : ℝ) < x ^ k.1 * L := by
      intro k
      have hb := block_lt_x_pow_e_sub_bonus_w20 c' hnt' hsuf hδ1' k
      dsimp only at hb; rw [hsums.1, hsums.2.2] at hb
      have hgnn : 0 ≤ geomSumW20 x (expandingPrefixCountW20 c' k) := geomSumW20_nonneg (by linarith) _
      have hpow : x ^ expandingPrefixCountW20 c' k ≤ x ^ k.1 := pow_le_pow_right₀ (le_of_lt hx_gt1) (he_le_idx k)
      have hmul : x ^ expandingPrefixCountW20 c' k * L ≤ x ^ k.1 * L := mul_le_mul_of_nonneg_right hpow (le_of_lt hL_pos)
      linarith
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hblk_plain k)
    rw [← Nat.cast_sum, hsums.1, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => x ^ i) m] at hsum
    have h1 : geomSumW20 x m * (1 / (x - 1)) ≤ (K : ℝ) := by
      rw [mul_one_div, div_le_iff₀ hxm1_pos]; nlinarith only [hwk]
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 hsum) (le_of_lt hGm_pos)
  -- Pointwise upper bound: `c'.a j < x ^ (j.1 + 1) * r - geomSum(x, j.1)`!
  have hblk_ub : ∀ j : Fin m, (c'.a j : ℝ) < x ^ (j.1 + 1) * (r : ℝ) - geomSumW20 x j.1 := by
    intro j
    have hb := block_lt_x_pow_e_sub_bonus_w20 c' hnt' hsuf hδ1' j
    dsimp only at hb; rw [hsums.1, hsums.2.2, one_mul] at hb
    -- Rewrite `x^e * L - G_e(x) = x^e * (L - 1/(x - 1)) + 1/(x - 1)` which is increasing in `e`!
    have hrew : ∀ e : ℕ, x ^ e * L - geomSumW20 x e = x ^ e * (L - 1 / (x - 1)) + 1 / (x - 1) := by
      intro e; rw [geomSumW20_eq_div (ne_of_gt hx_gt1)]; field_simp; ring
    rw [hrew (expandingPrefixCountW20 c' j)] at hb
    have hmono : x ^ (expandingPrefixCountW20 c' j) * (L - 1 / (x - 1)) ≤ x ^ j.1 * (L - 1 / (x - 1)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_lt hx_gt1) (he_le_idx j)) (by linarith)
    have hstep1 : (c'.a j : ℝ) < x ^ j.1 * L - geomSumW20 x j.1 := by
      rw [hrew j.1]; linarith
    have hstep2 : x ^ j.1 * L ≤ x ^ (j.1 + 1) * (r : ℝ) := by
      calc x ^ j.1 * L ≤ x ^ j.1 * ((r : ℝ) * x) := mul_le_mul_of_nonneg_left hL_le_rx (by positivity)
        _ = (x * x ^ j.1) * (r : ℝ) := by ring
        _ = x ^ (j.1 + 1) * (r : ℝ) := by rw [pow_succ']
    linarith
  -- (1) Exact `-G_j(x)`-shifted two-sided freezing!
  have hfreeze : ∀ j : Fin m,
      (x ^ (j.1 + 1) - eps) * (r : ℝ) + (geomBonusW20 x m - geomSumW20 x j.1) < (c'.a j : ℝ) ∧
      (c'.a j : ℝ) < x ^ (j.1 + 1) * (r : ℝ) - geomSumW20 x j.1 := by
    intro j
    refine ⟨?_, hblk_ub j⟩
    have hne : (Finset.univ.erase j).Nonempty := by
      have hcard : (Finset.univ.erase j).card = m - 1 := by simp
      exact Finset.card_pos.mp (by omega)
    have hsum_rest := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hblk_ub i)
    have hsum_a : ∑ i ∈ Finset.univ.erase j, (c'.a i : ℝ) = (g : ℝ) * (r : ℝ) - (c'.a j : ℝ) := by
      have hall : (c'.a j : ℝ) + ∑ i ∈ Finset.univ.erase j, (c'.a i : ℝ) = ∑ i : Fin m, (c'.a i : ℝ) :=
        Finset.add_sum_erase Finset.univ (fun i => (c'.a i : ℝ)) (Finset.mem_univ j)
      have hK_r : (∑ i : Fin m, (c'.a i : ℝ)) = (g : ℝ) * (r : ℝ) := by
        rw [← Nat.cast_sum, hsums.1]; exact_mod_cast hK_eq
      linarith
    have hsum_ub : ∑ i ∈ Finset.univ.erase j, (x ^ (i.1 + 1) * (r : ℝ) - geomSumW20 x i.1) =
        (x * geomSumW20 x m - x ^ (j.1 + 1)) * (r : ℝ) - (geomBonusW20 x m - geomSumW20 x j.1) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h1 : x ^ (j.1 + 1) + ∑ i ∈ Finset.univ.erase j, x ^ (i.1 + 1) = x * geomSumW20 x m := by
        rw [Finset.add_sum_erase Finset.univ (fun i : Fin m => x ^ (i.1 + 1)) (Finset.mem_univ j)]
        unfold geomSumW20; rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => x * x ^ i) m]
        exact Finset.sum_congr rfl (fun i _ => pow_succ' x i.1)
      have h2 : geomSumW20 x j.1 + ∑ i ∈ Finset.univ.erase j, geomSumW20 x i.1 = geomBonusW20 x m := by
        rw [Finset.add_sum_erase Finset.univ (fun i : Fin m => geomSumW20 x i.1) (Finset.mem_univ j)]
        unfold geomBonusW20; exact Fin.sum_univ_eq_sum_range (fun i => geomSumW20 x i) m
      have h1' : ∑ i ∈ Finset.univ.erase j, x ^ (i.1 + 1) = x * geomSumW20 x m - x ^ (j.1 + 1) := by linarith
      have h2' : ∑ i ∈ Finset.univ.erase j, geomSumW20 x i.1 = geomBonusW20 x m - geomSumW20 x j.1 := by linarith
      rw [h1', h2']
    rw [hsum_a, hsum_ub] at hsum_rest
    dsimp only [eps]; linarith
  -- (2) Instant pure-algebra `E(m) < eps * r`!
  have hEm_lt : geomBonusW20 x m < eps * (r : ℝ) := by
    have hf0 := hfreeze ⟨0, hm0⟩
    linarith
  -- (3) Sharper finite-`r` forced strict cyclic monotonicity!
  have hmono : eps * (r : ℝ) ≤ x * (x - 1) * (r : ℝ) + geomBonusW20 x (m - 1) →
      ∀ i j : Fin m, i.1 < j.1 → c'.a i < c'.a j := by
    intro hcond i j hij
    have hi_ub := (hfreeze i).2
    have hj_lb := (hfreeze j).1
    have hpow_gap : x * (x - 1) ≤ x ^ (j.1 + 1) - x ^ (i.1 + 1) := by
      have hi1_le_j : i.1 + 1 ≤ j.1 := by omega
      have hpow_ge : x ^ (i.1 + 1) ≤ x ^ j.1 := pow_le_pow_right₀ (le_of_lt hx_gt1) hi1_le_j
      have hx_le_xj : x ≤ x ^ j.1 := by
        calc x = x ^ (1 : ℕ) := (pow_one x).symm
          _ ≤ x ^ j.1 := pow_le_pow_right₀ (le_of_lt hx_gt1) (by omega)
      have hdiff : x * (x - 1) ≤ x ^ j.1 * (x - 1) := mul_le_mul_of_nonneg_right hx_le_xj (by linarith)
      have hstep : x ^ (j.1 + 1) - x ^ j.1 = x ^ j.1 * (x - 1) := by rw [pow_succ]; ring
      linarith
    have hmul_gap : x * (x - 1) * (r : ℝ) ≤ (x ^ (j.1 + 1) - x ^ (i.1 + 1)) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right hpow_gap (le_of_lt hr_pos)
    have hEm_split : geomBonusW20 x m = geomBonusW20 x (m - 1) + geomSumW20 x (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, geomBonusW20_succ]
    have hGj_le : geomSumW20 x j.1 ≤ geomSumW20 x (m - 1) :=
      geomSumW20_le_of_le (by linarith) (by have := j.2; omega)
    have hGi_nn : 0 ≤ geomSumW20 x i.1 := geomSumW20_nonneg (by linarith) i.1
    have hlt_r : (c'.a i : ℝ) < (c'.a j : ℝ) := by linarith
    exact_mod_cast hlt_r
  -- (4) ALL-`r` forced maximally expanding pattern `expandingCountW20 c = m - 1` whenever `eps ≤ x * (x - 1)`!
  have hmax_exp : eps ≤ x * (x - 1) → expandingCountW20 c = m - 1 := by
    intro heps
    have hall_exp : ∀ j0 : Fin m, j0.1 < m - 1 → j0 ∈ expandingSetW20 c' := by
      intro j0 hj0_lt
      by_contra hj0_notE
      have hblk_drop : ∀ k : Fin m, (c'.a k : ℝ) < (if k.1 ≤ j0.1 then x ^ k.1 else x ^ (k.1 - 1)) * L := by
        intro k
        have hb := block_lt_x_pow_e_sub_bonus_w20 c' hnt' hsuf hδ1' k
        dsimp only at hb; rw [hsums.1, hsums.2.2, one_mul] at hb
        have hgnn : 0 ≤ geomSumW20 x (expandingPrefixCountW20 c' k) := geomSumW20_nonneg (by linarith) _
        split_ifs with hle
        · have hpow := pow_le_pow_right₀ (le_of_lt hx_gt1) (he_le_idx k)
          have hmul := mul_le_mul_of_nonneg_right hpow (le_of_lt hL_pos)
          linarith
        · have hk_gt : j0.1 < k.1 := by omega
          have he_le : expandingPrefixCountW20 c' k ≤ k.1 - 1 := by
            unfold expandingPrefixCountW20
            have hcard : ((expandingSetW20 c').filter (fun i : Fin m => i.1 < k.1)).card ≤
                ((Finset.range k.1).erase j0.1).card := by
              refine Finset.card_le_card_of_injOn (fun i : Fin m => i.1) ?_ (fun i _ l _ hil => Fin.ext hil)
              intro i hi
              have hiE := (Finset.mem_filter.mp hi).1; have hilt := (Finset.mem_filter.mp hi).2
              rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_range]
              exact ⟨fun heq => hj0_notE (by rw [← Fin.ext heq]; exact hiE), hilt⟩
            rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk_gt), Finset.card_range] at hcard
            exact hcard
          have hpow := pow_le_pow_right₀ (le_of_lt hx_gt1) he_le
          have hmul := mul_le_mul_of_nonneg_right hpow (le_of_lt hL_pos)
          linarith
      have hsum_drop := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hblk_drop k)
      rw [← Nat.cast_sum, hsums.1, ← Finset.sum_mul] at hsum_drop
      have hwt_drop : (∑ k : Fin m, if k.1 ≤ j0.1 then x ^ k.1 else x ^ (k.1 - 1)) =
          geomSumW20 x m - x ^ (m - 1) + x ^ j0.1 := by
        rw [Fin.sum_univ_eq_sum_range (fun u => if u ≤ j0.1 then x ^ u else x ^ (u - 1)) m]
        have hm_split : m = (j0.1 + 1) + (m - (j0.1 + 1)) := by have := j0.2; omega
        have hsplit1 : (∑ u ∈ Finset.range m, if u ≤ j0.1 then x ^ u else x ^ (u - 1)) =
            (∑ u ∈ Finset.range (j0.1 + 1), x ^ u) + ∑ u ∈ Finset.Ico (j0.1 + 1) m, x ^ (u - 1) := by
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
        have hGm_split : geomSumW20 x m = (∑ u ∈ Finset.range j0.1, x ^ u) + (∑ v ∈ Finset.Ico j0.1 (m - 1), x ^ v) + x ^ (m - 1) := by
          unfold geomSumW20
          have hm_sub : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm_sub, Finset.sum_range_succ]
          have hI : (∑ u ∈ Finset.range j0.1, x ^ u) + ∑ v ∈ Finset.Ico j0.1 (m - 1), x ^ v =
              ∑ u ∈ Finset.range (m - 1), x ^ u :=
            Finset.sum_range_add_sum_Ico (fun u => x ^ u) (by omega)
          linarith
        rw [hsplit1, hIco, Finset.sum_range_succ]; linarith
      rw [hwt_drop] at hsum_drop
      have hW_nn : 0 ≤ geomSumW20 x m - x ^ (m - 1) + x ^ j0.1 := by
        rw [← hwt_drop]; exact Finset.sum_nonneg (fun k _ => by split_ifs <;> positivity)
      have hK_lt_rx : (K : ℝ) < (geomSumW20 x m - x ^ (m - 1) + x ^ j0.1) * ((r : ℝ) * x) :=
        lt_of_lt_of_le hsum_drop (mul_le_mul_of_nonneg_left hL_le_rx hW_nn)
      have hK_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hK_eq
      have hgx : (g : ℝ) < x * (geomSumW20 x m - x ^ (m - 1) + x ^ j0.1) := by
        have : (g : ℝ) * (r : ℝ) < (x * (geomSumW20 x m - x ^ (m - 1) + x ^ j0.1)) * (r : ℝ) := by linarith
        exact lt_of_mul_lt_mul_right this (le_of_lt hr_pos)
      have hdrop_ge : x * (x - 1) ≤ x * (x ^ (m - 1) - x ^ j0.1) := by
        have hxj_le : x ^ j0.1 ≤ x ^ (m - 2) := pow_le_pow_right₀ (le_of_lt hx_gt1) (by omega)
        have hxm2_ge : (1 : ℝ) ≤ x ^ (m - 2) := one_le_pow₀ (le_of_lt hx_gt1)
        have hxm1_eq : x ^ (m - 1) = x ^ (m - 2) * x := by
          rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
        have h1 : x - 1 ≤ x ^ (m - 1) - x ^ j0.1 := by
          have : x - 1 ≤ x ^ (m - 2) * (x - 1) := by nlinarith only [hxm2_ge, hx_gt1]
          linarith
        exact mul_le_mul_of_nonneg_left h1 (by linarith)
      dsimp only [eps] at heps; linarith
    have hE_eq : expandingSetW20 c' = Finset.univ.erase ⟨m - 1, by omega⟩ := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; constructor
      · intro hj hjeq; exact hlast_notE (by rw [← hjeq]; exact hj)
      · intro hne; exact hall_exp j (by have := j.2; have : j.1 ≠ m - 1 := fun h => hne (Fin.ext h); omega)
    rw [← rotateMCircuitW20_expandingCount c r0.1]
    change (expandingSetW20 c').card = m - 1
    rw [hE_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  exact ⟨hfreeze, hEm_lt, hmono, hmax_exp⟩

end UniversalExactMinusDropStructuralFreezing


/-! ### §4. Mandatory Brutal Double Falsification (`3x - 1` + `8` Explicit `r = 5, d_j ≥ 2`-on-`E` `ℤ_{(2)}` Witnesses) & Capstone -/

section MandatoryDoubleFalsificationAndCapstone

/-- Positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `3x + 1` `m`-circuit predicate. -/
def IsValidRationalMCircuitW20 {m : ℕ} (a d : Fin m → ℕ) (w : Fin m → ℚ) : Prop :=
  (∀ j : Fin m, 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j : Fin m, 0 < w j ∧ (w j).num % 2 ≠ 0 ∧ (w j).den % 2 = 1) ∧
  (∀ j : Fin m, w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := j.2; omega)⟩ *
      (2 : ℚ) ^ (a j + d j) =
    (3 : ℚ) ^ (a j) * w j + ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j)))

-- w20W1: m=2, g=4, K=20, S=32
def w20W1_a : Fin 2 → ℕ := ![19, 1]
def w20W1_d : Fin 2 → ℕ := ![2, 10]
def w20W1_w : Fin 2 → ℚ := ![(3487308689 : ℚ) / 808182895, (2380400004059 : ℚ) / 808182895]

-- w20W2: m=3, g=8, K=40, S=64
def w20W2_a : Fin 3 → ℕ := ![19, 20, 1]
def w20W2_d : Fin 3 → ℕ := ![2, 2, 20]
def w20W2_w : Fin 3 → ℚ := ![(2434824074212093549 : ℚ) / 1257815722930524563, (2046181435604008644205 : ℚ) / 1257815722930524563, (1702064973022105826649295 : ℚ) / 1257815722930524563]

-- w20W3: m=4, g=14, K=70, S=112
def w20W3_a : Fin 4 → ℕ := ![20, 20, 29, 1]
def w20W3_d : Fin 4 → ℕ := ![2, 2, 2, 36]
def w20W3_w : Fin 4 → ℚ := ![(2505416533360037778713180206807001 : ℚ) / 2689141353541586027214924343134247, (4317637357963603230946133936816273369 : ℚ) / 2689141353541586027214924343134247, (3591548019713610117067948047853762918361 : ℚ) / 2689141353541586027214924343134247, (114780608784586875579727140149761274593241075 : ℚ) / 2689141353541586027214924343134247]

-- w20W4: m=5, g=24, K=120, S=192
def w20W4_a : Fin 5 → ℕ := ![29, 29, 30, 31, 1]
def w20W4_d : Fin 5 → ℕ := ![2, 2, 2, 2, 64]
def w20W4_w : Fin 5 → ℚ := ![(359410494668378872257468884443824061835390454893825625517 : ℚ) / 896018287094449910684521918739612275274175963385236681299, (40121409111173508251352498885899627806515284695048886171340205 : ℚ) / 896018287094449910684521918739612275274175963385236681299, (1282249084349170270202126631166886365075305460708206589975998107053 : ℚ) / 896018287094449910684521918739612275274175963385236681299, (61468155074040172899211974240766867395227551076566455671049780110691757 : ℚ) / 896018287094449910684521918739612275274175963385236681299, (4419968941701957572790124495639568715867564026919087191616692273370786563215 : ℚ) / 896018287094449910684521918739612275274175963385236681299]

-- w20W5: m=6, g=40, K=200, S=320
def w20W5_a : Fin 6 → ℕ := ![49, 50, 1, 49, 50, 1]
def w20W5_d : Fin 6 → ℕ := ![2, 2, 56, 2, 2, 56]
def w20W5_w : Fin 6 → ℚ := ![(103075504873855416432640120623241655549985450589 : ℚ) / 189224823319778317433444740590132349390765004195, (31062828915341093560034029867928214749270757807176444509 : ℚ) / 189224823319778317433444740590132349390765004195, (4951581923636490579609983205201292179211278422411294094325501471 : ℚ) / 189224823319778317433444740590132349390765004195, (103075504873855416432640120623241655549985450589 : ℚ) / 189224823319778317433444740590132349390765004195, (31062828915341093560034029867928214749270757807176444509 : ℚ) / 189224823319778317433444740590132349390765004195, (4951581923636490579609983205201292179211278422411294094325501471 : ℚ) / 189224823319778317433444740590132349390765004195]

-- w20W6: m=8, g=37, K=185, S=296
def w20W6_a : Fin 8 → ℕ := ![45, 1, 45, 1, 45, 1, 46, 1]
def w20W6_d : Fin 8 → ℕ := ![2, 26, 2, 26, 2, 26, 2, 25]
def w20W6_w : Fin 8 → ℚ := ![(321256330190444970248839197940330937060523854089784340118751786176020540968080088329856035 : ℚ) / 108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293, (9027670479114668052430047593476810663428633504842044462566640064729442827734108525581656132149601 : ℚ) / 108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293, (201784160331991740338876767708069709537643597087932238363019399754812762825389001053545507 : ℚ) / 108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293, (6519751987625788884045165515119132887047301378544020521360062341314353721787870740911000004321633 : ℚ) / 108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293, (145727813777931180580670711388348418106276226758924196864807381367455860778598927584175139 : ℚ) / 108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293, (5343036537870438660931489351204714765159620462960629085617227955810798150999765916050360868790625 : ℚ) / 108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293, (119426173883788056139307581685070663578476123133640252949227889837762654286798422105629731 : ℚ) / 108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293, (7186382421028670887384516279705432426903567177501211069006691535805748312136356042661593298231649 : ℚ) / 108803652945759847053330451689476553560363547863338982860826397608624246860851515897699293]

-- w20W7: m=12, g=60, K=300, S=480
def w20W7_a : Fin 12 → ℕ := ![73, 1, 1, 73, 1, 1, 73, 1, 1, 73, 1, 1]
def w20W7_d : Fin 12 → ℕ := ![2, 21, 22, 2, 21, 22, 2, 21, 22, 2, 21, 22]
def w20W7_w : Fin 12 → ℚ := ![(608266946169711071847256397578044155 : ℚ) / 720961208071558163784123067661483269, (2377943059937779678171940326578601481951730314153 : ℚ) / 720961208071558163784123067661483269, (1700837416604533194476102003550431387167657 : ℚ) / 720961208071558163784123067661483269, (608266946169711071847256397578044155 : ℚ) / 720961208071558163784123067661483269, (2377943059937779678171940326578601481951730314153 : ℚ) / 720961208071558163784123067661483269, (1700837416604533194476102003550431387167657 : ℚ) / 720961208071558163784123067661483269, (608266946169711071847256397578044155 : ℚ) / 720961208071558163784123067661483269, (2377943059937779678171940326578601481951730314153 : ℚ) / 720961208071558163784123067661483269, (1700837416604533194476102003550431387167657 : ℚ) / 720961208071558163784123067661483269, (608266946169711071847256397578044155 : ℚ) / 720961208071558163784123067661483269, (2377943059937779678171940326578601481951730314153 : ℚ) / 720961208071558163784123067661483269, (1700837416604533194476102003550431387167657 : ℚ) / 720961208071558163784123067661483269]

-- w20W8: m=6, g=28, K=140, S=224
def w20W8_a : Fin 6 → ℕ := ![34, 35, 1, 33, 36, 1]
def w20W8_d : Fin 6 → ℕ := ![2, 2, 38, 2, 2, 38]
def w20W8_w : Fin 6 → ℚ := ![(19262993561153534183676123461968073876704034029529229971163008923121 : ℚ) / 20694159184972669415410790892677700341430449975729907206244012198415, (9696993817131879687852832234892084796612398203009180286036334975511361009 : ℚ) / 20694159184972669415410790892677700341430449975729907206244012198415, (3529978994968423351805909949016821751587867030601607005675099575224203647537659 : ℚ) / 20694159184972669415410790892677700341430449975729907206244012198415, (19262983159798685327773823731087533898346516784197322462207064077809 : ℚ) / 20694159184972669415410790892677700341430449975729907206244012198415, (6464659137406575338529931605336832804692600298066241164255081878771398129 : ℚ) / 20694159184972669415410790892677700341430449975729907206244012198415, (3529980901036856842029841422737206625822153296818419866102304277747715921302011 : ℚ) / 20694159184972669415410790892677700341430449975729907206244012198415]

/-- **THEOREM 6 (MANDATORY BRUTAL DOUBLE FALSIFICATION — `3x - 1` + `8` EXPLICIT `r = 5, d_j ≥ 2`-ON-`E`
ODD/ODD `ℤ_{(2)}` RATIONAL `m`-CIRCUITS `W1..W8`)**:
Proves that our Wave 20 theorems CANNOT be proved without BOTH the `+1` sign AND integrality (`y_j ∈ ℕ^+`):
1. **`3x - 1` genuine integer cycles**:
   - `1`-circuit `{5, 7}` (`K = 2, S = 3, 2^3 < 3^2`);
   - `2`-circuit `{17, 25, 37, 55, 41, 61, 91}` (`K = 7, S = 11, 2^{11} < 3^7`);
2. **`8` explicit positive odd/odd `ℤ_{(2)}` rational `3x + 1` `m`-circuits (`W1..W8`)**, EVERY ONE
   satisfying `3^K < 2^S`, `7^K * 2^S ≤ 22^K`, `g ∣ gcd(S, K)`, **`r = K / g = 5`** (deep inside
   ALL our annihilated `r ≤ 36..68,070` zones!), AND **`d_j ≥ 2` on ALL expanding blocks**
   (simultaneously separating BOTH `δ = 1` AND `δ = 2` theorems!):
   - `W1`: `Gen(2, g = 4, r = 5)` vs Theorem 3 `r ≥ 37`;
   - `W2`: `Gen(3, g = 8, r = 5)` vs Theorem 3 `r ≥ 138`;
   - `W3`: `Gen(4, g = 14, r = 5)` vs Theorem 3 `r ≥ 65`;
   - `W4`: `Gen(5, g = 24, r = 5)` vs Theorem 3 `r ≥ 135`;
   - `W5`: `Gen(6, g = 40, r = 5)` vs Theorem 3 `r ≥ 420`;
   - `W6`: `Alt(8, g = 37, r = 5)` (`2`-spaced!) vs Theorem 3 `r ≥ 400`;
   - `W7`: `Q3(12, g = 60, r = 5)` (`3`-spaced!) vs Theorems 3 & 4 `r ≥ 50,982` & `r ≥ 68,071`;
   - `W8`: **`NP(2, 1) m = 6 (g = 28, r = 5)`** (GENUINELY NON-PERIODIC `a 0 ≠ a 3`, `(2, 1)` run-bounded!)
     vs Theorem 3 `r ≥ 161`! -/
theorem wave20_mandatory_double_falsification :
    -- (1) 3x - 1 genuine integer 1-circuit {5, 7} & 2-circuit {17, 25, 37, 55, 41, 61, 91}:
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2) ∧
     (3 * 17 - 1 = 2 * 25 ∧ 3 * 25 - 1 = 2 * 37 ∧ 3 * 37 - 1 = 2 * 55 ∧ 3 * 55 - 1 = 4 * 41 ∧
      3 * 41 - 1 = 2 * 61 ∧ 3 * 61 - 1 = 2 * 91 ∧ 3 * 91 - 1 = 16 * 17 ∧ 2 ^ 11 < 3 ^ 7)) ∧
    -- (2) W1: Gen(2, g=4, r=5, d_j >= 2 on E)
    (IsValidRationalMCircuitW20 w20W1_a w20W1_d w20W1_w ∧
      ∑ j : Fin 2, w20W1_a j = 20 ∧ ∑ j : Fin 2, (w20W1_a j + w20W1_d j) = 32 ∧
      3 ^ 20 < 2 ^ 32 ∧ 7 ^ 20 * 2 ^ 32 ≤ 22 ^ 20 ∧
      (∀ j : Fin 2, 2 ^ (w20W1_a j + w20W1_d j) ≤ 3 ^ w20W1_a j → 2 ≤ w20W1_d j)) ∧
    -- (3) W2: Gen(3, g=8, r=5, d_j >= 2 on E)
    (IsValidRationalMCircuitW20 w20W2_a w20W2_d w20W2_w ∧
      ∑ j : Fin 3, w20W2_a j = 40 ∧ ∑ j : Fin 3, (w20W2_a j + w20W2_d j) = 64 ∧
      3 ^ 40 < 2 ^ 64 ∧ 7 ^ 40 * 2 ^ 64 ≤ 22 ^ 40 ∧
      (∀ j : Fin 3, 2 ^ (w20W2_a j + w20W2_d j) ≤ 3 ^ w20W2_a j → 2 ≤ w20W2_d j)) ∧
    -- (4) W3: Gen(4, g=14, r=5, d_j >= 2 on E)
    (IsValidRationalMCircuitW20 w20W3_a w20W3_d w20W3_w ∧
      ∑ j : Fin 4, w20W3_a j = 70 ∧ ∑ j : Fin 4, (w20W3_a j + w20W3_d j) = 112 ∧
      3 ^ 70 < 2 ^ 112 ∧ 7 ^ 70 * 2 ^ 112 ≤ 22 ^ 70 ∧
      (∀ j : Fin 4, 2 ^ (w20W3_a j + w20W3_d j) ≤ 3 ^ w20W3_a j → 2 ≤ w20W3_d j)) ∧
    -- (5) W4: Gen(5, g=24, r=5, d_j >= 2 on E)
    (IsValidRationalMCircuitW20 w20W4_a w20W4_d w20W4_w ∧
      ∑ j : Fin 5, w20W4_a j = 120 ∧ ∑ j : Fin 5, (w20W4_a j + w20W4_d j) = 192 ∧
      3 ^ 120 < 2 ^ 192 ∧ 7 ^ 120 * 2 ^ 192 ≤ 22 ^ 120 ∧
      (∀ j : Fin 5, 2 ^ (w20W4_a j + w20W4_d j) ≤ 3 ^ w20W4_a j → 2 ≤ w20W4_d j)) ∧
    -- (6) W5: Gen(6, g=40, r=5, d_j >= 2 on E)
    (IsValidRationalMCircuitW20 w20W5_a w20W5_d w20W5_w ∧
      ∑ j : Fin 6, w20W5_a j = 200 ∧ ∑ j : Fin 6, (w20W5_a j + w20W5_d j) = 320 ∧
      3 ^ 200 < 2 ^ 320 ∧ 7 ^ 200 * 2 ^ 320 ≤ 22 ^ 200 ∧
      (∀ j : Fin 6, 2 ^ (w20W5_a j + w20W5_d j) ≤ 3 ^ w20W5_a j → 2 ≤ w20W5_d j)) ∧
    -- (7) W6: Alt(8, g=37, r=5, 2-spaced, d_j >= 2 on E)
    (IsValidRationalMCircuitW20 w20W6_a w20W6_d w20W6_w ∧
      ∑ j : Fin 8, w20W6_a j = 185 ∧ ∑ j : Fin 8, (w20W6_a j + w20W6_d j) = 296 ∧
      3 ^ 185 < 2 ^ 296 ∧ 7 ^ 185 * 2 ^ 296 ≤ 22 ^ 185 ∧
      (∀ j : Fin 8, j.1 % 2 ≠ 0 → 3 ^ w20W6_a j < 2 ^ (w20W6_a j + w20W6_d j)) ∧
      (∀ j : Fin 8, 2 ^ (w20W6_a j + w20W6_d j) ≤ 3 ^ w20W6_a j → 2 ≤ w20W6_d j)) ∧
    -- (8) W7: Q3(12, g=60, r=5, 3-spaced, d_j >= 2 on E)
    (IsValidRationalMCircuitW20 w20W7_a w20W7_d w20W7_w ∧
      ∑ j : Fin 12, w20W7_a j = 300 ∧ ∑ j : Fin 12, (w20W7_a j + w20W7_d j) = 480 ∧
      3 ^ 300 < 2 ^ 480 ∧ 7 ^ 300 * 2 ^ 480 ≤ 22 ^ 300 ∧
      (∀ j : Fin 12, j.1 % 3 ≠ 0 → 3 ^ w20W7_a j < 2 ^ (w20W7_a j + w20W7_d j)) ∧
      (∀ j : Fin 12, 2 ^ (w20W7_a j + w20W7_d j) ≤ 3 ^ w20W7_a j → 2 ≤ w20W7_d j)) ∧
    -- (9) W8: NP(2, 1) m=6, g=28, r=5 (genuinely non-periodic a 0 ≠ a 3, (2, 1) run-bounded, d_j >= 2 on E)
    (IsValidRationalMCircuitW20 w20W8_a w20W8_d w20W8_w ∧
      ∑ j : Fin 6, w20W8_a j = 140 ∧ ∑ j : Fin 6, (w20W8_a j + w20W8_d j) = 224 ∧
      3 ^ 140 < 2 ^ 224 ∧ 7 ^ 140 * 2 ^ 224 ≤ 22 ^ 140 ∧
      w20W8_a 0 ≠ w20W8_a 3 ∧
      (∀ i : Fin 6, ∃ t < 3, 3 ^ w20W8_a ⟨(i.1 + t) % 6, Nat.mod_lt _ (by decide)⟩ <
        2 ^ (w20W8_a ⟨(i.1 + t) % 6, Nat.mod_lt _ (by decide)⟩ + w20W8_d ⟨(i.1 + t) % 6, Nat.mod_lt _ (by decide)⟩)) ∧
      (∀ j : Fin 6, 2 ^ (w20W8_a j + w20W8_d j) ≤ 3 ^ w20W8_a j → 2 ≤ w20W8_d j)) := by
  have h3lt_58 : ∀ g : ℕ, 1 ≤ g → 3 ^ (5 * g) < 2 ^ (8 * g) := fun g hg => by
    rw [pow_mul, pow_mul]; exact Nat.pow_lt_pow_left (by decide : 3 ^ 5 < 2 ^ 8) (by omega)
  have h722_58 : ∀ g : ℕ, 7 ^ (5 * g) * 2 ^ (8 * g) ≤ 22 ^ (5 * g) := fun g => by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left (by decide : 7 ^ 5 * 2 ^ 8 ≤ 22 ^ 5) g
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w20W1_w],
      fun j => by fin_cases j <;> norm_num [w20W1_a, w20W1_d, w20W1_w]⟩,
      by decide, by decide, h3lt_58 4 (by decide), h722_58 4,
      fun j _ => by fin_cases j <;> decide⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w20W2_w],
      fun j => by fin_cases j <;> norm_num [w20W2_a, w20W2_d, w20W2_w]⟩,
      by decide, by decide, h3lt_58 8 (by decide), h722_58 8,
      fun j _ => by fin_cases j <;> decide⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w20W3_w],
      fun j => by fin_cases j <;> norm_num [w20W3_a, w20W3_d, w20W3_w]⟩,
      by decide, by decide, h3lt_58 14 (by decide), h722_58 14,
      fun j _ => by fin_cases j <;> decide⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w20W4_w],
      fun j => by fin_cases j <;> norm_num [w20W4_a, w20W4_d, w20W4_w]⟩,
      by decide, by decide, h3lt_58 24 (by decide), h722_58 24,
      fun j _ => by fin_cases j <;> decide⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w20W5_w],
      fun j => by fin_cases j <;> norm_num [w20W5_a, w20W5_d, w20W5_w]⟩,
      by decide, by decide,
      by rw [show (200 : ℕ) = 5 * 40 by rfl, show (320 : ℕ) = 8 * 40 by rfl]; exact h3lt_58 40 (by decide),
      by rw [show (200 : ℕ) = 5 * 40 by rfl, show (320 : ℕ) = 8 * 40 by rfl]; exact h722_58 40,
      fun j _ => by fin_cases j <;> decide⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w20W6_w],
      fun j => by fin_cases j <;> norm_num [w20W6_a, w20W6_d, w20W6_w]⟩,
      by decide, by decide,
      by rw [show (185 : ℕ) = 5 * 37 by rfl, show (296 : ℕ) = 8 * 37 by rfl]; exact h3lt_58 37 (by decide),
      by rw [show (185 : ℕ) = 5 * 37 by rfl, show (296 : ℕ) = 8 * 37 by rfl]; exact h722_58 37,
      fun j hj => by fin_cases j <;> simp [w20W6_a, w20W6_d] at hj ⊢,
      fun j _ => by fin_cases j <;> decide⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w20W7_w],
      fun j => by fin_cases j <;> norm_num [w20W7_a, w20W7_d, w20W7_w]⟩,
      by decide, by decide,
      by rw [show (300 : ℕ) = 5 * 60 by rfl, show (480 : ℕ) = 8 * 60 by rfl]; exact h3lt_58 60 (by decide),
      by rw [show (300 : ℕ) = 5 * 60 by rfl, show (480 : ℕ) = 8 * 60 by rfl]; exact h722_58 60,
      fun j hj => by fin_cases j <;> simp [w20W7_a, w20W7_d] at hj ⊢,
      fun j _ => by fin_cases j <;> decide⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w20W8_w],
      fun j => by fin_cases j <;> norm_num [w20W8_a, w20W8_d, w20W8_w]⟩,
      by decide, by decide, h3lt_58 28 (by decide), h722_58 28,
      by decide,
      fun i => by
        fin_cases i
        · exact ⟨2, by decide, by norm_num [w20W8_a, w20W8_d]⟩
        · exact ⟨1, by decide, by norm_num [w20W8_a, w20W8_d]⟩
        · exact ⟨0, by decide, by norm_num [w20W8_a, w20W8_d]⟩
        · exact ⟨2, by decide, by norm_num [w20W8_a, w20W8_d]⟩
        · exact ⟨1, by decide, by norm_num [w20W8_a, w20W8_d]⟩
        · exact ⟨0, by decide, by norm_num [w20W8_a, w20W8_d]⟩,
      fun j _ => by fin_cases j <;> decide⟩

/-- **CAPSTONE THEOREM 7 (`PHASE 25 PILLAR 2 WAVE 20 MASTER`)**:
Unifies the Universal Exact Propagated `-d_j`-Bonus Theorem (Theorem 1), the Propagated-Bonus
Fractional-Resonance `r`-Kill Law (Theorem 2), the 22 Unconditional Total `r`-Kills beyond
`K ≤ 10,017,560` (Theorem 3), the 6 Drop-Amplified `δ = 2` Super-Kills beyond `K ≤ 12,109,304`
(Theorem 4), the Universal ALL-`m ≥ 2` Exact `-G_j(x)`-Shifted Structural Freezing & Sharper
Monotonicity Theorem (Theorem 5), and Mandatory Brutal Double Falsification (`3x - 1` + `8`
explicit `r = 5, d_j ≥ 2`-on-`E` odd/odd `ℤ_{(2)}` witnesses, Theorem 6)! -/
theorem phase25_pillar2_wave20_propagated_drop_bonus_ten_million_r_kills_master :
    -- (1) Universal Exact Propagated `-d_j`-Bonus Theorem (δ = 1 unconditional):
    (∀ {m : ℕ} (c : W20GeneralMCircuitPos m), IsNontrivialMCircuitW20 c →
      let K := ∑ j : Fin m, c.a j
      let S := ∑ j : Fin m, (c.a j + c.d j)
      let x : ℝ := Real.log 3 / Real.log 2
      let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
      ∃ r0 : Fin m,
        let c' := rotateMCircuitW20 c r0.1
        let W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW20 c' k)
        (∀ k : Fin m, (c'.a k : ℝ) < x ^ (expandingPrefixCountW20 c' k) * L - geomSumW20 x (expandingPrefixCountW20 c' k)) ∧
        ((K : ℝ) < W_E * L - (W_E - (m : ℝ)) / (x - 1))) ∧
    -- (2) Flagship Unconditional (δ = 1) Total r-Kills (Gen 13 -> 10.01M, Q3 12 -> 3.05M, NP(2,1) 15 -> 7.51M):
    ((∀ c : W20GeneralMCircuitPos 13, IsNontrivialMCircuitW20 c →
      1076 ∣ ∑ j : Fin 13, (c.a j + c.d j) → 1076 ∣ ∑ j : Fin 13, c.a j → 9311 ≤ (∑ j : Fin 13, c.a j) / 1076) ∧
     (∀ c : W20GeneralMCircuitPos (3 * 4), IsNontrivialMCircuitW20 c → IsQSpacedExpandingW20 c →
      60 ∣ ∑ j : Fin (3 * 4), (c.a j + c.d j) → 60 ∣ ∑ j : Fin (3 * 4), c.a j → 50982 ≤ (∑ j : Fin (3 * 4), c.a j) / 60) ∧
     (∀ c : W20GeneralMCircuitPos 15, IsNontrivialMCircuitW20 c → IsRCExpandingRunBoundedW20 c 2 1 →
      529 ∣ ∑ j : Fin 15, (c.a j + c.d j) → 529 ∣ ∑ j : Fin 15, c.a j → 14198 ≤ (∑ j : Fin 15, c.a j) / 529)) ∧
    -- (3) Flagship Drop-Amplified (δ = 2) Super-Kills (Gen 13 -> 12.10M, Q3 12 -> 4.08M):
    ((∀ c : W20GeneralMCircuitPos 13, IsNontrivialMCircuitW20 c →
      (∀ j : Fin 13, j ∈ expandingSetW20 c → 2 ≤ c.d j) →
      1076 ∣ ∑ j : Fin 13, (c.a j + c.d j) → 1076 ∣ ∑ j : Fin 13, c.a j → 11255 ≤ (∑ j : Fin 13, c.a j) / 1076) ∧
     (∀ c : W20GeneralMCircuitPos (3 * 4), IsNontrivialMCircuitW20 c → IsQSpacedExpandingW20 c →
      (∀ j : Fin (3 * 4), j ∈ expandingSetW20 c → 2 ≤ c.d j) →
      60 ∣ ∑ j : Fin (3 * 4), (c.a j + c.d j) → 60 ∣ ∑ j : Fin (3 * 4), c.a j → 68071 ≤ (∑ j : Fin (3 * 4), c.a j) / 60)) ∧
    -- (4) Mandatory Double Falsification (3x - 1 + W1..W8):
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2) ∧
      IsValidRationalMCircuitW20 w20W1_a w20W1_d w20W1_w ∧
      IsValidRationalMCircuitW20 w20W7_a w20W7_d w20W7_w ∧
      IsValidRationalMCircuitW20 w20W8_a w20W8_d w20W8_w) := by
  have h22 := universal_propagated_bonus_twenty_two_flagship_r_kills
  have hd2 := universal_drop_amplified_delta_two_super_r_kills
  have hfal := wave20_mandatory_double_falsification
  refine ⟨?_, ⟨h22.2.2.2.2.2.2.2.2.2.2.1, h22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨hd2.2.1, hd2.2.2.2.2.1⟩, ⟨hfal.1.1, hfal.2.1.1, hfal.2.2.2.2.2.2.2.1.1, hfal.2.2.2.2.2.2.2.2.1⟩⟩
  intro m c hnt
  obtain ⟨r0, _, _, hpt, hglob, _⟩ :=
    universal_exact_propagated_drop_bonus_all_m_circuits (δ := 1) (by norm_num) c hnt (fun j _ => by exact_mod_cast c.hd_pos j)
  refine ⟨r0, fun k => by simpa only [one_mul] using hpt k, by simpa only [one_mul] using hglob⟩

end MandatoryDoubleFalsificationAndCapstone

end UniversalPropagatedDropBonusAllMCircuitsThreeMillionRKillsAndExactMinusDropFreezingZeroPNT
end
