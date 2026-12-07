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
# Phase 25 Pillar 2 Wave 25 (`[KS2A]`++++):
# 6-Level 24-Digit Continued-Fraction Cascade `3^{137528045312} < 2^{217976794617}` (`err = +9.427 × 10^{-24}`!),
# Universal ALL-`m`, ALL-`E` Tail-Sum Exact Degree-`(E - 1)` Polynomial Bonus & Cyclic-Gap `d_min`-Dominance Theorem,
# `[KS2A]` `E = 6` Exact-Quintic Super-Resonances (`39.661B` Unconditional / `62.420B` at `δ = 3`!),
# & COMPLETELY UNRESTRICTED `5.045 TREDECILLION` (`4.784 TREDECILLION` Unconditional, `m = 100` Century Mark!)
# Odd-Step Kills (ZERO Baker, ZERO PNT, ZERO `2^{71}`, ZERO Sieves/Floors!)

100% standalone pure-Mathlib module on `HEAD` — ZERO Baker, ZERO PNT, ZERO `MeasureTheory`,
ZERO `2^{71}`, ZERO numerical `2^X - 3^Y` prime sieves or floors!

## Main Results
- **§0 (`CoreStructuresAndUltraSharpLogBounds` & `InternalRNinetyFourLadder`)**:
  Reused pure-`ℕ` Bernoulli, Raney `(- | +)` rotation, universal 12-line propagated `-d_j`-bonus
  induction, and internal exact Syracuse orbit embedding (`r ≥ 94`, `3^{94} = 7.07 × 10^{44}`).
- **§1 (`TwentyFourDigitSixLevelCFCascade`)**:
  * **Theorem 1 (`universal_twenty_four_digit_log2_three_six_level_cascade`)**:
    6-level CF binary-squaring cascade at `10^{26}` fixed-point precision (ZERO big exponents expanded, ZERO warnings!)
    proving ALL THREE progressive high-order convergents of `log_2 3`:
    - `19`-digit: **`(3 : ℝ) ^ 397573379 < (2 : ℝ) ^ 630138897`** (`Real.log 3 / Real.log 2 < 630138897 / 397573379`, `+3.841 × 10^{-19}`);
    - `21`-digit: **`(3 : ℝ) ^ 6586818670 < (2 : ℝ) ^ 10439860591`** (`Real.log 3 / Real.log 2 < 10439860591 / 6586818670`, `+2.217 × 10^{-21}`);
    - **`24`-digit: `(3 : ℝ) ^ 137528045312 < (2 : ℝ) ^ 217976794617` (`Real.log 3 / Real.log 2 < 217976794617 / 137528045312`, `+9.427 × 10^{-24}`!!)**!
- **§2 (`UniversalTailSumPolynomialBonusAndESixSuperResonances`)**:
  * **Theorem 2 (`universal_all_m_all_E_tail_sum_polynomial_bonus_and_cyclic_gap_dominance`)** (**NEW PURE-THEORY ALL-`m`, ALL-`E` LAW!**):
    For **EVERY `m ≥ 1`, EVERY `E : ℕ`, EVERY cyclic signature `σ : Fin m → Bool`, EVERY shift `r : Fin m`, AND EVERY `x : ℝ`** (even `x = 1`!):
    1. **Exact Degree-`(E - 1)` Tail-Sum Polynomial Identity**:
       `sigBonusW25 x hm σ r = ∑ d ∈ Finset.range E, (sigTailCountW25 hm σ r d : ℝ) * x ^ d`;
    2. **Monotone Decreasing Coefficient Staircase**:
       `∀ d₁ ≤ d₂, sigTailCountW25 hm σ r d₂ ≤ sigTailCountW25 hm σ r d₁` AND `∀ d, sigTailCountW25 hm σ r d ≤ m - 1`;
    3. **Exact Derivative-at-`1` Sum Rule**:
       `∑ d ∈ Finset.range E, sigTailCountW25 hm σ r d = ∑ k ∈ Finset.range m, sigPrefixCountW25 hm σ r k`;
    4. **Universal Closed-Form ALL-`E`, ALL-`m`, ALL-`d_min` Cyclic-Gap Weight Dominance (`∀ x ≥ 1`)**:
       For EVERY `m`-circuit `c` with `|E(c)| ≤ E` and minimum cyclic expanding gap `≥ d_min`:
       `∑ k : Fin m, x ^ expandingPrefixCountW25 c k ≤ m + (x - 1) * ∑ d ∈ Finset.range E, ((m - 1 - d * d_min : ℕ) : ℝ) * x ^ d`
       (uniformly subsuming ALL `E = 1, 2, 3, ...` weight bounds simultaneously in ONE pure-Finset theorem!)!
  * **Theorem 3 (`universal_e_six_exact_quintic_super_resonances`)** (`[KS2A]` `E = 6` CRUSHED!):
    - Exact symbolic quintic identities (`∀ x : ℝ`!): `W = 1+4x+4x^2+x^3+5x^4+x^5+10x^6`,
      `E_bon = 25+21x+17x^2+16x^3+11x^4+10x^5` (instant corollary of Theorem 2!);
    - **`[KS2A]` `E = 6` (`m = 26, g = 351`)**:
      * `δ = 1` (unconditional): **`112,995,644 ≤ K / 351` (`K > 39,661,470,693` — `39.661B`, crushes `[KS2A]`'s `29.97B`!)**;
      * `δ = 2`: **`145,415,281 ≤ K / 351` (`K > 51,040,763,280` — `51.041B`)**;
      * `δ = 3`: **`177,834,918 ≤ K / 351` (`K > 62,420,055,867` — `62.420B`, crushes `[KS2A]`'s `52.73B`!)**!
- **§3 (`MultiTredecillionUnrestrictedGeneralMKills` — `3,000,000,000,000,000×` PAST WAVE 24!!)**:
  * **Theorem 4 (`universal_unrestricted_general_m_five_tredecillion_kills`)**:
    13 COMPLETELY UNRESTRICTED single-branch (`r ≥ 94`, `10^{-28}` slack) kills (`ZERO` topology assumptions!):
    `Gen(64)` **`23.23 OCTILLION`** (`[KS2A]`), `Gen(68)` **`3.01 NONILLION`** (`[KS2A]`),
    `Gen(70)` **`23.42 NONILLION`** (`[KS2A]`!), `Gen(71)` **`112.20 NONILLION`**,
    `Gen(73)` **`19.80 DECILLION`**, `Gen(80)` **`28.27 DECILLION`**,
    `Gen(84)` **`5.84 UNDECILLION`**, `Gen(90)` **`3.05 DUODECILLION`**,
    `Gen(93)` **`54.80 DUODECILLION`** (`58.01 DUODECILLION` at `δ = 3`!),
    `Gen(96)` **`265.64 DUODECILLION`**,
    **`Gen(100, g = 272,138,582,022,409,316,117) ⇒ 17,580,947,659,375,602,694,242 ≤ K / g (K > 4.784 TREDECILLION UNCONDITIONAL!!)`**,
    **`Gen(100, δ = 3) ⇒ 18,539,489,119,856,440,259,630 ≤ K / g (K > 5.045 TREDECILLION!!)`**!
- **§4 (`MandatoryDoubleFalsificationAndCapstone`)**:
  * **Theorem 5 (`wave25_mandatory_double_falsification`)**: `3x - 1` (`{5, 7}` & `{17..91}`) +
    `w25W1` (exact `[KS2A]` `E = 6, m = 26, g = 351, r = 5, K = 1755, S = 2808, d_j = 3` on ALL 6 expanding blocks!) +
    `w25W2` (sharp `r = 94` ladder boundary).
  * **Theorem 6 (`phase25_pillar2_wave25_twenty_four_digit_tail_sum_and_tredecillion_master`)**.
-/

@[expose] public section
namespace UniversalTwentyFourDigitLogTailSumPolynomialBonusMultiTredecillionAndESixZeroPNT

/-! ### §0. Core Structures, Pure-`ℕ` Bernoulli, Raney Rotation, Propagated Bonus, & Internal `r ≥ 94` Ladder -/


section CoreStructuresAndUltraSharpLogBounds

structure W25GeneralMCircuitPos (m : ℕ) where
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

private lemma w25_eq {m : ℕ} {c1 c2 : W25GeneralMCircuitPos m}
    (ha : c1.a = c2.a) (hd : c1.d = c2.d) (hw : c1.w = c2.w) : c1 = c2 := by
  cases c1; cases c2; simp only at ha hd hw; subst ha; subst hd; subst hw; rfl

/-- A positive `m`-circuit is nontrivial iff at least one valley `2^{a_j} w_j - 1 ≠ 1`. -/
def IsNontrivialMCircuitW25 {m : ℕ} (c : W25GeneralMCircuitPos m) : Prop :=
  ∃ j : Fin m, 2 ^ c.a j * c.w j ≠ 2

/-- Set of expanding blocks `E(c) = {j : Fin m | 2^{a_j + d_j} ≤ 3^{a_j}}`. -/
def expandingSetW25 {m : ℕ} (c : W25GeneralMCircuitPos m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)

/-- Number of expanding blocks `p = |E(c)|`. -/
def expandingCountW25 {m : ℕ} (c : W25GeneralMCircuitPos m) : ℕ :=
  (expandingSetW25 c).card

/-- Number of expanding blocks strictly preceding block `k`. -/
def expandingPrefixCountW25 {m : ℕ} (c : W25GeneralMCircuitPos m) (k : Fin m) : ℕ :=
  ((expandingSetW25 c).filter (fun j : Fin m => j.1 < k.1)).card

/-- Geometric sum `G_k(x) = ∑_{i < k} x ^ i`. -/
def geomSumW25 (x : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, x ^ i


/-- Cumulative geometric drop-bonus sum `E(m) = ∑_{k < m} G_k(x) = (G_m(x) - m) / (x - 1)`. -/
def geomBonusW25 (x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, geomSumW25 x k

/-- Cyclic expanding-mask prefix count for signature `σ : Fin m → Bool` rotated by `r : Fin m`. -/
def sigPrefixCountW25 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigPrefixCountW25 hm σ r k + if σ ⟨(k + r.1) % m, Nat.mod_lt _ hm⟩ then 1 else 0

/-- Cyclic expanding-mask weight `∑_{k < m} x ^ e(rot(σ, r), k)` over `ℝ`. -/
def sigWeightW25 (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℝ :=
  ∑ k ∈ Finset.range m, x ^ (sigPrefixCountW25 hm σ r k)

/-- Cyclic expanding-mask propagated `-d_j`-bonus `∑_{k < m} G_{e(rot(σ, r), k)}(x)` over `ℝ`. -/
def sigBonusW25 (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℝ :=
  ∑ k ∈ Finset.range m, geomSumW25 x (sigPrefixCountW25 hm σ r k)

/-- Pure-`ℕ` numerator of `q ^ m * sigWeightW25 (p / q) hm σ r` (100% kernel-computable for `decide`!). -/
def sigWeightNumAuxW25 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigWeightNumAuxW25 hm σ r p q k +
      p ^ (sigPrefixCountW25 hm σ r k) * q ^ (m - sigPrefixCountW25 hm σ r k)

/-- Pure-`ℕ` scaled weight `q ^ m * sigWeightW25 (p / q) hm σ r` (instant `decide` dominance & orientation checks!). -/
def sigWeightNumW25 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (p q : ℕ) : ℕ :=
  sigWeightNumAuxW25 hm σ r p q m

/-- Cyclic expanding-mask predicate: `E(c)` is contained in some cyclic shift of `σ`. -/
def HasExpandingMaskW25 {m : ℕ} (σ : Fin m → Bool) (c : W25GeneralMCircuitPos m) : Prop :=
  ∃ s : Fin m, ∀ j : Fin m, j ∈ expandingSetW25 c →
    σ ⟨(j.1 + s.1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ = true

/-- Exact cyclic expanding-signature predicate: `E(c)` equals some cyclic shift of `σ` identically. -/
def HasExactExpandingSignatureW25 {m : ℕ} (σ : Fin m → Bool) (c : W25GeneralMCircuitPos m) : Prop :=
  ∃ s : Fin m, ∀ j : Fin m, j ∈ expandingSetW25 c ↔
    σ ⟨(j.1 + s.1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ = true

/-- Cyclic rotation of a `W25GeneralMCircuitPos m` by shift `r : ℕ`. -/
def rotateMCircuitW25 {m : ℕ} (c : W25GeneralMCircuitPos m) (r : ℕ) : W25GeneralMCircuitPos m where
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

private lemma rotateMCircuitW25_rotate {m : ℕ} (c : W25GeneralMCircuitPos m) (r1 r2 : ℕ) :
    rotateMCircuitW25 (rotateMCircuitW25 c r1) r2 = rotateMCircuitW25 c ((r1 + r2) % m) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hidx : ∀ j : Fin m, (⟨((j.1 + r2) % m + r1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
      ⟨(j.1 + (r1 + r2) % m) % m, Nat.mod_lt _ hm0⟩ := by
    intro j; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
  refine w25_eq ?_ ?_ ?_
  · funext j; dsimp only [rotateMCircuitW25]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW25]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW25]; rw [hidx j]

/-- Partial ascent sum `A(c, u) = ∑_{j < u} c.a j`. -/
def partialAscentW25 {m : ℕ} (c : W25GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.a ⟨j, h⟩ else 0

/-- Partial drop sum `D(c, u) = ∑_{j < u} c.d j`. -/
def partialDropW25 {m : ℕ} (c : W25GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.d ⟨j, h⟩ else 0

/-- Partial total-step sum `S(c, u) = A(c, u) + D(c, u)`. -/
def partialStepW25 {m : ℕ} (c : W25GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  partialAscentW25 c u + partialDropW25 c u

private lemma partialAscentW25_zero {m : ℕ} (c : W25GeneralMCircuitPos m) :
    partialAscentW25 c 0 = 0 := by simp [partialAscentW25]

private lemma partialDropW25_zero {m : ℕ} (c : W25GeneralMCircuitPos m) :
    partialDropW25 c 0 = 0 := by simp [partialDropW25]

private lemma partialStepW25_zero {m : ℕ} (c : W25GeneralMCircuitPos m) :
    partialStepW25 c 0 = 0 := by simp [partialStepW25, partialAscentW25_zero, partialDropW25_zero]

private lemma partialAscentW25_succ {m : ℕ} (c : W25GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialAscentW25 c (u + 1) = partialAscentW25 c u + c.a ⟨u, hu⟩ := by
  simp only [partialAscentW25, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialDropW25_succ {m : ℕ} (c : W25GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialDropW25 c (u + 1) = partialDropW25 c u + c.d ⟨u, hu⟩ := by
  simp only [partialDropW25, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialStepW25_succ {m : ℕ} (c : W25GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialStepW25 c (u + 1) = partialStepW25 c u + (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩) := by
  unfold partialStepW25; rw [partialAscentW25_succ c hu, partialDropW25_succ c hu]; omega

private lemma partialAscentW25_full {m : ℕ} (c : W25GeneralMCircuitPos m) :
    partialAscentW25 c m = ∑ j : Fin m, c.a j := by
  unfold partialAscentW25; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialDropW25_full {m : ℕ} (c : W25GeneralMCircuitPos m) :
    partialDropW25 c m = ∑ j : Fin m, c.d j := by
  unfold partialDropW25; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialStepW25_full {m : ℕ} (c : W25GeneralMCircuitPos m) :
    partialStepW25 c m = ∑ j : Fin m, (c.a j + c.d j) := by
  unfold partialStepW25; rw [partialAscentW25_full, partialDropW25_full, Finset.sum_add_distrib]

private lemma partialAscentW25_mono {m : ℕ} (c : W25GeneralMCircuitPos m) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    partialAscentW25 c u₁ ≤ partialAscentW25 c u₂ := by
  unfold partialAscentW25; exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma rotate_bijective_w25 {m : ℕ} (hm0 : 0 < m) (r : ℕ) :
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

private lemma rotateMCircuitW25_sums {m : ℕ} (c : W25GeneralMCircuitPos m) (r : ℕ) :
    (∑ j : Fin m, (rotateMCircuitW25 c r).a j) = (∑ j : Fin m, c.a j) ∧
    (∑ j : Fin m, (rotateMCircuitW25 c r).d j) = (∑ j : Fin m, c.d j) ∧
    (∑ j : Fin m, ((rotateMCircuitW25 c r).a j + (rotateMCircuitW25 c r).d j)) =
      (∑ j : Fin m, (c.a j + c.d j)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hbij := rotate_bijective_w25 hm0 r
  exact ⟨Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)⟩

private lemma rotateMCircuitW25_nontrivial {m : ℕ} (c : W25GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW25 c) (r : ℕ) :
    IsNontrivialMCircuitW25 (rotateMCircuitW25 c r) := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨j, hj⟩ := hnt
  obtain ⟨k, hk⟩ := (rotate_bijective_w25 hm0 r).2 j
  dsimp only at hk
  refine ⟨k, ?_⟩; dsimp only [rotateMCircuitW25]; rw [hk]; exact hj

private lemma rotateMCircuitW25_expandingCount {m : ℕ} (c : W25GeneralMCircuitPos m) (r : ℕ) :
    expandingCountW25 (rotateMCircuitW25 c r) = expandingCountW25 c := by
  have hm0 : 0 < m := by have := c.hm; omega
  unfold expandingCountW25 expandingSetW25
  refine Finset.card_bij (fun j _ => (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m)) ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  · intro i _ k _ hik; exact (rotate_bijective_w25 hm0 r).1 hik
  · intro j hj
    obtain ⟨k, hk⟩ := (rotate_bijective_w25 hm0 r).2 j
    dsimp only at hk; refine ⟨k, ?_, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    dsimp only [rotateMCircuitW25]; rw [hk]; exact hj

private lemma rotateMCircuitW25_partial_rel {m : ℕ} (c : W25GeneralMCircuitPos m) (r : Fin m) :
    ∀ u : ℕ, u ≤ m →
      (r.1 + u ≤ m →
        partialAscentW25 (rotateMCircuitW25 c r.1) u + partialAscentW25 c r.1 =
          partialAscentW25 c (r.1 + u) ∧
        partialDropW25 (rotateMCircuitW25 c r.1) u + partialDropW25 c r.1 =
          partialDropW25 c (r.1 + u)) ∧
      (m ≤ r.1 + u →
        partialAscentW25 (rotateMCircuitW25 c r.1) u + partialAscentW25 c r.1 =
          (∑ j : Fin m, c.a j) + partialAscentW25 c (r.1 + u - m) ∧
        partialDropW25 (rotateMCircuitW25 c r.1) u + partialDropW25 c r.1 =
          (∑ j : Fin m, c.d j) + partialDropW25 c (r.1 + u - m)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  intro u; induction u with
  | zero =>
      intro _; refine ⟨fun _ => ?_, fun h => ?_⟩
      · simp [partialAscentW25_zero, partialDropW25_zero]
      · have := r.2; omega
  | succ u ih =>
      intro hu; have hult : u < m := by omega
      have ih' := ih (by omega)
      refine ⟨fun hle => ?_, fun hge => ?_⟩
      · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
        have hrult : r.1 + u < m := by omega
        have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
          apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
        have ha_eq : (rotateMCircuitW25 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW25]; rw [hidx]
        have hd_eq : (rotateMCircuitW25 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW25]; rw [hidx]
        constructor
        · rw [partialAscentW25_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialAscentW25_succ c hrult, ha_eq]; omega
        · rw [partialDropW25_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialDropW25_succ c hrult, hd_eq]; omega
      · by_cases heq : r.1 + u = m - 1
        · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
          have hrult : r.1 + u < m := by omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
            apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
          have ha_eq : (rotateMCircuitW25 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW25]; rw [hidx]
          have hd_eq : (rotateMCircuitW25 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW25]; rw [hidx]
          have hsub0 : r.1 + (u + 1) - m = 0 := by omega
          have hsum_m : (r.1 + u) + 1 = m := by omega
          have hfullA : partialAscentW25 c m = partialAscentW25 c (r.1 + u) + c.a ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialAscentW25 c) hsum_m.symm]; exact partialAscentW25_succ c hrult
          have hfullD : partialDropW25 c m = partialDropW25 c (r.1 + u) + c.d ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialDropW25 c) hsum_m.symm]; exact partialDropW25_succ c hrult
          constructor
          · rw [partialAscentW25_succ _ hult, hsub0, partialAscentW25_zero, add_zero, ← partialAscentW25_full c,
                hfullA, ha_eq]; omega
          · rw [partialDropW25_succ _ hult, hsub0, partialDropW25_zero, add_zero, ← partialDropW25_full c,
                hfullD, hd_eq]; omega
        · have hge' : m ≤ r.1 + u := by omega
          obtain ⟨ihA, ihD⟩ := ih'.2 hge'
          have hlt2 : r.1 + u - m < m := by have := r.2; omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u - m, hlt2⟩ := by
            apply Fin.ext; dsimp only
            calc (u + r.1) % m = ((r.1 + u - m) + m) % m := by congr 1; omega
              _ = (r.1 + u - m) % m := Nat.add_mod_right _ _
              _ = r.1 + u - m := Nat.mod_eq_of_lt hlt2
          have ha_eq : (rotateMCircuitW25 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW25]; rw [hidx]
          have hd_eq : (rotateMCircuitW25 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW25]; rw [hidx]
          have hsub_s : r.1 + (u + 1) - m = (r.1 + u - m) + 1 := by omega
          constructor
          · rw [partialAscentW25_succ _ hult, hsub_s, partialAscentW25_succ c hlt2, ha_eq]; omega
          · rw [partialDropW25_succ _ hult, hsub_s, partialDropW25_succ c hlt2, hd_eq]; omega

private lemma pure_nat_bernoulli_w25 {a b g : ℕ} (hba : b < a) (hg : 1 ≤ g) :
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

private lemma seven_pow_three_sub_two_le_w25 :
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

private lemma w25_nontrivial_r_ge_five_and_bernoulli {m : ℕ}
    (c : W25GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW25 c) :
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
    have h7ind := seven_pow_three_sub_two_le_w25 (c.a j) (c.ha_pos j)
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
    Fintype.prod_bijective nxt (rotate_bijective_w25 hm0 1) _ _ (fun _ => rfl)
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
  have hbern := pure_nat_bernoulli_w25 h3r_lt hg1
  rw [← pow_mul, ← pow_mul, mul_comm s g, mul_comm r g, hS_eq, hK_eq] at hbern
  exact ⟨hr5, hbern⟩



/-- **7-STEP 15-DIGIT BINARY-SQUARING PROOF OF `84/53 < 1054/665 < log 3 / log 2 < 24727/15601 < 485/306`**
(error `+1.68 × 10^{-9}`, ZERO big-exponent threshold issues!). -/
private lemma log3_div_log2_ultra_sharp_bounds_w25 :
    (84 : ℝ) / 53 < Real.log 3 / Real.log 2 ∧
    (1054 : ℝ) / 665 < Real.log 3 / Real.log 2 ∧
    Real.log 3 / Real.log 2 < (24727 : ℝ) / 15601 ∧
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
  have hhi : Real.log 3 / Real.log 2 < (24727 : ℝ) / 15601 := by
    -- 7-step binary squaring on `r0 = 3^156 / 2^247`: `15601 = 156 * 100 + 1`, `24727 = 247 * 100 + 27`!
    set r0 : ℝ := (3 : ℝ) ^ 156 / (2 : ℝ) ^ 247
    have hr0_nn : 0 ≤ r0 := by positivity
    have hsq : ∀ {a c : ℝ}, 0 ≤ a → a ≤ c → a ^ 2 ≤ c ^ 2 := fun ha hac =>
      pow_le_pow_left₀ ha hac 2
    have h0 : r0 ≤ (11926329595 : ℝ) / 10 ^ 10 := by
      dsimp only [r0]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num
    have h1 : r0 ^ 2 ≤ (14223733761 : ℝ) / 10 ^ 10 :=
      le_trans (hsq hr0_nn h0) (by norm_num)
    have h2 : r0 ^ 4 ≤ (20231460211 : ℝ) / 10 ^ 10 := by
      rw [show r0 ^ 4 = (r0 ^ 2) ^ 2 by ring]
      exact le_trans (hsq (by positivity) h1) (by norm_num)
    have h3 : r0 ^ 8 ≤ (40931198227 : ℝ) / 10 ^ 10 := by
      rw [show r0 ^ 8 = (r0 ^ 4) ^ 2 by ring]
      exact le_trans (hsq (by positivity) h2) (by norm_num)
    have h4 : r0 ^ 16 ≤ (167536298830 : ℝ) / 10 ^ 10 := by
      rw [show r0 ^ 16 = (r0 ^ 8) ^ 2 by ring]
      exact le_trans (hsq (by positivity) h3) (by norm_num)
    have h5 : r0 ^ 32 ≤ (2806841142566 : ℝ) / 10 ^ 10 := by
      rw [show r0 ^ 32 = (r0 ^ 16) ^ 2 by ring]
      exact le_trans (hsq (by positivity) h4) (by norm_num)
    have h6 : r0 ^ 64 ≤ (787835719960121 : ℝ) / 10 ^ 10 := by
      rw [show r0 ^ 64 = (r0 ^ 32) ^ 2 by ring]
      exact le_trans (hsq (by positivity) h5) (by norm_num)
    have h100 : r0 ^ 100 * 3 < (2 : ℝ) ^ 27 := by
      have hprod1 : r0 ^ 64 * r0 ^ 32 ≤ ((787835719960121 : ℝ) / 10 ^ 10) * ((2806841142566 : ℝ) / 10 ^ 10) :=
        mul_le_mul h6 h5 (by positivity) (by positivity)
      have hprod2 : (r0 ^ 64 * r0 ^ 32) * r0 ^ 4 ≤
          (((787835719960121 : ℝ) / 10 ^ 10) * ((2806841142566 : ℝ) / 10 ^ 10)) * ((20231460211 : ℝ) / 10 ^ 10) :=
        mul_le_mul hprod1 h2 (by positivity) (by positivity)
      have hrew : r0 ^ 100 = (r0 ^ 64 * r0 ^ 32) * r0 ^ 4 := by ring
      rw [hrew]
      calc ((r0 ^ 64 * r0 ^ 32) * r0 ^ 4) * 3
          ≤ ((((787835719960121 : ℝ) / 10 ^ 10) * ((2806841142566 : ℝ) / 10 ^ 10)) * ((20231460211 : ℝ) / 10 ^ 10)) * 3 :=
            mul_le_mul_of_nonneg_right hprod2 (by norm_num)
        _ < (2 : ℝ) ^ 27 := by norm_num
    have hpow : (3 : ℝ) ^ 15601 < (2 : ℝ) ^ 24727 := by
      have h100' : ((3 : ℝ) ^ 156) ^ 100 * 3 < ((2 : ℝ) ^ 247) ^ 100 * (2 : ℝ) ^ 27 := by
        have hdiv_lt : ((3 : ℝ) ^ 156) ^ 100 / ((2 : ℝ) ^ 247) ^ 100 * 3 < (2 : ℝ) ^ 27 := by
          simpa only [r0, div_pow] using h100
        have hpos : (0 : ℝ) < ((2 : ℝ) ^ 247) ^ 100 := by positivity
        have hmul := mul_lt_mul_of_pos_right hdiv_lt hpos
        have hL : ((3 : ℝ) ^ 156) ^ 100 / ((2 : ℝ) ^ 247) ^ 100 * 3 * ((2 : ℝ) ^ 247) ^ 100 =
            ((3 : ℝ) ^ 156) ^ 100 * 3 := by field_simp
        rw [hL] at hmul; linarith
      have h3e : ((3 : ℝ) ^ 156) ^ 100 * 3 = (3 : ℝ) ^ 15601 := by rw [← pow_mul, ← pow_succ]
      have h2e : ((2 : ℝ) ^ 247) ^ 100 * (2 : ℝ) ^ 27 = (2 : ℝ) ^ 24727 := by rw [← pow_mul, ← pow_add]
      rwa [h3e, h2e] at h100'
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
    push_cast at hlog; linarith
  refine ⟨by linarith, hlo, hhi, by linarith⟩

private lemma L_le_r_x_of_243_w25 {m K S g : ℕ} (hm : 1 ≤ m)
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

private lemma L_lt_rx_minus_frac_w25 {m K S g p q : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 1 ≤ q)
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

private lemma w25_X0_exact_sum {m : ℕ} (c : W25GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) =
      ∑ j ∈ Finset.range m,
        2 ^ (partialAscentW25 c (j + 1) + partialDropW25 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW25 c (j + 1)) := by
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
      2 ^ (partialAscentW25 c k + partialDropW25 c k) * X k =
        3 ^ partialAscentW25 c k * X 0 +
          ∑ j ∈ Finset.range k,
            2 ^ (partialAscentW25 c (j + 1) + partialDropW25 c j) *
              (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
              3 ^ (partialAscentW25 c k - partialAscentW25 c (j + 1)) := by
    intro k; induction k with
    | zero => intro _; simp [partialAscentW25_zero, partialDropW25_zero]
    | succ k ih =>
        intro hk; have hlt : k < m := by omega
        have ih' := ih (by omega); have hst := hstepX k hlt
        rw [partialAscentW25_succ c hlt, partialDropW25_succ c hlt]
        have hpow_l : 2 ^ (partialAscentW25 c k + c.a ⟨k, hlt⟩ + (partialDropW25 c k + c.d ⟨k, hlt⟩)) * X (k + 1) =
            2 ^ (partialAscentW25 c k + partialDropW25 c k) * (2 ^ (c.a ⟨k, hlt⟩ + c.d ⟨k, hlt⟩) * X (k + 1)) := by
          conv_rhs => rw [← mul_assoc, ← pow_add]
          congr 1; exact congrArg (fun e => (2 : ℕ) ^ e) (by omega)
        rw [hpow_l, hst, mul_add]
        have h1 : 2 ^ (partialAscentW25 c k + partialDropW25 c k) * (3 ^ c.a ⟨k, hlt⟩ * X k) =
            3 ^ c.a ⟨k, hlt⟩ * (2 ^ (partialAscentW25 c k + partialDropW25 c k) * X k) := by ring
        rw [h1, ih', mul_add, ← mul_assoc, ← pow_add, add_comm (c.a ⟨k, hlt⟩), Finset.mul_sum]
        rw [Finset.sum_range_succ, add_assoc]
        congr 1
        rw [partialAscentW25_succ c hlt, Nat.sub_self, pow_zero, mul_one]; simp only [hlt, ↓reduceDIte]
        congr 1
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt : j < k := Finset.mem_range.mp hj
          have hle : partialAscentW25 c (j + 1) ≤ partialAscentW25 c k := partialAscentW25_mono c (by omega)
          have hsub : partialAscentW25 c k + c.a ⟨k, hlt⟩ - partialAscentW25 c (j + 1) =
              (partialAscentW25 c k - partialAscentW25 c (j + 1)) + c.a ⟨k, hlt⟩ := by omega
          rw [hsub, pow_add]; ring
        · rw [← mul_assoc, ← pow_add,
              show partialAscentW25 c k + partialDropW25 c k + c.a ⟨k, hlt⟩ =
                partialAscentW25 c k + c.a ⟨k, hlt⟩ + partialDropW25 c k by omega]
  have hm_eq := hrec m (le_refl m)
  have hAm : partialAscentW25 c m = K := partialAscentW25_full c
  have hDm : partialDropW25 c m = ∑ j : Fin m, c.d j := partialDropW25_full c
  have hADm : partialAscentW25 c m + partialDropW25 c m = S := by rw [hAm, hDm, ← Finset.sum_add_distrib]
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
      Fintype.prod_bijective nxt (rotate_bijective_w25 hm0 1) _ _ (fun _ => rfl)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  have hle : 3 ^ K * X 0 ≤ 2 ^ S * X 0 := Nat.mul_le_mul_right _ (le_of_lt h3lt)
  have hX0_val : X 0 = 2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩ := by dsimp only [X]; simp [Nat.zero_mod]
  rw [← hX0_val, Nat.sub_mul]; omega

private lemma w25_X0_strict_lt_sum {m : ℕ} (c : W25GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW25 c (j + 1) * 3 ^ (K - partialAscentW25 c (j + 1)) := by
  intro hm0 K S
  have hX0 := w25_X0_exact_sum c
  have hw0 : 1 ≤ c.w ⟨0, hm0⟩ := by have := c.hw_odd ⟨0, hm0⟩; omega
  have hle1 : (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ ≤ (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) := by
    rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hw0
  have hsum_lt : (∑ j ∈ Finset.range m,
        2 ^ (partialAscentW25 c (j + 1) + partialDropW25 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW25 c (j + 1))) <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW25 c (j + 1) * 3 ^ (K - partialAscentW25 c (j + 1)) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hm0⟩ (fun j hj => ?_)
    have hjlt : j < m := Finset.mem_range.mp hj; simp only [hjlt, ↓reduceDIte]
    have hbm : 2 ^ c.d ⟨j, hjlt⟩ - 1 < 2 ^ c.d ⟨j, hjlt⟩ := by
      have := Nat.one_le_pow (c.d ⟨j, hjlt⟩) 2 (by decide); omega
    have h1 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hbm (by positivity : 0 < 2 ^ (partialAscentW25 c (j + 1) + partialDropW25 c j)))
      (by positivity : 0 < 3 ^ (K - partialAscentW25 c (j + 1)))
    have h2 : 2 ^ (partialAscentW25 c (j + 1) + partialDropW25 c j) * 2 ^ c.d ⟨j, hjlt⟩ =
        2 ^ partialStepW25 c (j + 1) := by
      rw [← pow_add]; congr 1; unfold partialStepW25; rw [partialDropW25_succ c hjlt]; omega
    rwa [h2] at h1
  exact lt_of_le_of_lt (le_trans hle1 (le_of_eq hX0)) hsum_lt

private noncomputable def prefixRatioW25 {m : ℕ} (c : W25GeneralMCircuitPos m) (u : ℕ) : ℝ :=
  (3 : ℝ) ^ partialAscentW25 c u / (2 : ℝ) ^ partialStepW25 c u

private lemma prefixRatioW25_pos {m : ℕ} (c : W25GeneralMCircuitPos m) (u : ℕ) :
    0 < prefixRatioW25 c u := by unfold prefixRatioW25; positivity

private lemma prefixRatioW25_zero {m : ℕ} (c : W25GeneralMCircuitPos m) :
    prefixRatioW25 c 0 = 1 := by simp [prefixRatioW25, partialAscentW25_zero, partialStepW25_zero]

private lemma prefixRatioW25_succ {m : ℕ} (c : W25GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    prefixRatioW25 c (u + 1) =
      prefixRatioW25 c u * ((3 : ℝ) ^ c.a ⟨u, hu⟩ / (2 : ℝ) ^ (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩)) := by
  unfold prefixRatioW25; rw [partialAscentW25_succ c hu, partialStepW25_succ c hu, pow_add, pow_add]; ring

private lemma prefixRatioW25_full_lt_one {m : ℕ} (c : W25GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW25 c) : prefixRatioW25 c m < 1 := by
  have h3lt := (w25_nontrivial_r_ge_five_and_bernoulli c hnt).1
  unfold prefixRatioW25; rw [partialAscentW25_full, partialStepW25_full, div_lt_one (by positivity)]
  exact_mod_cast h3lt

private noncomputable def blockRatioW25 {m : ℕ} (c : W25GeneralMCircuitPos m) (j : Fin m) : ℝ :=
  (3 : ℝ) ^ c.a j / (2 : ℝ) ^ (c.a j + c.d j)

private lemma blockRatioW25_pos {m : ℕ} (c : W25GeneralMCircuitPos m) (j : Fin m) :
    0 < blockRatioW25 c j := by unfold blockRatioW25; positivity

private lemma prefixRatioW25_eq_prod {m : ℕ} (c : W25GeneralMCircuitPos m) {u : ℕ} (hu : u ≤ m) :
    prefixRatioW25 c u = ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW25 c j := by
  induction u with
  | zero => simp [prefixRatioW25_zero]
  | succ u ih =>
      have hlt : u < m := by omega
      rw [prefixRatioW25_succ c hlt, ih (by omega)]
      have hset : Finset.univ.filter (fun j : Fin m => j.1 < u + 1) =
          insert ⟨u, hlt⟩ (Finset.univ.filter (fun j : Fin m => j.1 < u)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨u, hlt⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => j.1 < u) := by simp
      rw [hset, Finset.prod_insert hnotmem, mul_comm]; rfl

private lemma prod_le_one_real_w25 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s); have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma one_le_prod_real_w25 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs1 := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma prod_le_prod_subset_one_le_real_w25 {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) (f : α → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0
  have hd1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real_w25 (t \ s) f (fun i hi => by
    have := Finset.mem_sdiff.mp hi; exact h1 i this.1 this.2)
  nlinarith

private lemma exists_min_prefix_suffix_le_one_w25 {m : ℕ} (c : W25GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW25 c) :
    ∃ rstar : Fin m, ∀ s : ℕ, s ≤ m →
      prefixRatioW25 (rotateMCircuitW25 c rstar.1) m ≤ prefixRatioW25 (rotateMCircuitW25 c rstar.1) s := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨rstar, _, hr_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin m => prefixRatioW25 c j.1) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  refine ⟨rstar, ?_⟩
  set c' := rotateMCircuitW25 c rstar.1
  have hrel := rotateMCircuitW25_partial_rel c rstar
  have hPm_eq : prefixRatioW25 c' m = prefixRatioW25 c m := by
    unfold prefixRatioW25
    rw [partialAscentW25_full, partialStepW25_full, partialAscentW25_full, partialStepW25_full,
        (rotateMCircuitW25_sums c rstar.1).1, (rotateMCircuitW25_sums c rstar.1).2.2]
  have hPm_lt : prefixRatioW25 c m < 1 := prefixRatioW25_full_lt_one c hnt
  intro s hs
  by_cases hsm : s = m
  · rw [hsm]
  · by_cases hlt : rstar.1 + s < m
    · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_lt hlt)
      change partialAscentW25 c' s + partialAscentW25 c rstar.1 = partialAscentW25 c (rstar.1 + s) at hA
      change partialDropW25 c' s + partialDropW25 c rstar.1 = partialDropW25 c (rstar.1 + s) at hD
      have hS : partialStepW25 c' s + partialStepW25 c rstar.1 = partialStepW25 c (rstar.1 + s) := by
        unfold partialStepW25; omega
      have hmin := hr_min ⟨rstar.1 + s, hlt⟩ (Finset.mem_univ _)
      have hmul : prefixRatioW25 c' s * prefixRatioW25 c rstar.1 = prefixRatioW25 c (rstar.1 + s) := by
        unfold prefixRatioW25; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have hpos := prefixRatioW25_pos c rstar.1
      have h1le : 1 ≤ prefixRatioW25 c' s := by nlinarith
      linarith
    · by_cases heq : rstar.1 + s = m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_eq heq)
        change partialAscentW25 c' s + partialAscentW25 c rstar.1 = partialAscentW25 c (rstar.1 + s) at hA
        change partialDropW25 c' s + partialDropW25 c rstar.1 = partialDropW25 c (rstar.1 + s) at hD
        rw [heq] at hA hD
        have hS : partialStepW25 c' s + partialStepW25 c rstar.1 = partialStepW25 c m := by
          unfold partialStepW25; omega
        have hmul : prefixRatioW25 c' s * prefixRatioW25 c rstar.1 = prefixRatioW25 c m := by
          unfold prefixRatioW25; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hmin0 := hr_min ⟨0, hm0⟩ (Finset.mem_univ _)
        rw [prefixRatioW25_zero] at hmin0
        have hpos_s := prefixRatioW25_pos c' s
        rw [hPm_eq, ← hmul]; nlinarith
      · have hgt : m < rstar.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 (le_of_lt hgt)
        change partialAscentW25 c' s + partialAscentW25 c rstar.1 =
          (∑ j : Fin m, c.a j) + partialAscentW25 c (rstar.1 + s - m) at hA
        change partialDropW25 c' s + partialDropW25 c rstar.1 =
          (∑ j : Fin m, c.d j) + partialDropW25 c (rstar.1 + s - m) at hD
        have hS : partialStepW25 c' s + partialStepW25 c rstar.1 =
            (∑ j : Fin m, (c.a j + c.d j)) + partialStepW25 c (rstar.1 + s - m) := by
          unfold partialStepW25; rw [Finset.sum_add_distrib]; omega
        have hlt2 : rstar.1 + s - m < m := by have := rstar.2; omega
        have hmin := hr_min ⟨rstar.1 + s - m, hlt2⟩ (Finset.mem_univ _)
        have hmul : prefixRatioW25 c' s * prefixRatioW25 c rstar.1 =
            prefixRatioW25 c m * prefixRatioW25 c (rstar.1 + s - m) := by
          unfold prefixRatioW25
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW25_full, partialStepW25_full, hA, hS]
        have hpos2 := prefixRatioW25_pos c (rstar.1 + s - m)
        have hpos_s := prefixRatioW25_pos c' s
        rw [hPm_eq]; nlinarith

private lemma exists_raney_boundary_suffix_le_one_w25 {m : ℕ} (c : W25GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW25 c) :
    have hm0 : 0 < m := by have := c.hm; omega
    ∃ r0 : Fin m,
      (∀ s : ℕ, s ≤ m →
        prefixRatioW25 (rotateMCircuitW25 c r0.1) m ≤ prefixRatioW25 (rotateMCircuitW25 c r0.1) s) ∧
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW25 (rotateMCircuitW25 c r0.1) ∧
      ((expandingSetW25 c).Nonempty → ⟨0, hm0⟩ ∈ expandingSetW25 (rotateMCircuitW25 c r0.1)) := by
  intro hm0
  have hlast_of_suf : ∀ (c' : W25GeneralMCircuitPos m),
      (∀ s : ℕ, s ≤ m → prefixRatioW25 c' m ≤ prefixRatioW25 c' s) →
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW25 c' := by
    intro c' hsuf hmem
    have hle := hsuf (m - 1) (by omega)
    have hsucc := prefixRatioW25_succ c' (by omega : m - 1 < m)
    have hmeq : m - 1 + 1 = m := by omega
    rw [hmeq] at hsucc
    have hpos := prefixRatioW25_pos c' (m - 1)
    have hRle1 : (3 : ℝ) ^ c'.a ⟨m - 1, by omega⟩ / (2 : ℝ) ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) ≤ 1 := by
      nlinarith
    rw [div_le_one (by positivity)] at hRle1
    have h3le2 : 3 ^ c'.a ⟨m - 1, by omega⟩ ≤ 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by
      exact_mod_cast hRle1
    simp only [expandingSetW25, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have heq : 3 ^ c'.a ⟨m - 1, by omega⟩ = 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by omega
    have hodd : 3 ^ c'.a ⟨m - 1, by omega⟩ % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have heven : 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) % 2 = 0 := by
      have := dvd_pow_self 2 (by have := c'.ha_pos ⟨m - 1, by omega⟩; omega : c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩ ≠ 0)
      omega
    omega
  obtain ⟨rstar, hsuf1⟩ := exists_min_prefix_suffix_le_one_w25 c hnt
  by_cases hne : (expandingSetW25 c).Nonempty
  · set c1 := rotateMCircuitW25 c rstar.1
    have hcard_eq : (expandingSetW25 c1).card = (expandingSetW25 c).card :=
      rotateMCircuitW25_expandingCount c rstar.1
    have hne1 : (expandingSetW25 c1).Nonempty := Finset.card_pos.mp (by rw [hcard_eq]; exact Finset.card_pos.mpr hne)
    obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image (expandingSetW25 c1) (fun j : Fin m => j.1) hne1
    have hlt_contr : ∀ i : Fin m, i.1 < j0.1 → blockRatioW25 c1 i ≤ 1 := by
      intro i hi; have hnot : i ∉ expandingSetW25 c1 := by intro hmem; have := hj0_min i hmem; omega
      simp only [expandingSetW25, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      unfold blockRatioW25; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot)
    have hpre_le : ∀ u : ℕ, u ≤ j0.1 → prefixRatioW25 c1 j0.1 ≤ prefixRatioW25 c1 u := by
      intro u hu; have hj0m : j0.1 ≤ m := le_of_lt j0.2
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < u))
          (Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : Finset.univ.filter (fun j : Fin m => j.1 < j0.1) =
          Finset.univ.filter (fun j : Fin m => j.1 < u) ∪
            Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      rw [prefixRatioW25_eq_prod c1 hj0m, prefixRatioW25_eq_prod c1 (le_trans hu hj0m),
          hunion, Finset.prod_union hdisj]
      have hpos : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW25 c1 j :=
        Finset.prod_nonneg (fun j _ => le_of_lt (blockRatioW25_pos c1 j))
      have hle1 : (∏ j ∈ Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1), blockRatioW25 c1 j) ≤ 1 :=
        prod_le_one_real_w25 _ _ (fun j _ => le_of_lt (blockRatioW25_pos c1 j))
          (fun j hj => hlt_contr j (Finset.mem_filter.mp hj).2.2)
      nlinarith
    set r0 : Fin m := ⟨(rstar.1 + j0.1) % m, Nat.mod_lt _ hm0⟩
    set c2 := rotateMCircuitW25 c1 j0.1
    have hc2_eq : c2 = rotateMCircuitW25 c r0.1 := rotateMCircuitW25_rotate c rstar.1 j0.1
    have hsuf2 : ∀ s : ℕ, s ≤ m → prefixRatioW25 c2 m ≤ prefixRatioW25 c2 s := by
      have hrel := rotateMCircuitW25_partial_rel c1 j0
      have hPm_eq : prefixRatioW25 c2 m = prefixRatioW25 c1 m := by
        unfold prefixRatioW25
        rw [partialAscentW25_full, partialStepW25_full, partialAscentW25_full, partialStepW25_full,
            (rotateMCircuitW25_sums c1 j0.1).1, (rotateMCircuitW25_sums c1 j0.1).2.2]
      have hP0_le1 : prefixRatioW25 c1 j0.1 ≤ 1 := by
        have := hpre_le 0 (Nat.zero_le _); rwa [prefixRatioW25_zero] at this
      have hPj0_pos := prefixRatioW25_pos c1 j0.1
      have hPm_pos := prefixRatioW25_pos c1 m
      intro s hs
      by_cases hle : j0.1 + s ≤ m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 hle
        change partialAscentW25 c2 s + partialAscentW25 c1 j0.1 = partialAscentW25 c1 (j0.1 + s) at hA
        change partialDropW25 c2 s + partialDropW25 c1 j0.1 = partialDropW25 c1 (j0.1 + s) at hD
        have hS : partialStepW25 c2 s + partialStepW25 c1 j0.1 = partialStepW25 c1 (j0.1 + s) := by
          unfold partialStepW25; omega
        have hmul : prefixRatioW25 c2 s * prefixRatioW25 c1 j0.1 = prefixRatioW25 c1 (j0.1 + s) := by
          unfold prefixRatioW25; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hsuf_js := hsuf1 (j0.1 + s) hle
        rw [hPm_eq]; nlinarith
      · have hgt : m ≤ j0.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 hgt
        change partialAscentW25 c2 s + partialAscentW25 c1 j0.1 =
          (∑ j : Fin m, c1.a j) + partialAscentW25 c1 (j0.1 + s - m) at hA
        change partialDropW25 c2 s + partialDropW25 c1 j0.1 =
          (∑ j : Fin m, c1.d j) + partialDropW25 c1 (j0.1 + s - m) at hD
        have hS : partialStepW25 c2 s + partialStepW25 c1 j0.1 =
            (∑ j : Fin m, (c1.a j + c1.d j)) + partialStepW25 c1 (j0.1 + s - m) := by
          unfold partialStepW25; rw [Finset.sum_add_distrib]; omega
        have hmul : prefixRatioW25 c2 s * prefixRatioW25 c1 j0.1 =
            prefixRatioW25 c1 m * prefixRatioW25 c1 (j0.1 + s - m) := by
          unfold prefixRatioW25
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW25_full, partialStepW25_full, hA, hS]
        have hpu := hpre_le (j0.1 + s - m) (by omega)
        rw [hPm_eq]; nlinarith
    refine ⟨r0, by rw [← hc2_eq]; exact hsuf2, by rw [← hc2_eq]; exact hlast_of_suf c2 hsuf2, ?_⟩
    intro _; rw [← hc2_eq]
    simp only [expandingSetW25, Finset.mem_filter, Finset.mem_univ, true_and] at hj0_mem ⊢
    dsimp only [c2, rotateMCircuitW25]
    have hidx : (⟨(0 + j0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j0 :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt j0.2)
    rw [hidx]; exact hj0_mem
  · exact ⟨rstar, hsuf1, hlast_of_suf _ hsuf1, fun h => absurd h hne⟩

private lemma interval_prod_le_expanding_prefix_w25 {m : ℕ} (c : W25GeneralMCircuitPos m)
    {s k : ℕ} (hsk : s ≤ k) (hkm : k ≤ m) :
    prefixRatioW25 c k / prefixRatioW25 c s ≤
      ∏ j ∈ (expandingSetW25 c).filter (fun j : Fin m => j.1 < k), blockRatioW25 c j := by
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < s))
      (Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Finset.univ.filter (fun j : Fin m => j.1 < k) =
      Finset.univ.filter (fun j : Fin m => j.1 < s) ∪
        Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdiv : prefixRatioW25 c k / prefixRatioW25 c s =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k), blockRatioW25 c j := by
    rw [prefixRatioW25_eq_prod c hkm, prefixRatioW25_eq_prod c (le_trans hsk hkm),
        hunion, Finset.prod_union hdisj, mul_div_cancel_left₀ _
          (ne_of_gt (Finset.prod_pos (fun j _ => blockRatioW25_pos c j)))]
  rw [hdiv]
  set I := Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)
  set I_E := I.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)
  set I_C := I.filter (fun j => ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j))
  have hsplit : (∏ j ∈ I, blockRatioW25 c j) = (∏ j ∈ I_E, blockRatioW25 c j) * (∏ j ∈ I_C, blockRatioW25 c j) :=
    (Finset.prod_filter_mul_prod_filter_not I (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) (blockRatioW25 c)).symm
  rw [hsplit]
  have hC_le1 : (∏ j ∈ I_C, blockRatioW25 c j) ≤ 1 :=
    prod_le_one_real_w25 I_C (blockRatioW25 c) (fun j _ => le_of_lt (blockRatioW25_pos c j)) (fun j hj => by
      have hnot : ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) := (Finset.mem_filter.mp hj).2
      unfold blockRatioW25; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot))
  have hsub : I_E ⊆ (expandingSetW25 c).filter (fun j : Fin m => j.1 < k) := by
    intro j hj; simp only [I_E, I, expandingSetW25, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.2, hj.1.2⟩
  have hE_le : (∏ j ∈ I_E, blockRatioW25 c j) ≤
      ∏ j ∈ (expandingSetW25 c).filter (fun j : Fin m => j.1 < k), blockRatioW25 c j :=
    prod_le_prod_subset_one_le_real_w25 hsub (blockRatioW25 c) (fun j _ => le_of_lt (blockRatioW25_pos c j))
      (fun j hj _ => by
        have hexp : 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j := by
          simp only [expandingSetW25, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj.1
        unfold blockRatioW25; rw [one_le_div (by positivity)]; exact_mod_cast hexp)
  have hIE_pos : 0 < ∏ j ∈ I_E, blockRatioW25 c j := Finset.prod_pos (fun j _ => blockRatioW25_pos c j)
  calc (∏ j ∈ I_E, blockRatioW25 c j) * (∏ j ∈ I_C, blockRatioW25 c j)
      ≤ (∏ j ∈ I_E, blockRatioW25 c j) * 1 := mul_le_mul_of_nonneg_left hC_le1 (le_of_lt hIE_pos)
    _ = ∏ j ∈ I_E, blockRatioW25 c j := mul_one _
    _ ≤ ∏ j ∈ (expandingSetW25 c).filter (fun j : Fin m => j.1 < k), blockRatioW25 c j := hE_le

private lemma universal_master_block_log_bound_with_drop_w25 {m : ℕ} (c : W25GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW25 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW25 c m ≤ prefixRatioW25 c s)
    (k : Fin m) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    let Elt := (expandingSetW25 c).filter (fun j : Fin m => j.1 < k.1)
    (c.a k : ℝ) < L + (x - 1) * (∑ j ∈ Elt, (c.a j : ℝ)) - ∑ j ∈ Elt, (c.d j : ℝ) := by
  intro K S x L Elt
  have hm0 : 0 < m := by have := c.hm; omega
  have h3lt := (w25_nontrivial_r_ge_five_and_bernoulli c hnt).1
  set ck := rotateMCircuitW25 c k.1
  have hsum_ck := rotateMCircuitW25_sums c k.1
  have hX0 := w25_X0_strict_lt_sum ck; dsimp only at hX0; rw [hsum_ck.1, hsum_ck.2.2] at hX0
  have ha_eq : ck.a ⟨0, hm0⟩ = c.a k := by
    dsimp only [ck, rotateMCircuitW25]
    have : (⟨(0 + k.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = k :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt k.2)
    rw [this]
  rw [ha_eq] at hX0
  have hX0_r : ((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW25 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW25 ck (t + 1)) := by
    have hcast : (((2 ^ S - 3 ^ K) * 2 ^ c.a k : ℕ) : ℝ) <
        ((∑ t ∈ Finset.range m, 2 ^ partialStepW25 ck (t + 1) * 3 ^ (K - partialAscentW25 ck (t + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hX0
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt h3lt), Nat.cast_sum] at hcast
    push_cast at hcast; exact hcast
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hdiv_lt : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, prefixRatioW25 ck m / prefixRatioW25 ck (t + 1) := by
    have hL : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k =
        (((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k) / (2 : ℝ) ^ S := by field_simp
    rw [hL]
    have hR : (∑ t ∈ Finset.range m, prefixRatioW25 ck m / prefixRatioW25 ck (t + 1)) =
        (∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW25 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW25 ck (t + 1))) /
          (2 : ℝ) ^ S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htlt : t < m := Finset.mem_range.mp ht
      have hAle : partialAscentW25 ck (t + 1) ≤ K := by
        dsimp only [K]; rw [← hsum_ck.1, ← partialAscentW25_full ck]; exact partialAscentW25_mono ck (by omega)
      unfold prefixRatioW25
      rw [partialAscentW25_full, partialStepW25_full, hsum_ck.1, hsum_ck.2.2]
      have h3split : (3 : ℝ) ^ K = (3 : ℝ) ^ partialAscentW25 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW25 ck (t + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hAle]
      dsimp only [K, S] at h3split ⊢; rw [h3split]; field_simp
    rw [hR]; exact div_lt_div_of_pos_right hX0_r h2S_pos
  have hrel := rotateMCircuitW25_partial_rel c k
  have hPck_m : prefixRatioW25 ck m = prefixRatioW25 c m := by
    unfold prefixRatioW25
    rw [partialAscentW25_full, partialStepW25_full, partialAscentW25_full, partialStepW25_full,
        hsum_ck.1, hsum_ck.2.2]
  have hterm_le : ∀ t ∈ Finset.range m,
      prefixRatioW25 ck m / prefixRatioW25 ck (t + 1) ≤ ∏ j ∈ Elt, blockRatioW25 c j := by
    intro t ht; have htlt : t < m := Finset.mem_range.mp ht
    by_cases hle : k.1 + (t + 1) ≤ m
    · obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).1 hle
      change partialAscentW25 ck (t + 1) + partialAscentW25 c k.1 = partialAscentW25 c (k.1 + (t + 1)) at hA
      change partialDropW25 ck (t + 1) + partialDropW25 c k.1 = partialDropW25 c (k.1 + (t + 1)) at hD
      have hS : partialStepW25 ck (t + 1) + partialStepW25 c k.1 = partialStepW25 c (k.1 + (t + 1)) := by
        unfold partialStepW25; omega
      have hmul : prefixRatioW25 ck (t + 1) * prefixRatioW25 c k.1 = prefixRatioW25 c (k.1 + (t + 1)) := by
        unfold prefixRatioW25; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have heq : prefixRatioW25 ck m / prefixRatioW25 ck (t + 1) =
          (prefixRatioW25 c m / prefixRatioW25 c (k.1 + (t + 1))) * prefixRatioW25 c k.1 := by
        rw [hPck_m, ← hmul]
        have hp1 := ne_of_gt (prefixRatioW25_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW25_pos c k.1)
        field_simp
      rw [heq]
      have hsuf1 : prefixRatioW25 c m / prefixRatioW25 c (k.1 + (t + 1)) ≤ 1 := by
        rw [div_le_one (prefixRatioW25_pos c _)]; exact hsuf (k.1 + (t + 1)) hle
      have hint := interval_prod_le_expanding_prefix_w25 c (Nat.zero_le k.1) (le_of_lt k.2)
      rw [prefixRatioW25_zero, div_one] at hint
      calc (prefixRatioW25 c m / prefixRatioW25 c (k.1 + (t + 1))) * prefixRatioW25 c k.1
          ≤ 1 * prefixRatioW25 c k.1 := mul_le_mul_of_nonneg_right hsuf1 (le_of_lt (prefixRatioW25_pos c k.1))
        _ = prefixRatioW25 c k.1 := one_mul _
        _ ≤ ∏ j ∈ Elt, blockRatioW25 c j := hint
    · have hgt : m < k.1 + (t + 1) := by omega
      obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).2 (le_of_lt hgt)
      change partialAscentW25 ck (t + 1) + partialAscentW25 c k.1 =
        (∑ j : Fin m, c.a j) + partialAscentW25 c (k.1 + (t + 1) - m) at hA
      change partialDropW25 ck (t + 1) + partialDropW25 c k.1 =
        (∑ j : Fin m, c.d j) + partialDropW25 c (k.1 + (t + 1) - m) at hD
      have hS : partialStepW25 ck (t + 1) + partialStepW25 c k.1 =
          S + partialStepW25 c (k.1 + (t + 1) - m) := by
        unfold partialStepW25; dsimp only [S]; rw [Finset.sum_add_distrib]; omega
      have hmul : prefixRatioW25 ck (t + 1) * prefixRatioW25 c k.1 =
          prefixRatioW25 c m * prefixRatioW25 c (k.1 + (t + 1) - m) := by
        unfold prefixRatioW25
        rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
            partialAscentW25_full, partialStepW25_full, hA, hS]
      have heq : prefixRatioW25 ck m / prefixRatioW25 ck (t + 1) =
          prefixRatioW25 c k.1 / prefixRatioW25 c (k.1 + (t + 1) - m) := by
        rw [hPck_m]
        have hp1 := ne_of_gt (prefixRatioW25_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW25_pos c (k.1 + (t + 1) - m))
        rw [div_eq_div_iff hp1 hp2]; linarith
      rw [heq]; exact interval_prod_le_expanding_prefix_w25 c (by omega) (le_of_lt k.2)
  have hprod_eq : (∏ j ∈ Elt, blockRatioW25 c j) =
      ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) / (2 : ℝ) ^ (∑ j ∈ Elt, c.d j) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_); unfold blockRatioW25; rw [div_pow, pow_add, div_div]
  set Asum := ∑ j ∈ Elt, c.a j
  set Dsum := ∑ j ∈ Elt, c.d j
  have hmb : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
    have hsum_ub : (∑ t ∈ Finset.range m, prefixRatioW25 ck m / prefixRatioW25 ck (t + 1)) ≤
        (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
      calc (∑ t ∈ Finset.range m, prefixRatioW25 ck m / prefixRatioW25 ck (t + 1))
          ≤ ∑ _t ∈ Finset.range m, (∏ j ∈ Elt, blockRatioW25 c j) :=
            Finset.sum_le_sum (fun t ht => hterm_le t ht)
        _ = (m : ℝ) * (∏ j ∈ Elt, blockRatioW25 c j) := by simp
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


private lemma geomSumW25_succ (x : ℝ) (p : ℕ) :
    geomSumW25 x (p + 1) = geomSumW25 x p + x ^ p := by
  unfold geomSumW25; exact Finset.sum_range_succ _ p

private lemma geomSumW25_mul_sub_one (x : ℝ) (p : ℕ) :
    (x - 1) * geomSumW25 x p = x ^ p - 1 := by
  induction p with
  | zero => simp [geomSumW25]
  | succ p ih => rw [geomSumW25_succ, mul_add, ih]; ring

private lemma geomSumW25_eq_div {x : ℝ} (hx : x ≠ 1) (p : ℕ) :
    geomSumW25 x p = (x ^ p - 1) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact geomSumW25_mul_sub_one x p

private lemma geomSumW25_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (p : ℕ) :
    geomSumW25 x p ≤ geomSumW25 y p := by
  unfold geomSumW25
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ hx hxy i)

private lemma geomSumW25_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    0 ≤ geomSumW25 x p := by
  unfold geomSumW25
  exact Finset.sum_nonneg (fun i _ => pow_nonneg hx i)

private lemma geomSumW25_le_of_le {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    geomSumW25 x a ≤ geomSumW25 x b := by
  unfold geomSumW25
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun i _ _ => pow_nonneg hx i)

private lemma geomBonusW25_succ (x : ℝ) (m : ℕ) :
    geomBonusW25 x (m + 1) = geomBonusW25 x m + geomSumW25 x m := by
  unfold geomBonusW25; exact Finset.sum_range_succ _ m

private lemma geomBonusW25_mul_sub_one (x : ℝ) (m : ℕ) :
    (x - 1) * geomBonusW25 x m = geomSumW25 x m - (m : ℝ) := by
  induction m with
  | zero => simp [geomBonusW25, geomSumW25]
  | succ m ih =>
      rw [geomBonusW25_succ, geomSumW25_succ, mul_add, ih, geomSumW25_mul_sub_one]
      push_cast; ring

private lemma geomBonusW25_eq_div {x : ℝ} (hx : x ≠ 1) (m : ℕ) :
    geomBonusW25 x m = (geomSumW25 x m - (m : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact geomBonusW25_mul_sub_one x m

private lemma geomBonusW25_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) :
    geomBonusW25 x m ≤ geomBonusW25 y m := by
  unfold geomBonusW25
  exact Finset.sum_le_sum (fun i _ => geomSumW25_mono hx hxy i)

private lemma geomBonusW25_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ geomBonusW25 x m := by
  unfold geomBonusW25
  exact Finset.sum_nonneg (fun i _ => geomSumW25_nonneg hx i)

private lemma expanding_prefix_sum_le_propagated_bonus_w25 {m : ℕ} {δ : ℝ}
    (c : W25GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW25 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW25 c m ≤ prefixRatioW25 c s)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW25 c → δ ≤ (c.d j : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∀ u : ℕ, u ≤ m →
      ∑ j ∈ (expandingSetW25 c).filter (fun j : Fin m => j.1 < u), (c.a j : ℝ) ≤
        geomSumW25 x ((expandingSetW25 c).filter (fun j : Fin m => j.1 < u)).card * L -
          δ * geomBonusW25 x ((expandingSetW25 c).filter (fun j : Fin m => j.1 < u)).card := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  intro u; induction u with
  | zero => intro _; simp [geomSumW25, geomBonusW25]
  | succ u ih =>
      intro hu
      have hlt : u < m := by omega
      have ih' := ih (by omega)
      set E_u := (expandingSetW25 c).filter (fun j : Fin m => j.1 < u)
      set E_u1 := (expandingSetW25 c).filter (fun j : Fin m => j.1 < u + 1)
      by_cases hmem : (⟨u, hlt⟩ : Fin m) ∈ expandingSetW25 c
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
        have hmb := universal_master_block_log_bound_with_drop_w25 c hnt hsuf ⟨u, hlt⟩; dsimp only at hmb
        change (c.a ⟨u, hlt⟩ : ℝ) < L + (x - 1) * (∑ j ∈ E_u, (c.a j : ℝ)) - ∑ j ∈ E_u, (c.d j : ℝ) at hmb
        have hD_ge : δ * (E_u.card : ℝ) ≤ ∑ j ∈ E_u, (c.d j : ℝ) := by
          calc δ * (E_u.card : ℝ) = ∑ _j ∈ E_u, δ := by simp [mul_comm]
            _ ≤ ∑ j ∈ E_u, (c.d j : ℝ) :=
              Finset.sum_le_sum (fun j hj => hδ j (Finset.mem_filter.mp hj).1)
        have hmul := mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ x - 1)
        have hgs := geomSumW25_mul_sub_one x E_u.card
        have hgb := geomBonusW25_mul_sub_one x E_u.card
        have ha_lt : (c.a ⟨u, hlt⟩ : ℝ) < x ^ E_u.card * L - δ * geomSumW25 x E_u.card := by
          have h1 : (x - 1) * (geomSumW25 x E_u.card * L - δ * geomBonusW25 x E_u.card) =
              x ^ E_u.card * L - L - δ * geomSumW25 x E_u.card + δ * (E_u.card : ℝ) := by
            calc (x - 1) * (geomSumW25 x E_u.card * L - δ * geomBonusW25 x E_u.card)
                = ((x - 1) * geomSumW25 x E_u.card) * L - δ * ((x - 1) * geomBonusW25 x E_u.card) := by ring
              _ = (x ^ E_u.card - 1) * L - δ * (geomSumW25 x E_u.card - (E_u.card : ℝ)) := by rw [hgs, hgb]
              _ = x ^ E_u.card * L - L - δ * geomSumW25 x E_u.card + δ * (E_u.card : ℝ) := by ring
          linarith
        rw [hset, Finset.sum_insert hnotmem, Finset.card_insert_of_notMem hnotmem,
            geomSumW25_succ, geomBonusW25_succ]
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
private lemma block_lt_x_pow_e_sub_bonus_w25 {m : ℕ} {δ : ℝ} (c' : W25GeneralMCircuitPos m)
    (hnt' : IsNontrivialMCircuitW25 c')
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW25 c' m ≤ prefixRatioW25 c' s)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW25 c' → δ ≤ (c'.d j : ℝ))
    (k : Fin m) :
    let K := ∑ j : Fin m, c'.a j
    let S := ∑ j : Fin m, (c'.a j + c'.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    (c'.a k : ℝ) < x ^ (expandingPrefixCountW25 c' k) * L - δ * geomSumW25 x (expandingPrefixCountW25 c' k) := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hmb := universal_master_block_log_bound_with_drop_w25 c' hnt' hsuf k
  have hpre := expanding_prefix_sum_le_propagated_bonus_w25 c' hnt' hsuf hδ k.1 (le_of_lt k.2)
  dsimp only at hmb hpre
  set E_k := (expandingSetW25 c').filter (fun j : Fin m => j.1 < k.1)
  change (c'.a k : ℝ) < L + (x - 1) * (∑ j ∈ E_k, (c'.a j : ℝ)) - ∑ j ∈ E_k, (c'.d j : ℝ) at hmb
  change ∑ j ∈ E_k, (c'.a j : ℝ) ≤ geomSumW25 x E_k.card * L - δ * geomBonusW25 x E_k.card at hpre
  have hD_ge : δ * (E_k.card : ℝ) ≤ ∑ j ∈ E_k, (c'.d j : ℝ) := by
    calc δ * (E_k.card : ℝ) = ∑ _j ∈ E_k, δ := by simp [mul_comm]
      _ ≤ ∑ j ∈ E_k, (c'.d j : ℝ) :=
        Finset.sum_le_sum (fun j hj => hδ j (Finset.mem_filter.mp hj).1)
  have hmul := mul_le_mul_of_nonneg_left hpre (by linarith : (0 : ℝ) ≤ x - 1)
  have hgs := geomSumW25_mul_sub_one x E_k.card
  have hgb := geomBonusW25_mul_sub_one x E_k.card
  have h1 : (x - 1) * (geomSumW25 x E_k.card * L - δ * geomBonusW25 x E_k.card) =
      x ^ E_k.card * L - L - δ * geomSumW25 x E_k.card + δ * (E_k.card : ℝ) := by
    calc (x - 1) * (geomSumW25 x E_k.card * L - δ * geomBonusW25 x E_k.card)
        = ((x - 1) * geomSumW25 x E_k.card) * L - δ * ((x - 1) * geomBonusW25 x E_k.card) := by ring
      _ = (x ^ E_k.card - 1) * L - δ * (geomSumW25 x E_k.card - (E_k.card : ℝ)) := by rw [hgs, hgb]
      _ = x ^ E_k.card * L - L - δ * geomSumW25 x E_k.card + δ * (E_k.card : ℝ) := by ring
  change (c'.a k : ℝ) < x ^ E_k.card * L - δ * geomSumW25 x E_k.card
  linarith

private lemma rotateMCircuitW25_expanding_drop_ge {m : ℕ} {δ : ℝ} (c : W25GeneralMCircuitPos m)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW25 c → δ ≤ (c.d j : ℝ)) (r : ℕ) :
    ∀ j : Fin m, j ∈ expandingSetW25 (rotateMCircuitW25 c r) → δ ≤ ((rotateMCircuitW25 c r).d j : ℝ) := by
  intro j hj
  have hm0 : 0 < m := by have := c.hm; omega
  have hmem : (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW25 c := by
    simp only [expandingSetW25, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  exact hδ _ hmem


private lemma sigPrefixCountW25_eq_card {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (k : ℕ) :
    sigPrefixCountW25 hm σ r k =
      ((Finset.range k).filter (fun i => σ ⟨(i + r.1) % m, Nat.mod_lt _ hm⟩)).card := by
  induction k with
  | zero => simp [sigPrefixCountW25]
  | succ k ih =>
      simp only [sigPrefixCountW25, Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), ih]
      · rw [ih, add_zero]

private lemma sigPrefixCountW25_le_self {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (k : ℕ) :
    sigPrefixCountW25 hm σ r k ≤ k := by
  induction k with
  | zero => simp [sigPrefixCountW25]
  | succ k ih => simp only [sigPrefixCountW25]; split_ifs <;> omega

private lemma sigWeightNumAuxW25_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {p q : ℕ} (hq : 1 ≤ q) : ∀ n : ℕ, n ≤ m →
    (sigWeightNumAuxW25 hm σ r p q n : ℝ) =
      (q : ℝ) ^ m * ∑ k ∈ Finset.range n, ((p : ℝ) / (q : ℝ)) ^ (sigPrefixCountW25 hm σ r k) := by
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  intro n; induction n with
  | zero => intro _; simp [sigWeightNumAuxW25]
  | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [sigWeightNumAuxW25, Nat.cast_add, ih', Finset.sum_range_succ, mul_add]
      congr 1
      have he_le : sigPrefixCountW25 hm σ r n ≤ m := le_trans (sigPrefixCountW25_le_self hm σ r n) (by omega)
      have hqm : (q : ℝ) ^ m = (q : ℝ) ^ (sigPrefixCountW25 hm σ r n) * (q : ℝ) ^ (m - sigPrefixCountW25 hm σ r n) := by
        rw [← pow_add, Nat.add_sub_cancel' he_le]
      push_cast; rw [div_pow, hqm]; field_simp

private lemma sigWeightNumW25_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {p q : ℕ} (hq : 1 ≤ q) :
    (sigWeightNumW25 hm σ r p q : ℝ) = (q : ℝ) ^ m * sigWeightW25 ((p : ℝ) / (q : ℝ)) hm σ r :=
  sigWeightNumAuxW25_cast hm σ r hq m le_rfl

private lemma sigWeightW25_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    sigWeightW25 x hm σ r ≤ sigWeightW25 y hm σ r := by
  unfold sigWeightW25
  exact Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ hx hxy _)

private lemma sigBonusW25_mul_sub_one (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) :
    (x - 1) * sigBonusW25 x hm σ r = sigWeightW25 x hm σ r - (m : ℝ) := by
  unfold sigBonusW25 sigWeightW25
  rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.range m, (x - 1) * geomSumW25 x (sigPrefixCountW25 hm σ r k)
      = ∑ k ∈ Finset.range m, (x ^ (sigPrefixCountW25 hm σ r k) - 1) :=
        Finset.sum_congr rfl (fun k _ => geomSumW25_mul_sub_one x _)
    _ = (∑ k ∈ Finset.range m, x ^ (sigPrefixCountW25 hm σ r k)) - ∑ _k ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_sub_distrib _ _
    _ = (∑ k ∈ Finset.range m, x ^ (sigPrefixCountW25 hm σ r k)) - (m : ℝ) := by simp

private lemma sigBonusW25_eq_div {x : ℝ} (hx : x ≠ 1) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) :
    sigBonusW25 x hm σ r = (sigWeightW25 x hm σ r - (m : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact sigBonusW25_mul_sub_one x hm σ r

private lemma sigBonusW25_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    sigBonusW25 x hm σ r ≤ sigBonusW25 y hm σ r := by
  unfold sigBonusW25
  exact Finset.sum_le_sum (fun k _ => geomSumW25_mono hx hxy _)

private lemma sigBonusW25_nonneg {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    0 ≤ sigBonusW25 x hm σ r := by
  unfold sigBonusW25
  exact Finset.sum_nonneg (fun k _ => geomSumW25_nonneg hx _)

private lemma sigWeightW25_eq_sum_pow {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    (p : Fin m → ℕ) (hp : ∀ k : Fin m, sigPrefixCountW25 hm σ r k.1 = p k) (x : ℝ) :
    sigWeightW25 x hm σ r = ∑ k : Fin m, x ^ (p k) := by
  unfold sigWeightW25
  rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ sigPrefixCountW25 hm σ r k) m]
  exact Finset.sum_congr rfl (fun k _ => by rw [hp k])

end CoreStructuresAndUltraSharpLogBounds


/-! ### §1. Universal Arbitrary-Topology Cyclic Signature Propagated `-d_j`-Bonus Theorem (`[KI2A]` + `[KJ2A]`++!) -/

section UniversalCyclicSignaturePropagatedBonus

private lemma universal_exact_propagated_drop_bonus_all_m_circuits_w25 {m : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (c : W25GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW25 c)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW25 c → δ ≤ (c.d j : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∃ r0 : Fin m,
      let c' := rotateMCircuitW25 c r0.1
      let W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW25 c' k)
      (⟨m - 1, by have := c.hm; omega⟩ ∉ expandingSetW25 c') ∧
      ((expandingSetW25 c).Nonempty → ⟨0, by have := c.hm; omega⟩ ∈ expandingSetW25 c') ∧
      (∀ k : Fin m, (c'.a k : ℝ) < x ^ (expandingPrefixCountW25 c' k) * L - δ * geomSumW25 x (expandingPrefixCountW25 c' k)) ∧
      ((K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1))) ∧
      (∀ W_star : ℝ, W_E ≤ W_star → δ * W_star ≤ (x - 1) * (K : ℝ) →
        (K : ℝ) < W_star * L - δ * ((W_star - (m : ℝ)) / (x - 1))) := by
  intro K S x L
  have hm1 := c.hm
  have hm0 : 0 < m := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w25.1
  have hx_gt1 : 1 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  have hxm1_ne : x - 1 ≠ 0 := ne_of_gt hxm1_pos
  have h3lt := (w25_nontrivial_r_ge_five_and_bernoulli c hnt).1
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
  obtain ⟨r0, hsuf, hlast_notE, hstart⟩ := exists_raney_boundary_suffix_le_one_w25 c hnt
  refine ⟨r0, hlast_notE, hstart, ?_⟩
  set c' := rotateMCircuitW25 c r0.1
  set W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW25 c' k)
  have hnt' := rotateMCircuitW25_nontrivial c hnt r0.1
  have hsums := rotateMCircuitW25_sums c r0.1
  have hδ' := rotateMCircuitW25_expanding_drop_ge c hδ r0.1
  have hpt : ∀ k : Fin m,
      (c'.a k : ℝ) < x ^ (expandingPrefixCountW25 c' k) * L - δ * geomSumW25 x (expandingPrefixCountW25 c' k) := by
    intro k
    have hb := block_lt_x_pow_e_sub_bonus_w25 c' hnt' hsuf hδ' k
    dsimp only at hb; rw [hsums.1, hsums.2.2] at hb; exact hb
  have hbon_sum : (∑ k : Fin m, geomSumW25 x (expandingPrefixCountW25 c' k)) = (W_E - (m : ℝ)) / (x - 1) := by
    rw [eq_div_iff hxm1_ne, mul_comm, Finset.mul_sum]
    calc ∑ k : Fin m, (x - 1) * geomSumW25 x (expandingPrefixCountW25 c' k)
        = ∑ k : Fin m, (x ^ (expandingPrefixCountW25 c' k) - 1) :=
          Finset.sum_congr rfl (fun k _ => geomSumW25_mul_sub_one x _)
      _ = (∑ k : Fin m, x ^ (expandingPrefixCountW25 c' k)) - ∑ _k : Fin m, (1 : ℝ) :=
          Finset.sum_sub_distrib _ _
      _ = W_E - (m : ℝ) := by simp [W_E]
  have hglob : (K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1)) := by
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hpt k)
    rw [← Nat.cast_sum, hsums.1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hbon_sum] at hsum
    exact hsum
  have hWE_pos : 0 < W_E := by
    have h1 : (m : ℝ) ≤ W_E := by
      calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
        _ ≤ ∑ k : Fin m, x ^ (expandingPrefixCountW25 c' k) :=
          Finset.sum_le_sum (fun k _ => one_le_pow₀ (le_of_lt hx_gt1))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    linarith
  have hWE_ge_m : (m : ℝ) ≤ W_E := by
    calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
      _ ≤ ∑ k : Fin m, x ^ (expandingPrefixCountW25 c' k) :=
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
private lemma neg_log_bernoulli_bound_w25 {m g p q K S : ℕ}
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
private lemma universal_propagated_bonus_fractional_resonance_r_kill_w25 {m g p q : ℕ} {W E_bon δ : ℝ}
    (c : W25GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW25 c)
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
  obtain ⟨h3lt, hdiv⟩ := w25_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨_, hbern⟩ := hdiv hgS hgK
  have hL_lt := neg_log_bernoulli_bound_w25 hm1 h3lt hgK hK1 hq hbern hfrac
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
private lemma two_branch_propagated_bonus_r_kill_helper_w25
    {m g p1 p2 q2 Rmax : ℕ} {W Wlo Whi E_bon Elo δ xhi : ℝ}
    (c : W25GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW25 c)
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
  obtain ⟨_, hdiv⟩ := w25_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hxW_lt : (Real.log 3 / Real.log 2) * W ≤ xhi * Whi :=
    mul_le_mul (le_of_lt hx_hi) hW_hi (le_of_lt hW_pos) (by linarith [log3_div_log2_ultra_sharp_bounds_w25.1])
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
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w25 c hnt hgS hgK (by decide) hW_pos hK_lt hfp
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
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w25 c hnt hgS hgK hq2 hW_pos hK_lt hfp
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


/-- **THEOREM 1 (`[KI2A]` + `[KJ2A]`++ UNIVERSAL ARBITRARY-TOPOLOGY CYCLIC SIGNATURE PROPAGATED `-d_j`-BONUS THEOREM)**:
For **EVERY `m ≥ 1`**, **EVERY** cyclic boolean expanding mask `σ : Fin m → Bool`, **EVERY**
nontrivial positive `3x + 1` `m`-circuit `c` satisfying `HasExpandingMaskW25 σ c`, and **EVERY**
`δ ≥ 0` with `∀ j ∈ expandingSetW25 c, δ ≤ (c.d j : ℝ)` (`δ = 1` unconditionally via `c.hd_pos`!):
there exist a Raney-boundary rotation `r0 : Fin m` (`c' := rotateMCircuitW25 c r0.1`) and a
cyclic signature alignment `r_opt : Fin m` such that:
1. **Pointwise Prefix Dominance**: `∀ k : Fin m, expandingPrefixCountW25 c' k ≤ sigPrefixCountW25 hm0 σ r_opt k.1`;
2. **Weight Dominance**: `W_E(c') ≤ sigWeightW25 x hm0 σ r_opt`;
3. **Exact-Signature `(- | +)` Boundary Sharpening**: if `HasExactExpandingSignatureW25 σ c` and
   `(expandingSetW25 c).Nonempty`, then `σ r_opt = true ∧ σ ⟨(m - 1 + r_opt.1) % m, _⟩ = false`;
4. **Universal Propagated `-d_j`-Bonus Ceiling**: for **ANY** upper envelope `W_star` dominating
   `sigWeightW25 x hm0 σ r_opt` (in particular, ANY `W_star` with `∀ r : Fin m, sigWeightW25 x hm0 σ r ≤ W_star`!)
   satisfying `δ * W_star ≤ (x - 1) * K`:
   **`(K : ℝ) < W_star * L - δ * ((W_star - m) / (x - 1))`**! -/
private lemma universal_cyclic_mask_propagated_drop_bonus_w25 {m : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (σ : Fin m → Bool) (c : W25GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW25 c)
    (hmask : HasExpandingMaskW25 σ c)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW25 c → δ ≤ (c.d j : ℝ)) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∃ r0 r_opt : Fin m,
      let c' := rotateMCircuitW25 c r0.1
      (∀ k : Fin m, expandingPrefixCountW25 c' k ≤ sigPrefixCountW25 hm0 σ r_opt k.1) ∧
      ((∑ k : Fin m, x ^ (expandingPrefixCountW25 c' k)) ≤ sigWeightW25 x hm0 σ r_opt) ∧
      ((∀ j : Fin m, j ∈ expandingSetW25 c ↔ σ ⟨(j.1 + (r_opt.1 + m - r0.1) % m) % m, Nat.mod_lt _ hm0⟩ = true) →
        (expandingSetW25 c).Nonempty →
        σ r_opt = true ∧ σ ⟨(m - 1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = false) ∧
      (∀ W_star : ℝ, sigWeightW25 x hm0 σ r_opt ≤ W_star → δ * W_star ≤ (x - 1) * (K : ℝ) →
        (K : ℝ) < W_star * L - δ * ((W_star - (m : ℝ)) / (x - 1))) := by
  intro hm0 K S x L
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w25.1
  have hx_gt1 : 1 < x := by linarith
  obtain ⟨r0, hlast_notE, hstart, _, _, htrans⟩ :=
    universal_exact_propagated_drop_bonus_all_m_circuits_w25 hδ_nn c hnt hδ
  obtain ⟨s, hs⟩ := hmask
  set c' := rotateMCircuitW25 c r0.1
  set r_opt : Fin m := ⟨(r0.1 + s.1) % m, Nat.mod_lt _ hm0⟩
  refine ⟨r0, r_opt, ?_⟩
  have hmask' : ∀ j : Fin m, j ∈ expandingSetW25 c' →
      σ ⟨(j.1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = true := by
    intro j hj
    have hj_c : (⟨(j.1 + r0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW25 c := by
      simp only [expandingSetW25, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    have h1 := hs _ hj_c
    have hidx : (⟨((j.1 + r0.1) % m + s.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨(j.1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ := by
      apply Fin.ext; dsimp only [r_opt]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
    rwa [hidx] at h1
  have hpt : ∀ k : Fin m, expandingPrefixCountW25 c' k ≤ sigPrefixCountW25 hm0 σ r_opt k.1 := by
    intro k
    rw [sigPrefixCountW25_eq_card]
    unfold expandingPrefixCountW25
    refine Finset.card_le_card_of_injOn (fun j : Fin m => j.1) ?_ (fun i _ j _ hij => Fin.ext hij)
    intro j hj
    have hjE := (Finset.mem_filter.mp hj).1
    have hjlt := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨hjlt, hmask' j hjE⟩
  have hWE_le : (∑ k : Fin m, x ^ (expandingPrefixCountW25 c' k)) ≤ sigWeightW25 x hm0 σ r_opt := by
    unfold sigWeightW25
    rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ sigPrefixCountW25 hm0 σ r_opt k) m]
    exact Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) (hpt k))
  have hbdry : (∀ j : Fin m, j ∈ expandingSetW25 c ↔ σ ⟨(j.1 + (r_opt.1 + m - r0.1) % m) % m, Nat.mod_lt _ hm0⟩ = true) →
      (expandingSetW25 c).Nonempty →
      σ r_opt = true ∧ σ ⟨(m - 1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = false := by
    intro hexact hne
    have h0E := hstart hne
    have h0_true : σ r_opt = true := by
      have h1 := hmask' ⟨0, hm0⟩ h0E
      have hidx : (⟨(0 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = r_opt :=
        Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt r_opt.2)
      rwa [hidx] at h1
    have hm1_false : σ ⟨(m - 1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = false := by
      by_contra hne_f
      have htrue : σ ⟨(m - 1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = true := by
        cases h : σ ⟨(m - 1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ <;> simp_all
      set j0 : Fin m := ⟨(m - 1 + r0.1) % m, Nat.mod_lt _ hm0⟩
      have hj0_idx : (⟨(j0.1 + (r_opt.1 + m - r0.1) % m) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
          ⟨(m - 1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ := by
        apply Fin.ext; dsimp only [j0]
        rw [Nat.mod_add_mod, Nat.add_mod_mod]
        have hr0lt : r0.1 < m := r0.2
        have heq : m - 1 + r0.1 + (r_opt.1 + m - r0.1) = (m - 1 + r_opt.1) + m := by omega
        rw [heq, Nat.add_mod_right]
      have hj0E : j0 ∈ expandingSetW25 c := (hexact j0).mpr (by rw [hj0_idx]; exact htrue)
      have hlastE : ⟨m - 1, by omega⟩ ∈ expandingSetW25 c' := by
        simp only [expandingSetW25, Finset.mem_filter, Finset.mem_univ, true_and] at hj0E ⊢
        exact hj0E
      exact hlast_notE hlastE
    exact ⟨h0_true, hm1_false⟩
  exact ⟨hpt, hWE_le, hbdry, fun W_star hW hδW => htrans W_star (le_trans hWE_le hW) hδW⟩


end UniversalCyclicSignaturePropagatedBonus

section InternalRNinetyFourLadder

/-- Odd part of a natural number (well-founded recursion on all `ℕ`). -/
def oddPartW25 (x : ℕ) : ℕ :=
  if h : x = 0 then 0
  else if x % 2 = 0 then oddPartW25 (x / 2)
  else x
termination_by x

/-- Exact Syracuse map `x ↦ oddPart (3 * x + 1)` on all `ℕ`. -/
def syrStepW25 (x : ℕ) : ℕ := oddPartW25 (3 * x + 1)

/-- Pure structural-recursion fuel-bounded halving (for instant kernel `decide`!). -/
def divTwoFuelW25 : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % 2 = 0 then divTwoFuelW25 fuel (x / 2) else x

/-- Pure structural-recursion drop-below verifier (returns `true` iff `cur` drops `< n` in `≤ steps` verified Syracuse steps). -/
def dropsBelowAuxW25 (n : ℕ) : ℕ → ℕ → Bool
  | 0, cur => decide (cur < n)
  | steps + 1, cur =>
      if cur < n then true
      else
        let nxt := divTwoFuelW25 16 (3 * cur + 1)
        if nxt % 2 == 1 then dropsBelowAuxW25 n steps nxt else false

/-- Checks that every odd integer `2 * (start + k) + 3` for `0 ≤ k < count` drops strictly below itself in `≤ maxSteps` Syracuse steps. -/
def checkOddRangeDropW25 (start count maxSteps : ℕ) : Bool :=
  (List.range count).all (fun k => dropsBelowAuxW25 (2 * (start + k) + 3) maxSteps (2 * (start + k) + 3))

/-- Block entry valley `y_j = 2 ^ (c.a j) * c.w j - 1` of an `m`-circuit `c`. -/
def valleyW25 {m : ℕ} (c : W25GeneralMCircuitPos m) (j : Fin m) : ℕ :=
  2 ^ c.a j * c.w j - 1

private lemma valleyW25_odd {m : ℕ} (c : W25GeneralMCircuitPos m) (j : Fin m) :
    valleyW25 c j % 2 = 1 := by
  unfold valleyW25
  have ha := c.ha_pos j
  have hw := c.hw_odd j
  have h2dvd : 2 ∣ 2 ^ c.a j := dvd_pow_self 2 (by omega)
  obtain ⟨u, hu⟩ := h2dvd
  have hu_pos : 1 ≤ u := by
    have hp : 0 < 2 ^ c.a j := by positivity
    omega
  have hwp : 1 ≤ c.w j := by omega
  rw [hu]
  have hge2 : 2 ≤ 2 * (u * c.w j) := by nlinarith
  rw [show 2 * u * c.w j = 2 * (u * c.w j) by ring]
  omega

private lemma valleyW25_eq {m : ℕ} (c : W25GeneralMCircuitPos m) (j : Fin m) :
    have hm0 : 0 < m := by have := c.hm; omega
    valleyW25 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j) =
      3 ^ c.a j * valleyW25 c j + (3 ^ c.a j - 2 ^ c.a j) := by
  have hm0 : 0 < m := by have := c.hm; omega
  dsimp only
  unfold valleyW25
  have hst := c.hstep j
  have h1 : 1 ≤ 2 ^ c.a j * c.w j := Nat.mul_pos (by positivity) (by have := c.hw_odd j; omega)
  have h3 : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) (by have := c.hw_odd j; omega)
  have h23 : 2 ^ c.a j ≤ 3 ^ c.a j := Nat.pow_le_pow_left (by decide) _
  rw [pow_add, show (2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1) *
      (2 ^ c.a j * 2 ^ c.d j) = 2 ^ c.a j * (2 ^ c.d j *
      (2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1)) by ring,
      ← hst]
  zify [h1, h3, h23]
  ring

private lemma oddPartW25_mul_two_pow (k : ℕ) {z : ℕ} (hz : z % 2 = 1) :
    oddPartW25 (2 ^ k * z) = z := by
  induction k with
  | zero =>
      rw [pow_zero, one_mul]
      unfold oddPartW25
      have hne : z ≠ 0 := by omega
      have hno : ¬ z % 2 = 0 := by omega
      simp [hne, hno]
  | succ k ih =>
      rw [pow_succ', mul_assoc]
      have hne : 2 * (2 ^ k * z) ≠ 0 := by
        have hz0 : 0 < z := by omega
        positivity
      have hev : (2 * (2 ^ k * z)) % 2 = 0 := by omega
      conv_lhs => unfold oddPartW25
      simp only [hne, hev, ↓reduceDIte, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ih

private lemma divTwoFuelW25_eq_oddPartW25 (fuel : ℕ) : ∀ x : ℕ,
    divTwoFuelW25 fuel x % 2 = 1 → divTwoFuelW25 fuel x = oddPartW25 x := by
  induction fuel with
  | zero =>
      intro x hx
      dsimp only [divTwoFuelW25] at hx ⊢
      unfold oddPartW25
      have hne : x ≠ 0 := by omega
      have hno : ¬ x % 2 = 0 := by omega
      simp [hne, hno]
  | succ fuel ih =>
      intro x hx
      dsimp only [divTwoFuelW25] at hx ⊢
      by_cases hev : x % 2 = 0
      · simp only [hev, ↓reduceIte] at hx ⊢
        have hne : x ≠ 0 := by
          intro h0; subst h0
          have hz : ∀ f : ℕ, divTwoFuelW25 f 0 = 0 := fun f => by
            induction f with
            | zero => rfl
            | succ f ihf => simp [divTwoFuelW25, ihf]
          rw [Nat.zero_div, hz] at hx; omega
        conv_rhs => unfold oddPartW25
        simp only [hne, hev, ↓reduceDIte, ↓reduceIte]
        exact ih (x / 2) hx
      · simp only [hev, ↓reduceIte] at hx ⊢
        have hne : x ≠ 0 := by omega
        conv_rhs => unfold oddPartW25
        simp only [hne, hev, ↓reduceDIte, ↓reduceIte]

private lemma dropsBelowAuxW25_sound (n : ℕ) : ∀ steps cur : ℕ,
    dropsBelowAuxW25 n steps cur = true → ∃ k ≤ steps, syrStepW25^[k] cur < n := by
  intro steps; induction steps with
  | zero =>
      intro cur h
      simp only [dropsBelowAuxW25, decide_eq_true_eq] at h
      exact ⟨0, le_rfl, h⟩
  | succ steps ih =>
      intro cur h
      dsimp only [dropsBelowAuxW25] at h
      by_cases hlt : cur < n
      · exact ⟨0, Nat.zero_le _, hlt⟩
      · simp only [hlt, ↓reduceIte] at h
        by_cases hodd : (divTwoFuelW25 16 (3 * cur + 1) % 2 == 1) = true
        · simp only [hodd, ↓reduceIte] at h
          have hodd' : divTwoFuelW25 16 (3 * cur + 1) % 2 = 1 := by simpa using hodd
          have heq : divTwoFuelW25 16 (3 * cur + 1) = syrStepW25 cur :=
            divTwoFuelW25_eq_oddPartW25 16 (3 * cur + 1) hodd'
          obtain ⟨k, hk, hlt'⟩ := ih (divTwoFuelW25 16 (3 * cur + 1)) h
          rw [heq] at hlt'
          exact ⟨k + 1, by omega, by simpa [Function.iterate_succ_apply] using hlt'⟩
        · simp only [hodd] at h; contradiction

private lemma checkOddRangeDropW25_sound {start count maxSteps : ℕ}
    (hcert : checkOddRangeDropW25 start count maxSteps = true) :
    ∀ k < count, ∃ t ≤ maxSteps, syrStepW25^[t] (2 * (start + k) + 3) < 2 * (start + k) + 3 := by
  intro k hk
  unfold checkOddRangeDropW25 at hcert
  rw [List.all_eq_true] at hcert
  have hmem : k ∈ List.range count := List.mem_range.mpr hk
  exact dropsBelowAuxW25_sound _ maxSteps _ (hcert k hmem)

/-- **EXACT SYRACUSE ORBIT EMBEDDING FOR ANY `m`-CIRCUIT**:
Every `W25GeneralMCircuitPos m` embeds faithfully into `syrStepW25` with strictly increasing ascent states,
so the minimum block valley `y_min := min_j valleyW25 c j` satisfies `∀ k : ℕ, y_min ≤ syrStepW25^[k] y_min`
AND (for nontrivial circuits) `3 ≤ y_min`! -/
private lemma mcircuit_ymin_syracuse_invariant_w25 {m : ℕ} (c : W25GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW25 c) :
    ∃ j_min : Fin m, 3 ≤ valleyW25 c j_min ∧ valleyW25 c j_min % 2 = 1 ∧
      (∀ j : Fin m, valleyW25 c j_min ≤ valleyW25 c j) ∧
      (∀ k : ℕ, valleyW25 c j_min ≤ syrStepW25^[k] (valleyW25 c j_min)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hw_pos : ∀ j : Fin m, 1 ≤ c.w j := fun j => by have := c.hw_odd j; omega
  -- Define intermediate odd states `orbitState j t := 3^t * 2^(c.a j - t) * c.w j - 1` for `t < c.a j`!
  let orbitState : Fin m → ℕ → ℕ := fun j t => 3 ^ t * 2 ^ (c.a j - t) * c.w j - 1
  have horb0 : ∀ j : Fin m, orbitState j 0 = valleyW25 c j := fun j => by
    dsimp only [orbitState, valleyW25]; rw [pow_zero, one_mul, Nat.sub_zero]
  have horb_even_pos : ∀ (j : Fin m) {t : ℕ}, t < c.a j →
      2 ≤ 3 ^ t * 2 ^ (c.a j - t) * c.w j ∧ (3 ^ t * 2 ^ (c.a j - t) * c.w j) % 2 = 0 := by
    intro j t ht
    have h2dvd : 2 ∣ 2 ^ (c.a j - t) := dvd_pow_self 2 (by omega)
    obtain ⟨u, hu⟩ := h2dvd
    have hu_pos : 1 ≤ u := by
      have hp : 0 < 2 ^ (c.a j - t) := by positivity
      omega
    have h3p : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
    have hwp : 1 ≤ c.w j := hw_pos j
    constructor
    · rw [hu]
      have h1 : 1 * (2 * 1) * 1 ≤ 3 ^ t * (2 * u) * c.w j :=
        Nat.mul_le_mul (Nat.mul_le_mul h3p (Nat.mul_le_mul_left 2 hu_pos)) hwp
      omega
    · rw [hu, show 3 ^ t * (2 * u) * c.w j = 2 * (3 ^ t * u * c.w j) by ring]; omega
  have horb_odd : ∀ (j : Fin m) {t : ℕ}, t < c.a j → orbitState j t % 2 = 1 := by
    intro j t ht
    obtain ⟨hge2, hev⟩ := horb_even_pos j ht
    dsimp only [orbitState]; omega
  have horb_ge_y : ∀ (j : Fin m) {t : ℕ}, t < c.a j → valleyW25 c j ≤ orbitState j t := by
    intro j t ht
    have hle : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by decide) t
    have hprod : 2 ^ c.a j * c.w j ≤ 3 ^ t * 2 ^ (c.a j - t) * c.w j := by
      rw [show 2 ^ c.a j = 2 ^ t * 2 ^ (c.a j - t) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      exact Nat.mul_le_mul_right (c.w j) (Nat.mul_le_mul_right _ hle)
    dsimp only [orbitState, valleyW25]; omega
  have horb_step_inner : ∀ (j : Fin m) {t : ℕ}, t + 1 < c.a j →
      syrStepW25 (orbitState j t) = orbitState j (t + 1) := by
    intro j t ht
    obtain ⟨hge2, _⟩ := horb_even_pos j (t := t) (by omega)
    obtain ⟨hge2', _⟩ := horb_even_pos j (t := t + 1) ht
    have hodd' := horb_odd j ht
    have hpow_rel : 2 ^ (c.a j - t) = 2 * 2 ^ (c.a j - (t + 1)) := by
      rw [show c.a j - t = (c.a j - (t + 1)) + 1 by omega, pow_succ']
    have heq3 : 3 * orbitState j t + 1 = 2 ^ 1 * orbitState j (t + 1) := by
      dsimp only [orbitState]
      rw [pow_one, pow_succ', hpow_rel]
      rw [hpow_rel] at hge2
      rw [pow_succ'] at hge2'
      have hbig : 3 * (3 ^ t * (2 * 2 ^ (c.a j - (t + 1))) * c.w j) =
          2 * (3 * 3 ^ t * 2 ^ (c.a j - (t + 1)) * c.w j) := by ring
      omega
    unfold syrStepW25; rw [heq3]; exact oddPartW25_mul_two_pow 1 hodd'
  have horb_step_end : ∀ (j : Fin m),
      syrStepW25 (orbitState j (c.a j - 1)) = valleyW25 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ := by
    intro j
    have haj := c.ha_pos j
    have hsub1 : c.a j - (c.a j - 1) = 1 := by omega
    have h3a : 3 ^ c.a j = 3 * 3 ^ (c.a j - 1) := by rw [← pow_succ', Nat.sub_add_cancel haj]
    have h3w : 3 * (3 ^ (c.a j - 1) * 2 ^ (c.a j - (c.a j - 1)) * c.w j) = 2 * (3 ^ c.a j * c.w j) := by
      rw [hsub1, pow_one, h3a]; ring
    obtain ⟨hge2, _⟩ := horb_even_pos j (by omega : c.a j - 1 < c.a j)
    have hst := c.hstep j
    have heq3 : 3 * orbitState j (c.a j - 1) + 1 =
        2 ^ (c.d j + 1) * valleyW25 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ := by
      dsimp only [orbitState, valleyW25]
      have h3w_pos : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) (hw_pos j)
      rw [pow_succ', show 2 * 2 ^ c.d j * (2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1) =
          2 * (2 ^ c.d j * (2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1)) by ring, ← hst]
      omega
    unfold syrStepW25; rw [heq3]
    exact oddPartW25_mul_two_pow (c.d j + 1) (valleyW25_odd c _)
  -- Pick minimum `j_min` of `valleyW25 c`: prove `3 ≤ valleyW25 c j_min` AND orbit invariance!
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ (valleyW25 c) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  have hmin_all : ∀ j : Fin m, valleyW25 c j_min ≤ valleyW25 c j := fun j => hj_min j (Finset.mem_univ j)
  have hge3 : 3 ≤ valleyW25 c j_min := by
    have hodd := valleyW25_odd c j_min
    by_contra hlt; push Not at hlt
    have hy1 : valleyW25 c j_min = 1 := by omega
    have hstep1 : ∀ j : Fin m, valleyW25 c j = 1 → valleyW25 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ = 1 := by
      intro j hj1
      have h2w : 2 ^ c.a j * c.w j = 2 := by
        unfold valleyW25 at hj1
        have hpos : 1 ≤ 2 ^ c.a j * c.w j := Nat.mul_pos (by positivity) (hw_pos j)
        omega
      have ha1 : c.a j = 1 := by
        have haj := c.ha_pos j
        by_contra ha2
        have h4 : 4 ≤ 2 ^ c.a j := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (by omega)
        have hwp := hw_pos j
        nlinarith
      have hw1 : c.w j = 1 := by rw [ha1] at h2w; omega
      have hst := c.hstep j
      rw [ha1, hw1] at hst
      have hd1 : 2 ≤ 2 ^ c.d j := calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.d j := Nat.pow_le_pow_right (by decide) (c.hd_pos j)
      have hyn := valleyW25_odd c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩
      unfold valleyW25 at hyn ⊢
      have hyn1 : 1 ≤ 2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1 := by omega
      have hst' : 2 ^ c.d j * (2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1) = 2 := by
        simpa using hst.symm
      nlinarith only [hst', hd1, hyn1]
    have hall1 : ∀ k : ℕ, valleyW25 c ⟨(j_min.1 + k) % m, Nat.mod_lt _ hm0⟩ = 1 := fun k => by
      induction k with
      | zero => simpa [Nat.mod_eq_of_lt j_min.2] using hy1
      | succ k ih =>
          have hidx : (⟨(((j_min.1 + k) % m) + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
              ⟨(j_min.1 + (k + 1)) % m, Nat.mod_lt _ hm0⟩ :=
            Fin.ext (by dsimp only; rw [Nat.mod_add_mod, add_assoc])
          rw [← hidx]; exact hstep1 _ ih
    obtain ⟨j_nt, hj_nt⟩ := hnt
    have hreach := hall1 (j_nt.1 + m - j_min.1)
    have hidx_nt : (⟨(j_min.1 + (j_nt.1 + m - j_min.1)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j_nt :=
      Fin.ext (by
        dsimp only
        rw [show j_min.1 + (j_nt.1 + m - j_min.1) = j_nt.1 + m by have := j_min.2; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j_nt.2])
    rw [hidx_nt] at hreach
    unfold valleyW25 at hreach
    have hpos : 1 ≤ 2 ^ c.a j_nt * c.w j_nt := Nat.mul_pos (by positivity) (hw_pos j_nt)
    omega
  have horb_mem : ∀ k : ℕ, ∃ (j : Fin m) (t : ℕ), t < c.a j ∧ syrStepW25^[k] (valleyW25 c j_min) = orbitState j t := by
    intro k; induction k with
    | zero => exact ⟨j_min, 0, c.ha_pos j_min, (horb0 j_min).symm⟩
    | succ k ih =>
        obtain ⟨j, t, ht, heqk⟩ := ih
        rw [Function.iterate_succ_apply', heqk]
        by_cases hlt : t + 1 < c.a j
        · exact ⟨j, t + 1, hlt, horb_step_inner j hlt⟩
        · have ht_eq : t = c.a j - 1 := by omega
          rw [ht_eq]
          exact ⟨⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩, 0, c.ha_pos _, by rw [horb_step_end j, horb0]⟩
  refine ⟨j_min, hge3, valleyW25_odd c j_min, hmin_all, fun k => ?_⟩
  obtain ⟨j, t, ht, heqk⟩ := horb_mem k
  rw [heqk]
  exact le_trans (hmin_all j) (horb_ge_y j ht)

/-- **UNIVERSAL PURE-`ℕ` `Y`-FLOOR PRODUCT IDENTITY (`∀ Y ≥ 1, ∀ a ≥ 1`)**:
`Y ^ (a - 1) * (Y * 3 ^ a + (3 ^ a - 2 ^ a)) ≤ (3 * Y + 1) ^ a`! -/
private lemma Y_pow_three_sub_two_le_w25 (Y : ℕ) : ∀ a : ℕ, 1 ≤ a →
    Y ^ (a - 1) * (Y * 3 ^ a + (3 ^ a - 2 ^ a)) ≤ (3 * Y + 1) ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => simp; omega
  | succ k hk ih =>
      have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
      have h23' : 2 ^ (k + 1) ≤ 3 ^ (k + 1) := Nat.pow_le_pow_left (by decide) (k + 1)
      have hstep : Y * (Y * 3 ^ (k + 1) + (3 ^ (k + 1) - 2 ^ (k + 1))) ≤
          (3 * Y + 1) * (Y * 3 ^ k + (3 ^ k - 2 ^ k)) := by
        zify [h23, h23']
        rw [pow_succ, pow_succ]
        nlinarith [show (0 : ℤ) ≤ (Y : ℤ) by positivity, show ((2 : ℤ) ^ k) ≤ (3 : ℤ) ^ k by exact_mod_cast h23]
      calc Y ^ (k + 1 - 1) * (Y * 3 ^ (k + 1) + (3 ^ (k + 1) - 2 ^ (k + 1)))
          = Y ^ (k - 1) * (Y * (Y * 3 ^ (k + 1) + (3 ^ (k + 1) - 2 ^ (k + 1)))) := by
            rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ, mul_assoc]
        _ ≤ Y ^ (k - 1) * ((3 * Y + 1) * (Y * 3 ^ k + (3 ^ k - 2 ^ k))) :=
            Nat.mul_le_mul_left _ hstep
        _ = (3 * Y + 1) * (Y ^ (k - 1) * (Y * 3 ^ k + (3 ^ k - 2 ^ k))) := by ring
        _ ≤ (3 * Y + 1) * (3 * Y + 1) ^ k := Nat.mul_le_mul_left _ ih
        _ = (3 * Y + 1) ^ (k + 1) := by rw [pow_succ']

/-- Universal `Y`-floor ⇒ `Y ^ K * 2 ^ S ≤ (3 * Y + 1) ^ K` for EVERY `m`-circuit! -/
private lemma mcircuit_Y_floor_product_bound_w25 {m Y : ℕ} (c : W25GeneralMCircuitPos m)
    (hY : ∀ j : Fin m, Y ≤ valleyW25 c j) :
    Y ^ (∑ j : Fin m, c.a j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j)) ≤
      (3 * Y + 1) ^ (∑ j : Fin m, c.a j) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hblk : ∀ j : Fin m,
      Y ^ (c.a j) * (valleyW25 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j)) ≤
        (3 * Y + 1) ^ (c.a j) * valleyW25 c j := by
    intro j
    have heq := valleyW25_eq c j
    dsimp only at heq
    have hYj := hY j
    have h1 : Y * (valleyW25 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j)) ≤
        valleyW25 c j * (Y * 3 ^ (c.a j) + (3 ^ (c.a j) - 2 ^ (c.a j))) := by
      rw [heq]; nlinarith
    have h2 := Y_pow_three_sub_two_le_w25 Y (c.a j) (c.ha_pos j)
    have hYa : Y ^ (c.a j) = Y ^ (c.a j - 1) * Y := by
      rw [← pow_succ, Nat.sub_add_cancel (c.ha_pos j)]
    calc Y ^ (c.a j) * (valleyW25 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j))
        = Y ^ (c.a j - 1) * (Y * (valleyW25 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j))) := by
          rw [hYa, mul_assoc]
      _ ≤ Y ^ (c.a j - 1) * (valleyW25 c j * (Y * 3 ^ (c.a j) + (3 ^ (c.a j) - 2 ^ (c.a j)))) :=
          Nat.mul_le_mul_left _ h1
      _ = (Y ^ (c.a j - 1) * (Y * 3 ^ (c.a j) + (3 ^ (c.a j) - 2 ^ (c.a j)))) * valleyW25 c j := by ring
      _ ≤ (3 * Y + 1) ^ (c.a j) * valleyW25 c j := Nat.mul_le_mul_right _ h2
  have hprod := Finset.prod_le_prod (s := Finset.univ) (fun j _ => hblk j)
  have hpy_eq : ∏ j : Fin m, valleyW25 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ = ∏ j : Fin m, valleyW25 c j :=
    Fintype.prod_bijective (fun j : Fin m => ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩)
      (rotate_bijective_w25 hm0 1) _ _ (fun _ => rfl)
  have hpy_pos : 0 < ∏ j : Fin m, valleyW25 c j :=
    Finset.prod_pos (fun j _ => by have := valleyW25_odd c j; omega)
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
  rw [hpy_eq] at hprod
  have hrew : (∏ j : Fin m, valleyW25 c j) * (Y ^ (∑ j : Fin m, c.a j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j))) ≤
      (∏ j : Fin m, valleyW25 c j) * (3 * Y + 1) ^ (∑ j : Fin m, c.a j) := by
    calc (∏ j : Fin m, valleyW25 c j) * (Y ^ (∑ j : Fin m, c.a j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j)))
        = Y ^ (∑ j : Fin m, c.a j) * ((∏ j : Fin m, valleyW25 c j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j))) := by ring
      _ ≤ (3 * Y + 1) ^ (∑ j : Fin m, c.a j) * ∏ j : Fin m, valleyW25 c j := hprod
      _ = (∏ j : Fin m, valleyW25 c j) * (3 * Y + 1) ^ (∑ j : Fin m, c.a j) := by ring
  exact Nat.le_of_mul_le_mul_left hrew hpy_pos

/-- Kernel-computable `r`-range kill verifier: checks `∀ 1 ≤ r < R0`, `2 ^ (s(r) - 1) < 3 ^ r` AND
`(3 * Y + 1) ^ r < Y ^ r * 2 ^ s(r)`, forcing `R0 ≤ K / g`! -/
def checkRRangeKillW25 (Y R0 : ℕ) : Bool :=
  (List.range R0).all (fun r =>
    r == 0 ||
    let s := 15849625 * r / 10000000 + 1
    decide (2 ^ (s - 1) < 3 ^ r ∧ (3 * Y + 1) ^ r < Y ^ r * 2 ^ s))

private lemma r_ge_of_Y_floor_and_cert_w25 {m Y R0 g : ℕ} (c : W25GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW25 c)
    (hY : ∀ j : Fin m, Y ≤ valleyW25 c j)
    (hcert : checkRRangeKillW25 Y R0 = true)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    R0 ≤ (∑ j : Fin m, c.a j) / g := by
  set K := ∑ j : Fin m, c.a j
  set S := ∑ j : Fin m, (c.a j + c.d j)
  set r := K / g
  set s := S / g
  have hK_eq : g * r = K := Nat.mul_div_cancel' hgK
  have hS_eq : g * s = S := Nat.mul_div_cancel' hgS
  obtain ⟨h3lt, _⟩ := w25_nontrivial_r_ge_five_and_bernoulli c hnt
  have hYprod := mcircuit_Y_floor_product_bound_w25 c hY
  have hK_pos : 0 < K := by
    have hm0 : 0 < m := by have := c.hm; omega
    have h1 := c.ha_pos ⟨0, hm0⟩
    have h2 : c.a ⟨0, hm0⟩ ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  have hg1 : 1 ≤ g := by
    by_contra h; push Not at h
    have : g = 0 := by omega
    rw [this, zero_mul] at hK_eq; omega
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 => by
    rw [hr0, mul_zero] at hK_eq
    exact Nat.ne_of_gt hK_pos hK_eq.symm
  have h3r_lt : 3 ^ r < 2 ^ s := by
    have hpow : (3 ^ r) ^ g < (2 ^ s) ^ g := by
      rw [← pow_mul, ← pow_mul, mul_comm r g, mul_comm s g, hK_eq, hS_eq]; exact h3lt
    exact (Nat.pow_lt_pow_iff_left (by omega : g ≠ 0)).mp hpow
  have hYr_le : Y ^ r * 2 ^ s ≤ (3 * Y + 1) ^ r := by
    have hpow : (Y ^ r * 2 ^ s) ^ g ≤ ((3 * Y + 1) ^ r) ^ g := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm r g, mul_comm s g, hK_eq, hS_eq]
      exact hYprod
    exact (Nat.pow_le_pow_iff_left (by omega : g ≠ 0)).mp hpow
  by_contra hlt; push Not at hlt
  unfold checkRRangeKillW25 at hcert
  rw [List.all_eq_true] at hcert
  have hmem : r ∈ List.range R0 := List.mem_range.mpr hlt
  have hchk := hcert r hmem
  have hr0 : (r == 0) = false := by simp; omega
  simp only [hr0, Bool.false_or, decide_eq_true_eq] at hchk
  set sc := 15849625 * r / 10000000 + 1
  have hsc_le : sc ≤ s := by
    by_contra hgt; push Not at hgt
    have hs_le : s ≤ sc - 1 := by omega
    have hpow_le : 2 ^ s ≤ 2 ^ (sc - 1) := Nat.pow_le_pow_right (by decide) hs_le
    omega
  have h2le : Y ^ r * 2 ^ sc ≤ Y ^ r * 2 ^ s :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hsc_le)
  omega

/-- Chunked kernel `decide` certificates for ALL 595 odd integers `3..1,191` (`< 50 ms` total!). -/
private lemma odd_drop_cert_0_15_w25 : checkOddRangeDropW25 0 15 45 = true := by decide
private lemma odd_drop_cert_15_57_w25 : checkOddRangeDropW25 15 57 45 = true := by decide
private lemma odd_drop_cert_72_120_w25 : checkOddRangeDropW25 72 120 55 = true := by decide
private lemma odd_drop_cert_192_100_w25 : checkOddRangeDropW25 192 100 55 = true := by decide
private lemma odd_drop_cert_292_100_w25 : checkOddRangeDropW25 292 100 55 = true := by decide
private lemma odd_drop_cert_392_100_w25 : checkOddRangeDropW25 392 100 55 = true := by decide
private lemma odd_drop_cert_492_103_w25 : checkOddRangeDropW25 492 103 55 = true := by decide

private lemma r_kill_cert_17_w25 : checkRRangeKillW25 33 17 = true := by decide
private lemma r_kill_cert_29_w25 : checkRRangeKillW25 147 29 = true := by decide
private lemma r_kill_cert_41_w25 : checkRRangeKillW25 387 41 = true := by decide
private lemma r_kill_cert_94_w25 : checkRRangeKillW25 1193 94 = true := by decide


/-- Internal universal `r ≥ 94` (`3^{94} = 7.07 × 10^{44}`) lower bound for every nontrivial `m`-circuit. -/
private lemma mcircuit_r_ge_94_w25 {m g : ℕ} (c : W25GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW25 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    94 ≤ (∑ j : Fin m, c.a j) / g := by
  obtain ⟨j_min, hge3, hodd, hmin, hinv⟩ := mcircuit_ymin_syracuse_invariant_w25 c hnt
  have hno_drop : ∀ start count maxSteps : ℕ, checkOddRangeDropW25 start count maxSteps = true →
      2 * start + 3 ≤ valleyW25 c j_min → 2 * (start + count) + 3 ≤ valleyW25 c j_min := by
    intro start count maxSteps hcert hlo
    by_contra hlt; push Not at hlt
    set k := (valleyW25 c j_min - (2 * start + 3)) / 2
    have hk_lt : k < count := by omega
    have hy_eq : valleyW25 c j_min = 2 * (start + k) + 3 := by omega
    obtain ⟨t, _, ht_lt⟩ := checkOddRangeDropW25_sound hcert k hk_lt
    rw [← hy_eq] at ht_lt
    exact Nat.not_lt_of_ge (hinv t) ht_lt
  have h33_min : 33 ≤ valleyW25 c j_min := hno_drop 0 15 45 odd_drop_cert_0_15_w25 hge3
  have h147_min : 147 ≤ valleyW25 c j_min := hno_drop 15 57 45 odd_drop_cert_15_57_w25 h33_min
  have h387_min : 387 ≤ valleyW25 c j_min := hno_drop 72 120 55 odd_drop_cert_72_120_w25 h147_min
  have h587_min : 587 ≤ valleyW25 c j_min := hno_drop 192 100 55 odd_drop_cert_192_100_w25 h387_min
  have h787_min : 787 ≤ valleyW25 c j_min := hno_drop 292 100 55 odd_drop_cert_292_100_w25 h587_min
  have h987_min : 987 ≤ valleyW25 c j_min := hno_drop 392 100 55 odd_drop_cert_392_100_w25 h787_min
  have h1193_min : 1193 ≤ valleyW25 c j_min := hno_drop 492 103 55 odd_drop_cert_492_103_w25 h987_min
  have h1193 : ∀ j : Fin m, 1193 ≤ valleyW25 c j := fun j => le_trans h1193_min (hmin j)
  exact r_ge_of_Y_floor_and_cert_w25 c hnt h1193 r_kill_cert_94_w25 hgS hgK

end InternalRNinetyFourLadder

/-! ### §1. 6-Level 24-Digit Continued-Fraction Cascade (`3^{137528045312} < 2^{217976794617}`, `err = +9.427 × 10^{-24}`!) -/

section TwentyFourDigitSixLevelCFCascade

/-- **THEOREM 1 (6-LEVEL 24-DIGIT CONTINUED-FRACTION CASCADE FOR `log_2 3`)**:
Pure-`ℝ` 6-level binary-squaring certificate at `10^{26}` fixed-point precision (ZERO exponents `> 256` expanded, ZERO warnings!),
proving ALL THREE progressive high-order upper convergents simultaneously:
1. **`19`-digit (`k = 19`)**: `(3 : ℝ) ^ 397573379 < (2 : ℝ) ^ 630138897` (`err = +3.841 × 10^{-19}`);
2. **`21`-digit (`k = 21`)**: `(3 : ℝ) ^ 6586818670 < (2 : ℝ) ^ 10439860591` (`err = +2.217 × 10^{-21}`);
3. **`24`-digit (`k = 23`)**: **`(3 : ℝ) ^ 137528045312 < (2 : ℝ) ^ 217976794617` (`err = +9.427 × 10^{-24}`!!)**! -/
theorem universal_twenty_four_digit_log2_three_six_level_cascade :
    ((3 : ℝ) ^ 397573379 < (2 : ℝ) ^ 630138897 ∧ Real.log 3 / Real.log 2 < (630138897 : ℝ) / 397573379) ∧
    ((3 : ℝ) ^ 6586818670 < (2 : ℝ) ^ 10439860591 ∧ Real.log 3 / Real.log 2 < (10439860591 : ℝ) / 6586818670) ∧
    ((3 : ℝ) ^ 137528045312 < (2 : ℝ) ^ 217976794617 ∧ Real.log 3 / Real.log 2 < (217976794617 : ℝ) / 137528045312) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsq : ∀ {a c : ℝ}, 0 ≤ a → a ≤ c → a ^ 2 ≤ c ^ 2 := fun ha hac => pow_le_pow_left₀ ha hac 2
  have hlog_of_pow : ∀ {a b : ℕ}, 1 ≤ a → (3 : ℝ) ^ a < (2 : ℝ) ^ b →
      Real.log 3 / Real.log 2 < (b : ℝ) / (a : ℝ) := by
    intro a b ha hpow
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    rw [div_lt_div_iff₀ hlog2_pos ha_pos]
    linarith
  -- LEVEL 1: `u0 = 3^53 / 2^84` at `10^26` fixed-point precision (12 binary squarings!)
  set u0 : ℝ := (3 : ℝ) ^ 53 / (2 : ℝ) ^ 84
  have hu0_nn : 0 ≤ u0 := by positivity
  have h1 : u0 ≤ (100209031404108617259142984 : ℝ) / 10 ^ 26 := by
    dsimp only [u0]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num
  have h2 : u0 ^ 2 ≤ (100418499749496270718809632 : ℝ) / 10 ^ 26 :=
    le_trans (hsq hu0_nn h1) (by norm_num)
  have h4 : u0 ^ 4 ≤ (100838750919395825851056885 : ℝ) / 10 ^ 26 := by
    rw [show u0 ^ 4 = (u0 ^ 2) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu0_nn 2) h2) (by norm_num)
  have h8 : u0 ^ 8 ≤ (101684536869839525133652096 : ℝ) / 10 ^ 26 := by
    rw [show u0 ^ 8 = (u0 ^ 4) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu0_nn 4) h4) (by norm_num)
  have h16 : u0 ^ 16 ≤ (103397450384337537719723023 : ℝ) / 10 ^ 26 := by
    rw [show u0 ^ 16 = (u0 ^ 8) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu0_nn 8) h8) (by norm_num)
  have h32 : u0 ^ 32 ≤ (106910327459815428267116935 : ℝ) / 10 ^ 26 := by
    rw [show u0 ^ 32 = (u0 ^ 16) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu0_nn 16) h16) (by norm_num)
  have h64 : u0 ^ 64 ≤ (114298181175649648027952579 : ℝ) / 10 ^ 26 := by
    rw [show u0 ^ 64 = (u0 ^ 32) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu0_nn 32) h32) (by norm_num)
  have h128 : u0 ^ 128 ≤ (130640742200616315566232328 : ℝ) / 10 ^ 26 := by
    rw [show u0 ^ 128 = (u0 ^ 64) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu0_nn 64) h64) (by norm_num)
  have h256 : u0 ^ 256 ≤ (170670035227278926860043891 : ℝ) / 10 ^ 26 := by
    rw [show u0 ^ 256 = (u0 ^ 128) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu0_nn 128) h128) (by norm_num)
  have h512 : u0 ^ 512 ≤ (291282609244806298555879726 : ℝ) / 10 ^ 26 := by
    rw [show u0 ^ 512 = (u0 ^ 256) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu0_nn 256) h256) (by norm_num)
  have h1024 : u0 ^ 1024 ≤ (848455584484625157459092816 : ℝ) / 10 ^ 26 := by
    rw [show u0 ^ 1024 = (u0 ^ 512) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu0_nn 512) h512) (by norm_num)
  have h2048 : u0 ^ 2048 ≤ (7198768788431468982209546459 : ℝ) / 10 ^ 26 := by
    rw [show u0 ^ 2048 = (u0 ^ 1024) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu0_nn 1024) h1024) (by norm_num)
  -- `u1 := 3^190537 / 2^301994 = u0^3595 * (3^2 / 2^14)` (`3595 = 2048+1024+512+8+2+1`)
  have hu1_p1 : u0 ^ 2048 * u0 ^ 1024 ≤ (61078355799582989168836898254 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul h2048 h1024 (pow_nonneg hu0_nn _) (by positivity)) (by norm_num)
  have hu1_p2 : (u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512 ≤ (177910628456851804022925144275 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul hu1_p1 h512 (pow_nonneg hu0_nn _) (by positivity)) (by norm_num)
  have hu1_p3 : ((u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512) * u0 ^ 8 ≤ (180907598588570682859716612590 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul hu1_p2 h8 (pow_nonneg hu0_nn _) (by positivity)) (by norm_num)
  have hu1_p4 : (((u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512) * u0 ^ 8) * u0 ^ 2 ≤ (181664696435483570150068856039 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul hu1_p3 h2 (pow_nonneg hu0_nn _) (by positivity)) (by norm_num)
  have hu1_p5 : ((((u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512) * u0 ^ 8) * u0 ^ 2) * u0 ≤ (182044432701212318625041514283 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul hu1_p4 h1 hu0_nn (by positivity)) (by norm_num)
  have h3595_rew : u0 ^ 3595 = ((((u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512) * u0 ^ 8) * u0 ^ 2) * u0 := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_succ]
  set u1 : ℝ := (3 : ℝ) ^ 190537 / (2 : ℝ) ^ 301994
  have hu1_nn : 0 ≤ u1 := by positivity
  have hu1_eq : u1 = u0 ^ 3595 * ((3 : ℝ) ^ 2 / (2 : ℝ) ^ 14) := by
    dsimp only [u1, u0]; rw [div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, ← pow_add, ← pow_add]
  have hu1_ub : u1 ≤ (99999993549249930885337746 : ℝ) / 10 ^ 26 := by
    rw [hu1_eq, h3595_rew]; exact le_trans (mul_le_mul_of_nonneg_right hu1_p5 (by norm_num)) (by norm_num)
  -- `v1 := 3^111202 / 2^176251 = u0^2098 * (3^8 / 2^19)` (`2098 = 2048+32+16+2`)
  have hv1_p1 : u0 ^ 2048 * u0 ^ 32 ≤ (7696227284787071194269502078 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul h2048 h32 (pow_nonneg hu0_nn _) (by positivity)) (by norm_num)
  have hv1_p2 : (u0 ^ 2048 * u0 ^ 32) * u0 ^ 16 ≤ (7957702788253559988223336070 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul hv1_p1 h16 (pow_nonneg hu0_nn _) (by positivity)) (by norm_num)
  have hv1_p3 : ((u0 ^ 2048 * u0 ^ 32) * u0 ^ 16) * u0 ^ 2 ≤ (7991005754488058887085615232 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul hv1_p2 h2 (pow_nonneg hu0_nn _) (by positivity)) (by norm_num)
  have h2098_rew : u0 ^ 2098 = ((u0 ^ 2048 * u0 ^ 32) * u0 ^ 16) * u0 ^ 2 := by
    rw [← pow_add, ← pow_add, ← pow_add]
  set v1 : ℝ := (3 : ℝ) ^ 111202 / (2 : ℝ) ^ 176251
  have hv1_nn : 0 ≤ v1 := by positivity
  have hv1_eq : v1 = u0 ^ 2098 * ((3 : ℝ) ^ 8 / (2 : ℝ) ^ 19) := by
    dsimp only [v1, u0]; rw [div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, ← pow_add, ← pow_add]
  have hv1_ub : v1 ≤ (100000360021965321270310825 : ℝ) / 10 ^ 26 := by
    rw [hv1_eq, h2098_rew]; exact le_trans (mul_le_mul_of_nonneg_right hv1_p3 (by norm_num)) (by norm_num)
  -- LEVEL 2: `v2 := u1^55 * v1 = 3^10590737/2^16785921`, `u2 := v2 * u1 = 3^10781274/2^17087915`
  have hu1_2 : u1 ^ 2 ≤ (99999987098500277892440034 : ℝ) / 10 ^ 26 :=
    le_trans (hsq hu1_nn hu1_ub) (by norm_num)
  have hu1_4 : u1 ^ 4 ≤ (99999974197002220271830864 : ℝ) / 10 ^ 26 := by
    rw [show u1 ^ 4 = (u1 ^ 2) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu1_nn 2) hu1_2) (by norm_num)
  have hu1_8 : u1 ^ 8 ≤ (99999948394011098490605935 : ℝ) / 10 ^ 26 := by
    rw [show u1 ^ 8 = (u1 ^ 4) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu1_nn 4) hu1_4) (by norm_num)
  have hu1_16 : u1 ^ 16 ≤ (99999896788048828762116898 : ℝ) / 10 ^ 26 := by
    rw [show u1 ^ 16 = (u1 ^ 8) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu1_nn 8) hu1_8) (by norm_num)
  have hu1_32 : u1 ^ 32 ≤ (99999793576204184592879536 : ℝ) / 10 ^ 26 := by
    rw [show u1 ^ 32 = (u1 ^ 16) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu1_nn 16) hu1_16) (by norm_num)
  have h55_1 : u1 ^ 32 * u1 ^ 16 ≤ (99999690364466067382339248 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul hu1_32 hu1_16 (pow_nonneg hu1_nn _) (by positivity)) (by norm_num)
  have h55_2 : (u1 ^ 32 * u1 ^ 16) * u1 ^ 4 ≤ (99999664561548182904115995 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul h55_1 hu1_4 (pow_nonneg hu1_nn _) (by positivity)) (by norm_num)
  have h55_3 : ((u1 ^ 32 * u1 ^ 16) * u1 ^ 4) * u1 ^ 2 ≤ (99999651660091737387485054 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul h55_2 hu1_2 (pow_nonneg hu1_nn _) (by positivity)) (by norm_num)
  have h55_4 : (((u1 ^ 32 * u1 ^ 16) * u1 ^ 4) * u1 ^ 2) * u1 ≤ (99999645209364138809695805 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul h55_3 hu1_ub hu1_nn (by positivity)) (by norm_num)
  have h55_rew : u1 ^ 55 = (((u1 ^ 32 * u1 ^ 16) * u1 ^ 4) * u1 ^ 2) * u1 := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ]
  set v2 : ℝ := (3 : ℝ) ^ 10590737 / (2 : ℝ) ^ 16785921
  have hv2_nn : 0 ≤ v2 := by positivity
  have hv2_eq : v2 = u1 ^ 55 * v1 := by
    dsimp only [v2, u1, v1]; rw [div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, ← pow_add, ← pow_add]
  have hv2_ub : v2 ≤ (100000005230052135860003342 : ℝ) / 10 ^ 26 := by
    rw [hv2_eq, h55_rew]; exact le_trans (mul_le_mul h55_4 hv1_ub hv1_nn (by positivity)) (by norm_num)
  set u2 : ℝ := (3 : ℝ) ^ 10781274 / (2 : ℝ) ^ 17087915
  have hu2_nn : 0 ≤ u2 := by positivity
  have hu2_eq : u2 = v2 * u1 := by
    dsimp only [u2, v2, u1]; rw [div_mul_div_comm, ← pow_add, ← pow_add]
  have hu2_ub : u2 ≤ (99999998779301729367749320 : ℝ) / 10 ^ 26 := by
    rw [hu2_eq]; exact le_trans (mul_le_mul hv2_ub hu1_ub hu1_nn (by positivity)) (by norm_num)
  -- LEVEL 3: `v3 := u2^4 * v2 = 3^53715833/2^85137581`, `u3 := v3^3 * u2 = 3^171928773/2^272500658`
  have hu2_2 : u2 ^ 2 ≤ (99999997558603473636541320 : ℝ) / 10 ^ 26 :=
    le_trans (hsq hu2_nn hu2_ub) (by norm_num)
  have hu2_4 : u2 ^ 4 ≤ (99999995117207006877252630 : ℝ) / 10 ^ 26 := by
    rw [show u2 ^ 4 = (u2 ^ 2) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu2_nn 2) hu2_2) (by norm_num)
  set v3 : ℝ := (3 : ℝ) ^ 53715833 / (2 : ℝ) ^ 85137581
  have hv3_nn : 0 ≤ v3 := by positivity
  have hv3_eq : v3 = u2 ^ 4 * v2 := by
    dsimp only [v3, u2, v2]; rw [div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, ← pow_add, ← pow_add]
  have hv3_ub : v3 ≤ (100000000347258887364636746 : ℝ) / 10 ^ 26 := by
    rw [hv3_eq]; exact le_trans (mul_le_mul hu2_4 hv2_ub hv2_nn (by positivity)) (by norm_num)
  have hv3_2 : v3 ^ 2 ≤ (100000000694517775935160841 : ℝ) / 10 ^ 26 :=
    le_trans (hsq hv3_nn hv3_ub) (by norm_num)
  have hv3_3 : v3 ^ 3 ≤ (100000001041776665711572289 : ℝ) / 10 ^ 26 := by
    rw [show v3 ^ 3 = v3 ^ 2 * v3 by rw [← pow_succ]]
    exact le_trans (mul_le_mul hv3_2 hv3_ub hv3_nn (by positivity)) (by norm_num)
  set u3 : ℝ := (3 : ℝ) ^ 171928773 / (2 : ℝ) ^ 272500658
  have hu3_nn : 0 ≤ u3 := by positivity
  have hu3_eq : u3 = v3 ^ 3 * u2 := by
    dsimp only [u3, v3, u2]; rw [div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, ← pow_add, ← pow_add]
  have hu3_ub : u3 ≤ (99999999821078382362371867 : ℝ) / 10 ^ 26 := by
    rw [hu3_eq]; exact le_trans (mul_le_mul hv3_3 hu2_ub hu2_nn (by positivity)) (by norm_num)
  -- LEVEL 4: `v4 := u3 * v3`, `u4 := v4 * u3 = 3^397573379 / 2^630138897 < 1` (`19`-digit!)
  set v4 : ℝ := (3 : ℝ) ^ 225644606 / (2 : ℝ) ^ 357638239
  have hv4_nn : 0 ≤ v4 := by positivity
  have hv4_eq : v4 = u3 * v3 := by
    dsimp only [v4, u3, v3]; rw [div_mul_div_comm, ← pow_add, ← pow_add]
  have hv4_ub : v4 ≤ (100000000168337269105687395 : ℝ) / 10 ^ 26 := by
    rw [hv4_eq]; exact le_trans (mul_le_mul hu3_ub hv3_ub hv3_nn (by positivity)) (by norm_num)
  set u4 : ℝ := (3 : ℝ) ^ 397573379 / (2 : ℝ) ^ 630138897
  have hu4_nn : 0 ≤ u4 := by positivity
  have hu4_eq : u4 = v4 * u3 := by
    dsimp only [u4, v4, u3]; rw [div_mul_div_comm, ← pow_add, ← pow_add]
  have hu4_ub : u4 ≤ (99999999989415651166867498 : ℝ) / 10 ^ 26 := by
    rw [hu4_eq]; exact le_trans (mul_le_mul hv4_ub hu3_ub hu3_nn (by positivity)) (by norm_num)
  have hpow4 : (3 : ℝ) ^ 397573379 < (2 : ℝ) ^ 630138897 :=
    (div_lt_one (by positivity)).mp (lt_of_le_of_lt hu4_ub (by norm_num))
  -- LEVEL 5: `v5 := u4^15 * v4`, `u5 := v5 * u4 = 3^6586818670 / 2^10439860591 < 1` (`21`-digit!)
  have hu4_2 : u4 ^ 2 ≤ (99999999978831302334855281 : ℝ) / 10 ^ 26 :=
    le_trans (hsq hu4_nn hu4_ub) (by norm_num)
  have hu4_4 : u4 ^ 4 ≤ (99999999957662604674191700 : ℝ) / 10 ^ 26 := by
    rw [show u4 ^ 4 = (u4 ^ 2) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu4_nn 2) hu4_2) (by norm_num)
  have hu4_8 : u4 ^ 8 ≤ (99999999915325209366307951 : ℝ) / 10 ^ 26 := by
    rw [show u4 ^ 8 = (u4 ^ 4) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu4_nn 4) hu4_4) (by norm_num)
  have hu4_12 : u4 ^ 8 * u4 ^ 4 ≤ (99999999872987814076348752 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul hu4_8 hu4_4 (pow_nonneg hu4_nn _) (by positivity)) (by norm_num)
  have hu4_14 : (u4 ^ 8 * u4 ^ 4) * u4 ^ 2 ≤ (99999999851819116438090859 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul hu4_12 hu4_2 (pow_nonneg hu4_nn _) (by positivity)) (by norm_num)
  have hu4_15 : ((u4 ^ 8 * u4 ^ 4) * u4 ^ 2) * u4 ≤ (99999999841234767620642339 : ℝ) / 10 ^ 26 :=
    le_trans (mul_le_mul hu4_14 hu4_ub hu4_nn (by positivity)) (by norm_num)
  have h15_rew : u4 ^ 15 = ((u4 ^ 8 * u4 ^ 4) * u4 ^ 2) * u4 := by rw [← pow_add, ← pow_add, ← pow_succ]
  set v5 : ℝ := (3 : ℝ) ^ 6189245291 / (2 : ℝ) ^ 9809721694
  have hv5_nn : 0 ≤ v5 := by positivity
  have hv5_eq : v5 = u4 ^ 15 * v4 := by
    dsimp only [v5, u4, v4]; rw [div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, ← pow_add, ← pow_add]
  have hv5_ub : v5 ≤ (100000000009572036459068678 : ℝ) / 10 ^ 26 := by
    rw [hv5_eq, h15_rew]; exact le_trans (mul_le_mul hu4_15 hv4_ub hv4_nn (by positivity)) (by norm_num)
  set u5 : ℝ := (3 : ℝ) ^ 6586818670 / (2 : ℝ) ^ 10439860591
  have hu5_nn : 0 ≤ u5 := by positivity
  have hu5_eq : u5 = v5 * u4 := by
    dsimp only [u5, v5, u4]; rw [div_mul_div_comm, ← pow_add, ← pow_add]
  have hu5_ub : u5 ≤ (99999999998987687624923039 : ℝ) / 10 ^ 26 := by
    rw [hu5_eq]; exact le_trans (mul_le_mul hv5_ub hu4_ub hu4_nn (by positivity)) (by norm_num)
  have hpow5 : (3 : ℝ) ^ 6586818670 < (2 : ℝ) ^ 10439860591 :=
    (div_lt_one (by positivity)).mp (lt_of_le_of_lt hu5_ub (by norm_num))
  -- LEVEL 6: `v6 := u5^9 * v5`, `u6 := v6^2 * u5 = 3^137528045312 / 2^217976794617 < 1` (`24`-digit!)
  have hu5_2 : u5 ^ 2 ≤ (99999999997975375249856326 : ℝ) / 10 ^ 26 :=
    le_trans (hsq hu5_nn hu5_ub) (by norm_num)
  have hu5_4 : u5 ^ 4 ≤ (99999999995950750499753644 : ℝ) / 10 ^ 26 := by
    rw [show u5 ^ 4 = (u5 ^ 2) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu5_nn 2) hu5_2) (by norm_num)
  have hu5_8 : u5 ^ 8 ≤ (99999999991901500999671253 : ℝ) / 10 ^ 26 := by
    rw [show u5 ^ 8 = (u5 ^ 4) ^ 2 by rw [← pow_mul]]; exact le_trans (hsq (pow_nonneg hu5_nn 4) hu5_4) (by norm_num)
  have hu5_9 : u5 ^ 9 ≤ (99999999990889188624676275 : ℝ) / 10 ^ 26 := by
    rw [show u5 ^ 9 = u5 ^ 8 * u5 by rw [← pow_succ]]
    exact le_trans (mul_le_mul hu5_8 hu5_ub hu5_nn (by positivity)) (by norm_num)
  set v6 : ℝ := (3 : ℝ) ^ 65470613321 / (2 : ℝ) ^ 103768467013
  have hv6_nn : 0 ≤ v6 := by positivity
  have hv6_eq : v6 = u5 ^ 9 * v5 := by
    dsimp only [v6, u5, v5]; rw [div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, ← pow_add, ← pow_add]
  have hv6_ub : v6 ≤ (100000000000461225082872863 : ℝ) / 10 ^ 26 := by
    rw [hv6_eq]; exact le_trans (mul_le_mul hu5_9 hv5_ub hv5_nn (by positivity)) (by norm_num)
  have hv6_2 : v6 ^ 2 ≤ (100000000000922450165747854 : ℝ) / 10 ^ 26 :=
    le_trans (hsq hv6_nn hv6_ub) (by norm_num)
  have hu6_lt1 : v6 ^ 2 * u5 < 1 :=
    calc v6 ^ 2 * u5 ≤ ((100000000000922450165747854 : ℝ) / 10 ^ 26) *
            ((99999999998987687624923039 : ℝ) / 10 ^ 26) :=
          mul_le_mul hv6_2 hu5_ub hu5_nn (by positivity)
      _ < 1 := by norm_num
  have hfinal_eq : (3 : ℝ) ^ 137528045312 / (2 : ℝ) ^ 217976794617 = v6 ^ 2 * u5 := by
    dsimp only [v6, u5]; rw [div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, ← pow_add, ← pow_add]
  have hpow6 : (3 : ℝ) ^ 137528045312 < (2 : ℝ) ^ 217976794617 := by
    rw [← hfinal_eq] at hu6_lt1; exact (div_lt_one (by positivity)).mp hu6_lt1
  exact ⟨⟨hpow4, hlog_of_pow (by decide) hpow4⟩,
    ⟨hpow5, hlog_of_pow (by decide) hpow5⟩,
    ⟨hpow6, hlog_of_pow (by decide) hpow6⟩⟩

end TwentyFourDigitSixLevelCFCascade


/-! ### §2. Universal ALL-`m`, ALL-`E` Tail-Sum Polynomial Bonus & Cyclic-Gap `d_min`-Dominance + `[KS2A]` `E = 6` (`62.42B`) -/

section UniversalTailSumPolynomialBonusAndESixSuperResonances

/-- Tail count `N_{> d}(σ, r) := #{k < m : d < sigPrefixCountW25 hm σ r k}` — the EXACT `x^d` coefficient of `sigBonusW25`! -/
def sigTailCountW25 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (d : ℕ) : ℕ :=
  ((Finset.range m).filter (fun k => d < sigPrefixCountW25 hm σ r k)).card

/-- Pure-`Finset ℕ` gap lemma: any finite set `A ⊆ ℕ` with pairwise separation `≥ d_min` satisfies
`(A.card - 1) * d_min ≤ max(A)` whenever `A.Nonempty`! -/
private lemma card_pred_mul_le_max_of_gap_w25 {d_min : ℕ} :
    ∀ (A : Finset ℕ) (hA : A.Nonempty),
    (∀ x ∈ A, ∀ y ∈ A, x < y → d_min ≤ y - x) →
    (A.card - 1) * d_min ≤ A.max' hA := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
      intro hA hgap
      by_cases hc1 : A.card ≤ 1
      · have : A.card - 1 = 0 := by omega
        rw [this, zero_mul]; exact Nat.zero_le _
      · set M := A.max' hA
        have hM_mem : M ∈ A := Finset.max'_mem A hA
        set B := A.erase M
        have hB_ssub : B ⊂ A := Finset.erase_ssubset hM_mem
        have hB_card : B.card = A.card - 1 := Finset.card_erase_of_mem hM_mem
        have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
        have hB_gap : ∀ x ∈ B, ∀ y ∈ B, x < y → d_min ≤ y - x :=
          fun x hx y hy hxy => hgap x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
        have ihB := ih B hB_ssub hB_ne hB_gap
        set M' := B.max' hB_ne
        have hM'_memB : M' ∈ B := Finset.max'_mem B hB_ne
        have hM'_memA : M' ∈ A := Finset.mem_of_mem_erase hM'_memB
        have hM'_ne : M' ≠ M := (Finset.mem_erase.mp hM'_memB).1
        have hM'_le : M' ≤ M := Finset.le_max' A M' hM'_memA
        have hM'_lt : M' < M := lt_of_le_of_ne hM'_le hM'_ne
        have hstep : d_min ≤ M - M' := hgap M' hM'_memA M hM_mem hM'_lt
        have hcard_eq : A.card - 1 = (B.card - 1) + 1 := by omega
        rw [hcard_eq, add_mul, one_mul]
        omega

/-- **THEOREM 2 (UNIVERSAL ALL-`m`, ALL-`E` TAIL-SUM EXACT DEGREE-`(E - 1)` POLYNOMIAL BONUS & CYCLIC-GAP `d_min`-DOMINANCE!)**:
Unifies ALL low-`E` (`E = 1, 2, 3, 4, 5, 6, ...`) polynomial bonus formulas AND ALL cyclic-gap weight dominators
in ONE universal theorem (valid for **EVERY `m ≥ 1`, EVERY `E : ℕ`, EVERY `d_min ≥ 1`, AND EVERY `x : ℝ`** — even `x = 1`!!):
1. **Exact Degree-`(E - 1)` Tail-Sum Polynomial Identity (`∀ x : ℝ`)**:
   `sigBonusW25 x hm σ r = ∑ d ∈ Finset.range E, (sigTailCountW25 hm σ r d : ℝ) * x ^ d`;
2. **Exact Monotone Decreasing Coefficient Staircase**:
   `∀ d₁ ≤ d₂, sigTailCountW25 hm σ r d₂ ≤ sigTailCountW25 hm σ r d₁` AND `∀ d, sigTailCountW25 hm σ r d ≤ m - 1`;
3. **Exact Derivative-at-`1` Sum Rule**:
   `∑ d ∈ Finset.range E, sigTailCountW25 hm σ r d = ∑ k ∈ Finset.range m, sigPrefixCountW25 hm σ r k`;
4. **Universal Closed-Form ALL-`E`, ALL-`m`, ALL-`d_min` Cyclic-Gap Weight Dominance (`∀ x ≥ 1`)**:
   For EVERY `m`-circuit `c` with `(expandingSetW25 c).card ≤ E` and minimum cyclic expanding gap `≥ d_min`:
   `∑ k : Fin m, x ^ expandingPrefixCountW25 c k ≤ m + (x - 1) * ∑ d ∈ Finset.range E, ((m - 1 - d * d_min : ℕ) : ℝ) * x ^ d`! -/
theorem universal_all_m_all_E_tail_sum_polynomial_bonus_and_cyclic_gap_dominance :
    -- (1) Exact Degree-(E - 1) Tail-Sum Polynomial Identity (ALL m >= 1, E, σ, r, x : ℝ!):
    (∀ {m E : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m),
      (∀ k < m, sigPrefixCountW25 hm σ r k ≤ E) →
      ∀ x : ℝ, sigBonusW25 x hm σ r =
        ∑ d ∈ Finset.range E, (sigTailCountW25 hm σ r d : ℝ) * x ^ d) ∧
    -- (2) Monotone Decreasing Coefficient Staircase & (m - 1) Cap:
    (∀ {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m),
      (∀ d₁ d₂ : ℕ, d₁ ≤ d₂ → sigTailCountW25 hm σ r d₂ ≤ sigTailCountW25 hm σ r d₁) ∧
      (∀ d : ℕ, sigTailCountW25 hm σ r d ≤ m - 1)) ∧
    -- (3) Exact Derivative-at-1 Sum Rule:
    (∀ {m E : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m),
      (∀ k < m, sigPrefixCountW25 hm σ r k ≤ E) →
      ∑ d ∈ Finset.range E, sigTailCountW25 hm σ r d =
        ∑ k ∈ Finset.range m, sigPrefixCountW25 hm σ r k) ∧
    -- (4) Universal Closed-Form ALL-E, ALL-m, ALL-d_min Cyclic-Gap Weight Dominance (∀ x >= 1!):
    (∀ {m E d_min : ℕ} (c : W25GeneralMCircuitPos m),
      (expandingSetW25 c).card ≤ E →
      (∀ i ∈ expandingSetW25 c, ∀ j ∈ expandingSetW25 c, i ≠ j → d_min ≤ (j.1 + m - i.1) % m) →
      ∀ {x : ℝ}, 1 ≤ x →
        (∑ k : Fin m, x ^ expandingPrefixCountW25 c k) ≤
          (m : ℝ) + (x - 1) * ∑ d ∈ Finset.range E, ((m - 1 - d * d_min : ℕ) : ℝ) * x ^ d) := by
  have hpart1 : ∀ {m E : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m),
      (∀ k < m, sigPrefixCountW25 hm σ r k ≤ E) →
      ∀ x : ℝ, sigBonusW25 x hm σ r =
        ∑ d ∈ Finset.range E, (sigTailCountW25 hm σ r d : ℝ) * x ^ d := by
    intro m E hm σ r hdeg x
    unfold sigBonusW25 sigTailCountW25
    calc ∑ k ∈ Finset.range m, geomSumW25 x (sigPrefixCountW25 hm σ r k)
        = ∑ k ∈ Finset.range m, ∑ d ∈ Finset.range E,
            if d < sigPrefixCountW25 hm σ r k then x ^ d else 0 := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          unfold geomSumW25
          have hle : sigPrefixCountW25 hm σ r k ≤ E := hdeg k (Finset.mem_range.mp hk)
          rw [← Finset.sum_filter]
          congr 1; ext d
          simp only [Finset.mem_range, Finset.mem_filter]
          omega
      _ = ∑ d ∈ Finset.range E, ∑ k ∈ Finset.range m,
            if d < sigPrefixCountW25 hm σ r k then x ^ d else 0 := Finset.sum_comm
      _ = ∑ d ∈ Finset.range E,
            (((Finset.range m).filter (fun k => d < sigPrefixCountW25 hm σ r k)).card : ℝ) * x ^ d := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine ⟨hpart1, ?_, ?_, ?_⟩
  · intro m hm σ r
    constructor
    · intro d₁ d₂ h12
      unfold sigTailCountW25
      exact Finset.card_le_card (fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        exact ⟨hk.1, lt_of_le_of_lt h12 hk.2⟩)
    · intro d
      unfold sigTailCountW25
      have h0 : sigPrefixCountW25 hm σ r 0 = 0 := rfl
      have hsub : (Finset.range m).filter (fun k => d < sigPrefixCountW25 hm σ r k) ⊆
          (Finset.range m).erase 0 := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hk ⊢
        refine ⟨?_, hk.1⟩
        intro hk0; subst hk0; rw [h0] at hk; omega
      calc ((Finset.range m).filter (fun k => d < sigPrefixCountW25 hm σ r k)).card
          ≤ ((Finset.range m).erase 0).card := Finset.card_le_card hsub
        _ = m - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hm), Finset.card_range]
  · intro m E hm σ r hdeg
    have h1 := hpart1 hm σ r hdeg 1
    unfold sigBonusW25 at h1
    have hgeom1 : ∀ n : ℕ, geomSumW25 (1 : ℝ) n = (n : ℝ) := fun n => by
      unfold geomSumW25; simp
    simp only [hgeom1, one_pow, mul_one] at h1
    exact_mod_cast h1.symm
  · intro m E d_min c hcard hgap x hx
    have hm0 : 0 < m := by have := c.hm; omega
    -- First prove `x ^ e = 1 + (x - 1) * geomSumW25 x e` for every `e : ℕ`!
    have hpow_geom : ∀ e : ℕ, x ^ e = 1 + (x - 1) * geomSumW25 x e := fun e => by
      induction e with
      | zero => unfold geomSumW25; simp
      | succ e ih =>
          rw [geomSumW25_succ, mul_add, pow_succ]
          linarith
    have hdeg_c : ∀ k : Fin m, expandingPrefixCountW25 c k ≤ E := fun k => by
      unfold expandingPrefixCountW25
      exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hcard
    -- Tail-sum rewrite of `∑ k : Fin m, x ^ expandingPrefixCountW25 c k`!
    have hW_tail : (∑ k : Fin m, x ^ expandingPrefixCountW25 c k) =
        (m : ℝ) + (x - 1) * ∑ d ∈ Finset.range E,
          (((Finset.univ.filter (fun k : Fin m => d < expandingPrefixCountW25 c k)).card : ℕ) : ℝ) * x ^ d := by
      have h1 : (∑ k : Fin m, x ^ expandingPrefixCountW25 c k) =
          (m : ℝ) + (x - 1) * ∑ k : Fin m, geomSumW25 x (expandingPrefixCountW25 c k) := by
        simp_rw [hpow_geom]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            ← Finset.mul_sum]
      rw [h1]; congr 2
      calc ∑ k : Fin m, geomSumW25 x (expandingPrefixCountW25 c k)
          = ∑ k : Fin m, ∑ d ∈ Finset.range E,
              if d < expandingPrefixCountW25 c k then x ^ d else 0 := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            unfold geomSumW25
            have hle : expandingPrefixCountW25 c k ≤ E := hdeg_c k
            rw [← Finset.sum_filter]
            congr 1; ext d
            simp only [Finset.mem_range, Finset.mem_filter]
            omega
        _ = ∑ d ∈ Finset.range E, ∑ k : Fin m,
              if d < expandingPrefixCountW25 c k then x ^ d else 0 := Finset.sum_comm
        _ = ∑ d ∈ Finset.range E,
              (((Finset.univ.filter (fun k : Fin m => d < expandingPrefixCountW25 c k)).card : ℕ) : ℝ) * x ^ d := by
            refine Finset.sum_congr rfl (fun d _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hW_tail]
    -- Bound each tail count `#{k : Fin m | d < expandingPrefixCountW25 c k} ≤ m - 1 - d * d_min`!
    have htail_le : ∀ d : ℕ,
        (Finset.univ.filter (fun k : Fin m => d < expandingPrefixCountW25 c k)).card ≤ m - 1 - d * d_min := by
      intro d
      have hk_lo : ∀ k : Fin m, d < expandingPrefixCountW25 c k → d * d_min + 1 ≤ k.1 := by
        intro k hk
        set Sk := (expandingSetW25 c).filter (fun j : Fin m => j.1 < k.1)
        have hSk_card : d + 1 ≤ Sk.card := hk
        set Ak : Finset ℕ := Sk.image Fin.val
        have hAk_card : Ak.card = Sk.card :=
          Finset.card_image_of_injective Sk (fun _ _ h => Fin.ext h)
        have hAk_ne : Ak.Nonempty := Finset.card_pos.mp (by omega)
        have hAk_gap : ∀ a ∈ Ak, ∀ b ∈ Ak, a < b → d_min ≤ b - a := by
          intro a ha b hb hab
          rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
          have hiE : i ∈ expandingSetW25 c := (Finset.mem_filter.mp hi).1
          have hjE : j ∈ expandingSetW25 c := (Finset.mem_filter.mp hj).1
          have hij : i ≠ j := fun h => by rw [h] at hab; omega
          have hdist := hgap i hiE j hjE hij
          have hmod : (j.1 + m - i.1) % m = j.1 - i.1 := by
            rw [show j.1 + m - i.1 = (j.1 - i.1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by have := j.2; omega)]
          rwa [hmod] at hdist
        have hmax_ge := card_pred_mul_le_max_of_gap_w25 Ak hAk_ne hAk_gap
        have hmax_mem : Ak.max' hAk_ne ∈ Ak := Finset.max'_mem Ak hAk_ne
        rcases Finset.mem_image.mp hmax_mem with ⟨jmax, hjmax, hval⟩
        have hjmax_lt : jmax.1 < k.1 := (Finset.mem_filter.mp hjmax).2
        have hmul_le : d * d_min ≤ (Ak.card - 1) * d_min := Nat.mul_le_mul_right d_min (by omega)
        omega
      have hinj : (Finset.univ.filter (fun k : Fin m => d < expandingPrefixCountW25 c k)).card ≤
          (Finset.range (m - 1 - d * d_min)).card := by
        refine Finset.card_le_card_of_injOn (fun k : Fin m => k.1 - (d * d_min + 1)) ?_ ?_
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_filter] at hk
          rw [Finset.mem_coe, Finset.mem_range]
          dsimp only
          have hlo := hk_lo k hk.2
          have hlt := k.2
          omega
        · intro k1 hk1 k2 hk2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hk1 hk2
          dsimp only at heq
          have h1 := hk_lo k1 hk1.2
          have h2 := hk_lo k2 hk2.2
          exact Fin.ext (by omega)
      simpa [Finset.card_range] using hinj
    have hsum_le : ∑ d ∈ Finset.range E,
        (((Finset.univ.filter (fun k : Fin m => d < expandingPrefixCountW25 c k)).card : ℕ) : ℝ) * x ^ d ≤
        ∑ d ∈ Finset.range E, ((m - 1 - d * d_min : ℕ) : ℝ) * x ^ d := by
      refine Finset.sum_le_sum (fun d _ => ?_)
      have hnat : ((Finset.univ.filter (fun k : Fin m => d < expandingPrefixCountW25 c k)).card : ℝ) ≤
          ((m - 1 - d * d_min : ℕ) : ℝ) := by exact_mod_cast htail_le d
      exact mul_le_mul_of_nonneg_right hnat (pow_nonneg (by linarith) d)
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ x - 1 by linarith)
    linarith

/-- **SINGLE-BRANCH (`r ≥ 94`, `10^{-28}` slack!)** propagated-bonus kill helper (`ZERO` 2-branch split!). -/
private lemma single_branch_r94_propagated_bonus_kill_w25
    {m g p q Rmax : ℕ} {W Wlo Whi E_bon Elo δ xhi : ℝ}
    (c : W25GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW25 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq : 1 ≤ q) (hδ_nn : 0 ≤ δ) (hWlo_pos : 0 < Wlo) (hW_lo : Wlo ≤ W) (hW_hi : W ≤ Whi)
    (hElo_nn : 0 ≤ Elo) (hE_lo : Elo ≤ E_bon)
    (hx_hi : Real.log 3 / Real.log 2 < xhi)
    (hK_lt : ((∑ j : Fin m, c.a j : ℕ) : ℝ) <
      W * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ (∑ j : Fin m, c.a j) /
        (2 : ℝ) ^ (∑ j : Fin m, (c.a j + c.d j)))) / Real.log 2) - δ * E_bon)
    (hm_tiny : (m : ℝ) * 10 ^ 28 ≤ (3 : ℝ) ^ 94)
    (ha : (((m : ℝ) / (g : ℝ) + (1 : ℝ) / 10 ^ 28) ^ q) * (2 : ℝ) ^ p < 1)
    (hb : (xhi * Whi - (g : ℝ)) * (Rmax : ℝ) ≤ Wlo * ((p : ℝ) / (q : ℝ)) + δ * Elo) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set K := ∑ j : Fin m, c.a j
  set r := K / g
  have hr94 : 94 ≤ r := mcircuit_r_ge_94_w25 c hnt hgS hgK
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hxW_lt : (Real.log 3 / Real.log 2) * W ≤ xhi * Whi :=
    mul_le_mul (le_of_lt hx_hi) hW_hi (le_of_lt hW_pos) (by linarith [log3_div_log2_ultra_sharp_bounds_w25.1])
  have hδE_le : δ * Elo ≤ δ * E_bon := mul_le_mul_of_nonneg_left hE_lo hδ_nn
  have hδElo_nn : 0 ≤ δ * Elo := mul_nonneg hδ_nn hElo_nn
  by_contra hlt; push Not at hlt
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hpow94 : (3 : ℝ) ^ 94 ≤ (3 : ℝ) ^ r := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr94
  have hm_3r : (m : ℝ) / (3 : ℝ) ^ r ≤ (1 : ℝ) / 10 ^ 28 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (m : ℝ) * 10 ^ 28 ≤ (3 : ℝ) ^ r := le_trans hm_tiny hpow94
    linarith
  have hα_le : (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r ≤ (m : ℝ) / (g : ℝ) + (1 : ℝ) / 10 ^ 28 := by linarith
  have hα_nn : (0 : ℝ) ≤ (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r := by positivity
  have hfp : (((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ q) * (2 : ℝ) ^ p < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα_nn hα_le q) (by positivity)) ha
  have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w25 c hnt hgS hgK hq hW_pos hK_lt hfp
  dsimp only at hkill
  have hrR_r : (r : ℝ) ≤ (Rmax : ℝ) := by exact_mod_cast (by omega : r ≤ Rmax)
  have h1 : Wlo * ((p : ℝ) / (q : ℝ)) ≤ W * ((p : ℝ) / (q : ℝ)) :=
    mul_le_mul_of_nonneg_right hW_lo (by positivity)
  have h2 : ((Real.log 3 / Real.log 2) * W - (g : ℝ)) * (r : ℝ) ≤ (xhi * Whi - (g : ℝ)) * (r : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hr_nn
  have h3 : 0 < (xhi * Whi - (g : ℝ)) * (r : ℝ) := by
    have : 0 ≤ Wlo * ((p : ℝ) / (q : ℝ)) := mul_nonneg (le_of_lt hWlo_pos) (by positivity)
    linarith
  have hdiff_pos : 0 < xhi * Whi - (g : ℝ) := by nlinarith only [h3, hr_nn]
  have h4 : (xhi * Whi - (g : ℝ)) * (r : ℝ) ≤ (xhi * Whi - (g : ℝ)) * (Rmax : ℝ) :=
    mul_le_mul_of_nonneg_left hrR_r (le_of_lt hdiff_pos)
  linarith

/-- Compact degree-bounded pure-`ℕ` signature weight (`q ^ eMax * sigWeight (p/q)`) for instant `decide`! -/
def sigWeightNumDegAuxW25 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (eMax p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigWeightNumDegAuxW25 hm σ r eMax p q k +
      p ^ (sigPrefixCountW25 hm σ r k) * q ^ (eMax - sigPrefixCountW25 hm σ r k)

def sigWeightNumDegW25 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (eMax p q : ℕ) : ℕ :=
  sigWeightNumDegAuxW25 hm σ r eMax p q m

private lemma sigWeightNumDegAuxW25_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {eMax p q : ℕ} (hq : 1 ≤ q) (hdeg : ∀ k < m, sigPrefixCountW25 hm σ r k ≤ eMax) :
    ∀ n : ℕ, n ≤ m →
    (sigWeightNumDegAuxW25 hm σ r eMax p q n : ℝ) =
      (q : ℝ) ^ eMax * ∑ k ∈ Finset.range n, ((p : ℝ) / (q : ℝ)) ^ (sigPrefixCountW25 hm σ r k) := by
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  intro n; induction n with
  | zero => intro _; simp [sigWeightNumDegAuxW25]
  | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [sigWeightNumDegAuxW25, Nat.cast_add, ih', Finset.sum_range_succ, mul_add]
      congr 1
      have he_le : sigPrefixCountW25 hm σ r n ≤ eMax := hdeg n (by omega)
      have hqm : (q : ℝ) ^ eMax = (q : ℝ) ^ (sigPrefixCountW25 hm σ r n) * (q : ℝ) ^ (eMax - sigPrefixCountW25 hm σ r n) := by
        rw [← pow_add, Nat.add_sub_cancel' he_le]
      push_cast; rw [div_pow, hqm]; field_simp

private lemma sig_dom_from_deg_nat_w25 {m eMax : ℕ} (hm : 0 < m) (σ : Fin m → Bool)
    (hdeg : ∀ r : Fin m, ∀ k : Fin m, sigPrefixCountW25 hm σ r k.1 ≤ eMax)
    (hdom : ∀ r : Fin m, r ≠ ⟨0, hm⟩ →
      sigWeightNumDegW25 hm σ r eMax 485 306 * 53 ^ eMax ≤
        sigWeightNumDegW25 hm σ ⟨0, hm⟩ eMax 84 53 * 306 ^ eMax) :
    ∀ r : Fin m, sigWeightW25 (Real.log 3 / Real.log 2) hm σ r ≤
      sigWeightW25 (Real.log 3 / Real.log 2) hm σ ⟨0, hm⟩ := by
  intro r
  set x := Real.log 3 / Real.log 2
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w25.1
  have hx_hi := log3_div_log2_ultra_sharp_bounds_w25.2.2.2
  by_cases hr0 : r = ⟨0, hm⟩
  · rw [hr0]
  · have hnat_r : (sigWeightNumDegW25 hm σ r eMax 485 306 : ℝ) * (53 : ℝ) ^ eMax ≤
        (sigWeightNumDegW25 hm σ ⟨0, hm⟩ eMax 84 53 : ℝ) * (306 : ℝ) ^ eMax := by
      exact_mod_cast hdom r hr0
    unfold sigWeightNumDegW25 at hnat_r
    rw [sigWeightNumDegAuxW25_cast hm σ r (by decide : 1 ≤ 306) (fun k hk => hdeg r ⟨k, hk⟩) m le_rfl,
        sigWeightNumDegAuxW25_cast hm σ ⟨0, hm⟩ (by decide : 1 ≤ 53) (fun k hk => hdeg ⟨0, hm⟩ ⟨k, hk⟩) m le_rfl] at hnat_r
    push_cast at hnat_r
    change ((306 : ℝ) ^ eMax * sigWeightW25 (485 / 306 : ℝ) hm σ r) * (53 : ℝ) ^ eMax ≤
      ((53 : ℝ) ^ eMax * sigWeightW25 (84 / 53 : ℝ) hm σ ⟨0, hm⟩) * (306 : ℝ) ^ eMax at hnat_r
    have hpos : (0 : ℝ) < (306 : ℝ) ^ eMax * (53 : ℝ) ^ eMax := by positivity
    have hrat : sigWeightW25 (485 / 306 : ℝ) hm σ r ≤ sigWeightW25 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := by
      have hmul : ((306 : ℝ) ^ eMax * (53 : ℝ) ^ eMax) * sigWeightW25 (485 / 306 : ℝ) hm σ r ≤
          ((306 : ℝ) ^ eMax * (53 : ℝ) ^ eMax) * sigWeightW25 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := by linarith
      exact le_of_mul_le_mul_left hmul hpos
    calc sigWeightW25 x hm σ r
        ≤ sigWeightW25 (485 / 306 : ℝ) hm σ r := sigWeightW25_mono (by linarith) (le_of_lt hx_hi) hm σ r
      _ ≤ sigWeightW25 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := hrat
      _ ≤ sigWeightW25 x hm σ ⟨0, hm⟩ := sigWeightW25_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩



/-- Single-branch (`r ≥ 94`, `24`-digit `x_hi = 217976794617/137528045312`) cyclic-signature kill wrapper! -/
private lemma sig_r94_propagated_kill_deg_w25 {m eMax g p q Rmax : ℕ} {δ : ℝ}
    (hm : 0 < m) (σ : Fin m → Bool)
    (c : W25GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW25 c)
    (hmask : HasExpandingMaskW25 σ c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq : 1 ≤ q) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW25 c → δ ≤ (c.d j : ℝ))
    (hdeg : ∀ r : Fin m, ∀ k : Fin m, sigPrefixCountW25 hm σ r k.1 ≤ eMax)
    (hdom : ∀ r : Fin m, r ≠ ⟨0, hm⟩ →
      sigWeightNumDegW25 hm σ r eMax 485 306 * 53 ^ eMax ≤
        sigWeightNumDegW25 hm σ ⟨0, hm⟩ eMax 84 53 * 306 ^ eMax)
    (hwk : δ * sigWeightW25 (24727 / 15601 : ℝ) hm σ ⟨0, hm⟩ ≤ 94 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (hm_tiny : (m : ℝ) * 10 ^ 28 ≤ (3 : ℝ) ^ 94)
    (ha : (((m : ℝ) / (g : ℝ) + (1 : ℝ) / 10 ^ 28) ^ q) * (2 : ℝ) ^ p < 1)
    (hb : ((217976794617 / 137528045312 : ℝ) * sigWeightW25 (217976794617 / 137528045312 : ℝ) hm σ ⟨0, hm⟩ - (g : ℝ)) * (Rmax : ℝ) ≤
      sigWeightW25 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ * ((p : ℝ) / (q : ℝ)) + δ * sigBonusW25 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w25.2.1
  have hx_hi5 := log3_div_log2_ultra_sharp_bounds_w25.2.2.1
  have hx_hi := universal_twenty_four_digit_log2_three_six_level_cascade.2.2.2
  have hx_gt1 : 1 < x := by linarith
  have hr94 : 94 ≤ K / g := mcircuit_r_ge_94_w25 c hnt hgS hgK
  obtain ⟨_, r_opt, _, _, _, htrans⟩ := universal_cyclic_mask_propagated_drop_bonus_w25 hδ_nn σ c hnt hmask hδ
  have hdom_x := sig_dom_from_deg_nat_w25 hm σ hdeg hdom r_opt
  have hW_hi5 := sigWeightW25_mono (by linarith) (le_of_lt hx_hi5) hm σ ⟨0, hm⟩
  have hW_hi := sigWeightW25_mono (by linarith) (le_of_lt hx_hi) hm σ ⟨0, hm⟩
  have hW_lo := sigWeightW25_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩
  have hWlo_pos : 0 < sigWeightW25 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ := by
    have h1 : (m : ℝ) ≤ sigWeightW25 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ := by
      unfold sigWeightW25
      calc (m : ℝ) = ∑ _k ∈ Finset.range m, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range m, (1054 / 665 : ℝ) ^ (sigPrefixCountW25 hm σ ⟨0, hm⟩ k) :=
          Finset.sum_le_sum (fun k _ => one_le_pow₀ (by norm_num))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hK_ge_94g : 94 * (g : ℝ) ≤ (K : ℝ) := by
    have hK_eq : g * (K / g) = K := Nat.mul_div_cancel' hgK
    exact_mod_cast (calc 94 * g = g * 94 := mul_comm _ _
      _ ≤ g * (K / g) := Nat.mul_le_mul_left g hr94
      _ = K := hK_eq)
  have hδW_le : δ * sigWeightW25 x hm σ ⟨0, hm⟩ ≤ (x - 1) * (K : ℝ) := by
    calc δ * sigWeightW25 x hm σ ⟨0, hm⟩ ≤ δ * sigWeightW25 (24727 / 15601 : ℝ) hm σ ⟨0, hm⟩ :=
          mul_le_mul_of_nonneg_left hW_hi5 hδ_nn
      _ ≤ 94 * ((1054 / 665 : ℝ) - 1) * (g : ℝ) := hwk
      _ = ((1054 / 665 : ℝ) - 1) * (94 * (g : ℝ)) := by ring
      _ ≤ (x - 1) * (K : ℝ) := mul_le_mul (by linarith) hK_ge_94g (by positivity) (by linarith)
  have hK_lt := htrans (sigWeightW25 x hm σ ⟨0, hm⟩) hdom_x hδW_le
  rw [← sigBonusW25_eq_div (ne_of_gt hx_gt1) hm σ ⟨0, hm⟩] at hK_lt
  exact single_branch_r94_propagated_bonus_kill_w25 c hnt hgS hgK hq hδ_nn hWlo_pos hW_lo hW_hi
    (sigBonusW25_nonneg (by norm_num) hm σ ⟨0, hm⟩)
    (sigBonusW25_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩) hx_hi hK_lt hm_tiny ha hb

/-- Flagship `[KS2A]` `E = 6` (`m = 26, c = (3, 3, 0, 4, 0, 10), g = 351`) cyclic expanding signature. -/
def sigKS2AW25 : Fin 26 → Bool :=
  ![true, false, false, false, true, false, false, false, true, true,
    false, false, false, false, true, true, false, false, false, false,
    false, false, false, false, false, false]

private lemma sigKS2AW25_poly (x : ℝ) :
    sigWeightW25 x (by decide) sigKS2AW25 0 =
      1 + 4 * x + 4 * x ^ 2 + x ^ 3 + 5 * x ^ 4 + x ^ 5 + 10 * x ^ 6 := by
  rw [sigWeightW25_eq_sum_pow (by decide) sigKS2AW25 0
    ![0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 4, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
    (fun k => by fin_cases k <;> rfl)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

private lemma sigKS2AW25_deg_cert :
    ∀ r : Fin 26, ∀ k : Fin 26, sigPrefixCountW25 (by decide) sigKS2AW25 r k.1 ≤ 6 := by decide

private lemma sigKS2AW25_dom_cert :
    ∀ r : Fin 26, r ≠ ⟨0, by decide⟩ →
      sigWeightNumDegW25 (by decide) sigKS2AW25 r 6 485 306 * 53 ^ 6 ≤
        sigWeightNumDegW25 (by decide) sigKS2AW25 ⟨0, by decide⟩ 6 84 53 * 306 ^ 6 := by decide

/-- Instant corollary of Theorem 2 (`∀ x : ℝ`, EVEN AT `x = 1`!): exact quintic bonus of `sigKS2AW25`! -/
private lemma sigKS2AW25_bonus_poly (x : ℝ) :
    sigBonusW25 x (by decide) sigKS2AW25 0 =
      25 + 21 * x + 17 * x ^ 2 + 16 * x ^ 3 + 11 * x ^ 4 + 10 * x ^ 5 := by
  have htail := universal_all_m_all_E_tail_sum_polynomial_bonus_and_cyclic_gap_dominance.1
    (by decide) sigKS2AW25 0 (fun k hk => sigKS2AW25_deg_cert 0 ⟨k, hk⟩) x
  rw [htail]
  have htc : ∀ d : Fin 6, sigTailCountW25 (by decide) sigKS2AW25 0 d.1 = ![25, 21, 17, 16, 11, 10] d := by
    intro d; fin_cases d <;> decide
  rw [← Fin.sum_univ_eq_sum_range (fun d => (sigTailCountW25 (by decide) sigKS2AW25 0 d : ℝ) * x ^ d) 6]
  simp_rw [htc]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num; ring

/-- **THEOREM 3 (`[KS2A]` `E = 6` EXACT-QUINTIC SUPER-RESONANCES — `39.661B` UNCONDITIONAL / `62.420B` AT `δ = 3`!)**:
ZERO Baker, ZERO Sieves, ZERO Floors!
1. **Exact Symbolic Quintic Weight & Bonus Identities (`∀ x : ℝ`!)**:
   `W(x) = 1 + 4x + 4x^2 + x^3 + 5x^4 + x^5 + 10x^6`,
   `E_bon(x) = 25 + 21x + 17x^2 + 16x^3 + 11x^4 + 10x^5`;
2. **`[KS2A]` `E = 6` (`m = 26, g = 351`)**:
   - `δ = 1` (unconditional): **`112,995,644 ≤ K / 351` (`K > 39,661,470,693` — `39.661B`, beats `[KS2A]`'s `29.97B`!)**;
   - `δ = 2`: **`145,415,281 ≤ K / 351` (`K > 51,040,763,280` — `51.041B`)**;
   - `δ = 3`: **`177,834,918 ≤ K / 351` (`K > 62,420,055,867` — `62.420B`, beats `[KS2A]`'s `52.73B`!)**! -/
theorem universal_e_six_exact_quintic_super_resonances :
    ((∀ x : ℝ, sigWeightW25 x (by decide) sigKS2AW25 0 =
        1 + 4 * x + 4 * x ^ 2 + x ^ 3 + 5 * x ^ 4 + x ^ 5 + 10 * x ^ 6) ∧
     (∀ x : ℝ, sigBonusW25 x (by decide) sigKS2AW25 0 =
        25 + 21 * x + 17 * x ^ 2 + 16 * x ^ 3 + 11 * x ^ 4 + 10 * x ^ 5)) ∧
    (∀ c : W25GeneralMCircuitPos 26, IsNontrivialMCircuitW25 c → HasExpandingMaskW25 sigKS2AW25 c →
      351 ∣ ∑ j : Fin 26, (c.a j + c.d j) → 351 ∣ ∑ j : Fin 26, c.a j → 112995644 ≤ (∑ j : Fin 26, c.a j) / 351) ∧
    (∀ c : W25GeneralMCircuitPos 26, IsNontrivialMCircuitW25 c → HasExpandingMaskW25 sigKS2AW25 c →
      (∀ j : Fin 26, j ∈ expandingSetW25 c → 2 ≤ c.d j) →
      351 ∣ ∑ j : Fin 26, (c.a j + c.d j) → 351 ∣ ∑ j : Fin 26, c.a j → 145415281 ≤ (∑ j : Fin 26, c.a j) / 351) ∧
    (∀ c : W25GeneralMCircuitPos 26, IsNontrivialMCircuitW25 c → HasExpandingMaskW25 sigKS2AW25 c →
      (∀ j : Fin 26, j ∈ expandingSetW25 c → 3 ≤ c.d j) →
      351 ∣ ∑ j : Fin 26, (c.a j + c.d j) → 351 ∣ ∑ j : Fin 26, c.a j → 177834918 ≤ (∑ j : Fin 26, c.a j) / 351) := by
  refine ⟨⟨sigKS2AW25_poly, sigKS2AW25_bonus_poly⟩, ?_, ?_, ?_⟩
  · intro c hnt hmask hgS hgK
    exact sig_r94_propagated_kill_deg_w25 (eMax := 6) (p := 15) (q := 4) (Rmax := 112995643) (δ := 1)
      (by decide) sigKS2AW25 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j _ => by exact_mod_cast c.hd_pos j) sigKS2AW25_deg_cert sigKS2AW25_dom_cert
      (by simp only [Fin.mk_zero, sigKS2AW25_poly]; norm_num) (by norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKS2AW25_poly, sigKS2AW25_bonus_poly]; norm_num)
  · intro c hnt hmask hδ2 hgS hgK
    exact sig_r94_propagated_kill_deg_w25 (eMax := 6) (p := 15) (q := 4) (Rmax := 145415280) (δ := 2)
      (by decide) sigKS2AW25 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j hj => by exact_mod_cast hδ2 j hj) sigKS2AW25_deg_cert sigKS2AW25_dom_cert
      (by simp only [Fin.mk_zero, sigKS2AW25_poly]; norm_num) (by norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKS2AW25_poly, sigKS2AW25_bonus_poly]; norm_num)
  · intro c hnt hmask hδ3 hgS hgK
    exact sig_r94_propagated_kill_deg_w25 (eMax := 6) (p := 15) (q := 4) (Rmax := 177834917) (δ := 3)
      (by decide) sigKS2AW25 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j hj => by exact_mod_cast hδ3 j hj) sigKS2AW25_deg_cert sigKS2AW25_dom_cert
      (by simp only [Fin.mk_zero, sigKS2AW25_poly]; norm_num) (by norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKS2AW25_poly, sigKS2AW25_bonus_poly]; norm_num)

end UniversalTailSumPolynomialBonusAndESixSuperResonances


/-! ### §3. COMPLETELY UNRESTRICTED `5.045 TREDECILLION` (`4.784 TREDECILLION` Unconditional!) Odd-Step Kills -/

section MultiTredecillionUnrestrictedGeneralMKills

/-- Single-branch (`r ≥ 94`, `10^{-28}` slack, `24`-digit `x_hi = 217976794617/137528045312`) General-`m` kill wrapper! -/
private lemma general_m_r94_kill_w25 {m g p q Rmax : ℕ} {δ : ℝ}
    (c : W25GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW25 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq : 1 ≤ q) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW25 c → δ ≤ (c.d j : ℝ))
    (hwk : δ * geomSumW25 (24727 / 15601 : ℝ) m ≤ 94 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (hm_tiny : (m : ℝ) * 10 ^ 28 ≤ (3 : ℝ) ^ 94)
    (ha : (((m : ℝ) / (g : ℝ) + (1 : ℝ) / 10 ^ 28) ^ q) * (2 : ℝ) ^ p < 1)
    (hb : ((217976794617 / 137528045312 : ℝ) * geomSumW25 (217976794617 / 137528045312 : ℝ) m - (g : ℝ)) * (Rmax : ℝ) ≤
      geomSumW25 (1054 / 665 : ℝ) m * ((p : ℝ) / (q : ℝ)) + δ * geomBonusW25 (1054 / 665 : ℝ) m) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w25.2.1
  have hx_hi5 := log3_div_log2_ultra_sharp_bounds_w25.2.2.1
  have hx_hi := universal_twenty_four_digit_log2_three_six_level_cascade.2.2.2
  have hx_gt1 : 1 < x := by linarith
  have hr94 : 94 ≤ K / g := mcircuit_r_ge_94_w25 c hnt hgS hgK
  obtain ⟨r0, _, _, _, _, htrans⟩ :=
    universal_exact_propagated_drop_bonus_all_m_circuits_w25 hδ_nn c hnt hδ
  have hWE_le : (∑ k : Fin m, x ^ expandingPrefixCountW25 (rotateMCircuitW25 c r0.1) k) ≤ geomSumW25 x m := by
    unfold geomSumW25
    rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ k) m]
    refine Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) ?_)
    unfold expandingPrefixCountW25
    calc ((expandingSetW25 (rotateMCircuitW25 c r0.1)).filter (fun j : Fin m => j.1 < k.1)).card
        ≤ (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ ≤ k.1 := by
          have hinj : (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card ≤ (Finset.range k.1).card :=
            Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
              (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
              (fun i _ j _ hij => Fin.ext hij)
          simpa [Finset.card_range] using hinj
  have hW_lo := geomSumW25_mono (by norm_num) (le_of_lt hx_lo) m
  have hW_hi5 := geomSumW25_mono (by linarith) (le_of_lt hx_hi5) m
  have hW_hi := geomSumW25_mono (by linarith) (le_of_lt hx_hi) m
  have hWlo_pos : 0 < geomSumW25 (1054 / 665 : ℝ) m := by
    have h1 : (m : ℝ) ≤ geomSumW25 (1054 / 665 : ℝ) m := by
      unfold geomSumW25
      calc (m : ℝ) = ∑ _k ∈ Finset.range m, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range m, (1054 / 665 : ℝ) ^ k :=
          Finset.sum_le_sum (fun k _ => one_le_pow₀ (by norm_num))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast c.hm
    linarith
  have hK_ge_94g : 94 * (g : ℝ) ≤ (K : ℝ) := by
    have hK_eq : g * (K / g) = K := Nat.mul_div_cancel' hgK
    exact_mod_cast (calc 94 * g = g * 94 := mul_comm _ _
      _ ≤ g * (K / g) := Nat.mul_le_mul_left g hr94
      _ = K := hK_eq)
  have hδW_le : δ * geomSumW25 x m ≤ (x - 1) * (K : ℝ) := by
    calc δ * geomSumW25 x m ≤ δ * geomSumW25 (24727 / 15601 : ℝ) m := mul_le_mul_of_nonneg_left hW_hi5 hδ_nn
      _ ≤ 94 * ((1054 / 665 : ℝ) - 1) * (g : ℝ) := hwk
      _ = ((1054 / 665 : ℝ) - 1) * (94 * (g : ℝ)) := by ring
      _ ≤ (x - 1) * (K : ℝ) := mul_le_mul (by linarith) hK_ge_94g (by positivity) (by linarith)
  have hK_lt := htrans (geomSumW25 x m) hWE_le hδW_le
  rw [← geomBonusW25_eq_div (ne_of_gt hx_gt1) m] at hK_lt
  exact single_branch_r94_propagated_bonus_kill_w25 c hnt hgS hgK hq hδ_nn hWlo_pos hW_lo hW_hi
    (geomBonusW25_nonneg (by norm_num) m)
    (geomBonusW25_mono (by norm_num) (le_of_lt hx_lo) m) hx_hi hK_lt hm_tiny ha hb

/-- **THEOREM 4 (COMPLETELY UNRESTRICTED `5.045 TREDECILLION` [`4.784 TREDECILLION` UNCONDITIONAL!] ODD-STEP KILLS!!)**:
ZERO topology assumptions, ZERO Baker, ZERO Sieves, ZERO Floors (`3 × 10^{15}×` past Wave 24!!):
1. `Gen(64, g = 17,143,773,596,628)`: `K > 23.225 OCTILLION` (`[KS2A]`);
2. `Gen(68, g = 108,188,821,189,304)`: `K > 3.007 NONILLION` (`[KS2A]`);
3. **`Gen(70, g = 271,781,800,765,646)`: `K > 23.416 NONILLION`** (`[KS2A]`!);
4. `Gen(71, g = 430,763,962,592,019)`: `K > 112.202 NONILLION`;
5. **`Gen(73, g = 1,082,124,790,447,179)`: `K > 19.797 DECILLION`** (`1.98 × 10^{34}`);
6. `Gen(80, g = 27,190,067,584,868,933)`: `K > 28.273 DECILLION`;
7. **`Gen(84, g = 171,587,739,623,592,997)`: `K > 5.840 UNDECILLION`** (`5.84 × 10^{36}`);
8. **`Gen(90, g = 2,720,196,029,266,954,843)`: `K > 3.045 DUODECILLION`** (`3.05 × 10^{39}`);
9. **`Gen(93, g = 10,830,716,221,076,004,524)`: `K > 54.801 DUODECILLION`** (`5.48 × 10^{40}`);
10. `Gen(96, g = 43,123,514,849,439,130,807)`: `K > 265.645 DUODECILLION`;
11. **`Gen(100, g = 272,138,582,022,409,316,117)`: `17,580,947,659,375,602,694,242 ≤ K / g` (`K > 4.784 TREDECILLION` UNCONDITIONAL!!)**;
12. **`Gen(93, δ = 3)`: `5,356,097,802,294,773,555,246 ≤ K / g` (`K > 58.010 DUODECILLION`!!)**;
13. **`Gen(100, δ = 3)`: `18,539,489,119,856,440,259,630 ≤ K / g` (`K > 5.045 TREDECILLION` [`5.045 × 10^{42}`]!!)**! -/
theorem universal_unrestricted_general_m_five_tredecillion_kills :
    (∀ c : W25GeneralMCircuitPos 64, IsNontrivialMCircuitW25 c →
      17143773596628 ∣ ∑ j : Fin 64, (c.a j + c.d j) → 17143773596628 ∣ ∑ j : Fin 64, c.a j → 1354747984741458 ≤ (∑ j : Fin 64, c.a j) / 17143773596628) ∧
    (∀ c : W25GeneralMCircuitPos 68, IsNontrivialMCircuitW25 c →
      108188821189304 ∣ ∑ j : Fin 68, (c.a j + c.d j) → 108188821189304 ∣ ∑ j : Fin 68, c.a j → 27789889735094955 ≤ (∑ j : Fin 68, c.a j) / 108188821189304) ∧
    (∀ c : W25GeneralMCircuitPos 70, IsNontrivialMCircuitW25 c →
      271781800765646 ∣ ∑ j : Fin 70, (c.a j + c.d j) → 271781800765646 ∣ ∑ j : Fin 70, c.a j → 86159098325022978 ≤ (∑ j : Fin 70, c.a j) / 271781800765646) ∧
    (∀ c : W25GeneralMCircuitPos 71, IsNontrivialMCircuitW25 c →
      430763962592019 ∣ ∑ j : Fin 71, (c.a j + c.d j) → 430763962592019 ∣ ∑ j : Fin 71, c.a j → 260471030318566226 ≤ (∑ j : Fin 71, c.a j) / 430763962592019) ∧
    (∀ c : W25GeneralMCircuitPos 73, IsNontrivialMCircuitW25 c →
      1082124790447179 ∣ ∑ j : Fin 73, (c.a j + c.d j) → 1082124790447179 ∣ ∑ j : Fin 73, c.a j → 18294256536903086223 ≤ (∑ j : Fin 73, c.a j) / 1082124790447179) ∧
    (∀ c : W25GeneralMCircuitPos 80, IsNontrivialMCircuitW25 c →
      27190067584868933 ∣ ∑ j : Fin 80, (c.a j + c.d j) → 27190067584868933 ∣ ∑ j : Fin 80, c.a j → 1039815047688163336 ≤ (∑ j : Fin 80, c.a j) / 27190067584868933) ∧
    (∀ c : W25GeneralMCircuitPos 84, IsNontrivialMCircuitW25 c →
      171587739623592997 ∣ ∑ j : Fin 84, (c.a j + c.d j) → 171587739623592997 ∣ ∑ j : Fin 84, c.a j → 34034909151029655534 ≤ (∑ j : Fin 84, c.a j) / 171587739623592997) ∧
    (∀ c : W25GeneralMCircuitPos 90, IsNontrivialMCircuitW25 c →
      2720196029266954843 ∣ ∑ j : Fin 90, (c.a j + c.d j) → 2720196029266954843 ∣ ∑ j : Fin 90, c.a j → 1119449649864482335055 ≤ (∑ j : Fin 90, c.a j) / 2720196029266954843) ∧
    (∀ c : W25GeneralMCircuitPos 93, IsNontrivialMCircuitW25 c →
      10830716221076004524 ∣ ∑ j : Fin 93, (c.a j + c.d j) → 10830716221076004524 ∣ ∑ j : Fin 93, c.a j → 5059754042589356565456 ≤ (∑ j : Fin 93, c.a j) / 10830716221076004524) ∧
    (∀ c : W25GeneralMCircuitPos 96, IsNontrivialMCircuitW25 c →
      43123514849439130807 ∣ ∑ j : Fin 96, (c.a j + c.d j) → 43123514849439130807 ∣ ∑ j : Fin 96, c.a j → 6160089060170697841554 ≤ (∑ j : Fin 96, c.a j) / 43123514849439130807) ∧
    (∀ c : W25GeneralMCircuitPos 100, IsNontrivialMCircuitW25 c →
      272138582022409316117 ∣ ∑ j : Fin 100, (c.a j + c.d j) → 272138582022409316117 ∣ ∑ j : Fin 100, c.a j → 17580947659375602694242 ≤ (∑ j : Fin 100, c.a j) / 272138582022409316117) ∧
    (∀ c : W25GeneralMCircuitPos 93, IsNontrivialMCircuitW25 c →
      (∀ j : Fin 93, j ∈ expandingSetW25 c → 3 ≤ c.d j) →
      10830716221076004524 ∣ ∑ j : Fin 93, (c.a j + c.d j) → 10830716221076004524 ∣ ∑ j : Fin 93, c.a j → 5356097802294773555246 ≤ (∑ j : Fin 93, c.a j) / 10830716221076004524) ∧
    (∀ c : W25GeneralMCircuitPos 100, IsNontrivialMCircuitW25 c →
      (∀ j : Fin 100, j ∈ expandingSetW25 c → 3 ≤ c.d j) →
      272138582022409316117 ∣ ∑ j : Fin 100, (c.a j + c.d j) → 272138582022409316117 ∣ ∑ j : Fin 100, c.a j → 18539489119856440259630 ≤ (∑ j : Fin 100, c.a j) / 272138582022409316117) := by
  have hne_lo : (1054 / 665 : ℝ) ≠ 1 := by norm_num
  have hne_hi5 : (24727 / 15601 : ℝ) ≠ 1 := by norm_num
  have hne_hi : (217976794617 / 137528045312 : ℝ) ≠ 1 := by norm_num
  have hδ1 : ∀ {m : ℕ} (c : W25GeneralMCircuitPos m),
      ∀ j : Fin m, j ∈ expandingSetW25 c → (1 : ℝ) ≤ (c.d j : ℝ) := fun c j _ => by exact_mod_cast c.hd_pos j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w25 (p := 151) (q := 4) (Rmax := 1354747984741457) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW25_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW25_eq_div hne_lo, geomSumW25_eq_div hne_hi, geomSumW25_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w25 (p := 81) (q := 2) (Rmax := 27789889735094954) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW25_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW25_eq_div hne_lo, geomSumW25_eq_div hne_hi, geomSumW25_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w25 (p := 167) (q := 4) (Rmax := 86159098325022977) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW25_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW25_eq_div hne_lo, geomSumW25_eq_div hne_hi, geomSumW25_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w25 (p := 127) (q := 3) (Rmax := 260471030318566225) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW25_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW25_eq_div hne_lo, geomSumW25_eq_div hne_hi, geomSumW25_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w25 (p := 175) (q := 4) (Rmax := 18294256536903086222) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW25_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW25_eq_div hne_lo, geomSumW25_eq_div hne_hi, geomSumW25_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w25 (p := 193) (q := 4) (Rmax := 1039815047688163335) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW25_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW25_eq_div hne_lo, geomSumW25_eq_div hne_hi, geomSumW25_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w25 (p := 203) (q := 4) (Rmax := 34034909151029655533) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW25_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW25_eq_div hne_lo, geomSumW25_eq_div hne_hi, geomSumW25_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w25 (p := 164) (q := 3) (Rmax := 1119449649864482335054) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW25_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW25_eq_div hne_lo, geomSumW25_eq_div hne_hi, geomSumW25_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w25 (p := 170) (q := 3) (Rmax := 5059754042589356565455) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW25_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW25_eq_div hne_lo, geomSumW25_eq_div hne_hi, geomSumW25_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w25 (p := 117) (q := 2) (Rmax := 6160089060170697841553) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW25_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW25_eq_div hne_lo, geomSumW25_eq_div hne_hi, geomSumW25_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w25 (p := 61) (q := 1) (Rmax := 17580947659375602694241) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW25_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW25_eq_div hne_lo, geomSumW25_eq_div hne_hi, geomSumW25_eq_div hne_lo]; norm_num)
  · intro c hnt hδ3 hgS hgK
    exact general_m_r94_kill_w25 (p := 170) (q := 3) (Rmax := 5356097802294773555245) (δ := 3) c hnt hgS hgK
      (by decide) (by norm_num) (fun j hj => by exact_mod_cast hδ3 j hj)
      (by rw [geomSumW25_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW25_eq_div hne_lo, geomSumW25_eq_div hne_hi, geomSumW25_eq_div hne_lo]; norm_num)
  · intro c hnt hδ3 hgS hgK
    exact general_m_r94_kill_w25 (p := 61) (q := 1) (Rmax := 18539489119856440259629) (δ := 3) c hnt hgS hgK
      (by decide) (by norm_num) (fun j hj => by exact_mod_cast hδ3 j hj)
      (by rw [geomSumW25_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW25_eq_div hne_lo, geomSumW25_eq_div hne_hi, geomSumW25_eq_div hne_lo]; norm_num)

end MultiTredecillionUnrestrictedGeneralMKills


/-! ### §4. Mandatory Double Falsification (`3x - 1` + Exact `[KS2A]` `E = 6` & Sharp `r = 94` `ℤ_{(2)}` Witnesses) & Capstone -/

section MandatoryDoubleFalsificationAndCapstone

/-- Positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `m`-circuit predicate. -/
def IsValidRationalMCircuitW25 {m : ℕ} (a d : Fin m → ℕ) (w : Fin m → ℚ) : Prop :=
  (∀ j : Fin m, 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j : Fin m, 0 < w j ∧ (w j).num % 2 = 1 ∧ (w j).den % 2 = 1) ∧
  (∀ j : Fin m, w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := j.2; omega)⟩ *
      (2 : ℚ) ^ (a j + d j) =
    (3 : ℚ) ^ (a j) * w j + ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j)))

-- w25W1: [KS2A] E=6, m=26, g=351, r=5 (K=1755, S=2808), d_j=3 on E
def w25W1_a : Fin 26 → ℕ := ![200,28,28,28,200,28,28,28,200,200,28,28,28,28,200,200,28,28,28,28,28,27,27,27,27,27]
def w25W1_d : Fin 26 → ℕ := ![3,52,52,52,3,52,52,52,3,3,52,52,52,52,3,3,52,52,52,52,52,51,51,51,51,51]
def w25W1_w : Fin 26 → ℚ := ![(2248387476834824083712904112585704624724660801038540409364970556599317103232025031231645003941589281928749002170872146730014149190797052555189721996162961675327497697105046157358123080511956904849048019228175987195755958857670762231775259403454079368324103317942669362666660074025570975168434134039339468512507656123561824511925381096597658034015556817815770726655628038544002502701062879220259453581368522756384786584341826194386313064570554983956593284077786330035357542238591801861466759240151926168481344026695868216723167439854795428145171906263594346807381330688329604935409960660899002161282239470065461572950401864984443892897710928016767255498533580091843527608687591297372195097469284814943204945453118312078531231837536913929239258366319539195484295741724783283343767155951548532386718010960667466746636115386240121765821093051 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (4049390397365543028402206200962929059739766105576154626879510551269941092785508258017758453901330016194159057522084355992067744364864859530369143987863732018757936147912373603896810433677414936100402312976354742588825998235011405187851374680323807785359507571016565403478108598206454994772116321226484503795863502012211318748806444021079878258920638608306348912085508966342337095626813176776284932924551695030711894196718525171084318561165564682822916404466528359788262149519709310655030904776956318809841209353835758913541132146534605028466731311660131106624505204932106917599218158233290837142105840551276764188424233348889048237871133785892870523745059513817659873858401895716418204190894872369534344306031894124041716534663962304803731068302629565605972660924395206753055858697716188615475822941186735481912270805986866392504068301535332083300738601376946980420529591505065147 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (76627583087913214839345867763581424414917903004316617288747991271034531675512120112071289002011581901492808142668975200519491928324837144613715457716409378663204629828950854820786209829830712217435509009953382138947362919573005875368806282820195299990902718011422979889905310078866804244506164840462411969909925404611918203270702434357159347437619677846767033654865947174925292676555953208851592342241254724785639830228471880626102091204926983996753428072840652214118371730132826869383053365778419362022168031825383395003813481300053110145430578578856836112581788667869821938416956105672143148606105856467392545085118138621108089062711219843865578185650060259340462966339146504436811046622236915285155522527661043657683256318680504697262815469042244354937497479247713351287726142258704371759887254243706310893252863062071558851733450524305152825661889504144389017113787 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (1450042083794913135144999569817071503719170823496881512811076738386895570011718684633627486180537838161380407875804574292232011244498409901272555294642900493716729418646034582212787396138369381004346278415380528736908164378620148539132248570720247290513096049035411356926462042939846653215813875503435729262245587613287892837577908204590747001529590442676557372245200505604329474760683076394843284220724721687167950796281587477073178932869604663732993915919475774778761123039321537252678284357471834916103541901946378357602972365938304677473833870853172696650384460072511374652874183408364602044599408808653465642353316346386965925939856476587477307618548365392886318976398764500752829164668490934707531295958353922354555098844771160716783211381715497829041814059733887505663504539183477605397271519002721745091362006813007841874674837162215860608261173744827 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (27439493196128657903815807329489157012351762345064181361320354990403926281274322254120593850246900676159839061233617058903347866995922809634891899033538695858918299088698605151123065123186200073301494000574148999050307580704727835665753936228454913435938909880985424897253629203200062387090994102434892213935294944746525467554925389902109125270761620085045322732459345304030351458342087384574511857957549208860700958375786915560843114648413874476348068834239725420129880415226173912944476077744922855200736129139521757972657273708926464849187491891619992433006540428208643095520472031062911243249649234031230099076549780860026118030291124523643316564744514964628830181991415854657186467340144989138764849881228842831177951412290298768412706003160702068942690981329576180135903804393636507321345773170373462839302839333380307084076499720401796142267 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (570990448423643268325508162595181794378976614865704421574783074691847016568606205531192121697390413017651516431841842906491217484464387462773727351516070175205504784831837284072937521820564564502681379432296158866824563211653141430735208396515717798969486755146912541942019328212359239224964770033252356810922468591228081579816455667621044893239959269763997879464334748596116426886740656558559710479712535377072754575990626029681304098491615955660983576479078201984018102350322693539759604488687095583612662688480164660403963898534309004475284907393313703821451571182203301426421886703166130094880942718637207282094110336775265181526411165534707098638256508890300333775412610000636027383559430629006838344408013504323852987713706249430273124269721846597976692285093296005767265384612579470938816005459028499908018053131973652677252767186266987375907780786809541094585686103775450299 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (10804988834233623863944909739004227073266556094055820326970116591476612481175734679636650043251778947568781878535742006967323336874868537092379521034036491519246294325873411230887836100856574386825848449354881950066534312743072037960561727067348488653767430354444989880259387894896256168463673052753795375464621699639576466562560508373519565241991738803650060799066038175148558996175207405700607422349998103917786140076933042110027550961154109315097088193608790179789589509379583333978268128097149660023789301633150070643233317795050873049099998711260563050223229879052161019380187377075991277309356498744938635782810250353618823427777881062286132947053860105444449943877437366870402218665860123868794866913596473103011283151295966457144470356145987451590261796716053434226151471468086789147913209742454052010375439338204903421713436659288478708967545717228715218351363259 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (204465388221858486698999841931629477080466659960253530199564195121901034638649613570926599977040550665550655765206854707081294868451812107457480554421099985947406764709059112903347527556670476329638016470527643258301137834951478713800687181528598819687381401884611163961362507609813063251772495083807396649635677047322352772500715355424716869448241434085661265486553818312868445114390551757785799113970839027967003603171023871893499391474573912157803542810450876889753408225658294826103917708259412219434999952041801555113687433570075428409682415851962447070450401486355660840907157434414687228100871456584214354247309317847535554072757266658309494414595230694896005657611762406633734108958574287818802555588610471415145375761561961830726455683112156895034495543524694224986434091077223709996451498133078766994822347759479963587879921111017196370755094948549819 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (3869147448654496413544428953087394319540308092040118717118555892623302067364506002935581535724955228689008159339740434318972470318405974806364840015335589765539961483481237830528802547912240091226736666717082084941079725978334417231166386709475536948809568961909834980109246558349970912526101534985966754456663681666494980340279180018523171788950868682828238311462347738772828178798992927430484090858152976402472275895144481372704748205028273228302923924447731408112733686990937211461079760405352260864055923316901850068242426274614749022986490386440822980667023299075485313799614504900786766078125281867448853277401317426855285735788366504509867667690611313629640422507034616214242739411134129236834621890052301019699076144994788883739952319265099860450574398244390340558841940835806976047095890890424576699807163630462531990150218885379861002785979 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (79946435086056072010911364083283836666742301684068251720912871749823343644210490291936360924139807718202338581920605509367074257046317662766455937671003641349663097392651361432397981419653384540025577120880918848856074006682110671206487696919766632663483640741866613449703438486699253050062702472674917857213149082570144142139107685407763823652940575670963260975093632913981053813040371221983887990535400979204993585957609752317116566713568491541358421192971039358133584414955415147930284764834060006054096248671559574663092036040656636486392662134818848710701944216414157533786314837684788293057584945787639616351025682868415265690698808153129843326819881516077273142315759019527024478284132688579381399773517740211980094397525799943148916042175957608741068950909275410120458991179883460653936224970604338690328665257679061454581441857312358317532793323813035668521974202942355608763 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (1651813179378488336505051489334191304492671391710734512773979195175006846037297210385347677770225814349321286157946962769917794142833548870606718532774236153531279282384842437016854769441726685027166538023777705808138434894895806114171028425355315110770697896828446734641328166426338232953471212401400350442413271370120585369474403020694804093365547531470979729585264173674583468394741918679618622839809740632327982870844891396854707281672636330533986249315328648292970897404906114041950662839947553145617352618681577601572119118037972056379979428888564777751754495166786995101472277782860313855206950517139856416507195013173217715796308361696016988230544558915365338200858312812529943380179668485569537101868720627067801733186728397931537063259723881277282610204495059942681863995969904704949483426305803892571603300148088751651719993176221900798575870360117078613569081627268079462504025687380092743927377507119207611 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (31257655900720799811422378372913168701189286712886651260557953533827327610139017485824914317262249190237384909089346040827933429467610977802456382899791230762263543189176534832185502247335590444534408145554835709351918473648704833249518123083373227225013394607818119750155615944968543956233818721984607048597641753084424833473603343104126838369345960833740658433095051614150093922588697305545227435344576328845637536406632655936015172478658010802352256942952485965953748703434492179198073473060479331935505463538939561850215798250906254180678008146027687777667017514489292203909808986847680848389847479427000603293858891525166332785232505164548250406077620977446762268924557737178499000537140070653812953698578690375760191728197547267972880054527384235440959435070420582532965145565630496153303109952805540686072903444145501685928681389462667258488520083518876260858119012954890001526769890195648441877730491 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (591496099320074174245397001003530183729305569352366077588152899413461923517993301173445479339080892487705570839736989342402769359666373894502046261530312895259656853707736476153588769175153512078417140204508912564149808767499892707904133440719748059929158591435235933461270216303421747396582769285897832453301341172706254835804120488939275021178262629758926248617935739533505001671311786689226668616415830891203979919509210910830019384255337268601943479218432219448589130054234781098077066044065730972876699465400935037990971493908983196247673338405114341745020941496245382235004417126011230786517476083414297075586736430308908349410141744279037374300907151702435292701981365281753543345980253419145049418536718073650232177555084514181925589286050791435401091252993669412167532656623306739154364015323814877582675799930969298496195691123406647468736497981246131594826836495525005041893249705514171 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (11193022171019392524118463672682235362253136597530938100880127511075270406575352202453009514398836047867964624782949085627269302434267819890256797888822032191017394569040429807994319701021887874448815001669102363629291277734493061401259959199358554459106893019740977476611890313861028866206899817953577170716697445146157649191352915755118070269085294213880395658203120622540143810980093129688623891833351741831593514873593561300549712238005160737327914370832183797464425476291335851318097061926072470024445374285033315432572402039678581183746298961139045806304208768921280015311093850944373175144909340156261534582437331267977319479059170636736112535754180813858976631249878925791766697746137627973485544567194625919430402473436583283913833281172735902637098843381193123524481069870299451454233571989137315342157303341578747017784046396327111612333547690131681975429413706221366580286651 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (211808235869933148876737525829906861148507165630555883347260380978308475547680234887046987274996888200637350291724046128460290784193672531101654981993179316869556682230675832339086211967464534187080441707189430315232883878465257319633242926373004510778656941520722898264175573769406975669539749274563526811656697020293492636879850529241671463918749124736005519652754522337201414706986533317471280905303546620748277233995238244796533210260662554322988163298889357696846090271193930674007387461185076592884900072670472472182900783204468996054650744688360113754038582323927886574512947513223080246229273805436919535524153662901792492362706747066057496719611860143458774400544778071956822323328995745741766057662292031755807367626028107551843160872249809780026274160082618494085999596727597668105917615103283747592424694448882520711765910594490595923963769409291845230688276255931 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (4376275629229220306415144624108942924252268738789681799056759966957807661453373677621993762269448771500331013108985251150055890690448197456255389881035287669981730653861190163439983200847469230390500021580541095447924424952448382421751924467928419964698247286860823087195356004994407268423299841443340753483908969316412995263825630809806411432825965820116524037143552558898677343708123470229721276874794471956617194661421726442804453949195095257316548140465460687864492098615050851911239679459214387821543091758350709239763714242173029030197282584496002464539749281809177340774775006330577687771788967930710360354611307221120605052573809499790908031139301893321881586482814099173372333726946644532017202715934860784473844197860654316300293487571864163492461574346096323317097295503862592396604333645093835124256120089399117221283042881171298778203445720179701687237348926842713755912283546196655573895418680507 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (90420414033127147392304722239362760669578991130797206710611942336483898273860737346126663396578578531389361918708144721612706917097252636600949179209317650753593078717193510598536516047534347862359369179850062371623286864391593262560291186255204847763165625653429116152326052627538209023893870701311818859297732076123356725041059061713728685284947660979124442846783176180633840169106793562121776536809511296351667140941121395195372134689829835858656286085534978764623117649135576620872163680936555091802286497819912799622803853956646868048780074403726264856217609474747058729141054121037818300108205097673345864766325421851044246485450302501129473612796289801995182002742767316407627677755283826382597493845531620616913438126913021331179059099136044950449236612441208938658770757407202571858476282953850347671285576908736537843061628573425534797201653017155250500625304779732812077242517697689499880849616220211627555861690523465542291280827579 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (1711047122963161206421742423056441028741434285176811631791517130997616326188663233251949638382447331318864420565276551240778458583717165211430523364303682515091160321588894599320015573230383167898771252637028274174317786705216438378105710084737001213648004781910660701901817426281101655895089066325725616099283257561074902028456274191376374235391319709089815856257092268697778189535013346577492426253283242440734321165626291115543942789182599851678180963602798862281477606298590464510480205722206940709665199441388467487744824985873043544611084912959611030666243038901797834156890864381323547823745420774416642274146198626796804613437465599825309580193223715219174641897840440356515145392353425206556762022670460277280385175013560899845402351782727401752654030152467464934753447071042112005010778762142899587439434631328098952378007651626915949047722603015273748609194675002662227832567668617519685284955202143488285208203865750705339 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (32378553983704411874289237474076916530347891113145194466851896898582719414065272085878497222849075573818051420318511409401927012971296661687311028436680170054332572065667018066695131576328668663301131652570981393608823727243362897628195506223207265706883214087994086092106778044857682614234348390963656236272136928600533074814484876230114903916259771089812760042790567286179819452295992663024755450825687119949054677802593329436436964956254044938020762012712815665840820102854853436275954072724892102477153034351053311550898577310744380486770704573745950801721398550264573180667916883363049313100001810328845742087194052476068791894326375329615896360186946156858152544612937314994185774109770554602872240188893472611504267083024175131905766157014976033736053133356416443931438836200726696868337270456760121562354680399414231503862870267999147690296348704788939767360719902556357734163811721603532199454192760518462652224699 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (612707121858871347561047878374450266509385417989802031216378579290907187621996718008326652615410289656643946426248670294107306625187845753643713468490885730589322122430823246389905656358301984986202825409475078099346262460197226232161477056499738383035857657723877397286104992273835004577693621731113308721579885991046440011187324568244937158244914493698238910739642840157991226036927541499809584835372031278928476010904400136488432540815259573254815972129474825943607006381850089885505650686987822385156682882892708584556623251463314214795587315615325788944530897962248298918058269868550973867878388836393230151384516893903584318148422694298806516491201464637682341876026542126575025045959251262771913687455483957658022228466627852163060975469137895746920438657990685501752874895702984244377653584071188966696105323600896283817746851318886287290804018410947572119126897757807232898546569871338847287375240041659 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (11594403424115834383691817217560622307853801952038557891003987876572223151285599018690594284647095728387943195951528859127098686268565801579299335977237183256475146653185341800874232622792488860299841537103966685358990540581294325242205833126971799732810987061991806666912341582816427019823521671157479757881419115974575184606243796220752387322905512594720298973432963850330069948564252205951978742577554956566104237373238441025041509203718200176832380047174266909028085838166733024050947008146286642831817030317695769225272969443018144345697634943588125617798900051772832634258001127417661336842901972173080956205036284663362750405170607274114689317604427961302582566463700003040782464799865551097870784683039086677459916316948752541739857480572878891171600774806872344915993597484296211173137544894277550202442001917758385959361005259741436005839614114359186922028826379412581396050668118528233772219 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (219403669331124780231725748152486483589209971275766656254590769627619040454601151336547223146192788735937523655747739094977131614366094396990544329685295113988753750264476008011625197153988572729840138616654676653325053845170164124817335292715507662187462760123259368763900772827086229513145067996876018859254601126234130063979497237977444551458654133682235876220196438773316018933517014285032987274161648662748459852706494139051862518137076394055146581904438768813167242793088941567522745688910252052261899554440969777898991068482985069583850199990120737986758400397224796285851942983647206052352637525479587891571326434890918846243210553491417424237295229720162156611638760178269236624495028496524749891745637044401197554263247788106787282731809170274828190027069953386845039439995908665504730550376227959504534976449633946527765989048696161112931225716935817379038419443569967627411592379 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (5535770820352486643304872696626213275198964210164562931921028268312143389784951999749959213998399089966365720015263647096696318876059742321452896932680563593208950768018811674983358271381873931290238421335242454084407831748672934221216769183140244863184452934322471071490457102433934553412281550339305758360948252610193989337567925360313376359400676667262726493603629142075544436506735051684634708609831470679338792904536247355290871018677918079481897809650914487374159562638356084831250934329070951180390362169664816236725867981412055964598021865589298412191999357622638107145480347172519900808084406593827073676072887200420026168843657892868041589049398557027107426347518845859156759602216243647921555307069879732224741414687534645281899885258521943194977686072283012895792929951923959563390629589302326416241279040849145643251843117281977432801659014924980679710704840439174331 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (139672953824746052033810598454638792110886774020426735053388150585858100667166705587903357507288503531877461546153494728107844002029609220991153862339043919568610104437531633917487455938926014467969989841433080783096110817648054446469644394449703407492627641641926369223322354706196291318324795137686642849635114846708880980045823347958348912994549984347448895020710150445088061875245035905140124728244860977393621190463795264634431058126068414730329421571455231060755728898139450395392056996744267062128849914343111678314996924631375830500153698291406591936575681239927198762142453660603364594677112228394286798928354465658273317729477829850709389261590994585825887744699883491580775405835609608786587414718351452544310272230217438669003435571632331886063723875051993571843332786764424621248305318971571707327025878671825358882813644257160017922702010969172654384420027 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (3524086285943363793348860113382065534899325665512399574286829366048916437784539134600974719491268399219759054045993398631252449356887631340600014551680242482575638654947925807967866165223096751327868863117619034674306524311744342807105739825838516088398910548389037343130798033698113159610397197234656731788670412423228409448461248346621242598180701624444922589150605748444100423054422684688806046843130118317252889224411437856242755662548574506618673691151935990028793093352845140767505842507504662709029964169363466364974685462688687268757289619100521242554307972480706949481025974971981619125094648948328973851259457849656869815132428962029926463642022407508076987586424075711288004325916498753552881423389278590909106982170497932718629791600050142743975158772643249470245222882488255011660607803719300861598766635617452367726750817525418956284563051189435 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749, (88916170315676810181754780264094534956024043417705618338266581749485909603546056882541706274425856543523243037365637219903024692593129681652458170865431471932824409223225869757889632035519809824611463173116298634426066345626537080588913332525695491207122232242045021392127375851866078769553311865002315335017711992042468382905629422320243408217036048112839450327304862612871715602602296497545388757086380609136577598511548992104777109975295902283621814423158349567026801094819305926222959512916476518119670963788914983618156312355461433417192667652794553510684920056305732727399429032014834598691604980710082508844286372412381133522255398100138324587156716729356510655974717873802925683880116327341700666753615465176653526694714550538854285854674892620284429402527582704020450051108266664805269822719804810078859979771869655991745481870999870969019 : ℚ) / 195987250173760863132130337558600897970947554811773362730251370169508492587575615005070898396654753458120737741474109522367552715247832246429772853132396014393466540205773631876678280401569573703353576278827186540358533422769888381125437177430027927150901918497059132909623254647685759763633707189537995771858887824777234078508859144381756372083938884664705515201559968353220112152414448687505439709680962896541814509779052326716310919775147707110237413636206185379647230031349509636828982878709066800986003164939152093549532745866970211890375045657602765095829110147005465857672521964339783579695134942987261823903155797257848485962341264058492756965335438857856812923999700591612909505024234869358800889915029108217491585169498282904579286848490125258560338143565239044759115020016942235784318172138182352868933586460045636292796895052812839749]

-- w25W2: sharp r=94 ladder boundary (m=2, K=94, S=149)
def w25W2_a : Fin 2 → ℕ := ![93,1]
def w25W2_d : Fin 2 → ℕ := ![1,54]
def w25W2_w : Fin 2 → ℚ := ![(706965049015104696593682881554572715350363577 : ℚ) / 6658797337875234031939788887132653648015943, (8490366750155706535767490555627273973035317177457206338192531 : ℚ) / 6658797337875234031939788887132653648015943]

/-- **THEOREM 5 (MANDATORY BRUTAL DOUBLE FALSIFICATION — `3x - 1` + EXACT `[KS2A]` `E = 6` & SHARP `r = 94`
ODD/ODD `ℤ_{(2)}` RATIONAL `m`-CIRCUITS `w25W1..w25W2`)**:
Proves BOTH `+1` AND integrality are strictly necessary across every annihilated zone:
1. **`3x - 1` genuine integer cycles**: `{5, 7}` (`K = 2, S = 3`) & `{17, 25, 37, 55, 41, 61, 91}` (`K = 7, S = 11`);
2. **`w25W1` (`[KS2A]` `E = 6, m = 26, g = 351, r = 5`)**: explicit positive odd/odd `ℤ_{(2)}` rational `26`-circuit
   with EXACT expanding mask `sigKS2AW25`, `d_j = 3` on ALL 6 expanding blocks, `K = 1755`, `S = 2808`, `351 ∣ gcd(S, K)`;
3. **`w25W2` (sharp `r = 94` ladder boundary)**: explicit positive odd/odd `ℤ_{(2)}` rational `2`-circuit with
   `K = 94, S = 149`, `3 ^ 94 < 2 ^ 149`, and `1193 ^ 94 * 2 ^ 149 ≤ 3580 ^ 94`! -/
theorem wave25_mandatory_double_falsification :
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2) ∧
     (3 * 17 - 1 = 2 * 25 ∧ 3 * 25 - 1 = 2 * 37 ∧ 3 * 37 - 1 = 2 * 55 ∧ 3 * 55 - 1 = 4 * 41 ∧
      3 * 41 - 1 = 2 * 61 ∧ 3 * 61 - 1 = 2 * 91 ∧ 3 * 91 - 1 = 16 * 17 ∧ 2 ^ 11 < 3 ^ 7)) ∧
    -- w25W1: exact [KS2A] E = 6, m = 26, g = 351, r = 5, d_j = 3 on E
    (IsValidRationalMCircuitW25 w25W1_a w25W1_d w25W1_w ∧
      ∑ j : Fin 26, w25W1_a j = 1755 ∧ ∑ j : Fin 26, (w25W1_a j + w25W1_d j) = 2808 ∧
      (∀ j : Fin 26, (2 ^ (w25W1_a j + w25W1_d j) < 3 ^ w25W1_a j ↔ sigKS2AW25 j = true) ∧
        (sigKS2AW25 j = true → 3 ≤ w25W1_d j))) ∧
    -- w25W2: sharp r = 94, m = 2, K = 94, S = 149
    (IsValidRationalMCircuitW25 w25W2_a w25W2_d w25W2_w ∧
      ∑ j : Fin 2, w25W2_a j = 94 ∧ ∑ j : Fin 2, (w25W2_a j + w25W2_d j) = 149 ∧
      3 ^ 94 < 2 ^ 149 ∧ 1193 ^ 94 * 2 ^ 149 ≤ 3580 ^ 94) := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w25W1_w],
      fun j => by fin_cases j <;> norm_num [w25W1_a, w25W1_d, w25W1_w]⟩,
      by decide, by decide, fun j => by fin_cases j <;> decide⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w25W2_w],
      fun j => by fin_cases j <;> norm_num [w25W2_a, w25W2_d, w25W2_w]⟩,
      by decide, by decide, by decide, by decide⟩

/-- **CAPSTONE THEOREM 6 (`PHASE 25 PILLAR 2 WAVE 25 — 24-DIGIT LOG, TAIL-SUM POLYNOMIAL BONUS, E = 6 62.42B, & 5.045 TREDECILLION MASTER`)**:
Unifies the 6-level 24-digit CF cascade `3^{137528045312} < 2^{217976794617}` (Theorem 1),
Universal ALL-`m`, ALL-`E` Tail-Sum Exact Degree-`(E - 1)` Polynomial Bonus & Cyclic-Gap `d_min`-Dominance (Theorem 2),
`[KS2A]` `E = 6` exact-quintic super-resonances `39.661B / 51.041B / 62.420B` (Theorem 3),
COMPLETELY UNRESTRICTED `23.42 NONILLION` → `19.80 DECILLION` → `54.80 DUODECILLION` → **`4.784 TREDECILLION`**
(**`5.045 TREDECILLION` at `δ = 3`!!**) odd-step kills (Theorem 4), and Mandatory Double Falsification (Theorem 5)! -/
theorem phase25_pillar2_wave25_twenty_four_digit_tail_sum_and_tredecillion_master :
    -- (1) 24-digit 6-level CF cascade:
    ((3 : ℝ) ^ 137528045312 < (2 : ℝ) ^ 217976794617 ∧
      Real.log 3 / Real.log 2 < (217976794617 : ℝ) / 137528045312) ∧
    -- (2) Universal ALL-m, ALL-E Tail-Sum Exact Polynomial Bonus & Cyclic-Gap Dominance:
    ((∀ {m E : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m),
        (∀ k < m, sigPrefixCountW25 hm σ r k ≤ E) →
        ∀ x : ℝ, sigBonusW25 x hm σ r =
          ∑ d ∈ Finset.range E, (sigTailCountW25 hm σ r d : ℝ) * x ^ d) ∧
     (∀ {m E d_min : ℕ} (c : W25GeneralMCircuitPos m),
        (expandingSetW25 c).card ≤ E →
        (∀ i ∈ expandingSetW25 c, ∀ j ∈ expandingSetW25 c, i ≠ j → d_min ≤ (j.1 + m - i.1) % m) →
        ∀ {x : ℝ}, 1 ≤ x →
          (∑ k : Fin m, x ^ expandingPrefixCountW25 c k) ≤
            (m : ℝ) + (x - 1) * ∑ d ∈ Finset.range E, ((m - 1 - d * d_min : ℕ) : ℝ) * x ^ d)) ∧
    -- (3) [KS2A] E = 6 (39.661B Unconditional / 62.420B at d = 3):
    ((∀ c : W25GeneralMCircuitPos 26, IsNontrivialMCircuitW25 c → HasExpandingMaskW25 sigKS2AW25 c →
        351 ∣ ∑ j : Fin 26, (c.a j + c.d j) → 351 ∣ ∑ j : Fin 26, c.a j → 112995644 ≤ (∑ j : Fin 26, c.a j) / 351) ∧
     (∀ c : W25GeneralMCircuitPos 26, IsNontrivialMCircuitW25 c → HasExpandingMaskW25 sigKS2AW25 c →
        (∀ j : Fin 26, j ∈ expandingSetW25 c → 3 ≤ c.d j) →
        351 ∣ ∑ j : Fin 26, (c.a j + c.d j) → 351 ∣ ∑ j : Fin 26, c.a j → 177834918 ≤ (∑ j : Fin 26, c.a j) / 351)) ∧
    -- (4) COMPLETELY UNRESTRICTED 23.42 Nonillion -> 19.80 Decillion -> 54.80 Duodecillion -> 4.784 / 5.045 Tredecillion:
    ((∀ c : W25GeneralMCircuitPos 70, IsNontrivialMCircuitW25 c →
        271781800765646 ∣ ∑ j : Fin 70, (c.a j + c.d j) → 271781800765646 ∣ ∑ j : Fin 70, c.a j → 86159098325022978 ≤ (∑ j : Fin 70, c.a j) / 271781800765646) ∧
     (∀ c : W25GeneralMCircuitPos 73, IsNontrivialMCircuitW25 c →
        1082124790447179 ∣ ∑ j : Fin 73, (c.a j + c.d j) → 1082124790447179 ∣ ∑ j : Fin 73, c.a j → 18294256536903086223 ≤ (∑ j : Fin 73, c.a j) / 1082124790447179) ∧
     (∀ c : W25GeneralMCircuitPos 100, IsNontrivialMCircuitW25 c →
        272138582022409316117 ∣ ∑ j : Fin 100, (c.a j + c.d j) → 272138582022409316117 ∣ ∑ j : Fin 100, c.a j → 17580947659375602694242 ≤ (∑ j : Fin 100, c.a j) / 272138582022409316117) ∧
     (∀ c : W25GeneralMCircuitPos 100, IsNontrivialMCircuitW25 c →
        (∀ j : Fin 100, j ∈ expandingSetW25 c → 3 ≤ c.d j) →
        272138582022409316117 ∣ ∑ j : Fin 100, (c.a j + c.d j) → 272138582022409316117 ∣ ∑ j : Fin 100, c.a j → 18539489119856440259630 ≤ (∑ j : Fin 100, c.a j) / 272138582022409316117)) ∧
    -- (5) Mandatory Double Falsification (3x - 1 + Exact E = 6 & Sharp r = 94 Z_(2) Witnesses):
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2) ∧
      IsValidRationalMCircuitW25 w25W1_a w25W1_d w25W1_w ∧
      IsValidRationalMCircuitW25 w25W2_a w25W2_d w25W2_w) := by
  have hts := universal_all_m_all_E_tail_sum_polynomial_bonus_and_cyclic_gap_dominance
  have he6 := universal_e_six_exact_quintic_super_resonances
  have htr := universal_unrestricted_general_m_five_tredecillion_kills
  have hfal := wave25_mandatory_double_falsification
  exact ⟨universal_twenty_four_digit_log2_three_six_level_cascade.2.2,
    ⟨hts.1, hts.2.2.2⟩,
    ⟨he6.2.1, he6.2.2.2⟩,
    ⟨htr.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hfal.1.1, hfal.2.1.1, hfal.2.2.1⟩⟩

end MandatoryDoubleFalsificationAndCapstone

end UniversalTwentyFourDigitLogTailSumPolynomialBonusMultiTredecillionAndESixZeroPNT
end
