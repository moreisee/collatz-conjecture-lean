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
# Phase 25 Pillar 2 Wave 24 (`[KQ2A]` + `[KR2A]`++):
# 2-Level Continued-Fraction Cascade `3^{10781274} < 2^{17087915}` (`err = +1.633 × 10^{-15}`!),
# `E = 4` (`5.673B`) & `E = 5` (`12.568B`) Exact-Polynomial Super-Resonances,
# & COMPLETELY UNRESTRICTED `1.682 OCTILLION` (`1.542 OCTILLION` Unconditional!) Odd-Step Kills
# (ZERO Baker, ZERO PNT, ZERO `2^{71}`, ZERO Sieves/Floors!)

100% standalone pure-Mathlib module on `HEAD` — ZERO Baker, ZERO PNT, ZERO `MeasureTheory`,
ZERO `2^{71}`, ZERO numerical `2^X - 3^Y` prime sieves or floors!

## Main Results
- **§0 (`CoreStructuresAndUltraSharpLogBounds`)**:
  Reused pure-`ℕ` Bernoulli, Raney `(- | +)` rotation, universal 12-line propagated `-d_j`-bonus
  induction, and internal exact Syracuse orbit embedding (`r ≥ 94`, `3^{94} = 7.07 × 10^{44}`).
- **§1 (`SixteenDigitLogCascadeAndEFourFiveSuperResonances` — `[KQ2A]` & `[KR2A]` CRUSHED!)**:
  * **Theorem 1 (`universal_sixteen_digit_log2_three_cascade`)**:
    2-level CF binary-squaring cascade (`u_0 = 3^{53}/2^{84}` → `u_1 = 3^{190537}/2^{301994}` &
    `v_1 = 3^{111202}/2^{176251}` → `u_1^{56} · v_1 < 1`) proving **`(3 : ℝ) ^ 10781274 < (2 : ℝ) ^ 17087915`**
    and **`Real.log 3 / Real.log 2 < (17087915 : ℝ) / 10781274`** (`err = +1.633 × 10^{-15}`, ZERO big-exponent warnings!).
  * **Theorem 2 (`universal_e_four_and_e_five_exact_polynomial_bonus_super_resonances`)**:
    1. Exact symbolic cubic/quartic polynomial weight & bonus identities for:
       - `KQ2A E = 4` (`m = 33, c = (8, 0, 8, 13)`): `W(x) = 1 + 9x + x^2 + 9x^3 + 13x^4`,
         `E_bon(x) = 32 + 23x + 22x^2 + 13x^3`;
       - `KR2A E = 5` (`m = 25, c = (2, 5, 5, 2, 6)`): `W(x) = 1 + 3x + 6x^2 + 6x^3 + 3x^4 + 6x^5`,
         `E_bon(x) = 24 + 21x + 15x^2 + 9x^3 + 6x^4`;
    2. **`[KQ2A]` `E = 4` (`m = 33, g = 215`)**:
       - `δ = 1` (unconditional): `16,011,361 ≤ K / 215` (**`K > 3,442,442,400` — `3.442B`**, beats `[KQ2A]`'s `2.66B`!);
       - `δ = 2`: `21,197,823 ≤ K / 215` (**`K > 4,557,531,730` — `4.558B`**);
       - `δ = 3`: `26,384,285 ≤ K / 215` (**`K > 5,672,621,060` — `5.673B`**, beats `[KQ2A]`'s `4.89B`!);
    3. **`[KR2A]` `E = 5` (`m = 25, g = 196`)**:
       - `δ = 1` (unconditional): `39,274,230 ≤ K / 196` (**`K > 7,697,748,884` — `7.698B`**, beats `[KR2A]`'s `6.22B`!);
       - `δ = 2`: `51,698,973 ≤ K / 196` (**`K > 10,132,998,512` — `10.133B`**);
       - `δ = 3`: `64,123,717 ≤ K / 196` (**`K > 12,568,248,336` — `12.568B`**, beats `[KR2A]`'s `11.09B`!).
- **§2 (`MultiOctillionUnrestrictedGeneralMKills` — `232,000,000×` PAST WAVE 23!!)**:
  * **Theorem 3 (`universal_unrestricted_general_m_multi_octillion_kills`)**:
    14 COMPLETELY UNRESTRICTED single-branch (`r ≥ 94`, `10^{-18}` slack) kills (`ZERO` topology assumptions!):
    `Gen(35)` `8.11Q`, `Gen(44)` `68.49Q`, `Gen(46)` `581.57Q`,
    `Gen(48)` **`20.91 SEXTILLION`** (`[KR2A]`!), `Gen(50)` **`22.10 SEXTILLION`** (`[KR2A]`!),
    `Gen(52)` **`150.24 SEXTILLION`**, `Gen(54)` **`980.54 SEXTILLION`**,
    `Gen(55)` **`6.87 SEPTILLION`**, `Gen(56)` **`54.63 SEPTILLION`**,
    `Gen(58)` **`129.04 SEPTILLION`** (`141.40 SEPTILLION` at `δ = 3`!),
    `Gen(60)` **`198.42 SEPTILLION`**,
    **`Gen(61, g = 4,305,756,324,169) ⇒ 358,110,993,768,161 ≤ K / g (K > 1.542 OCTILLION UNCONDITIONAL!!)`**,
    **`Gen(61, g = 4,305,756,324,169, δ = 3) ⇒ 390,579,984,272,042 ≤ K / g (K > 1.682 OCTILLION!!)`**!
- **§3 (`MandatoryDoubleFalsificationAndCapstone`)**:
  * **Theorem 4 (`wave24_mandatory_double_falsification`)**: `3x - 1` (`{5, 7}` & `{17..91}`) +
    3 explicit positive odd/odd `ℤ_{(2)}` rational `m`-circuits (`w24W1` at exact `KQ2A E = 4, m = 33, g = 215, d_j = 3` on `E`,
    `w24W2` at exact `KR2A E = 5, m = 25, g = 196, d_j = 3` on `E`, and `w24W3` at sharp `r = 94`).
  * **Theorem 5 (`phase25_pillar2_wave24_sixteen_digit_octillion_and_e_four_five_master`)**.
-/

@[expose] public section
namespace UniversalSixteenDigitLogMultiOctillionUnrestrictedAndEFourFiveExactBonusZeroPNT

/-! ### §0. Core Structures, Pure-`ℕ` Bernoulli, Raney Rotation, Propagated Bonus, & Internal `r ≥ 94` Ladder -/


section CoreStructuresAndUltraSharpLogBounds

structure W24GeneralMCircuitPos (m : ℕ) where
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

private lemma w24_eq {m : ℕ} {c1 c2 : W24GeneralMCircuitPos m}
    (ha : c1.a = c2.a) (hd : c1.d = c2.d) (hw : c1.w = c2.w) : c1 = c2 := by
  cases c1; cases c2; simp only at ha hd hw; subst ha; subst hd; subst hw; rfl

/-- A positive `m`-circuit is nontrivial iff at least one valley `2^{a_j} w_j - 1 ≠ 1`. -/
def IsNontrivialMCircuitW24 {m : ℕ} (c : W24GeneralMCircuitPos m) : Prop :=
  ∃ j : Fin m, 2 ^ c.a j * c.w j ≠ 2

/-- Set of expanding blocks `E(c) = {j : Fin m | 2^{a_j + d_j} ≤ 3^{a_j}}`. -/
def expandingSetW24 {m : ℕ} (c : W24GeneralMCircuitPos m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)

/-- Number of expanding blocks `p = |E(c)|`. -/
def expandingCountW24 {m : ℕ} (c : W24GeneralMCircuitPos m) : ℕ :=
  (expandingSetW24 c).card

/-- Number of expanding blocks strictly preceding block `k`. -/
def expandingPrefixCountW24 {m : ℕ} (c : W24GeneralMCircuitPos m) (k : Fin m) : ℕ :=
  ((expandingSetW24 c).filter (fun j : Fin m => j.1 < k.1)).card

/-- Geometric sum `G_k(x) = ∑_{i < k} x ^ i`. -/
def geomSumW24 (x : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, x ^ i


/-- Cumulative geometric drop-bonus sum `E(m) = ∑_{k < m} G_k(x) = (G_m(x) - m) / (x - 1)`. -/
def geomBonusW24 (x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, geomSumW24 x k

/-- Cyclic expanding-mask prefix count for signature `σ : Fin m → Bool` rotated by `r : Fin m`. -/
def sigPrefixCountW24 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigPrefixCountW24 hm σ r k + if σ ⟨(k + r.1) % m, Nat.mod_lt _ hm⟩ then 1 else 0

/-- Cyclic expanding-mask weight `∑_{k < m} x ^ e(rot(σ, r), k)` over `ℝ`. -/
def sigWeightW24 (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℝ :=
  ∑ k ∈ Finset.range m, x ^ (sigPrefixCountW24 hm σ r k)

/-- Cyclic expanding-mask propagated `-d_j`-bonus `∑_{k < m} G_{e(rot(σ, r), k)}(x)` over `ℝ`. -/
def sigBonusW24 (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℝ :=
  ∑ k ∈ Finset.range m, geomSumW24 x (sigPrefixCountW24 hm σ r k)

/-- Pure-`ℕ` numerator of `q ^ m * sigWeightW24 (p / q) hm σ r` (100% kernel-computable for `decide`!). -/
def sigWeightNumAuxW24 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigWeightNumAuxW24 hm σ r p q k +
      p ^ (sigPrefixCountW24 hm σ r k) * q ^ (m - sigPrefixCountW24 hm σ r k)

/-- Pure-`ℕ` scaled weight `q ^ m * sigWeightW24 (p / q) hm σ r` (instant `decide` dominance & orientation checks!). -/
def sigWeightNumW24 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (p q : ℕ) : ℕ :=
  sigWeightNumAuxW24 hm σ r p q m

/-- Cyclic expanding-mask predicate: `E(c)` is contained in some cyclic shift of `σ`. -/
def HasExpandingMaskW24 {m : ℕ} (σ : Fin m → Bool) (c : W24GeneralMCircuitPos m) : Prop :=
  ∃ s : Fin m, ∀ j : Fin m, j ∈ expandingSetW24 c →
    σ ⟨(j.1 + s.1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ = true

/-- Exact cyclic expanding-signature predicate: `E(c)` equals some cyclic shift of `σ` identically. -/
def HasExactExpandingSignatureW24 {m : ℕ} (σ : Fin m → Bool) (c : W24GeneralMCircuitPos m) : Prop :=
  ∃ s : Fin m, ∀ j : Fin m, j ∈ expandingSetW24 c ↔
    σ ⟨(j.1 + s.1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ = true

/-- Cyclic rotation of a `W24GeneralMCircuitPos m` by shift `r : ℕ`. -/
def rotateMCircuitW24 {m : ℕ} (c : W24GeneralMCircuitPos m) (r : ℕ) : W24GeneralMCircuitPos m where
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

private lemma rotateMCircuitW24_rotate {m : ℕ} (c : W24GeneralMCircuitPos m) (r1 r2 : ℕ) :
    rotateMCircuitW24 (rotateMCircuitW24 c r1) r2 = rotateMCircuitW24 c ((r1 + r2) % m) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hidx : ∀ j : Fin m, (⟨((j.1 + r2) % m + r1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
      ⟨(j.1 + (r1 + r2) % m) % m, Nat.mod_lt _ hm0⟩ := by
    intro j; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
  refine w24_eq ?_ ?_ ?_
  · funext j; dsimp only [rotateMCircuitW24]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW24]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW24]; rw [hidx j]

/-- Partial ascent sum `A(c, u) = ∑_{j < u} c.a j`. -/
def partialAscentW24 {m : ℕ} (c : W24GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.a ⟨j, h⟩ else 0

/-- Partial drop sum `D(c, u) = ∑_{j < u} c.d j`. -/
def partialDropW24 {m : ℕ} (c : W24GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.d ⟨j, h⟩ else 0

/-- Partial total-step sum `S(c, u) = A(c, u) + D(c, u)`. -/
def partialStepW24 {m : ℕ} (c : W24GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  partialAscentW24 c u + partialDropW24 c u

private lemma partialAscentW24_zero {m : ℕ} (c : W24GeneralMCircuitPos m) :
    partialAscentW24 c 0 = 0 := by simp [partialAscentW24]

private lemma partialDropW24_zero {m : ℕ} (c : W24GeneralMCircuitPos m) :
    partialDropW24 c 0 = 0 := by simp [partialDropW24]

private lemma partialStepW24_zero {m : ℕ} (c : W24GeneralMCircuitPos m) :
    partialStepW24 c 0 = 0 := by simp [partialStepW24, partialAscentW24_zero, partialDropW24_zero]

private lemma partialAscentW24_succ {m : ℕ} (c : W24GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialAscentW24 c (u + 1) = partialAscentW24 c u + c.a ⟨u, hu⟩ := by
  simp only [partialAscentW24, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialDropW24_succ {m : ℕ} (c : W24GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialDropW24 c (u + 1) = partialDropW24 c u + c.d ⟨u, hu⟩ := by
  simp only [partialDropW24, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialStepW24_succ {m : ℕ} (c : W24GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialStepW24 c (u + 1) = partialStepW24 c u + (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩) := by
  unfold partialStepW24; rw [partialAscentW24_succ c hu, partialDropW24_succ c hu]; omega

private lemma partialAscentW24_full {m : ℕ} (c : W24GeneralMCircuitPos m) :
    partialAscentW24 c m = ∑ j : Fin m, c.a j := by
  unfold partialAscentW24; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialDropW24_full {m : ℕ} (c : W24GeneralMCircuitPos m) :
    partialDropW24 c m = ∑ j : Fin m, c.d j := by
  unfold partialDropW24; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialStepW24_full {m : ℕ} (c : W24GeneralMCircuitPos m) :
    partialStepW24 c m = ∑ j : Fin m, (c.a j + c.d j) := by
  unfold partialStepW24; rw [partialAscentW24_full, partialDropW24_full, Finset.sum_add_distrib]

private lemma partialAscentW24_mono {m : ℕ} (c : W24GeneralMCircuitPos m) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    partialAscentW24 c u₁ ≤ partialAscentW24 c u₂ := by
  unfold partialAscentW24; exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma rotate_bijective_w24 {m : ℕ} (hm0 : 0 < m) (r : ℕ) :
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

private lemma rotateMCircuitW24_sums {m : ℕ} (c : W24GeneralMCircuitPos m) (r : ℕ) :
    (∑ j : Fin m, (rotateMCircuitW24 c r).a j) = (∑ j : Fin m, c.a j) ∧
    (∑ j : Fin m, (rotateMCircuitW24 c r).d j) = (∑ j : Fin m, c.d j) ∧
    (∑ j : Fin m, ((rotateMCircuitW24 c r).a j + (rotateMCircuitW24 c r).d j)) =
      (∑ j : Fin m, (c.a j + c.d j)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hbij := rotate_bijective_w24 hm0 r
  exact ⟨Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)⟩

private lemma rotateMCircuitW24_nontrivial {m : ℕ} (c : W24GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW24 c) (r : ℕ) :
    IsNontrivialMCircuitW24 (rotateMCircuitW24 c r) := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨j, hj⟩ := hnt
  obtain ⟨k, hk⟩ := (rotate_bijective_w24 hm0 r).2 j
  dsimp only at hk
  refine ⟨k, ?_⟩; dsimp only [rotateMCircuitW24]; rw [hk]; exact hj

private lemma rotateMCircuitW24_expandingCount {m : ℕ} (c : W24GeneralMCircuitPos m) (r : ℕ) :
    expandingCountW24 (rotateMCircuitW24 c r) = expandingCountW24 c := by
  have hm0 : 0 < m := by have := c.hm; omega
  unfold expandingCountW24 expandingSetW24
  refine Finset.card_bij (fun j _ => (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m)) ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  · intro i _ k _ hik; exact (rotate_bijective_w24 hm0 r).1 hik
  · intro j hj
    obtain ⟨k, hk⟩ := (rotate_bijective_w24 hm0 r).2 j
    dsimp only at hk; refine ⟨k, ?_, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    dsimp only [rotateMCircuitW24]; rw [hk]; exact hj

private lemma rotateMCircuitW24_partial_rel {m : ℕ} (c : W24GeneralMCircuitPos m) (r : Fin m) :
    ∀ u : ℕ, u ≤ m →
      (r.1 + u ≤ m →
        partialAscentW24 (rotateMCircuitW24 c r.1) u + partialAscentW24 c r.1 =
          partialAscentW24 c (r.1 + u) ∧
        partialDropW24 (rotateMCircuitW24 c r.1) u + partialDropW24 c r.1 =
          partialDropW24 c (r.1 + u)) ∧
      (m ≤ r.1 + u →
        partialAscentW24 (rotateMCircuitW24 c r.1) u + partialAscentW24 c r.1 =
          (∑ j : Fin m, c.a j) + partialAscentW24 c (r.1 + u - m) ∧
        partialDropW24 (rotateMCircuitW24 c r.1) u + partialDropW24 c r.1 =
          (∑ j : Fin m, c.d j) + partialDropW24 c (r.1 + u - m)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  intro u; induction u with
  | zero =>
      intro _; refine ⟨fun _ => ?_, fun h => ?_⟩
      · simp [partialAscentW24_zero, partialDropW24_zero]
      · have := r.2; omega
  | succ u ih =>
      intro hu; have hult : u < m := by omega
      have ih' := ih (by omega)
      refine ⟨fun hle => ?_, fun hge => ?_⟩
      · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
        have hrult : r.1 + u < m := by omega
        have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
          apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
        have ha_eq : (rotateMCircuitW24 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW24]; rw [hidx]
        have hd_eq : (rotateMCircuitW24 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW24]; rw [hidx]
        constructor
        · rw [partialAscentW24_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialAscentW24_succ c hrult, ha_eq]; omega
        · rw [partialDropW24_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialDropW24_succ c hrult, hd_eq]; omega
      · by_cases heq : r.1 + u = m - 1
        · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
          have hrult : r.1 + u < m := by omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
            apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
          have ha_eq : (rotateMCircuitW24 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW24]; rw [hidx]
          have hd_eq : (rotateMCircuitW24 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW24]; rw [hidx]
          have hsub0 : r.1 + (u + 1) - m = 0 := by omega
          have hsum_m : (r.1 + u) + 1 = m := by omega
          have hfullA : partialAscentW24 c m = partialAscentW24 c (r.1 + u) + c.a ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialAscentW24 c) hsum_m.symm]; exact partialAscentW24_succ c hrult
          have hfullD : partialDropW24 c m = partialDropW24 c (r.1 + u) + c.d ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialDropW24 c) hsum_m.symm]; exact partialDropW24_succ c hrult
          constructor
          · rw [partialAscentW24_succ _ hult, hsub0, partialAscentW24_zero, add_zero, ← partialAscentW24_full c,
                hfullA, ha_eq]; omega
          · rw [partialDropW24_succ _ hult, hsub0, partialDropW24_zero, add_zero, ← partialDropW24_full c,
                hfullD, hd_eq]; omega
        · have hge' : m ≤ r.1 + u := by omega
          obtain ⟨ihA, ihD⟩ := ih'.2 hge'
          have hlt2 : r.1 + u - m < m := by have := r.2; omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u - m, hlt2⟩ := by
            apply Fin.ext; dsimp only
            calc (u + r.1) % m = ((r.1 + u - m) + m) % m := by congr 1; omega
              _ = (r.1 + u - m) % m := Nat.add_mod_right _ _
              _ = r.1 + u - m := Nat.mod_eq_of_lt hlt2
          have ha_eq : (rotateMCircuitW24 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW24]; rw [hidx]
          have hd_eq : (rotateMCircuitW24 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW24]; rw [hidx]
          have hsub_s : r.1 + (u + 1) - m = (r.1 + u - m) + 1 := by omega
          constructor
          · rw [partialAscentW24_succ _ hult, hsub_s, partialAscentW24_succ c hlt2, ha_eq]; omega
          · rw [partialDropW24_succ _ hult, hsub_s, partialDropW24_succ c hlt2, hd_eq]; omega

private lemma pure_nat_bernoulli_w24 {a b g : ℕ} (hba : b < a) (hg : 1 ≤ g) :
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

private lemma seven_pow_three_sub_two_le_w24 :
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

private lemma w24_nontrivial_r_ge_five_and_bernoulli {m : ℕ}
    (c : W24GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW24 c) :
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
    have h7ind := seven_pow_three_sub_two_le_w24 (c.a j) (c.ha_pos j)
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
    Fintype.prod_bijective nxt (rotate_bijective_w24 hm0 1) _ _ (fun _ => rfl)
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
  have hbern := pure_nat_bernoulli_w24 h3r_lt hg1
  rw [← pow_mul, ← pow_mul, mul_comm s g, mul_comm r g, hS_eq, hK_eq] at hbern
  exact ⟨hr5, hbern⟩



/-- **7-STEP 15-DIGIT BINARY-SQUARING PROOF OF `84/53 < 1054/665 < log 3 / log 2 < 24727/15601 < 485/306`**
(error `+1.68 × 10^{-9}`, ZERO big-exponent threshold issues!). -/
private lemma log3_div_log2_ultra_sharp_bounds_w24 :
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

private lemma L_le_r_x_of_243_w24 {m K S g : ℕ} (hm : 1 ≤ m)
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

private lemma L_lt_rx_minus_frac_w24 {m K S g p q : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 1 ≤ q)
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

private lemma w24_X0_exact_sum {m : ℕ} (c : W24GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) =
      ∑ j ∈ Finset.range m,
        2 ^ (partialAscentW24 c (j + 1) + partialDropW24 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW24 c (j + 1)) := by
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
      2 ^ (partialAscentW24 c k + partialDropW24 c k) * X k =
        3 ^ partialAscentW24 c k * X 0 +
          ∑ j ∈ Finset.range k,
            2 ^ (partialAscentW24 c (j + 1) + partialDropW24 c j) *
              (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
              3 ^ (partialAscentW24 c k - partialAscentW24 c (j + 1)) := by
    intro k; induction k with
    | zero => intro _; simp [partialAscentW24_zero, partialDropW24_zero]
    | succ k ih =>
        intro hk; have hlt : k < m := by omega
        have ih' := ih (by omega); have hst := hstepX k hlt
        rw [partialAscentW24_succ c hlt, partialDropW24_succ c hlt]
        have hpow_l : 2 ^ (partialAscentW24 c k + c.a ⟨k, hlt⟩ + (partialDropW24 c k + c.d ⟨k, hlt⟩)) * X (k + 1) =
            2 ^ (partialAscentW24 c k + partialDropW24 c k) * (2 ^ (c.a ⟨k, hlt⟩ + c.d ⟨k, hlt⟩) * X (k + 1)) := by
          conv_rhs => rw [← mul_assoc, ← pow_add]
          congr 1; exact congrArg (fun e => (2 : ℕ) ^ e) (by omega)
        rw [hpow_l, hst, mul_add]
        have h1 : 2 ^ (partialAscentW24 c k + partialDropW24 c k) * (3 ^ c.a ⟨k, hlt⟩ * X k) =
            3 ^ c.a ⟨k, hlt⟩ * (2 ^ (partialAscentW24 c k + partialDropW24 c k) * X k) := by ring
        rw [h1, ih', mul_add, ← mul_assoc, ← pow_add, add_comm (c.a ⟨k, hlt⟩), Finset.mul_sum]
        rw [Finset.sum_range_succ, add_assoc]
        congr 1
        rw [partialAscentW24_succ c hlt, Nat.sub_self, pow_zero, mul_one]; simp only [hlt, ↓reduceDIte]
        congr 1
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt : j < k := Finset.mem_range.mp hj
          have hle : partialAscentW24 c (j + 1) ≤ partialAscentW24 c k := partialAscentW24_mono c (by omega)
          have hsub : partialAscentW24 c k + c.a ⟨k, hlt⟩ - partialAscentW24 c (j + 1) =
              (partialAscentW24 c k - partialAscentW24 c (j + 1)) + c.a ⟨k, hlt⟩ := by omega
          rw [hsub, pow_add]; ring
        · rw [← mul_assoc, ← pow_add,
              show partialAscentW24 c k + partialDropW24 c k + c.a ⟨k, hlt⟩ =
                partialAscentW24 c k + c.a ⟨k, hlt⟩ + partialDropW24 c k by omega]
  have hm_eq := hrec m (le_refl m)
  have hAm : partialAscentW24 c m = K := partialAscentW24_full c
  have hDm : partialDropW24 c m = ∑ j : Fin m, c.d j := partialDropW24_full c
  have hADm : partialAscentW24 c m + partialDropW24 c m = S := by rw [hAm, hDm, ← Finset.sum_add_distrib]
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
      Fintype.prod_bijective nxt (rotate_bijective_w24 hm0 1) _ _ (fun _ => rfl)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  have hle : 3 ^ K * X 0 ≤ 2 ^ S * X 0 := Nat.mul_le_mul_right _ (le_of_lt h3lt)
  have hX0_val : X 0 = 2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩ := by dsimp only [X]; simp [Nat.zero_mod]
  rw [← hX0_val, Nat.sub_mul]; omega

private lemma w24_X0_strict_lt_sum {m : ℕ} (c : W24GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW24 c (j + 1) * 3 ^ (K - partialAscentW24 c (j + 1)) := by
  intro hm0 K S
  have hX0 := w24_X0_exact_sum c
  have hw0 : 1 ≤ c.w ⟨0, hm0⟩ := by have := c.hw_odd ⟨0, hm0⟩; omega
  have hle1 : (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ ≤ (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) := by
    rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hw0
  have hsum_lt : (∑ j ∈ Finset.range m,
        2 ^ (partialAscentW24 c (j + 1) + partialDropW24 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW24 c (j + 1))) <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW24 c (j + 1) * 3 ^ (K - partialAscentW24 c (j + 1)) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hm0⟩ (fun j hj => ?_)
    have hjlt : j < m := Finset.mem_range.mp hj; simp only [hjlt, ↓reduceDIte]
    have hbm : 2 ^ c.d ⟨j, hjlt⟩ - 1 < 2 ^ c.d ⟨j, hjlt⟩ := by
      have := Nat.one_le_pow (c.d ⟨j, hjlt⟩) 2 (by decide); omega
    have h1 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hbm (by positivity : 0 < 2 ^ (partialAscentW24 c (j + 1) + partialDropW24 c j)))
      (by positivity : 0 < 3 ^ (K - partialAscentW24 c (j + 1)))
    have h2 : 2 ^ (partialAscentW24 c (j + 1) + partialDropW24 c j) * 2 ^ c.d ⟨j, hjlt⟩ =
        2 ^ partialStepW24 c (j + 1) := by
      rw [← pow_add]; congr 1; unfold partialStepW24; rw [partialDropW24_succ c hjlt]; omega
    rwa [h2] at h1
  exact lt_of_le_of_lt (le_trans hle1 (le_of_eq hX0)) hsum_lt

private noncomputable def prefixRatioW24 {m : ℕ} (c : W24GeneralMCircuitPos m) (u : ℕ) : ℝ :=
  (3 : ℝ) ^ partialAscentW24 c u / (2 : ℝ) ^ partialStepW24 c u

private lemma prefixRatioW24_pos {m : ℕ} (c : W24GeneralMCircuitPos m) (u : ℕ) :
    0 < prefixRatioW24 c u := by unfold prefixRatioW24; positivity

private lemma prefixRatioW24_zero {m : ℕ} (c : W24GeneralMCircuitPos m) :
    prefixRatioW24 c 0 = 1 := by simp [prefixRatioW24, partialAscentW24_zero, partialStepW24_zero]

private lemma prefixRatioW24_succ {m : ℕ} (c : W24GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    prefixRatioW24 c (u + 1) =
      prefixRatioW24 c u * ((3 : ℝ) ^ c.a ⟨u, hu⟩ / (2 : ℝ) ^ (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩)) := by
  unfold prefixRatioW24; rw [partialAscentW24_succ c hu, partialStepW24_succ c hu, pow_add, pow_add]; ring

private lemma prefixRatioW24_full_lt_one {m : ℕ} (c : W24GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW24 c) : prefixRatioW24 c m < 1 := by
  have h3lt := (w24_nontrivial_r_ge_five_and_bernoulli c hnt).1
  unfold prefixRatioW24; rw [partialAscentW24_full, partialStepW24_full, div_lt_one (by positivity)]
  exact_mod_cast h3lt

private noncomputable def blockRatioW24 {m : ℕ} (c : W24GeneralMCircuitPos m) (j : Fin m) : ℝ :=
  (3 : ℝ) ^ c.a j / (2 : ℝ) ^ (c.a j + c.d j)

private lemma blockRatioW24_pos {m : ℕ} (c : W24GeneralMCircuitPos m) (j : Fin m) :
    0 < blockRatioW24 c j := by unfold blockRatioW24; positivity

private lemma prefixRatioW24_eq_prod {m : ℕ} (c : W24GeneralMCircuitPos m) {u : ℕ} (hu : u ≤ m) :
    prefixRatioW24 c u = ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW24 c j := by
  induction u with
  | zero => simp [prefixRatioW24_zero]
  | succ u ih =>
      have hlt : u < m := by omega
      rw [prefixRatioW24_succ c hlt, ih (by omega)]
      have hset : Finset.univ.filter (fun j : Fin m => j.1 < u + 1) =
          insert ⟨u, hlt⟩ (Finset.univ.filter (fun j : Fin m => j.1 < u)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨u, hlt⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => j.1 < u) := by simp
      rw [hset, Finset.prod_insert hnotmem, mul_comm]; rfl

private lemma prod_le_one_real_w24 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s); have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma one_le_prod_real_w24 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs1 := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma prod_le_prod_subset_one_le_real_w24 {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) (f : α → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0
  have hd1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real_w24 (t \ s) f (fun i hi => by
    have := Finset.mem_sdiff.mp hi; exact h1 i this.1 this.2)
  nlinarith

private lemma exists_min_prefix_suffix_le_one_w24 {m : ℕ} (c : W24GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW24 c) :
    ∃ rstar : Fin m, ∀ s : ℕ, s ≤ m →
      prefixRatioW24 (rotateMCircuitW24 c rstar.1) m ≤ prefixRatioW24 (rotateMCircuitW24 c rstar.1) s := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨rstar, _, hr_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin m => prefixRatioW24 c j.1) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  refine ⟨rstar, ?_⟩
  set c' := rotateMCircuitW24 c rstar.1
  have hrel := rotateMCircuitW24_partial_rel c rstar
  have hPm_eq : prefixRatioW24 c' m = prefixRatioW24 c m := by
    unfold prefixRatioW24
    rw [partialAscentW24_full, partialStepW24_full, partialAscentW24_full, partialStepW24_full,
        (rotateMCircuitW24_sums c rstar.1).1, (rotateMCircuitW24_sums c rstar.1).2.2]
  have hPm_lt : prefixRatioW24 c m < 1 := prefixRatioW24_full_lt_one c hnt
  intro s hs
  by_cases hsm : s = m
  · rw [hsm]
  · by_cases hlt : rstar.1 + s < m
    · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_lt hlt)
      change partialAscentW24 c' s + partialAscentW24 c rstar.1 = partialAscentW24 c (rstar.1 + s) at hA
      change partialDropW24 c' s + partialDropW24 c rstar.1 = partialDropW24 c (rstar.1 + s) at hD
      have hS : partialStepW24 c' s + partialStepW24 c rstar.1 = partialStepW24 c (rstar.1 + s) := by
        unfold partialStepW24; omega
      have hmin := hr_min ⟨rstar.1 + s, hlt⟩ (Finset.mem_univ _)
      have hmul : prefixRatioW24 c' s * prefixRatioW24 c rstar.1 = prefixRatioW24 c (rstar.1 + s) := by
        unfold prefixRatioW24; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have hpos := prefixRatioW24_pos c rstar.1
      have h1le : 1 ≤ prefixRatioW24 c' s := by nlinarith
      linarith
    · by_cases heq : rstar.1 + s = m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_eq heq)
        change partialAscentW24 c' s + partialAscentW24 c rstar.1 = partialAscentW24 c (rstar.1 + s) at hA
        change partialDropW24 c' s + partialDropW24 c rstar.1 = partialDropW24 c (rstar.1 + s) at hD
        rw [heq] at hA hD
        have hS : partialStepW24 c' s + partialStepW24 c rstar.1 = partialStepW24 c m := by
          unfold partialStepW24; omega
        have hmul : prefixRatioW24 c' s * prefixRatioW24 c rstar.1 = prefixRatioW24 c m := by
          unfold prefixRatioW24; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hmin0 := hr_min ⟨0, hm0⟩ (Finset.mem_univ _)
        rw [prefixRatioW24_zero] at hmin0
        have hpos_s := prefixRatioW24_pos c' s
        rw [hPm_eq, ← hmul]; nlinarith
      · have hgt : m < rstar.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 (le_of_lt hgt)
        change partialAscentW24 c' s + partialAscentW24 c rstar.1 =
          (∑ j : Fin m, c.a j) + partialAscentW24 c (rstar.1 + s - m) at hA
        change partialDropW24 c' s + partialDropW24 c rstar.1 =
          (∑ j : Fin m, c.d j) + partialDropW24 c (rstar.1 + s - m) at hD
        have hS : partialStepW24 c' s + partialStepW24 c rstar.1 =
            (∑ j : Fin m, (c.a j + c.d j)) + partialStepW24 c (rstar.1 + s - m) := by
          unfold partialStepW24; rw [Finset.sum_add_distrib]; omega
        have hlt2 : rstar.1 + s - m < m := by have := rstar.2; omega
        have hmin := hr_min ⟨rstar.1 + s - m, hlt2⟩ (Finset.mem_univ _)
        have hmul : prefixRatioW24 c' s * prefixRatioW24 c rstar.1 =
            prefixRatioW24 c m * prefixRatioW24 c (rstar.1 + s - m) := by
          unfold prefixRatioW24
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW24_full, partialStepW24_full, hA, hS]
        have hpos2 := prefixRatioW24_pos c (rstar.1 + s - m)
        have hpos_s := prefixRatioW24_pos c' s
        rw [hPm_eq]; nlinarith

private lemma exists_raney_boundary_suffix_le_one_w24 {m : ℕ} (c : W24GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW24 c) :
    have hm0 : 0 < m := by have := c.hm; omega
    ∃ r0 : Fin m,
      (∀ s : ℕ, s ≤ m →
        prefixRatioW24 (rotateMCircuitW24 c r0.1) m ≤ prefixRatioW24 (rotateMCircuitW24 c r0.1) s) ∧
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW24 (rotateMCircuitW24 c r0.1) ∧
      ((expandingSetW24 c).Nonempty → ⟨0, hm0⟩ ∈ expandingSetW24 (rotateMCircuitW24 c r0.1)) := by
  intro hm0
  have hlast_of_suf : ∀ (c' : W24GeneralMCircuitPos m),
      (∀ s : ℕ, s ≤ m → prefixRatioW24 c' m ≤ prefixRatioW24 c' s) →
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW24 c' := by
    intro c' hsuf hmem
    have hle := hsuf (m - 1) (by omega)
    have hsucc := prefixRatioW24_succ c' (by omega : m - 1 < m)
    have hmeq : m - 1 + 1 = m := by omega
    rw [hmeq] at hsucc
    have hpos := prefixRatioW24_pos c' (m - 1)
    have hRle1 : (3 : ℝ) ^ c'.a ⟨m - 1, by omega⟩ / (2 : ℝ) ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) ≤ 1 := by
      nlinarith
    rw [div_le_one (by positivity)] at hRle1
    have h3le2 : 3 ^ c'.a ⟨m - 1, by omega⟩ ≤ 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by
      exact_mod_cast hRle1
    simp only [expandingSetW24, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have heq : 3 ^ c'.a ⟨m - 1, by omega⟩ = 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by omega
    have hodd : 3 ^ c'.a ⟨m - 1, by omega⟩ % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have heven : 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) % 2 = 0 := by
      have := dvd_pow_self 2 (by have := c'.ha_pos ⟨m - 1, by omega⟩; omega : c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩ ≠ 0)
      omega
    omega
  obtain ⟨rstar, hsuf1⟩ := exists_min_prefix_suffix_le_one_w24 c hnt
  by_cases hne : (expandingSetW24 c).Nonempty
  · set c1 := rotateMCircuitW24 c rstar.1
    have hcard_eq : (expandingSetW24 c1).card = (expandingSetW24 c).card :=
      rotateMCircuitW24_expandingCount c rstar.1
    have hne1 : (expandingSetW24 c1).Nonempty := Finset.card_pos.mp (by rw [hcard_eq]; exact Finset.card_pos.mpr hne)
    obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image (expandingSetW24 c1) (fun j : Fin m => j.1) hne1
    have hlt_contr : ∀ i : Fin m, i.1 < j0.1 → blockRatioW24 c1 i ≤ 1 := by
      intro i hi; have hnot : i ∉ expandingSetW24 c1 := by intro hmem; have := hj0_min i hmem; omega
      simp only [expandingSetW24, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      unfold blockRatioW24; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot)
    have hpre_le : ∀ u : ℕ, u ≤ j0.1 → prefixRatioW24 c1 j0.1 ≤ prefixRatioW24 c1 u := by
      intro u hu; have hj0m : j0.1 ≤ m := le_of_lt j0.2
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < u))
          (Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : Finset.univ.filter (fun j : Fin m => j.1 < j0.1) =
          Finset.univ.filter (fun j : Fin m => j.1 < u) ∪
            Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      rw [prefixRatioW24_eq_prod c1 hj0m, prefixRatioW24_eq_prod c1 (le_trans hu hj0m),
          hunion, Finset.prod_union hdisj]
      have hpos : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW24 c1 j :=
        Finset.prod_nonneg (fun j _ => le_of_lt (blockRatioW24_pos c1 j))
      have hle1 : (∏ j ∈ Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1), blockRatioW24 c1 j) ≤ 1 :=
        prod_le_one_real_w24 _ _ (fun j _ => le_of_lt (blockRatioW24_pos c1 j))
          (fun j hj => hlt_contr j (Finset.mem_filter.mp hj).2.2)
      nlinarith
    set r0 : Fin m := ⟨(rstar.1 + j0.1) % m, Nat.mod_lt _ hm0⟩
    set c2 := rotateMCircuitW24 c1 j0.1
    have hc2_eq : c2 = rotateMCircuitW24 c r0.1 := rotateMCircuitW24_rotate c rstar.1 j0.1
    have hsuf2 : ∀ s : ℕ, s ≤ m → prefixRatioW24 c2 m ≤ prefixRatioW24 c2 s := by
      have hrel := rotateMCircuitW24_partial_rel c1 j0
      have hPm_eq : prefixRatioW24 c2 m = prefixRatioW24 c1 m := by
        unfold prefixRatioW24
        rw [partialAscentW24_full, partialStepW24_full, partialAscentW24_full, partialStepW24_full,
            (rotateMCircuitW24_sums c1 j0.1).1, (rotateMCircuitW24_sums c1 j0.1).2.2]
      have hP0_le1 : prefixRatioW24 c1 j0.1 ≤ 1 := by
        have := hpre_le 0 (Nat.zero_le _); rwa [prefixRatioW24_zero] at this
      have hPj0_pos := prefixRatioW24_pos c1 j0.1
      have hPm_pos := prefixRatioW24_pos c1 m
      intro s hs
      by_cases hle : j0.1 + s ≤ m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 hle
        change partialAscentW24 c2 s + partialAscentW24 c1 j0.1 = partialAscentW24 c1 (j0.1 + s) at hA
        change partialDropW24 c2 s + partialDropW24 c1 j0.1 = partialDropW24 c1 (j0.1 + s) at hD
        have hS : partialStepW24 c2 s + partialStepW24 c1 j0.1 = partialStepW24 c1 (j0.1 + s) := by
          unfold partialStepW24; omega
        have hmul : prefixRatioW24 c2 s * prefixRatioW24 c1 j0.1 = prefixRatioW24 c1 (j0.1 + s) := by
          unfold prefixRatioW24; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hsuf_js := hsuf1 (j0.1 + s) hle
        rw [hPm_eq]; nlinarith
      · have hgt : m ≤ j0.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 hgt
        change partialAscentW24 c2 s + partialAscentW24 c1 j0.1 =
          (∑ j : Fin m, c1.a j) + partialAscentW24 c1 (j0.1 + s - m) at hA
        change partialDropW24 c2 s + partialDropW24 c1 j0.1 =
          (∑ j : Fin m, c1.d j) + partialDropW24 c1 (j0.1 + s - m) at hD
        have hS : partialStepW24 c2 s + partialStepW24 c1 j0.1 =
            (∑ j : Fin m, (c1.a j + c1.d j)) + partialStepW24 c1 (j0.1 + s - m) := by
          unfold partialStepW24; rw [Finset.sum_add_distrib]; omega
        have hmul : prefixRatioW24 c2 s * prefixRatioW24 c1 j0.1 =
            prefixRatioW24 c1 m * prefixRatioW24 c1 (j0.1 + s - m) := by
          unfold prefixRatioW24
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW24_full, partialStepW24_full, hA, hS]
        have hpu := hpre_le (j0.1 + s - m) (by omega)
        rw [hPm_eq]; nlinarith
    refine ⟨r0, by rw [← hc2_eq]; exact hsuf2, by rw [← hc2_eq]; exact hlast_of_suf c2 hsuf2, ?_⟩
    intro _; rw [← hc2_eq]
    simp only [expandingSetW24, Finset.mem_filter, Finset.mem_univ, true_and] at hj0_mem ⊢
    dsimp only [c2, rotateMCircuitW24]
    have hidx : (⟨(0 + j0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j0 :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt j0.2)
    rw [hidx]; exact hj0_mem
  · exact ⟨rstar, hsuf1, hlast_of_suf _ hsuf1, fun h => absurd h hne⟩

private lemma interval_prod_le_expanding_prefix_w24 {m : ℕ} (c : W24GeneralMCircuitPos m)
    {s k : ℕ} (hsk : s ≤ k) (hkm : k ≤ m) :
    prefixRatioW24 c k / prefixRatioW24 c s ≤
      ∏ j ∈ (expandingSetW24 c).filter (fun j : Fin m => j.1 < k), blockRatioW24 c j := by
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < s))
      (Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Finset.univ.filter (fun j : Fin m => j.1 < k) =
      Finset.univ.filter (fun j : Fin m => j.1 < s) ∪
        Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdiv : prefixRatioW24 c k / prefixRatioW24 c s =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k), blockRatioW24 c j := by
    rw [prefixRatioW24_eq_prod c hkm, prefixRatioW24_eq_prod c (le_trans hsk hkm),
        hunion, Finset.prod_union hdisj, mul_div_cancel_left₀ _
          (ne_of_gt (Finset.prod_pos (fun j _ => blockRatioW24_pos c j)))]
  rw [hdiv]
  set I := Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)
  set I_E := I.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)
  set I_C := I.filter (fun j => ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j))
  have hsplit : (∏ j ∈ I, blockRatioW24 c j) = (∏ j ∈ I_E, blockRatioW24 c j) * (∏ j ∈ I_C, blockRatioW24 c j) :=
    (Finset.prod_filter_mul_prod_filter_not I (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) (blockRatioW24 c)).symm
  rw [hsplit]
  have hC_le1 : (∏ j ∈ I_C, blockRatioW24 c j) ≤ 1 :=
    prod_le_one_real_w24 I_C (blockRatioW24 c) (fun j _ => le_of_lt (blockRatioW24_pos c j)) (fun j hj => by
      have hnot : ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) := (Finset.mem_filter.mp hj).2
      unfold blockRatioW24; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot))
  have hsub : I_E ⊆ (expandingSetW24 c).filter (fun j : Fin m => j.1 < k) := by
    intro j hj; simp only [I_E, I, expandingSetW24, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.2, hj.1.2⟩
  have hE_le : (∏ j ∈ I_E, blockRatioW24 c j) ≤
      ∏ j ∈ (expandingSetW24 c).filter (fun j : Fin m => j.1 < k), blockRatioW24 c j :=
    prod_le_prod_subset_one_le_real_w24 hsub (blockRatioW24 c) (fun j _ => le_of_lt (blockRatioW24_pos c j))
      (fun j hj _ => by
        have hexp : 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j := by
          simp only [expandingSetW24, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj.1
        unfold blockRatioW24; rw [one_le_div (by positivity)]; exact_mod_cast hexp)
  have hIE_pos : 0 < ∏ j ∈ I_E, blockRatioW24 c j := Finset.prod_pos (fun j _ => blockRatioW24_pos c j)
  calc (∏ j ∈ I_E, blockRatioW24 c j) * (∏ j ∈ I_C, blockRatioW24 c j)
      ≤ (∏ j ∈ I_E, blockRatioW24 c j) * 1 := mul_le_mul_of_nonneg_left hC_le1 (le_of_lt hIE_pos)
    _ = ∏ j ∈ I_E, blockRatioW24 c j := mul_one _
    _ ≤ ∏ j ∈ (expandingSetW24 c).filter (fun j : Fin m => j.1 < k), blockRatioW24 c j := hE_le

private lemma universal_master_block_log_bound_with_drop_w24 {m : ℕ} (c : W24GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW24 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW24 c m ≤ prefixRatioW24 c s)
    (k : Fin m) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    let Elt := (expandingSetW24 c).filter (fun j : Fin m => j.1 < k.1)
    (c.a k : ℝ) < L + (x - 1) * (∑ j ∈ Elt, (c.a j : ℝ)) - ∑ j ∈ Elt, (c.d j : ℝ) := by
  intro K S x L Elt
  have hm0 : 0 < m := by have := c.hm; omega
  have h3lt := (w24_nontrivial_r_ge_five_and_bernoulli c hnt).1
  set ck := rotateMCircuitW24 c k.1
  have hsum_ck := rotateMCircuitW24_sums c k.1
  have hX0 := w24_X0_strict_lt_sum ck; dsimp only at hX0; rw [hsum_ck.1, hsum_ck.2.2] at hX0
  have ha_eq : ck.a ⟨0, hm0⟩ = c.a k := by
    dsimp only [ck, rotateMCircuitW24]
    have : (⟨(0 + k.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = k :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt k.2)
    rw [this]
  rw [ha_eq] at hX0
  have hX0_r : ((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW24 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW24 ck (t + 1)) := by
    have hcast : (((2 ^ S - 3 ^ K) * 2 ^ c.a k : ℕ) : ℝ) <
        ((∑ t ∈ Finset.range m, 2 ^ partialStepW24 ck (t + 1) * 3 ^ (K - partialAscentW24 ck (t + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hX0
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt h3lt), Nat.cast_sum] at hcast
    push_cast at hcast; exact hcast
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hdiv_lt : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, prefixRatioW24 ck m / prefixRatioW24 ck (t + 1) := by
    have hL : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k =
        (((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k) / (2 : ℝ) ^ S := by field_simp
    rw [hL]
    have hR : (∑ t ∈ Finset.range m, prefixRatioW24 ck m / prefixRatioW24 ck (t + 1)) =
        (∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW24 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW24 ck (t + 1))) /
          (2 : ℝ) ^ S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htlt : t < m := Finset.mem_range.mp ht
      have hAle : partialAscentW24 ck (t + 1) ≤ K := by
        dsimp only [K]; rw [← hsum_ck.1, ← partialAscentW24_full ck]; exact partialAscentW24_mono ck (by omega)
      unfold prefixRatioW24
      rw [partialAscentW24_full, partialStepW24_full, hsum_ck.1, hsum_ck.2.2]
      have h3split : (3 : ℝ) ^ K = (3 : ℝ) ^ partialAscentW24 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW24 ck (t + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hAle]
      dsimp only [K, S] at h3split ⊢; rw [h3split]; field_simp
    rw [hR]; exact div_lt_div_of_pos_right hX0_r h2S_pos
  have hrel := rotateMCircuitW24_partial_rel c k
  have hPck_m : prefixRatioW24 ck m = prefixRatioW24 c m := by
    unfold prefixRatioW24
    rw [partialAscentW24_full, partialStepW24_full, partialAscentW24_full, partialStepW24_full,
        hsum_ck.1, hsum_ck.2.2]
  have hterm_le : ∀ t ∈ Finset.range m,
      prefixRatioW24 ck m / prefixRatioW24 ck (t + 1) ≤ ∏ j ∈ Elt, blockRatioW24 c j := by
    intro t ht; have htlt : t < m := Finset.mem_range.mp ht
    by_cases hle : k.1 + (t + 1) ≤ m
    · obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).1 hle
      change partialAscentW24 ck (t + 1) + partialAscentW24 c k.1 = partialAscentW24 c (k.1 + (t + 1)) at hA
      change partialDropW24 ck (t + 1) + partialDropW24 c k.1 = partialDropW24 c (k.1 + (t + 1)) at hD
      have hS : partialStepW24 ck (t + 1) + partialStepW24 c k.1 = partialStepW24 c (k.1 + (t + 1)) := by
        unfold partialStepW24; omega
      have hmul : prefixRatioW24 ck (t + 1) * prefixRatioW24 c k.1 = prefixRatioW24 c (k.1 + (t + 1)) := by
        unfold prefixRatioW24; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have heq : prefixRatioW24 ck m / prefixRatioW24 ck (t + 1) =
          (prefixRatioW24 c m / prefixRatioW24 c (k.1 + (t + 1))) * prefixRatioW24 c k.1 := by
        rw [hPck_m, ← hmul]
        have hp1 := ne_of_gt (prefixRatioW24_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW24_pos c k.1)
        field_simp
      rw [heq]
      have hsuf1 : prefixRatioW24 c m / prefixRatioW24 c (k.1 + (t + 1)) ≤ 1 := by
        rw [div_le_one (prefixRatioW24_pos c _)]; exact hsuf (k.1 + (t + 1)) hle
      have hint := interval_prod_le_expanding_prefix_w24 c (Nat.zero_le k.1) (le_of_lt k.2)
      rw [prefixRatioW24_zero, div_one] at hint
      calc (prefixRatioW24 c m / prefixRatioW24 c (k.1 + (t + 1))) * prefixRatioW24 c k.1
          ≤ 1 * prefixRatioW24 c k.1 := mul_le_mul_of_nonneg_right hsuf1 (le_of_lt (prefixRatioW24_pos c k.1))
        _ = prefixRatioW24 c k.1 := one_mul _
        _ ≤ ∏ j ∈ Elt, blockRatioW24 c j := hint
    · have hgt : m < k.1 + (t + 1) := by omega
      obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).2 (le_of_lt hgt)
      change partialAscentW24 ck (t + 1) + partialAscentW24 c k.1 =
        (∑ j : Fin m, c.a j) + partialAscentW24 c (k.1 + (t + 1) - m) at hA
      change partialDropW24 ck (t + 1) + partialDropW24 c k.1 =
        (∑ j : Fin m, c.d j) + partialDropW24 c (k.1 + (t + 1) - m) at hD
      have hS : partialStepW24 ck (t + 1) + partialStepW24 c k.1 =
          S + partialStepW24 c (k.1 + (t + 1) - m) := by
        unfold partialStepW24; dsimp only [S]; rw [Finset.sum_add_distrib]; omega
      have hmul : prefixRatioW24 ck (t + 1) * prefixRatioW24 c k.1 =
          prefixRatioW24 c m * prefixRatioW24 c (k.1 + (t + 1) - m) := by
        unfold prefixRatioW24
        rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
            partialAscentW24_full, partialStepW24_full, hA, hS]
      have heq : prefixRatioW24 ck m / prefixRatioW24 ck (t + 1) =
          prefixRatioW24 c k.1 / prefixRatioW24 c (k.1 + (t + 1) - m) := by
        rw [hPck_m]
        have hp1 := ne_of_gt (prefixRatioW24_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW24_pos c (k.1 + (t + 1) - m))
        rw [div_eq_div_iff hp1 hp2]; linarith
      rw [heq]; exact interval_prod_le_expanding_prefix_w24 c (by omega) (le_of_lt k.2)
  have hprod_eq : (∏ j ∈ Elt, blockRatioW24 c j) =
      ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) / (2 : ℝ) ^ (∑ j ∈ Elt, c.d j) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_); unfold blockRatioW24; rw [div_pow, pow_add, div_div]
  set Asum := ∑ j ∈ Elt, c.a j
  set Dsum := ∑ j ∈ Elt, c.d j
  have hmb : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
    have hsum_ub : (∑ t ∈ Finset.range m, prefixRatioW24 ck m / prefixRatioW24 ck (t + 1)) ≤
        (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
      calc (∑ t ∈ Finset.range m, prefixRatioW24 ck m / prefixRatioW24 ck (t + 1))
          ≤ ∑ _t ∈ Finset.range m, (∏ j ∈ Elt, blockRatioW24 c j) :=
            Finset.sum_le_sum (fun t ht => hterm_le t ht)
        _ = (m : ℝ) * (∏ j ∈ Elt, blockRatioW24 c j) := by simp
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


private lemma geomSumW24_succ (x : ℝ) (p : ℕ) :
    geomSumW24 x (p + 1) = geomSumW24 x p + x ^ p := by
  unfold geomSumW24; exact Finset.sum_range_succ _ p

private lemma geomSumW24_mul_sub_one (x : ℝ) (p : ℕ) :
    (x - 1) * geomSumW24 x p = x ^ p - 1 := by
  induction p with
  | zero => simp [geomSumW24]
  | succ p ih => rw [geomSumW24_succ, mul_add, ih]; ring

private lemma geomSumW24_eq_div {x : ℝ} (hx : x ≠ 1) (p : ℕ) :
    geomSumW24 x p = (x ^ p - 1) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact geomSumW24_mul_sub_one x p

private lemma geomSumW24_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (p : ℕ) :
    geomSumW24 x p ≤ geomSumW24 y p := by
  unfold geomSumW24
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ hx hxy i)

private lemma geomSumW24_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    0 ≤ geomSumW24 x p := by
  unfold geomSumW24
  exact Finset.sum_nonneg (fun i _ => pow_nonneg hx i)

private lemma geomSumW24_le_of_le {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    geomSumW24 x a ≤ geomSumW24 x b := by
  unfold geomSumW24
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun i _ _ => pow_nonneg hx i)

private lemma geomBonusW24_succ (x : ℝ) (m : ℕ) :
    geomBonusW24 x (m + 1) = geomBonusW24 x m + geomSumW24 x m := by
  unfold geomBonusW24; exact Finset.sum_range_succ _ m

private lemma geomBonusW24_mul_sub_one (x : ℝ) (m : ℕ) :
    (x - 1) * geomBonusW24 x m = geomSumW24 x m - (m : ℝ) := by
  induction m with
  | zero => simp [geomBonusW24, geomSumW24]
  | succ m ih =>
      rw [geomBonusW24_succ, geomSumW24_succ, mul_add, ih, geomSumW24_mul_sub_one]
      push_cast; ring

private lemma geomBonusW24_eq_div {x : ℝ} (hx : x ≠ 1) (m : ℕ) :
    geomBonusW24 x m = (geomSumW24 x m - (m : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact geomBonusW24_mul_sub_one x m

private lemma geomBonusW24_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) :
    geomBonusW24 x m ≤ geomBonusW24 y m := by
  unfold geomBonusW24
  exact Finset.sum_le_sum (fun i _ => geomSumW24_mono hx hxy i)

private lemma geomBonusW24_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ geomBonusW24 x m := by
  unfold geomBonusW24
  exact Finset.sum_nonneg (fun i _ => geomSumW24_nonneg hx i)

private lemma expanding_prefix_sum_le_propagated_bonus_w24 {m : ℕ} {δ : ℝ}
    (c : W24GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW24 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW24 c m ≤ prefixRatioW24 c s)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW24 c → δ ≤ (c.d j : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∀ u : ℕ, u ≤ m →
      ∑ j ∈ (expandingSetW24 c).filter (fun j : Fin m => j.1 < u), (c.a j : ℝ) ≤
        geomSumW24 x ((expandingSetW24 c).filter (fun j : Fin m => j.1 < u)).card * L -
          δ * geomBonusW24 x ((expandingSetW24 c).filter (fun j : Fin m => j.1 < u)).card := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  intro u; induction u with
  | zero => intro _; simp [geomSumW24, geomBonusW24]
  | succ u ih =>
      intro hu
      have hlt : u < m := by omega
      have ih' := ih (by omega)
      set E_u := (expandingSetW24 c).filter (fun j : Fin m => j.1 < u)
      set E_u1 := (expandingSetW24 c).filter (fun j : Fin m => j.1 < u + 1)
      by_cases hmem : (⟨u, hlt⟩ : Fin m) ∈ expandingSetW24 c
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
        have hmb := universal_master_block_log_bound_with_drop_w24 c hnt hsuf ⟨u, hlt⟩; dsimp only at hmb
        change (c.a ⟨u, hlt⟩ : ℝ) < L + (x - 1) * (∑ j ∈ E_u, (c.a j : ℝ)) - ∑ j ∈ E_u, (c.d j : ℝ) at hmb
        have hD_ge : δ * (E_u.card : ℝ) ≤ ∑ j ∈ E_u, (c.d j : ℝ) := by
          calc δ * (E_u.card : ℝ) = ∑ _j ∈ E_u, δ := by simp [mul_comm]
            _ ≤ ∑ j ∈ E_u, (c.d j : ℝ) :=
              Finset.sum_le_sum (fun j hj => hδ j (Finset.mem_filter.mp hj).1)
        have hmul := mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ x - 1)
        have hgs := geomSumW24_mul_sub_one x E_u.card
        have hgb := geomBonusW24_mul_sub_one x E_u.card
        have ha_lt : (c.a ⟨u, hlt⟩ : ℝ) < x ^ E_u.card * L - δ * geomSumW24 x E_u.card := by
          have h1 : (x - 1) * (geomSumW24 x E_u.card * L - δ * geomBonusW24 x E_u.card) =
              x ^ E_u.card * L - L - δ * geomSumW24 x E_u.card + δ * (E_u.card : ℝ) := by
            calc (x - 1) * (geomSumW24 x E_u.card * L - δ * geomBonusW24 x E_u.card)
                = ((x - 1) * geomSumW24 x E_u.card) * L - δ * ((x - 1) * geomBonusW24 x E_u.card) := by ring
              _ = (x ^ E_u.card - 1) * L - δ * (geomSumW24 x E_u.card - (E_u.card : ℝ)) := by rw [hgs, hgb]
              _ = x ^ E_u.card * L - L - δ * geomSumW24 x E_u.card + δ * (E_u.card : ℝ) := by ring
          linarith
        rw [hset, Finset.sum_insert hnotmem, Finset.card_insert_of_notMem hnotmem,
            geomSumW24_succ, geomBonusW24_succ]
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
private lemma block_lt_x_pow_e_sub_bonus_w24 {m : ℕ} {δ : ℝ} (c' : W24GeneralMCircuitPos m)
    (hnt' : IsNontrivialMCircuitW24 c')
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW24 c' m ≤ prefixRatioW24 c' s)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW24 c' → δ ≤ (c'.d j : ℝ))
    (k : Fin m) :
    let K := ∑ j : Fin m, c'.a j
    let S := ∑ j : Fin m, (c'.a j + c'.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    (c'.a k : ℝ) < x ^ (expandingPrefixCountW24 c' k) * L - δ * geomSumW24 x (expandingPrefixCountW24 c' k) := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hmb := universal_master_block_log_bound_with_drop_w24 c' hnt' hsuf k
  have hpre := expanding_prefix_sum_le_propagated_bonus_w24 c' hnt' hsuf hδ k.1 (le_of_lt k.2)
  dsimp only at hmb hpre
  set E_k := (expandingSetW24 c').filter (fun j : Fin m => j.1 < k.1)
  change (c'.a k : ℝ) < L + (x - 1) * (∑ j ∈ E_k, (c'.a j : ℝ)) - ∑ j ∈ E_k, (c'.d j : ℝ) at hmb
  change ∑ j ∈ E_k, (c'.a j : ℝ) ≤ geomSumW24 x E_k.card * L - δ * geomBonusW24 x E_k.card at hpre
  have hD_ge : δ * (E_k.card : ℝ) ≤ ∑ j ∈ E_k, (c'.d j : ℝ) := by
    calc δ * (E_k.card : ℝ) = ∑ _j ∈ E_k, δ := by simp [mul_comm]
      _ ≤ ∑ j ∈ E_k, (c'.d j : ℝ) :=
        Finset.sum_le_sum (fun j hj => hδ j (Finset.mem_filter.mp hj).1)
  have hmul := mul_le_mul_of_nonneg_left hpre (by linarith : (0 : ℝ) ≤ x - 1)
  have hgs := geomSumW24_mul_sub_one x E_k.card
  have hgb := geomBonusW24_mul_sub_one x E_k.card
  have h1 : (x - 1) * (geomSumW24 x E_k.card * L - δ * geomBonusW24 x E_k.card) =
      x ^ E_k.card * L - L - δ * geomSumW24 x E_k.card + δ * (E_k.card : ℝ) := by
    calc (x - 1) * (geomSumW24 x E_k.card * L - δ * geomBonusW24 x E_k.card)
        = ((x - 1) * geomSumW24 x E_k.card) * L - δ * ((x - 1) * geomBonusW24 x E_k.card) := by ring
      _ = (x ^ E_k.card - 1) * L - δ * (geomSumW24 x E_k.card - (E_k.card : ℝ)) := by rw [hgs, hgb]
      _ = x ^ E_k.card * L - L - δ * geomSumW24 x E_k.card + δ * (E_k.card : ℝ) := by ring
  change (c'.a k : ℝ) < x ^ E_k.card * L - δ * geomSumW24 x E_k.card
  linarith

private lemma rotateMCircuitW24_expanding_drop_ge {m : ℕ} {δ : ℝ} (c : W24GeneralMCircuitPos m)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW24 c → δ ≤ (c.d j : ℝ)) (r : ℕ) :
    ∀ j : Fin m, j ∈ expandingSetW24 (rotateMCircuitW24 c r) → δ ≤ ((rotateMCircuitW24 c r).d j : ℝ) := by
  intro j hj
  have hm0 : 0 < m := by have := c.hm; omega
  have hmem : (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW24 c := by
    simp only [expandingSetW24, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  exact hδ _ hmem


private lemma sigPrefixCountW24_eq_card {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (k : ℕ) :
    sigPrefixCountW24 hm σ r k =
      ((Finset.range k).filter (fun i => σ ⟨(i + r.1) % m, Nat.mod_lt _ hm⟩)).card := by
  induction k with
  | zero => simp [sigPrefixCountW24]
  | succ k ih =>
      simp only [sigPrefixCountW24, Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), ih]
      · rw [ih, add_zero]

private lemma sigPrefixCountW24_le_self {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (k : ℕ) :
    sigPrefixCountW24 hm σ r k ≤ k := by
  induction k with
  | zero => simp [sigPrefixCountW24]
  | succ k ih => simp only [sigPrefixCountW24]; split_ifs <;> omega

private lemma sigWeightNumAuxW24_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {p q : ℕ} (hq : 1 ≤ q) : ∀ n : ℕ, n ≤ m →
    (sigWeightNumAuxW24 hm σ r p q n : ℝ) =
      (q : ℝ) ^ m * ∑ k ∈ Finset.range n, ((p : ℝ) / (q : ℝ)) ^ (sigPrefixCountW24 hm σ r k) := by
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  intro n; induction n with
  | zero => intro _; simp [sigWeightNumAuxW24]
  | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [sigWeightNumAuxW24, Nat.cast_add, ih', Finset.sum_range_succ, mul_add]
      congr 1
      have he_le : sigPrefixCountW24 hm σ r n ≤ m := le_trans (sigPrefixCountW24_le_self hm σ r n) (by omega)
      have hqm : (q : ℝ) ^ m = (q : ℝ) ^ (sigPrefixCountW24 hm σ r n) * (q : ℝ) ^ (m - sigPrefixCountW24 hm σ r n) := by
        rw [← pow_add, Nat.add_sub_cancel' he_le]
      push_cast; rw [div_pow, hqm]; field_simp

private lemma sigWeightNumW24_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {p q : ℕ} (hq : 1 ≤ q) :
    (sigWeightNumW24 hm σ r p q : ℝ) = (q : ℝ) ^ m * sigWeightW24 ((p : ℝ) / (q : ℝ)) hm σ r :=
  sigWeightNumAuxW24_cast hm σ r hq m le_rfl

private lemma sigWeightW24_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    sigWeightW24 x hm σ r ≤ sigWeightW24 y hm σ r := by
  unfold sigWeightW24
  exact Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ hx hxy _)

private lemma sigBonusW24_mul_sub_one (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) :
    (x - 1) * sigBonusW24 x hm σ r = sigWeightW24 x hm σ r - (m : ℝ) := by
  unfold sigBonusW24 sigWeightW24
  rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.range m, (x - 1) * geomSumW24 x (sigPrefixCountW24 hm σ r k)
      = ∑ k ∈ Finset.range m, (x ^ (sigPrefixCountW24 hm σ r k) - 1) :=
        Finset.sum_congr rfl (fun k _ => geomSumW24_mul_sub_one x _)
    _ = (∑ k ∈ Finset.range m, x ^ (sigPrefixCountW24 hm σ r k)) - ∑ _k ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_sub_distrib _ _
    _ = (∑ k ∈ Finset.range m, x ^ (sigPrefixCountW24 hm σ r k)) - (m : ℝ) := by simp

private lemma sigBonusW24_eq_div {x : ℝ} (hx : x ≠ 1) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) :
    sigBonusW24 x hm σ r = (sigWeightW24 x hm σ r - (m : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact sigBonusW24_mul_sub_one x hm σ r

private lemma sigBonusW24_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    sigBonusW24 x hm σ r ≤ sigBonusW24 y hm σ r := by
  unfold sigBonusW24
  exact Finset.sum_le_sum (fun k _ => geomSumW24_mono hx hxy _)

private lemma sigBonusW24_nonneg {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    0 ≤ sigBonusW24 x hm σ r := by
  unfold sigBonusW24
  exact Finset.sum_nonneg (fun k _ => geomSumW24_nonneg hx _)

private lemma sigWeightW24_eq_sum_pow {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    (p : Fin m → ℕ) (hp : ∀ k : Fin m, sigPrefixCountW24 hm σ r k.1 = p k) (x : ℝ) :
    sigWeightW24 x hm σ r = ∑ k : Fin m, x ^ (p k) := by
  unfold sigWeightW24
  rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ sigPrefixCountW24 hm σ r k) m]
  exact Finset.sum_congr rfl (fun k _ => by rw [hp k])

end CoreStructuresAndUltraSharpLogBounds


/-! ### §1. Universal Arbitrary-Topology Cyclic Signature Propagated `-d_j`-Bonus Theorem (`[KI2A]` + `[KJ2A]`++!) -/

section UniversalCyclicSignaturePropagatedBonus

private lemma universal_exact_propagated_drop_bonus_all_m_circuits_w24 {m : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (c : W24GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW24 c)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW24 c → δ ≤ (c.d j : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∃ r0 : Fin m,
      let c' := rotateMCircuitW24 c r0.1
      let W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW24 c' k)
      (⟨m - 1, by have := c.hm; omega⟩ ∉ expandingSetW24 c') ∧
      ((expandingSetW24 c).Nonempty → ⟨0, by have := c.hm; omega⟩ ∈ expandingSetW24 c') ∧
      (∀ k : Fin m, (c'.a k : ℝ) < x ^ (expandingPrefixCountW24 c' k) * L - δ * geomSumW24 x (expandingPrefixCountW24 c' k)) ∧
      ((K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1))) ∧
      (∀ W_star : ℝ, W_E ≤ W_star → δ * W_star ≤ (x - 1) * (K : ℝ) →
        (K : ℝ) < W_star * L - δ * ((W_star - (m : ℝ)) / (x - 1))) := by
  intro K S x L
  have hm1 := c.hm
  have hm0 : 0 < m := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w24.1
  have hx_gt1 : 1 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  have hxm1_ne : x - 1 ≠ 0 := ne_of_gt hxm1_pos
  have h3lt := (w24_nontrivial_r_ge_five_and_bernoulli c hnt).1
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
  obtain ⟨r0, hsuf, hlast_notE, hstart⟩ := exists_raney_boundary_suffix_le_one_w24 c hnt
  refine ⟨r0, hlast_notE, hstart, ?_⟩
  set c' := rotateMCircuitW24 c r0.1
  set W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW24 c' k)
  have hnt' := rotateMCircuitW24_nontrivial c hnt r0.1
  have hsums := rotateMCircuitW24_sums c r0.1
  have hδ' := rotateMCircuitW24_expanding_drop_ge c hδ r0.1
  have hpt : ∀ k : Fin m,
      (c'.a k : ℝ) < x ^ (expandingPrefixCountW24 c' k) * L - δ * geomSumW24 x (expandingPrefixCountW24 c' k) := by
    intro k
    have hb := block_lt_x_pow_e_sub_bonus_w24 c' hnt' hsuf hδ' k
    dsimp only at hb; rw [hsums.1, hsums.2.2] at hb; exact hb
  have hbon_sum : (∑ k : Fin m, geomSumW24 x (expandingPrefixCountW24 c' k)) = (W_E - (m : ℝ)) / (x - 1) := by
    rw [eq_div_iff hxm1_ne, mul_comm, Finset.mul_sum]
    calc ∑ k : Fin m, (x - 1) * geomSumW24 x (expandingPrefixCountW24 c' k)
        = ∑ k : Fin m, (x ^ (expandingPrefixCountW24 c' k) - 1) :=
          Finset.sum_congr rfl (fun k _ => geomSumW24_mul_sub_one x _)
      _ = (∑ k : Fin m, x ^ (expandingPrefixCountW24 c' k)) - ∑ _k : Fin m, (1 : ℝ) :=
          Finset.sum_sub_distrib _ _
      _ = W_E - (m : ℝ) := by simp [W_E]
  have hglob : (K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1)) := by
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hpt k)
    rw [← Nat.cast_sum, hsums.1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hbon_sum] at hsum
    exact hsum
  have hWE_pos : 0 < W_E := by
    have h1 : (m : ℝ) ≤ W_E := by
      calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
        _ ≤ ∑ k : Fin m, x ^ (expandingPrefixCountW24 c' k) :=
          Finset.sum_le_sum (fun k _ => one_le_pow₀ (le_of_lt hx_gt1))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    linarith
  have hWE_ge_m : (m : ℝ) ≤ W_E := by
    calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
      _ ≤ ∑ k : Fin m, x ^ (expandingPrefixCountW24 c' k) :=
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
private lemma neg_log_bernoulli_bound_w24 {m g p q K S : ℕ}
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
private lemma universal_propagated_bonus_fractional_resonance_r_kill_w24 {m g p q : ℕ} {W E_bon δ : ℝ}
    (c : W24GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW24 c)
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
  obtain ⟨h3lt, hdiv⟩ := w24_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨_, hbern⟩ := hdiv hgS hgK
  have hL_lt := neg_log_bernoulli_bound_w24 hm1 h3lt hgK hK1 hq hbern hfrac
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
private lemma two_branch_propagated_bonus_r_kill_helper_w24
    {m g p1 p2 q2 Rmax : ℕ} {W Wlo Whi E_bon Elo δ xhi : ℝ}
    (c : W24GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW24 c)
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
  obtain ⟨_, hdiv⟩ := w24_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hxW_lt : (Real.log 3 / Real.log 2) * W ≤ xhi * Whi :=
    mul_le_mul (le_of_lt hx_hi) hW_hi (le_of_lt hW_pos) (by linarith [log3_div_log2_ultra_sharp_bounds_w24.1])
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
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w24 c hnt hgS hgK (by decide) hW_pos hK_lt hfp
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
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w24 c hnt hgS hgK hq2 hW_pos hK_lt hfp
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
nontrivial positive `3x + 1` `m`-circuit `c` satisfying `HasExpandingMaskW24 σ c`, and **EVERY**
`δ ≥ 0` with `∀ j ∈ expandingSetW24 c, δ ≤ (c.d j : ℝ)` (`δ = 1` unconditionally via `c.hd_pos`!):
there exist a Raney-boundary rotation `r0 : Fin m` (`c' := rotateMCircuitW24 c r0.1`) and a
cyclic signature alignment `r_opt : Fin m` such that:
1. **Pointwise Prefix Dominance**: `∀ k : Fin m, expandingPrefixCountW24 c' k ≤ sigPrefixCountW24 hm0 σ r_opt k.1`;
2. **Weight Dominance**: `W_E(c') ≤ sigWeightW24 x hm0 σ r_opt`;
3. **Exact-Signature `(- | +)` Boundary Sharpening**: if `HasExactExpandingSignatureW24 σ c` and
   `(expandingSetW24 c).Nonempty`, then `σ r_opt = true ∧ σ ⟨(m - 1 + r_opt.1) % m, _⟩ = false`;
4. **Universal Propagated `-d_j`-Bonus Ceiling**: for **ANY** upper envelope `W_star` dominating
   `sigWeightW24 x hm0 σ r_opt` (in particular, ANY `W_star` with `∀ r : Fin m, sigWeightW24 x hm0 σ r ≤ W_star`!)
   satisfying `δ * W_star ≤ (x - 1) * K`:
   **`(K : ℝ) < W_star * L - δ * ((W_star - m) / (x - 1))`**! -/
private lemma universal_cyclic_mask_propagated_drop_bonus_w24 {m : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (σ : Fin m → Bool) (c : W24GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW24 c)
    (hmask : HasExpandingMaskW24 σ c)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW24 c → δ ≤ (c.d j : ℝ)) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∃ r0 r_opt : Fin m,
      let c' := rotateMCircuitW24 c r0.1
      (∀ k : Fin m, expandingPrefixCountW24 c' k ≤ sigPrefixCountW24 hm0 σ r_opt k.1) ∧
      ((∑ k : Fin m, x ^ (expandingPrefixCountW24 c' k)) ≤ sigWeightW24 x hm0 σ r_opt) ∧
      ((∀ j : Fin m, j ∈ expandingSetW24 c ↔ σ ⟨(j.1 + (r_opt.1 + m - r0.1) % m) % m, Nat.mod_lt _ hm0⟩ = true) →
        (expandingSetW24 c).Nonempty →
        σ r_opt = true ∧ σ ⟨(m - 1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = false) ∧
      (∀ W_star : ℝ, sigWeightW24 x hm0 σ r_opt ≤ W_star → δ * W_star ≤ (x - 1) * (K : ℝ) →
        (K : ℝ) < W_star * L - δ * ((W_star - (m : ℝ)) / (x - 1))) := by
  intro hm0 K S x L
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w24.1
  have hx_gt1 : 1 < x := by linarith
  obtain ⟨r0, hlast_notE, hstart, _, _, htrans⟩ :=
    universal_exact_propagated_drop_bonus_all_m_circuits_w24 hδ_nn c hnt hδ
  obtain ⟨s, hs⟩ := hmask
  set c' := rotateMCircuitW24 c r0.1
  set r_opt : Fin m := ⟨(r0.1 + s.1) % m, Nat.mod_lt _ hm0⟩
  refine ⟨r0, r_opt, ?_⟩
  have hmask' : ∀ j : Fin m, j ∈ expandingSetW24 c' →
      σ ⟨(j.1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = true := by
    intro j hj
    have hj_c : (⟨(j.1 + r0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW24 c := by
      simp only [expandingSetW24, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    have h1 := hs _ hj_c
    have hidx : (⟨((j.1 + r0.1) % m + s.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨(j.1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ := by
      apply Fin.ext; dsimp only [r_opt]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
    rwa [hidx] at h1
  have hpt : ∀ k : Fin m, expandingPrefixCountW24 c' k ≤ sigPrefixCountW24 hm0 σ r_opt k.1 := by
    intro k
    rw [sigPrefixCountW24_eq_card]
    unfold expandingPrefixCountW24
    refine Finset.card_le_card_of_injOn (fun j : Fin m => j.1) ?_ (fun i _ j _ hij => Fin.ext hij)
    intro j hj
    have hjE := (Finset.mem_filter.mp hj).1
    have hjlt := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨hjlt, hmask' j hjE⟩
  have hWE_le : (∑ k : Fin m, x ^ (expandingPrefixCountW24 c' k)) ≤ sigWeightW24 x hm0 σ r_opt := by
    unfold sigWeightW24
    rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ sigPrefixCountW24 hm0 σ r_opt k) m]
    exact Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) (hpt k))
  have hbdry : (∀ j : Fin m, j ∈ expandingSetW24 c ↔ σ ⟨(j.1 + (r_opt.1 + m - r0.1) % m) % m, Nat.mod_lt _ hm0⟩ = true) →
      (expandingSetW24 c).Nonempty →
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
      have hj0E : j0 ∈ expandingSetW24 c := (hexact j0).mpr (by rw [hj0_idx]; exact htrue)
      have hlastE : ⟨m - 1, by omega⟩ ∈ expandingSetW24 c' := by
        simp only [expandingSetW24, Finset.mem_filter, Finset.mem_univ, true_and] at hj0E ⊢
        exact hj0E
      exact hlast_notE hlastE
    exact ⟨h0_true, hm1_false⟩
  exact ⟨hpt, hWE_le, hbdry, fun W_star hW hδW => htrans W_star (le_trans hWE_le hW) hδW⟩


end UniversalCyclicSignaturePropagatedBonus

section InternalRNinetyFourLadder

/-- Odd part of a natural number (well-founded recursion on all `ℕ`). -/
def oddPartW24 (x : ℕ) : ℕ :=
  if h : x = 0 then 0
  else if x % 2 = 0 then oddPartW24 (x / 2)
  else x
termination_by x

/-- Exact Syracuse map `x ↦ oddPart (3 * x + 1)` on all `ℕ`. -/
def syrStepW24 (x : ℕ) : ℕ := oddPartW24 (3 * x + 1)

/-- Pure structural-recursion fuel-bounded halving (for instant kernel `decide`!). -/
def divTwoFuelW24 : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % 2 = 0 then divTwoFuelW24 fuel (x / 2) else x

/-- Pure structural-recursion drop-below verifier (returns `true` iff `cur` drops `< n` in `≤ steps` verified Syracuse steps). -/
def dropsBelowAuxW24 (n : ℕ) : ℕ → ℕ → Bool
  | 0, cur => decide (cur < n)
  | steps + 1, cur =>
      if cur < n then true
      else
        let nxt := divTwoFuelW24 16 (3 * cur + 1)
        if nxt % 2 == 1 then dropsBelowAuxW24 n steps nxt else false

/-- Checks that every odd integer `2 * (start + k) + 3` for `0 ≤ k < count` drops strictly below itself in `≤ maxSteps` Syracuse steps. -/
def checkOddRangeDropW24 (start count maxSteps : ℕ) : Bool :=
  (List.range count).all (fun k => dropsBelowAuxW24 (2 * (start + k) + 3) maxSteps (2 * (start + k) + 3))

/-- Block entry valley `y_j = 2 ^ (c.a j) * c.w j - 1` of an `m`-circuit `c`. -/
def valleyW24 {m : ℕ} (c : W24GeneralMCircuitPos m) (j : Fin m) : ℕ :=
  2 ^ c.a j * c.w j - 1

private lemma valleyW24_odd {m : ℕ} (c : W24GeneralMCircuitPos m) (j : Fin m) :
    valleyW24 c j % 2 = 1 := by
  unfold valleyW24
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

private lemma valleyW24_eq {m : ℕ} (c : W24GeneralMCircuitPos m) (j : Fin m) :
    have hm0 : 0 < m := by have := c.hm; omega
    valleyW24 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j) =
      3 ^ c.a j * valleyW24 c j + (3 ^ c.a j - 2 ^ c.a j) := by
  have hm0 : 0 < m := by have := c.hm; omega
  dsimp only
  unfold valleyW24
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

private lemma oddPartW24_mul_two_pow (k : ℕ) {z : ℕ} (hz : z % 2 = 1) :
    oddPartW24 (2 ^ k * z) = z := by
  induction k with
  | zero =>
      rw [pow_zero, one_mul]
      unfold oddPartW24
      have hne : z ≠ 0 := by omega
      have hno : ¬ z % 2 = 0 := by omega
      simp [hne, hno]
  | succ k ih =>
      rw [pow_succ', mul_assoc]
      have hne : 2 * (2 ^ k * z) ≠ 0 := by
        have hz0 : 0 < z := by omega
        positivity
      have hev : (2 * (2 ^ k * z)) % 2 = 0 := by omega
      conv_lhs => unfold oddPartW24
      simp only [hne, hev, ↓reduceDIte, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ih

private lemma divTwoFuelW24_eq_oddPartW24 (fuel : ℕ) : ∀ x : ℕ,
    divTwoFuelW24 fuel x % 2 = 1 → divTwoFuelW24 fuel x = oddPartW24 x := by
  induction fuel with
  | zero =>
      intro x hx
      dsimp only [divTwoFuelW24] at hx ⊢
      unfold oddPartW24
      have hne : x ≠ 0 := by omega
      have hno : ¬ x % 2 = 0 := by omega
      simp [hne, hno]
  | succ fuel ih =>
      intro x hx
      dsimp only [divTwoFuelW24] at hx ⊢
      by_cases hev : x % 2 = 0
      · simp only [hev, ↓reduceIte] at hx ⊢
        have hne : x ≠ 0 := by
          intro h0; subst h0
          have hz : ∀ f : ℕ, divTwoFuelW24 f 0 = 0 := fun f => by
            induction f with
            | zero => rfl
            | succ f ihf => simp [divTwoFuelW24, ihf]
          rw [Nat.zero_div, hz] at hx; omega
        conv_rhs => unfold oddPartW24
        simp only [hne, hev, ↓reduceDIte, ↓reduceIte]
        exact ih (x / 2) hx
      · simp only [hev, ↓reduceIte] at hx ⊢
        have hne : x ≠ 0 := by omega
        conv_rhs => unfold oddPartW24
        simp only [hne, hev, ↓reduceDIte, ↓reduceIte]

private lemma dropsBelowAuxW24_sound (n : ℕ) : ∀ steps cur : ℕ,
    dropsBelowAuxW24 n steps cur = true → ∃ k ≤ steps, syrStepW24^[k] cur < n := by
  intro steps; induction steps with
  | zero =>
      intro cur h
      simp only [dropsBelowAuxW24, decide_eq_true_eq] at h
      exact ⟨0, le_rfl, h⟩
  | succ steps ih =>
      intro cur h
      dsimp only [dropsBelowAuxW24] at h
      by_cases hlt : cur < n
      · exact ⟨0, Nat.zero_le _, hlt⟩
      · simp only [hlt, ↓reduceIte] at h
        by_cases hodd : (divTwoFuelW24 16 (3 * cur + 1) % 2 == 1) = true
        · simp only [hodd, ↓reduceIte] at h
          have hodd' : divTwoFuelW24 16 (3 * cur + 1) % 2 = 1 := by simpa using hodd
          have heq : divTwoFuelW24 16 (3 * cur + 1) = syrStepW24 cur :=
            divTwoFuelW24_eq_oddPartW24 16 (3 * cur + 1) hodd'
          obtain ⟨k, hk, hlt'⟩ := ih (divTwoFuelW24 16 (3 * cur + 1)) h
          rw [heq] at hlt'
          exact ⟨k + 1, by omega, by simpa [Function.iterate_succ_apply] using hlt'⟩
        · simp only [hodd] at h; contradiction

private lemma checkOddRangeDropW24_sound {start count maxSteps : ℕ}
    (hcert : checkOddRangeDropW24 start count maxSteps = true) :
    ∀ k < count, ∃ t ≤ maxSteps, syrStepW24^[t] (2 * (start + k) + 3) < 2 * (start + k) + 3 := by
  intro k hk
  unfold checkOddRangeDropW24 at hcert
  rw [List.all_eq_true] at hcert
  have hmem : k ∈ List.range count := List.mem_range.mpr hk
  exact dropsBelowAuxW24_sound _ maxSteps _ (hcert k hmem)

/-- **EXACT SYRACUSE ORBIT EMBEDDING FOR ANY `m`-CIRCUIT**:
Every `W24GeneralMCircuitPos m` embeds faithfully into `syrStepW24` with strictly increasing ascent states,
so the minimum block valley `y_min := min_j valleyW24 c j` satisfies `∀ k : ℕ, y_min ≤ syrStepW24^[k] y_min`
AND (for nontrivial circuits) `3 ≤ y_min`! -/
private lemma mcircuit_ymin_syracuse_invariant_w24 {m : ℕ} (c : W24GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW24 c) :
    ∃ j_min : Fin m, 3 ≤ valleyW24 c j_min ∧ valleyW24 c j_min % 2 = 1 ∧
      (∀ j : Fin m, valleyW24 c j_min ≤ valleyW24 c j) ∧
      (∀ k : ℕ, valleyW24 c j_min ≤ syrStepW24^[k] (valleyW24 c j_min)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hw_pos : ∀ j : Fin m, 1 ≤ c.w j := fun j => by have := c.hw_odd j; omega
  -- Define intermediate odd states `orbitState j t := 3^t * 2^(c.a j - t) * c.w j - 1` for `t < c.a j`!
  let orbitState : Fin m → ℕ → ℕ := fun j t => 3 ^ t * 2 ^ (c.a j - t) * c.w j - 1
  have horb0 : ∀ j : Fin m, orbitState j 0 = valleyW24 c j := fun j => by
    dsimp only [orbitState, valleyW24]; rw [pow_zero, one_mul, Nat.sub_zero]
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
  have horb_ge_y : ∀ (j : Fin m) {t : ℕ}, t < c.a j → valleyW24 c j ≤ orbitState j t := by
    intro j t ht
    have hle : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by decide) t
    have hprod : 2 ^ c.a j * c.w j ≤ 3 ^ t * 2 ^ (c.a j - t) * c.w j := by
      rw [show 2 ^ c.a j = 2 ^ t * 2 ^ (c.a j - t) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      exact Nat.mul_le_mul_right (c.w j) (Nat.mul_le_mul_right _ hle)
    dsimp only [orbitState, valleyW24]; omega
  have horb_step_inner : ∀ (j : Fin m) {t : ℕ}, t + 1 < c.a j →
      syrStepW24 (orbitState j t) = orbitState j (t + 1) := by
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
    unfold syrStepW24; rw [heq3]; exact oddPartW24_mul_two_pow 1 hodd'
  have horb_step_end : ∀ (j : Fin m),
      syrStepW24 (orbitState j (c.a j - 1)) = valleyW24 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ := by
    intro j
    have haj := c.ha_pos j
    have hsub1 : c.a j - (c.a j - 1) = 1 := by omega
    have h3a : 3 ^ c.a j = 3 * 3 ^ (c.a j - 1) := by rw [← pow_succ', Nat.sub_add_cancel haj]
    have h3w : 3 * (3 ^ (c.a j - 1) * 2 ^ (c.a j - (c.a j - 1)) * c.w j) = 2 * (3 ^ c.a j * c.w j) := by
      rw [hsub1, pow_one, h3a]; ring
    obtain ⟨hge2, _⟩ := horb_even_pos j (by omega : c.a j - 1 < c.a j)
    have hst := c.hstep j
    have heq3 : 3 * orbitState j (c.a j - 1) + 1 =
        2 ^ (c.d j + 1) * valleyW24 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ := by
      dsimp only [orbitState, valleyW24]
      have h3w_pos : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) (hw_pos j)
      rw [pow_succ', show 2 * 2 ^ c.d j * (2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1) =
          2 * (2 ^ c.d j * (2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1)) by ring, ← hst]
      omega
    unfold syrStepW24; rw [heq3]
    exact oddPartW24_mul_two_pow (c.d j + 1) (valleyW24_odd c _)
  -- Pick minimum `j_min` of `valleyW24 c`: prove `3 ≤ valleyW24 c j_min` AND orbit invariance!
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ (valleyW24 c) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  have hmin_all : ∀ j : Fin m, valleyW24 c j_min ≤ valleyW24 c j := fun j => hj_min j (Finset.mem_univ j)
  have hge3 : 3 ≤ valleyW24 c j_min := by
    have hodd := valleyW24_odd c j_min
    by_contra hlt; push Not at hlt
    have hy1 : valleyW24 c j_min = 1 := by omega
    have hstep1 : ∀ j : Fin m, valleyW24 c j = 1 → valleyW24 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ = 1 := by
      intro j hj1
      have h2w : 2 ^ c.a j * c.w j = 2 := by
        unfold valleyW24 at hj1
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
      have hyn := valleyW24_odd c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩
      unfold valleyW24 at hyn ⊢
      have hyn1 : 1 ≤ 2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1 := by omega
      have hst' : 2 ^ c.d j * (2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1) = 2 := by
        simpa using hst.symm
      nlinarith only [hst', hd1, hyn1]
    have hall1 : ∀ k : ℕ, valleyW24 c ⟨(j_min.1 + k) % m, Nat.mod_lt _ hm0⟩ = 1 := fun k => by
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
    unfold valleyW24 at hreach
    have hpos : 1 ≤ 2 ^ c.a j_nt * c.w j_nt := Nat.mul_pos (by positivity) (hw_pos j_nt)
    omega
  have horb_mem : ∀ k : ℕ, ∃ (j : Fin m) (t : ℕ), t < c.a j ∧ syrStepW24^[k] (valleyW24 c j_min) = orbitState j t := by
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
  refine ⟨j_min, hge3, valleyW24_odd c j_min, hmin_all, fun k => ?_⟩
  obtain ⟨j, t, ht, heqk⟩ := horb_mem k
  rw [heqk]
  exact le_trans (hmin_all j) (horb_ge_y j ht)

/-- **UNIVERSAL PURE-`ℕ` `Y`-FLOOR PRODUCT IDENTITY (`∀ Y ≥ 1, ∀ a ≥ 1`)**:
`Y ^ (a - 1) * (Y * 3 ^ a + (3 ^ a - 2 ^ a)) ≤ (3 * Y + 1) ^ a`! -/
private lemma Y_pow_three_sub_two_le_w24 (Y : ℕ) : ∀ a : ℕ, 1 ≤ a →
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
private lemma mcircuit_Y_floor_product_bound_w24 {m Y : ℕ} (c : W24GeneralMCircuitPos m)
    (hY : ∀ j : Fin m, Y ≤ valleyW24 c j) :
    Y ^ (∑ j : Fin m, c.a j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j)) ≤
      (3 * Y + 1) ^ (∑ j : Fin m, c.a j) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hblk : ∀ j : Fin m,
      Y ^ (c.a j) * (valleyW24 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j)) ≤
        (3 * Y + 1) ^ (c.a j) * valleyW24 c j := by
    intro j
    have heq := valleyW24_eq c j
    dsimp only at heq
    have hYj := hY j
    have h1 : Y * (valleyW24 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j)) ≤
        valleyW24 c j * (Y * 3 ^ (c.a j) + (3 ^ (c.a j) - 2 ^ (c.a j))) := by
      rw [heq]; nlinarith
    have h2 := Y_pow_three_sub_two_le_w24 Y (c.a j) (c.ha_pos j)
    have hYa : Y ^ (c.a j) = Y ^ (c.a j - 1) * Y := by
      rw [← pow_succ, Nat.sub_add_cancel (c.ha_pos j)]
    calc Y ^ (c.a j) * (valleyW24 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j))
        = Y ^ (c.a j - 1) * (Y * (valleyW24 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j))) := by
          rw [hYa, mul_assoc]
      _ ≤ Y ^ (c.a j - 1) * (valleyW24 c j * (Y * 3 ^ (c.a j) + (3 ^ (c.a j) - 2 ^ (c.a j)))) :=
          Nat.mul_le_mul_left _ h1
      _ = (Y ^ (c.a j - 1) * (Y * 3 ^ (c.a j) + (3 ^ (c.a j) - 2 ^ (c.a j)))) * valleyW24 c j := by ring
      _ ≤ (3 * Y + 1) ^ (c.a j) * valleyW24 c j := Nat.mul_le_mul_right _ h2
  have hprod := Finset.prod_le_prod (s := Finset.univ) (fun j _ => hblk j)
  have hpy_eq : ∏ j : Fin m, valleyW24 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ = ∏ j : Fin m, valleyW24 c j :=
    Fintype.prod_bijective (fun j : Fin m => ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩)
      (rotate_bijective_w24 hm0 1) _ _ (fun _ => rfl)
  have hpy_pos : 0 < ∏ j : Fin m, valleyW24 c j :=
    Finset.prod_pos (fun j _ => by have := valleyW24_odd c j; omega)
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
  rw [hpy_eq] at hprod
  have hrew : (∏ j : Fin m, valleyW24 c j) * (Y ^ (∑ j : Fin m, c.a j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j))) ≤
      (∏ j : Fin m, valleyW24 c j) * (3 * Y + 1) ^ (∑ j : Fin m, c.a j) := by
    calc (∏ j : Fin m, valleyW24 c j) * (Y ^ (∑ j : Fin m, c.a j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j)))
        = Y ^ (∑ j : Fin m, c.a j) * ((∏ j : Fin m, valleyW24 c j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j))) := by ring
      _ ≤ (3 * Y + 1) ^ (∑ j : Fin m, c.a j) * ∏ j : Fin m, valleyW24 c j := hprod
      _ = (∏ j : Fin m, valleyW24 c j) * (3 * Y + 1) ^ (∑ j : Fin m, c.a j) := by ring
  exact Nat.le_of_mul_le_mul_left hrew hpy_pos

/-- Kernel-computable `r`-range kill verifier: checks `∀ 1 ≤ r < R0`, `2 ^ (s(r) - 1) < 3 ^ r` AND
`(3 * Y + 1) ^ r < Y ^ r * 2 ^ s(r)`, forcing `R0 ≤ K / g`! -/
def checkRRangeKillW24 (Y R0 : ℕ) : Bool :=
  (List.range R0).all (fun r =>
    r == 0 ||
    let s := 15849625 * r / 10000000 + 1
    decide (2 ^ (s - 1) < 3 ^ r ∧ (3 * Y + 1) ^ r < Y ^ r * 2 ^ s))

private lemma r_ge_of_Y_floor_and_cert_w24 {m Y R0 g : ℕ} (c : W24GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW24 c)
    (hY : ∀ j : Fin m, Y ≤ valleyW24 c j)
    (hcert : checkRRangeKillW24 Y R0 = true)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    R0 ≤ (∑ j : Fin m, c.a j) / g := by
  set K := ∑ j : Fin m, c.a j
  set S := ∑ j : Fin m, (c.a j + c.d j)
  set r := K / g
  set s := S / g
  have hK_eq : g * r = K := Nat.mul_div_cancel' hgK
  have hS_eq : g * s = S := Nat.mul_div_cancel' hgS
  obtain ⟨h3lt, _⟩ := w24_nontrivial_r_ge_five_and_bernoulli c hnt
  have hYprod := mcircuit_Y_floor_product_bound_w24 c hY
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
  unfold checkRRangeKillW24 at hcert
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
private lemma odd_drop_cert_0_15_w24 : checkOddRangeDropW24 0 15 45 = true := by decide
private lemma odd_drop_cert_15_57_w24 : checkOddRangeDropW24 15 57 45 = true := by decide
private lemma odd_drop_cert_72_120_w24 : checkOddRangeDropW24 72 120 55 = true := by decide
private lemma odd_drop_cert_192_100_w24 : checkOddRangeDropW24 192 100 55 = true := by decide
private lemma odd_drop_cert_292_100_w24 : checkOddRangeDropW24 292 100 55 = true := by decide
private lemma odd_drop_cert_392_100_w24 : checkOddRangeDropW24 392 100 55 = true := by decide
private lemma odd_drop_cert_492_103_w24 : checkOddRangeDropW24 492 103 55 = true := by decide

private lemma r_kill_cert_17_w24 : checkRRangeKillW24 33 17 = true := by decide
private lemma r_kill_cert_29_w24 : checkRRangeKillW24 147 29 = true := by decide
private lemma r_kill_cert_41_w24 : checkRRangeKillW24 387 41 = true := by decide
private lemma r_kill_cert_94_w24 : checkRRangeKillW24 1193 94 = true := by decide


/-- Internal universal `r ≥ 94` (`3^{94} = 7.07 × 10^{44}`) lower bound for every nontrivial `m`-circuit. -/
private lemma mcircuit_r_ge_94_w24 {m g : ℕ} (c : W24GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW24 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    94 ≤ (∑ j : Fin m, c.a j) / g := by
  obtain ⟨j_min, hge3, hodd, hmin, hinv⟩ := mcircuit_ymin_syracuse_invariant_w24 c hnt
  have hno_drop : ∀ start count maxSteps : ℕ, checkOddRangeDropW24 start count maxSteps = true →
      2 * start + 3 ≤ valleyW24 c j_min → 2 * (start + count) + 3 ≤ valleyW24 c j_min := by
    intro start count maxSteps hcert hlo
    by_contra hlt; push Not at hlt
    set k := (valleyW24 c j_min - (2 * start + 3)) / 2
    have hk_lt : k < count := by omega
    have hy_eq : valleyW24 c j_min = 2 * (start + k) + 3 := by omega
    obtain ⟨t, _, ht_lt⟩ := checkOddRangeDropW24_sound hcert k hk_lt
    rw [← hy_eq] at ht_lt
    exact Nat.not_lt_of_ge (hinv t) ht_lt
  have h33_min : 33 ≤ valleyW24 c j_min := hno_drop 0 15 45 odd_drop_cert_0_15_w24 hge3
  have h147_min : 147 ≤ valleyW24 c j_min := hno_drop 15 57 45 odd_drop_cert_15_57_w24 h33_min
  have h387_min : 387 ≤ valleyW24 c j_min := hno_drop 72 120 55 odd_drop_cert_72_120_w24 h147_min
  have h587_min : 587 ≤ valleyW24 c j_min := hno_drop 192 100 55 odd_drop_cert_192_100_w24 h387_min
  have h787_min : 787 ≤ valleyW24 c j_min := hno_drop 292 100 55 odd_drop_cert_292_100_w24 h587_min
  have h987_min : 987 ≤ valleyW24 c j_min := hno_drop 392 100 55 odd_drop_cert_392_100_w24 h787_min
  have h1193_min : 1193 ≤ valleyW24 c j_min := hno_drop 492 103 55 odd_drop_cert_492_103_w24 h987_min
  have h1193 : ∀ j : Fin m, 1193 ≤ valleyW24 c j := fun j => le_trans h1193_min (hmin j)
  exact r_ge_of_Y_floor_and_cert_w24 c hnt h1193 r_kill_cert_94_w24 hgS hgK

end InternalRNinetyFourLadder


/-! ### §1. 16-Digit `3^{10781274} < 2^{17087915}` CF Cascade & `E = 4 / E = 5` Exact-Polynomial Super-Resonances -/

section SixteenDigitLogCascadeAndEFourFiveSuperResonances

/-- **THEOREM 1 (2-LEVEL CONTINUED-FRACTION CASCADE: `3 ^ 10781274 < 2 ^ 17087915`, `err = +1.633 × 10^{-15}`!!)**:
Pure-`ℝ` 2-level binary-squaring certificate (ZERO exponents `> 56` expanded, ZERO warnings!):
- Level 1 (`u_0 = 3^{53} / 2^{84}` at `10^{16}` fixed-point precision):
  * `u_1 := 3^{190537} / 2^{301994} = u_0^{3595} · 3^2 / 2^{14} ≤ 9999999354927562 / 10^{16}`,
  * `v_1 := 3^{111202} / 2^{176251} = u_0^{2098} · 3^8 / 2^{19} ≤ 10000036002198031 / 10^{16}`;
- Level 2 (`56 · 190537 + 111202 = 10781274`, `56 · 301994 + 176251 = 17087915`):
  * `u_1^{56} · v_1 ≤ (9999963876007578 / 10^{16}) · (10000036002198031 / 10^{16}) < 1` (`margin = 1.219 × 10^{-8}`)!
Hence **`(3 : ℝ) ^ 10781274 < (2 : ℝ) ^ 17087915`** AND **`Real.log 3 / Real.log 2 < (17087915 : ℝ) / 10781274`**! -/
theorem universal_sixteen_digit_log2_three_cascade :
    (3 : ℝ) ^ 10781274 < (2 : ℝ) ^ 17087915 ∧
    Real.log 3 / Real.log 2 < (17087915 : ℝ) / 10781274 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsq : ∀ {a c : ℝ}, 0 ≤ a → a ≤ c → a ^ 2 ≤ c ^ 2 := fun ha hac => pow_le_pow_left₀ ha hac 2
  -- LEVEL 1: `u0 = 3^53 / 2^84` at `10^16` precision (12 binary squarings!)
  set u0 : ℝ := (3 : ℝ) ^ 53 / (2 : ℝ) ^ 84
  have hu0_nn : 0 ≤ u0 := by positivity
  have h1 : u0 ≤ (10020903140410862 : ℝ) / 10 ^ 16 := by
    dsimp only [u0]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num
  have h2 : u0 ^ 2 ≤ (10041849974949628 : ℝ) / 10 ^ 16 :=
    le_trans (hsq hu0_nn h1) (by norm_num)
  have h4 : u0 ^ 4 ≤ (10083875091939585 : ℝ) / 10 ^ 16 := by
    rw [show u0 ^ 4 = (u0 ^ 2) ^ 2 by ring]; exact le_trans (hsq (by positivity) h2) (by norm_num)
  have h8 : u0 ^ 8 ≤ (10168453686983958 : ℝ) / 10 ^ 16 := by
    rw [show u0 ^ 8 = (u0 ^ 4) ^ 2 by ring]; exact le_trans (hsq (by positivity) h4) (by norm_num)
  have h16 : u0 ^ 16 ≤ (10339745038433765 : ℝ) / 10 ^ 16 := by
    rw [show u0 ^ 16 = (u0 ^ 8) ^ 2 by ring]; exact le_trans (hsq (by positivity) h8) (by norm_num)
  have h32 : u0 ^ 32 ≤ (10691032745981567 : ℝ) / 10 ^ 16 := by
    rw [show u0 ^ 32 = (u0 ^ 16) ^ 2 by ring]; exact le_trans (hsq (by positivity) h16) (by norm_num)
  have h64 : u0 ^ 64 ≤ (11429818117565017 : ℝ) / 10 ^ 16 := by
    rw [show u0 ^ 64 = (u0 ^ 32) ^ 2 by ring]; exact le_trans (hsq (by positivity) h32) (by norm_num)
  have h128 : u0 ^ 128 ≤ (13064074220061751 : ℝ) / 10 ^ 16 := by
    rw [show u0 ^ 128 = (u0 ^ 64) ^ 2 by ring]; exact le_trans (hsq (by positivity) h64) (by norm_num)
  have h256 : u0 ^ 256 ≤ (17067003522728205 : ℝ) / 10 ^ 16 := by
    rw [show (256 : ℕ) = 128 * 2 by rfl, pow_mul]; exact le_trans (hsq (by positivity) h128) (by norm_num)
  have h512 : u0 ^ 512 ≤ (29128260924481696 : ℝ) / 10 ^ 16 := by
    rw [show (512 : ℕ) = 256 * 2 by rfl, pow_mul]; exact le_trans (hsq (by positivity) h256) (by norm_num)
  have h1024 : u0 ^ 1024 ≤ (84845558448468727 : ℝ) / 10 ^ 16 := by
    rw [show (1024 : ℕ) = 512 * 2 by rfl, pow_mul]; exact le_trans (hsq (by positivity) h512) (by norm_num)
  have h2048 : u0 ^ 2048 ≤ (719876878843252298 : ℝ) / 10 ^ 16 := by
    rw [show (2048 : ℕ) = 1024 * 2 by rfl, pow_mul]; exact le_trans (hsq (by positivity) h1024) (by norm_num)
  -- Product chain for `u1 := 3^190537 / 2^301994 = u0^3595 * (3^2 / 2^14)` (`3595 = 2048+1024+512+8+2+1`)
  have hu1_p1 : u0 ^ 2048 * u0 ^ 1024 ≤ (6107835579959640322 : ℝ) / 10 ^ 16 :=
    le_trans (mul_le_mul h2048 h1024 (by positivity) (by positivity)) (by norm_num)
  have hu1_p2 : (u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512 ≤ (17791062845689738866 : ℝ) / 10 ^ 16 :=
    le_trans (mul_le_mul hu1_p1 h512 (by positivity) (by positivity)) (by norm_num)
  have hu1_p3 : ((u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512) * u0 ^ 8 ≤ (18090759858861713300 : ℝ) / 10 ^ 16 :=
    le_trans (mul_le_mul hu1_p2 h8 (by positivity) (by positivity)) (by norm_num)
  have hu1_p4 : (((u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512) * u0 ^ 8) * u0 ^ 2 ≤ (18166469643553023148 : ℝ) / 10 ^ 16 :=
    le_trans (mul_le_mul hu1_p3 h2 (by positivity) (by positivity)) (by norm_num)
  have hu1_p5 : ((((u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512) * u0 ^ 8) * u0 ^ 2) * u0 ≤ (18204443270125908248 : ℝ) / 10 ^ 16 :=
    le_trans (mul_le_mul hu1_p4 h1 (by positivity) (by positivity)) (by norm_num)
  have h3595_rew : u0 ^ 3595 = ((((u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512) * u0 ^ 8) * u0 ^ 2) * u0 := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_succ]
  set u1 : ℝ := (3 : ℝ) ^ 190537 / (2 : ℝ) ^ 301994
  have hu1_eq : u1 = u0 ^ 3595 * ((3 : ℝ) ^ 2 / (2 : ℝ) ^ 14) := by
    dsimp only [u1, u0]
    rw [div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, ← pow_add, ← pow_add]
  have hu1_ub : u1 ≤ (9999999354927562 : ℝ) / 10 ^ 16 := by
    rw [hu1_eq, h3595_rew]
    exact le_trans (mul_le_mul_of_nonneg_right hu1_p5 (by norm_num)) (by norm_num)
  -- Product chain for `v1 := 3^111202 / 2^176251 = u0^2098 * (3^8 / 2^19)` (`2098 = 2048+32+16+2`)
  have hv1_p1 : u0 ^ 2048 * u0 ^ 32 ≤ (769622728478821543 : ℝ) / 10 ^ 16 :=
    le_trans (mul_le_mul h2048 h32 (by positivity) (by positivity)) (by norm_num)
  have hv1_p2 : (u0 ^ 2048 * u0 ^ 32) * u0 ^ 16 ≤ (795770278825475175 : ℝ) / 10 ^ 16 :=
    le_trans (mul_le_mul hv1_p1 h16 (by positivity) (by positivity)) (by norm_num)
  have hv1_p3 : ((u0 ^ 2048 * u0 ^ 32) * u0 ^ 16) * u0 ^ 2 ≤ (799100575448925638 : ℝ) / 10 ^ 16 :=
    le_trans (mul_le_mul hv1_p2 h2 (by positivity) (by positivity)) (by norm_num)
  have h2098_rew : u0 ^ 2098 = ((u0 ^ 2048 * u0 ^ 32) * u0 ^ 16) * u0 ^ 2 := by
    rw [← pow_add, ← pow_add, ← pow_add]
  set v1 : ℝ := (3 : ℝ) ^ 111202 / (2 : ℝ) ^ 176251
  have hv1_eq : v1 = u0 ^ 2098 * ((3 : ℝ) ^ 8 / (2 : ℝ) ^ 19) := by
    dsimp only [v1, u0]
    rw [div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, ← pow_add, ← pow_add]
  have hv1_ub : v1 ≤ (10000036002198031 : ℝ) / 10 ^ 16 := by
    rw [hv1_eq, h2098_rew]
    exact le_trans (mul_le_mul_of_nonneg_right hv1_p3 (by norm_num)) (by norm_num)
  -- LEVEL 2: `u1^56 * v1 < 1` (`56 = 32 + 16 + 8`)!
  have hu1_nn : 0 ≤ u1 := by positivity
  have hq2 : u1 ^ 2 ≤ (9999998709855166 : ℝ) / 10 ^ 16 :=
    le_trans (hsq hu1_nn hu1_ub) (by norm_num)
  have hq4 : u1 ^ 4 ≤ (9999997419710499 : ℝ) / 10 ^ 16 := by
    rw [show u1 ^ 4 = (u1 ^ 2) ^ 2 by rw [← pow_mul]]
    exact le_trans (hsq (pow_nonneg hu1_nn 2) hq2) (by norm_num)
  have hq8 : u1 ^ 8 ≤ (9999994839421664 : ℝ) / 10 ^ 16 := by
    rw [show u1 ^ 8 = (u1 ^ 4) ^ 2 by rw [← pow_mul]]
    exact le_trans (hsq (pow_nonneg hu1_nn 4) hq4) (by norm_num)
  have hq16 : u1 ^ 16 ≤ (9999989678845992 : ℝ) / 10 ^ 16 := by
    rw [show u1 ^ 16 = (u1 ^ 8) ^ 2 by rw [← pow_mul]]
    exact le_trans (hsq (pow_nonneg hu1_nn 8) hq8) (by norm_num)
  have hq32 : u1 ^ 32 ≤ (9999979357702637 : ℝ) / 10 ^ 16 := by
    rw [show u1 ^ 32 = (u1 ^ 16) ^ 2 by rw [← pow_mul]]
    exact le_trans (hsq (pow_nonneg hu1_nn 16) hq16) (by norm_num)
  have hq48 : u1 ^ 32 * u1 ^ 16 ≤ (9999969036569935 : ℝ) / 10 ^ 16 :=
    le_trans (mul_le_mul hq32 hq16 (by positivity) (by positivity)) (by norm_num)
  have hq56 : (u1 ^ 32 * u1 ^ 16) * u1 ^ 8 ≤ (9999963876007578 : ℝ) / 10 ^ 16 :=
    le_trans (mul_le_mul hq48 hq8 (by positivity) (by positivity)) (by norm_num)
  have h56_rew : u1 ^ 56 = (u1 ^ 32 * u1 ^ 16) * u1 ^ 8 := by rw [← pow_add, ← pow_add]
  have hprod_lt1 : u1 ^ 56 * v1 < 1 := by
    rw [h56_rew]
    calc ((u1 ^ 32 * u1 ^ 16) * u1 ^ 8) * v1
        ≤ ((9999963876007578 : ℝ) / 10 ^ 16) * ((10000036002198031 : ℝ) / 10 ^ 16) :=
          mul_le_mul hq56 hv1_ub (by positivity) (by positivity)
      _ < 1 := by norm_num
  have hfinal_eq : (3 : ℝ) ^ 10781274 / (2 : ℝ) ^ 17087915 = u1 ^ 56 * v1 := by
    dsimp only [u1, v1]
    rw [div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, ← pow_add, ← pow_add]
  have hpow : (3 : ℝ) ^ 10781274 < (2 : ℝ) ^ 17087915 := by
    rw [← hfinal_eq] at hprod_lt1
    exact (div_lt_one (by positivity)).mp hprod_lt1
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  refine ⟨hpow, ?_⟩
  rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
  push_cast at hlog; linarith

/-- **SINGLE-BRANCH (`r ≥ 94`, `10^{-18}` slack!)** propagated-bonus kill helper (`ZERO` 2-branch split!). -/
private lemma single_branch_r94_propagated_bonus_kill_w24
    {m g p q Rmax : ℕ} {W Wlo Whi E_bon Elo δ xhi : ℝ}
    (c : W24GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW24 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq : 1 ≤ q) (hδ_nn : 0 ≤ δ) (hWlo_pos : 0 < Wlo) (hW_lo : Wlo ≤ W) (hW_hi : W ≤ Whi)
    (hElo_nn : 0 ≤ Elo) (hE_lo : Elo ≤ E_bon)
    (hx_hi : Real.log 3 / Real.log 2 < xhi)
    (hK_lt : ((∑ j : Fin m, c.a j : ℕ) : ℝ) <
      W * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ (∑ j : Fin m, c.a j) /
        (2 : ℝ) ^ (∑ j : Fin m, (c.a j + c.d j)))) / Real.log 2) - δ * E_bon)
    (hm_tiny : (m : ℝ) * 10 ^ 18 ≤ (3 : ℝ) ^ 94)
    (ha : (((m : ℝ) / (g : ℝ) + (1 : ℝ) / 10 ^ 18) ^ q) * (2 : ℝ) ^ p < 1)
    (hb : (xhi * Whi - (g : ℝ)) * (Rmax : ℝ) ≤ Wlo * ((p : ℝ) / (q : ℝ)) + δ * Elo) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set K := ∑ j : Fin m, c.a j
  set r := K / g
  have hr94 : 94 ≤ r := mcircuit_r_ge_94_w24 c hnt hgS hgK
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hxW_lt : (Real.log 3 / Real.log 2) * W ≤ xhi * Whi :=
    mul_le_mul (le_of_lt hx_hi) hW_hi (le_of_lt hW_pos) (by linarith [log3_div_log2_ultra_sharp_bounds_w24.1])
  have hδE_le : δ * Elo ≤ δ * E_bon := mul_le_mul_of_nonneg_left hE_lo hδ_nn
  have hδElo_nn : 0 ≤ δ * Elo := mul_nonneg hδ_nn hElo_nn
  by_contra hlt; push Not at hlt
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hpow94 : (3 : ℝ) ^ 94 ≤ (3 : ℝ) ^ r := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr94
  have hm_3r : (m : ℝ) / (3 : ℝ) ^ r ≤ (1 : ℝ) / 10 ^ 18 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (m : ℝ) * 10 ^ 18 ≤ (3 : ℝ) ^ r := le_trans hm_tiny hpow94
    linarith
  have hα_le : (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r ≤ (m : ℝ) / (g : ℝ) + (1 : ℝ) / 10 ^ 18 := by linarith
  have hα_nn : (0 : ℝ) ≤ (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r := by positivity
  have hfp : (((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ q) * (2 : ℝ) ^ p < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα_nn hα_le q) (by positivity)) ha
  have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w24 c hnt hgS hgK hq hW_pos hK_lt hfp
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
def sigWeightNumDegAuxW24 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (eMax p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigWeightNumDegAuxW24 hm σ r eMax p q k +
      p ^ (sigPrefixCountW24 hm σ r k) * q ^ (eMax - sigPrefixCountW24 hm σ r k)

def sigWeightNumDegW24 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (eMax p q : ℕ) : ℕ :=
  sigWeightNumDegAuxW24 hm σ r eMax p q m

private lemma sigWeightNumDegAuxW24_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {eMax p q : ℕ} (hq : 1 ≤ q) (hdeg : ∀ k < m, sigPrefixCountW24 hm σ r k ≤ eMax) :
    ∀ n : ℕ, n ≤ m →
    (sigWeightNumDegAuxW24 hm σ r eMax p q n : ℝ) =
      (q : ℝ) ^ eMax * ∑ k ∈ Finset.range n, ((p : ℝ) / (q : ℝ)) ^ (sigPrefixCountW24 hm σ r k) := by
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  intro n; induction n with
  | zero => intro _; simp [sigWeightNumDegAuxW24]
  | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [sigWeightNumDegAuxW24, Nat.cast_add, ih', Finset.sum_range_succ, mul_add]
      congr 1
      have he_le : sigPrefixCountW24 hm σ r n ≤ eMax := hdeg n (by omega)
      have hqm : (q : ℝ) ^ eMax = (q : ℝ) ^ (sigPrefixCountW24 hm σ r n) * (q : ℝ) ^ (eMax - sigPrefixCountW24 hm σ r n) := by
        rw [← pow_add, Nat.add_sub_cancel' he_le]
      push_cast; rw [div_pow, hqm]; field_simp

private lemma sig_dom_from_deg_nat_w24 {m eMax : ℕ} (hm : 0 < m) (σ : Fin m → Bool)
    (hdeg : ∀ r : Fin m, ∀ k : Fin m, sigPrefixCountW24 hm σ r k.1 ≤ eMax)
    (hdom : ∀ r : Fin m, r ≠ ⟨0, hm⟩ →
      sigWeightNumDegW24 hm σ r eMax 485 306 * 53 ^ eMax ≤
        sigWeightNumDegW24 hm σ ⟨0, hm⟩ eMax 84 53 * 306 ^ eMax) :
    ∀ r : Fin m, sigWeightW24 (Real.log 3 / Real.log 2) hm σ r ≤
      sigWeightW24 (Real.log 3 / Real.log 2) hm σ ⟨0, hm⟩ := by
  intro r
  set x := Real.log 3 / Real.log 2
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w24.1
  have hx_hi := log3_div_log2_ultra_sharp_bounds_w24.2.2.2
  by_cases hr0 : r = ⟨0, hm⟩
  · rw [hr0]
  · have hnat_r : (sigWeightNumDegW24 hm σ r eMax 485 306 : ℝ) * (53 : ℝ) ^ eMax ≤
        (sigWeightNumDegW24 hm σ ⟨0, hm⟩ eMax 84 53 : ℝ) * (306 : ℝ) ^ eMax := by
      exact_mod_cast hdom r hr0
    unfold sigWeightNumDegW24 at hnat_r
    rw [sigWeightNumDegAuxW24_cast hm σ r (by decide : 1 ≤ 306) (fun k hk => hdeg r ⟨k, hk⟩) m le_rfl,
        sigWeightNumDegAuxW24_cast hm σ ⟨0, hm⟩ (by decide : 1 ≤ 53) (fun k hk => hdeg ⟨0, hm⟩ ⟨k, hk⟩) m le_rfl] at hnat_r
    push_cast at hnat_r
    change ((306 : ℝ) ^ eMax * sigWeightW24 (485 / 306 : ℝ) hm σ r) * (53 : ℝ) ^ eMax ≤
      ((53 : ℝ) ^ eMax * sigWeightW24 (84 / 53 : ℝ) hm σ ⟨0, hm⟩) * (306 : ℝ) ^ eMax at hnat_r
    have hpos : (0 : ℝ) < (306 : ℝ) ^ eMax * (53 : ℝ) ^ eMax := by positivity
    have hrat : sigWeightW24 (485 / 306 : ℝ) hm σ r ≤ sigWeightW24 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := by
      have hmul : ((306 : ℝ) ^ eMax * (53 : ℝ) ^ eMax) * sigWeightW24 (485 / 306 : ℝ) hm σ r ≤
          ((306 : ℝ) ^ eMax * (53 : ℝ) ^ eMax) * sigWeightW24 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := by linarith
      exact le_of_mul_le_mul_left hmul hpos
    calc sigWeightW24 x hm σ r
        ≤ sigWeightW24 (485 / 306 : ℝ) hm σ r := sigWeightW24_mono (by linarith) (le_of_lt hx_hi) hm σ r
      _ ≤ sigWeightW24 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := hrat
      _ ≤ sigWeightW24 x hm σ ⟨0, hm⟩ := sigWeightW24_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩


/-- Single-branch (`r ≥ 94`, `x_hi = 17087915 / 10781274`) cyclic-signature propagated-bonus kill wrapper! -/
private lemma sig_r94_propagated_kill_deg_w24 {m eMax g p q Rmax : ℕ} {δ : ℝ}
    (hm : 0 < m) (σ : Fin m → Bool)
    (c : W24GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW24 c)
    (hmask : HasExpandingMaskW24 σ c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq : 1 ≤ q) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW24 c → δ ≤ (c.d j : ℝ))
    (hdeg : ∀ r : Fin m, ∀ k : Fin m, sigPrefixCountW24 hm σ r k.1 ≤ eMax)
    (hdom : ∀ r : Fin m, r ≠ ⟨0, hm⟩ →
      sigWeightNumDegW24 hm σ r eMax 485 306 * 53 ^ eMax ≤
        sigWeightNumDegW24 hm σ ⟨0, hm⟩ eMax 84 53 * 306 ^ eMax)
    (hwk : δ * sigWeightW24 (24727 / 15601 : ℝ) hm σ ⟨0, hm⟩ ≤ 94 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (hm_tiny : (m : ℝ) * 10 ^ 18 ≤ (3 : ℝ) ^ 94)
    (ha : (((m : ℝ) / (g : ℝ) + (1 : ℝ) / 10 ^ 18) ^ q) * (2 : ℝ) ^ p < 1)
    (hb : ((17087915 / 10781274 : ℝ) * sigWeightW24 (17087915 / 10781274 : ℝ) hm σ ⟨0, hm⟩ - (g : ℝ)) * (Rmax : ℝ) ≤
      sigWeightW24 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ * ((p : ℝ) / (q : ℝ)) + δ * sigBonusW24 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w24.2.1
  have hx_hi5 := log3_div_log2_ultra_sharp_bounds_w24.2.2.1
  have hx_hi := universal_sixteen_digit_log2_three_cascade.2
  have hx_gt1 : 1 < x := by linarith
  have hr94 : 94 ≤ K / g := mcircuit_r_ge_94_w24 c hnt hgS hgK
  obtain ⟨_, r_opt, _, _, _, htrans⟩ := universal_cyclic_mask_propagated_drop_bonus_w24 hδ_nn σ c hnt hmask hδ
  have hdom_x := sig_dom_from_deg_nat_w24 hm σ hdeg hdom r_opt
  have hW_hi5 := sigWeightW24_mono (by linarith) (le_of_lt hx_hi5) hm σ ⟨0, hm⟩
  have hW_hi := sigWeightW24_mono (by linarith) (le_of_lt hx_hi) hm σ ⟨0, hm⟩
  have hW_lo := sigWeightW24_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩
  have hWlo_pos : 0 < sigWeightW24 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ := by
    have h1 : (m : ℝ) ≤ sigWeightW24 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ := by
      unfold sigWeightW24
      calc (m : ℝ) = ∑ _k ∈ Finset.range m, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range m, (1054 / 665 : ℝ) ^ (sigPrefixCountW24 hm σ ⟨0, hm⟩ k) :=
          Finset.sum_le_sum (fun k _ => one_le_pow₀ (by norm_num))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hK_ge_94g : 94 * (g : ℝ) ≤ (K : ℝ) := by
    have hK_eq : g * (K / g) = K := Nat.mul_div_cancel' hgK
    exact_mod_cast (calc 94 * g = g * 94 := mul_comm _ _
      _ ≤ g * (K / g) := Nat.mul_le_mul_left g hr94
      _ = K := hK_eq)
  have hδW_le : δ * sigWeightW24 x hm σ ⟨0, hm⟩ ≤ (x - 1) * (K : ℝ) := by
    calc δ * sigWeightW24 x hm σ ⟨0, hm⟩ ≤ δ * sigWeightW24 (24727 / 15601 : ℝ) hm σ ⟨0, hm⟩ :=
          mul_le_mul_of_nonneg_left hW_hi5 hδ_nn
      _ ≤ 94 * ((1054 / 665 : ℝ) - 1) * (g : ℝ) := hwk
      _ = ((1054 / 665 : ℝ) - 1) * (94 * (g : ℝ)) := by ring
      _ ≤ (x - 1) * (K : ℝ) := mul_le_mul (by linarith) hK_ge_94g (by positivity) (by linarith)
  have hK_lt := htrans (sigWeightW24 x hm σ ⟨0, hm⟩) hdom_x hδW_le
  rw [← sigBonusW24_eq_div (ne_of_gt hx_gt1) hm σ ⟨0, hm⟩] at hK_lt
  exact single_branch_r94_propagated_bonus_kill_w24 c hnt hgS hgK hq hδ_nn hWlo_pos hW_lo hW_hi
    (sigBonusW24_nonneg (by norm_num) hm σ ⟨0, hm⟩)
    (sigBonusW24_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩) hx_hi hK_lt hm_tiny ha hb

/-- Flagship `[KQ2A]` `E = 4` (`m = 33, c = (8, 0, 8, 13), g = 215`) cyclic expanding signature. -/
def sigKQ2AW24 : Fin 33 → Bool :=
  ![true, false, false, false, false, false, false, false, false, true,
    true, false, false, false, false, false, false, false, false, true,
    false, false, false, false, false, false, false, false, false, false, false, false, false]

/-- Flagship `[KR2A]` `E = 5` (`m = 25, c = (2, 5, 5, 2, 6), g = 196`) cyclic expanding signature. -/
def sigKR2AW24 : Fin 25 → Bool :=
  ![true, false, false, true, false, false, false, false, false, true,
    false, false, false, false, false, true, false, false, true, false,
    false, false, false, false, false]

private lemma sigKQ2AW24_poly (x : ℝ) :
    sigWeightW24 x (by decide) sigKQ2AW24 0 = 1 + 9 * x + x ^ 2 + 9 * x ^ 3 + 13 * x ^ 4 := by
  rw [sigWeightW24_eq_sum_pow (by decide) sigKQ2AW24 0
    ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
    (fun k => by fin_cases k <;> rfl)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

private lemma sigKQ2AW24_bonus_poly {x : ℝ} (hx : x ≠ 1) :
    sigBonusW24 x (by decide) sigKQ2AW24 0 = 32 + 23 * x + 22 * x ^ 2 + 13 * x ^ 3 := by
  rw [sigBonusW24_eq_div hx, sigKQ2AW24_poly]
  have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [div_eq_iff hxm1]; push_cast; ring

private lemma sigKR2AW24_poly (x : ℝ) :
    sigWeightW24 x (by decide) sigKR2AW24 0 = 1 + 3 * x + 6 * x ^ 2 + 6 * x ^ 3 + 3 * x ^ 4 + 6 * x ^ 5 := by
  rw [sigWeightW24_eq_sum_pow (by decide) sigKR2AW24 0
    ![0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5]
    (fun k => by fin_cases k <;> rfl)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

private lemma sigKR2AW24_bonus_poly {x : ℝ} (hx : x ≠ 1) :
    sigBonusW24 x (by decide) sigKR2AW24 0 = 24 + 21 * x + 15 * x ^ 2 + 9 * x ^ 3 + 6 * x ^ 4 := by
  rw [sigBonusW24_eq_div hx, sigKR2AW24_poly]
  have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [div_eq_iff hxm1]; push_cast; ring

private lemma sigKQ2AW24_deg_cert :
    ∀ r : Fin 33, ∀ k : Fin 33, sigPrefixCountW24 (by decide) sigKQ2AW24 r k.1 ≤ 4 := by decide

private lemma sigKQ2AW24_dom_cert :
    ∀ r : Fin 33, r ≠ ⟨0, by decide⟩ →
      sigWeightNumDegW24 (by decide) sigKQ2AW24 r 4 485 306 * 53 ^ 4 ≤
        sigWeightNumDegW24 (by decide) sigKQ2AW24 ⟨0, by decide⟩ 4 84 53 * 306 ^ 4 := by decide

private lemma sigKR2AW24_deg_cert :
    ∀ r : Fin 25, ∀ k : Fin 25, sigPrefixCountW24 (by decide) sigKR2AW24 r k.1 ≤ 5 := by decide

private lemma sigKR2AW24_dom_cert :
    ∀ r : Fin 25, r ≠ ⟨0, by decide⟩ →
      sigWeightNumDegW24 (by decide) sigKR2AW24 r 5 485 306 * 53 ^ 5 ≤
        sigWeightNumDegW24 (by decide) sigKR2AW24 ⟨0, by decide⟩ 5 84 53 * 306 ^ 5 := by decide

/-- **THEOREM 2 (`[KQ2A]` `E = 4` `5.673B` & `[KR2A]` `E = 5` `12.568B` EXACT-POLYNOMIAL SUPER-RESONANCES!)**:
ZERO Baker, ZERO Sieves, ZERO Floors!
1. **Exact Symbolic Cubic & Quartic Weight/Bonus Identities**:
   - `KQ2A E = 4`: `W(x) = 1 + 9x + x^2 + 9x^3 + 13x^4`, `E_bon(x) = 32 + 23x + 22x^2 + 13x^3`;
   - `KR2A E = 5`: `W(x) = 1 + 3x + 6x^2 + 6x^3 + 3x^4 + 6x^5`, `E_bon(x) = 24 + 21x + 15x^2 + 9x^3 + 6x^4`;
2. **`[KQ2A]` `E = 4` (`m = 33, g = 215`) Super-Resonances**:
   - `δ = 1` (unconditional): `16,011,361 ≤ K / 215` (**`K > 3,442,442,400` — `3.442B`**, beats `[KQ2A]`'s `2.66B`!);
   - `δ = 2`: `21,197,823 ≤ K / 215` (**`K > 4,557,531,730` — `4.558B`**);
   - `δ = 3`: `26,384,285 ≤ K / 215` (**`K > 5,672,621,060` — `5.673B`**, beats `[KQ2A]`'s `4.89B`!);
3. **`[KR2A]` `E = 5` (`m = 25, g = 196`) Super-Resonances**:
   - `δ = 1` (unconditional): `39,274,230 ≤ K / 196` (**`K > 7,697,748,884` — `7.698B`**, beats `[KR2A]`'s `6.22B`!);
   - `δ = 2`: `51,698,973 ≤ K / 196` (**`K > 10,132,998,512` — `10.133B`**);
   - `δ = 3`: `64,123,717 ≤ K / 196` (**`K > 12,568,248,336` — `12.568B`**, beats `[KR2A]`'s `11.09B`!)! -/
theorem universal_e_four_and_e_five_exact_polynomial_bonus_super_resonances :
    -- (1) Exact symbolic weight & bonus polynomials:
    ((∀ x : ℝ, sigWeightW24 x (by decide) sigKQ2AW24 0 = 1 + 9 * x + x ^ 2 + 9 * x ^ 3 + 13 * x ^ 4) ∧
     (∀ x : ℝ, x ≠ 1 → sigBonusW24 x (by decide) sigKQ2AW24 0 = 32 + 23 * x + 22 * x ^ 2 + 13 * x ^ 3) ∧
     (∀ x : ℝ, sigWeightW24 x (by decide) sigKR2AW24 0 = 1 + 3 * x + 6 * x ^ 2 + 6 * x ^ 3 + 3 * x ^ 4 + 6 * x ^ 5) ∧
     (∀ x : ℝ, x ≠ 1 → sigBonusW24 x (by decide) sigKR2AW24 0 = 24 + 21 * x + 15 * x ^ 2 + 9 * x ^ 3 + 6 * x ^ 4)) ∧
    -- (2) [KQ2A] E = 4 (m = 33, g = 215): delta = 1 (3.442B), delta = 2 (4.558B), delta = 3 (5.673B)!
    ((∀ c : W24GeneralMCircuitPos 33, IsNontrivialMCircuitW24 c → HasExpandingMaskW24 sigKQ2AW24 c →
        215 ∣ ∑ j : Fin 33, (c.a j + c.d j) → 215 ∣ ∑ j : Fin 33, c.a j → 16011361 ≤ (∑ j : Fin 33, c.a j) / 215) ∧
     (∀ c : W24GeneralMCircuitPos 33, IsNontrivialMCircuitW24 c → HasExpandingMaskW24 sigKQ2AW24 c →
        (∀ j : Fin 33, j ∈ expandingSetW24 c → 2 ≤ c.d j) →
        215 ∣ ∑ j : Fin 33, (c.a j + c.d j) → 215 ∣ ∑ j : Fin 33, c.a j → 21197823 ≤ (∑ j : Fin 33, c.a j) / 215) ∧
     (∀ c : W24GeneralMCircuitPos 33, IsNontrivialMCircuitW24 c → HasExpandingMaskW24 sigKQ2AW24 c →
        (∀ j : Fin 33, j ∈ expandingSetW24 c → 3 ≤ c.d j) →
        215 ∣ ∑ j : Fin 33, (c.a j + c.d j) → 215 ∣ ∑ j : Fin 33, c.a j → 26384285 ≤ (∑ j : Fin 33, c.a j) / 215)) ∧
    -- (3) [KR2A] E = 5 (m = 25, g = 196): delta = 1 (7.698B), delta = 2 (10.133B), delta = 3 (12.568B)!
    ((∀ c : W24GeneralMCircuitPos 25, IsNontrivialMCircuitW24 c → HasExpandingMaskW24 sigKR2AW24 c →
        196 ∣ ∑ j : Fin 25, (c.a j + c.d j) → 196 ∣ ∑ j : Fin 25, c.a j → 39274230 ≤ (∑ j : Fin 25, c.a j) / 196) ∧
     (∀ c : W24GeneralMCircuitPos 25, IsNontrivialMCircuitW24 c → HasExpandingMaskW24 sigKR2AW24 c →
        (∀ j : Fin 25, j ∈ expandingSetW24 c → 2 ≤ c.d j) →
        196 ∣ ∑ j : Fin 25, (c.a j + c.d j) → 196 ∣ ∑ j : Fin 25, c.a j → 51698973 ≤ (∑ j : Fin 25, c.a j) / 196) ∧
     (∀ c : W24GeneralMCircuitPos 25, IsNontrivialMCircuitW24 c → HasExpandingMaskW24 sigKR2AW24 c →
        (∀ j : Fin 25, j ∈ expandingSetW24 c → 3 ≤ c.d j) →
        196 ∣ ∑ j : Fin 25, (c.a j + c.d j) → 196 ∣ ∑ j : Fin 25, c.a j → 64123717 ≤ (∑ j : Fin 25, c.a j) / 196)) := by
  have hne_lo : (1054 / 665 : ℝ) ≠ 1 := by norm_num
  refine ⟨⟨sigKQ2AW24_poly, fun _ hx => sigKQ2AW24_bonus_poly hx,
      sigKR2AW24_poly, fun _ hx => sigKR2AW24_bonus_poly hx⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro c hnt hmask hgS hgK
    exact sig_r94_propagated_kill_deg_w24 (eMax := 4) (p := 27) (q := 10) (Rmax := 16011360) (δ := 1)
      (by decide) sigKQ2AW24 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j _ => by exact_mod_cast c.hd_pos j) sigKQ2AW24_deg_cert sigKQ2AW24_dom_cert
      (by simp only [Fin.mk_zero, sigKQ2AW24_poly]; norm_num) (by norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKQ2AW24_poly, sigKQ2AW24_bonus_poly hne_lo]; norm_num)
  · intro c hnt hmask hδ2 hgS hgK
    exact sig_r94_propagated_kill_deg_w24 (eMax := 4) (p := 27) (q := 10) (Rmax := 21197822) (δ := 2)
      (by decide) sigKQ2AW24 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j hj => by exact_mod_cast hδ2 j hj) sigKQ2AW24_deg_cert sigKQ2AW24_dom_cert
      (by simp only [Fin.mk_zero, sigKQ2AW24_poly]; norm_num) (by norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKQ2AW24_poly, sigKQ2AW24_bonus_poly hne_lo]; norm_num)
  · intro c hnt hmask hδ3 hgS hgK
    exact sig_r94_propagated_kill_deg_w24 (eMax := 4) (p := 27) (q := 10) (Rmax := 26384284) (δ := 3)
      (by decide) sigKQ2AW24 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j hj => by exact_mod_cast hδ3 j hj) sigKQ2AW24_deg_cert sigKQ2AW24_dom_cert
      (by simp only [Fin.mk_zero, sigKQ2AW24_poly]; norm_num) (by norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKQ2AW24_poly, sigKQ2AW24_bonus_poly hne_lo]; norm_num)
  · intro c hnt hmask hgS hgK
    exact sig_r94_propagated_kill_deg_w24 (eMax := 5) (p := 56) (q := 19) (Rmax := 39274229) (δ := 1)
      (by decide) sigKR2AW24 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j _ => by exact_mod_cast c.hd_pos j) sigKR2AW24_deg_cert sigKR2AW24_dom_cert
      (by simp only [Fin.mk_zero, sigKR2AW24_poly]; norm_num) (by norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKR2AW24_poly, sigKR2AW24_bonus_poly hne_lo]; norm_num)
  · intro c hnt hmask hδ2 hgS hgK
    exact sig_r94_propagated_kill_deg_w24 (eMax := 5) (p := 56) (q := 19) (Rmax := 51698972) (δ := 2)
      (by decide) sigKR2AW24 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j hj => by exact_mod_cast hδ2 j hj) sigKR2AW24_deg_cert sigKR2AW24_dom_cert
      (by simp only [Fin.mk_zero, sigKR2AW24_poly]; norm_num) (by norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKR2AW24_poly, sigKR2AW24_bonus_poly hne_lo]; norm_num)
  · intro c hnt hmask hδ3 hgS hgK
    exact sig_r94_propagated_kill_deg_w24 (eMax := 5) (p := 56) (q := 19) (Rmax := 64123716) (δ := 3)
      (by decide) sigKR2AW24 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j hj => by exact_mod_cast hδ3 j hj) sigKR2AW24_deg_cert sigKR2AW24_dom_cert
      (by simp only [Fin.mk_zero, sigKR2AW24_poly]; norm_num) (by norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKR2AW24_poly, sigKR2AW24_bonus_poly hne_lo]; norm_num)

end SixteenDigitLogCascadeAndEFourFiveSuperResonances


/-! ### §2. COMPLETELY UNRESTRICTED `1.682 OCTILLION` (`1.542 OCTILLION` Unconditional!) Odd-Step Kills -/

section MultiOctillionUnrestrictedGeneralMKills

/-- Single-branch (`r ≥ 94`, `10^{-18}` slack, `x_hi = 17087915/10781274`) unrestricted General-`m` kill wrapper! -/
private lemma general_m_r94_kill_w24 {m g p q Rmax : ℕ} {δ : ℝ}
    (c : W24GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW24 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq : 1 ≤ q) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW24 c → δ ≤ (c.d j : ℝ))
    (hwk : δ * geomSumW24 (24727 / 15601 : ℝ) m ≤ 94 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (hm_tiny : (m : ℝ) * 10 ^ 18 ≤ (3 : ℝ) ^ 94)
    (ha : (((m : ℝ) / (g : ℝ) + (1 : ℝ) / 10 ^ 18) ^ q) * (2 : ℝ) ^ p < 1)
    (hb : ((17087915 / 10781274 : ℝ) * geomSumW24 (17087915 / 10781274 : ℝ) m - (g : ℝ)) * (Rmax : ℝ) ≤
      geomSumW24 (1054 / 665 : ℝ) m * ((p : ℝ) / (q : ℝ)) + δ * geomBonusW24 (1054 / 665 : ℝ) m) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w24.2.1
  have hx_hi5 := log3_div_log2_ultra_sharp_bounds_w24.2.2.1
  have hx_hi := universal_sixteen_digit_log2_three_cascade.2
  have hx_gt1 : 1 < x := by linarith
  have hr94 : 94 ≤ K / g := mcircuit_r_ge_94_w24 c hnt hgS hgK
  obtain ⟨r0, _, _, _, _, htrans⟩ :=
    universal_exact_propagated_drop_bonus_all_m_circuits_w24 hδ_nn c hnt hδ
  have hWE_le : (∑ k : Fin m, x ^ expandingPrefixCountW24 (rotateMCircuitW24 c r0.1) k) ≤ geomSumW24 x m := by
    unfold geomSumW24
    rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ k) m]
    refine Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) ?_)
    unfold expandingPrefixCountW24
    calc ((expandingSetW24 (rotateMCircuitW24 c r0.1)).filter (fun j : Fin m => j.1 < k.1)).card
        ≤ (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ ≤ k.1 := by
          have hinj : (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card ≤ (Finset.range k.1).card :=
            Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
              (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
              (fun i _ j _ hij => Fin.ext hij)
          simpa [Finset.card_range] using hinj
  have hW_lo := geomSumW24_mono (by norm_num) (le_of_lt hx_lo) m
  have hW_hi5 := geomSumW24_mono (by linarith) (le_of_lt hx_hi5) m
  have hW_hi := geomSumW24_mono (by linarith) (le_of_lt hx_hi) m
  have hWlo_pos : 0 < geomSumW24 (1054 / 665 : ℝ) m := by
    have h1 : (m : ℝ) ≤ geomSumW24 (1054 / 665 : ℝ) m := by
      unfold geomSumW24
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
  have hδW_le : δ * geomSumW24 x m ≤ (x - 1) * (K : ℝ) := by
    calc δ * geomSumW24 x m ≤ δ * geomSumW24 (24727 / 15601 : ℝ) m := mul_le_mul_of_nonneg_left hW_hi5 hδ_nn
      _ ≤ 94 * ((1054 / 665 : ℝ) - 1) * (g : ℝ) := hwk
      _ = ((1054 / 665 : ℝ) - 1) * (94 * (g : ℝ)) := by ring
      _ ≤ (x - 1) * (K : ℝ) := mul_le_mul (by linarith) hK_ge_94g (by positivity) (by linarith)
  have hK_lt := htrans (geomSumW24 x m) hWE_le hδW_le
  rw [← geomBonusW24_eq_div (ne_of_gt hx_gt1) m] at hK_lt
  exact single_branch_r94_propagated_bonus_kill_w24 c hnt hgS hgK hq hδ_nn hWlo_pos hW_lo hW_hi
    (geomBonusW24_nonneg (by norm_num) m)
    (geomBonusW24_mono (by norm_num) (le_of_lt hx_lo) m) hx_hi hK_lt hm_tiny ha hb

/-- **THEOREM 3 (COMPLETELY UNRESTRICTED `1.682 OCTILLION` [`1.542 OCTILLION` UNCONDITIONAL!] ODD-STEP KILLS!!)**:
ZERO topology assumptions, ZERO Baker, ZERO Sieves, ZERO Floors (`232,000,000×` past Wave 23!!):
1. `Gen(35, g = 27,136,612)`: `298,871,556,672 ≤ K / g` (`K > 8.110 QUINTILLION`, upgrades Wave 23's `6.620Q`!);
2. `Gen(44, g = 1,712,878,631)`: `39,986,193,120 ≤ K / g` (`K > 68.491 QUINTILLION`);
3. `Gen(46, g = 4,302,932,912)`: `135,157,755,732 ≤ K / g` (`K > 581.575 QUINTILLION`);
4. `Gen(48, g = 10,809,424,145)`: `1,934,030,127,211 ≤ K / g` (**`K > 20.906 SEXTILLION`**, `[KR2A]`!);
5. `Gen(50, g = 27,154,420,646)`: `813,968,131,669 ≤ K / g` (**`K > 22.103 SEXTILLION`**, `[KR2A]`!);
6. `Gen(52, g = 68,214,786,531)`: `2,202,395,607,810 ≤ K / g` (**`K > 150.236 SEXTILLION`**);
7. `Gen(54, g = 171,362,783,317)`: `5,722,008,383,252 ≤ K / g` (**`K > 980.539 SEXTILLION`**);
8. `Gen(55, g = 271,603,585,579)`: `25,292,849,081,426 ≤ K / g` (**`K > 6.870 SEPTILLION`**);
9. `Gen(56, g = 430,481,498,206)`: `126,903,696,416,511 ≤ K / g` (**`K > 54.630 SEPTILLION`**);
10. `Gen(58, g = 1,081,415,209,936)`: `119,328,596,576,909 ≤ K / g` (**`K > 129.044 SEPTILLION`**);
11. `Gen(60, g = 2,716,629,776,545)`: `73,040,636,929,709 ≤ K / g` (**`K > 198.424 SEPTILLION`**);
12. **`Gen(61, g = 4,305,756,324,169)`: `358,110,993,768,161 ≤ K / g` (`K > 1,541,938,676,171,700,267,790,659,040` — `1.542 OCTILLION` UNCONDITIONAL!!)**;
13. **`Gen(58, g = 1,081,415,209,936, δ = 3)`: `130,753,766,358,382 ≤ K / g` (`K > 141.399 SEPTILLION`!!)**;
14. **`Gen(61, g = 4,305,756,324,169, δ = 3)`: `390,579,984,272,042 ≤ K / g` (`K > 1,681,742,237,373,169,089,479,258,929` — `1.682 OCTILLION`!!)**! -/
theorem universal_unrestricted_general_m_multi_octillion_kills :
    (∀ c : W24GeneralMCircuitPos 35, IsNontrivialMCircuitW24 c →
      27136612 ∣ ∑ j : Fin 35, (c.a j + c.d j) → 27136612 ∣ ∑ j : Fin 35, c.a j → 298871556672 ≤ (∑ j : Fin 35, c.a j) / 27136612) ∧
    (∀ c : W24GeneralMCircuitPos 44, IsNontrivialMCircuitW24 c →
      1712878631 ∣ ∑ j : Fin 44, (c.a j + c.d j) → 1712878631 ∣ ∑ j : Fin 44, c.a j → 39986193120 ≤ (∑ j : Fin 44, c.a j) / 1712878631) ∧
    (∀ c : W24GeneralMCircuitPos 46, IsNontrivialMCircuitW24 c →
      4302932912 ∣ ∑ j : Fin 46, (c.a j + c.d j) → 4302932912 ∣ ∑ j : Fin 46, c.a j → 135157755732 ≤ (∑ j : Fin 46, c.a j) / 4302932912) ∧
    (∀ c : W24GeneralMCircuitPos 48, IsNontrivialMCircuitW24 c →
      10809424145 ∣ ∑ j : Fin 48, (c.a j + c.d j) → 10809424145 ∣ ∑ j : Fin 48, c.a j → 1934030127211 ≤ (∑ j : Fin 48, c.a j) / 10809424145) ∧
    (∀ c : W24GeneralMCircuitPos 50, IsNontrivialMCircuitW24 c →
      27154420646 ∣ ∑ j : Fin 50, (c.a j + c.d j) → 27154420646 ∣ ∑ j : Fin 50, c.a j → 813968131669 ≤ (∑ j : Fin 50, c.a j) / 27154420646) ∧
    (∀ c : W24GeneralMCircuitPos 52, IsNontrivialMCircuitW24 c →
      68214786531 ∣ ∑ j : Fin 52, (c.a j + c.d j) → 68214786531 ∣ ∑ j : Fin 52, c.a j → 2202395607810 ≤ (∑ j : Fin 52, c.a j) / 68214786531) ∧
    (∀ c : W24GeneralMCircuitPos 54, IsNontrivialMCircuitW24 c →
      171362783317 ∣ ∑ j : Fin 54, (c.a j + c.d j) → 171362783317 ∣ ∑ j : Fin 54, c.a j → 5722008383252 ≤ (∑ j : Fin 54, c.a j) / 171362783317) ∧
    (∀ c : W24GeneralMCircuitPos 55, IsNontrivialMCircuitW24 c →
      271603585579 ∣ ∑ j : Fin 55, (c.a j + c.d j) → 271603585579 ∣ ∑ j : Fin 55, c.a j → 25292849081426 ≤ (∑ j : Fin 55, c.a j) / 271603585579) ∧
    (∀ c : W24GeneralMCircuitPos 56, IsNontrivialMCircuitW24 c →
      430481498206 ∣ ∑ j : Fin 56, (c.a j + c.d j) → 430481498206 ∣ ∑ j : Fin 56, c.a j → 126903696416511 ≤ (∑ j : Fin 56, c.a j) / 430481498206) ∧
    (∀ c : W24GeneralMCircuitPos 58, IsNontrivialMCircuitW24 c →
      1081415209936 ∣ ∑ j : Fin 58, (c.a j + c.d j) → 1081415209936 ∣ ∑ j : Fin 58, c.a j → 119328596576909 ≤ (∑ j : Fin 58, c.a j) / 1081415209936) ∧
    (∀ c : W24GeneralMCircuitPos 60, IsNontrivialMCircuitW24 c →
      2716629776545 ∣ ∑ j : Fin 60, (c.a j + c.d j) → 2716629776545 ∣ ∑ j : Fin 60, c.a j → 73040636929709 ≤ (∑ j : Fin 60, c.a j) / 2716629776545) ∧
    (∀ c : W24GeneralMCircuitPos 61, IsNontrivialMCircuitW24 c →
      4305756324169 ∣ ∑ j : Fin 61, (c.a j + c.d j) → 4305756324169 ∣ ∑ j : Fin 61, c.a j → 358110993768161 ≤ (∑ j : Fin 61, c.a j) / 4305756324169) ∧
    (∀ c : W24GeneralMCircuitPos 58, IsNontrivialMCircuitW24 c →
      (∀ j : Fin 58, j ∈ expandingSetW24 c → 3 ≤ c.d j) →
      1081415209936 ∣ ∑ j : Fin 58, (c.a j + c.d j) → 1081415209936 ∣ ∑ j : Fin 58, c.a j → 130753766358382 ≤ (∑ j : Fin 58, c.a j) / 1081415209936) ∧
    (∀ c : W24GeneralMCircuitPos 61, IsNontrivialMCircuitW24 c →
      (∀ j : Fin 61, j ∈ expandingSetW24 c → 3 ≤ c.d j) →
      4305756324169 ∣ ∑ j : Fin 61, (c.a j + c.d j) → 4305756324169 ∣ ∑ j : Fin 61, c.a j → 390579984272042 ≤ (∑ j : Fin 61, c.a j) / 4305756324169) := by
  have hne_lo : (1054 / 665 : ℝ) ≠ 1 := by norm_num
  have hne_hi5 : (24727 / 15601 : ℝ) ≠ 1 := by norm_num
  have hne_hi : (17087915 / 10781274 : ℝ) ≠ 1 := by norm_num
  have hδ1 : ∀ {m : ℕ} (c : W24GeneralMCircuitPos m),
      ∀ j : Fin m, j ∈ expandingSetW24 c → (1 : ℝ) ≤ (c.d j : ℝ) := fun c j _ => by exact_mod_cast c.hd_pos j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w24 (p := 39) (q := 2) (Rmax := 298871556671) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW24_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW24_eq_div hne_lo, geomSumW24_eq_div hne_hi, geomSumW24_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w24 (p := 126) (q := 5) (Rmax := 39986193119) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW24_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW24_eq_div hne_lo, geomSumW24_eq_div hne_hi, geomSumW24_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w24 (p := 185) (q := 7) (Rmax := 135157755731) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW24_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW24_eq_div hne_lo, geomSumW24_eq_div hne_hi, geomSumW24_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w24 (p := 194) (q := 7) (Rmax := 1934030127210) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW24_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW24_eq_div hne_lo, geomSumW24_eq_div hne_hi, geomSumW24_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w24 (p := 29) (q := 1) (Rmax := 813968131668) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW24_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW24_eq_div hne_lo, geomSumW24_eq_div hne_hi, geomSumW24_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w24 (p := 212) (q := 7) (Rmax := 2202395607809) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW24_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW24_eq_div hne_lo, geomSumW24_eq_div hne_hi, geomSumW24_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w24 (p := 63) (q := 2) (Rmax := 5722008383251) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW24_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW24_eq_div hne_lo, geomSumW24_eq_div hne_hi, geomSumW24_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w24 (p := 161) (q := 5) (Rmax := 25292849081425) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW24_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW24_eq_div hne_lo, geomSumW24_eq_div hne_hi, geomSumW24_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w24 (p := 197) (q := 6) (Rmax := 126903696416510) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW24_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW24_eq_div hne_lo, geomSumW24_eq_div hne_hi, geomSumW24_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w24 (p := 34) (q := 1) (Rmax := 119328596576908) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW24_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW24_eq_div hne_lo, geomSumW24_eq_div hne_hi, geomSumW24_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w24 (p := 106) (q := 3) (Rmax := 73040636929708) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW24_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW24_eq_div hne_lo, geomSumW24_eq_div hne_hi, geomSumW24_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w24 (p := 36) (q := 1) (Rmax := 358110993768160) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW24_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW24_eq_div hne_lo, geomSumW24_eq_div hne_hi, geomSumW24_eq_div hne_lo]; norm_num)
  · intro c hnt hδ3 hgS hgK
    exact general_m_r94_kill_w24 (p := 34) (q := 1) (Rmax := 130753766358381) (δ := 3) c hnt hgS hgK
      (by decide) (by norm_num) (fun j hj => by exact_mod_cast hδ3 j hj)
      (by rw [geomSumW24_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW24_eq_div hne_lo, geomSumW24_eq_div hne_hi, geomSumW24_eq_div hne_lo]; norm_num)
  · intro c hnt hδ3 hgS hgK
    exact general_m_r94_kill_w24 (p := 36) (q := 1) (Rmax := 390579984272041) (δ := 3) c hnt hgS hgK
      (by decide) (by norm_num) (fun j hj => by exact_mod_cast hδ3 j hj)
      (by rw [geomSumW24_eq_div hne_hi5]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW24_eq_div hne_lo, geomSumW24_eq_div hne_hi, geomSumW24_eq_div hne_lo]; norm_num)

end MultiOctillionUnrestrictedGeneralMKills


/-! ### §3. Mandatory Double Falsification (`3x - 1` + Exact `E = 4`, `E = 5`, & `r = 94` `ℤ_{(2)}` Witnesses) & Capstone -/

section MandatoryDoubleFalsificationAndCapstone

/-- Positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `m`-circuit predicate. -/
def IsValidRationalMCircuitW24 {m : ℕ} (a d : Fin m → ℕ) (w : Fin m → ℚ) : Prop :=
  (∀ j : Fin m, 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j : Fin m, 0 < w j ∧ (w j).num % 2 = 1 ∧ (w j).den % 2 = 1) ∧
  (∀ j : Fin m, w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := j.2; omega)⟩ *
      (2 : ℚ) ^ (a j + d j) =
    (3 : ℚ) ^ (a j) * w j + ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j)))

-- w24W1: m=33, K=1075, S=1720
def w24W1_a : Fin 33 → ℕ := ![200,11,11,11,11,11,11,11,11,200,200,11,11,11,11,11,11,11,11,200,11,11,11,11,11,11,11,11,7,1,1,1,1]
def w24W1_d : Fin 33 → ℕ := ![3,22,22,22,22,22,22,22,22,3,3,22,22,22,22,22,22,22,22,3,22,22,22,22,22,22,22,22,21,21,21,21,21]
def w24W1_w : Fin 33 → ℚ := ![(1190536974574109212282692328428557351873954463429615343355533394612901064849539606508324644246037928025295978242853201995788981793799804363128579308492269157713540595845761142147132576345939217779145097922510207131920454778082236884420684455406171940818388595687336896670448591123833956262392911934246802236324847722098779312868903187332221431937675624268567141144097101051194899632424190566146762976276864744881339421098823392042569789400580889142823364544190145431439409197969871963202320208036744292356584810781531 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (1245690477507028481524735862483270221968356399249144746316095795360869495364139290296410899892183668822189083503784144979400180698938137707993138690489419965238131837678535326043065056888745635001558034362186511604471070537346217901897912794882648512190073603586380912751175085358868968377901352355424357606526302377837189422147901421655701064151104174782938544174954323394184912116603813469907934192310311345322632925534057782943056792572784150426562232548909167783957267415077686469303119127684779352543158025656599007074588388174181985797399040463707 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (25689407603225854041131956483158734668902950285783019405416154531642704978292140626463245412886483729546867589208276079451026614234528537650969756482574263742864148338858906152521861536477373462313870446409770387173070442147465535168931060834486427092765725732286181524092568995281454866994014767447127347480453096178258293786058007400903139583355818634886395841182289613779468849412013625525740964913594717075503924595731849662330383296908364284842836838176297431444602837035610509320787563993739340243506964730135100918581705414533974449899934555 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (529783019876183286055969388123190577733382099526401803908795317413575536324003325127622819671567851761222501726836825180401124834759376039524829341477404211188838657660200601271540619926466942817381475060833146880694814677536497479595230073721313010846955614313444409062550748593630353440417777812691928872061799400021724925999386166741853319659761527945469340790543229682009410921687668053979404766854824125948030360189383564718302950620250182991461402066467793559714666746425462261136397237240007019308568630711309427428258598821575096767323 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (10925516558578964389739187847146476801327783452106823267323738624816032886043551580738423905940110684638406286283940209947007250381225973975967683143263976569614973856696146159572555139163225250683514290368110362888595885444600349789041913174931980634310588773228852510085675196949671006651623656788511473134571092651944204398382068101446616079633057901213424224159594882595073440353074229245055518534440467168620162540121274944394173091559212747578192985068382068595096538193147075326972289896727410192458996448236306763650034141474558811 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (225312831090133148799589397414441900505292460935478285492651692737741002876388673919933663581775865333422163397354819741273335502748027090397139415910945623337285133557506831638389853406737526762033447617430824604016857128913964668625273915535239596665904872473113725764786817909880252132584737167032646286614635478943342988376334020277677303449495081333496994099335510440406738763431624746753512345906740810304932705486664121708101997531027321408780940667528129772741864689530099999691520844784161059100581512049938994638011905577819 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (4646542026792167133969668214755568091052714698426478242312773876388031773045879462236767811335136167835030478029772203710014764016570568752277509359843125881348779700936551651667986339575942551911796128198154828177725211142801785585780247356807122844834425186347445702982745840496862433007827685481953843644988590751069573999755015291290515639770748021295514972408496149060298715986215143510908847022498528382120364247784863726366282229655162438403743049968658961556809370019176072309416393755038930457572519177789545330629645147 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (95823893839318813054079391392777412513017355693008000063240970573529624702471220467434153710636573777713975300261038116832722066072535033286552328444842074395169972944880477986417785241704417066377159755260397357764274151195371245324609185510626720755926864894419885531757798041514344240218053967621319003427720565022209091379457119556793755629643979090398505969928273981584621848496310352733105721230553741206491483209360641094418023597434917760582017343878152872759456598480372652034408322818087077190321616602401828213595 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (1976141434894467013539583628088051499871859221155798665486489064028407587204611639781334051428694185830154408274302388685047376271136124136969079693231820101923287418074727178286233251747927456096919861409463632850232846535684745963750351889980097613110843712032115448317590018954171653195552868738390718289857943224404733231828122597600263267916329981079034401869866954348203939616334586510512323129737109501653760427723547341101074216612250051380668900824584418846291848490363678330003893360256861101579989058041647963 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (41957928037217709194789379257827559757207340623144655613652502244130842659081061966600930308749915561552646609670691727663488044066270152857762975471298325135434303429522500253137634112678873474209577610370179696861986043465872170196712232181020197361072463636635255752966314009493451361539091747537214558141748696255533873740816238551784620390538631220949491521311446432111397006897917023333094791399864547194515773222732073825922261028853365524492253259086187149512847661958938912375493369873978772763167357705051 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (1221959112817841434740821810621168073242028722549913000635816655847018579671841692904556668584992167359414014276782896970237344901072506188066403673288570248168834158512555881959656884301029442426536053540115382610375491418096997873599015207696041114493241800514071601057159868639882745926403956211129238053372327068936218016755726609553241718448462690888625226679212699452148099739760837258598806423453690231210296001428836443778206866511539567606182440272938344989880193853806501850874881284790923003408126328293469887381393761634727699378568253709147 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (25247506846821303699392467468575410363860241548371984729293239531592195256303494413699894381873104538622889217811671353542734687201352881103917733146081284310593603262619006821473698411796945651949643296131901240263010140661983430800269042904587105401660034515525695416254637619916464902772383546022731906422657875048317874382968822712076219055425645217165533000099303669972803760630016005719263263375550465027113358449248989253365001409838243393364771153287588057307111038045755140391297419928797885296048061004587633176478904201812115276930108323880595927254223084892226578755593933659 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (520669866282708650272837541375277589509118139926513188849216036417401973320995855356950197741360282046570272473475096760424264610270834023179082317812777842450747067130307553194299713231882579057328843549340529517176592855072289755067119375678451768884204736712893165390378043613181526054482813139943319290024408981958073951755117180702768057264002755014754856574887327942075976762139253711887364128283555978567194233169787123843740262358850181086474560730430909568604545190215869195468583420035186504084083325874783369950668998516401393450529181465085110908742246169908171302474587 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (10737579409310476536616025485797587217387248661085268466858201801495374885409531228795972507842226555255008295975804776712834773549400609396216909169507779475519609719835451235955343923373150643030178803787485824804174775679491301560394758233761956176243977970151087443188255897559454563043394577883626428577886110954425004540676053062335295398663111888353864500487820815445416376247151991427075926614681258289780634895532088739579148483866440226764274284547337556086763569379698623204603094871201930571086456935575229757601909886860399624628272700694287894278500456445514060635 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (221437073734253992679519470167880084225733175241070805711036108301508876930601202151923934932566304900083218870464083077225056298244335233662078821258720460088443724021628106879933744402903113549671304509144109575685844127905769443725484259751436606367537166616213500689864230480079592987013816082614677444866344767599269797318055876538473873211338163843640822944619032937413065323921569534738830294100991810315606144135178241587832430601966467674997145341046199538893186827133305175893122780743660308611436917271723708502194815632307921725549797038984105034617703494816603 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (4566613736190122091350941404447594340929756266347827626117649973088445679918670239126432289262480835794225434534209686524470165474273755715046192871263434103353521713662276263839023166809280148515000578562857375495325768450506363824475127541409307044371728596721392569290133911257131565506197291491971066934356574456679448816195348925950172187214187083574827792647728322824687689807981989879072233430498637629149458056512751010007365532999812712208170083224674719484197671117319781699841968439423008264795172431093559066329884851557874739382376865691468646402448659291 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (94175562672884152051590524727208306397390963197072149349207947111956159117937644831115808682174617828023661695153035709428499772008255810984801638357773118476122648264487041746160453217420949920465660193156406878097153940146874542158148809633745989165413642308932633508389247256616299470927718589457333487548877746080217248256756556754072277221417002014518291256522039791927706869606486337493722229985461999337028435418369677921938435073152035254884730858515550082907173219869262863747577178047619820667378014408814829299052370376981182972810654131918801540977499 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (1942147314643185688588198586815359286658770517425154187839601166413960954566891683554263231997847778849122797498492325846160461167903058489525653169954406750928732846730948284330129363163228535137195249945238434270739094810508696673096339879929679989341630752285731555879565766795313594554676657747877390468605747695674709752703557382436954151477190324827466242004316933262398646100777799721135652022524708006430199262272029779583062377618537888219336349112255121135045528124971591508373014731853902368839512665372145819803298469525619814847975063365349512027 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (40052175795088570469097887987571355369145931813516896430964307971392996539587940005314543331694259077549717976239769997265707248731120065002004465027352241340373525084071748315844194797635690898702695564573182349474344261264350901535654013114262869512512408263805817482338729681460698365917208456506356391578232708303129204660828530107460807384823468952576379336881692660121286499514149864888630676310261132517587148371325586505548288881497959620966797826205646650001996382234936265239524575466709184017083069091667941871867377971638074622972017030435675 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (825981002484047202496938822247821709598231254059587751035248900334646278012147626503405893254696994739064873563042551088440808475043478906239786180685241605559698032260802802312086557111763438763806844848826184001133034122126636521115943950880628469887042292216052549415049209941453955395144210439976080292269753150774960934602459386793888064582904337116990183216053673982080356710551281584537515195425527597484000301383466991781483442484349969786626745498410025409344318033492543863046657276191095756750811101558970148056208186696811727677007633243 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (17066005561733574216265287798348164692952412590872105098960146715682803648375990712027777131292169640875991818943996956566475905736217108436970726595391053552271098363776861584898219309587903403014445238635422743228675491896376882896642012358312533494308764148266301561652273959426730798830261125108649396784386485898044476128870930263547284499769919985589428398884494403294685056145310189162417963875055561659058671013087080522208059562137465177674630234395588731454810421969836151613570243440455570346295435369528048995319410674950998461215085686220787179450280878667102864896398171 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (351945833215072922372346154602009608743530818405004777243069036660414415945666206798447036365177500836299910889410306204295140404979522292164432847738572824012653353141364767003561859912043442592737646150276240778102763928483832557393157165278954003595943867819842231304764946678329349978844344209878260306913913240444115755199832520383973494228919783491728477716578764081325017684565307541621880501133776792082877023251827593072104346715071122116919697382181293634721793116980635020360286439059046677374976250800613899162314937270452328931287176204014276193431307804268977951579 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (7258046944224103700776352110468106828640477485953758153398283872009851135597858968756461196714707222168695333550363804529251066753220307853657221721375248546990508838825898516426282882406325085125823291817366383139650273049581852032342052170497483370242311079120905720544979751450631432926203288371783117209115506341158111560267953634808417403903996388513275491030210705708182136735802734793599866096774332646488255537476761407160071666933419989270725116103755636647254300092856188103630535449140860295354789446143925529458353577256689741103052314220272785006678469012329307 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (149679980476906907078976329336070190227261589048925134773644865928592860549406038692035597620532201995433857563551496149706662888981757783564821882912622785237565293007698235582108429466601998290646413457159273479036665363576046640153235694160276752092331015115869396888654589113079737805638508353402478522276508523786822630165030180447825127883222858918354704606331190192929161320403062635414150122570282940785980331639290485044658495039342856702422341767187793848137377307771183087624290553806318289282043769244637716956108687039842845344810060011793094491123508024155 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (3086794109728958908040008951548583105694119436113390978201939183935527606969665228664096397568413868748117502702950228153211882469875051521447903400210709585558852752645774056481262934168812650659990150067726027290643094459655789951931148871009825823221365872894614783620208765245941313835451357989511645820954849199603815178163094532698183258489392667354223690251204422107254793150524555418246327200163722694447466682928639806302020009349724968411681214099888136343867239572644807147495982878595868925002646179827798608413332903334980880840556395668115205854040923 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (63657797425537822265476391853296297069685088442583475530127975649252538926429286313213046596506920001449565114464652671882808710279391666634844472357415122672327030474284274687968384120330090279141560400739902895811411525254254482775475271925770852136361137392967010895457858582887452508903265582230507638059420886824192162669895462052131024389943341987456190518524512348041785985282718940099970531124264013468737589580489463586108874703428162096115403483305333449334997073715870701259496347224281416779147114423124473012233386483391461888791622022849972376411 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (1312790885630732937816337960264165785280465463952746152953614984111885495877760737754618348120512913800200318005814990169018340704098049181092623570710189022052375508838896259140862816251166551191095161009765529789475142236585911390861219377689814939365579869534268375058967578299854710493467234183794746490412890918841396506047259661680190652512561942025654072384433486770676968944233669237299873167903358090144731705876853068236183110004033172931723123154567500444852966121352480013246941880494316185293159925228519828293939542848058629080308591349699419 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (27073194158359832099563304875851163684323773047785511980426400861071232149824487568811539490149593843349828526213584354860706803247112331479885192433668906605367535383511253117629175962794240526968444023559894159028831750146795579192682671479981856173188900165277564993470114564995864603270669315196438053691922759265564995140104139144487015546180786018574675267565373207345834225680026282013566902344715051169303972656352439124105813794893364614861185045807213740476848377600545359243584301460120814025675807688317019949515140854593344176669816230747 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (558320331104445408207986127683242834349813838141465083687877252176341966709127124654960177326551507856158177400022335886864422509195075138244570248690291837572800358050366202405069075761333626257558580174236494925272954560261324452600684302742494797009418935376616098470971612433508879471819952517475405256915400783067611480668194113135786689847736897278589119790058742791716614482833372115270818889514783461920972180227954223414367271722893462321187832582565216336669010380465343318606622606983366895723361203200672641476920849612904431909823195 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (4548752919306688412095850934702674824939391770784950362562862576679874846788461448133636955922298980128822591167777578609663188845474676217780697956782616122369845704034652171581313420887208352819460617141077043271122071868820511980560068907156008423478987199795216369826949272965908541187675093186183832847398458291364459951387504682912530805401573722964903015185175494360095858297918584839492841206218577021577747231355241816298733598053994665396743254206602189183392977236873706385493414378368052564582435882354859100734037133493422273481 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (3253521623115555104324248291013859345021203965296511968441381087801179086701747703042623632311028794764403236293468293704121139105969659495789257031571943748897889326918277582756149212080673527120953741358283301326022154851054973879340081917558253750012930701199354699686680683911653812910681688843430087970544765897503437866435975947557793455957221696973379874569471409528838375030483218200496684488610932691580707057004031641363997504796613119893560701841161396947121043585031004968232006419510273907484503063684945193412605472682953 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (2327100007378259985941083298414473456293992058309824198736236685636339512576748058016681832626031740205599073262866082586303643764485708059649938005519509106249097505468977273862508017654671603267820359713774079749736881804081261886178474421820883398945610454726910089202022006832481607747728650384770220835338393824604295483808502124209563933728998331302645284995128246765939050965538595229055575495767615451569575234292196822998091932294099610124596950904797294018565506820726110944512913875753481935487859400300298865704973257 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269, (1664471631573171578024168333264347189200454656577159081797794761898963928057634330709081436854809121113610159675870406165086979813153071017606592341526558557851342257717689034171047947909098763605455196074279502197970358310618403275671980267223439830409511613363373428169650212286952854978055740396196740001414962829393982519930938163544253208330404964593330299173050305938231150063070751273685716100165148808770467354358669916501969058202209993781527319772968712879290968479469454552412256988962635223366413238061494973385 : ℚ) / 59099884569831441640564104170247592970732049212107704102853461577603729780377609047778095306502327380543700300938048484770054202481586667875683346682823720507402165192239039142909770781954071573812573937745220331416225674228666257273692377609104833795720355659610543498570684202693153012418908868879602781365612007850907290477623607526055870705727792157336850100129512737522118663058367294484237954512480603379396196469599031811463355384044310718649882248765105795134318273462197510573490961443062309153384015733679269]

-- w24W2: m=25, K=980, S=1568
def w24W2_a : Fin 25 → ℕ := ![192,1,1,192,1,1,1,1,1,192,1,1,1,1,1,192,1,1,192,1,1,1,1,1,1]
def w24W2_d : Fin 25 → ℕ := ![3,29,29,3,29,29,29,29,29,3,29,29,29,29,29,3,29,28,3,28,28,28,28,28,28]
def w24W2_w : Fin 25 → ℚ := ![(3198373983975300663851546901951570255578862881347938640837480392021746616393960590423202738790369259752006616285251382774932070137837259032918403907824345320726052019412053898349240356076110621807971403812263493480640848254974062127055742021806074990129485662952450206041879660815309578399547656632629692505291321636595681211911365396652670687899864736384758215842364526286041726361558681676495560021169268432398905268451477221608957183123508446977546883968155693547904657 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (10923899832152277676525508813041860447184608025912531791148819612913244032190144370204609243247065260601749652905560144861450380525882087806239665232527040684158450195596730486630820230926454101388279463066335526953253041037130244566341748191975491472634018562974121503877055620509022707697497445633646240441646106947681659084429994176403095910261303852019163195091574361581750446767053241111399042973248480511849999700263515473426620095762461661413236784404841896820234207610018369186928640002578084132059 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (30521023549564958577581240273197732580255441961764396674838033161490119123320633642972938647330427096945531778048702956981746405919612757967002704144946412755649002098456678312873732986315552110072410844248479752602058169087539559241062926199456349504582213399688990886622333661847910883115443652655900402862743913041321065704553146521275756235893354079460004210004749158865219115081730068706845012389678569019815060941881225283619897584169096484294844887104544790001014413332361071263058059982043 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (85274754696241464216954755756470447686482008598509110340071147729970051314672083710322422610557966355357218881533976318282226430674343643304849147793717043005985688597079235114396796205097825390285782991602721455809603366605237494430918202461580368688854923280661038629290748298798750697278754021576550191807627892428919631275482510347618592372517845135744165587957391775289569399282267468133369145082805141468589511916742438188093925781311758982526806157416028832266821923964551872503441 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (68746759298886282897690096276151320693415517972900817339784201985808102358463507016773011450793703596329574792214650351503900649291114511841145464669391262810803792919768435264069431502682942575389939608751764263665272735541635727312983670824583429244986153248288958457614047127183776046427613427549688874928648909607190662632836712381063111674213519827369932307425958053132290572716955606903456983912139199924774608206046144990389207569352408697750951740145004937283370742168037792855204329804338298439993688864756200667 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (192076226600128085066629842695271560997000479995005581391261113966694546424836212491126734049549423918769620787458206547967030893238617866249955644767089265280804636613749775871898536285905842185014732612595847679634225543924500335177884000575317629021290652453937551847089665195424970080477859792072312681116983294348971541167851656660140064510888122922468347331388478036162575652456090392419298587459556119991726980981195692408163287047497586535605343665898976894909387350721680022076860238925742189515387827419 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (536654777638972043245927922507575417860422089527265452209142513902624539961725106793013584032979298233779708231283147762714076749178238789246420961564674470376608401418965829352108301233073298066025465642240220513789592830480134602913689161050757753959899828668086920267159669917402597073037641597494363146257746489984974837251050561593080232867283696020951275428665526520407807747389258503560838733906507798308324888758085346632309507812912228552950760570094622994689711459771353060337498821859482399963 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (1499396127571273715922407589408323732591370892520288496353750428519238334862813646352608639916784721118780119334483968622577385294677552825007850815206787523964327233325138115147267421088447377336618676510133444767084289351668965184475094995840869256676403778438637365113528346116016349152147637739324300592776750643547080194292506022624520841543976041267244235155593515670279251158731808164546705941269311432187530439244969232944785049995659743340570508849309925016716764840333020784721264243931 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (4189264385694471325508535951430771274480557858957472519681236012316178529165816619192525427526259165864100118431145963154412147196450902278506711132500728407948735725813767305647831336908697089917577810079459003936515447094698076186404059729587430371759594353852781447603080382087625545195744498470064300828772357792204244718292835769054624482366875180998060881368755688422546520075696874840642085076592909986319718626182520358139545981982725653502991271757160620989161060978475108267227 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (11704669480289727755225718407431393856085221627283443257142652786314707047847024721601649600895191111482421992638484599215609451060461538282737330186822167710028617850576869747615284112755048319398404091370423715675413663298217023412456480482201301223569417321347120461931988670987921633938767617010542558219523943493233371276224125204480821003507898066892602896869769408351160135302637935112623844116362639112461583452279768207722959756488315082670801664202665956962189830905489 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (9436072961520886401324576600838837891493449433843668416197415349089401947098627798867452553033544548686931744730227839304337730119051670843704258352652402722103235304347932326566863513183915277060716320509396799575939231290806009459329409981385880220018560515604555832230605934024675406487197596382884093642279058083357750856331035505201605095151564494532358269549873045499352674317470039120662976632679956532842695000955329633475944149171791920913423730643664019137815916872689613322206770714486767290350695643 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (26364083294349405173187823782224686513180565215099198242685214151566846754821811130035064822808680804009116443117935967827264657039133862084010121877283670112778682210593509642603329656064316134199320369296700861736941728848944927698370574576663915920285311598666154140257661689211530519247531818676353946288171020792073796884607814677397661628250284499665533665927023962096668575058889206242764969015490113244533559772169745076993703429215814167889273195485343895476086805855505197952322322826353308891 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (73660397793211243599246695029255385858400031792692621407770956965028782510767157578659607611499524097981406957517235710196730672419572510470682782659167956905822527425634139852257477682324691185689311371767968415705847279458533130329874552772534876400979626563314402579188224626464313539748572490233260622344597292334504981147666988444319518104515575057578153182972592900921412009317145993434126373284584169489999541018779987786027582100761720671031222910283452580787069731662704532650292016347 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (205804773959921422226122056061072943535303944565117039600822925359226150028409127909176575767406945665591638676798423892365143365878367047159045850867013540960827357164329351105576465947865393328297801354478548062855331367818002487760780161104305753502876009214686314966223754931919159265492054706382501738028864453494803109138830138609326702554973769370643222058259491984850974513857992318601350353425246743565571522494243300323949144725975498254667948722405278062527437246211002332379 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (575011895857541466608873315524929204079860473374376155141381332748922189854734692439065211077703047800993262837006159472778858394903224616785731895628897957165079300412026896502906643436599669895262425376288641710947930443761108043428405158342654682880922138063391543954616596984479296397152649341139939073498688155756338410396206321686242127687089735520150948931594850187458917042635940847266621550444419158441760050984345469820193186253410583183809557332601418263638705829083 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (1606574318750300407446982448015784290517434840094552803274098964715596576717007196147453666210669951907268655677753964515666081334223737083881819232963507917831934578071759540858171794783363650743432049119375313290487011371937459907589619113801083464478024591993083772375136625543867274357283896980211674554255476262599796013802620801406150412576667972883969430354908580455209477865513357445053777711877919121418906703770216702597925318223345377243266309911020360818321 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (8346731472899648577065409206545937711003265073834561751767557465637476444237219706081107881173872743582687638663715206808101081792669828234001358455813177155998152372615151190239974369447747386803617387183982253480004345122644630393333134739585872612717962419756901512003854913420624136986748828731492935645214437735438241523003218347985502500649073053710823715696841477363212481708369048997951906946675551414056858850300187087734728041105343600165477054715522781204854003008748238888082492838551717803227 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (23320498334894837561246219668200075146596576815207611234631704343076408190273497358216926306118339272882914242601434383265418954564195705015626824490153725286970410820126499484734374241884153167234932039243804978547856767556349094484587313345645360598045805230818351853361017651803772272629273514696870957075508742776843920140481007439495162180504586439423456245394404752037294439609600395624145564445180146190958743103329762509384443974818629212431101979509695111456555839830980546761352106603739 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (130313439303421439013888443552766192704445080116533673361961297687348666721672177819040135775363238491013720197759058193892575801139749837500651316777790432965564992944026966578958906948052011997413881301242222072858986837755287067879023243010911398155529702618988473794916942481966040564996843721154801587047738432020829093722491748436184747636715873309399604912736209218573284053324790937530411998318576356676392979392965088403941814086763023188254774081658141481804459740997749688884881 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (105056023639282277249864558904370057220050067549309399916369682281017380345376305444865993347067006711166441497049020991675415206494685491747168634112364532746446798583477213087378500110992251275784782608340475544469275600936289773524866436645194209614302481730272136831806221220485481779200598584936019060469034663204520372715202232609920011240553156336065171844807401410487089255558181226703825103069881694056759975919041001022127560692120884452991032960101850070802582198373805262491473996278532007471702282995698889947 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (587046278487605660687375211553853324912768234774355872688795639307235016468529978740500191081959780605881513235376780746686098938400104184940988053121101656333282701105682554271464665456650127807964372376142227472306470544160990504209251755289716537059517475675773840444097571966033505327397360348915637125711957478232277045743086726721844150987300259047733792025623706972594443690273667568836878604390984022815219865381246321951037756525950618960073155000507364890410557868524877041872548275738550994953386456283 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (3280376708997072618570412759970053983364841074043788347914504051907678771869735615519146560269556078875650241364168941109171763238726354343343713979803630398485525819191938066856756607301113063581211073696217472103713805896651992632806605805640792681712147844129927467832763328381209447354635224081728318050813105035453999653588517356861923959937874887263018821881352721045238257996692890660601976379582487116188339020386069162691518062142539255901712298841301061834048451204333801413591638488731678799067 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (18330533293990824102817547097634845044330514562027177241066802196901647903938501776354647943549115167176391715906195086626220622539710625492915812140995433102340721874986447575174446902311229796735558703300335247511761224286109928434806940922844320820022355797154299913325095304894699270273075635575158848910924913542722333533142339795958938927831533149795220672837483675950895206027555655122812623358514318775499488485556777371435687046235710320890249025423238978808427059659223242783134692537563 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (102429836768605694749304375880841940069952960790200526855609494372431354049301157752326528673275218648509070625524982882474707447576472342280099980505217564361558622721048382615967479282999504717045299872434231087666094454323797491946585470579681003363586964061768678247290463808583901718426974729323230118907271384883872715236454488644004630867753803207742268860842298400288538351277639942871944036359040202394341349348014999147017663974214633390927555760954321346463645559365812229895387 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (572371315780686390771990657230353479050682016021111487477476947216916386678790567437089341098667966173601587592800840333324975077795540963117651672560422128031830661387706573132376742831953335793804644008765849603919150457664667908004086386829353764069175286347024406606340271158186225922569936770872270405157944025049177451592473422465312534707570196965679454403022785169222114625948985018866748038036258454602459695025303459987588255987141435004449171643806040709306934295655643 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255]

-- w24W3: m=2, K=94, S=149
def w24W3_a : Fin 2 → ℕ := ![93,1]
def w24W3_d : Fin 2 → ℕ := ![1,54]
def w24W3_w : Fin 2 → ℚ := ![(706965049015104696593682881554572715350363577 : ℚ) / 6658797337875234031939788887132653648015943, (8490366750155706535767490555627273973035317177457206338192531 : ℚ) / 6658797337875234031939788887132653648015943]

/-- **THEOREM 4 (MANDATORY BRUTAL DOUBLE FALSIFICATION — `3x - 1` + EXACT `E = 4`, `E = 5`, & `r = 94`
ODD/ODD `ℤ_{(2)}` RATIONAL `m`-CIRCUITS `w24W1..w24W3`)**:
Proves BOTH `+1` AND integrality are strictly necessary across every annihilated zone:
1. **`3x - 1` genuine integer cycles**: `{5, 7}` (`K = 2, S = 3`) & `{17, 25, 37, 55, 41, 61, 91}` (`K = 7, S = 11`);
2. **`w24W1` (`[KQ2A]` `E = 4, m = 33, g = 215, r = 5`)**: explicit positive odd/odd `ℤ_{(2)}` rational `33`-circuit
   with EXACT expanding mask `sigKQ2AW24`, `d_j = 3` on ALL 4 expanding blocks, `K = 1075`, `S = 1720`, `215 ∣ gcd(S, K)`;
3. **`w24W2` (`[KR2A]` `E = 5, m = 25, g = 196, r = 5`)**: explicit positive odd/odd `ℤ_{(2)}` rational `25`-circuit
   with EXACT expanding mask `sigKR2AW24`, `d_j = 3` on ALL 5 expanding blocks, `K = 980`, `S = 1568`, `196 ∣ gcd(S, K)`;
4. **`w24W3` (sharp `r = 94` ladder boundary)**: explicit positive odd/odd `ℤ_{(2)}` rational `2`-circuit with
   `K = 94, S = 149`, `3 ^ 94 < 2 ^ 149`, and `1193 ^ 94 * 2 ^ 149 ≤ 3580 ^ 94`! -/
theorem wave24_mandatory_double_falsification :
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2) ∧
     (3 * 17 - 1 = 2 * 25 ∧ 3 * 25 - 1 = 2 * 37 ∧ 3 * 37 - 1 = 2 * 55 ∧ 3 * 55 - 1 = 4 * 41 ∧
      3 * 41 - 1 = 2 * 61 ∧ 3 * 61 - 1 = 2 * 91 ∧ 3 * 91 - 1 = 16 * 17 ∧ 2 ^ 11 < 3 ^ 7)) ∧
    -- w24W1: exact [KQ2A] E = 4, m = 33, g = 215, r = 5, d_j = 3 on E
    (IsValidRationalMCircuitW24 w24W1_a w24W1_d w24W1_w ∧
      ∑ j : Fin 33, w24W1_a j = 1075 ∧ ∑ j : Fin 33, (w24W1_a j + w24W1_d j) = 1720 ∧
      (∀ j : Fin 33, (2 ^ (w24W1_a j + w24W1_d j) < 3 ^ w24W1_a j ↔ sigKQ2AW24 j = true) ∧
        (sigKQ2AW24 j = true → 3 ≤ w24W1_d j))) ∧
    -- w24W2: exact [KR2A] E = 5, m = 25, g = 196, r = 5, d_j = 3 on E
    (IsValidRationalMCircuitW24 w24W2_a w24W2_d w24W2_w ∧
      ∑ j : Fin 25, w24W2_a j = 980 ∧ ∑ j : Fin 25, (w24W2_a j + w24W2_d j) = 1568 ∧
      (∀ j : Fin 25, (2 ^ (w24W2_a j + w24W2_d j) < 3 ^ w24W2_a j ↔ sigKR2AW24 j = true) ∧
        (sigKR2AW24 j = true → 3 ≤ w24W2_d j))) ∧
    -- w24W3: sharp r = 94, m = 2, K = 94, S = 149
    (IsValidRationalMCircuitW24 w24W3_a w24W3_d w24W3_w ∧
      ∑ j : Fin 2, w24W3_a j = 94 ∧ ∑ j : Fin 2, (w24W3_a j + w24W3_d j) = 149 ∧
      3 ^ 94 < 2 ^ 149 ∧ 1193 ^ 94 * 2 ^ 149 ≤ 3580 ^ 94) := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, ?_⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w24W1_w],
      fun j => by fin_cases j <;> norm_num [w24W1_a, w24W1_d, w24W1_w]⟩,
      by decide, by decide, fun j => by fin_cases j <;> decide⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w24W2_w],
      fun j => by fin_cases j <;> norm_num [w24W2_a, w24W2_d, w24W2_w]⟩,
      by decide, by decide, fun j => by fin_cases j <;> decide⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w24W3_w],
      fun j => by fin_cases j <;> norm_num [w24W3_a, w24W3_d, w24W3_w]⟩,
      by decide, by decide, by decide, by decide⟩

/-- **CAPSTONE THEOREM 5 (`PHASE 25 PILLAR 2 WAVE 24 — 16-DIGIT LOG, 1.682 OCTILLION UNRESTRICTED, & E = 4/5 MASTER`)**:
Unifies the 16-digit 2-level CF cascade `3^{10781274} < 2^{17087915}` (Theorem 1),
`[KQ2A]` `E = 4` (`3.442B / 4.558B / 5.673B`) & `[KR2A]` `E = 5` (`7.698B / 10.133B / 12.568B`) exact-polynomial
super-resonances (Theorem 2), COMPLETELY UNRESTRICTED `20.91 SEXTILLION` → `141.40 SEPTILLION` → **`1.542 OCTILLION`**
(**`1.682 OCTILLION` at `δ = 3`!!**) odd-step kills (Theorem 3), and Mandatory Double Falsification (Theorem 4)! -/
theorem phase25_pillar2_wave24_sixteen_digit_octillion_and_e_four_five_master :
    -- (1) 16-digit 2-level CF cascade:
    ((3 : ℝ) ^ 10781274 < (2 : ℝ) ^ 17087915 ∧ Real.log 3 / Real.log 2 < (17087915 : ℝ) / 10781274) ∧
    -- (2) [KQ2A] E = 4 (3.442B / 5.673B) & [KR2A] E = 5 (7.698B / 12.568B):
    ((∀ c : W24GeneralMCircuitPos 33, IsNontrivialMCircuitW24 c → HasExpandingMaskW24 sigKQ2AW24 c →
        215 ∣ ∑ j : Fin 33, (c.a j + c.d j) → 215 ∣ ∑ j : Fin 33, c.a j → 16011361 ≤ (∑ j : Fin 33, c.a j) / 215) ∧
     (∀ c : W24GeneralMCircuitPos 33, IsNontrivialMCircuitW24 c → HasExpandingMaskW24 sigKQ2AW24 c →
        (∀ j : Fin 33, j ∈ expandingSetW24 c → 3 ≤ c.d j) →
        215 ∣ ∑ j : Fin 33, (c.a j + c.d j) → 215 ∣ ∑ j : Fin 33, c.a j → 26384285 ≤ (∑ j : Fin 33, c.a j) / 215) ∧
     (∀ c : W24GeneralMCircuitPos 25, IsNontrivialMCircuitW24 c → HasExpandingMaskW24 sigKR2AW24 c →
        196 ∣ ∑ j : Fin 25, (c.a j + c.d j) → 196 ∣ ∑ j : Fin 25, c.a j → 39274230 ≤ (∑ j : Fin 25, c.a j) / 196) ∧
     (∀ c : W24GeneralMCircuitPos 25, IsNontrivialMCircuitW24 c → HasExpandingMaskW24 sigKR2AW24 c →
        (∀ j : Fin 25, j ∈ expandingSetW24 c → 3 ≤ c.d j) →
        196 ∣ ∑ j : Fin 25, (c.a j + c.d j) → 196 ∣ ∑ j : Fin 25, c.a j → 64123717 ≤ (∑ j : Fin 25, c.a j) / 196)) ∧
    -- (3) COMPLETELY UNRESTRICTED 20.91 Sextillion -> 129.04 Septillion -> 1.542 Octillion -> 1.682 Octillion (d=3):
    ((∀ c : W24GeneralMCircuitPos 48, IsNontrivialMCircuitW24 c →
        10809424145 ∣ ∑ j : Fin 48, (c.a j + c.d j) → 10809424145 ∣ ∑ j : Fin 48, c.a j → 1934030127211 ≤ (∑ j : Fin 48, c.a j) / 10809424145) ∧
     (∀ c : W24GeneralMCircuitPos 58, IsNontrivialMCircuitW24 c →
        1081415209936 ∣ ∑ j : Fin 58, (c.a j + c.d j) → 1081415209936 ∣ ∑ j : Fin 58, c.a j → 119328596576909 ≤ (∑ j : Fin 58, c.a j) / 1081415209936) ∧
     (∀ c : W24GeneralMCircuitPos 61, IsNontrivialMCircuitW24 c →
        4305756324169 ∣ ∑ j : Fin 61, (c.a j + c.d j) → 4305756324169 ∣ ∑ j : Fin 61, c.a j → 358110993768161 ≤ (∑ j : Fin 61, c.a j) / 4305756324169) ∧
     (∀ c : W24GeneralMCircuitPos 61, IsNontrivialMCircuitW24 c →
        (∀ j : Fin 61, j ∈ expandingSetW24 c → 3 ≤ c.d j) →
        4305756324169 ∣ ∑ j : Fin 61, (c.a j + c.d j) → 4305756324169 ∣ ∑ j : Fin 61, c.a j → 390579984272042 ≤ (∑ j : Fin 61, c.a j) / 4305756324169)) ∧
    -- (4) Mandatory Double Falsification (3x - 1 + Exact E = 4, E = 5, & r = 94 Z_(2) Witnesses):
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2) ∧
      IsValidRationalMCircuitW24 w24W1_a w24W1_d w24W1_w ∧
      IsValidRationalMCircuitW24 w24W2_a w24W2_d w24W2_w ∧
      IsValidRationalMCircuitW24 w24W3_a w24W3_d w24W3_w) := by
  have he45 := universal_e_four_and_e_five_exact_polynomial_bonus_super_resonances
  have hoct := universal_unrestricted_general_m_multi_octillion_kills
  have hfal := wave24_mandatory_double_falsification
  exact ⟨universal_sixteen_digit_log2_three_cascade,
    ⟨he45.2.1.1, he45.2.1.2.2, he45.2.2.1, he45.2.2.2.2⟩,
    ⟨hoct.2.2.2.1, hoct.2.2.2.2.2.2.2.2.2.1, hoct.2.2.2.2.2.2.2.2.2.2.2.1, hoct.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hfal.1.1, hfal.2.1.1, hfal.2.2.1.1, hfal.2.2.2.1⟩⟩

end MandatoryDoubleFalsificationAndCapstone

end UniversalSixteenDigitLogMultiOctillionUnrestrictedAndEFourFiveExactBonusZeroPNT
end
