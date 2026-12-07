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
# Phase 25 Pillar 2 Wave 23 (`[KO2A]` + `[KP2A]`++):
# Exact Syracuse Orbit Embedding, 4-Rung Pure-`ℕ` `y_min → r` Ladder (`r ≥ 17 / 29 / 41 / 94` [`3^{94} = 7.07 × 10^{44}`!]),
# 12-Step 15-Digit Binary-Squaring `3^190537 < 2^301994` (`err = +4.88 × 10^{-13}`!),
# Quattuordecillion (`1 ≤ m ≤ 2.28 × 10^{45}`) Zero-Exception & Self-Bootstrapped Super-Growth,
# COMPLETELY UNRESTRICTED `7.68 QUINTILLION` (`6.62Q` Unconditional!) Odd-Step Kills,
# & `28.91 TRILLION` Single-Expanding-Block (`E ≤ 1`) Super-Resonances (ZERO Baker/Sieves/Floors!)

100% standalone pure-Mathlib module on `HEAD` — ZERO Baker, ZERO PNT, ZERO `MeasureTheory`,
ZERO `2^{71}`, ZERO numerical `2^X - 3^Y` prime sieves or floors!

## Main Results
- **§0 (`CoreStructuresAndUltraSharpLogBounds`)**:
  Reused pure-`ℕ` Bernoulli, Raney `(- | +)` rotation, and universal 12-line propagated `-d_j`-bonus induction.
- **§1 (`ExactSyracuseEmbeddingRNinetyFourLadderAndThirteenDigitLog`)**:
  * **12-Step 15-Digit Binary-Squaring Proof of `3 ^ 190537 < 2 ^ 301994`**:
    `Real.log 3 / Real.log 2 < 301994 / 190537` (`err = +4.884 × 10^{-13}`, ZERO big-exponent warnings!),
    using `190537 = 53 * 3595 + 2`, `301994 = 84 * 3595 + 14` on `u_0 = 3^{53} / 2^{84}` (`3595 = 2048 + 1024 + 512 + 8 + 2 + 1`).
  * **Theorem 1 (`universal_exact_syracuse_embedding_and_four_rung_r_ninety_four_ladder`) (`[KO2A]`++!)**:
    1. **Exact Syracuse Orbit Embedding**: Every `W23GeneralMCircuitPos m` embeds faithfully into `syrStepW23`,
       with strictly increasing ascent states `c.y j = z_0 < ... < z_{a_j - 1}`, so `y_min := min_j c.y j`
       satisfies `∀ k : ℕ, y_min ≤ syrStepW23^[k] y_min`;
    2. **Universal Pure-`ℕ` `Y`-Floor Product Identity**: `∀ Y ≥ 1, (∀ j, Y ≤ c.y j) ⇒ Y ^ K * 2 ^ S ≤ (3 * Y + 1) ^ K`;
    3. **4-Rung Pure-`ℕ` `y_min → r` Ladder (`[KO2A]` + `r ≥ 94`!)**:
       - `15` odd ints `3..31` ⇒ `∀ j, 33 ≤ c.y j` ⇒ **`17 ≤ K / g`** (`3^{17} = 129,140,163`);
       - `72` odd ints `3..145` ⇒ `∀ j, 147 ≤ c.y j` ⇒ **`29 ≤ K / g`** (`3^{29} = 6.86 × 10^{13}`);
       - `192` odd ints `3..385` ⇒ `∀ j, 387 ≤ c.y j` ⇒ **`41 ≤ K / g`** (`3^{41} = 3.65 × 10^{19}`);
       - **`595` odd ints `3..1,191` ⇒ `∀ j, 1193 ≤ c.y j` ⇒ `94 ≤ K / g` (`3^{94} = 7.07 × 10^{44}`!!)**!
- **§2 (`QuattuordecillionZeroExceptionAndSelfBootstrap`)**:
  * **Theorem 2 (`universal_quattuordecillion_zero_exception_upgrade`)**:
    For **EVERY `1 ≤ m ≤ 2.28 × 10^{45}`** (`228 * 10^{43}`, a `2.89 × 10^{42}×` upgrade over Wave 22's `787`!), EVERY completely unrestricted nontrivial `m`-circuit `c`,
    and every `g ∣ gcd(S, K)`: **`(g : ℝ) < (Real.log 3 / Real.log 2) * geomSumW23 (Real.log 3 / Real.log 2) m`**!
  * **Theorem 3 (`universal_unrestricted_all_m_self_bootstrapped_super_growth_six_to_quattuordecillion`)**:
    For **EVERY `6 ≤ m ≤ 2.28 × 10^{45}`**, completely unrestricted nontrivial `m`-circuit, and top-band
    `g ∣ gcd(S, K)` (`x · G_m - 1 < g`): proves automatic exponential self-bootstrap **`g < 3 ^ (K / g)`**,
    unconditional (`δ = 1`) closed-form `Ω(m (log_2 3)^{2m})` super-growth, AND general `δ`-drop-amplified
    super-growth (**automatic for ALL `δ ≤ 80` [`2^{80} ∣` expanding drop!!]**)!
- **§3 (`SixQuintillionUnrestrictedAndTwentyEightTrillionEOneKills` — `[KO2A]` + `[KP2A]` CRUSHED `38,000×`!)**:
  * **Theorem 4 (`universal_unrestricted_general_m_six_quintillion_kills`)**:
    Single-branch (`r ≥ 94`), ZERO topology assumptions, ZERO Baker/Sieves/Floors:
    `Gen(20, 27116) ⇒ K > 50.63B`, `Gen(24, 171135) ⇒ K > 649.41B`, `Gen(26, 429914) ⇒ K > 4.41T`,
    `Gen(28, 1079994) ⇒ K > 16.96T`, `Gen(30, 2713065) ⇒ K > 172.29T` (BEATS `[KP2A]`!),
    **`Gen(32, 6815512) ⇒ K > 1.050 QUADRILLION`**, **`Gen(33, 10802333) ⇒ K > 3.812 QUADRILLION`**,
    **`Gen(35, 27136612) ⇒ 243,946,150,322 ≤ K / 27,136,612 (K > 6,619,872,030,154,652,452 — 6.620 QUINTILLION!!)`**,
    **`Gen(36, 43010514) ⇒ 149,975,507,525 ≤ K / 43,010,514 (K > 6,450,523,666,018,107,336 — 6.451 QUINTILLION!!)`**,
    AND **`Gen(35, 27136612, δ = 3) ⇒ 283,168,032,818 ≤ K / 27,136,612 (K > 7,684,221,037,358,196,004 — 7.684 QUINTILLION!!)`**!
  * **Theorem 5 (`universal_e_le_one_twenty_eight_trillion_super_resonances`)**:
    With **AT MOST ONE EXPANDING BLOCK (`E ≤ 1`)**:
    `m = 531 (g = 1,333) ⇒ K > 1.80B`, `m = 3,009 (g = 7,558) ⇒ K > 355.02B`,
    **`m = 6,024 (g = 15,132) ⇒ K > 1.601 TRILLION`**,
    **`m = 18,084 (g = 45,428) ⇒ 636,425,649 ≤ K / 45,428 (K > 28,911,544,337,344 — 28.91 TRILLION WITH E ≤ 1!!)`**!
- **§4 (`MandatoryDoubleFalsificationAndCapstone`)**:
  * **Theorem 6 (`wave23_mandatory_double_falsification`)**: `3x - 1` (`{5, 7}` & `{17..91}`) +
    **4 sharp ladder `ℤ_{(2)}` rational `m`-circuits (`w23W1..w23W4`) at `r = 17, 29, 41, 94`** tightly
    satisfying `33^{17}·2^{27} ≤ 100^{17}`, `147^{29}·2^{46} ≤ 442^{29}`, `387^{41}·2^{65} ≤ 1162^{41}`,
    and **`1193^{94}·2^{149} ≤ 3580^{94}`**!
  * **Theorem 7 (`phase25_pillar2_wave23_r_ninety_four_quattuordecillion_and_seven_quintillion_master`)**.
-/

@[expose] public section
namespace UniversalRNinetyFourQuattuordecillionBootstrapSixQuintillionUnrestrictedAndLowEZeroPNT

/-! ### §0. Core Structures, Pure-`ℕ` Bernoulli, Raney Rotation, & Propagated `-d_j`-Bonus -/


section CoreStructuresAndUltraSharpLogBounds

structure W23GeneralMCircuitPos (m : ℕ) where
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

private lemma w23_eq {m : ℕ} {c1 c2 : W23GeneralMCircuitPos m}
    (ha : c1.a = c2.a) (hd : c1.d = c2.d) (hw : c1.w = c2.w) : c1 = c2 := by
  cases c1; cases c2; simp only at ha hd hw; subst ha; subst hd; subst hw; rfl

/-- A positive `m`-circuit is nontrivial iff at least one valley `2^{a_j} w_j - 1 ≠ 1`. -/
def IsNontrivialMCircuitW23 {m : ℕ} (c : W23GeneralMCircuitPos m) : Prop :=
  ∃ j : Fin m, 2 ^ c.a j * c.w j ≠ 2

/-- Set of expanding blocks `E(c) = {j : Fin m | 2^{a_j + d_j} ≤ 3^{a_j}}`. -/
def expandingSetW23 {m : ℕ} (c : W23GeneralMCircuitPos m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)

/-- Number of expanding blocks `p = |E(c)|`. -/
def expandingCountW23 {m : ℕ} (c : W23GeneralMCircuitPos m) : ℕ :=
  (expandingSetW23 c).card

/-- Number of expanding blocks strictly preceding block `k`. -/
def expandingPrefixCountW23 {m : ℕ} (c : W23GeneralMCircuitPos m) (k : Fin m) : ℕ :=
  ((expandingSetW23 c).filter (fun j : Fin m => j.1 < k.1)).card

/-- Geometric sum `G_k(x) = ∑_{i < k} x ^ i`. -/
def geomSumW23 (x : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, x ^ i


/-- Cumulative geometric drop-bonus sum `E(m) = ∑_{k < m} G_k(x) = (G_m(x) - m) / (x - 1)`. -/
def geomBonusW23 (x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, geomSumW23 x k

/-- Cyclic expanding-mask prefix count for signature `σ : Fin m → Bool` rotated by `r : Fin m`. -/
def sigPrefixCountW23 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigPrefixCountW23 hm σ r k + if σ ⟨(k + r.1) % m, Nat.mod_lt _ hm⟩ then 1 else 0

/-- Cyclic expanding-mask weight `∑_{k < m} x ^ e(rot(σ, r), k)` over `ℝ`. -/
def sigWeightW23 (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℝ :=
  ∑ k ∈ Finset.range m, x ^ (sigPrefixCountW23 hm σ r k)

/-- Cyclic expanding-mask propagated `-d_j`-bonus `∑_{k < m} G_{e(rot(σ, r), k)}(x)` over `ℝ`. -/
def sigBonusW23 (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℝ :=
  ∑ k ∈ Finset.range m, geomSumW23 x (sigPrefixCountW23 hm σ r k)

/-- Pure-`ℕ` numerator of `q ^ m * sigWeightW23 (p / q) hm σ r` (100% kernel-computable for `decide`!). -/
def sigWeightNumAuxW23 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigWeightNumAuxW23 hm σ r p q k +
      p ^ (sigPrefixCountW23 hm σ r k) * q ^ (m - sigPrefixCountW23 hm σ r k)

/-- Pure-`ℕ` scaled weight `q ^ m * sigWeightW23 (p / q) hm σ r` (instant `decide` dominance & orientation checks!). -/
def sigWeightNumW23 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (p q : ℕ) : ℕ :=
  sigWeightNumAuxW23 hm σ r p q m

/-- Cyclic expanding-mask predicate: `E(c)` is contained in some cyclic shift of `σ`. -/
def HasExpandingMaskW23 {m : ℕ} (σ : Fin m → Bool) (c : W23GeneralMCircuitPos m) : Prop :=
  ∃ s : Fin m, ∀ j : Fin m, j ∈ expandingSetW23 c →
    σ ⟨(j.1 + s.1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ = true

/-- Exact cyclic expanding-signature predicate: `E(c)` equals some cyclic shift of `σ` identically. -/
def HasExactExpandingSignatureW23 {m : ℕ} (σ : Fin m → Bool) (c : W23GeneralMCircuitPos m) : Prop :=
  ∃ s : Fin m, ∀ j : Fin m, j ∈ expandingSetW23 c ↔
    σ ⟨(j.1 + s.1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ = true

/-- Cyclic rotation of a `W23GeneralMCircuitPos m` by shift `r : ℕ`. -/
def rotateMCircuitW23 {m : ℕ} (c : W23GeneralMCircuitPos m) (r : ℕ) : W23GeneralMCircuitPos m where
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

private lemma rotateMCircuitW23_rotate {m : ℕ} (c : W23GeneralMCircuitPos m) (r1 r2 : ℕ) :
    rotateMCircuitW23 (rotateMCircuitW23 c r1) r2 = rotateMCircuitW23 c ((r1 + r2) % m) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hidx : ∀ j : Fin m, (⟨((j.1 + r2) % m + r1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
      ⟨(j.1 + (r1 + r2) % m) % m, Nat.mod_lt _ hm0⟩ := by
    intro j; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
  refine w23_eq ?_ ?_ ?_
  · funext j; dsimp only [rotateMCircuitW23]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW23]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW23]; rw [hidx j]

/-- Partial ascent sum `A(c, u) = ∑_{j < u} c.a j`. -/
def partialAscentW23 {m : ℕ} (c : W23GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.a ⟨j, h⟩ else 0

/-- Partial drop sum `D(c, u) = ∑_{j < u} c.d j`. -/
def partialDropW23 {m : ℕ} (c : W23GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.d ⟨j, h⟩ else 0

/-- Partial total-step sum `S(c, u) = A(c, u) + D(c, u)`. -/
def partialStepW23 {m : ℕ} (c : W23GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  partialAscentW23 c u + partialDropW23 c u

private lemma partialAscentW23_zero {m : ℕ} (c : W23GeneralMCircuitPos m) :
    partialAscentW23 c 0 = 0 := by simp [partialAscentW23]

private lemma partialDropW23_zero {m : ℕ} (c : W23GeneralMCircuitPos m) :
    partialDropW23 c 0 = 0 := by simp [partialDropW23]

private lemma partialStepW23_zero {m : ℕ} (c : W23GeneralMCircuitPos m) :
    partialStepW23 c 0 = 0 := by simp [partialStepW23, partialAscentW23_zero, partialDropW23_zero]

private lemma partialAscentW23_succ {m : ℕ} (c : W23GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialAscentW23 c (u + 1) = partialAscentW23 c u + c.a ⟨u, hu⟩ := by
  simp only [partialAscentW23, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialDropW23_succ {m : ℕ} (c : W23GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialDropW23 c (u + 1) = partialDropW23 c u + c.d ⟨u, hu⟩ := by
  simp only [partialDropW23, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialStepW23_succ {m : ℕ} (c : W23GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialStepW23 c (u + 1) = partialStepW23 c u + (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩) := by
  unfold partialStepW23; rw [partialAscentW23_succ c hu, partialDropW23_succ c hu]; omega

private lemma partialAscentW23_full {m : ℕ} (c : W23GeneralMCircuitPos m) :
    partialAscentW23 c m = ∑ j : Fin m, c.a j := by
  unfold partialAscentW23; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialDropW23_full {m : ℕ} (c : W23GeneralMCircuitPos m) :
    partialDropW23 c m = ∑ j : Fin m, c.d j := by
  unfold partialDropW23; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialStepW23_full {m : ℕ} (c : W23GeneralMCircuitPos m) :
    partialStepW23 c m = ∑ j : Fin m, (c.a j + c.d j) := by
  unfold partialStepW23; rw [partialAscentW23_full, partialDropW23_full, Finset.sum_add_distrib]

private lemma partialAscentW23_mono {m : ℕ} (c : W23GeneralMCircuitPos m) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    partialAscentW23 c u₁ ≤ partialAscentW23 c u₂ := by
  unfold partialAscentW23; exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma rotate_bijective_w23 {m : ℕ} (hm0 : 0 < m) (r : ℕ) :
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

private lemma rotateMCircuitW23_sums {m : ℕ} (c : W23GeneralMCircuitPos m) (r : ℕ) :
    (∑ j : Fin m, (rotateMCircuitW23 c r).a j) = (∑ j : Fin m, c.a j) ∧
    (∑ j : Fin m, (rotateMCircuitW23 c r).d j) = (∑ j : Fin m, c.d j) ∧
    (∑ j : Fin m, ((rotateMCircuitW23 c r).a j + (rotateMCircuitW23 c r).d j)) =
      (∑ j : Fin m, (c.a j + c.d j)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hbij := rotate_bijective_w23 hm0 r
  exact ⟨Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)⟩

private lemma rotateMCircuitW23_nontrivial {m : ℕ} (c : W23GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW23 c) (r : ℕ) :
    IsNontrivialMCircuitW23 (rotateMCircuitW23 c r) := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨j, hj⟩ := hnt
  obtain ⟨k, hk⟩ := (rotate_bijective_w23 hm0 r).2 j
  dsimp only at hk
  refine ⟨k, ?_⟩; dsimp only [rotateMCircuitW23]; rw [hk]; exact hj

private lemma rotateMCircuitW23_expandingCount {m : ℕ} (c : W23GeneralMCircuitPos m) (r : ℕ) :
    expandingCountW23 (rotateMCircuitW23 c r) = expandingCountW23 c := by
  have hm0 : 0 < m := by have := c.hm; omega
  unfold expandingCountW23 expandingSetW23
  refine Finset.card_bij (fun j _ => (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m)) ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  · intro i _ k _ hik; exact (rotate_bijective_w23 hm0 r).1 hik
  · intro j hj
    obtain ⟨k, hk⟩ := (rotate_bijective_w23 hm0 r).2 j
    dsimp only at hk; refine ⟨k, ?_, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    dsimp only [rotateMCircuitW23]; rw [hk]; exact hj

private lemma rotateMCircuitW23_partial_rel {m : ℕ} (c : W23GeneralMCircuitPos m) (r : Fin m) :
    ∀ u : ℕ, u ≤ m →
      (r.1 + u ≤ m →
        partialAscentW23 (rotateMCircuitW23 c r.1) u + partialAscentW23 c r.1 =
          partialAscentW23 c (r.1 + u) ∧
        partialDropW23 (rotateMCircuitW23 c r.1) u + partialDropW23 c r.1 =
          partialDropW23 c (r.1 + u)) ∧
      (m ≤ r.1 + u →
        partialAscentW23 (rotateMCircuitW23 c r.1) u + partialAscentW23 c r.1 =
          (∑ j : Fin m, c.a j) + partialAscentW23 c (r.1 + u - m) ∧
        partialDropW23 (rotateMCircuitW23 c r.1) u + partialDropW23 c r.1 =
          (∑ j : Fin m, c.d j) + partialDropW23 c (r.1 + u - m)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  intro u; induction u with
  | zero =>
      intro _; refine ⟨fun _ => ?_, fun h => ?_⟩
      · simp [partialAscentW23_zero, partialDropW23_zero]
      · have := r.2; omega
  | succ u ih =>
      intro hu; have hult : u < m := by omega
      have ih' := ih (by omega)
      refine ⟨fun hle => ?_, fun hge => ?_⟩
      · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
        have hrult : r.1 + u < m := by omega
        have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
          apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
        have ha_eq : (rotateMCircuitW23 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW23]; rw [hidx]
        have hd_eq : (rotateMCircuitW23 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW23]; rw [hidx]
        constructor
        · rw [partialAscentW23_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialAscentW23_succ c hrult, ha_eq]; omega
        · rw [partialDropW23_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialDropW23_succ c hrult, hd_eq]; omega
      · by_cases heq : r.1 + u = m - 1
        · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
          have hrult : r.1 + u < m := by omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
            apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
          have ha_eq : (rotateMCircuitW23 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW23]; rw [hidx]
          have hd_eq : (rotateMCircuitW23 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW23]; rw [hidx]
          have hsub0 : r.1 + (u + 1) - m = 0 := by omega
          have hsum_m : (r.1 + u) + 1 = m := by omega
          have hfullA : partialAscentW23 c m = partialAscentW23 c (r.1 + u) + c.a ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialAscentW23 c) hsum_m.symm]; exact partialAscentW23_succ c hrult
          have hfullD : partialDropW23 c m = partialDropW23 c (r.1 + u) + c.d ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialDropW23 c) hsum_m.symm]; exact partialDropW23_succ c hrult
          constructor
          · rw [partialAscentW23_succ _ hult, hsub0, partialAscentW23_zero, add_zero, ← partialAscentW23_full c,
                hfullA, ha_eq]; omega
          · rw [partialDropW23_succ _ hult, hsub0, partialDropW23_zero, add_zero, ← partialDropW23_full c,
                hfullD, hd_eq]; omega
        · have hge' : m ≤ r.1 + u := by omega
          obtain ⟨ihA, ihD⟩ := ih'.2 hge'
          have hlt2 : r.1 + u - m < m := by have := r.2; omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u - m, hlt2⟩ := by
            apply Fin.ext; dsimp only
            calc (u + r.1) % m = ((r.1 + u - m) + m) % m := by congr 1; omega
              _ = (r.1 + u - m) % m := Nat.add_mod_right _ _
              _ = r.1 + u - m := Nat.mod_eq_of_lt hlt2
          have ha_eq : (rotateMCircuitW23 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW23]; rw [hidx]
          have hd_eq : (rotateMCircuitW23 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW23]; rw [hidx]
          have hsub_s : r.1 + (u + 1) - m = (r.1 + u - m) + 1 := by omega
          constructor
          · rw [partialAscentW23_succ _ hult, hsub_s, partialAscentW23_succ c hlt2, ha_eq]; omega
          · rw [partialDropW23_succ _ hult, hsub_s, partialDropW23_succ c hlt2, hd_eq]; omega

private lemma pure_nat_bernoulli_w23 {a b g : ℕ} (hba : b < a) (hg : 1 ≤ g) :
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

private lemma seven_pow_three_sub_two_le_w23 :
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

private lemma w23_nontrivial_r_ge_five_and_bernoulli {m : ℕ}
    (c : W23GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW23 c) :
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
    have h7ind := seven_pow_three_sub_two_le_w23 (c.a j) (c.ha_pos j)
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
    Fintype.prod_bijective nxt (rotate_bijective_w23 hm0 1) _ _ (fun _ => rfl)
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
  have hbern := pure_nat_bernoulli_w23 h3r_lt hg1
  rw [← pow_mul, ← pow_mul, mul_comm s g, mul_comm r g, hS_eq, hK_eq] at hbern
  exact ⟨hr5, hbern⟩



/-- **7-STEP 15-DIGIT BINARY-SQUARING PROOF OF `84/53 < 1054/665 < log 3 / log 2 < 24727/15601 < 485/306`**
(error `+1.68 × 10^{-9}`, ZERO big-exponent threshold issues!). -/
private lemma log3_div_log2_ultra_sharp_bounds_w23 :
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

private lemma L_le_r_x_of_243_w23 {m K S g : ℕ} (hm : 1 ≤ m)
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

private lemma L_lt_rx_minus_frac_w23 {m K S g p q : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 1 ≤ q)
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

private lemma w23_X0_exact_sum {m : ℕ} (c : W23GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) =
      ∑ j ∈ Finset.range m,
        2 ^ (partialAscentW23 c (j + 1) + partialDropW23 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW23 c (j + 1)) := by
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
      2 ^ (partialAscentW23 c k + partialDropW23 c k) * X k =
        3 ^ partialAscentW23 c k * X 0 +
          ∑ j ∈ Finset.range k,
            2 ^ (partialAscentW23 c (j + 1) + partialDropW23 c j) *
              (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
              3 ^ (partialAscentW23 c k - partialAscentW23 c (j + 1)) := by
    intro k; induction k with
    | zero => intro _; simp [partialAscentW23_zero, partialDropW23_zero]
    | succ k ih =>
        intro hk; have hlt : k < m := by omega
        have ih' := ih (by omega); have hst := hstepX k hlt
        rw [partialAscentW23_succ c hlt, partialDropW23_succ c hlt]
        have hpow_l : 2 ^ (partialAscentW23 c k + c.a ⟨k, hlt⟩ + (partialDropW23 c k + c.d ⟨k, hlt⟩)) * X (k + 1) =
            2 ^ (partialAscentW23 c k + partialDropW23 c k) * (2 ^ (c.a ⟨k, hlt⟩ + c.d ⟨k, hlt⟩) * X (k + 1)) := by
          conv_rhs => rw [← mul_assoc, ← pow_add]
          congr 1; exact congrArg (fun e => (2 : ℕ) ^ e) (by omega)
        rw [hpow_l, hst, mul_add]
        have h1 : 2 ^ (partialAscentW23 c k + partialDropW23 c k) * (3 ^ c.a ⟨k, hlt⟩ * X k) =
            3 ^ c.a ⟨k, hlt⟩ * (2 ^ (partialAscentW23 c k + partialDropW23 c k) * X k) := by ring
        rw [h1, ih', mul_add, ← mul_assoc, ← pow_add, add_comm (c.a ⟨k, hlt⟩), Finset.mul_sum]
        rw [Finset.sum_range_succ, add_assoc]
        congr 1
        rw [partialAscentW23_succ c hlt, Nat.sub_self, pow_zero, mul_one]; simp only [hlt, ↓reduceDIte]
        congr 1
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt : j < k := Finset.mem_range.mp hj
          have hle : partialAscentW23 c (j + 1) ≤ partialAscentW23 c k := partialAscentW23_mono c (by omega)
          have hsub : partialAscentW23 c k + c.a ⟨k, hlt⟩ - partialAscentW23 c (j + 1) =
              (partialAscentW23 c k - partialAscentW23 c (j + 1)) + c.a ⟨k, hlt⟩ := by omega
          rw [hsub, pow_add]; ring
        · rw [← mul_assoc, ← pow_add,
              show partialAscentW23 c k + partialDropW23 c k + c.a ⟨k, hlt⟩ =
                partialAscentW23 c k + c.a ⟨k, hlt⟩ + partialDropW23 c k by omega]
  have hm_eq := hrec m (le_refl m)
  have hAm : partialAscentW23 c m = K := partialAscentW23_full c
  have hDm : partialDropW23 c m = ∑ j : Fin m, c.d j := partialDropW23_full c
  have hADm : partialAscentW23 c m + partialDropW23 c m = S := by rw [hAm, hDm, ← Finset.sum_add_distrib]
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
      Fintype.prod_bijective nxt (rotate_bijective_w23 hm0 1) _ _ (fun _ => rfl)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  have hle : 3 ^ K * X 0 ≤ 2 ^ S * X 0 := Nat.mul_le_mul_right _ (le_of_lt h3lt)
  have hX0_val : X 0 = 2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩ := by dsimp only [X]; simp [Nat.zero_mod]
  rw [← hX0_val, Nat.sub_mul]; omega

private lemma w23_X0_strict_lt_sum {m : ℕ} (c : W23GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW23 c (j + 1) * 3 ^ (K - partialAscentW23 c (j + 1)) := by
  intro hm0 K S
  have hX0 := w23_X0_exact_sum c
  have hw0 : 1 ≤ c.w ⟨0, hm0⟩ := by have := c.hw_odd ⟨0, hm0⟩; omega
  have hle1 : (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ ≤ (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) := by
    rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hw0
  have hsum_lt : (∑ j ∈ Finset.range m,
        2 ^ (partialAscentW23 c (j + 1) + partialDropW23 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW23 c (j + 1))) <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW23 c (j + 1) * 3 ^ (K - partialAscentW23 c (j + 1)) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hm0⟩ (fun j hj => ?_)
    have hjlt : j < m := Finset.mem_range.mp hj; simp only [hjlt, ↓reduceDIte]
    have hbm : 2 ^ c.d ⟨j, hjlt⟩ - 1 < 2 ^ c.d ⟨j, hjlt⟩ := by
      have := Nat.one_le_pow (c.d ⟨j, hjlt⟩) 2 (by decide); omega
    have h1 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hbm (by positivity : 0 < 2 ^ (partialAscentW23 c (j + 1) + partialDropW23 c j)))
      (by positivity : 0 < 3 ^ (K - partialAscentW23 c (j + 1)))
    have h2 : 2 ^ (partialAscentW23 c (j + 1) + partialDropW23 c j) * 2 ^ c.d ⟨j, hjlt⟩ =
        2 ^ partialStepW23 c (j + 1) := by
      rw [← pow_add]; congr 1; unfold partialStepW23; rw [partialDropW23_succ c hjlt]; omega
    rwa [h2] at h1
  exact lt_of_le_of_lt (le_trans hle1 (le_of_eq hX0)) hsum_lt

private noncomputable def prefixRatioW23 {m : ℕ} (c : W23GeneralMCircuitPos m) (u : ℕ) : ℝ :=
  (3 : ℝ) ^ partialAscentW23 c u / (2 : ℝ) ^ partialStepW23 c u

private lemma prefixRatioW23_pos {m : ℕ} (c : W23GeneralMCircuitPos m) (u : ℕ) :
    0 < prefixRatioW23 c u := by unfold prefixRatioW23; positivity

private lemma prefixRatioW23_zero {m : ℕ} (c : W23GeneralMCircuitPos m) :
    prefixRatioW23 c 0 = 1 := by simp [prefixRatioW23, partialAscentW23_zero, partialStepW23_zero]

private lemma prefixRatioW23_succ {m : ℕ} (c : W23GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    prefixRatioW23 c (u + 1) =
      prefixRatioW23 c u * ((3 : ℝ) ^ c.a ⟨u, hu⟩ / (2 : ℝ) ^ (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩)) := by
  unfold prefixRatioW23; rw [partialAscentW23_succ c hu, partialStepW23_succ c hu, pow_add, pow_add]; ring

private lemma prefixRatioW23_full_lt_one {m : ℕ} (c : W23GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW23 c) : prefixRatioW23 c m < 1 := by
  have h3lt := (w23_nontrivial_r_ge_five_and_bernoulli c hnt).1
  unfold prefixRatioW23; rw [partialAscentW23_full, partialStepW23_full, div_lt_one (by positivity)]
  exact_mod_cast h3lt

private noncomputable def blockRatioW23 {m : ℕ} (c : W23GeneralMCircuitPos m) (j : Fin m) : ℝ :=
  (3 : ℝ) ^ c.a j / (2 : ℝ) ^ (c.a j + c.d j)

private lemma blockRatioW23_pos {m : ℕ} (c : W23GeneralMCircuitPos m) (j : Fin m) :
    0 < blockRatioW23 c j := by unfold blockRatioW23; positivity

private lemma prefixRatioW23_eq_prod {m : ℕ} (c : W23GeneralMCircuitPos m) {u : ℕ} (hu : u ≤ m) :
    prefixRatioW23 c u = ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW23 c j := by
  induction u with
  | zero => simp [prefixRatioW23_zero]
  | succ u ih =>
      have hlt : u < m := by omega
      rw [prefixRatioW23_succ c hlt, ih (by omega)]
      have hset : Finset.univ.filter (fun j : Fin m => j.1 < u + 1) =
          insert ⟨u, hlt⟩ (Finset.univ.filter (fun j : Fin m => j.1 < u)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨u, hlt⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => j.1 < u) := by simp
      rw [hset, Finset.prod_insert hnotmem, mul_comm]; rfl

private lemma prod_le_one_real_w23 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s); have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma one_le_prod_real_w23 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs1 := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma prod_le_prod_subset_one_le_real_w23 {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) (f : α → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0
  have hd1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real_w23 (t \ s) f (fun i hi => by
    have := Finset.mem_sdiff.mp hi; exact h1 i this.1 this.2)
  nlinarith

private lemma exists_min_prefix_suffix_le_one_w23 {m : ℕ} (c : W23GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW23 c) :
    ∃ rstar : Fin m, ∀ s : ℕ, s ≤ m →
      prefixRatioW23 (rotateMCircuitW23 c rstar.1) m ≤ prefixRatioW23 (rotateMCircuitW23 c rstar.1) s := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨rstar, _, hr_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin m => prefixRatioW23 c j.1) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  refine ⟨rstar, ?_⟩
  set c' := rotateMCircuitW23 c rstar.1
  have hrel := rotateMCircuitW23_partial_rel c rstar
  have hPm_eq : prefixRatioW23 c' m = prefixRatioW23 c m := by
    unfold prefixRatioW23
    rw [partialAscentW23_full, partialStepW23_full, partialAscentW23_full, partialStepW23_full,
        (rotateMCircuitW23_sums c rstar.1).1, (rotateMCircuitW23_sums c rstar.1).2.2]
  have hPm_lt : prefixRatioW23 c m < 1 := prefixRatioW23_full_lt_one c hnt
  intro s hs
  by_cases hsm : s = m
  · rw [hsm]
  · by_cases hlt : rstar.1 + s < m
    · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_lt hlt)
      change partialAscentW23 c' s + partialAscentW23 c rstar.1 = partialAscentW23 c (rstar.1 + s) at hA
      change partialDropW23 c' s + partialDropW23 c rstar.1 = partialDropW23 c (rstar.1 + s) at hD
      have hS : partialStepW23 c' s + partialStepW23 c rstar.1 = partialStepW23 c (rstar.1 + s) := by
        unfold partialStepW23; omega
      have hmin := hr_min ⟨rstar.1 + s, hlt⟩ (Finset.mem_univ _)
      have hmul : prefixRatioW23 c' s * prefixRatioW23 c rstar.1 = prefixRatioW23 c (rstar.1 + s) := by
        unfold prefixRatioW23; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have hpos := prefixRatioW23_pos c rstar.1
      have h1le : 1 ≤ prefixRatioW23 c' s := by nlinarith
      linarith
    · by_cases heq : rstar.1 + s = m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_eq heq)
        change partialAscentW23 c' s + partialAscentW23 c rstar.1 = partialAscentW23 c (rstar.1 + s) at hA
        change partialDropW23 c' s + partialDropW23 c rstar.1 = partialDropW23 c (rstar.1 + s) at hD
        rw [heq] at hA hD
        have hS : partialStepW23 c' s + partialStepW23 c rstar.1 = partialStepW23 c m := by
          unfold partialStepW23; omega
        have hmul : prefixRatioW23 c' s * prefixRatioW23 c rstar.1 = prefixRatioW23 c m := by
          unfold prefixRatioW23; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hmin0 := hr_min ⟨0, hm0⟩ (Finset.mem_univ _)
        rw [prefixRatioW23_zero] at hmin0
        have hpos_s := prefixRatioW23_pos c' s
        rw [hPm_eq, ← hmul]; nlinarith
      · have hgt : m < rstar.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 (le_of_lt hgt)
        change partialAscentW23 c' s + partialAscentW23 c rstar.1 =
          (∑ j : Fin m, c.a j) + partialAscentW23 c (rstar.1 + s - m) at hA
        change partialDropW23 c' s + partialDropW23 c rstar.1 =
          (∑ j : Fin m, c.d j) + partialDropW23 c (rstar.1 + s - m) at hD
        have hS : partialStepW23 c' s + partialStepW23 c rstar.1 =
            (∑ j : Fin m, (c.a j + c.d j)) + partialStepW23 c (rstar.1 + s - m) := by
          unfold partialStepW23; rw [Finset.sum_add_distrib]; omega
        have hlt2 : rstar.1 + s - m < m := by have := rstar.2; omega
        have hmin := hr_min ⟨rstar.1 + s - m, hlt2⟩ (Finset.mem_univ _)
        have hmul : prefixRatioW23 c' s * prefixRatioW23 c rstar.1 =
            prefixRatioW23 c m * prefixRatioW23 c (rstar.1 + s - m) := by
          unfold prefixRatioW23
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW23_full, partialStepW23_full, hA, hS]
        have hpos2 := prefixRatioW23_pos c (rstar.1 + s - m)
        have hpos_s := prefixRatioW23_pos c' s
        rw [hPm_eq]; nlinarith

private lemma exists_raney_boundary_suffix_le_one_w23 {m : ℕ} (c : W23GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW23 c) :
    have hm0 : 0 < m := by have := c.hm; omega
    ∃ r0 : Fin m,
      (∀ s : ℕ, s ≤ m →
        prefixRatioW23 (rotateMCircuitW23 c r0.1) m ≤ prefixRatioW23 (rotateMCircuitW23 c r0.1) s) ∧
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW23 (rotateMCircuitW23 c r0.1) ∧
      ((expandingSetW23 c).Nonempty → ⟨0, hm0⟩ ∈ expandingSetW23 (rotateMCircuitW23 c r0.1)) := by
  intro hm0
  have hlast_of_suf : ∀ (c' : W23GeneralMCircuitPos m),
      (∀ s : ℕ, s ≤ m → prefixRatioW23 c' m ≤ prefixRatioW23 c' s) →
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW23 c' := by
    intro c' hsuf hmem
    have hle := hsuf (m - 1) (by omega)
    have hsucc := prefixRatioW23_succ c' (by omega : m - 1 < m)
    have hmeq : m - 1 + 1 = m := by omega
    rw [hmeq] at hsucc
    have hpos := prefixRatioW23_pos c' (m - 1)
    have hRle1 : (3 : ℝ) ^ c'.a ⟨m - 1, by omega⟩ / (2 : ℝ) ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) ≤ 1 := by
      nlinarith
    rw [div_le_one (by positivity)] at hRle1
    have h3le2 : 3 ^ c'.a ⟨m - 1, by omega⟩ ≤ 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by
      exact_mod_cast hRle1
    simp only [expandingSetW23, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have heq : 3 ^ c'.a ⟨m - 1, by omega⟩ = 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by omega
    have hodd : 3 ^ c'.a ⟨m - 1, by omega⟩ % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have heven : 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) % 2 = 0 := by
      have := dvd_pow_self 2 (by have := c'.ha_pos ⟨m - 1, by omega⟩; omega : c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩ ≠ 0)
      omega
    omega
  obtain ⟨rstar, hsuf1⟩ := exists_min_prefix_suffix_le_one_w23 c hnt
  by_cases hne : (expandingSetW23 c).Nonempty
  · set c1 := rotateMCircuitW23 c rstar.1
    have hcard_eq : (expandingSetW23 c1).card = (expandingSetW23 c).card :=
      rotateMCircuitW23_expandingCount c rstar.1
    have hne1 : (expandingSetW23 c1).Nonempty := Finset.card_pos.mp (by rw [hcard_eq]; exact Finset.card_pos.mpr hne)
    obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image (expandingSetW23 c1) (fun j : Fin m => j.1) hne1
    have hlt_contr : ∀ i : Fin m, i.1 < j0.1 → blockRatioW23 c1 i ≤ 1 := by
      intro i hi; have hnot : i ∉ expandingSetW23 c1 := by intro hmem; have := hj0_min i hmem; omega
      simp only [expandingSetW23, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      unfold blockRatioW23; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot)
    have hpre_le : ∀ u : ℕ, u ≤ j0.1 → prefixRatioW23 c1 j0.1 ≤ prefixRatioW23 c1 u := by
      intro u hu; have hj0m : j0.1 ≤ m := le_of_lt j0.2
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < u))
          (Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : Finset.univ.filter (fun j : Fin m => j.1 < j0.1) =
          Finset.univ.filter (fun j : Fin m => j.1 < u) ∪
            Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      rw [prefixRatioW23_eq_prod c1 hj0m, prefixRatioW23_eq_prod c1 (le_trans hu hj0m),
          hunion, Finset.prod_union hdisj]
      have hpos : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW23 c1 j :=
        Finset.prod_nonneg (fun j _ => le_of_lt (blockRatioW23_pos c1 j))
      have hle1 : (∏ j ∈ Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1), blockRatioW23 c1 j) ≤ 1 :=
        prod_le_one_real_w23 _ _ (fun j _ => le_of_lt (blockRatioW23_pos c1 j))
          (fun j hj => hlt_contr j (Finset.mem_filter.mp hj).2.2)
      nlinarith
    set r0 : Fin m := ⟨(rstar.1 + j0.1) % m, Nat.mod_lt _ hm0⟩
    set c2 := rotateMCircuitW23 c1 j0.1
    have hc2_eq : c2 = rotateMCircuitW23 c r0.1 := rotateMCircuitW23_rotate c rstar.1 j0.1
    have hsuf2 : ∀ s : ℕ, s ≤ m → prefixRatioW23 c2 m ≤ prefixRatioW23 c2 s := by
      have hrel := rotateMCircuitW23_partial_rel c1 j0
      have hPm_eq : prefixRatioW23 c2 m = prefixRatioW23 c1 m := by
        unfold prefixRatioW23
        rw [partialAscentW23_full, partialStepW23_full, partialAscentW23_full, partialStepW23_full,
            (rotateMCircuitW23_sums c1 j0.1).1, (rotateMCircuitW23_sums c1 j0.1).2.2]
      have hP0_le1 : prefixRatioW23 c1 j0.1 ≤ 1 := by
        have := hpre_le 0 (Nat.zero_le _); rwa [prefixRatioW23_zero] at this
      have hPj0_pos := prefixRatioW23_pos c1 j0.1
      have hPm_pos := prefixRatioW23_pos c1 m
      intro s hs
      by_cases hle : j0.1 + s ≤ m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 hle
        change partialAscentW23 c2 s + partialAscentW23 c1 j0.1 = partialAscentW23 c1 (j0.1 + s) at hA
        change partialDropW23 c2 s + partialDropW23 c1 j0.1 = partialDropW23 c1 (j0.1 + s) at hD
        have hS : partialStepW23 c2 s + partialStepW23 c1 j0.1 = partialStepW23 c1 (j0.1 + s) := by
          unfold partialStepW23; omega
        have hmul : prefixRatioW23 c2 s * prefixRatioW23 c1 j0.1 = prefixRatioW23 c1 (j0.1 + s) := by
          unfold prefixRatioW23; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hsuf_js := hsuf1 (j0.1 + s) hle
        rw [hPm_eq]; nlinarith
      · have hgt : m ≤ j0.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 hgt
        change partialAscentW23 c2 s + partialAscentW23 c1 j0.1 =
          (∑ j : Fin m, c1.a j) + partialAscentW23 c1 (j0.1 + s - m) at hA
        change partialDropW23 c2 s + partialDropW23 c1 j0.1 =
          (∑ j : Fin m, c1.d j) + partialDropW23 c1 (j0.1 + s - m) at hD
        have hS : partialStepW23 c2 s + partialStepW23 c1 j0.1 =
            (∑ j : Fin m, (c1.a j + c1.d j)) + partialStepW23 c1 (j0.1 + s - m) := by
          unfold partialStepW23; rw [Finset.sum_add_distrib]; omega
        have hmul : prefixRatioW23 c2 s * prefixRatioW23 c1 j0.1 =
            prefixRatioW23 c1 m * prefixRatioW23 c1 (j0.1 + s - m) := by
          unfold prefixRatioW23
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW23_full, partialStepW23_full, hA, hS]
        have hpu := hpre_le (j0.1 + s - m) (by omega)
        rw [hPm_eq]; nlinarith
    refine ⟨r0, by rw [← hc2_eq]; exact hsuf2, by rw [← hc2_eq]; exact hlast_of_suf c2 hsuf2, ?_⟩
    intro _; rw [← hc2_eq]
    simp only [expandingSetW23, Finset.mem_filter, Finset.mem_univ, true_and] at hj0_mem ⊢
    dsimp only [c2, rotateMCircuitW23]
    have hidx : (⟨(0 + j0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j0 :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt j0.2)
    rw [hidx]; exact hj0_mem
  · exact ⟨rstar, hsuf1, hlast_of_suf _ hsuf1, fun h => absurd h hne⟩

private lemma interval_prod_le_expanding_prefix_w23 {m : ℕ} (c : W23GeneralMCircuitPos m)
    {s k : ℕ} (hsk : s ≤ k) (hkm : k ≤ m) :
    prefixRatioW23 c k / prefixRatioW23 c s ≤
      ∏ j ∈ (expandingSetW23 c).filter (fun j : Fin m => j.1 < k), blockRatioW23 c j := by
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < s))
      (Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Finset.univ.filter (fun j : Fin m => j.1 < k) =
      Finset.univ.filter (fun j : Fin m => j.1 < s) ∪
        Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdiv : prefixRatioW23 c k / prefixRatioW23 c s =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k), blockRatioW23 c j := by
    rw [prefixRatioW23_eq_prod c hkm, prefixRatioW23_eq_prod c (le_trans hsk hkm),
        hunion, Finset.prod_union hdisj, mul_div_cancel_left₀ _
          (ne_of_gt (Finset.prod_pos (fun j _ => blockRatioW23_pos c j)))]
  rw [hdiv]
  set I := Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)
  set I_E := I.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)
  set I_C := I.filter (fun j => ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j))
  have hsplit : (∏ j ∈ I, blockRatioW23 c j) = (∏ j ∈ I_E, blockRatioW23 c j) * (∏ j ∈ I_C, blockRatioW23 c j) :=
    (Finset.prod_filter_mul_prod_filter_not I (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) (blockRatioW23 c)).symm
  rw [hsplit]
  have hC_le1 : (∏ j ∈ I_C, blockRatioW23 c j) ≤ 1 :=
    prod_le_one_real_w23 I_C (blockRatioW23 c) (fun j _ => le_of_lt (blockRatioW23_pos c j)) (fun j hj => by
      have hnot : ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) := (Finset.mem_filter.mp hj).2
      unfold blockRatioW23; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot))
  have hsub : I_E ⊆ (expandingSetW23 c).filter (fun j : Fin m => j.1 < k) := by
    intro j hj; simp only [I_E, I, expandingSetW23, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.2, hj.1.2⟩
  have hE_le : (∏ j ∈ I_E, blockRatioW23 c j) ≤
      ∏ j ∈ (expandingSetW23 c).filter (fun j : Fin m => j.1 < k), blockRatioW23 c j :=
    prod_le_prod_subset_one_le_real_w23 hsub (blockRatioW23 c) (fun j _ => le_of_lt (blockRatioW23_pos c j))
      (fun j hj _ => by
        have hexp : 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j := by
          simp only [expandingSetW23, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj.1
        unfold blockRatioW23; rw [one_le_div (by positivity)]; exact_mod_cast hexp)
  have hIE_pos : 0 < ∏ j ∈ I_E, blockRatioW23 c j := Finset.prod_pos (fun j _ => blockRatioW23_pos c j)
  calc (∏ j ∈ I_E, blockRatioW23 c j) * (∏ j ∈ I_C, blockRatioW23 c j)
      ≤ (∏ j ∈ I_E, blockRatioW23 c j) * 1 := mul_le_mul_of_nonneg_left hC_le1 (le_of_lt hIE_pos)
    _ = ∏ j ∈ I_E, blockRatioW23 c j := mul_one _
    _ ≤ ∏ j ∈ (expandingSetW23 c).filter (fun j : Fin m => j.1 < k), blockRatioW23 c j := hE_le

private lemma universal_master_block_log_bound_with_drop_w23 {m : ℕ} (c : W23GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW23 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW23 c m ≤ prefixRatioW23 c s)
    (k : Fin m) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    let Elt := (expandingSetW23 c).filter (fun j : Fin m => j.1 < k.1)
    (c.a k : ℝ) < L + (x - 1) * (∑ j ∈ Elt, (c.a j : ℝ)) - ∑ j ∈ Elt, (c.d j : ℝ) := by
  intro K S x L Elt
  have hm0 : 0 < m := by have := c.hm; omega
  have h3lt := (w23_nontrivial_r_ge_five_and_bernoulli c hnt).1
  set ck := rotateMCircuitW23 c k.1
  have hsum_ck := rotateMCircuitW23_sums c k.1
  have hX0 := w23_X0_strict_lt_sum ck; dsimp only at hX0; rw [hsum_ck.1, hsum_ck.2.2] at hX0
  have ha_eq : ck.a ⟨0, hm0⟩ = c.a k := by
    dsimp only [ck, rotateMCircuitW23]
    have : (⟨(0 + k.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = k :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt k.2)
    rw [this]
  rw [ha_eq] at hX0
  have hX0_r : ((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW23 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW23 ck (t + 1)) := by
    have hcast : (((2 ^ S - 3 ^ K) * 2 ^ c.a k : ℕ) : ℝ) <
        ((∑ t ∈ Finset.range m, 2 ^ partialStepW23 ck (t + 1) * 3 ^ (K - partialAscentW23 ck (t + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hX0
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt h3lt), Nat.cast_sum] at hcast
    push_cast at hcast; exact hcast
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hdiv_lt : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, prefixRatioW23 ck m / prefixRatioW23 ck (t + 1) := by
    have hL : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k =
        (((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k) / (2 : ℝ) ^ S := by field_simp
    rw [hL]
    have hR : (∑ t ∈ Finset.range m, prefixRatioW23 ck m / prefixRatioW23 ck (t + 1)) =
        (∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW23 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW23 ck (t + 1))) /
          (2 : ℝ) ^ S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htlt : t < m := Finset.mem_range.mp ht
      have hAle : partialAscentW23 ck (t + 1) ≤ K := by
        dsimp only [K]; rw [← hsum_ck.1, ← partialAscentW23_full ck]; exact partialAscentW23_mono ck (by omega)
      unfold prefixRatioW23
      rw [partialAscentW23_full, partialStepW23_full, hsum_ck.1, hsum_ck.2.2]
      have h3split : (3 : ℝ) ^ K = (3 : ℝ) ^ partialAscentW23 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW23 ck (t + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hAle]
      dsimp only [K, S] at h3split ⊢; rw [h3split]; field_simp
    rw [hR]; exact div_lt_div_of_pos_right hX0_r h2S_pos
  have hrel := rotateMCircuitW23_partial_rel c k
  have hPck_m : prefixRatioW23 ck m = prefixRatioW23 c m := by
    unfold prefixRatioW23
    rw [partialAscentW23_full, partialStepW23_full, partialAscentW23_full, partialStepW23_full,
        hsum_ck.1, hsum_ck.2.2]
  have hterm_le : ∀ t ∈ Finset.range m,
      prefixRatioW23 ck m / prefixRatioW23 ck (t + 1) ≤ ∏ j ∈ Elt, blockRatioW23 c j := by
    intro t ht; have htlt : t < m := Finset.mem_range.mp ht
    by_cases hle : k.1 + (t + 1) ≤ m
    · obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).1 hle
      change partialAscentW23 ck (t + 1) + partialAscentW23 c k.1 = partialAscentW23 c (k.1 + (t + 1)) at hA
      change partialDropW23 ck (t + 1) + partialDropW23 c k.1 = partialDropW23 c (k.1 + (t + 1)) at hD
      have hS : partialStepW23 ck (t + 1) + partialStepW23 c k.1 = partialStepW23 c (k.1 + (t + 1)) := by
        unfold partialStepW23; omega
      have hmul : prefixRatioW23 ck (t + 1) * prefixRatioW23 c k.1 = prefixRatioW23 c (k.1 + (t + 1)) := by
        unfold prefixRatioW23; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have heq : prefixRatioW23 ck m / prefixRatioW23 ck (t + 1) =
          (prefixRatioW23 c m / prefixRatioW23 c (k.1 + (t + 1))) * prefixRatioW23 c k.1 := by
        rw [hPck_m, ← hmul]
        have hp1 := ne_of_gt (prefixRatioW23_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW23_pos c k.1)
        field_simp
      rw [heq]
      have hsuf1 : prefixRatioW23 c m / prefixRatioW23 c (k.1 + (t + 1)) ≤ 1 := by
        rw [div_le_one (prefixRatioW23_pos c _)]; exact hsuf (k.1 + (t + 1)) hle
      have hint := interval_prod_le_expanding_prefix_w23 c (Nat.zero_le k.1) (le_of_lt k.2)
      rw [prefixRatioW23_zero, div_one] at hint
      calc (prefixRatioW23 c m / prefixRatioW23 c (k.1 + (t + 1))) * prefixRatioW23 c k.1
          ≤ 1 * prefixRatioW23 c k.1 := mul_le_mul_of_nonneg_right hsuf1 (le_of_lt (prefixRatioW23_pos c k.1))
        _ = prefixRatioW23 c k.1 := one_mul _
        _ ≤ ∏ j ∈ Elt, blockRatioW23 c j := hint
    · have hgt : m < k.1 + (t + 1) := by omega
      obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).2 (le_of_lt hgt)
      change partialAscentW23 ck (t + 1) + partialAscentW23 c k.1 =
        (∑ j : Fin m, c.a j) + partialAscentW23 c (k.1 + (t + 1) - m) at hA
      change partialDropW23 ck (t + 1) + partialDropW23 c k.1 =
        (∑ j : Fin m, c.d j) + partialDropW23 c (k.1 + (t + 1) - m) at hD
      have hS : partialStepW23 ck (t + 1) + partialStepW23 c k.1 =
          S + partialStepW23 c (k.1 + (t + 1) - m) := by
        unfold partialStepW23; dsimp only [S]; rw [Finset.sum_add_distrib]; omega
      have hmul : prefixRatioW23 ck (t + 1) * prefixRatioW23 c k.1 =
          prefixRatioW23 c m * prefixRatioW23 c (k.1 + (t + 1) - m) := by
        unfold prefixRatioW23
        rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
            partialAscentW23_full, partialStepW23_full, hA, hS]
      have heq : prefixRatioW23 ck m / prefixRatioW23 ck (t + 1) =
          prefixRatioW23 c k.1 / prefixRatioW23 c (k.1 + (t + 1) - m) := by
        rw [hPck_m]
        have hp1 := ne_of_gt (prefixRatioW23_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW23_pos c (k.1 + (t + 1) - m))
        rw [div_eq_div_iff hp1 hp2]; linarith
      rw [heq]; exact interval_prod_le_expanding_prefix_w23 c (by omega) (le_of_lt k.2)
  have hprod_eq : (∏ j ∈ Elt, blockRatioW23 c j) =
      ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) / (2 : ℝ) ^ (∑ j ∈ Elt, c.d j) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_); unfold blockRatioW23; rw [div_pow, pow_add, div_div]
  set Asum := ∑ j ∈ Elt, c.a j
  set Dsum := ∑ j ∈ Elt, c.d j
  have hmb : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
    have hsum_ub : (∑ t ∈ Finset.range m, prefixRatioW23 ck m / prefixRatioW23 ck (t + 1)) ≤
        (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
      calc (∑ t ∈ Finset.range m, prefixRatioW23 ck m / prefixRatioW23 ck (t + 1))
          ≤ ∑ _t ∈ Finset.range m, (∏ j ∈ Elt, blockRatioW23 c j) :=
            Finset.sum_le_sum (fun t ht => hterm_le t ht)
        _ = (m : ℝ) * (∏ j ∈ Elt, blockRatioW23 c j) := by simp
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


private lemma geomSumW23_succ (x : ℝ) (p : ℕ) :
    geomSumW23 x (p + 1) = geomSumW23 x p + x ^ p := by
  unfold geomSumW23; exact Finset.sum_range_succ _ p

private lemma geomSumW23_mul_sub_one (x : ℝ) (p : ℕ) :
    (x - 1) * geomSumW23 x p = x ^ p - 1 := by
  induction p with
  | zero => simp [geomSumW23]
  | succ p ih => rw [geomSumW23_succ, mul_add, ih]; ring

private lemma geomSumW23_eq_div {x : ℝ} (hx : x ≠ 1) (p : ℕ) :
    geomSumW23 x p = (x ^ p - 1) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact geomSumW23_mul_sub_one x p

private lemma geomSumW23_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (p : ℕ) :
    geomSumW23 x p ≤ geomSumW23 y p := by
  unfold geomSumW23
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ hx hxy i)

private lemma geomSumW23_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    0 ≤ geomSumW23 x p := by
  unfold geomSumW23
  exact Finset.sum_nonneg (fun i _ => pow_nonneg hx i)

private lemma geomSumW23_le_of_le {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    geomSumW23 x a ≤ geomSumW23 x b := by
  unfold geomSumW23
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun i _ _ => pow_nonneg hx i)

private lemma geomBonusW23_succ (x : ℝ) (m : ℕ) :
    geomBonusW23 x (m + 1) = geomBonusW23 x m + geomSumW23 x m := by
  unfold geomBonusW23; exact Finset.sum_range_succ _ m

private lemma geomBonusW23_mul_sub_one (x : ℝ) (m : ℕ) :
    (x - 1) * geomBonusW23 x m = geomSumW23 x m - (m : ℝ) := by
  induction m with
  | zero => simp [geomBonusW23, geomSumW23]
  | succ m ih =>
      rw [geomBonusW23_succ, geomSumW23_succ, mul_add, ih, geomSumW23_mul_sub_one]
      push_cast; ring

private lemma geomBonusW23_eq_div {x : ℝ} (hx : x ≠ 1) (m : ℕ) :
    geomBonusW23 x m = (geomSumW23 x m - (m : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact geomBonusW23_mul_sub_one x m

private lemma geomBonusW23_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) :
    geomBonusW23 x m ≤ geomBonusW23 y m := by
  unfold geomBonusW23
  exact Finset.sum_le_sum (fun i _ => geomSumW23_mono hx hxy i)

private lemma geomBonusW23_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ geomBonusW23 x m := by
  unfold geomBonusW23
  exact Finset.sum_nonneg (fun i _ => geomSumW23_nonneg hx i)

private lemma expanding_prefix_sum_le_propagated_bonus_w23 {m : ℕ} {δ : ℝ}
    (c : W23GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW23 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW23 c m ≤ prefixRatioW23 c s)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW23 c → δ ≤ (c.d j : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∀ u : ℕ, u ≤ m →
      ∑ j ∈ (expandingSetW23 c).filter (fun j : Fin m => j.1 < u), (c.a j : ℝ) ≤
        geomSumW23 x ((expandingSetW23 c).filter (fun j : Fin m => j.1 < u)).card * L -
          δ * geomBonusW23 x ((expandingSetW23 c).filter (fun j : Fin m => j.1 < u)).card := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  intro u; induction u with
  | zero => intro _; simp [geomSumW23, geomBonusW23]
  | succ u ih =>
      intro hu
      have hlt : u < m := by omega
      have ih' := ih (by omega)
      set E_u := (expandingSetW23 c).filter (fun j : Fin m => j.1 < u)
      set E_u1 := (expandingSetW23 c).filter (fun j : Fin m => j.1 < u + 1)
      by_cases hmem : (⟨u, hlt⟩ : Fin m) ∈ expandingSetW23 c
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
        have hmb := universal_master_block_log_bound_with_drop_w23 c hnt hsuf ⟨u, hlt⟩; dsimp only at hmb
        change (c.a ⟨u, hlt⟩ : ℝ) < L + (x - 1) * (∑ j ∈ E_u, (c.a j : ℝ)) - ∑ j ∈ E_u, (c.d j : ℝ) at hmb
        have hD_ge : δ * (E_u.card : ℝ) ≤ ∑ j ∈ E_u, (c.d j : ℝ) := by
          calc δ * (E_u.card : ℝ) = ∑ _j ∈ E_u, δ := by simp [mul_comm]
            _ ≤ ∑ j ∈ E_u, (c.d j : ℝ) :=
              Finset.sum_le_sum (fun j hj => hδ j (Finset.mem_filter.mp hj).1)
        have hmul := mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ x - 1)
        have hgs := geomSumW23_mul_sub_one x E_u.card
        have hgb := geomBonusW23_mul_sub_one x E_u.card
        have ha_lt : (c.a ⟨u, hlt⟩ : ℝ) < x ^ E_u.card * L - δ * geomSumW23 x E_u.card := by
          have h1 : (x - 1) * (geomSumW23 x E_u.card * L - δ * geomBonusW23 x E_u.card) =
              x ^ E_u.card * L - L - δ * geomSumW23 x E_u.card + δ * (E_u.card : ℝ) := by
            calc (x - 1) * (geomSumW23 x E_u.card * L - δ * geomBonusW23 x E_u.card)
                = ((x - 1) * geomSumW23 x E_u.card) * L - δ * ((x - 1) * geomBonusW23 x E_u.card) := by ring
              _ = (x ^ E_u.card - 1) * L - δ * (geomSumW23 x E_u.card - (E_u.card : ℝ)) := by rw [hgs, hgb]
              _ = x ^ E_u.card * L - L - δ * geomSumW23 x E_u.card + δ * (E_u.card : ℝ) := by ring
          linarith
        rw [hset, Finset.sum_insert hnotmem, Finset.card_insert_of_notMem hnotmem,
            geomSumW23_succ, geomBonusW23_succ]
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
private lemma block_lt_x_pow_e_sub_bonus_w23 {m : ℕ} {δ : ℝ} (c' : W23GeneralMCircuitPos m)
    (hnt' : IsNontrivialMCircuitW23 c')
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW23 c' m ≤ prefixRatioW23 c' s)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW23 c' → δ ≤ (c'.d j : ℝ))
    (k : Fin m) :
    let K := ∑ j : Fin m, c'.a j
    let S := ∑ j : Fin m, (c'.a j + c'.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    (c'.a k : ℝ) < x ^ (expandingPrefixCountW23 c' k) * L - δ * geomSumW23 x (expandingPrefixCountW23 c' k) := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hmb := universal_master_block_log_bound_with_drop_w23 c' hnt' hsuf k
  have hpre := expanding_prefix_sum_le_propagated_bonus_w23 c' hnt' hsuf hδ k.1 (le_of_lt k.2)
  dsimp only at hmb hpre
  set E_k := (expandingSetW23 c').filter (fun j : Fin m => j.1 < k.1)
  change (c'.a k : ℝ) < L + (x - 1) * (∑ j ∈ E_k, (c'.a j : ℝ)) - ∑ j ∈ E_k, (c'.d j : ℝ) at hmb
  change ∑ j ∈ E_k, (c'.a j : ℝ) ≤ geomSumW23 x E_k.card * L - δ * geomBonusW23 x E_k.card at hpre
  have hD_ge : δ * (E_k.card : ℝ) ≤ ∑ j ∈ E_k, (c'.d j : ℝ) := by
    calc δ * (E_k.card : ℝ) = ∑ _j ∈ E_k, δ := by simp [mul_comm]
      _ ≤ ∑ j ∈ E_k, (c'.d j : ℝ) :=
        Finset.sum_le_sum (fun j hj => hδ j (Finset.mem_filter.mp hj).1)
  have hmul := mul_le_mul_of_nonneg_left hpre (by linarith : (0 : ℝ) ≤ x - 1)
  have hgs := geomSumW23_mul_sub_one x E_k.card
  have hgb := geomBonusW23_mul_sub_one x E_k.card
  have h1 : (x - 1) * (geomSumW23 x E_k.card * L - δ * geomBonusW23 x E_k.card) =
      x ^ E_k.card * L - L - δ * geomSumW23 x E_k.card + δ * (E_k.card : ℝ) := by
    calc (x - 1) * (geomSumW23 x E_k.card * L - δ * geomBonusW23 x E_k.card)
        = ((x - 1) * geomSumW23 x E_k.card) * L - δ * ((x - 1) * geomBonusW23 x E_k.card) := by ring
      _ = (x ^ E_k.card - 1) * L - δ * (geomSumW23 x E_k.card - (E_k.card : ℝ)) := by rw [hgs, hgb]
      _ = x ^ E_k.card * L - L - δ * geomSumW23 x E_k.card + δ * (E_k.card : ℝ) := by ring
  change (c'.a k : ℝ) < x ^ E_k.card * L - δ * geomSumW23 x E_k.card
  linarith

private lemma rotateMCircuitW23_expanding_drop_ge {m : ℕ} {δ : ℝ} (c : W23GeneralMCircuitPos m)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW23 c → δ ≤ (c.d j : ℝ)) (r : ℕ) :
    ∀ j : Fin m, j ∈ expandingSetW23 (rotateMCircuitW23 c r) → δ ≤ ((rotateMCircuitW23 c r).d j : ℝ) := by
  intro j hj
  have hm0 : 0 < m := by have := c.hm; omega
  have hmem : (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW23 c := by
    simp only [expandingSetW23, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  exact hδ _ hmem


private lemma sigPrefixCountW23_eq_card {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (k : ℕ) :
    sigPrefixCountW23 hm σ r k =
      ((Finset.range k).filter (fun i => σ ⟨(i + r.1) % m, Nat.mod_lt _ hm⟩)).card := by
  induction k with
  | zero => simp [sigPrefixCountW23]
  | succ k ih =>
      simp only [sigPrefixCountW23, Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), ih]
      · rw [ih, add_zero]

private lemma sigPrefixCountW23_le_self {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (k : ℕ) :
    sigPrefixCountW23 hm σ r k ≤ k := by
  induction k with
  | zero => simp [sigPrefixCountW23]
  | succ k ih => simp only [sigPrefixCountW23]; split_ifs <;> omega

private lemma sigWeightNumAuxW23_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {p q : ℕ} (hq : 1 ≤ q) : ∀ n : ℕ, n ≤ m →
    (sigWeightNumAuxW23 hm σ r p q n : ℝ) =
      (q : ℝ) ^ m * ∑ k ∈ Finset.range n, ((p : ℝ) / (q : ℝ)) ^ (sigPrefixCountW23 hm σ r k) := by
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  intro n; induction n with
  | zero => intro _; simp [sigWeightNumAuxW23]
  | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [sigWeightNumAuxW23, Nat.cast_add, ih', Finset.sum_range_succ, mul_add]
      congr 1
      have he_le : sigPrefixCountW23 hm σ r n ≤ m := le_trans (sigPrefixCountW23_le_self hm σ r n) (by omega)
      have hqm : (q : ℝ) ^ m = (q : ℝ) ^ (sigPrefixCountW23 hm σ r n) * (q : ℝ) ^ (m - sigPrefixCountW23 hm σ r n) := by
        rw [← pow_add, Nat.add_sub_cancel' he_le]
      push_cast; rw [div_pow, hqm]; field_simp

private lemma sigWeightNumW23_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {p q : ℕ} (hq : 1 ≤ q) :
    (sigWeightNumW23 hm σ r p q : ℝ) = (q : ℝ) ^ m * sigWeightW23 ((p : ℝ) / (q : ℝ)) hm σ r :=
  sigWeightNumAuxW23_cast hm σ r hq m le_rfl

private lemma sigWeightW23_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    sigWeightW23 x hm σ r ≤ sigWeightW23 y hm σ r := by
  unfold sigWeightW23
  exact Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ hx hxy _)

private lemma sigBonusW23_mul_sub_one (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) :
    (x - 1) * sigBonusW23 x hm σ r = sigWeightW23 x hm σ r - (m : ℝ) := by
  unfold sigBonusW23 sigWeightW23
  rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.range m, (x - 1) * geomSumW23 x (sigPrefixCountW23 hm σ r k)
      = ∑ k ∈ Finset.range m, (x ^ (sigPrefixCountW23 hm σ r k) - 1) :=
        Finset.sum_congr rfl (fun k _ => geomSumW23_mul_sub_one x _)
    _ = (∑ k ∈ Finset.range m, x ^ (sigPrefixCountW23 hm σ r k)) - ∑ _k ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_sub_distrib _ _
    _ = (∑ k ∈ Finset.range m, x ^ (sigPrefixCountW23 hm σ r k)) - (m : ℝ) := by simp

private lemma sigBonusW23_eq_div {x : ℝ} (hx : x ≠ 1) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) :
    sigBonusW23 x hm σ r = (sigWeightW23 x hm σ r - (m : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact sigBonusW23_mul_sub_one x hm σ r

private lemma sigBonusW23_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    sigBonusW23 x hm σ r ≤ sigBonusW23 y hm σ r := by
  unfold sigBonusW23
  exact Finset.sum_le_sum (fun k _ => geomSumW23_mono hx hxy _)

private lemma sigBonusW23_nonneg {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    0 ≤ sigBonusW23 x hm σ r := by
  unfold sigBonusW23
  exact Finset.sum_nonneg (fun k _ => geomSumW23_nonneg hx _)

private lemma sigWeightW23_eq_sum_pow {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    (p : Fin m → ℕ) (hp : ∀ k : Fin m, sigPrefixCountW23 hm σ r k.1 = p k) (x : ℝ) :
    sigWeightW23 x hm σ r = ∑ k : Fin m, x ^ (p k) := by
  unfold sigWeightW23
  rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ sigPrefixCountW23 hm σ r k) m]
  exact Finset.sum_congr rfl (fun k _ => by rw [hp k])

end CoreStructuresAndUltraSharpLogBounds


/-! ### §1. Universal Arbitrary-Topology Cyclic Signature Propagated `-d_j`-Bonus Theorem (`[KI2A]` + `[KJ2A]`++!) -/

section UniversalCyclicSignaturePropagatedBonus

private lemma universal_exact_propagated_drop_bonus_all_m_circuits_w23 {m : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (c : W23GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW23 c)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW23 c → δ ≤ (c.d j : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∃ r0 : Fin m,
      let c' := rotateMCircuitW23 c r0.1
      let W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW23 c' k)
      (⟨m - 1, by have := c.hm; omega⟩ ∉ expandingSetW23 c') ∧
      ((expandingSetW23 c).Nonempty → ⟨0, by have := c.hm; omega⟩ ∈ expandingSetW23 c') ∧
      (∀ k : Fin m, (c'.a k : ℝ) < x ^ (expandingPrefixCountW23 c' k) * L - δ * geomSumW23 x (expandingPrefixCountW23 c' k)) ∧
      ((K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1))) ∧
      (∀ W_star : ℝ, W_E ≤ W_star → δ * W_star ≤ (x - 1) * (K : ℝ) →
        (K : ℝ) < W_star * L - δ * ((W_star - (m : ℝ)) / (x - 1))) := by
  intro K S x L
  have hm1 := c.hm
  have hm0 : 0 < m := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w23.1
  have hx_gt1 : 1 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  have hxm1_ne : x - 1 ≠ 0 := ne_of_gt hxm1_pos
  have h3lt := (w23_nontrivial_r_ge_five_and_bernoulli c hnt).1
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
  obtain ⟨r0, hsuf, hlast_notE, hstart⟩ := exists_raney_boundary_suffix_le_one_w23 c hnt
  refine ⟨r0, hlast_notE, hstart, ?_⟩
  set c' := rotateMCircuitW23 c r0.1
  set W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW23 c' k)
  have hnt' := rotateMCircuitW23_nontrivial c hnt r0.1
  have hsums := rotateMCircuitW23_sums c r0.1
  have hδ' := rotateMCircuitW23_expanding_drop_ge c hδ r0.1
  have hpt : ∀ k : Fin m,
      (c'.a k : ℝ) < x ^ (expandingPrefixCountW23 c' k) * L - δ * geomSumW23 x (expandingPrefixCountW23 c' k) := by
    intro k
    have hb := block_lt_x_pow_e_sub_bonus_w23 c' hnt' hsuf hδ' k
    dsimp only at hb; rw [hsums.1, hsums.2.2] at hb; exact hb
  have hbon_sum : (∑ k : Fin m, geomSumW23 x (expandingPrefixCountW23 c' k)) = (W_E - (m : ℝ)) / (x - 1) := by
    rw [eq_div_iff hxm1_ne, mul_comm, Finset.mul_sum]
    calc ∑ k : Fin m, (x - 1) * geomSumW23 x (expandingPrefixCountW23 c' k)
        = ∑ k : Fin m, (x ^ (expandingPrefixCountW23 c' k) - 1) :=
          Finset.sum_congr rfl (fun k _ => geomSumW23_mul_sub_one x _)
      _ = (∑ k : Fin m, x ^ (expandingPrefixCountW23 c' k)) - ∑ _k : Fin m, (1 : ℝ) :=
          Finset.sum_sub_distrib _ _
      _ = W_E - (m : ℝ) := by simp [W_E]
  have hglob : (K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1)) := by
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hpt k)
    rw [← Nat.cast_sum, hsums.1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hbon_sum] at hsum
    exact hsum
  have hWE_pos : 0 < W_E := by
    have h1 : (m : ℝ) ≤ W_E := by
      calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
        _ ≤ ∑ k : Fin m, x ^ (expandingPrefixCountW23 c' k) :=
          Finset.sum_le_sum (fun k _ => one_le_pow₀ (le_of_lt hx_gt1))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    linarith
  have hWE_ge_m : (m : ℝ) ≤ W_E := by
    calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
      _ ≤ ∑ k : Fin m, x ^ (expandingPrefixCountW23 c' k) :=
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
private lemma neg_log_bernoulli_bound_w23 {m g p q K S : ℕ}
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
private lemma universal_propagated_bonus_fractional_resonance_r_kill_w23 {m g p q : ℕ} {W E_bon δ : ℝ}
    (c : W23GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW23 c)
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
  obtain ⟨h3lt, hdiv⟩ := w23_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨_, hbern⟩ := hdiv hgS hgK
  have hL_lt := neg_log_bernoulli_bound_w23 hm1 h3lt hgK hK1 hq hbern hfrac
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
private lemma two_branch_propagated_bonus_r_kill_helper_w23
    {m g p1 p2 q2 Rmax : ℕ} {W Wlo Whi E_bon Elo δ xhi : ℝ}
    (c : W23GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW23 c)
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
  obtain ⟨_, hdiv⟩ := w23_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hxW_lt : (Real.log 3 / Real.log 2) * W ≤ xhi * Whi :=
    mul_le_mul (le_of_lt hx_hi) hW_hi (le_of_lt hW_pos) (by linarith [log3_div_log2_ultra_sharp_bounds_w23.1])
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
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w23 c hnt hgS hgK (by decide) hW_pos hK_lt hfp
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
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w23 c hnt hgS hgK hq2 hW_pos hK_lt hfp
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
nontrivial positive `3x + 1` `m`-circuit `c` satisfying `HasExpandingMaskW23 σ c`, and **EVERY**
`δ ≥ 0` with `∀ j ∈ expandingSetW23 c, δ ≤ (c.d j : ℝ)` (`δ = 1` unconditionally via `c.hd_pos`!):
there exist a Raney-boundary rotation `r0 : Fin m` (`c' := rotateMCircuitW23 c r0.1`) and a
cyclic signature alignment `r_opt : Fin m` such that:
1. **Pointwise Prefix Dominance**: `∀ k : Fin m, expandingPrefixCountW23 c' k ≤ sigPrefixCountW23 hm0 σ r_opt k.1`;
2. **Weight Dominance**: `W_E(c') ≤ sigWeightW23 x hm0 σ r_opt`;
3. **Exact-Signature `(- | +)` Boundary Sharpening**: if `HasExactExpandingSignatureW23 σ c` and
   `(expandingSetW23 c).Nonempty`, then `σ r_opt = true ∧ σ ⟨(m - 1 + r_opt.1) % m, _⟩ = false`;
4. **Universal Propagated `-d_j`-Bonus Ceiling**: for **ANY** upper envelope `W_star` dominating
   `sigWeightW23 x hm0 σ r_opt` (in particular, ANY `W_star` with `∀ r : Fin m, sigWeightW23 x hm0 σ r ≤ W_star`!)
   satisfying `δ * W_star ≤ (x - 1) * K`:
   **`(K : ℝ) < W_star * L - δ * ((W_star - m) / (x - 1))`**! -/
private lemma universal_cyclic_mask_propagated_drop_bonus_w23 {m : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (σ : Fin m → Bool) (c : W23GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW23 c)
    (hmask : HasExpandingMaskW23 σ c)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW23 c → δ ≤ (c.d j : ℝ)) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∃ r0 r_opt : Fin m,
      let c' := rotateMCircuitW23 c r0.1
      (∀ k : Fin m, expandingPrefixCountW23 c' k ≤ sigPrefixCountW23 hm0 σ r_opt k.1) ∧
      ((∑ k : Fin m, x ^ (expandingPrefixCountW23 c' k)) ≤ sigWeightW23 x hm0 σ r_opt) ∧
      ((∀ j : Fin m, j ∈ expandingSetW23 c ↔ σ ⟨(j.1 + (r_opt.1 + m - r0.1) % m) % m, Nat.mod_lt _ hm0⟩ = true) →
        (expandingSetW23 c).Nonempty →
        σ r_opt = true ∧ σ ⟨(m - 1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = false) ∧
      (∀ W_star : ℝ, sigWeightW23 x hm0 σ r_opt ≤ W_star → δ * W_star ≤ (x - 1) * (K : ℝ) →
        (K : ℝ) < W_star * L - δ * ((W_star - (m : ℝ)) / (x - 1))) := by
  intro hm0 K S x L
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w23.1
  have hx_gt1 : 1 < x := by linarith
  obtain ⟨r0, hlast_notE, hstart, _, _, htrans⟩ :=
    universal_exact_propagated_drop_bonus_all_m_circuits_w23 hδ_nn c hnt hδ
  obtain ⟨s, hs⟩ := hmask
  set c' := rotateMCircuitW23 c r0.1
  set r_opt : Fin m := ⟨(r0.1 + s.1) % m, Nat.mod_lt _ hm0⟩
  refine ⟨r0, r_opt, ?_⟩
  have hmask' : ∀ j : Fin m, j ∈ expandingSetW23 c' →
      σ ⟨(j.1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = true := by
    intro j hj
    have hj_c : (⟨(j.1 + r0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW23 c := by
      simp only [expandingSetW23, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    have h1 := hs _ hj_c
    have hidx : (⟨((j.1 + r0.1) % m + s.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨(j.1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ := by
      apply Fin.ext; dsimp only [r_opt]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
    rwa [hidx] at h1
  have hpt : ∀ k : Fin m, expandingPrefixCountW23 c' k ≤ sigPrefixCountW23 hm0 σ r_opt k.1 := by
    intro k
    rw [sigPrefixCountW23_eq_card]
    unfold expandingPrefixCountW23
    refine Finset.card_le_card_of_injOn (fun j : Fin m => j.1) ?_ (fun i _ j _ hij => Fin.ext hij)
    intro j hj
    have hjE := (Finset.mem_filter.mp hj).1
    have hjlt := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨hjlt, hmask' j hjE⟩
  have hWE_le : (∑ k : Fin m, x ^ (expandingPrefixCountW23 c' k)) ≤ sigWeightW23 x hm0 σ r_opt := by
    unfold sigWeightW23
    rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ sigPrefixCountW23 hm0 σ r_opt k) m]
    exact Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) (hpt k))
  have hbdry : (∀ j : Fin m, j ∈ expandingSetW23 c ↔ σ ⟨(j.1 + (r_opt.1 + m - r0.1) % m) % m, Nat.mod_lt _ hm0⟩ = true) →
      (expandingSetW23 c).Nonempty →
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
      have hj0E : j0 ∈ expandingSetW23 c := (hexact j0).mpr (by rw [hj0_idx]; exact htrue)
      have hlastE : ⟨m - 1, by omega⟩ ∈ expandingSetW23 c' := by
        simp only [expandingSetW23, Finset.mem_filter, Finset.mem_univ, true_and] at hj0E ⊢
        exact hj0E
      exact hlast_notE hlastE
    exact ⟨h0_true, hm1_false⟩
  exact ⟨hpt, hWE_le, hbdry, fun W_star hW hδW => htrans W_star (le_trans hWE_le hW) hδW⟩


end UniversalCyclicSignaturePropagatedBonus

/-! ### §1. Exact Syracuse Orbit Embedding, 4-Rung Pure-`ℕ` `r ≥ 94` Ladder (`[KO2A]`++), & 13-Digit `3^190537 < 2^301994` -/

section ExactSyracuseEmbeddingRNinetyFourLadderAndThirteenDigitLog

/-- **12-STEP 15-DIGIT BINARY-SQUARING PROOF OF `3 ^ 190537 < 2 ^ 301994`**
(`Real.log 3 / Real.log 2 < 301994 / 190537`, error `+4.884 × 10^{-13}`, ZERO big-exponent warnings!).
Uses `190537 = 53 * 3595 + 2`, `301994 = 84 * 3595 + 14` on `u_0 = 3 ^ 53 / 2 ^ 84` (`3595 = 2048 + 1024 + 512 + 8 + 2 + 1`). -/
private lemma log3_div_log2_thirteen_digit_upper_w23 :
    Real.log 3 / Real.log 2 < (301994 : ℝ) / 190537 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set u0 : ℝ := (3 : ℝ) ^ 53 / (2 : ℝ) ^ 84
  have hu0_nn : 0 ≤ u0 := by positivity
  have hsq : ∀ {a c : ℝ}, 0 ≤ a → a ≤ c → a ^ 2 ≤ c ^ 2 := fun ha hac =>
    pow_le_pow_left₀ ha hac 2
  have h1 : u0 ≤ (100209031404109 : ℝ) / 10 ^ 14 := by
    dsimp only [u0]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num
  have h2 : u0 ^ 2 ≤ (100418499749498 : ℝ) / 10 ^ 14 :=
    le_trans (hsq hu0_nn h1) (by norm_num)
  have h4 : u0 ^ 4 ≤ (100838750919400 : ℝ) / 10 ^ 14 := by
    rw [show u0 ^ 4 = (u0 ^ 2) ^ 2 by ring]; exact le_trans (hsq (by positivity) h2) (by norm_num)
  have h8 : u0 ^ 8 ≤ (101684536869848 : ℝ) / 10 ^ 14 := by
    rw [show u0 ^ 8 = (u0 ^ 4) ^ 2 by ring]; exact le_trans (hsq (by positivity) h4) (by norm_num)
  have h16 : u0 ^ 16 ≤ (103397450384355 : ℝ) / 10 ^ 14 := by
    rw [show u0 ^ 16 = (u0 ^ 8) ^ 2 by ring]; exact le_trans (hsq (by positivity) h8) (by norm_num)
  have h32 : u0 ^ 32 ≤ (106910327459852 : ℝ) / 10 ^ 14 := by
    rw [show u0 ^ 32 = (u0 ^ 16) ^ 2 by ring]; exact le_trans (hsq (by positivity) h16) (by norm_num)
  have h64 : u0 ^ 64 ≤ (114298181175728 : ℝ) / 10 ^ 14 := by
    rw [show u0 ^ 64 = (u0 ^ 32) ^ 2 by ring]; exact le_trans (hsq (by positivity) h32) (by norm_num)
  have h128 : u0 ^ 128 ≤ (130640742200796 : ℝ) / 10 ^ 14 := by
    rw [show u0 ^ 128 = (u0 ^ 64) ^ 2 by ring]; exact le_trans (hsq (by positivity) h64) (by norm_num)
  have h256 : u0 ^ 256 ≤ (170670035227749 : ℝ) / 10 ^ 14 := by
    rw [show (256 : ℕ) = 128 * 2 by rfl, pow_mul]; exact le_trans (hsq (by positivity) h128) (by norm_num)
  have h512 : u0 ^ 512 ≤ (291282609246411 : ℝ) / 10 ^ 14 := by
    rw [show (512 : ℕ) = 256 * 2 by rfl, pow_mul]; exact le_trans (hsq (by positivity) h256) (by norm_num)
  have h1024 : u0 ^ 1024 ≤ (848455584493974 : ℝ) / 10 ^ 14 := by
    rw [show (1024 : ℕ) = 512 * 2 by rfl, pow_mul]; exact le_trans (hsq (by positivity) h512) (by norm_num)
  have h2048 : u0 ^ 2048 ≤ (7198768788590111 : ℝ) / 10 ^ 14 := by
    rw [show (2048 : ℕ) = 1024 * 2 by rfl, pow_mul]; exact le_trans (hsq (by positivity) h1024) (by norm_num)
  have hp1 : u0 ^ 2048 * u0 ^ 1024 ≤ (61078355801601998 : ℝ) / 10 ^ 14 :=
    le_trans (mul_le_mul h2048 h1024 (by positivity) (by positivity)) (by norm_num)
  have hp2 : (u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512 ≤ (177910628463712951 : ℝ) / 10 ^ 14 :=
    le_trans (mul_le_mul hp1 h512 (by positivity) (by positivity)) (by norm_num)
  have hp3 : ((u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512) * u0 ^ 8 ≤ (180907598595562487 : ℝ) / 10 ^ 14 :=
    le_trans (mul_le_mul hp2 h8 (by positivity) (by positivity)) (by norm_num)
  have hp4 : (((u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512) * u0 ^ 8) * u0 ^ 2 ≤ (181664696442507764 : ℝ) / 10 ^ 14 :=
    le_trans (mul_le_mul hp3 h2 (by positivity) (by positivity)) (by norm_num)
  have hp5 : ((((u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512) * u0 ^ 8) * u0 ^ 2) * u0 ≤ (182044432708251891 : ℝ) / 10 ^ 14 :=
    le_trans (mul_le_mul hp4 h1 (by positivity) (by positivity)) (by norm_num)
  have h3595_rew : u0 ^ 3595 = ((((u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512) * u0 ^ 8) * u0 ^ 2) * u0 := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_succ]
  have h3595 : u0 ^ 3595 * 3 ^ 2 < (2 : ℝ) ^ 14 := by
    rw [h3595_rew]
    calc (((((u0 ^ 2048 * u0 ^ 1024) * u0 ^ 512) * u0 ^ 8) * u0 ^ 2) * u0) * 3 ^ 2
        ≤ ((182044432708251891 : ℝ) / 10 ^ 14) * 3 ^ 2 := mul_le_mul_of_nonneg_right hp5 (by norm_num)
      _ < (2 : ℝ) ^ 14 := by norm_num
  have hpow : (3 : ℝ) ^ 190537 < (2 : ℝ) ^ 301994 := by
    have hdiv_lt : ((3 : ℝ) ^ 53) ^ 3595 / ((2 : ℝ) ^ 84) ^ 3595 * 3 ^ 2 < (2 : ℝ) ^ 14 := by
      simpa only [u0, div_pow] using h3595
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ 84) ^ 3595 := by positivity
    have hmul := mul_lt_mul_of_pos_right hdiv_lt hpos
    have hL : ((3 : ℝ) ^ 53) ^ 3595 / ((2 : ℝ) ^ 84) ^ 3595 * 3 ^ 2 * ((2 : ℝ) ^ 84) ^ 3595 =
        ((3 : ℝ) ^ 53) ^ 3595 * 3 ^ 2 := by field_simp
    have h3e : ((3 : ℝ) ^ 53) ^ 3595 * 3 ^ 2 = (3 : ℝ) ^ 190537 := by rw [← pow_mul, ← pow_add]
    have h2e : (2 : ℝ) ^ 14 * ((2 : ℝ) ^ 84) ^ 3595 = (2 : ℝ) ^ 301994 := by rw [← pow_mul, ← pow_add]
    rw [hL, h3e, h2e] at hmul; exact hmul
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
  push_cast at hlog; linarith

/-- Odd part of a natural number (well-founded recursion on all `ℕ`). -/
def oddPartW23 (x : ℕ) : ℕ :=
  if h : x = 0 then 0
  else if x % 2 = 0 then oddPartW23 (x / 2)
  else x
termination_by x

/-- Exact Syracuse map `x ↦ oddPart (3 * x + 1)` on all `ℕ`. -/
def syrStepW23 (x : ℕ) : ℕ := oddPartW23 (3 * x + 1)

/-- Pure structural-recursion fuel-bounded halving (for instant kernel `decide`!). -/
def divTwoFuelW23 : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % 2 = 0 then divTwoFuelW23 fuel (x / 2) else x

/-- Pure structural-recursion drop-below verifier (returns `true` iff `cur` drops `< n` in `≤ steps` verified Syracuse steps). -/
def dropsBelowAuxW23 (n : ℕ) : ℕ → ℕ → Bool
  | 0, cur => decide (cur < n)
  | steps + 1, cur =>
      if cur < n then true
      else
        let nxt := divTwoFuelW23 16 (3 * cur + 1)
        if nxt % 2 == 1 then dropsBelowAuxW23 n steps nxt else false

/-- Checks that every odd integer `2 * (start + k) + 3` for `0 ≤ k < count` drops strictly below itself in `≤ maxSteps` Syracuse steps. -/
def checkOddRangeDropW23 (start count maxSteps : ℕ) : Bool :=
  (List.range count).all (fun k => dropsBelowAuxW23 (2 * (start + k) + 3) maxSteps (2 * (start + k) + 3))

/-- Block entry valley `y_j = 2 ^ (c.a j) * c.w j - 1` of an `m`-circuit `c`. -/
def valleyW23 {m : ℕ} (c : W23GeneralMCircuitPos m) (j : Fin m) : ℕ :=
  2 ^ c.a j * c.w j - 1

private lemma valleyW23_odd {m : ℕ} (c : W23GeneralMCircuitPos m) (j : Fin m) :
    valleyW23 c j % 2 = 1 := by
  unfold valleyW23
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

private lemma valleyW23_eq {m : ℕ} (c : W23GeneralMCircuitPos m) (j : Fin m) :
    have hm0 : 0 < m := by have := c.hm; omega
    valleyW23 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j) =
      3 ^ c.a j * valleyW23 c j + (3 ^ c.a j - 2 ^ c.a j) := by
  have hm0 : 0 < m := by have := c.hm; omega
  dsimp only
  unfold valleyW23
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

private lemma oddPartW23_mul_two_pow (k : ℕ) {z : ℕ} (hz : z % 2 = 1) :
    oddPartW23 (2 ^ k * z) = z := by
  induction k with
  | zero =>
      rw [pow_zero, one_mul]
      unfold oddPartW23
      have hne : z ≠ 0 := by omega
      have hno : ¬ z % 2 = 0 := by omega
      simp [hne, hno]
  | succ k ih =>
      rw [pow_succ', mul_assoc]
      have hne : 2 * (2 ^ k * z) ≠ 0 := by
        have hz0 : 0 < z := by omega
        positivity
      have hev : (2 * (2 ^ k * z)) % 2 = 0 := by omega
      conv_lhs => unfold oddPartW23
      simp only [hne, hev, ↓reduceDIte, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ih

private lemma divTwoFuelW23_eq_oddPartW23 (fuel : ℕ) : ∀ x : ℕ,
    divTwoFuelW23 fuel x % 2 = 1 → divTwoFuelW23 fuel x = oddPartW23 x := by
  induction fuel with
  | zero =>
      intro x hx
      dsimp only [divTwoFuelW23] at hx ⊢
      unfold oddPartW23
      have hne : x ≠ 0 := by omega
      have hno : ¬ x % 2 = 0 := by omega
      simp [hne, hno]
  | succ fuel ih =>
      intro x hx
      dsimp only [divTwoFuelW23] at hx ⊢
      by_cases hev : x % 2 = 0
      · simp only [hev, ↓reduceIte] at hx ⊢
        have hne : x ≠ 0 := by
          intro h0; subst h0
          have hz : ∀ f : ℕ, divTwoFuelW23 f 0 = 0 := fun f => by
            induction f with
            | zero => rfl
            | succ f ihf => simp [divTwoFuelW23, ihf]
          rw [Nat.zero_div, hz] at hx; omega
        conv_rhs => unfold oddPartW23
        simp only [hne, hev, ↓reduceDIte, ↓reduceIte]
        exact ih (x / 2) hx
      · simp only [hev, ↓reduceIte] at hx ⊢
        have hne : x ≠ 0 := by omega
        conv_rhs => unfold oddPartW23
        simp only [hne, hev, ↓reduceDIte, ↓reduceIte]

private lemma dropsBelowAuxW23_sound (n : ℕ) : ∀ steps cur : ℕ,
    dropsBelowAuxW23 n steps cur = true → ∃ k ≤ steps, syrStepW23^[k] cur < n := by
  intro steps; induction steps with
  | zero =>
      intro cur h
      simp only [dropsBelowAuxW23, decide_eq_true_eq] at h
      exact ⟨0, le_rfl, h⟩
  | succ steps ih =>
      intro cur h
      dsimp only [dropsBelowAuxW23] at h
      by_cases hlt : cur < n
      · exact ⟨0, Nat.zero_le _, hlt⟩
      · simp only [hlt, ↓reduceIte] at h
        by_cases hodd : (divTwoFuelW23 16 (3 * cur + 1) % 2 == 1) = true
        · simp only [hodd, ↓reduceIte] at h
          have hodd' : divTwoFuelW23 16 (3 * cur + 1) % 2 = 1 := by simpa using hodd
          have heq : divTwoFuelW23 16 (3 * cur + 1) = syrStepW23 cur :=
            divTwoFuelW23_eq_oddPartW23 16 (3 * cur + 1) hodd'
          obtain ⟨k, hk, hlt'⟩ := ih (divTwoFuelW23 16 (3 * cur + 1)) h
          rw [heq] at hlt'
          exact ⟨k + 1, by omega, by simpa [Function.iterate_succ_apply] using hlt'⟩
        · simp only [hodd] at h; contradiction

private lemma checkOddRangeDropW23_sound {start count maxSteps : ℕ}
    (hcert : checkOddRangeDropW23 start count maxSteps = true) :
    ∀ k < count, ∃ t ≤ maxSteps, syrStepW23^[t] (2 * (start + k) + 3) < 2 * (start + k) + 3 := by
  intro k hk
  unfold checkOddRangeDropW23 at hcert
  rw [List.all_eq_true] at hcert
  have hmem : k ∈ List.range count := List.mem_range.mpr hk
  exact dropsBelowAuxW23_sound _ maxSteps _ (hcert k hmem)

/-- **EXACT SYRACUSE ORBIT EMBEDDING FOR ANY `m`-CIRCUIT**:
Every `W23GeneralMCircuitPos m` embeds faithfully into `syrStepW23` with strictly increasing ascent states,
so the minimum block valley `y_min := min_j valleyW23 c j` satisfies `∀ k : ℕ, y_min ≤ syrStepW23^[k] y_min`
AND (for nontrivial circuits) `3 ≤ y_min`! -/
private lemma mcircuit_ymin_syracuse_invariant_w23 {m : ℕ} (c : W23GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW23 c) :
    ∃ j_min : Fin m, 3 ≤ valleyW23 c j_min ∧ valleyW23 c j_min % 2 = 1 ∧
      (∀ j : Fin m, valleyW23 c j_min ≤ valleyW23 c j) ∧
      (∀ k : ℕ, valleyW23 c j_min ≤ syrStepW23^[k] (valleyW23 c j_min)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hw_pos : ∀ j : Fin m, 1 ≤ c.w j := fun j => by have := c.hw_odd j; omega
  -- Define intermediate odd states `orbitState j t := 3^t * 2^(c.a j - t) * c.w j - 1` for `t < c.a j`!
  let orbitState : Fin m → ℕ → ℕ := fun j t => 3 ^ t * 2 ^ (c.a j - t) * c.w j - 1
  have horb0 : ∀ j : Fin m, orbitState j 0 = valleyW23 c j := fun j => by
    dsimp only [orbitState, valleyW23]; rw [pow_zero, one_mul, Nat.sub_zero]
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
  have horb_ge_y : ∀ (j : Fin m) {t : ℕ}, t < c.a j → valleyW23 c j ≤ orbitState j t := by
    intro j t ht
    have hle : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by decide) t
    have hprod : 2 ^ c.a j * c.w j ≤ 3 ^ t * 2 ^ (c.a j - t) * c.w j := by
      rw [show 2 ^ c.a j = 2 ^ t * 2 ^ (c.a j - t) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      exact Nat.mul_le_mul_right (c.w j) (Nat.mul_le_mul_right _ hle)
    dsimp only [orbitState, valleyW23]; omega
  have horb_step_inner : ∀ (j : Fin m) {t : ℕ}, t + 1 < c.a j →
      syrStepW23 (orbitState j t) = orbitState j (t + 1) := by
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
    unfold syrStepW23; rw [heq3]; exact oddPartW23_mul_two_pow 1 hodd'
  have horb_step_end : ∀ (j : Fin m),
      syrStepW23 (orbitState j (c.a j - 1)) = valleyW23 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ := by
    intro j
    have haj := c.ha_pos j
    have hsub1 : c.a j - (c.a j - 1) = 1 := by omega
    have h3a : 3 ^ c.a j = 3 * 3 ^ (c.a j - 1) := by rw [← pow_succ', Nat.sub_add_cancel haj]
    have h3w : 3 * (3 ^ (c.a j - 1) * 2 ^ (c.a j - (c.a j - 1)) * c.w j) = 2 * (3 ^ c.a j * c.w j) := by
      rw [hsub1, pow_one, h3a]; ring
    obtain ⟨hge2, _⟩ := horb_even_pos j (by omega : c.a j - 1 < c.a j)
    have hst := c.hstep j
    have heq3 : 3 * orbitState j (c.a j - 1) + 1 =
        2 ^ (c.d j + 1) * valleyW23 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ := by
      dsimp only [orbitState, valleyW23]
      have h3w_pos : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) (hw_pos j)
      rw [pow_succ', show 2 * 2 ^ c.d j * (2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1) =
          2 * (2 ^ c.d j * (2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1)) by ring, ← hst]
      omega
    unfold syrStepW23; rw [heq3]
    exact oddPartW23_mul_two_pow (c.d j + 1) (valleyW23_odd c _)
  -- Pick minimum `j_min` of `valleyW23 c`: prove `3 ≤ valleyW23 c j_min` AND orbit invariance!
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ (valleyW23 c) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  have hmin_all : ∀ j : Fin m, valleyW23 c j_min ≤ valleyW23 c j := fun j => hj_min j (Finset.mem_univ j)
  have hge3 : 3 ≤ valleyW23 c j_min := by
    have hodd := valleyW23_odd c j_min
    by_contra hlt; push Not at hlt
    have hy1 : valleyW23 c j_min = 1 := by omega
    have hstep1 : ∀ j : Fin m, valleyW23 c j = 1 → valleyW23 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ = 1 := by
      intro j hj1
      have h2w : 2 ^ c.a j * c.w j = 2 := by
        unfold valleyW23 at hj1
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
      have hyn := valleyW23_odd c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩
      unfold valleyW23 at hyn ⊢
      have hyn1 : 1 ≤ 2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1 := by omega
      have hst' : 2 ^ c.d j * (2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1) = 2 := by
        simpa using hst.symm
      nlinarith only [hst', hd1, hyn1]
    have hall1 : ∀ k : ℕ, valleyW23 c ⟨(j_min.1 + k) % m, Nat.mod_lt _ hm0⟩ = 1 := fun k => by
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
    unfold valleyW23 at hreach
    have hpos : 1 ≤ 2 ^ c.a j_nt * c.w j_nt := Nat.mul_pos (by positivity) (hw_pos j_nt)
    omega
  have horb_mem : ∀ k : ℕ, ∃ (j : Fin m) (t : ℕ), t < c.a j ∧ syrStepW23^[k] (valleyW23 c j_min) = orbitState j t := by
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
  refine ⟨j_min, hge3, valleyW23_odd c j_min, hmin_all, fun k => ?_⟩
  obtain ⟨j, t, ht, heqk⟩ := horb_mem k
  rw [heqk]
  exact le_trans (hmin_all j) (horb_ge_y j ht)

/-- **UNIVERSAL PURE-`ℕ` `Y`-FLOOR PRODUCT IDENTITY (`∀ Y ≥ 1, ∀ a ≥ 1`)**:
`Y ^ (a - 1) * (Y * 3 ^ a + (3 ^ a - 2 ^ a)) ≤ (3 * Y + 1) ^ a`! -/
private lemma Y_pow_three_sub_two_le_w23 (Y : ℕ) : ∀ a : ℕ, 1 ≤ a →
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
private lemma mcircuit_Y_floor_product_bound_w23 {m Y : ℕ} (c : W23GeneralMCircuitPos m)
    (hY : ∀ j : Fin m, Y ≤ valleyW23 c j) :
    Y ^ (∑ j : Fin m, c.a j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j)) ≤
      (3 * Y + 1) ^ (∑ j : Fin m, c.a j) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hblk : ∀ j : Fin m,
      Y ^ (c.a j) * (valleyW23 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j)) ≤
        (3 * Y + 1) ^ (c.a j) * valleyW23 c j := by
    intro j
    have heq := valleyW23_eq c j
    dsimp only at heq
    have hYj := hY j
    have h1 : Y * (valleyW23 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j)) ≤
        valleyW23 c j * (Y * 3 ^ (c.a j) + (3 ^ (c.a j) - 2 ^ (c.a j))) := by
      rw [heq]; nlinarith
    have h2 := Y_pow_three_sub_two_le_w23 Y (c.a j) (c.ha_pos j)
    have hYa : Y ^ (c.a j) = Y ^ (c.a j - 1) * Y := by
      rw [← pow_succ, Nat.sub_add_cancel (c.ha_pos j)]
    calc Y ^ (c.a j) * (valleyW23 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j))
        = Y ^ (c.a j - 1) * (Y * (valleyW23 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j))) := by
          rw [hYa, mul_assoc]
      _ ≤ Y ^ (c.a j - 1) * (valleyW23 c j * (Y * 3 ^ (c.a j) + (3 ^ (c.a j) - 2 ^ (c.a j)))) :=
          Nat.mul_le_mul_left _ h1
      _ = (Y ^ (c.a j - 1) * (Y * 3 ^ (c.a j) + (3 ^ (c.a j) - 2 ^ (c.a j)))) * valleyW23 c j := by ring
      _ ≤ (3 * Y + 1) ^ (c.a j) * valleyW23 c j := Nat.mul_le_mul_right _ h2
  have hprod := Finset.prod_le_prod (s := Finset.univ) (fun j _ => hblk j)
  have hpy_eq : ∏ j : Fin m, valleyW23 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ = ∏ j : Fin m, valleyW23 c j :=
    Fintype.prod_bijective (fun j : Fin m => ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩)
      (rotate_bijective_w23 hm0 1) _ _ (fun _ => rfl)
  have hpy_pos : 0 < ∏ j : Fin m, valleyW23 c j :=
    Finset.prod_pos (fun j _ => by have := valleyW23_odd c j; omega)
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
  rw [hpy_eq] at hprod
  have hrew : (∏ j : Fin m, valleyW23 c j) * (Y ^ (∑ j : Fin m, c.a j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j))) ≤
      (∏ j : Fin m, valleyW23 c j) * (3 * Y + 1) ^ (∑ j : Fin m, c.a j) := by
    calc (∏ j : Fin m, valleyW23 c j) * (Y ^ (∑ j : Fin m, c.a j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j)))
        = Y ^ (∑ j : Fin m, c.a j) * ((∏ j : Fin m, valleyW23 c j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j))) := by ring
      _ ≤ (3 * Y + 1) ^ (∑ j : Fin m, c.a j) * ∏ j : Fin m, valleyW23 c j := hprod
      _ = (∏ j : Fin m, valleyW23 c j) * (3 * Y + 1) ^ (∑ j : Fin m, c.a j) := by ring
  exact Nat.le_of_mul_le_mul_left hrew hpy_pos

/-- Kernel-computable `r`-range kill verifier: checks `∀ 1 ≤ r < R0`, `2 ^ (s(r) - 1) < 3 ^ r` AND
`(3 * Y + 1) ^ r < Y ^ r * 2 ^ s(r)`, forcing `R0 ≤ K / g`! -/
def checkRRangeKillW23 (Y R0 : ℕ) : Bool :=
  (List.range R0).all (fun r =>
    r == 0 ||
    let s := 15849625 * r / 10000000 + 1
    decide (2 ^ (s - 1) < 3 ^ r ∧ (3 * Y + 1) ^ r < Y ^ r * 2 ^ s))

private lemma r_ge_of_Y_floor_and_cert_w23 {m Y R0 g : ℕ} (c : W23GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW23 c)
    (hY : ∀ j : Fin m, Y ≤ valleyW23 c j)
    (hcert : checkRRangeKillW23 Y R0 = true)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    R0 ≤ (∑ j : Fin m, c.a j) / g := by
  set K := ∑ j : Fin m, c.a j
  set S := ∑ j : Fin m, (c.a j + c.d j)
  set r := K / g
  set s := S / g
  have hK_eq : g * r = K := Nat.mul_div_cancel' hgK
  have hS_eq : g * s = S := Nat.mul_div_cancel' hgS
  obtain ⟨h3lt, _⟩ := w23_nontrivial_r_ge_five_and_bernoulli c hnt
  have hYprod := mcircuit_Y_floor_product_bound_w23 c hY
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
  unfold checkRRangeKillW23 at hcert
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
private lemma odd_drop_cert_0_15_w23 : checkOddRangeDropW23 0 15 45 = true := by decide
private lemma odd_drop_cert_15_57_w23 : checkOddRangeDropW23 15 57 45 = true := by decide
private lemma odd_drop_cert_72_120_w23 : checkOddRangeDropW23 72 120 55 = true := by decide
private lemma odd_drop_cert_192_100_w23 : checkOddRangeDropW23 192 100 55 = true := by decide
private lemma odd_drop_cert_292_100_w23 : checkOddRangeDropW23 292 100 55 = true := by decide
private lemma odd_drop_cert_392_100_w23 : checkOddRangeDropW23 392 100 55 = true := by decide
private lemma odd_drop_cert_492_103_w23 : checkOddRangeDropW23 492 103 55 = true := by decide

private lemma r_kill_cert_17_w23 : checkRRangeKillW23 33 17 = true := by decide
private lemma r_kill_cert_29_w23 : checkRRangeKillW23 147 29 = true := by decide
private lemma r_kill_cert_41_w23 : checkRRangeKillW23 387 41 = true := by decide
private lemma r_kill_cert_94_w23 : checkRRangeKillW23 1193 94 = true := by decide

/-- **THEOREM 1 (`[KO2A]`++ EXACT SYRACUSE ORBIT EMBEDDING & 4-RUNG PURE-`ℕ` `r ≥ 17 / 29 / 41 / 94` LADDER!)**:
For **EVERY `m ≥ 1`** and **EVERY** nontrivial positive `3x + 1` `m`-circuit `c` (`ZERO` Baker, `ZERO` PNT, `ZERO` `2^{71}`, `ZERO` sieves!):
1. **Exact Syracuse Orbit Invariance**: `∃ j_min : Fin m`, `3 ≤ valleyW23 c j_min`, `∀ j, valleyW23 c j_min ≤ valleyW23 c j`, and `∀ k, valleyW23 c j_min ≤ syrStepW23^[k] (valleyW23 c j_min)`;
2. **Rung 1 (`15` odd ints `3..31`)**: `∀ j, 33 ≤ valleyW23 c j` AND `∀ g ∣ gcd(S, K), 17 ≤ K / g` (`3^{17} = 129,140,163`);
3. **Rung 2 (`72` odd ints `3..145`)**: `∀ j, 147 ≤ valleyW23 c j` AND `∀ g ∣ gcd(S, K), 29 ≤ K / g` (`3^{29} = 6.86 × 10^{13}`);
4. **Rung 3 (`192` odd ints `3..385`)**: `∀ j, 387 ≤ valleyW23 c j` AND `∀ g ∣ gcd(S, K), 41 ≤ K / g` (`3^{41} = 3.65 × 10^{19}`);
5. **Rung 4 (`595` odd ints `3..1,191`)**: **`∀ j, 1193 ≤ valleyW23 c j` AND `∀ g ∣ gcd(S, K), 94 ≤ K / g` (`3^{94} = 7.07 × 10^{44}`!!)**! -/
theorem universal_exact_syracuse_embedding_and_four_rung_r_ninety_four_ladder {m : ℕ}
    (c : W23GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW23 c) :
    (∃ j_min : Fin m, 3 ≤ valleyW23 c j_min ∧ (∀ j : Fin m, valleyW23 c j_min ≤ valleyW23 c j) ∧
      (∀ k : ℕ, valleyW23 c j_min ≤ syrStepW23^[k] (valleyW23 c j_min))) ∧
    ((∀ j : Fin m, 33 ≤ valleyW23 c j) ∧
      ∀ g : ℕ, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j → 17 ≤ (∑ j : Fin m, c.a j) / g) ∧
    ((∀ j : Fin m, 147 ≤ valleyW23 c j) ∧
      ∀ g : ℕ, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j → 29 ≤ (∑ j : Fin m, c.a j) / g) ∧
    ((∀ j : Fin m, 387 ≤ valleyW23 c j) ∧
      ∀ g : ℕ, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j → 41 ≤ (∑ j : Fin m, c.a j) / g) ∧
    ((∀ j : Fin m, 1193 ≤ valleyW23 c j) ∧
      ∀ g : ℕ, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j → 94 ≤ (∑ j : Fin m, c.a j) / g) := by
  obtain ⟨j_min, hge3, hodd, hmin, hinv⟩ := mcircuit_ymin_syracuse_invariant_w23 c hnt
  have hno_drop : ∀ start count maxSteps : ℕ, checkOddRangeDropW23 start count maxSteps = true →
      2 * start + 3 ≤ valleyW23 c j_min → 2 * (start + count) + 3 ≤ valleyW23 c j_min := by
    intro start count maxSteps hcert hlo
    by_contra hlt; push Not at hlt
    set k := (valleyW23 c j_min - (2 * start + 3)) / 2
    have hk_lt : k < count := by omega
    have hy_eq : valleyW23 c j_min = 2 * (start + k) + 3 := by omega
    obtain ⟨t, _, ht_lt⟩ := checkOddRangeDropW23_sound hcert k hk_lt
    rw [← hy_eq] at ht_lt
    exact Nat.not_lt_of_ge (hinv t) ht_lt
  have h33_min : 33 ≤ valleyW23 c j_min := hno_drop 0 15 45 odd_drop_cert_0_15_w23 hge3
  have h147_min : 147 ≤ valleyW23 c j_min := hno_drop 15 57 45 odd_drop_cert_15_57_w23 h33_min
  have h387_min : 387 ≤ valleyW23 c j_min := hno_drop 72 120 55 odd_drop_cert_72_120_w23 h147_min
  have h587_min : 587 ≤ valleyW23 c j_min := hno_drop 192 100 55 odd_drop_cert_192_100_w23 h387_min
  have h787_min : 787 ≤ valleyW23 c j_min := hno_drop 292 100 55 odd_drop_cert_292_100_w23 h587_min
  have h987_min : 987 ≤ valleyW23 c j_min := hno_drop 392 100 55 odd_drop_cert_392_100_w23 h787_min
  have h1193_min : 1193 ≤ valleyW23 c j_min := hno_drop 492 103 55 odd_drop_cert_492_103_w23 h987_min
  have h33 : ∀ j : Fin m, 33 ≤ valleyW23 c j := fun j => le_trans h33_min (hmin j)
  have h147 : ∀ j : Fin m, 147 ≤ valleyW23 c j := fun j => le_trans h147_min (hmin j)
  have h387 : ∀ j : Fin m, 387 ≤ valleyW23 c j := fun j => le_trans h387_min (hmin j)
  have h1193 : ∀ j : Fin m, 1193 ≤ valleyW23 c j := fun j => le_trans h1193_min (hmin j)
  exact ⟨⟨j_min, hge3, hmin, hinv⟩,
    ⟨h33, fun _ hgS hgK => r_ge_of_Y_floor_and_cert_w23 c hnt h33 r_kill_cert_17_w23 hgS hgK⟩,
    ⟨h147, fun _ hgS hgK => r_ge_of_Y_floor_and_cert_w23 c hnt h147 r_kill_cert_29_w23 hgS hgK⟩,
    ⟨h387, fun _ hgS hgK => r_ge_of_Y_floor_and_cert_w23 c hnt h387 r_kill_cert_41_w23 hgS hgK⟩,
    ⟨h1193, fun _ hgS hgK => r_ge_of_Y_floor_and_cert_w23 c hnt h1193 r_kill_cert_94_w23 hgS hgK⟩⟩

end ExactSyracuseEmbeddingRNinetyFourLadderAndThirteenDigitLog


/-! ### §2. Quattuordecillion (`1 ≤ m ≤ 2.28 × 10^{45}`) Zero-Exception Upgrade & ALL-`m` Self-Bootstrapped Super-Growth -/

section QuattuordecillionZeroExceptionAndSelfBootstrap

/-- Positive-slack Bernoulli log bound: `((m/g + m/3^r)^q < 2^p) ⇒ L < r * x + p / q`. -/
private lemma L_lt_rx_plus_frac_w23 {m K S g p q : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (h3lt : 3 ^ K < 2 ^ S)
    (hbern : g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K))
    (hfrac_pow : ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ (K / g)) ^ q < (2 : ℝ) ^ p) :
    Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2 <
      ((K / g : ℕ) : ℝ) * (Real.log 3 / Real.log 2) + (p : ℝ) / (q : ℝ) := by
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
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hα_pos : 0 < α := by positivity
  have hlog_α : Real.log α < ((p : ℝ) / (q : ℝ)) * Real.log 2 := by
    have hlog := Real.log_lt_log (by positivity) hfrac_pow
    rw [Real.log_pow, Real.log_pow] at hlog
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hdiv_q := div_lt_div_of_pos_right hlog hq_pos
    have hL_q : ((q : ℝ) * Real.log α) / (q : ℝ) = Real.log α := by field_simp
    have hR_q : ((p : ℝ) * Real.log 2) / (q : ℝ) = ((p : ℝ) / (q : ℝ)) * Real.log 2 := by field_simp
    rwa [hL_q, hR_q] at hdiv_q
  change (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤ (3 : ℝ) ^ r * α at hle_bernoulli
  have hlog_main := Real.log_le_log (by positivity) hle_bernoulli
  rw [Real.log_mul (by positivity) (ne_of_gt hα_pos), Real.log_pow] at hlog_main
  have hlt : Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) <
      (r : ℝ) * Real.log 3 + ((p : ℝ) / (q : ℝ)) * Real.log 2 := by linarith
  have hdiv := div_lt_div_of_pos_right hlt hlog2_pos
  have hR_eq : ((r : ℝ) * Real.log 3 + ((p : ℝ) / (q : ℝ)) * Real.log 2) / Real.log 2 =
      (r : ℝ) * (Real.log 3 / Real.log 2) + (p : ℝ) / (q : ℝ) := by field_simp
  rwa [hR_eq] at hdiv

/-- Exact self-bootstrapped Bernoulli log bound: `g < 3 ^ r ⇒ L < r * x - log(g / (2m)) / log 2`. -/
private lemma L_lt_rx_minus_log2_half_w23 {m K S g : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g)
    (h3lt : 3 ^ K < 2 ^ S)
    (hbern : g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K))
    (hg_lt_3r : g < 3 ^ (K / g)) :
    Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2 <
      ((K / g : ℕ) : ℝ) * (Real.log 3 / Real.log 2) -
        Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2 := by
  set r := K / g
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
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
  have hg_lt_r : (g : ℝ) < (3 : ℝ) ^ r := by exact_mod_cast hg_lt_3r
  have hα_lt : (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r < (2 * (m : ℝ)) / (g : ℝ) := by
    have h1 : (m : ℝ) / (3 : ℝ) ^ r < (m : ℝ) / (g : ℝ) :=
      div_lt_div_of_pos_left hm_pos hg_pos hg_lt_r
    have heq : (m : ℝ) / (g : ℝ) + (m : ℝ) / (g : ℝ) = (2 * (m : ℝ)) / (g : ℝ) := by ring
    linarith
  have hstrict : (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) < (3 : ℝ) ^ r * ((2 * (m : ℝ)) / (g : ℝ)) :=
    lt_of_le_of_lt hle_bernoulli (mul_lt_mul_of_pos_left hα_lt (by positivity))
  have hlog := Real.log_lt_log (by positivity) hstrict
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hinv : Real.log ((2 * (m : ℝ)) / (g : ℝ)) = -Real.log ((g : ℝ) / (2 * (m : ℝ))) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv] at hlog
  have hdiv := div_lt_div_of_pos_right hlog hlog2_pos
  have hR_eq : ((r : ℝ) * Real.log 3 + -Real.log ((g : ℝ) / (2 * (m : ℝ)))) / Real.log 2 =
      (r : ℝ) * (Real.log 3 / Real.log 2) - Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2 := by
    field_simp; ring
  rwa [hR_eq] at hdiv

/-- Elementary geometric-sum inequalities (`2 m < x G_m`, `2 m + 1 < x G_m` for `m ≥ 3`,
`x^(m-1) ≤ G_m`, and `G_m < (G_m - m)/(x - 1)` for `m ≥ 6`) with ZERO case splits! -/
private lemma geomSumW23_ge_pow_pred {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    x ^ (m - 1) ≤ geomSumW23 x m := by
  unfold geomSumW23
  exact Finset.single_le_sum (f := fun k => x ^ k) (fun k _ => pow_nonneg hx k)
    (Finset.mem_range.mpr (by omega))

private lemma geomSumW23_succ_mul (x : ℝ) (k : ℕ) :
    geomSumW23 x (k + 1) = 1 + x * geomSumW23 x k := by
  unfold geomSumW23
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ'])

private lemma two_mul_lt_x_geomSumW23 {m : ℕ} (hm : 2 ≤ m) :
    2 * (m : ℝ) < (Real.log 3 / Real.log 2) * geomSumW23 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w23.2.1
  induction m, hm using Nat.le_induction with
  | base =>
      have hG2 : geomSumW23 x 2 = 1 + x := by
        unfold geomSumW23; simp [Finset.sum_range_succ]
      rw [hG2]; push_cast; nlinarith
  | succ k hk ih =>
      rw [geomSumW23_succ_mul, Nat.cast_add, Nat.cast_one]
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : x * (2 * (k : ℝ)) < x * (x * geomSumW23 x k) := mul_lt_mul_of_pos_left ih (by linarith)
      nlinarith only [h1, hx_lo, hk_r]

private lemma two_mul_add_one_lt_x_geomSumW23 {m : ℕ} (hm : 3 ≤ m) :
    2 * (m : ℝ) + 1 < (Real.log 3 / Real.log 2) * geomSumW23 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w23.2.1
  induction m, hm using Nat.le_induction with
  | base =>
      have hG3 : geomSumW23 x 3 = 1 + x + x ^ 2 := by
        unfold geomSumW23; simp [Finset.sum_range_succ]
      rw [hG3]; push_cast
      have hx2 : (1054 / 665 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) 2
      nlinarith only [hx_lo, hx2]
  | succ k hk ih =>
      rw [geomSumW23_succ_mul, Nat.cast_add, Nat.cast_one]
      have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : x * (2 * (k : ℝ) + 1) < x * (x * geomSumW23 x k) := mul_lt_mul_of_pos_left ih (by linarith)
      nlinarith only [h1, hx_lo, hk_r]

private lemma geomSumW23_gt_59049_of_ge_122 {m : ℕ} (hm : 122 ≤ m) :
    (59049 : ℝ) < geomSumW23 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w23.2.1
  have hx_gt1 : 1 < x := by linarith
  have hx5 : (9 : ℝ) < x ^ 5 := by
    have h1 : (9 : ℝ) < (1054 / 665 : ℝ) ^ 5 := by norm_num
    have h2 : (1054 / 665 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) 5
    linarith
  have h25 : (59049 : ℝ) < x ^ 25 := by
    have hpow : (9 : ℝ) ^ 5 < (x ^ 5) ^ 5 := pow_lt_pow_left₀ hx5 (by norm_num) (by decide)
    rw [← pow_mul] at hpow; norm_num at hpow; exact hpow
  have hmono : x ^ 25 ≤ x ^ (m - 1) := pow_le_pow_right₀ (le_of_lt hx_gt1) (by omega)
  exact lt_of_lt_of_le h25 (le_trans hmono (geomSumW23_ge_pow_pred (by linarith) (by omega)))

private lemma geomSumW23_gt_4782969_of_ge_243 {m : ℕ} (hm : 243 ≤ m) :
    (4782969 : ℝ) < geomSumW23 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w23.2.1
  have hx_gt1 : 1 < x := by linarith
  have hx5 : (9 : ℝ) < x ^ 5 := by
    have h1 : (9 : ℝ) < (1054 / 665 : ℝ) ^ 5 := by norm_num
    have h2 : (1054 / 665 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) 5
    linarith
  have h35 : (4782969 : ℝ) < x ^ 35 := by
    have hpow : (9 : ℝ) ^ 7 < (x ^ 5) ^ 7 := pow_lt_pow_left₀ hx5 (by norm_num) (by decide)
    rw [← pow_mul] at hpow; norm_num at hpow; exact hpow
  have hmono : x ^ 35 ≤ x ^ (m - 1) := pow_le_pow_right₀ (le_of_lt hx_gt1) (by omega)
  exact lt_of_lt_of_le h35 (le_trans hmono (geomSumW23_ge_pow_pred (by linarith) (by omega)))

private lemma geomSumW23_gt_25_of_ge_6 {m : ℕ} (hm : 6 ≤ m) :
    (25 : ℝ) < geomSumW23 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w23.2.1
  have h6 : (25 : ℝ) < geomSumW23 (1054 / 665 : ℝ) 6 := by
    rw [geomSumW23_eq_div (by norm_num)]; norm_num
  have hmono_x : geomSumW23 (1054 / 665 : ℝ) 6 ≤ geomSumW23 x 6 :=
    geomSumW23_mono (by norm_num) (le_of_lt hx_lo) 6
  have hmono_m : geomSumW23 x 6 ≤ geomSumW23 x m :=
    geomSumW23_le_of_le (by linarith) hm
  linarith

private lemma geomBonusW23_gt_geomSumW23_of_ge_6 {m : ℕ} (hm : 6 ≤ m) :
    geomSumW23 (Real.log 3 / Real.log 2) m <
      (geomSumW23 (Real.log 3 / Real.log 2) m - (m : ℝ)) / ((Real.log 3 / Real.log 2) - 1) := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w23.2.1
  have hx_hi : x < (24727 : ℝ) / 15601 := log3_div_log2_ultra_sharp_bounds_w23.2.2.1
  have hxm1_pos : 0 < x - 1 := by linarith
  rw [lt_div_iff₀ hxm1_pos]
  -- Equivalent to `(m : ℝ) < (2 - x) * geomSumW23 x m`!
  suffices h : (m : ℝ) < (2 - x) * geomSumW23 x m by linarith
  induction m, hm using Nat.le_induction with
  | base =>
      have hG6 := geomSumW23_gt_25_of_ge_6 le_rfl
      push_cast; nlinarith
  | succ k hk ih =>
      rw [geomSumW23_succ_mul, Nat.cast_add, Nat.cast_one]
      have hk_r : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : x * (k : ℝ) < x * ((2 - x) * geomSumW23 x k) := mul_lt_mul_of_pos_left ih (by linarith)
      have hrew : (2 - x) * (1 + x * geomSumW23 x k) = (2 - x) + x * ((2 - x) * geomSumW23 x k) := by ring
      rw [hrew]; nlinarith only [h1, hx_lo, hx_hi, hk_r]

private lemma two_mul_lt_three_pow_w23 {r : ℕ} (hr : 1 ≤ r) : 2 * r < 3 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [pow_succ]
      omega

private lemma four_hundred_mul_lt_three_pow_w23 {r : ℕ} (hr : 8 ≤ r) : 400 * r < 3 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [pow_succ]
      omega


/-- `L ≤ r * x` for ANY `r ≥ 94` whenever `3^94 * m + m * g ≤ 3^94 * g`! -/
private lemma L_le_r_x_of_three_pow_94_w23 {m K S g : ℕ} (hm : 1 ≤ m)
    (h3lt : 3 ^ K < 2 ^ S) (hr94 : 94 ≤ K / g)
    (hbern : g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K))
    (h394 : 3 ^ 94 * m + m * g ≤ 3 ^ 94 * g) :
    Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2 ≤
      ((K / g : ℕ) : ℝ) * (Real.log 3 / Real.log 2) := by
  set r := K / g
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
    have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
    linarith
  have hg1 : 1 ≤ g := by
    by_contra h; push Not at h
    have hg0 : g = 0 := by omega
    rw [hg0, mul_zero] at h394
    have hpos : 0 < 3 ^ 94 * m := Nat.mul_pos (by positivity) (by omega)
    omega
  have h3r_ge : 3 ^ 94 ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr94
  have hm_le : m * (3 ^ r + g) ≤ g * 3 ^ r := by
    have h1 : 3 ^ 94 * (m * (3 ^ r + g)) = 3 ^ 94 * m * 3 ^ r + 3 ^ 94 * (m * g) := by ring
    have h2 : 3 ^ 94 * (m * g) ≤ (m * g) * 3 ^ r := by rw [mul_comm (m * g)]; exact Nat.mul_le_mul_right _ h3r_ge
    have h3 : (3 ^ 94 * m + m * g) * 3 ^ r ≤ (3 ^ 94 * g) * 3 ^ r := Nat.mul_le_mul_right _ h394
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

/-- Zero-big-exponent geometric lower bound: `∀ m ≥ 476, (3 : ℝ) ^ 190 < geomSumW23 x m`!
(Since `3 ^ 190 = 9 ^ 95 < (x ^ 5) ^ 95 = x ^ 475 ≤ G_m` — ZERO `norm_num` on big exponents!) -/
private lemma geomSumW23_gt_three_pow_190_of_ge_476 {m : ℕ} (hm : 476 ≤ m) :
    (3 : ℝ) ^ 190 < geomSumW23 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w23.2.1
  have hx_gt1 : 1 < x := by linarith
  have hx5 : (9 : ℝ) < x ^ 5 := by
    have h1 : (9 : ℝ) < (1054 / 665 : ℝ) ^ 5 := by norm_num
    have h2 : (1054 / 665 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) 5
    linarith
  have h390 : (3 : ℝ) ^ 190 < x ^ 475 := by
    have hpow : (9 : ℝ) ^ 95 < (x ^ 5) ^ 95 := pow_lt_pow_left₀ hx5 (by norm_num) (by decide)
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul] at hpow
    exact hpow
  have hmono : x ^ 475 ≤ x ^ (m - 1) := pow_le_pow_right₀ (le_of_lt hx_gt1) (by omega)
  exact lt_of_lt_of_le h390 (le_trans hmono (geomSumW23_ge_pow_pred (by linarith) (by omega)))

/-- Quattuordecillion upper bound `M_Q := 228 * 10 ^ 43 = 2.28 × 10^{45}` (`< (81/25 - 1/1000) * 3^94`!). -/
def mQuattuordecillionW23 : ℕ := 2280000000000000000000000000000000000000000000

private lemma mQuattuordecillion_ratio_w23 :
    (mQuattuordecillionW23 : ℝ) / (3 : ℝ) ^ 94 + (1 : ℝ) / 1000 < (81 : ℝ) / 25 := by
  have h1 : (mQuattuordecillionW23 : ℝ) * 25000 + 25 * (3 : ℝ) ^ 94 < 81000 * (3 : ℝ) ^ 94 := by
    unfold mQuattuordecillionW23; norm_num
  have hpos : (0 : ℝ) < (3 : ℝ) ^ 94 := by positivity
  rw [div_add_div _ _ (ne_of_gt hpos) (by norm_num), div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma three_pow_190_gt_1000_mQ_w23 :
    (1000 : ℝ) * (mQuattuordecillionW23 : ℝ) < (3 : ℝ) ^ 190 := by
  have h1 : (mQuattuordecillionW23 : ℝ) < 4 * (3 : ℝ) ^ 94 := by unfold mQuattuordecillionW23; norm_num
  have h2 : (4000 : ℝ) < (3 : ℝ) ^ 96 := by
    calc (4000 : ℝ) < (3 : ℝ) ^ 8 := by norm_num
      _ ≤ (3 : ℝ) ^ 96 := pow_le_pow_right₀ (by norm_num) (by decide)
  have h3 : (3 : ℝ) ^ 190 = (3 : ℝ) ^ 96 * (3 : ℝ) ^ 94 := by
    rw [show (190 : ℕ) = 96 + 94 by rfl, pow_add]
  rw [h3]; nlinarith [show (0 : ℝ) < (3 : ℝ) ^ 94 by positivity]

/-- **THEOREM 2 (QUATTUORDECILLION `2.28 × 10^{45}` ZERO-EXCEPTION ALL-`m` UPGRADE — `2.89 × 10^{42}×` PAST WAVE 22!)**:
For **EVERY `1 ≤ m ≤ 2.28 × 10^{45}`** (`mQuattuordecillionW23 = 228 * 10^{43}` blocks!),
**EVERY** completely unrestricted nontrivial positive `3x + 1` `m`-circuit `c` (ZERO topology assumptions!),
and **EVERY** `g ≥ 1` dividing `gcd(S, K)`:
**`(g : ℝ) < (Real.log 3 / Real.log 2) * geomSumW23 (Real.log 3 / Real.log 2) m`**! -/
theorem universal_quattuordecillion_zero_exception_upgrade {m : ℕ}
    (hm1 : 1 ≤ m) (hmQ : m ≤ mQuattuordecillionW23)
    (c : W23GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW23 c)
    {g : ℕ} (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    (g : ℝ) < (Real.log 3 / Real.log 2) * geomSumW23 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  set S := ∑ j : Fin m, (c.a j + c.d j)
  set r := K / g
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w23.2.1
  have hx_hi : x < (24727 : ℝ) / 15601 := log3_div_log2_ultra_sharp_bounds_w23.2.2.1
  have hx_gt1 : 1 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  obtain ⟨h3lt, hdiv⟩ := w23_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨_, hbern⟩ := hdiv hgS hgK
  have hr94 : 94 ≤ r :=
    (universal_exact_syracuse_embedding_and_four_rung_r_ninety_four_ladder c hnt).2.2.2.2.2 g hgS hgK
  have hr5 : 5 ≤ r := by omega
  have hK_eq : g * r = K := Nat.mul_div_cancel' hgK
  have hg1 : 1 ≤ g := by
    by_contra h; push Not at h
    have hg0 : g = 0 := by omega
    rw [hg0, zero_mul] at hK_eq
    have hK_pos : 0 < K := by
      have h1 : 1 ≤ c.a ⟨0, by omega⟩ := c.ha_pos _
      have h2 : c.a ⟨0, by omega⟩ ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hK_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hK_eq.symm
  have hG_nn : 0 ≤ geomSumW23 x m := geomSumW23_nonneg (by linarith) m
  by_contra hge; push Not at hge
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have hG1 : geomSumW23 x 1 = 1 := by unfold geomSumW23; simp
    rw [hG1, mul_one] at hge
    have hg2 : 2 ≤ g := by
      by_contra h; push Not at h
      have : g = 1 := by omega
      rw [this, Nat.cast_one] at hge; linarith
    have h243 : 243 * 1 + 1 * g ≤ 243 * g := by omega
    have hL_le := L_le_r_x_of_243_w23 (by decide) h3lt hr5 hbern h243
    obtain ⟨r0, _, _, _, _, htrans⟩ :=
      universal_exact_propagated_drop_bonus_all_m_circuits_w23 (δ := 0) (le_refl 0) c hnt (fun _ _ => Nat.cast_nonneg _)
    have hK_lt := htrans (geomSumW23 x 1) (by
      have h0 : expandingPrefixCountW23 (rotateMCircuitW23 c r0.1) 0 = 0 := by
        unfold expandingPrefixCountW23; simp
      rw [hG1, Fin.sum_univ_one, h0, pow_zero]) (by rw [zero_mul]; positivity)
    rw [hG1, one_mul, zero_mul, sub_zero] at hK_lt
    have : (g : ℝ) * (r : ℝ) < (r : ℝ) * x := lt_of_lt_of_le (by rwa [hK_r] at hK_lt) hL_le
    nlinarith only [this, hge, hr_pos]
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨r0, _, _, _, _, htrans⟩ :=
      universal_exact_propagated_drop_bonus_all_m_circuits_w23 (δ := 1) (by norm_num) c hnt
        (fun j _ => by exact_mod_cast c.hd_pos j)
    have hWE_le : (∑ k : Fin m, x ^ expandingPrefixCountW23 (rotateMCircuitW23 c r0.1) k) ≤ geomSumW23 x m := by
      unfold geomSumW23
      rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ k) m]
      refine Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) ?_)
      unfold expandingPrefixCountW23
      calc ((expandingSetW23 (rotateMCircuitW23 c r0.1)).filter (fun j : Fin m => j.1 < k.1)).card
          ≤ (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        _ ≤ k.1 := by
            have hinj : (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card ≤ (Finset.range k.1).card :=
              Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
                (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
                (fun i _ j _ hij => Fin.ext hij)
            simpa [Finset.card_range] using hinj
    have hK_ge_5g : 5 * (g : ℝ) ≤ (K : ℝ) := by
      have : 5 * g ≤ K := calc 5 * g = g * 5 := mul_comm _ _
        _ ≤ g * r := Nat.mul_le_mul_left g hr5
        _ = K := hK_eq
      exact_mod_cast this
    have h1W_le : 1 * geomSumW23 x m ≤ (x - 1) * (K : ℝ) := by nlinarith
    have hK_lt := htrans (geomSumW23 x m) hWE_le h1W_le
    rw [one_mul] at hK_lt
    by_cases hm394 : m < 3 ^ 94
    · -- Branch A: `2 ≤ m < 3 ^ 94` -> `3^94 * m + m * g ≤ 3^94 * g` -> `L ≤ r * x` -> contradiction!
      have h394_nat : 3 ^ 94 * m + m * g ≤ 3 ^ 94 * g := by
        by_cases hm_small : m ≤ 475
        · have h2m : 2 * (m : ℝ) < (g : ℝ) := lt_of_lt_of_le (two_mul_lt_x_geomSumW23 hm2) hge
          have h2m_nat : 2 * m ≤ g := by
            have : (2 * m : ℕ) < g := by exact_mod_cast h2m
            omega
          have h394_big : 2 * m ≤ 3 ^ 94 := by
            have : 2 * 475 ≤ 3 ^ 94 := by decide
            omega
          nlinarith
        · have hG190 : (3 : ℝ) ^ 190 < geomSumW23 x m := geomSumW23_gt_three_pow_190_of_ge_476 (by omega)
          have hg_gt : (3 : ℝ) ^ 190 < (g : ℝ) := by nlinarith
          have hg_nat : 3 ^ 190 ≤ g := by
            have : (3 ^ 190 : ℕ) < g := by exact_mod_cast hg_gt
            omega
          have hsq : 3 ^ 94 * 3 ^ 94 ≤ 3 ^ 190 := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
          have hmg : 3 ^ 94 * m ≤ g := calc 3 ^ 94 * m ≤ 3 ^ 94 * 3 ^ 94 := Nat.mul_le_mul_left _ (by omega)
            _ ≤ 3 ^ 190 := hsq
            _ ≤ g := hg_nat
          nlinarith
      have hL_le := L_le_r_x_of_three_pow_94_w23 hm1 h3lt hr94 hbern h394_nat
      have hbon_nn : 0 ≤ (geomSumW23 x m - (m : ℝ)) / (x - 1) := by
        rw [← geomBonusW23_eq_div (ne_of_gt hx_gt1)]; exact geomBonusW23_nonneg (by linarith) m
      have h1 : (K : ℝ) < geomSumW23 x m * ((r : ℝ) * x) := by
        have := mul_le_mul_of_nonneg_left hL_le hG_nn; linarith
      nlinarith
    · -- Branch B: `3^94 ≤ m ≤ mQuattuordecillionW23` -> `m/g + m/3^94 < 81/25` -> `L < r*x + 17/10` -> `-E(m)` wins!
      have hm476 : 476 ≤ m := by
        have : 476 ≤ 3 ^ 94 := by decide
        omega
      have hG190 : (3 : ℝ) ^ 190 < geomSumW23 x m := geomSumW23_gt_three_pow_190_of_ge_476 hm476
      have hm_le_mQ : (m : ℝ) ≤ (mQuattuordecillionW23 : ℝ) := by exact_mod_cast hmQ
      have h1000m_lt_G : (1000 : ℝ) * (m : ℝ) < geomSumW23 x m := by
        have := three_pow_190_gt_1000_mQ_w23
        linarith
      have hg_gt_1000m : (1000 : ℝ) * (m : ℝ) < (g : ℝ) := by nlinarith
      have hpow94 : (3 : ℝ) ^ 94 ≤ (3 : ℝ) ^ r := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr94
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
      have hα_lt : (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r < (81 : ℝ) / 25 := by
        have h1 : (m : ℝ) / (g : ℝ) < 1 / 1000 := by
          rw [div_lt_div_iff₀ hg_pos (by norm_num)]; linarith
        have h2 : (m : ℝ) / (3 : ℝ) ^ r ≤ (mQuattuordecillionW23 : ℝ) / (3 : ℝ) ^ 94 := by
          calc (m : ℝ) / (3 : ℝ) ^ r ≤ (m : ℝ) / (3 : ℝ) ^ 94 :=
                div_le_div_of_nonneg_left (le_of_lt hm_pos) (by positivity) hpow94
            _ ≤ (mQuattuordecillionW23 : ℝ) / (3 : ℝ) ^ 94 :=
                div_le_div_of_nonneg_right hm_le_mQ (by positivity)
        have h3 := mQuattuordecillion_ratio_w23
        linarith
      have hfrac_pow : ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ 10 < (2 : ℝ) ^ 17 := by
        have hpow_lt : ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ 10 < ((81 : ℝ) / 25) ^ 10 :=
          pow_lt_pow_left₀ hα_lt (by positivity) (by decide)
        have hnum : ((81 : ℝ) / 25) ^ 10 < (2 : ℝ) ^ 17 := by norm_num
        exact lt_trans hpow_lt hnum
      have hL_lt := L_lt_rx_plus_frac_w23 hm1 hg1 (by decide) h3lt hbern hfrac_pow
      have hK_lt2 : (K : ℝ) < geomSumW23 x m * ((r : ℝ) * x + (17 : ℝ) / 10) -
          (geomSumW23 x m - (m : ℝ)) / (x - 1) := by
        have hG_pos : 0 < geomSumW23 x m := lt_trans (by positivity) hG190
        have := mul_lt_mul_of_pos_left hL_lt hG_pos
        linarith
      have hmul := mul_lt_mul_of_pos_left hK_lt2 hxm1_pos
      have hdiv_c : (x - 1) * ((geomSumW23 x m - (m : ℝ)) / (x - 1)) = geomSumW23 x m - (m : ℝ) :=
        mul_div_cancel₀ _ (ne_of_gt hxm1_pos)
      have hcoeff : (1 : ℝ) / 200 < 1 - ((17 : ℝ) / 10) * (x - 1) := by linarith
      have hR_le : (x - 1) * (x * geomSumW23 x m - (g : ℝ)) * (r : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hxm1_pos) (by linarith)) (le_of_lt hr_pos)
      have hrew : (x - 1) * (geomSumW23 x m * ((r : ℝ) * x + (17 : ℝ) / 10) - (geomSumW23 x m - (m : ℝ)) / (x - 1)) -
          (x - 1) * ((g : ℝ) * (r : ℝ)) =
          (x - 1) * (x * geomSumW23 x m - (g : ℝ)) * (r : ℝ) -
            (geomSumW23 x m * (1 - ((17 : ℝ) / 10) * (x - 1)) - (m : ℝ)) := by
        rw [mul_sub, hdiv_c]; ring
      rw [hK_r] at hmul
      nlinarith only [hmul, hrew, hR_le, hcoeff, h1000m_lt_G, hm_pos]

/-- **THEOREM 3 (UNIVERSAL ALL-`m ∈ [6, 2.28 × 10^{45}]` SELF-BOOTSTRAPPED `Ω(m (log_2 3)^{2m})` SUPER-GROWTH!)**:
For **EVERY `6 ≤ m ≤ 2.28 × 10^{45}`**, completely unrestricted nontrivial `m`-circuit `c`, and every top-band
`g ∣ gcd(S, K)` (`x · G_m - 1 < g`):
1. **Automatic Exponential Self-Bootstrap**: **`g < 3 ^ (K / g)`**;
2. **Unconditional (`δ = 1`) Closed-Form `Ω(m (log_2 3)^{2m})` Kill**:
   **`(g : ℝ) * (G_m * (Real.log (g / (2 * m)) / Real.log 2) + (G_m - m) / (x - 1)) < (K : ℝ)`**;
3. **General `δ`-Drop-Amplified Super-Growth (AUTOMATIC FOR ALL `δ ≤ 80`!!)**:
   `∀ δ ≥ 1`, `(∀ j ∈ E, δ ≤ c.d j)`, `(δ ≤ 80 ∨ δ * G_m ≤ (x - 1) * K)` ⇒
   **`(g : ℝ) * (G_m * (Real.log (g / (2 * m)) / Real.log 2) + δ * ((G_m - m) / (x - 1))) < (K : ℝ)`**! -/
theorem universal_unrestricted_all_m_self_bootstrapped_super_growth_six_to_quattuordecillion {m : ℕ}
    (hm6 : 6 ≤ m) (hmQ : m ≤ mQuattuordecillionW23)
    (c : W23GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW23 c)
    {g : ℕ} (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (htop : (Real.log 3 / Real.log 2) * geomSumW23 (Real.log 3 / Real.log 2) m - 1 < (g : ℝ)) :
    let x := Real.log 3 / Real.log 2
    let K := ∑ j : Fin m, c.a j
    let G := geomSumW23 x m
    g < 3 ^ (K / g) ∧
    (g : ℝ) * (G * (Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) + (G - (m : ℝ)) / (x - 1)) < (K : ℝ) ∧
    (∀ δ : ℝ, 1 ≤ δ → (∀ j : Fin m, j ∈ expandingSetW23 c → δ ≤ (c.d j : ℝ)) →
      (δ ≤ 80 ∨ δ * G ≤ (x - 1) * (K : ℝ)) →
      (g : ℝ) * (G * (Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) + δ * ((G - (m : ℝ)) / (x - 1))) < (K : ℝ)) := by
  dsimp only
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  set S := ∑ j : Fin m, (c.a j + c.d j)
  set G := geomSumW23 x m
  set r := K / g
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w23.2.1
  have hx_hi : x < (24727 : ℝ) / 15601 := log3_div_log2_ultra_sharp_bounds_w23.2.2.1
  have hx_gt1 : 1 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  have hG_gt25 : (25 : ℝ) < G := geomSumW23_gt_25_of_ge_6 hm6
  have hG_pos : 0 < G := lt_trans (by norm_num) hG_gt25
  have hg_lt_xG : (g : ℝ) < x * G :=
    universal_quattuordecillion_zero_exception_upgrade (by omega) hmQ c hnt hgS hgK
  have hdiff_lt1 : x * G - (g : ℝ) < 1 := by linarith
  obtain ⟨h3lt, hdiv⟩ := w23_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨_, hbern⟩ := hdiv hgS hgK
  have hr94 : 94 ≤ r :=
    (universal_exact_syracuse_embedding_and_four_rung_r_ninety_four_ladder c hnt).2.2.2.2.2 g hgS hgK
  have hK_eq : g * r = K := Nat.mul_div_cancel' hgK
  have hg_gt38 : (38 : ℝ) < (g : ℝ) := by nlinarith
  have hg1 : 1 ≤ g := by
    have : (38 : ℕ) < g := by exact_mod_cast hg_gt38
    omega
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hK_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hK_eq.symm
  have hK_ge_94g : 94 * (g : ℝ) ≤ (K : ℝ) := by
    have : 94 * g ≤ K := calc 94 * g = g * 94 := mul_comm _ _
      _ ≤ g * r := Nat.mul_le_mul_left g hr94
      _ = K := hK_eq
    exact_mod_cast this
  have hmaster_δ : ∀ δ : ℝ, 0 ≤ δ → (∀ j : Fin m, j ∈ expandingSetW23 c → δ ≤ (c.d j : ℝ)) →
      δ * G ≤ (x - 1) * (K : ℝ) →
      (K : ℝ) < G * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2) -
        δ * ((G - (m : ℝ)) / (x - 1)) := by
    intro δ hδ_nn hδ hδG
    obtain ⟨r0, _, _, _, _, htrans⟩ :=
      universal_exact_propagated_drop_bonus_all_m_circuits_w23 hδ_nn c hnt hδ
    have hWE_le : (∑ k : Fin m, x ^ expandingPrefixCountW23 (rotateMCircuitW23 c r0.1) k) ≤ G := by
      dsimp only [G]; unfold geomSumW23
      rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ k) m]
      refine Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) ?_)
      unfold expandingPrefixCountW23
      calc ((expandingSetW23 (rotateMCircuitW23 c r0.1)).filter (fun j : Fin m => j.1 < k.1)).card
          ≤ (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        _ ≤ k.1 := by
            have hinj : (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card ≤ (Finset.range k.1).card :=
              Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
                (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
                (fun i _ j _ hij => Fin.ext hij)
            simpa [Finset.card_range] using hinj
    exact htrans G hWE_le hδG
  -- `g > x*G - 1 > 1.54*G` ⇒ `(x - 1) * 94 * g > 0.5849 * 94 * 1.54 * G = 84.6 * G > 80 * G`!
  have h80G_le : 80 * G ≤ (x - 1) * (K : ℝ) := by
    nlinarith only [hx_lo, hG_gt25, htop, hK_ge_94g]
  have h1G_le : 1 * G ≤ (x - 1) * (K : ℝ) := by linarith only [h80G_le, hG_pos]
  have hK_lt_1 := hmaster_δ 1 (by norm_num) (fun j _ => by exact_mod_cast c.hd_pos j) h1G_le
  rw [one_mul] at hK_lt_1
  -- STEP 1: Automatic Exponential Self-Bootstrap `g < 3 ^ r`!
  have hg_lt_3r : g < 3 ^ r := by
    by_cases hm394 : m < 3 ^ 94
    · have h394_nat : 3 ^ 94 * m + m * g ≤ 3 ^ 94 * g := by
        by_cases hm_small : m ≤ 475
        · have h2m1 : 2 * (m : ℝ) + 1 < x * G := two_mul_add_one_lt_x_geomSumW23 (by omega)
          have h2m_nat : 2 * m ≤ g := by
            have : (2 * m : ℕ) < g := by exact_mod_cast (show (2 * m : ℝ) < (g : ℝ) by linarith)
            omega
          have h394_big : 2 * m ≤ 3 ^ 94 := by
            have : 2 * 475 ≤ 3 ^ 94 := by decide
            omega
          nlinarith
        · have hG190 : (3 : ℝ) ^ 190 < G := geomSumW23_gt_three_pow_190_of_ge_476 (by omega)
          have hg_nat : 3 ^ 190 ≤ g := by
            have : (3 ^ 190 : ℕ) < g := by exact_mod_cast (show (3 : ℝ) ^ 190 < (g : ℝ) by nlinarith)
            omega
          have hsq : 3 ^ 94 * 3 ^ 94 ≤ 3 ^ 190 := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
          have hmg : 3 ^ 94 * m ≤ g := calc 3 ^ 94 * m ≤ 3 ^ 94 * 3 ^ 94 := Nat.mul_le_mul_left _ (by omega)
            _ ≤ 3 ^ 190 := hsq
            _ ≤ g := hg_nat
          nlinarith
      have hL_le := L_le_r_x_of_three_pow_94_w23 (by omega) h3lt hr94 hbern h394_nat
      have hK_lt_rx : (K : ℝ) < G * ((r : ℝ) * x) - (G - (m : ℝ)) / (x - 1) := by
        have := mul_le_mul_of_nonneg_left hL_le (le_of_lt hG_pos)
        linarith only [hK_lt_1, this]
      have hbon_gt_G : G < (G - (m : ℝ)) / (x - 1) := geomBonusW23_gt_geomSumW23_of_ge_6 hm6
      have hG_lt_r : G < (r : ℝ) := by nlinarith only [hK_lt_rx, hK_r, hdiff_lt1, hr_pos, hbon_gt_G]
      have hg_lt_2r : (g : ℝ) < 2 * (r : ℝ) := by nlinarith only [hg_lt_xG, hx_hi, hG_lt_r, hG_pos]
      have hg_lt_2r_nat : g < 2 * r := by exact_mod_cast hg_lt_2r
      exact lt_trans hg_lt_2r_nat (two_mul_lt_three_pow_w23 (by omega))
    · have hm476 : 476 ≤ m := by
        have : 476 ≤ 3 ^ 94 := by decide
        omega
      have hG190 : (3 : ℝ) ^ 190 < G := geomSumW23_gt_three_pow_190_of_ge_476 hm476
      have hm_le_mQ : (m : ℝ) ≤ (mQuattuordecillionW23 : ℝ) := by exact_mod_cast hmQ
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h1000m_lt_G : (1000 : ℝ) * (m : ℝ) < G := by
        have := three_pow_190_gt_1000_mQ_w23; linarith
      have hg_gt_1000m : (1000 : ℝ) * (m : ℝ) < (g : ℝ) := by
        nlinarith only [htop, hx_lo, hG_gt25, h1000m_lt_G]
      have hpow94 : (3 : ℝ) ^ 94 ≤ (3 : ℝ) ^ r := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr94
      have hα_lt : (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r < (81 : ℝ) / 25 := by
        have h1 : (m : ℝ) / (g : ℝ) < 1 / 1000 := by
          rw [div_lt_div_iff₀ hg_pos (by norm_num)]; linarith
        have h2 : (m : ℝ) / (3 : ℝ) ^ r ≤ (mQuattuordecillionW23 : ℝ) / (3 : ℝ) ^ 94 := by
          calc (m : ℝ) / (3 : ℝ) ^ r ≤ (m : ℝ) / (3 : ℝ) ^ 94 :=
                div_le_div_of_nonneg_left (le_of_lt hm_pos) (by positivity) hpow94
            _ ≤ (mQuattuordecillionW23 : ℝ) / (3 : ℝ) ^ 94 :=
                div_le_div_of_nonneg_right hm_le_mQ (by positivity)
        have h3 := mQuattuordecillion_ratio_w23
        linarith
      have hfrac_pow : ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ 10 < (2 : ℝ) ^ 17 := by
        have hpow_lt : ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ 10 < ((81 : ℝ) / 25) ^ 10 :=
          pow_lt_pow_left₀ hα_lt (by positivity) (by decide)
        have hnum : ((81 : ℝ) / 25) ^ 10 < (2 : ℝ) ^ 17 := by norm_num
        exact lt_trans hpow_lt hnum
      have hL_lt := L_lt_rx_plus_frac_w23 (by omega) hg1 (by decide) h3lt hbern hfrac_pow
      have hK_lt2 : (K : ℝ) < G * ((r : ℝ) * x + (17 : ℝ) / 10) - (G - (m : ℝ)) / (x - 1) := by
        have := mul_lt_mul_of_pos_left hL_lt hG_pos; linarith
      have hmul := mul_lt_mul_of_pos_left hK_lt2 hxm1_pos
      have hdiv_c : (x - 1) * ((G - (m : ℝ)) / (x - 1)) = G - (m : ℝ) :=
        mul_div_cancel₀ _ (ne_of_gt hxm1_pos)
      have hrew : (x - 1) * (G * ((r : ℝ) * x + (17 : ℝ) / 10) - (G - (m : ℝ)) / (x - 1)) -
          (x - 1) * ((g : ℝ) * (r : ℝ)) =
          (x - 1) * (x * G - (g : ℝ)) * (r : ℝ) - (G * (1 - ((17 : ℝ) / 10) * (x - 1)) - (m : ℝ)) := by
        rw [mul_sub, hdiv_c]; ring
      rw [hK_r] at hmul
      have h1_r : (x - 1) * (x * G - (g : ℝ)) * (r : ℝ) < (x - 1) * (r : ℝ) := by
        have h := mul_lt_mul_of_pos_left hdiff_lt1 hxm1_pos
        rw [mul_one] at h; exact mul_lt_mul_of_pos_right h hr_pos
      have hcoeff : (1 : ℝ) / 200 < 1 - ((17 : ℝ) / 10) * (x - 1) := by linarith only [hx_hi]
      have hG_div200 : G < 200 * (r : ℝ) := by
        nlinarith only [hmul, hrew, h1_r, hcoeff, h1000m_lt_G, hm_pos, hx_hi]
      have hg_lt_400r : (g : ℝ) < 400 * (r : ℝ) := by nlinarith only [hg_lt_xG, hx_hi, hG_div200, hG_pos]
      have hg_lt_400r_nat : g < 400 * r := by exact_mod_cast hg_lt_400r
      exact lt_trans hg_lt_400r_nat (four_hundred_mul_lt_three_pow_w23 (by omega))
  -- STEP 2: Exact Bernoulli super-growth for ANY `δ` (automatic `∀ δ ≤ 80`!)!
  have hL_boot := L_lt_rx_minus_log2_half_w23 (m := m) (by omega) hg1 h3lt hbern hg_lt_3r
  have hstep2 : ∀ δ : ℝ, 1 ≤ δ → (∀ j : Fin m, j ∈ expandingSetW23 c → δ ≤ (c.d j : ℝ)) →
      (δ ≤ 80 ∨ δ * G ≤ (x - 1) * (K : ℝ)) →
      (g : ℝ) * (G * (Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) + δ * ((G - (m : ℝ)) / (x - 1))) < (K : ℝ) := by
    intro δ hδ1 hδ hδ_or
    have hδG : δ * G ≤ (x - 1) * (K : ℝ) := by
      rcases hδ_or with hle80 | hdirect
      · nlinarith only [hle80, h80G_le, hG_pos]
      · exact hdirect
    have hK_lt_δ := hmaster_δ δ (by linarith only [hδ1]) hδ hδG
    have hK_boot : (g : ℝ) * (r : ℝ) < x * G * (r : ℝ) - G * (Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) -
        δ * ((G - (m : ℝ)) / (x - 1)) := by
      have hmul_L := mul_lt_mul_of_pos_left hL_boot hG_pos
      have hrew_L : G * ((r : ℝ) * x - Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) =
          x * G * (r : ℝ) - G * (Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) := by ring
      rw [hrew_L] at hmul_L
      linarith only [hK_lt_δ, hK_r, hmul_L]
    have hxr : (x * G - (g : ℝ)) * (r : ℝ) < (r : ℝ) := by nlinarith only [hdiff_lt1, hr_pos]
    have hlt_r : G * (Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) + δ * ((G - (m : ℝ)) / (x - 1)) < (r : ℝ) := by
      have hxr' : x * G * (r : ℝ) - (g : ℝ) * (r : ℝ) < (r : ℝ) := by linarith only [hxr]
      linarith only [hK_boot, hxr']
    have hmul_g := mul_lt_mul_of_pos_left hlt_r hg_pos
    linarith only [hmul_g, hK_r]
  have hδ1_res := hstep2 1 le_rfl (fun j _ => by exact_mod_cast c.hd_pos j) (Or.inl (by norm_num))
  rw [one_mul] at hδ1_res
  exact ⟨hg_lt_3r, hδ1_res, hstep2⟩

end QuattuordecillionZeroExceptionAndSelfBootstrap


/-! ### §3. COMPLETELY UNRESTRICTED `7.68 QUINTILLION` (`6.62Q` Unconditional!) & `28.91 TRILLION` `E ≤ 1` Kills (`[KO2A]` + `[KP2A]`++) -/

section SixQuintillionUnrestrictedAndTwentyEightTrillionEOneKills

/-- **SINGLE-BRANCH** (`r ≥ 94`!) propagated-bonus kill helper (ZERO 2-branch split needed since `m / 3^94 < 1 / 10^12`!). -/
private lemma single_branch_r94_propagated_bonus_kill_w23
    {m g p q Rmax : ℕ} {W Wlo Whi E_bon Elo δ xhi : ℝ}
    (c : W23GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW23 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq : 1 ≤ q) (hδ_nn : 0 ≤ δ) (hWlo_pos : 0 < Wlo) (hW_lo : Wlo ≤ W) (hW_hi : W ≤ Whi)
    (hElo_nn : 0 ≤ Elo) (hE_lo : Elo ≤ E_bon)
    (hx_hi : Real.log 3 / Real.log 2 < xhi)
    (hK_lt : ((∑ j : Fin m, c.a j : ℕ) : ℝ) <
      W * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ (∑ j : Fin m, c.a j) /
        (2 : ℝ) ^ (∑ j : Fin m, (c.a j + c.d j)))) / Real.log 2) - δ * E_bon)
    (hm_tiny : (m : ℝ) * 10 ^ 12 ≤ (3 : ℝ) ^ 94)
    (ha : (((m : ℝ) / (g : ℝ) + (1 : ℝ) / 10 ^ 12) ^ q) * (2 : ℝ) ^ p < 1)
    (hb : (xhi * Whi - (g : ℝ)) * (Rmax : ℝ) ≤ Wlo * ((p : ℝ) / (q : ℝ)) + δ * Elo) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set K := ∑ j : Fin m, c.a j
  set r := K / g
  have hr94 : 94 ≤ r :=
    (universal_exact_syracuse_embedding_and_four_rung_r_ninety_four_ladder c hnt).2.2.2.2.2 g hgS hgK
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hxW_lt : (Real.log 3 / Real.log 2) * W ≤ xhi * Whi :=
    mul_le_mul (le_of_lt hx_hi) hW_hi (le_of_lt hW_pos) (by linarith [log3_div_log2_ultra_sharp_bounds_w23.1])
  have hδE_le : δ * Elo ≤ δ * E_bon := mul_le_mul_of_nonneg_left hE_lo hδ_nn
  have hδElo_nn : 0 ≤ δ * Elo := mul_nonneg hδ_nn hElo_nn
  by_contra hlt; push Not at hlt
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hpow94 : (3 : ℝ) ^ 94 ≤ (3 : ℝ) ^ r := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr94
  have hm_3r : (m : ℝ) / (3 : ℝ) ^ r ≤ (1 : ℝ) / 10 ^ 12 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (m : ℝ) * 10 ^ 12 ≤ (3 : ℝ) ^ r := le_trans hm_tiny hpow94
    linarith
  have hα_le : (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r ≤ (m : ℝ) / (g : ℝ) + (1 : ℝ) / 10 ^ 12 := by linarith
  have hα_nn : (0 : ℝ) ≤ (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r := by positivity
  have hfp : (((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ q) * (2 : ℝ) ^ p < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα_nn hα_le q) (by positivity)) ha
  have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w23 c hnt hgS hgK hq hW_pos hK_lt hfp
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

/-- Single-branch unrestricted General-`m` kill wrapper (`r ≥ 94`, `x_hi = 301994/190537`!). -/
private lemma general_m_r94_kill_w23 {m g p q Rmax : ℕ} {δ : ℝ}
    (c : W23GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW23 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq : 1 ≤ q) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW23 c → δ ≤ (c.d j : ℝ))
    (hwk : δ * geomSumW23 (301994 / 190537 : ℝ) m ≤ 94 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (hm_tiny : (m : ℝ) * 10 ^ 12 ≤ (3 : ℝ) ^ 94)
    (ha : (((m : ℝ) / (g : ℝ) + (1 : ℝ) / 10 ^ 12) ^ q) * (2 : ℝ) ^ p < 1)
    (hb : ((301994 / 190537 : ℝ) * geomSumW23 (301994 / 190537 : ℝ) m - (g : ℝ)) * (Rmax : ℝ) ≤
      geomSumW23 (1054 / 665 : ℝ) m * ((p : ℝ) / (q : ℝ)) + δ * geomBonusW23 (1054 / 665 : ℝ) m) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w23.2.1
  have hx_hi := log3_div_log2_thirteen_digit_upper_w23
  have hx_gt1 : 1 < x := by linarith
  have hr94 : 94 ≤ K / g :=
    (universal_exact_syracuse_embedding_and_four_rung_r_ninety_four_ladder c hnt).2.2.2.2.2 g hgS hgK
  obtain ⟨r0, _, _, _, _, htrans⟩ :=
    universal_exact_propagated_drop_bonus_all_m_circuits_w23 hδ_nn c hnt hδ
  have hWE_le : (∑ k : Fin m, x ^ expandingPrefixCountW23 (rotateMCircuitW23 c r0.1) k) ≤ geomSumW23 x m := by
    unfold geomSumW23
    rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ k) m]
    refine Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) ?_)
    unfold expandingPrefixCountW23
    calc ((expandingSetW23 (rotateMCircuitW23 c r0.1)).filter (fun j : Fin m => j.1 < k.1)).card
        ≤ (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ ≤ k.1 := by
          have hinj : (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card ≤ (Finset.range k.1).card :=
            Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
              (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
              (fun i _ j _ hij => Fin.ext hij)
          simpa [Finset.card_range] using hinj
  have hW_lo := geomSumW23_mono (by norm_num) (le_of_lt hx_lo) m
  have hW_hi := geomSumW23_mono (by linarith) (le_of_lt hx_hi) m
  have hWlo_pos : 0 < geomSumW23 (1054 / 665 : ℝ) m := by
    have h1 : (m : ℝ) ≤ geomSumW23 (1054 / 665 : ℝ) m := by
      unfold geomSumW23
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
  have hδW_le : δ * geomSumW23 x m ≤ (x - 1) * (K : ℝ) := by
    calc δ * geomSumW23 x m ≤ δ * geomSumW23 (301994 / 190537 : ℝ) m := mul_le_mul_of_nonneg_left hW_hi hδ_nn
      _ ≤ 94 * ((1054 / 665 : ℝ) - 1) * (g : ℝ) := hwk
      _ = ((1054 / 665 : ℝ) - 1) * (94 * (g : ℝ)) := by ring
      _ ≤ (x - 1) * (K : ℝ) := mul_le_mul (by linarith) hK_ge_94g (by positivity) (by linarith)
  have hK_lt := htrans (geomSumW23 x m) hWE_le hδW_le
  rw [← geomBonusW23_eq_div (ne_of_gt hx_gt1) m] at hK_lt
  exact single_branch_r94_propagated_bonus_kill_w23 c hnt hgS hgK hq hδ_nn hWlo_pos hW_lo hW_hi
    (geomBonusW23_nonneg (by norm_num) m)
    (geomBonusW23_mono (by norm_num) (le_of_lt hx_lo) m) hx_hi hK_lt hm_tiny ha hb

/-- **THEOREM 4 (`[KO2A]` + `[KP2A]` CRUSHED `38,000×` — COMPLETELY UNRESTRICTED `7.68 QUINTILLION` ODD-STEP KILLS!!)**:
ZERO topology assumptions, ZERO Baker, ZERO Sieves, ZERO Floors!
1. `Gen(20, g = 27,116)`: `1,867,185 ≤ K / 27,116` (`K > 50,630,561,344` — `50.63B`, `[KO2A]`);
2. `Gen(24, g = 171,135)`: `3,794,747 ≤ K / 171,135` (`K > 649,413,856,710` — `649.41B`);
3. `Gen(26, g = 429,914)`: `10,255,997 ≤ K / 429,914` (`K > 4,409,196,264,344` — `4.41 TRILLION`, `[KP2A]`);
4. `Gen(28, g = 1,079,994)`: `15,705,011 ≤ K / 1,079,994` (`K > 16,961,316,569,940` — `16.96 TRILLION`, `[KP2A]`);
5. `Gen(30, g = 2,713,065)`: `63,504,156 ≤ K / 2,713,065` (`K > 172,290,900,285,075` — `172.29 TRILLION`, BEATS `[KP2A]`!);
6. **`Gen(32, g = 6,815,512)`: `154,121,278 ≤ K / 6,815,512` (`K > 1,050,415,412,848,824` — `1.050 QUADRILLION`!!)**;
7. **`Gen(33, g = 10,802,333)`: `352,844,268 ≤ K / 10,802,333` (`K > 3,811,541,269,274,911` — `3.812 QUADRILLION`!!)**;
8. **`Gen(35, g = 27,136,612)`: `243,946,150,322 ≤ K / 27,136,612` (`K > 6,619,872,030,154,652,452` — `6.620 QUINTILLION` UNCONDITIONAL!!)**;
9. **`Gen(36, g = 43,010,514)`: `149,975,507,525 ≤ K / 43,010,514` (`K > 6,450,523,666,018,107,336` — `6.451 QUINTILLION` UNCONDITIONAL!!)**;
10. **`Gen(35, g = 27,136,612, δ = 3)`: `283,168,032,818 ≤ K / 27,136,612` (`K > 7,684,221,037,358,196,004` — `7.684 QUINTILLION`!!)**! -/
theorem universal_unrestricted_general_m_six_quintillion_kills :
    (∀ c : W23GeneralMCircuitPos 20, IsNontrivialMCircuitW23 c →
      27116 ∣ ∑ j : Fin 20, (c.a j + c.d j) → 27116 ∣ ∑ j : Fin 20, c.a j → 1867185 ≤ (∑ j : Fin 20, c.a j) / 27116) ∧
    (∀ c : W23GeneralMCircuitPos 24, IsNontrivialMCircuitW23 c →
      171135 ∣ ∑ j : Fin 24, (c.a j + c.d j) → 171135 ∣ ∑ j : Fin 24, c.a j → 3794747 ≤ (∑ j : Fin 24, c.a j) / 171135) ∧
    (∀ c : W23GeneralMCircuitPos 26, IsNontrivialMCircuitW23 c →
      429914 ∣ ∑ j : Fin 26, (c.a j + c.d j) → 429914 ∣ ∑ j : Fin 26, c.a j → 10255997 ≤ (∑ j : Fin 26, c.a j) / 429914) ∧
    (∀ c : W23GeneralMCircuitPos 28, IsNontrivialMCircuitW23 c →
      1079994 ∣ ∑ j : Fin 28, (c.a j + c.d j) → 1079994 ∣ ∑ j : Fin 28, c.a j → 15705011 ≤ (∑ j : Fin 28, c.a j) / 1079994) ∧
    (∀ c : W23GeneralMCircuitPos 30, IsNontrivialMCircuitW23 c →
      2713065 ∣ ∑ j : Fin 30, (c.a j + c.d j) → 2713065 ∣ ∑ j : Fin 30, c.a j → 63504156 ≤ (∑ j : Fin 30, c.a j) / 2713065) ∧
    (∀ c : W23GeneralMCircuitPos 32, IsNontrivialMCircuitW23 c →
      6815512 ∣ ∑ j : Fin 32, (c.a j + c.d j) → 6815512 ∣ ∑ j : Fin 32, c.a j → 154121278 ≤ (∑ j : Fin 32, c.a j) / 6815512) ∧
    (∀ c : W23GeneralMCircuitPos 33, IsNontrivialMCircuitW23 c →
      10802333 ∣ ∑ j : Fin 33, (c.a j + c.d j) → 10802333 ∣ ∑ j : Fin 33, c.a j → 352844268 ≤ (∑ j : Fin 33, c.a j) / 10802333) ∧
    (∀ c : W23GeneralMCircuitPos 35, IsNontrivialMCircuitW23 c →
      27136612 ∣ ∑ j : Fin 35, (c.a j + c.d j) → 27136612 ∣ ∑ j : Fin 35, c.a j → 243946150322 ≤ (∑ j : Fin 35, c.a j) / 27136612) ∧
    (∀ c : W23GeneralMCircuitPos 36, IsNontrivialMCircuitW23 c →
      43010514 ∣ ∑ j : Fin 36, (c.a j + c.d j) → 43010514 ∣ ∑ j : Fin 36, c.a j → 149975507525 ≤ (∑ j : Fin 36, c.a j) / 43010514) ∧
    (∀ c : W23GeneralMCircuitPos 35, IsNontrivialMCircuitW23 c →
      (∀ j : Fin 35, j ∈ expandingSetW23 c → 3 ≤ c.d j) →
      27136612 ∣ ∑ j : Fin 35, (c.a j + c.d j) → 27136612 ∣ ∑ j : Fin 35, c.a j → 283168032818 ≤ (∑ j : Fin 35, c.a j) / 27136612) := by
  have hne_lo : (1054 / 665 : ℝ) ≠ 1 := by norm_num
  have hne_hi : (301994 / 190537 : ℝ) ≠ 1 := by norm_num
  have hδ1 : ∀ {m : ℕ} (c : W23GeneralMCircuitPos m),
      ∀ j : Fin m, j ∈ expandingSetW23 c → (1 : ℝ) ≤ (c.d j : ℝ) := fun c j _ => by exact_mod_cast c.hd_pos j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w23 (p := 52) (q := 5) (Rmax := 1867184) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW23_eq_div hne_hi]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW23_eq_div hne_lo, geomSumW23_eq_div hne_hi, geomSumW23_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w23 (p := 179) (q := 14) (Rmax := 3794746) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW23_eq_div hne_hi]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW23_eq_div hne_lo, geomSumW23_eq_div hne_hi, geomSumW23_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w23 (p := 14) (q := 1) (Rmax := 10255996) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW23_eq_div hne_hi]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW23_eq_div hne_lo, geomSumW23_eq_div hne_hi, geomSumW23_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w23 (p := 198) (q := 13) (Rmax := 15705010) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW23_eq_div hne_hi]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW23_eq_div hne_lo, geomSumW23_eq_div hne_hi, geomSumW23_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w23 (p := 214) (q := 13) (Rmax := 63504155) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW23_eq_div hne_hi]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW23_eq_div hne_lo, geomSumW23_eq_div hne_hi, geomSumW23_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w23 (p := 177) (q := 10) (Rmax := 154121277) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW23_eq_div hne_hi]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW23_eq_div hne_lo, geomSumW23_eq_div hne_hi, geomSumW23_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w23 (p := 183) (q := 10) (Rmax := 352844267) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW23_eq_div hne_hi]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW23_eq_div hne_lo, geomSumW23_eq_div hne_hi, geomSumW23_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w23 (p := 176) (q := 9) (Rmax := 243946150321) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW23_eq_div hne_hi]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW23_eq_div hne_lo, geomSumW23_eq_div hne_hi, geomSumW23_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_r94_kill_w23 (p := 222) (q := 11) (Rmax := 149975507524) (δ := 1) c hnt hgS hgK
      (by decide) (by norm_num) (hδ1 c) (by rw [geomSumW23_eq_div hne_hi]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW23_eq_div hne_lo, geomSumW23_eq_div hne_hi, geomSumW23_eq_div hne_lo]; norm_num)
  · intro c hnt hδ3 hgS hgK
    exact general_m_r94_kill_w23 (p := 176) (q := 9) (Rmax := 283168032817) (δ := 3) c hnt hgS hgK
      (by decide) (by norm_num) (fun j hj => by exact_mod_cast hδ3 j hj)
      (by rw [geomSumW23_eq_div hne_hi]; norm_num) (by norm_num) (by norm_num)
      (by rw [geomBonusW23_eq_div hne_lo, geomSumW23_eq_div hne_hi, geomSumW23_eq_div hne_lo]; norm_num)

/-- Universal `E ≤ 1` Exact-Integer Bonus Lemma (`W* = 1 + (m - 1) x`, `(W* - m)/(x - 1) = m - 1`!). -/
private lemma e_le_one_weight_le_w23 {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 1 ≤ x)
    (c' : W23GeneralMCircuitPos m) (hcard : (expandingSetW23 c').card ≤ 1) :
    (∑ k : Fin m, x ^ expandingPrefixCountW23 c' k) ≤ 1 + ((m - 1 : ℕ) : ℝ) * x := by
  have hm0 : 0 < m := by omega
  have he0 : expandingPrefixCountW23 c' ⟨0, hm0⟩ = 0 := by
    unfold expandingPrefixCountW23
    simp
  have he_le1 : ∀ k : Fin m, expandingPrefixCountW23 c' k ≤ 1 := fun k => by
    unfold expandingPrefixCountW23
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hcard
  have hsplit : ∑ k : Fin m, x ^ expandingPrefixCountW23 c' k =
      x ^ expandingPrefixCountW23 c' ⟨0, hm0⟩ +
      ∑ k ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), x ^ expandingPrefixCountW23 c' k :=
    (Finset.add_sum_erase Finset.univ (fun k : Fin m => x ^ expandingPrefixCountW23 c' k) (Finset.mem_univ _)).symm
  rw [hsplit, he0, pow_zero]
  have hsum_le : ∑ k ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), x ^ expandingPrefixCountW23 c' k ≤
      ∑ _k ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), x := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    calc x ^ expandingPrefixCountW23 c' k ≤ x ^ 1 := pow_le_pow_right₀ hx (he_le1 k)
      _ = x := pow_one x
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  linarith


/-- Single-branch `E ≤ 1` (`1` expanding block only!) kill wrapper (`r ≥ 94`, `x_hi = 301994/190537`!). -/
private lemma e_le_one_r94_kill_w23 {m g p q Rmax : ℕ} (hm : 2 ≤ m)
    (c : W23GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW23 c)
    (hE1 : expandingCountW23 c ≤ 1)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq : 1 ≤ q)
    (hwk : (1 + ((m - 1 : ℕ) : ℝ) * (301994 / 190537 : ℝ)) ≤ 94 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (hm_tiny : (m : ℝ) * 10 ^ 12 ≤ (3 : ℝ) ^ 94)
    (ha : (((m : ℝ) / (g : ℝ) + (1 : ℝ) / 10 ^ 12) ^ q) * (2 : ℝ) ^ p < 1)
    (hb : ((301994 / 190537 : ℝ) * (1 + ((m - 1 : ℕ) : ℝ) * (301994 / 190537 : ℝ)) - (g : ℝ)) * (Rmax : ℝ) ≤
      (1 + ((m - 1 : ℕ) : ℝ) * (1054 / 665 : ℝ)) * ((p : ℝ) / (q : ℝ)) + ((m - 1 : ℕ) : ℝ)) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w23.2.1
  have hx_hi := log3_div_log2_thirteen_digit_upper_w23
  have hx_gt1 : 1 < x := by linarith
  have hxm1_ne : x - 1 ≠ 0 := by linarith
  have hr94 : 94 ≤ K / g :=
    (universal_exact_syracuse_embedding_and_four_rung_r_ninety_four_ladder c hnt).2.2.2.2.2 g hgS hgK
  obtain ⟨r0, _, _, _, _, htrans⟩ :=
    universal_exact_propagated_drop_bonus_all_m_circuits_w23 (δ := 1) (by norm_num) c hnt
      (fun j _ => by exact_mod_cast c.hd_pos j)
  have hcard' : (expandingSetW23 (rotateMCircuitW23 c r0.1)).card ≤ 1 := by
    have := rotateMCircuitW23_expandingCount c r0.1
    unfold expandingCountW23 at this hE1; omega
  have hWE_le := e_le_one_weight_le_w23 hm (le_of_lt hx_gt1) (rotateMCircuitW23 c r0.1) hcard'
  have hW_lo : 1 + ((m - 1 : ℕ) : ℝ) * (1054 / 665 : ℝ) ≤ 1 + ((m - 1 : ℕ) : ℝ) * x := by
    have : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith
  have hW_hi : 1 + ((m - 1 : ℕ) : ℝ) * x ≤ 1 + ((m - 1 : ℕ) : ℝ) * (301994 / 190537 : ℝ) := by
    have : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith
  have hK_ge_94g : 94 * (g : ℝ) ≤ (K : ℝ) := by
    have hK_eq : g * (K / g) = K := Nat.mul_div_cancel' hgK
    exact_mod_cast (calc 94 * g = g * 94 := mul_comm _ _
      _ ≤ g * (K / g) := Nat.mul_le_mul_left g hr94
      _ = K := hK_eq)
  have h1W_le : 1 * (1 + ((m - 1 : ℕ) : ℝ) * x) ≤ (x - 1) * (K : ℝ) := by
    rw [one_mul]; nlinarith only [hwk, hW_hi, hx_lo, hK_ge_94g]
  have hK_lt := htrans (1 + ((m - 1 : ℕ) : ℝ) * x) hWE_le h1W_le
  have hbon_exact : (1 + ((m - 1 : ℕ) : ℝ) * x - (m : ℝ)) / (x - 1) = ((m - 1 : ℕ) : ℝ) := by
    have hm_cast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show m = (m - 1) + 1 by omega)
    rw [div_eq_iff hxm1_ne, hm_cast]; ring
  rw [hbon_exact] at hK_lt
  exact single_branch_r94_propagated_bonus_kill_w23 (δ := 1) c hnt hgS hgK hq
    (by norm_num) (by positivity) hW_lo hW_hi (Nat.cast_nonneg _) le_rfl hx_hi hK_lt hm_tiny ha (by simpa using hb)

/-- **THEOREM 5 (`E ≤ 1` SINGLE-EXPANDING-BLOCK `28.91 TRILLION` SUPER-RESONANCES!)**:
With **AT MOST ONE EXPANDING BLOCK (`expandingCount c ≤ 1`)** (`ZERO` Baker, `ZERO` Sieves, `ZERO` Floors!):
1. `m = 531, g = 1,333`: `1,351,786 ≤ K / 1,333` (`K > 1,801,929,405` — `1.80 BILLION`!);
2. `m = 3,009, g = 7,558`: `46,973,080 ≤ K / 7,558` (`K > 355,022,531,082` — `355.02 BILLION`!);
3. **`m = 6,024, g = 15,132`: `105,823,761 ≤ K / 15,132` (`K > 1,601,325,136,320` — `1.601 TRILLION`!!)**;
4. **`m = 18,084, g = 45,428`: `636,425,649 ≤ K / 45,428` (`K > 28,911,544,337,344` — `28.91 TRILLION` WITH ONLY `E ≤ 1`!!)**! -/
theorem universal_e_le_one_twenty_eight_trillion_super_resonances :
    (∀ c : W23GeneralMCircuitPos 531, IsNontrivialMCircuitW23 c → expandingCountW23 c ≤ 1 →
      1333 ∣ ∑ j : Fin 531, (c.a j + c.d j) → 1333 ∣ ∑ j : Fin 531, c.a j → 1351786 ≤ (∑ j : Fin 531, c.a j) / 1333) ∧
    (∀ c : W23GeneralMCircuitPos 3009, IsNontrivialMCircuitW23 c → expandingCountW23 c ≤ 1 →
      7558 ∣ ∑ j : Fin 3009, (c.a j + c.d j) → 7558 ∣ ∑ j : Fin 3009, c.a j → 46973080 ≤ (∑ j : Fin 3009, c.a j) / 7558) ∧
    (∀ c : W23GeneralMCircuitPos 6024, IsNontrivialMCircuitW23 c → expandingCountW23 c ≤ 1 →
      15132 ∣ ∑ j : Fin 6024, (c.a j + c.d j) → 15132 ∣ ∑ j : Fin 6024, c.a j → 105823761 ≤ (∑ j : Fin 6024, c.a j) / 15132) ∧
    (∀ c : W23GeneralMCircuitPos 18084, IsNontrivialMCircuitW23 c → expandingCountW23 c ≤ 1 →
      45428 ∣ ∑ j : Fin 18084, (c.a j + c.d j) → 45428 ∣ ∑ j : Fin 18084, c.a j → 636425649 ≤ (∑ j : Fin 18084, c.a j) / 45428) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hnt hE1 hgS hgK
    exact e_le_one_r94_kill_w23 (p := 25) (q := 19) (Rmax := 1351785) (by decide) c hnt hE1 hgS hgK (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro c hnt hE1 hgS hgK
    exact e_le_one_r94_kill_w23 (p := 25) (q := 19) (Rmax := 46973079) (by decide) c hnt hE1 hgS hgK (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro c hnt hE1 hgS hgK
    exact e_le_one_r94_kill_w23 (p := 25) (q := 19) (Rmax := 105823760) (by decide) c hnt hE1 hgS hgK (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro c hnt hE1 hgS hgK
    exact e_le_one_r94_kill_w23 (p := 25) (q := 19) (Rmax := 636425648) (by decide) c hnt hE1 hgS hgK (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end SixQuintillionUnrestrictedAndTwentyEightTrillionEOneKills


/-! ### §4. Mandatory Brutal Double Falsification (`3x - 1` + `4` Sharp `r = 17, 29, 41, 94` `ℤ_{(2)}` Witnesses) & Capstone -/

section MandatoryDoubleFalsificationAndCapstone

/-- Positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `3x + 1` `m`-circuit predicate. -/
def IsValidRationalMCircuitW23 {m : ℕ} (a d : Fin m → ℕ) (w : Fin m → ℚ) : Prop :=
  (∀ j : Fin m, 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j : Fin m, 0 < w j ∧ (w j).num % 2 ≠ 0 ∧ (w j).den % 2 = 1) ∧
  (∀ j : Fin m, w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := j.2; omega)⟩ *
      (2 : ℚ) ^ (a j + d j) =
    (3 : ℚ) ^ (a j) * w j + ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j)))

-- w23W1: m=2, g=1, r=17, K=17, S=27, Y=33
def w23W1_a : Fin 2 → ℕ := ![16, 1]
def w23W1_d : Fin 2 → ℕ := ![1, 9]
def w23W1_w : Fin 2 → ℚ := ![(129074627 : ℚ) / 5077565, (44055780161 : ℚ) / 5077565]

-- w23W2: m=2, g=1, r=29, K=29, S=46, Y=147
def w23W2_a : Fin 2 → ℕ := ![28, 1]
def w23W2_d : Fin 2 → ℕ := ![1, 16]
def w23W2_w : Fin 2 → ℚ := ![(68630108929427 : ℚ) / 1738366812781, (2998494633077014321 : ℚ) / 1738366812781]

-- w23W3: m=2, g=1, r=41, K=41, S=65, Y=387
def w23W3_a : Fin 2 → ℕ := ![40, 1]
def w23W3_d : Fin 2 → ℕ := ![1, 23]
def w23W3_w : Fin 2 → ℚ := ![(36472995277659158627 : ℚ) / 420491770248316829, (203971773173258636138375201 : ℚ) / 420491770248316829]

-- w23W4: m=2, g=1, r=94, K=94, S=149, Y=1193
def w23W4_a : Fin 2 → ℕ := ![93, 1]
def w23W4_d : Fin 2 → ℕ := ![1, 54]
def w23W4_w : Fin 2 → ℚ := ![(706965049015104696593682881554572715350363577 : ℚ) / 6658797337875234031939788887132653648015943, (8490366750155706535767490555627273973035317177457206338192531 : ℚ) / 6658797337875234031939788887132653648015943]

/-- **THEOREM 6 (MANDATORY BRUTAL DOUBLE FALSIFICATION — `3x - 1` + `4` SHARP LADDER `r = 17, 29, 41, 94`
ODD/ODD `ℤ_{(2)}` RATIONAL `m`-CIRCUITS `w23W1..w23W4`)**:
Proves BOTH `+1` AND integrality are strictly necessary across ALL 4 ladder rungs:
1. **`3x - 1` genuine integer cycles**: `{5, 7}` (`K = 2, S = 3`) & `{17, 25, 37, 55, 41, 61, 91}` (`K = 7, S = 11`);
2. **`4` explicit sharp-ladder odd/odd `ℤ_{(2)}` rational `2`-circuits**:
   - `w23W1` (`r = 17, K = 17, S = 27`): satisfies `3 ^ 17 < 2 ^ 27 ∧ 33 ^ 17 * 2 ^ 27 ≤ 100 ^ 17`;
   - `w23W2` (`r = 29, K = 29, S = 46`): satisfies `3 ^ 29 < 2 ^ 46 ∧ 147 ^ 29 * 2 ^ 46 ≤ 442 ^ 29`;
   - `w23W3` (`r = 41, K = 41, S = 65`): satisfies `3 ^ 41 < 2 ^ 65 ∧ 387 ^ 41 * 2 ^ 65 ≤ 1162 ^ 41`;
   - `w23W4` (`r = 94, K = 94, S = 149`): satisfies **`3 ^ 94 < 2 ^ 149 ∧ 1193 ^ 94 * 2 ^ 149 ≤ 3580 ^ 94`**! -/
theorem wave23_mandatory_double_falsification :
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2) ∧
     (3 * 17 - 1 = 2 * 25 ∧ 3 * 25 - 1 = 2 * 37 ∧ 3 * 37 - 1 = 2 * 55 ∧ 3 * 55 - 1 = 4 * 41 ∧
      3 * 41 - 1 = 2 * 61 ∧ 3 * 61 - 1 = 2 * 91 ∧ 3 * 91 - 1 = 16 * 17 ∧ 2 ^ 11 < 3 ^ 7)) ∧
    -- w23W1: sharp Rung 1 (r = 17, K = 17, S = 27, Y = 33)
    (IsValidRationalMCircuitW23 w23W1_a w23W1_d w23W1_w ∧
      ∑ j : Fin 2, w23W1_a j = 17 ∧ ∑ j : Fin 2, (w23W1_a j + w23W1_d j) = 27 ∧
      3 ^ 17 < 2 ^ 27 ∧ 33 ^ 17 * 2 ^ 27 ≤ 100 ^ 17) ∧
    -- w23W2: sharp Rung 2 (r = 29, K = 29, S = 46, Y = 147)
    (IsValidRationalMCircuitW23 w23W2_a w23W2_d w23W2_w ∧
      ∑ j : Fin 2, w23W2_a j = 29 ∧ ∑ j : Fin 2, (w23W2_a j + w23W2_d j) = 46 ∧
      3 ^ 29 < 2 ^ 46 ∧ 147 ^ 29 * 2 ^ 46 ≤ 442 ^ 29) ∧
    -- w23W3: sharp Rung 3 (r = 41, K = 41, S = 65, Y = 387)
    (IsValidRationalMCircuitW23 w23W3_a w23W3_d w23W3_w ∧
      ∑ j : Fin 2, w23W3_a j = 41 ∧ ∑ j : Fin 2, (w23W3_a j + w23W3_d j) = 65 ∧
      3 ^ 41 < 2 ^ 65 ∧ 387 ^ 41 * 2 ^ 65 ≤ 1162 ^ 41) ∧
    -- w23W4: sharp Rung 4 (r = 94, K = 94, S = 149, Y = 1193)
    (IsValidRationalMCircuitW23 w23W4_a w23W4_d w23W4_w ∧
      ∑ j : Fin 2, w23W4_a j = 94 ∧ ∑ j : Fin 2, (w23W4_a j + w23W4_d j) = 149 ∧
      3 ^ 94 < 2 ^ 149 ∧ 1193 ^ 94 * 2 ^ 149 ≤ 3580 ^ 94) := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w23W1_w],
      fun j => by fin_cases j <;> norm_num [w23W1_a, w23W1_d, w23W1_w]⟩,
      by decide, by decide, by decide, by decide⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w23W2_w],
      fun j => by fin_cases j <;> norm_num [w23W2_a, w23W2_d, w23W2_w]⟩,
      by decide, by decide, by decide, by decide⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w23W3_w],
      fun j => by fin_cases j <;> norm_num [w23W3_a, w23W3_d, w23W3_w]⟩,
      by decide, by decide, by decide, by decide⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w23W4_w],
      fun j => by fin_cases j <;> norm_num [w23W4_a, w23W4_d, w23W4_w]⟩,
      by decide, by decide, by decide, by decide⟩

/-- **CAPSTONE THEOREM 7 (`PHASE 25 PILLAR 2 WAVE 23 — r ≥ 94, QUATTUORDECILLION BOOTSTRAP, & 7.68 QUINTILLION MASTER`)**:
Unifies the 4-Rung Pure-`ℕ` `r ≥ 17 / 29 / 41 / 94` Ladder (Theorem 1), Quattuordecillion
(`1 ≤ m ≤ 2.28 × 10^{45}`) Zero-Exception Upgrade & ALL-`m` Self-Bootstrapped Super-Growth (Theorems 2–3),
Completely Unrestricted `6.620 QUINTILLION` (`7.684Q` at `δ = 3`!) Odd-Step Kills (Theorem 4),
`28.91 TRILLION` Single-Expanding-Block (`E ≤ 1`) Super-Resonances (Theorem 5), and
4-Rung Mandatory Double Falsification (Theorem 6)! -/
theorem phase25_pillar2_wave23_r_ninety_four_quattuordecillion_and_seven_quintillion_master :
    -- (1) Universal r >= 94 & y_min >= 1193 across ALL nontrivial m-circuits:
    (∀ {m : ℕ} (c : W23GeneralMCircuitPos m), IsNontrivialMCircuitW23 c →
      (∀ j : Fin m, 1193 ≤ valleyW23 c j) ∧
      ∀ g : ℕ, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j → 94 ≤ (∑ j : Fin m, c.a j) / g) ∧
    -- (2) Quattuordecillion (1 <= m <= 2.28 x 10^45) Zero-Exception Upgrade:
    (∀ {m : ℕ}, 1 ≤ m → m ≤ mQuattuordecillionW23 → ∀ c : W23GeneralMCircuitPos m, IsNontrivialMCircuitW23 c →
      ∀ {g : ℕ}, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j →
        (g : ℝ) < (Real.log 3 / Real.log 2) * geomSumW23 (Real.log 3 / Real.log 2) m) ∧
    -- (3) COMPLETELY UNRESTRICTED 172.29T / 1.050Q / 6.620 Quintillion / 7.684 Quintillion (d=3) Kills:
    ((∀ c : W23GeneralMCircuitPos 30, IsNontrivialMCircuitW23 c →
        2713065 ∣ ∑ j : Fin 30, (c.a j + c.d j) → 2713065 ∣ ∑ j : Fin 30, c.a j → 63504156 ≤ (∑ j : Fin 30, c.a j) / 2713065) ∧
     (∀ c : W23GeneralMCircuitPos 32, IsNontrivialMCircuitW23 c →
        6815512 ∣ ∑ j : Fin 32, (c.a j + c.d j) → 6815512 ∣ ∑ j : Fin 32, c.a j → 154121278 ≤ (∑ j : Fin 32, c.a j) / 6815512) ∧
     (∀ c : W23GeneralMCircuitPos 35, IsNontrivialMCircuitW23 c →
        27136612 ∣ ∑ j : Fin 35, (c.a j + c.d j) → 27136612 ∣ ∑ j : Fin 35, c.a j → 243946150322 ≤ (∑ j : Fin 35, c.a j) / 27136612) ∧
     (∀ c : W23GeneralMCircuitPos 35, IsNontrivialMCircuitW23 c →
        (∀ j : Fin 35, j ∈ expandingSetW23 c → 3 ≤ c.d j) →
        27136612 ∣ ∑ j : Fin 35, (c.a j + c.d j) → 27136612 ∣ ∑ j : Fin 35, c.a j → 283168032818 ≤ (∑ j : Fin 35, c.a j) / 27136612)) ∧
    -- (4) E <= 1 Single-Expanding-Block 28.91 TRILLION Kill:
    (∀ c : W23GeneralMCircuitPos 18084, IsNontrivialMCircuitW23 c → expandingCountW23 c ≤ 1 →
      45428 ∣ ∑ j : Fin 18084, (c.a j + c.d j) → 45428 ∣ ∑ j : Fin 18084, c.a j → 636425649 ≤ (∑ j : Fin 18084, c.a j) / 45428) ∧
    -- (5) Mandatory Double Falsification (3x - 1 + Sharp r = 17, 29, 41, 94 Z_(2) Witnesses):
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2) ∧
      IsValidRationalMCircuitW23 w23W1_a w23W1_d w23W1_w ∧
      IsValidRationalMCircuitW23 w23W2_a w23W2_d w23W2_w ∧
      IsValidRationalMCircuitW23 w23W3_a w23W3_d w23W3_w ∧
      IsValidRationalMCircuitW23 w23W4_a w23W4_d w23W4_w) := by
  have h6q := universal_unrestricted_general_m_six_quintillion_kills
  have he1 := universal_e_le_one_twenty_eight_trillion_super_resonances
  have hfal := wave23_mandatory_double_falsification
  exact ⟨fun c hnt => (universal_exact_syracuse_embedding_and_four_rung_r_ninety_four_ladder c hnt).2.2.2.2,
    fun {_m} hm1 hmQ c hnt {_g} hgS hgK =>
      universal_quattuordecillion_zero_exception_upgrade hm1 hmQ c hnt hgS hgK,
    ⟨h6q.2.2.2.2.1, h6q.2.2.2.2.2.1, h6q.2.2.2.2.2.2.2.1, h6q.2.2.2.2.2.2.2.2.2⟩,
    he1.2.2.2,
    ⟨hfal.1.1, hfal.2.1.1, hfal.2.2.1.1, hfal.2.2.2.1.1, hfal.2.2.2.2.1⟩⟩

end MandatoryDoubleFalsificationAndCapstone

end UniversalRNinetyFourQuattuordecillionBootstrapSixQuintillionUnrestrictedAndLowEZeroPNT
end
