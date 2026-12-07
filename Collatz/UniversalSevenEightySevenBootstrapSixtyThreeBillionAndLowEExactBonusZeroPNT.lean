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
# Phase 25 Pillar 2 Wave 22 (`[KK2A]` + `[KL2A]` + `[KM2A]` + `[KN2A]`++):
# Tripled Zero-Exception `1 ≤ m ≤ 787` Upgrade, Universal ALL-`m` Self-Bootstrapped `Ω(m (log_2 3)^{2m})`
# Super-Growth, COMPLETELY UNRESTRICTED `63.72 BILLION` Odd-Step Kills (`49.51B` Unconditional!),
# & Exact-Polynomial Low-`E` (`E ≤ 1, 2, 3`) Super-Resonances up to `730.7M` (ZERO Baker/Sieves/Floors!)

100% standalone pure-Mathlib module on `HEAD` — ZERO Baker, ZERO PNT, ZERO `MeasureTheory`,
ZERO `2^{71}`, ZERO numerical `2^X - 3^Y` prime sieves or floors!

## Main Results
- **§0 (`CoreStructuresAndUltraSharpLogBounds`)**:
  Reused pure-`ℕ` `y_j ≥ 7 ⇒ 5 ≤ K / g` (`3^5 = 243`) + Bernoulli, 7-step 15-digit binary-squaring
  `3^15601 < 2^24727` (`Real.log 3 / Real.log 2 < 24727 / 15601`), Raney `(- | +)` rotation,
  and 12-line universal propagated `-d_j`-bonus induction.
- **§1 (`TripledZeroExceptionAndAllMSelfBootstrap` — `[KK2A]` UPGRADED `3.25×`!)**:
  * **Theorem 1 (`universal_tripled_zero_exception_upgrade_seven_eighty_seven`)**:
    For **EVERY `1 ≤ m ≤ 787`**, **EVERY** completely unrestricted nontrivial `m`-circuit `c`
    (ZERO topology/sign-pattern assumptions!), and every `g ≥ 1` dividing `gcd(S, K)`:
    **`(g : ℝ) < (Real.log 3 / Real.log 2) * geomSumW22 (Real.log 3 / Real.log 2) m`**!
    (`3.25×` past Wave 18's `242`, `30×` past Wave 16's `26`, via 1-line `81^10 < 25^10 * 2^17`!)
  * **Theorem 2 (`universal_unrestricted_all_m_self_bootstrapped_super_growth_six_to_seven_eighty_seven`)**:
    For **EVERY `6 ≤ m ≤ 787`**, **EVERY** completely unrestricted nontrivial `m`-circuit `c`, and every
    top-band `g ∣ gcd(S, K)` (`x * G_m(x) - 1 < g`):
    1. **Automatic Exponential Self-Bootstrap**: **`g < 3 ^ (K / g)`**;
    2. **Unconditional (`δ = 1`) Closed-Form `Ω(m (log_2 3)^{2m})` Kill**:
       **`(g : ℝ) * (G_m(x) * (Real.log (g / (2 * m)) / Real.log 2) + (G_m(x) - m) / (x - 1)) < (K : ℝ)`**;
    3. **General `δ`-Drop-Amplified Super-Growth** (`∀ δ ≥ 1` with `∀ j ∈ E, δ ≤ c.d j` and
       `δ * G_m(x) ≤ (x - 1) * K` — automatic whenever `δ ≤ 4`!).
- **§2 (`UnrestrictedSixtyThreeBillionKills` — `[KK2A]` + `[KL2A]`!)**:
  * **Theorem 3 (`universal_unrestricted_general_m_fourteen_to_twenty_sixty_three_billion_kills`)**:
    - **7 UNCONDITIONAL (`δ = 1`) COMPLETELY UNRESTRICTED General `m`-Circuit Kills (`m = 14..20`)**:
      `Gen(14, 1707) ⇒ K > 17.12M`, `Gen(15, 2708) ⇒ K > 73.19M`, `Gen(16, 4294) ⇒ K > 193.84M`,
      `Gen(17, 6808) ⇒ K > 893.77M`, **`Gen(18, 10792) ⇒ K > 1.465 BILLION`**,
      **`Gen(19, 17107) ⇒ K > 5.809 BILLION`**,
      **`Gen(20, 27116) ⇒ 1,825,750 ≤ K / 27,116 (K > 49,507,009,884 — 49.51 BILLION UNRESTRICTED!!)`**!
    - **2 Drop-Amplified `δ = 3` (`8 ∣` every expanding drop, `[KL2A]`) Super-Kills**:
      **`Gen(20, 27116, δ = 3) ⇒ 2,349,918 ≤ K / 27,116 (K > 63,720,349,372 — 63.72 BILLION UNRESTRICTED!!)`**;
      **`KJ2A_1B (m = 11, g = 186, δ = 3) ⇒ 9,119,863 ≤ K / 186 (K > 1,696,294,332 — 1.696 BILLION!!)`**!
- **§3 (`LowExpandingExactPolynomialBonusAndSuperResonances` — `[KM2A]` + `[KN2A]`!)**:
  * **Theorem 4 (`universal_low_expanding_exact_polynomial_bonus_and_seven_thirty_million_kills`)**:
    1. **Universal `E ≤ 1` Exact-Integer Bonus (`∀ m ≥ 2, δ ≥ 0`)**: `W* = 1 + (m - 1) x`, exact integer bonus **`m - 1`**;
    2. **Universal `E ≤ 2` Exact-Linear Bonus (`∀ m ≥ 2, 1 ≤ d_1 < m, δ ≥ 0`, cyclic expanding gap `≥ d_1`)**:
       `W* = 1 + d_1 x + (m - 1 - d_1) x^2`, exact linear bonus **`(m - 1) + (m - 1 - d_1) x`**;
    3. **6-Term `E ≤ 1` Arithmetic Super-Resonance Ladder (`m = 37 + 41 t, g = 92 + 103 t, t = 0..5`)**:
       `m = 37 (496K)`, `m = 78 (2.72M)`, `m = 119 (8.08M)`, `m = 160 (20.07M)`, `m = 201 (50.42M)`,
       **`m = 242, g = 607 ⇒ 293,542 ≤ K / 607 (K > 178,179,387 — 178.18M WITH E ≤ 1, 22× PAST [KM2A]!!)`**;
    4. **`[KM2A]` `E ≤ 2` (`m = 46, d_1 = 8, g = 169`)**: **`384,033 ≤ K / 169 (K > 64,901,408 — 64.90M!)`**;
    5. **`[KN2A]` `E = 3` (`m = 25, c = (2, 4, 16), g = 130`, exact quadratic bonus `24 + 21 x + 16 x^2`)**:
       **`δ = 1 ⇒ K > 438.33M`**, **`δ = 2 ⇒ K > 584.51M`**, **`δ = 3 ⇒ K > 730.70M`**!
- **§4 (`MandatoryDoubleFalsificationAndCapstone`)**:
  * **Theorem 5 (`wave22_mandatory_double_falsification`)**: `3x - 1` (`{5, 7}` & `{17..91}`) +
    **4 explicit `r = 5, d_j = 3`-on-`E` odd/odd `ℤ_{(2)}` witnesses (`w22W1..w22W4`)** directly
    separating `E = 1 (m = 37, g = 92)`, `KJ2A_1B (m = 11, g = 186, δ = 3)`, `Gen(6) (g = 40, δ = 3)`,
    and `KN2A E = 3 (m = 25, g = 130, δ = 3)`!
  * **Theorem 6 (`phase25_pillar2_wave22_seven_eighty_seven_sixty_three_billion_and_low_e_master`)**.
-/

@[expose] public section
namespace UniversalSevenEightySevenBootstrapSixtyThreeBillionAndLowEExactBonusZeroPNT

/-! ### §0. Core Structures, `r ≥ 5` Bernoulli, 15-Digit Binary-Squaring `3^15601 < 2^24727`, & Propagated `-d_j`-Bonus -/


section CoreStructuresAndUltraSharpLogBounds

structure W22GeneralMCircuitPos (m : ℕ) where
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

private lemma w22_eq {m : ℕ} {c1 c2 : W22GeneralMCircuitPos m}
    (ha : c1.a = c2.a) (hd : c1.d = c2.d) (hw : c1.w = c2.w) : c1 = c2 := by
  cases c1; cases c2; simp only at ha hd hw; subst ha; subst hd; subst hw; rfl

/-- A positive `m`-circuit is nontrivial iff at least one valley `2^{a_j} w_j - 1 ≠ 1`. -/
def IsNontrivialMCircuitW22 {m : ℕ} (c : W22GeneralMCircuitPos m) : Prop :=
  ∃ j : Fin m, 2 ^ c.a j * c.w j ≠ 2

/-- Set of expanding blocks `E(c) = {j : Fin m | 2^{a_j + d_j} ≤ 3^{a_j}}`. -/
def expandingSetW22 {m : ℕ} (c : W22GeneralMCircuitPos m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)

/-- Number of expanding blocks `p = |E(c)|`. -/
def expandingCountW22 {m : ℕ} (c : W22GeneralMCircuitPos m) : ℕ :=
  (expandingSetW22 c).card

/-- Number of expanding blocks strictly preceding block `k`. -/
def expandingPrefixCountW22 {m : ℕ} (c : W22GeneralMCircuitPos m) (k : Fin m) : ℕ :=
  ((expandingSetW22 c).filter (fun j : Fin m => j.1 < k.1)).card

/-- Geometric sum `G_k(x) = ∑_{i < k} x ^ i`. -/
def geomSumW22 (x : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, x ^ i


/-- Cumulative geometric drop-bonus sum `E(m) = ∑_{k < m} G_k(x) = (G_m(x) - m) / (x - 1)`. -/
def geomBonusW22 (x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, geomSumW22 x k

/-- Cyclic expanding-mask prefix count for signature `σ : Fin m → Bool` rotated by `r : Fin m`. -/
def sigPrefixCountW22 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigPrefixCountW22 hm σ r k + if σ ⟨(k + r.1) % m, Nat.mod_lt _ hm⟩ then 1 else 0

/-- Cyclic expanding-mask weight `∑_{k < m} x ^ e(rot(σ, r), k)` over `ℝ`. -/
def sigWeightW22 (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℝ :=
  ∑ k ∈ Finset.range m, x ^ (sigPrefixCountW22 hm σ r k)

/-- Cyclic expanding-mask propagated `-d_j`-bonus `∑_{k < m} G_{e(rot(σ, r), k)}(x)` over `ℝ`. -/
def sigBonusW22 (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℝ :=
  ∑ k ∈ Finset.range m, geomSumW22 x (sigPrefixCountW22 hm σ r k)

/-- Pure-`ℕ` numerator of `q ^ m * sigWeightW22 (p / q) hm σ r` (100% kernel-computable for `decide`!). -/
def sigWeightNumAuxW22 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigWeightNumAuxW22 hm σ r p q k +
      p ^ (sigPrefixCountW22 hm σ r k) * q ^ (m - sigPrefixCountW22 hm σ r k)

/-- Pure-`ℕ` scaled weight `q ^ m * sigWeightW22 (p / q) hm σ r` (instant `decide` dominance & orientation checks!). -/
def sigWeightNumW22 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (p q : ℕ) : ℕ :=
  sigWeightNumAuxW22 hm σ r p q m

/-- Cyclic expanding-mask predicate: `E(c)` is contained in some cyclic shift of `σ`. -/
def HasExpandingMaskW22 {m : ℕ} (σ : Fin m → Bool) (c : W22GeneralMCircuitPos m) : Prop :=
  ∃ s : Fin m, ∀ j : Fin m, j ∈ expandingSetW22 c →
    σ ⟨(j.1 + s.1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ = true

/-- Exact cyclic expanding-signature predicate: `E(c)` equals some cyclic shift of `σ` identically. -/
def HasExactExpandingSignatureW22 {m : ℕ} (σ : Fin m → Bool) (c : W22GeneralMCircuitPos m) : Prop :=
  ∃ s : Fin m, ∀ j : Fin m, j ∈ expandingSetW22 c ↔
    σ ⟨(j.1 + s.1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ = true

/-- Cyclic rotation of a `W22GeneralMCircuitPos m` by shift `r : ℕ`. -/
def rotateMCircuitW22 {m : ℕ} (c : W22GeneralMCircuitPos m) (r : ℕ) : W22GeneralMCircuitPos m where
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

private lemma rotateMCircuitW22_rotate {m : ℕ} (c : W22GeneralMCircuitPos m) (r1 r2 : ℕ) :
    rotateMCircuitW22 (rotateMCircuitW22 c r1) r2 = rotateMCircuitW22 c ((r1 + r2) % m) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hidx : ∀ j : Fin m, (⟨((j.1 + r2) % m + r1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
      ⟨(j.1 + (r1 + r2) % m) % m, Nat.mod_lt _ hm0⟩ := by
    intro j; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
  refine w22_eq ?_ ?_ ?_
  · funext j; dsimp only [rotateMCircuitW22]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW22]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW22]; rw [hidx j]

/-- Partial ascent sum `A(c, u) = ∑_{j < u} c.a j`. -/
def partialAscentW22 {m : ℕ} (c : W22GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.a ⟨j, h⟩ else 0

/-- Partial drop sum `D(c, u) = ∑_{j < u} c.d j`. -/
def partialDropW22 {m : ℕ} (c : W22GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.d ⟨j, h⟩ else 0

/-- Partial total-step sum `S(c, u) = A(c, u) + D(c, u)`. -/
def partialStepW22 {m : ℕ} (c : W22GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  partialAscentW22 c u + partialDropW22 c u

private lemma partialAscentW22_zero {m : ℕ} (c : W22GeneralMCircuitPos m) :
    partialAscentW22 c 0 = 0 := by simp [partialAscentW22]

private lemma partialDropW22_zero {m : ℕ} (c : W22GeneralMCircuitPos m) :
    partialDropW22 c 0 = 0 := by simp [partialDropW22]

private lemma partialStepW22_zero {m : ℕ} (c : W22GeneralMCircuitPos m) :
    partialStepW22 c 0 = 0 := by simp [partialStepW22, partialAscentW22_zero, partialDropW22_zero]

private lemma partialAscentW22_succ {m : ℕ} (c : W22GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialAscentW22 c (u + 1) = partialAscentW22 c u + c.a ⟨u, hu⟩ := by
  simp only [partialAscentW22, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialDropW22_succ {m : ℕ} (c : W22GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialDropW22 c (u + 1) = partialDropW22 c u + c.d ⟨u, hu⟩ := by
  simp only [partialDropW22, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialStepW22_succ {m : ℕ} (c : W22GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialStepW22 c (u + 1) = partialStepW22 c u + (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩) := by
  unfold partialStepW22; rw [partialAscentW22_succ c hu, partialDropW22_succ c hu]; omega

private lemma partialAscentW22_full {m : ℕ} (c : W22GeneralMCircuitPos m) :
    partialAscentW22 c m = ∑ j : Fin m, c.a j := by
  unfold partialAscentW22; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialDropW22_full {m : ℕ} (c : W22GeneralMCircuitPos m) :
    partialDropW22 c m = ∑ j : Fin m, c.d j := by
  unfold partialDropW22; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialStepW22_full {m : ℕ} (c : W22GeneralMCircuitPos m) :
    partialStepW22 c m = ∑ j : Fin m, (c.a j + c.d j) := by
  unfold partialStepW22; rw [partialAscentW22_full, partialDropW22_full, Finset.sum_add_distrib]

private lemma partialAscentW22_mono {m : ℕ} (c : W22GeneralMCircuitPos m) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    partialAscentW22 c u₁ ≤ partialAscentW22 c u₂ := by
  unfold partialAscentW22; exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma rotate_bijective_w22 {m : ℕ} (hm0 : 0 < m) (r : ℕ) :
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

private lemma rotateMCircuitW22_sums {m : ℕ} (c : W22GeneralMCircuitPos m) (r : ℕ) :
    (∑ j : Fin m, (rotateMCircuitW22 c r).a j) = (∑ j : Fin m, c.a j) ∧
    (∑ j : Fin m, (rotateMCircuitW22 c r).d j) = (∑ j : Fin m, c.d j) ∧
    (∑ j : Fin m, ((rotateMCircuitW22 c r).a j + (rotateMCircuitW22 c r).d j)) =
      (∑ j : Fin m, (c.a j + c.d j)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hbij := rotate_bijective_w22 hm0 r
  exact ⟨Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)⟩

private lemma rotateMCircuitW22_nontrivial {m : ℕ} (c : W22GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW22 c) (r : ℕ) :
    IsNontrivialMCircuitW22 (rotateMCircuitW22 c r) := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨j, hj⟩ := hnt
  obtain ⟨k, hk⟩ := (rotate_bijective_w22 hm0 r).2 j
  dsimp only at hk
  refine ⟨k, ?_⟩; dsimp only [rotateMCircuitW22]; rw [hk]; exact hj

private lemma rotateMCircuitW22_expandingCount {m : ℕ} (c : W22GeneralMCircuitPos m) (r : ℕ) :
    expandingCountW22 (rotateMCircuitW22 c r) = expandingCountW22 c := by
  have hm0 : 0 < m := by have := c.hm; omega
  unfold expandingCountW22 expandingSetW22
  refine Finset.card_bij (fun j _ => (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m)) ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  · intro i _ k _ hik; exact (rotate_bijective_w22 hm0 r).1 hik
  · intro j hj
    obtain ⟨k, hk⟩ := (rotate_bijective_w22 hm0 r).2 j
    dsimp only at hk; refine ⟨k, ?_, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    dsimp only [rotateMCircuitW22]; rw [hk]; exact hj

private lemma rotateMCircuitW22_partial_rel {m : ℕ} (c : W22GeneralMCircuitPos m) (r : Fin m) :
    ∀ u : ℕ, u ≤ m →
      (r.1 + u ≤ m →
        partialAscentW22 (rotateMCircuitW22 c r.1) u + partialAscentW22 c r.1 =
          partialAscentW22 c (r.1 + u) ∧
        partialDropW22 (rotateMCircuitW22 c r.1) u + partialDropW22 c r.1 =
          partialDropW22 c (r.1 + u)) ∧
      (m ≤ r.1 + u →
        partialAscentW22 (rotateMCircuitW22 c r.1) u + partialAscentW22 c r.1 =
          (∑ j : Fin m, c.a j) + partialAscentW22 c (r.1 + u - m) ∧
        partialDropW22 (rotateMCircuitW22 c r.1) u + partialDropW22 c r.1 =
          (∑ j : Fin m, c.d j) + partialDropW22 c (r.1 + u - m)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  intro u; induction u with
  | zero =>
      intro _; refine ⟨fun _ => ?_, fun h => ?_⟩
      · simp [partialAscentW22_zero, partialDropW22_zero]
      · have := r.2; omega
  | succ u ih =>
      intro hu; have hult : u < m := by omega
      have ih' := ih (by omega)
      refine ⟨fun hle => ?_, fun hge => ?_⟩
      · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
        have hrult : r.1 + u < m := by omega
        have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
          apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
        have ha_eq : (rotateMCircuitW22 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW22]; rw [hidx]
        have hd_eq : (rotateMCircuitW22 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW22]; rw [hidx]
        constructor
        · rw [partialAscentW22_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialAscentW22_succ c hrult, ha_eq]; omega
        · rw [partialDropW22_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialDropW22_succ c hrult, hd_eq]; omega
      · by_cases heq : r.1 + u = m - 1
        · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
          have hrult : r.1 + u < m := by omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
            apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
          have ha_eq : (rotateMCircuitW22 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW22]; rw [hidx]
          have hd_eq : (rotateMCircuitW22 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW22]; rw [hidx]
          have hsub0 : r.1 + (u + 1) - m = 0 := by omega
          have hsum_m : (r.1 + u) + 1 = m := by omega
          have hfullA : partialAscentW22 c m = partialAscentW22 c (r.1 + u) + c.a ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialAscentW22 c) hsum_m.symm]; exact partialAscentW22_succ c hrult
          have hfullD : partialDropW22 c m = partialDropW22 c (r.1 + u) + c.d ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialDropW22 c) hsum_m.symm]; exact partialDropW22_succ c hrult
          constructor
          · rw [partialAscentW22_succ _ hult, hsub0, partialAscentW22_zero, add_zero, ← partialAscentW22_full c,
                hfullA, ha_eq]; omega
          · rw [partialDropW22_succ _ hult, hsub0, partialDropW22_zero, add_zero, ← partialDropW22_full c,
                hfullD, hd_eq]; omega
        · have hge' : m ≤ r.1 + u := by omega
          obtain ⟨ihA, ihD⟩ := ih'.2 hge'
          have hlt2 : r.1 + u - m < m := by have := r.2; omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u - m, hlt2⟩ := by
            apply Fin.ext; dsimp only
            calc (u + r.1) % m = ((r.1 + u - m) + m) % m := by congr 1; omega
              _ = (r.1 + u - m) % m := Nat.add_mod_right _ _
              _ = r.1 + u - m := Nat.mod_eq_of_lt hlt2
          have ha_eq : (rotateMCircuitW22 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW22]; rw [hidx]
          have hd_eq : (rotateMCircuitW22 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW22]; rw [hidx]
          have hsub_s : r.1 + (u + 1) - m = (r.1 + u - m) + 1 := by omega
          constructor
          · rw [partialAscentW22_succ _ hult, hsub_s, partialAscentW22_succ c hlt2, ha_eq]; omega
          · rw [partialDropW22_succ _ hult, hsub_s, partialDropW22_succ c hlt2, hd_eq]; omega

private lemma pure_nat_bernoulli_w22 {a b g : ℕ} (hba : b < a) (hg : 1 ≤ g) :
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

private lemma seven_pow_three_sub_two_le_w22 :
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

private lemma w22_nontrivial_r_ge_five_and_bernoulli {m : ℕ}
    (c : W22GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW22 c) :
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
    have h7ind := seven_pow_three_sub_two_le_w22 (c.a j) (c.ha_pos j)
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
    Fintype.prod_bijective nxt (rotate_bijective_w22 hm0 1) _ _ (fun _ => rfl)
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
  have hbern := pure_nat_bernoulli_w22 h3r_lt hg1
  rw [← pow_mul, ← pow_mul, mul_comm s g, mul_comm r g, hS_eq, hK_eq] at hbern
  exact ⟨hr5, hbern⟩



/-- **7-STEP 15-DIGIT BINARY-SQUARING PROOF OF `84/53 < 1054/665 < log 3 / log 2 < 24727/15601 < 485/306`**
(error `+1.68 × 10^{-9}`, ZERO big-exponent threshold issues!). -/
private lemma log3_div_log2_ultra_sharp_bounds_w22 :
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

private lemma L_le_r_x_of_243_w22 {m K S g : ℕ} (hm : 1 ≤ m)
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

private lemma L_lt_rx_minus_frac_w22 {m K S g p q : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 1 ≤ q)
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

private lemma w22_X0_exact_sum {m : ℕ} (c : W22GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) =
      ∑ j ∈ Finset.range m,
        2 ^ (partialAscentW22 c (j + 1) + partialDropW22 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW22 c (j + 1)) := by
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
      2 ^ (partialAscentW22 c k + partialDropW22 c k) * X k =
        3 ^ partialAscentW22 c k * X 0 +
          ∑ j ∈ Finset.range k,
            2 ^ (partialAscentW22 c (j + 1) + partialDropW22 c j) *
              (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
              3 ^ (partialAscentW22 c k - partialAscentW22 c (j + 1)) := by
    intro k; induction k with
    | zero => intro _; simp [partialAscentW22_zero, partialDropW22_zero]
    | succ k ih =>
        intro hk; have hlt : k < m := by omega
        have ih' := ih (by omega); have hst := hstepX k hlt
        rw [partialAscentW22_succ c hlt, partialDropW22_succ c hlt]
        have hpow_l : 2 ^ (partialAscentW22 c k + c.a ⟨k, hlt⟩ + (partialDropW22 c k + c.d ⟨k, hlt⟩)) * X (k + 1) =
            2 ^ (partialAscentW22 c k + partialDropW22 c k) * (2 ^ (c.a ⟨k, hlt⟩ + c.d ⟨k, hlt⟩) * X (k + 1)) := by
          conv_rhs => rw [← mul_assoc, ← pow_add]
          congr 1; exact congrArg (fun e => (2 : ℕ) ^ e) (by omega)
        rw [hpow_l, hst, mul_add]
        have h1 : 2 ^ (partialAscentW22 c k + partialDropW22 c k) * (3 ^ c.a ⟨k, hlt⟩ * X k) =
            3 ^ c.a ⟨k, hlt⟩ * (2 ^ (partialAscentW22 c k + partialDropW22 c k) * X k) := by ring
        rw [h1, ih', mul_add, ← mul_assoc, ← pow_add, add_comm (c.a ⟨k, hlt⟩), Finset.mul_sum]
        rw [Finset.sum_range_succ, add_assoc]
        congr 1
        rw [partialAscentW22_succ c hlt, Nat.sub_self, pow_zero, mul_one]; simp only [hlt, ↓reduceDIte]
        congr 1
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt : j < k := Finset.mem_range.mp hj
          have hle : partialAscentW22 c (j + 1) ≤ partialAscentW22 c k := partialAscentW22_mono c (by omega)
          have hsub : partialAscentW22 c k + c.a ⟨k, hlt⟩ - partialAscentW22 c (j + 1) =
              (partialAscentW22 c k - partialAscentW22 c (j + 1)) + c.a ⟨k, hlt⟩ := by omega
          rw [hsub, pow_add]; ring
        · rw [← mul_assoc, ← pow_add,
              show partialAscentW22 c k + partialDropW22 c k + c.a ⟨k, hlt⟩ =
                partialAscentW22 c k + c.a ⟨k, hlt⟩ + partialDropW22 c k by omega]
  have hm_eq := hrec m (le_refl m)
  have hAm : partialAscentW22 c m = K := partialAscentW22_full c
  have hDm : partialDropW22 c m = ∑ j : Fin m, c.d j := partialDropW22_full c
  have hADm : partialAscentW22 c m + partialDropW22 c m = S := by rw [hAm, hDm, ← Finset.sum_add_distrib]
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
      Fintype.prod_bijective nxt (rotate_bijective_w22 hm0 1) _ _ (fun _ => rfl)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  have hle : 3 ^ K * X 0 ≤ 2 ^ S * X 0 := Nat.mul_le_mul_right _ (le_of_lt h3lt)
  have hX0_val : X 0 = 2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩ := by dsimp only [X]; simp [Nat.zero_mod]
  rw [← hX0_val, Nat.sub_mul]; omega

private lemma w22_X0_strict_lt_sum {m : ℕ} (c : W22GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW22 c (j + 1) * 3 ^ (K - partialAscentW22 c (j + 1)) := by
  intro hm0 K S
  have hX0 := w22_X0_exact_sum c
  have hw0 : 1 ≤ c.w ⟨0, hm0⟩ := by have := c.hw_odd ⟨0, hm0⟩; omega
  have hle1 : (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ ≤ (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) := by
    rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hw0
  have hsum_lt : (∑ j ∈ Finset.range m,
        2 ^ (partialAscentW22 c (j + 1) + partialDropW22 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW22 c (j + 1))) <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW22 c (j + 1) * 3 ^ (K - partialAscentW22 c (j + 1)) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hm0⟩ (fun j hj => ?_)
    have hjlt : j < m := Finset.mem_range.mp hj; simp only [hjlt, ↓reduceDIte]
    have hbm : 2 ^ c.d ⟨j, hjlt⟩ - 1 < 2 ^ c.d ⟨j, hjlt⟩ := by
      have := Nat.one_le_pow (c.d ⟨j, hjlt⟩) 2 (by decide); omega
    have h1 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hbm (by positivity : 0 < 2 ^ (partialAscentW22 c (j + 1) + partialDropW22 c j)))
      (by positivity : 0 < 3 ^ (K - partialAscentW22 c (j + 1)))
    have h2 : 2 ^ (partialAscentW22 c (j + 1) + partialDropW22 c j) * 2 ^ c.d ⟨j, hjlt⟩ =
        2 ^ partialStepW22 c (j + 1) := by
      rw [← pow_add]; congr 1; unfold partialStepW22; rw [partialDropW22_succ c hjlt]; omega
    rwa [h2] at h1
  exact lt_of_le_of_lt (le_trans hle1 (le_of_eq hX0)) hsum_lt

private noncomputable def prefixRatioW22 {m : ℕ} (c : W22GeneralMCircuitPos m) (u : ℕ) : ℝ :=
  (3 : ℝ) ^ partialAscentW22 c u / (2 : ℝ) ^ partialStepW22 c u

private lemma prefixRatioW22_pos {m : ℕ} (c : W22GeneralMCircuitPos m) (u : ℕ) :
    0 < prefixRatioW22 c u := by unfold prefixRatioW22; positivity

private lemma prefixRatioW22_zero {m : ℕ} (c : W22GeneralMCircuitPos m) :
    prefixRatioW22 c 0 = 1 := by simp [prefixRatioW22, partialAscentW22_zero, partialStepW22_zero]

private lemma prefixRatioW22_succ {m : ℕ} (c : W22GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    prefixRatioW22 c (u + 1) =
      prefixRatioW22 c u * ((3 : ℝ) ^ c.a ⟨u, hu⟩ / (2 : ℝ) ^ (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩)) := by
  unfold prefixRatioW22; rw [partialAscentW22_succ c hu, partialStepW22_succ c hu, pow_add, pow_add]; ring

private lemma prefixRatioW22_full_lt_one {m : ℕ} (c : W22GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW22 c) : prefixRatioW22 c m < 1 := by
  have h3lt := (w22_nontrivial_r_ge_five_and_bernoulli c hnt).1
  unfold prefixRatioW22; rw [partialAscentW22_full, partialStepW22_full, div_lt_one (by positivity)]
  exact_mod_cast h3lt

private noncomputable def blockRatioW22 {m : ℕ} (c : W22GeneralMCircuitPos m) (j : Fin m) : ℝ :=
  (3 : ℝ) ^ c.a j / (2 : ℝ) ^ (c.a j + c.d j)

private lemma blockRatioW22_pos {m : ℕ} (c : W22GeneralMCircuitPos m) (j : Fin m) :
    0 < blockRatioW22 c j := by unfold blockRatioW22; positivity

private lemma prefixRatioW22_eq_prod {m : ℕ} (c : W22GeneralMCircuitPos m) {u : ℕ} (hu : u ≤ m) :
    prefixRatioW22 c u = ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW22 c j := by
  induction u with
  | zero => simp [prefixRatioW22_zero]
  | succ u ih =>
      have hlt : u < m := by omega
      rw [prefixRatioW22_succ c hlt, ih (by omega)]
      have hset : Finset.univ.filter (fun j : Fin m => j.1 < u + 1) =
          insert ⟨u, hlt⟩ (Finset.univ.filter (fun j : Fin m => j.1 < u)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨u, hlt⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => j.1 < u) := by simp
      rw [hset, Finset.prod_insert hnotmem, mul_comm]; rfl

private lemma prod_le_one_real_w22 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s); have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma one_le_prod_real_w22 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs1 := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma prod_le_prod_subset_one_le_real_w22 {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) (f : α → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0
  have hd1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real_w22 (t \ s) f (fun i hi => by
    have := Finset.mem_sdiff.mp hi; exact h1 i this.1 this.2)
  nlinarith

private lemma exists_min_prefix_suffix_le_one_w22 {m : ℕ} (c : W22GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW22 c) :
    ∃ rstar : Fin m, ∀ s : ℕ, s ≤ m →
      prefixRatioW22 (rotateMCircuitW22 c rstar.1) m ≤ prefixRatioW22 (rotateMCircuitW22 c rstar.1) s := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨rstar, _, hr_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin m => prefixRatioW22 c j.1) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  refine ⟨rstar, ?_⟩
  set c' := rotateMCircuitW22 c rstar.1
  have hrel := rotateMCircuitW22_partial_rel c rstar
  have hPm_eq : prefixRatioW22 c' m = prefixRatioW22 c m := by
    unfold prefixRatioW22
    rw [partialAscentW22_full, partialStepW22_full, partialAscentW22_full, partialStepW22_full,
        (rotateMCircuitW22_sums c rstar.1).1, (rotateMCircuitW22_sums c rstar.1).2.2]
  have hPm_lt : prefixRatioW22 c m < 1 := prefixRatioW22_full_lt_one c hnt
  intro s hs
  by_cases hsm : s = m
  · rw [hsm]
  · by_cases hlt : rstar.1 + s < m
    · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_lt hlt)
      change partialAscentW22 c' s + partialAscentW22 c rstar.1 = partialAscentW22 c (rstar.1 + s) at hA
      change partialDropW22 c' s + partialDropW22 c rstar.1 = partialDropW22 c (rstar.1 + s) at hD
      have hS : partialStepW22 c' s + partialStepW22 c rstar.1 = partialStepW22 c (rstar.1 + s) := by
        unfold partialStepW22; omega
      have hmin := hr_min ⟨rstar.1 + s, hlt⟩ (Finset.mem_univ _)
      have hmul : prefixRatioW22 c' s * prefixRatioW22 c rstar.1 = prefixRatioW22 c (rstar.1 + s) := by
        unfold prefixRatioW22; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have hpos := prefixRatioW22_pos c rstar.1
      have h1le : 1 ≤ prefixRatioW22 c' s := by nlinarith
      linarith
    · by_cases heq : rstar.1 + s = m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_eq heq)
        change partialAscentW22 c' s + partialAscentW22 c rstar.1 = partialAscentW22 c (rstar.1 + s) at hA
        change partialDropW22 c' s + partialDropW22 c rstar.1 = partialDropW22 c (rstar.1 + s) at hD
        rw [heq] at hA hD
        have hS : partialStepW22 c' s + partialStepW22 c rstar.1 = partialStepW22 c m := by
          unfold partialStepW22; omega
        have hmul : prefixRatioW22 c' s * prefixRatioW22 c rstar.1 = prefixRatioW22 c m := by
          unfold prefixRatioW22; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hmin0 := hr_min ⟨0, hm0⟩ (Finset.mem_univ _)
        rw [prefixRatioW22_zero] at hmin0
        have hpos_s := prefixRatioW22_pos c' s
        rw [hPm_eq, ← hmul]; nlinarith
      · have hgt : m < rstar.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 (le_of_lt hgt)
        change partialAscentW22 c' s + partialAscentW22 c rstar.1 =
          (∑ j : Fin m, c.a j) + partialAscentW22 c (rstar.1 + s - m) at hA
        change partialDropW22 c' s + partialDropW22 c rstar.1 =
          (∑ j : Fin m, c.d j) + partialDropW22 c (rstar.1 + s - m) at hD
        have hS : partialStepW22 c' s + partialStepW22 c rstar.1 =
            (∑ j : Fin m, (c.a j + c.d j)) + partialStepW22 c (rstar.1 + s - m) := by
          unfold partialStepW22; rw [Finset.sum_add_distrib]; omega
        have hlt2 : rstar.1 + s - m < m := by have := rstar.2; omega
        have hmin := hr_min ⟨rstar.1 + s - m, hlt2⟩ (Finset.mem_univ _)
        have hmul : prefixRatioW22 c' s * prefixRatioW22 c rstar.1 =
            prefixRatioW22 c m * prefixRatioW22 c (rstar.1 + s - m) := by
          unfold prefixRatioW22
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW22_full, partialStepW22_full, hA, hS]
        have hpos2 := prefixRatioW22_pos c (rstar.1 + s - m)
        have hpos_s := prefixRatioW22_pos c' s
        rw [hPm_eq]; nlinarith

private lemma exists_raney_boundary_suffix_le_one_w22 {m : ℕ} (c : W22GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW22 c) :
    have hm0 : 0 < m := by have := c.hm; omega
    ∃ r0 : Fin m,
      (∀ s : ℕ, s ≤ m →
        prefixRatioW22 (rotateMCircuitW22 c r0.1) m ≤ prefixRatioW22 (rotateMCircuitW22 c r0.1) s) ∧
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW22 (rotateMCircuitW22 c r0.1) ∧
      ((expandingSetW22 c).Nonempty → ⟨0, hm0⟩ ∈ expandingSetW22 (rotateMCircuitW22 c r0.1)) := by
  intro hm0
  have hlast_of_suf : ∀ (c' : W22GeneralMCircuitPos m),
      (∀ s : ℕ, s ≤ m → prefixRatioW22 c' m ≤ prefixRatioW22 c' s) →
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW22 c' := by
    intro c' hsuf hmem
    have hle := hsuf (m - 1) (by omega)
    have hsucc := prefixRatioW22_succ c' (by omega : m - 1 < m)
    have hmeq : m - 1 + 1 = m := by omega
    rw [hmeq] at hsucc
    have hpos := prefixRatioW22_pos c' (m - 1)
    have hRle1 : (3 : ℝ) ^ c'.a ⟨m - 1, by omega⟩ / (2 : ℝ) ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) ≤ 1 := by
      nlinarith
    rw [div_le_one (by positivity)] at hRle1
    have h3le2 : 3 ^ c'.a ⟨m - 1, by omega⟩ ≤ 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by
      exact_mod_cast hRle1
    simp only [expandingSetW22, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have heq : 3 ^ c'.a ⟨m - 1, by omega⟩ = 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by omega
    have hodd : 3 ^ c'.a ⟨m - 1, by omega⟩ % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have heven : 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) % 2 = 0 := by
      have := dvd_pow_self 2 (by have := c'.ha_pos ⟨m - 1, by omega⟩; omega : c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩ ≠ 0)
      omega
    omega
  obtain ⟨rstar, hsuf1⟩ := exists_min_prefix_suffix_le_one_w22 c hnt
  by_cases hne : (expandingSetW22 c).Nonempty
  · set c1 := rotateMCircuitW22 c rstar.1
    have hcard_eq : (expandingSetW22 c1).card = (expandingSetW22 c).card :=
      rotateMCircuitW22_expandingCount c rstar.1
    have hne1 : (expandingSetW22 c1).Nonempty := Finset.card_pos.mp (by rw [hcard_eq]; exact Finset.card_pos.mpr hne)
    obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image (expandingSetW22 c1) (fun j : Fin m => j.1) hne1
    have hlt_contr : ∀ i : Fin m, i.1 < j0.1 → blockRatioW22 c1 i ≤ 1 := by
      intro i hi; have hnot : i ∉ expandingSetW22 c1 := by intro hmem; have := hj0_min i hmem; omega
      simp only [expandingSetW22, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      unfold blockRatioW22; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot)
    have hpre_le : ∀ u : ℕ, u ≤ j0.1 → prefixRatioW22 c1 j0.1 ≤ prefixRatioW22 c1 u := by
      intro u hu; have hj0m : j0.1 ≤ m := le_of_lt j0.2
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < u))
          (Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : Finset.univ.filter (fun j : Fin m => j.1 < j0.1) =
          Finset.univ.filter (fun j : Fin m => j.1 < u) ∪
            Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      rw [prefixRatioW22_eq_prod c1 hj0m, prefixRatioW22_eq_prod c1 (le_trans hu hj0m),
          hunion, Finset.prod_union hdisj]
      have hpos : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW22 c1 j :=
        Finset.prod_nonneg (fun j _ => le_of_lt (blockRatioW22_pos c1 j))
      have hle1 : (∏ j ∈ Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1), blockRatioW22 c1 j) ≤ 1 :=
        prod_le_one_real_w22 _ _ (fun j _ => le_of_lt (blockRatioW22_pos c1 j))
          (fun j hj => hlt_contr j (Finset.mem_filter.mp hj).2.2)
      nlinarith
    set r0 : Fin m := ⟨(rstar.1 + j0.1) % m, Nat.mod_lt _ hm0⟩
    set c2 := rotateMCircuitW22 c1 j0.1
    have hc2_eq : c2 = rotateMCircuitW22 c r0.1 := rotateMCircuitW22_rotate c rstar.1 j0.1
    have hsuf2 : ∀ s : ℕ, s ≤ m → prefixRatioW22 c2 m ≤ prefixRatioW22 c2 s := by
      have hrel := rotateMCircuitW22_partial_rel c1 j0
      have hPm_eq : prefixRatioW22 c2 m = prefixRatioW22 c1 m := by
        unfold prefixRatioW22
        rw [partialAscentW22_full, partialStepW22_full, partialAscentW22_full, partialStepW22_full,
            (rotateMCircuitW22_sums c1 j0.1).1, (rotateMCircuitW22_sums c1 j0.1).2.2]
      have hP0_le1 : prefixRatioW22 c1 j0.1 ≤ 1 := by
        have := hpre_le 0 (Nat.zero_le _); rwa [prefixRatioW22_zero] at this
      have hPj0_pos := prefixRatioW22_pos c1 j0.1
      have hPm_pos := prefixRatioW22_pos c1 m
      intro s hs
      by_cases hle : j0.1 + s ≤ m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 hle
        change partialAscentW22 c2 s + partialAscentW22 c1 j0.1 = partialAscentW22 c1 (j0.1 + s) at hA
        change partialDropW22 c2 s + partialDropW22 c1 j0.1 = partialDropW22 c1 (j0.1 + s) at hD
        have hS : partialStepW22 c2 s + partialStepW22 c1 j0.1 = partialStepW22 c1 (j0.1 + s) := by
          unfold partialStepW22; omega
        have hmul : prefixRatioW22 c2 s * prefixRatioW22 c1 j0.1 = prefixRatioW22 c1 (j0.1 + s) := by
          unfold prefixRatioW22; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hsuf_js := hsuf1 (j0.1 + s) hle
        rw [hPm_eq]; nlinarith
      · have hgt : m ≤ j0.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 hgt
        change partialAscentW22 c2 s + partialAscentW22 c1 j0.1 =
          (∑ j : Fin m, c1.a j) + partialAscentW22 c1 (j0.1 + s - m) at hA
        change partialDropW22 c2 s + partialDropW22 c1 j0.1 =
          (∑ j : Fin m, c1.d j) + partialDropW22 c1 (j0.1 + s - m) at hD
        have hS : partialStepW22 c2 s + partialStepW22 c1 j0.1 =
            (∑ j : Fin m, (c1.a j + c1.d j)) + partialStepW22 c1 (j0.1 + s - m) := by
          unfold partialStepW22; rw [Finset.sum_add_distrib]; omega
        have hmul : prefixRatioW22 c2 s * prefixRatioW22 c1 j0.1 =
            prefixRatioW22 c1 m * prefixRatioW22 c1 (j0.1 + s - m) := by
          unfold prefixRatioW22
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW22_full, partialStepW22_full, hA, hS]
        have hpu := hpre_le (j0.1 + s - m) (by omega)
        rw [hPm_eq]; nlinarith
    refine ⟨r0, by rw [← hc2_eq]; exact hsuf2, by rw [← hc2_eq]; exact hlast_of_suf c2 hsuf2, ?_⟩
    intro _; rw [← hc2_eq]
    simp only [expandingSetW22, Finset.mem_filter, Finset.mem_univ, true_and] at hj0_mem ⊢
    dsimp only [c2, rotateMCircuitW22]
    have hidx : (⟨(0 + j0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j0 :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt j0.2)
    rw [hidx]; exact hj0_mem
  · exact ⟨rstar, hsuf1, hlast_of_suf _ hsuf1, fun h => absurd h hne⟩

private lemma interval_prod_le_expanding_prefix_w22 {m : ℕ} (c : W22GeneralMCircuitPos m)
    {s k : ℕ} (hsk : s ≤ k) (hkm : k ≤ m) :
    prefixRatioW22 c k / prefixRatioW22 c s ≤
      ∏ j ∈ (expandingSetW22 c).filter (fun j : Fin m => j.1 < k), blockRatioW22 c j := by
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < s))
      (Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Finset.univ.filter (fun j : Fin m => j.1 < k) =
      Finset.univ.filter (fun j : Fin m => j.1 < s) ∪
        Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdiv : prefixRatioW22 c k / prefixRatioW22 c s =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k), blockRatioW22 c j := by
    rw [prefixRatioW22_eq_prod c hkm, prefixRatioW22_eq_prod c (le_trans hsk hkm),
        hunion, Finset.prod_union hdisj, mul_div_cancel_left₀ _
          (ne_of_gt (Finset.prod_pos (fun j _ => blockRatioW22_pos c j)))]
  rw [hdiv]
  set I := Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)
  set I_E := I.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)
  set I_C := I.filter (fun j => ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j))
  have hsplit : (∏ j ∈ I, blockRatioW22 c j) = (∏ j ∈ I_E, blockRatioW22 c j) * (∏ j ∈ I_C, blockRatioW22 c j) :=
    (Finset.prod_filter_mul_prod_filter_not I (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) (blockRatioW22 c)).symm
  rw [hsplit]
  have hC_le1 : (∏ j ∈ I_C, blockRatioW22 c j) ≤ 1 :=
    prod_le_one_real_w22 I_C (blockRatioW22 c) (fun j _ => le_of_lt (blockRatioW22_pos c j)) (fun j hj => by
      have hnot : ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) := (Finset.mem_filter.mp hj).2
      unfold blockRatioW22; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot))
  have hsub : I_E ⊆ (expandingSetW22 c).filter (fun j : Fin m => j.1 < k) := by
    intro j hj; simp only [I_E, I, expandingSetW22, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.2, hj.1.2⟩
  have hE_le : (∏ j ∈ I_E, blockRatioW22 c j) ≤
      ∏ j ∈ (expandingSetW22 c).filter (fun j : Fin m => j.1 < k), blockRatioW22 c j :=
    prod_le_prod_subset_one_le_real_w22 hsub (blockRatioW22 c) (fun j _ => le_of_lt (blockRatioW22_pos c j))
      (fun j hj _ => by
        have hexp : 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j := by
          simp only [expandingSetW22, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj.1
        unfold blockRatioW22; rw [one_le_div (by positivity)]; exact_mod_cast hexp)
  have hIE_pos : 0 < ∏ j ∈ I_E, blockRatioW22 c j := Finset.prod_pos (fun j _ => blockRatioW22_pos c j)
  calc (∏ j ∈ I_E, blockRatioW22 c j) * (∏ j ∈ I_C, blockRatioW22 c j)
      ≤ (∏ j ∈ I_E, blockRatioW22 c j) * 1 := mul_le_mul_of_nonneg_left hC_le1 (le_of_lt hIE_pos)
    _ = ∏ j ∈ I_E, blockRatioW22 c j := mul_one _
    _ ≤ ∏ j ∈ (expandingSetW22 c).filter (fun j : Fin m => j.1 < k), blockRatioW22 c j := hE_le

private lemma universal_master_block_log_bound_with_drop_w22 {m : ℕ} (c : W22GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW22 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW22 c m ≤ prefixRatioW22 c s)
    (k : Fin m) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    let Elt := (expandingSetW22 c).filter (fun j : Fin m => j.1 < k.1)
    (c.a k : ℝ) < L + (x - 1) * (∑ j ∈ Elt, (c.a j : ℝ)) - ∑ j ∈ Elt, (c.d j : ℝ) := by
  intro K S x L Elt
  have hm0 : 0 < m := by have := c.hm; omega
  have h3lt := (w22_nontrivial_r_ge_five_and_bernoulli c hnt).1
  set ck := rotateMCircuitW22 c k.1
  have hsum_ck := rotateMCircuitW22_sums c k.1
  have hX0 := w22_X0_strict_lt_sum ck; dsimp only at hX0; rw [hsum_ck.1, hsum_ck.2.2] at hX0
  have ha_eq : ck.a ⟨0, hm0⟩ = c.a k := by
    dsimp only [ck, rotateMCircuitW22]
    have : (⟨(0 + k.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = k :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt k.2)
    rw [this]
  rw [ha_eq] at hX0
  have hX0_r : ((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW22 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW22 ck (t + 1)) := by
    have hcast : (((2 ^ S - 3 ^ K) * 2 ^ c.a k : ℕ) : ℝ) <
        ((∑ t ∈ Finset.range m, 2 ^ partialStepW22 ck (t + 1) * 3 ^ (K - partialAscentW22 ck (t + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hX0
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt h3lt), Nat.cast_sum] at hcast
    push_cast at hcast; exact hcast
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hdiv_lt : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, prefixRatioW22 ck m / prefixRatioW22 ck (t + 1) := by
    have hL : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k =
        (((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k) / (2 : ℝ) ^ S := by field_simp
    rw [hL]
    have hR : (∑ t ∈ Finset.range m, prefixRatioW22 ck m / prefixRatioW22 ck (t + 1)) =
        (∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW22 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW22 ck (t + 1))) /
          (2 : ℝ) ^ S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htlt : t < m := Finset.mem_range.mp ht
      have hAle : partialAscentW22 ck (t + 1) ≤ K := by
        dsimp only [K]; rw [← hsum_ck.1, ← partialAscentW22_full ck]; exact partialAscentW22_mono ck (by omega)
      unfold prefixRatioW22
      rw [partialAscentW22_full, partialStepW22_full, hsum_ck.1, hsum_ck.2.2]
      have h3split : (3 : ℝ) ^ K = (3 : ℝ) ^ partialAscentW22 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW22 ck (t + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hAle]
      dsimp only [K, S] at h3split ⊢; rw [h3split]; field_simp
    rw [hR]; exact div_lt_div_of_pos_right hX0_r h2S_pos
  have hrel := rotateMCircuitW22_partial_rel c k
  have hPck_m : prefixRatioW22 ck m = prefixRatioW22 c m := by
    unfold prefixRatioW22
    rw [partialAscentW22_full, partialStepW22_full, partialAscentW22_full, partialStepW22_full,
        hsum_ck.1, hsum_ck.2.2]
  have hterm_le : ∀ t ∈ Finset.range m,
      prefixRatioW22 ck m / prefixRatioW22 ck (t + 1) ≤ ∏ j ∈ Elt, blockRatioW22 c j := by
    intro t ht; have htlt : t < m := Finset.mem_range.mp ht
    by_cases hle : k.1 + (t + 1) ≤ m
    · obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).1 hle
      change partialAscentW22 ck (t + 1) + partialAscentW22 c k.1 = partialAscentW22 c (k.1 + (t + 1)) at hA
      change partialDropW22 ck (t + 1) + partialDropW22 c k.1 = partialDropW22 c (k.1 + (t + 1)) at hD
      have hS : partialStepW22 ck (t + 1) + partialStepW22 c k.1 = partialStepW22 c (k.1 + (t + 1)) := by
        unfold partialStepW22; omega
      have hmul : prefixRatioW22 ck (t + 1) * prefixRatioW22 c k.1 = prefixRatioW22 c (k.1 + (t + 1)) := by
        unfold prefixRatioW22; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have heq : prefixRatioW22 ck m / prefixRatioW22 ck (t + 1) =
          (prefixRatioW22 c m / prefixRatioW22 c (k.1 + (t + 1))) * prefixRatioW22 c k.1 := by
        rw [hPck_m, ← hmul]
        have hp1 := ne_of_gt (prefixRatioW22_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW22_pos c k.1)
        field_simp
      rw [heq]
      have hsuf1 : prefixRatioW22 c m / prefixRatioW22 c (k.1 + (t + 1)) ≤ 1 := by
        rw [div_le_one (prefixRatioW22_pos c _)]; exact hsuf (k.1 + (t + 1)) hle
      have hint := interval_prod_le_expanding_prefix_w22 c (Nat.zero_le k.1) (le_of_lt k.2)
      rw [prefixRatioW22_zero, div_one] at hint
      calc (prefixRatioW22 c m / prefixRatioW22 c (k.1 + (t + 1))) * prefixRatioW22 c k.1
          ≤ 1 * prefixRatioW22 c k.1 := mul_le_mul_of_nonneg_right hsuf1 (le_of_lt (prefixRatioW22_pos c k.1))
        _ = prefixRatioW22 c k.1 := one_mul _
        _ ≤ ∏ j ∈ Elt, blockRatioW22 c j := hint
    · have hgt : m < k.1 + (t + 1) := by omega
      obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).2 (le_of_lt hgt)
      change partialAscentW22 ck (t + 1) + partialAscentW22 c k.1 =
        (∑ j : Fin m, c.a j) + partialAscentW22 c (k.1 + (t + 1) - m) at hA
      change partialDropW22 ck (t + 1) + partialDropW22 c k.1 =
        (∑ j : Fin m, c.d j) + partialDropW22 c (k.1 + (t + 1) - m) at hD
      have hS : partialStepW22 ck (t + 1) + partialStepW22 c k.1 =
          S + partialStepW22 c (k.1 + (t + 1) - m) := by
        unfold partialStepW22; dsimp only [S]; rw [Finset.sum_add_distrib]; omega
      have hmul : prefixRatioW22 ck (t + 1) * prefixRatioW22 c k.1 =
          prefixRatioW22 c m * prefixRatioW22 c (k.1 + (t + 1) - m) := by
        unfold prefixRatioW22
        rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
            partialAscentW22_full, partialStepW22_full, hA, hS]
      have heq : prefixRatioW22 ck m / prefixRatioW22 ck (t + 1) =
          prefixRatioW22 c k.1 / prefixRatioW22 c (k.1 + (t + 1) - m) := by
        rw [hPck_m]
        have hp1 := ne_of_gt (prefixRatioW22_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW22_pos c (k.1 + (t + 1) - m))
        rw [div_eq_div_iff hp1 hp2]; linarith
      rw [heq]; exact interval_prod_le_expanding_prefix_w22 c (by omega) (le_of_lt k.2)
  have hprod_eq : (∏ j ∈ Elt, blockRatioW22 c j) =
      ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) / (2 : ℝ) ^ (∑ j ∈ Elt, c.d j) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_); unfold blockRatioW22; rw [div_pow, pow_add, div_div]
  set Asum := ∑ j ∈ Elt, c.a j
  set Dsum := ∑ j ∈ Elt, c.d j
  have hmb : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
    have hsum_ub : (∑ t ∈ Finset.range m, prefixRatioW22 ck m / prefixRatioW22 ck (t + 1)) ≤
        (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
      calc (∑ t ∈ Finset.range m, prefixRatioW22 ck m / prefixRatioW22 ck (t + 1))
          ≤ ∑ _t ∈ Finset.range m, (∏ j ∈ Elt, blockRatioW22 c j) :=
            Finset.sum_le_sum (fun t ht => hterm_le t ht)
        _ = (m : ℝ) * (∏ j ∈ Elt, blockRatioW22 c j) := by simp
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


private lemma geomSumW22_succ (x : ℝ) (p : ℕ) :
    geomSumW22 x (p + 1) = geomSumW22 x p + x ^ p := by
  unfold geomSumW22; exact Finset.sum_range_succ _ p

private lemma geomSumW22_mul_sub_one (x : ℝ) (p : ℕ) :
    (x - 1) * geomSumW22 x p = x ^ p - 1 := by
  induction p with
  | zero => simp [geomSumW22]
  | succ p ih => rw [geomSumW22_succ, mul_add, ih]; ring

private lemma geomSumW22_eq_div {x : ℝ} (hx : x ≠ 1) (p : ℕ) :
    geomSumW22 x p = (x ^ p - 1) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact geomSumW22_mul_sub_one x p

private lemma geomSumW22_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (p : ℕ) :
    geomSumW22 x p ≤ geomSumW22 y p := by
  unfold geomSumW22
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ hx hxy i)

private lemma geomSumW22_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    0 ≤ geomSumW22 x p := by
  unfold geomSumW22
  exact Finset.sum_nonneg (fun i _ => pow_nonneg hx i)

private lemma geomSumW22_le_of_le {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    geomSumW22 x a ≤ geomSumW22 x b := by
  unfold geomSumW22
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun i _ _ => pow_nonneg hx i)

private lemma geomBonusW22_succ (x : ℝ) (m : ℕ) :
    geomBonusW22 x (m + 1) = geomBonusW22 x m + geomSumW22 x m := by
  unfold geomBonusW22; exact Finset.sum_range_succ _ m

private lemma geomBonusW22_mul_sub_one (x : ℝ) (m : ℕ) :
    (x - 1) * geomBonusW22 x m = geomSumW22 x m - (m : ℝ) := by
  induction m with
  | zero => simp [geomBonusW22, geomSumW22]
  | succ m ih =>
      rw [geomBonusW22_succ, geomSumW22_succ, mul_add, ih, geomSumW22_mul_sub_one]
      push_cast; ring

private lemma geomBonusW22_eq_div {x : ℝ} (hx : x ≠ 1) (m : ℕ) :
    geomBonusW22 x m = (geomSumW22 x m - (m : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact geomBonusW22_mul_sub_one x m

private lemma geomBonusW22_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) :
    geomBonusW22 x m ≤ geomBonusW22 y m := by
  unfold geomBonusW22
  exact Finset.sum_le_sum (fun i _ => geomSumW22_mono hx hxy i)

private lemma geomBonusW22_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ geomBonusW22 x m := by
  unfold geomBonusW22
  exact Finset.sum_nonneg (fun i _ => geomSumW22_nonneg hx i)

private lemma expanding_prefix_sum_le_propagated_bonus_w22 {m : ℕ} {δ : ℝ}
    (c : W22GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW22 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW22 c m ≤ prefixRatioW22 c s)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW22 c → δ ≤ (c.d j : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∀ u : ℕ, u ≤ m →
      ∑ j ∈ (expandingSetW22 c).filter (fun j : Fin m => j.1 < u), (c.a j : ℝ) ≤
        geomSumW22 x ((expandingSetW22 c).filter (fun j : Fin m => j.1 < u)).card * L -
          δ * geomBonusW22 x ((expandingSetW22 c).filter (fun j : Fin m => j.1 < u)).card := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  intro u; induction u with
  | zero => intro _; simp [geomSumW22, geomBonusW22]
  | succ u ih =>
      intro hu
      have hlt : u < m := by omega
      have ih' := ih (by omega)
      set E_u := (expandingSetW22 c).filter (fun j : Fin m => j.1 < u)
      set E_u1 := (expandingSetW22 c).filter (fun j : Fin m => j.1 < u + 1)
      by_cases hmem : (⟨u, hlt⟩ : Fin m) ∈ expandingSetW22 c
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
        have hmb := universal_master_block_log_bound_with_drop_w22 c hnt hsuf ⟨u, hlt⟩; dsimp only at hmb
        change (c.a ⟨u, hlt⟩ : ℝ) < L + (x - 1) * (∑ j ∈ E_u, (c.a j : ℝ)) - ∑ j ∈ E_u, (c.d j : ℝ) at hmb
        have hD_ge : δ * (E_u.card : ℝ) ≤ ∑ j ∈ E_u, (c.d j : ℝ) := by
          calc δ * (E_u.card : ℝ) = ∑ _j ∈ E_u, δ := by simp [mul_comm]
            _ ≤ ∑ j ∈ E_u, (c.d j : ℝ) :=
              Finset.sum_le_sum (fun j hj => hδ j (Finset.mem_filter.mp hj).1)
        have hmul := mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ x - 1)
        have hgs := geomSumW22_mul_sub_one x E_u.card
        have hgb := geomBonusW22_mul_sub_one x E_u.card
        have ha_lt : (c.a ⟨u, hlt⟩ : ℝ) < x ^ E_u.card * L - δ * geomSumW22 x E_u.card := by
          have h1 : (x - 1) * (geomSumW22 x E_u.card * L - δ * geomBonusW22 x E_u.card) =
              x ^ E_u.card * L - L - δ * geomSumW22 x E_u.card + δ * (E_u.card : ℝ) := by
            calc (x - 1) * (geomSumW22 x E_u.card * L - δ * geomBonusW22 x E_u.card)
                = ((x - 1) * geomSumW22 x E_u.card) * L - δ * ((x - 1) * geomBonusW22 x E_u.card) := by ring
              _ = (x ^ E_u.card - 1) * L - δ * (geomSumW22 x E_u.card - (E_u.card : ℝ)) := by rw [hgs, hgb]
              _ = x ^ E_u.card * L - L - δ * geomSumW22 x E_u.card + δ * (E_u.card : ℝ) := by ring
          linarith
        rw [hset, Finset.sum_insert hnotmem, Finset.card_insert_of_notMem hnotmem,
            geomSumW22_succ, geomBonusW22_succ]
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
private lemma block_lt_x_pow_e_sub_bonus_w22 {m : ℕ} {δ : ℝ} (c' : W22GeneralMCircuitPos m)
    (hnt' : IsNontrivialMCircuitW22 c')
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW22 c' m ≤ prefixRatioW22 c' s)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW22 c' → δ ≤ (c'.d j : ℝ))
    (k : Fin m) :
    let K := ∑ j : Fin m, c'.a j
    let S := ∑ j : Fin m, (c'.a j + c'.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    (c'.a k : ℝ) < x ^ (expandingPrefixCountW22 c' k) * L - δ * geomSumW22 x (expandingPrefixCountW22 c' k) := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hmb := universal_master_block_log_bound_with_drop_w22 c' hnt' hsuf k
  have hpre := expanding_prefix_sum_le_propagated_bonus_w22 c' hnt' hsuf hδ k.1 (le_of_lt k.2)
  dsimp only at hmb hpre
  set E_k := (expandingSetW22 c').filter (fun j : Fin m => j.1 < k.1)
  change (c'.a k : ℝ) < L + (x - 1) * (∑ j ∈ E_k, (c'.a j : ℝ)) - ∑ j ∈ E_k, (c'.d j : ℝ) at hmb
  change ∑ j ∈ E_k, (c'.a j : ℝ) ≤ geomSumW22 x E_k.card * L - δ * geomBonusW22 x E_k.card at hpre
  have hD_ge : δ * (E_k.card : ℝ) ≤ ∑ j ∈ E_k, (c'.d j : ℝ) := by
    calc δ * (E_k.card : ℝ) = ∑ _j ∈ E_k, δ := by simp [mul_comm]
      _ ≤ ∑ j ∈ E_k, (c'.d j : ℝ) :=
        Finset.sum_le_sum (fun j hj => hδ j (Finset.mem_filter.mp hj).1)
  have hmul := mul_le_mul_of_nonneg_left hpre (by linarith : (0 : ℝ) ≤ x - 1)
  have hgs := geomSumW22_mul_sub_one x E_k.card
  have hgb := geomBonusW22_mul_sub_one x E_k.card
  have h1 : (x - 1) * (geomSumW22 x E_k.card * L - δ * geomBonusW22 x E_k.card) =
      x ^ E_k.card * L - L - δ * geomSumW22 x E_k.card + δ * (E_k.card : ℝ) := by
    calc (x - 1) * (geomSumW22 x E_k.card * L - δ * geomBonusW22 x E_k.card)
        = ((x - 1) * geomSumW22 x E_k.card) * L - δ * ((x - 1) * geomBonusW22 x E_k.card) := by ring
      _ = (x ^ E_k.card - 1) * L - δ * (geomSumW22 x E_k.card - (E_k.card : ℝ)) := by rw [hgs, hgb]
      _ = x ^ E_k.card * L - L - δ * geomSumW22 x E_k.card + δ * (E_k.card : ℝ) := by ring
  change (c'.a k : ℝ) < x ^ E_k.card * L - δ * geomSumW22 x E_k.card
  linarith

private lemma rotateMCircuitW22_expanding_drop_ge {m : ℕ} {δ : ℝ} (c : W22GeneralMCircuitPos m)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW22 c → δ ≤ (c.d j : ℝ)) (r : ℕ) :
    ∀ j : Fin m, j ∈ expandingSetW22 (rotateMCircuitW22 c r) → δ ≤ ((rotateMCircuitW22 c r).d j : ℝ) := by
  intro j hj
  have hm0 : 0 < m := by have := c.hm; omega
  have hmem : (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW22 c := by
    simp only [expandingSetW22, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  exact hδ _ hmem


private lemma sigPrefixCountW22_eq_card {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (k : ℕ) :
    sigPrefixCountW22 hm σ r k =
      ((Finset.range k).filter (fun i => σ ⟨(i + r.1) % m, Nat.mod_lt _ hm⟩)).card := by
  induction k with
  | zero => simp [sigPrefixCountW22]
  | succ k ih =>
      simp only [sigPrefixCountW22, Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), ih]
      · rw [ih, add_zero]

private lemma sigPrefixCountW22_le_self {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (k : ℕ) :
    sigPrefixCountW22 hm σ r k ≤ k := by
  induction k with
  | zero => simp [sigPrefixCountW22]
  | succ k ih => simp only [sigPrefixCountW22]; split_ifs <;> omega

private lemma sigWeightNumAuxW22_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {p q : ℕ} (hq : 1 ≤ q) : ∀ n : ℕ, n ≤ m →
    (sigWeightNumAuxW22 hm σ r p q n : ℝ) =
      (q : ℝ) ^ m * ∑ k ∈ Finset.range n, ((p : ℝ) / (q : ℝ)) ^ (sigPrefixCountW22 hm σ r k) := by
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  intro n; induction n with
  | zero => intro _; simp [sigWeightNumAuxW22]
  | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [sigWeightNumAuxW22, Nat.cast_add, ih', Finset.sum_range_succ, mul_add]
      congr 1
      have he_le : sigPrefixCountW22 hm σ r n ≤ m := le_trans (sigPrefixCountW22_le_self hm σ r n) (by omega)
      have hqm : (q : ℝ) ^ m = (q : ℝ) ^ (sigPrefixCountW22 hm σ r n) * (q : ℝ) ^ (m - sigPrefixCountW22 hm σ r n) := by
        rw [← pow_add, Nat.add_sub_cancel' he_le]
      push_cast; rw [div_pow, hqm]; field_simp

private lemma sigWeightNumW22_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {p q : ℕ} (hq : 1 ≤ q) :
    (sigWeightNumW22 hm σ r p q : ℝ) = (q : ℝ) ^ m * sigWeightW22 ((p : ℝ) / (q : ℝ)) hm σ r :=
  sigWeightNumAuxW22_cast hm σ r hq m le_rfl

private lemma sigWeightW22_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    sigWeightW22 x hm σ r ≤ sigWeightW22 y hm σ r := by
  unfold sigWeightW22
  exact Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ hx hxy _)

private lemma sigBonusW22_mul_sub_one (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) :
    (x - 1) * sigBonusW22 x hm σ r = sigWeightW22 x hm σ r - (m : ℝ) := by
  unfold sigBonusW22 sigWeightW22
  rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.range m, (x - 1) * geomSumW22 x (sigPrefixCountW22 hm σ r k)
      = ∑ k ∈ Finset.range m, (x ^ (sigPrefixCountW22 hm σ r k) - 1) :=
        Finset.sum_congr rfl (fun k _ => geomSumW22_mul_sub_one x _)
    _ = (∑ k ∈ Finset.range m, x ^ (sigPrefixCountW22 hm σ r k)) - ∑ _k ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_sub_distrib _ _
    _ = (∑ k ∈ Finset.range m, x ^ (sigPrefixCountW22 hm σ r k)) - (m : ℝ) := by simp

private lemma sigBonusW22_eq_div {x : ℝ} (hx : x ≠ 1) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) :
    sigBonusW22 x hm σ r = (sigWeightW22 x hm σ r - (m : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact sigBonusW22_mul_sub_one x hm σ r

private lemma sigBonusW22_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    sigBonusW22 x hm σ r ≤ sigBonusW22 y hm σ r := by
  unfold sigBonusW22
  exact Finset.sum_le_sum (fun k _ => geomSumW22_mono hx hxy _)

private lemma sigBonusW22_nonneg {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    0 ≤ sigBonusW22 x hm σ r := by
  unfold sigBonusW22
  exact Finset.sum_nonneg (fun k _ => geomSumW22_nonneg hx _)

private lemma sigWeightW22_eq_sum_pow {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    (p : Fin m → ℕ) (hp : ∀ k : Fin m, sigPrefixCountW22 hm σ r k.1 = p k) (x : ℝ) :
    sigWeightW22 x hm σ r = ∑ k : Fin m, x ^ (p k) := by
  unfold sigWeightW22
  rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ sigPrefixCountW22 hm σ r k) m]
  exact Finset.sum_congr rfl (fun k _ => by rw [hp k])

end CoreStructuresAndUltraSharpLogBounds


/-! ### §1. Universal Arbitrary-Topology Cyclic Signature Propagated `-d_j`-Bonus Theorem (`[KI2A]` + `[KJ2A]`++!) -/

section UniversalCyclicSignaturePropagatedBonus

private lemma universal_exact_propagated_drop_bonus_all_m_circuits_w22 {m : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (c : W22GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW22 c)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW22 c → δ ≤ (c.d j : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∃ r0 : Fin m,
      let c' := rotateMCircuitW22 c r0.1
      let W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW22 c' k)
      (⟨m - 1, by have := c.hm; omega⟩ ∉ expandingSetW22 c') ∧
      ((expandingSetW22 c).Nonempty → ⟨0, by have := c.hm; omega⟩ ∈ expandingSetW22 c') ∧
      (∀ k : Fin m, (c'.a k : ℝ) < x ^ (expandingPrefixCountW22 c' k) * L - δ * geomSumW22 x (expandingPrefixCountW22 c' k)) ∧
      ((K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1))) ∧
      (∀ W_star : ℝ, W_E ≤ W_star → δ * W_star ≤ (x - 1) * (K : ℝ) →
        (K : ℝ) < W_star * L - δ * ((W_star - (m : ℝ)) / (x - 1))) := by
  intro K S x L
  have hm1 := c.hm
  have hm0 : 0 < m := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w22.1
  have hx_gt1 : 1 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  have hxm1_ne : x - 1 ≠ 0 := ne_of_gt hxm1_pos
  have h3lt := (w22_nontrivial_r_ge_five_and_bernoulli c hnt).1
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
  obtain ⟨r0, hsuf, hlast_notE, hstart⟩ := exists_raney_boundary_suffix_le_one_w22 c hnt
  refine ⟨r0, hlast_notE, hstart, ?_⟩
  set c' := rotateMCircuitW22 c r0.1
  set W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW22 c' k)
  have hnt' := rotateMCircuitW22_nontrivial c hnt r0.1
  have hsums := rotateMCircuitW22_sums c r0.1
  have hδ' := rotateMCircuitW22_expanding_drop_ge c hδ r0.1
  have hpt : ∀ k : Fin m,
      (c'.a k : ℝ) < x ^ (expandingPrefixCountW22 c' k) * L - δ * geomSumW22 x (expandingPrefixCountW22 c' k) := by
    intro k
    have hb := block_lt_x_pow_e_sub_bonus_w22 c' hnt' hsuf hδ' k
    dsimp only at hb; rw [hsums.1, hsums.2.2] at hb; exact hb
  have hbon_sum : (∑ k : Fin m, geomSumW22 x (expandingPrefixCountW22 c' k)) = (W_E - (m : ℝ)) / (x - 1) := by
    rw [eq_div_iff hxm1_ne, mul_comm, Finset.mul_sum]
    calc ∑ k : Fin m, (x - 1) * geomSumW22 x (expandingPrefixCountW22 c' k)
        = ∑ k : Fin m, (x ^ (expandingPrefixCountW22 c' k) - 1) :=
          Finset.sum_congr rfl (fun k _ => geomSumW22_mul_sub_one x _)
      _ = (∑ k : Fin m, x ^ (expandingPrefixCountW22 c' k)) - ∑ _k : Fin m, (1 : ℝ) :=
          Finset.sum_sub_distrib _ _
      _ = W_E - (m : ℝ) := by simp [W_E]
  have hglob : (K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1)) := by
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hpt k)
    rw [← Nat.cast_sum, hsums.1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hbon_sum] at hsum
    exact hsum
  have hWE_pos : 0 < W_E := by
    have h1 : (m : ℝ) ≤ W_E := by
      calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
        _ ≤ ∑ k : Fin m, x ^ (expandingPrefixCountW22 c' k) :=
          Finset.sum_le_sum (fun k _ => one_le_pow₀ (le_of_lt hx_gt1))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    linarith
  have hWE_ge_m : (m : ℝ) ≤ W_E := by
    calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
      _ ≤ ∑ k : Fin m, x ^ (expandingPrefixCountW22 c' k) :=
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
private lemma neg_log_bernoulli_bound_w22 {m g p q K S : ℕ}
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
private lemma universal_propagated_bonus_fractional_resonance_r_kill_w22 {m g p q : ℕ} {W E_bon δ : ℝ}
    (c : W22GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW22 c)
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
  obtain ⟨h3lt, hdiv⟩ := w22_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨_, hbern⟩ := hdiv hgS hgK
  have hL_lt := neg_log_bernoulli_bound_w22 hm1 h3lt hgK hK1 hq hbern hfrac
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
private lemma two_branch_propagated_bonus_r_kill_helper_w22
    {m g p1 p2 q2 Rmax : ℕ} {W Wlo Whi E_bon Elo δ xhi : ℝ}
    (c : W22GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW22 c)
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
  obtain ⟨_, hdiv⟩ := w22_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hxW_lt : (Real.log 3 / Real.log 2) * W ≤ xhi * Whi :=
    mul_le_mul (le_of_lt hx_hi) hW_hi (le_of_lt hW_pos) (by linarith [log3_div_log2_ultra_sharp_bounds_w22.1])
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
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w22 c hnt hgS hgK (by decide) hW_pos hK_lt hfp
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
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w22 c hnt hgS hgK hq2 hW_pos hK_lt hfp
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
nontrivial positive `3x + 1` `m`-circuit `c` satisfying `HasExpandingMaskW22 σ c`, and **EVERY**
`δ ≥ 0` with `∀ j ∈ expandingSetW22 c, δ ≤ (c.d j : ℝ)` (`δ = 1` unconditionally via `c.hd_pos`!):
there exist a Raney-boundary rotation `r0 : Fin m` (`c' := rotateMCircuitW22 c r0.1`) and a
cyclic signature alignment `r_opt : Fin m` such that:
1. **Pointwise Prefix Dominance**: `∀ k : Fin m, expandingPrefixCountW22 c' k ≤ sigPrefixCountW22 hm0 σ r_opt k.1`;
2. **Weight Dominance**: `W_E(c') ≤ sigWeightW22 x hm0 σ r_opt`;
3. **Exact-Signature `(- | +)` Boundary Sharpening**: if `HasExactExpandingSignatureW22 σ c` and
   `(expandingSetW22 c).Nonempty`, then `σ r_opt = true ∧ σ ⟨(m - 1 + r_opt.1) % m, _⟩ = false`;
4. **Universal Propagated `-d_j`-Bonus Ceiling**: for **ANY** upper envelope `W_star` dominating
   `sigWeightW22 x hm0 σ r_opt` (in particular, ANY `W_star` with `∀ r : Fin m, sigWeightW22 x hm0 σ r ≤ W_star`!)
   satisfying `δ * W_star ≤ (x - 1) * K`:
   **`(K : ℝ) < W_star * L - δ * ((W_star - m) / (x - 1))`**! -/
private lemma universal_cyclic_mask_propagated_drop_bonus_w22 {m : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (σ : Fin m → Bool) (c : W22GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW22 c)
    (hmask : HasExpandingMaskW22 σ c)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW22 c → δ ≤ (c.d j : ℝ)) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∃ r0 r_opt : Fin m,
      let c' := rotateMCircuitW22 c r0.1
      (∀ k : Fin m, expandingPrefixCountW22 c' k ≤ sigPrefixCountW22 hm0 σ r_opt k.1) ∧
      ((∑ k : Fin m, x ^ (expandingPrefixCountW22 c' k)) ≤ sigWeightW22 x hm0 σ r_opt) ∧
      ((∀ j : Fin m, j ∈ expandingSetW22 c ↔ σ ⟨(j.1 + (r_opt.1 + m - r0.1) % m) % m, Nat.mod_lt _ hm0⟩ = true) →
        (expandingSetW22 c).Nonempty →
        σ r_opt = true ∧ σ ⟨(m - 1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = false) ∧
      (∀ W_star : ℝ, sigWeightW22 x hm0 σ r_opt ≤ W_star → δ * W_star ≤ (x - 1) * (K : ℝ) →
        (K : ℝ) < W_star * L - δ * ((W_star - (m : ℝ)) / (x - 1))) := by
  intro hm0 K S x L
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w22.1
  have hx_gt1 : 1 < x := by linarith
  obtain ⟨r0, hlast_notE, hstart, _, _, htrans⟩ :=
    universal_exact_propagated_drop_bonus_all_m_circuits_w22 hδ_nn c hnt hδ
  obtain ⟨s, hs⟩ := hmask
  set c' := rotateMCircuitW22 c r0.1
  set r_opt : Fin m := ⟨(r0.1 + s.1) % m, Nat.mod_lt _ hm0⟩
  refine ⟨r0, r_opt, ?_⟩
  have hmask' : ∀ j : Fin m, j ∈ expandingSetW22 c' →
      σ ⟨(j.1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = true := by
    intro j hj
    have hj_c : (⟨(j.1 + r0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW22 c := by
      simp only [expandingSetW22, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    have h1 := hs _ hj_c
    have hidx : (⟨((j.1 + r0.1) % m + s.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨(j.1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ := by
      apply Fin.ext; dsimp only [r_opt]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
    rwa [hidx] at h1
  have hpt : ∀ k : Fin m, expandingPrefixCountW22 c' k ≤ sigPrefixCountW22 hm0 σ r_opt k.1 := by
    intro k
    rw [sigPrefixCountW22_eq_card]
    unfold expandingPrefixCountW22
    refine Finset.card_le_card_of_injOn (fun j : Fin m => j.1) ?_ (fun i _ j _ hij => Fin.ext hij)
    intro j hj
    have hjE := (Finset.mem_filter.mp hj).1
    have hjlt := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨hjlt, hmask' j hjE⟩
  have hWE_le : (∑ k : Fin m, x ^ (expandingPrefixCountW22 c' k)) ≤ sigWeightW22 x hm0 σ r_opt := by
    unfold sigWeightW22
    rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ sigPrefixCountW22 hm0 σ r_opt k) m]
    exact Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) (hpt k))
  have hbdry : (∀ j : Fin m, j ∈ expandingSetW22 c ↔ σ ⟨(j.1 + (r_opt.1 + m - r0.1) % m) % m, Nat.mod_lt _ hm0⟩ = true) →
      (expandingSetW22 c).Nonempty →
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
      have hj0E : j0 ∈ expandingSetW22 c := (hexact j0).mpr (by rw [hj0_idx]; exact htrue)
      have hlastE : ⟨m - 1, by omega⟩ ∈ expandingSetW22 c' := by
        simp only [expandingSetW22, Finset.mem_filter, Finset.mem_univ, true_and] at hj0E ⊢
        exact hj0E
      exact hlast_notE hlastE
    exact ⟨h0_true, hm1_false⟩
  exact ⟨hpt, hWE_le, hbdry, fun W_star hW hδW => htrans W_star (le_trans hWE_le hW) hδW⟩


end UniversalCyclicSignaturePropagatedBonus


/-! ### §1. Tripled Zero-Exception `1 ≤ m ≤ 787` Upgrade & Universal ALL-`m` Self-Bootstrapped Super-Growth (`[KK2A]`++) -/

section TripledZeroExceptionAndAllMSelfBootstrap

/-- Positive-slack Bernoulli log bound: `((m/g + m/3^r)^q < 2^p) ⇒ L < r * x + p / q`. -/
private lemma L_lt_rx_plus_frac_w22 {m K S g p q : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 1 ≤ q)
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
private lemma L_lt_rx_minus_log2_half_w22 {m K S g : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g)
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
private lemma geomSumW22_ge_pow_pred {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    x ^ (m - 1) ≤ geomSumW22 x m := by
  unfold geomSumW22
  exact Finset.single_le_sum (f := fun k => x ^ k) (fun k _ => pow_nonneg hx k)
    (Finset.mem_range.mpr (by omega))

private lemma geomSumW22_succ_mul (x : ℝ) (k : ℕ) :
    geomSumW22 x (k + 1) = 1 + x * geomSumW22 x k := by
  unfold geomSumW22
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ'])

private lemma two_mul_lt_x_geomSumW22 {m : ℕ} (hm : 2 ≤ m) :
    2 * (m : ℝ) < (Real.log 3 / Real.log 2) * geomSumW22 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w22.2.1
  induction m, hm using Nat.le_induction with
  | base =>
      have hG2 : geomSumW22 x 2 = 1 + x := by
        unfold geomSumW22; simp [Finset.sum_range_succ]
      rw [hG2]; push_cast; nlinarith
  | succ k hk ih =>
      rw [geomSumW22_succ_mul, Nat.cast_add, Nat.cast_one]
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : x * (2 * (k : ℝ)) < x * (x * geomSumW22 x k) := mul_lt_mul_of_pos_left ih (by linarith)
      nlinarith only [h1, hx_lo, hk_r]

private lemma two_mul_add_one_lt_x_geomSumW22 {m : ℕ} (hm : 3 ≤ m) :
    2 * (m : ℝ) + 1 < (Real.log 3 / Real.log 2) * geomSumW22 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w22.2.1
  induction m, hm using Nat.le_induction with
  | base =>
      have hG3 : geomSumW22 x 3 = 1 + x + x ^ 2 := by
        unfold geomSumW22; simp [Finset.sum_range_succ]
      rw [hG3]; push_cast
      have hx2 : (1054 / 665 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) 2
      nlinarith only [hx_lo, hx2]
  | succ k hk ih =>
      rw [geomSumW22_succ_mul, Nat.cast_add, Nat.cast_one]
      have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : x * (2 * (k : ℝ) + 1) < x * (x * geomSumW22 x k) := mul_lt_mul_of_pos_left ih (by linarith)
      nlinarith only [h1, hx_lo, hk_r]

private lemma geomSumW22_gt_59049_of_ge_122 {m : ℕ} (hm : 122 ≤ m) :
    (59049 : ℝ) < geomSumW22 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w22.2.1
  have hx_gt1 : 1 < x := by linarith
  have hx5 : (9 : ℝ) < x ^ 5 := by
    have h1 : (9 : ℝ) < (1054 / 665 : ℝ) ^ 5 := by norm_num
    have h2 : (1054 / 665 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) 5
    linarith
  have h25 : (59049 : ℝ) < x ^ 25 := by
    have hpow : (9 : ℝ) ^ 5 < (x ^ 5) ^ 5 := pow_lt_pow_left₀ hx5 (by norm_num) (by decide)
    rw [← pow_mul] at hpow; norm_num at hpow; exact hpow
  have hmono : x ^ 25 ≤ x ^ (m - 1) := pow_le_pow_right₀ (le_of_lt hx_gt1) (by omega)
  exact lt_of_lt_of_le h25 (le_trans hmono (geomSumW22_ge_pow_pred (by linarith) (by omega)))

private lemma geomSumW22_gt_4782969_of_ge_243 {m : ℕ} (hm : 243 ≤ m) :
    (4782969 : ℝ) < geomSumW22 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w22.2.1
  have hx_gt1 : 1 < x := by linarith
  have hx5 : (9 : ℝ) < x ^ 5 := by
    have h1 : (9 : ℝ) < (1054 / 665 : ℝ) ^ 5 := by norm_num
    have h2 : (1054 / 665 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) 5
    linarith
  have h35 : (4782969 : ℝ) < x ^ 35 := by
    have hpow : (9 : ℝ) ^ 7 < (x ^ 5) ^ 7 := pow_lt_pow_left₀ hx5 (by norm_num) (by decide)
    rw [← pow_mul] at hpow; norm_num at hpow; exact hpow
  have hmono : x ^ 35 ≤ x ^ (m - 1) := pow_le_pow_right₀ (le_of_lt hx_gt1) (by omega)
  exact lt_of_lt_of_le h35 (le_trans hmono (geomSumW22_ge_pow_pred (by linarith) (by omega)))

private lemma geomSumW22_gt_25_of_ge_6 {m : ℕ} (hm : 6 ≤ m) :
    (25 : ℝ) < geomSumW22 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w22.2.1
  have h6 : (25 : ℝ) < geomSumW22 (1054 / 665 : ℝ) 6 := by
    rw [geomSumW22_eq_div (by norm_num)]; norm_num
  have hmono_x : geomSumW22 (1054 / 665 : ℝ) 6 ≤ geomSumW22 x 6 :=
    geomSumW22_mono (by norm_num) (le_of_lt hx_lo) 6
  have hmono_m : geomSumW22 x 6 ≤ geomSumW22 x m :=
    geomSumW22_le_of_le (by linarith) hm
  linarith

private lemma geomBonusW22_gt_geomSumW22_of_ge_6 {m : ℕ} (hm : 6 ≤ m) :
    geomSumW22 (Real.log 3 / Real.log 2) m <
      (geomSumW22 (Real.log 3 / Real.log 2) m - (m : ℝ)) / ((Real.log 3 / Real.log 2) - 1) := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w22.2.1
  have hx_hi : x < (24727 : ℝ) / 15601 := log3_div_log2_ultra_sharp_bounds_w22.2.2.1
  have hxm1_pos : 0 < x - 1 := by linarith
  rw [lt_div_iff₀ hxm1_pos]
  -- Equivalent to `(m : ℝ) < (2 - x) * geomSumW22 x m`!
  suffices h : (m : ℝ) < (2 - x) * geomSumW22 x m by linarith
  induction m, hm using Nat.le_induction with
  | base =>
      have hG6 := geomSumW22_gt_25_of_ge_6 le_rfl
      push_cast; nlinarith
  | succ k hk ih =>
      rw [geomSumW22_succ_mul, Nat.cast_add, Nat.cast_one]
      have hk_r : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : x * (k : ℝ) < x * ((2 - x) * geomSumW22 x k) := mul_lt_mul_of_pos_left ih (by linarith)
      have hrew : (2 - x) * (1 + x * geomSumW22 x k) = (2 - x) + x * ((2 - x) * geomSumW22 x k) := by ring
      rw [hrew]; nlinarith only [h1, hx_lo, hx_hi, hk_r]

private lemma two_mul_lt_three_pow_w22 {r : ℕ} (hr : 1 ≤ r) : 2 * r < 3 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [pow_succ]
      omega

private lemma four_hundred_mul_lt_three_pow_w22 {r : ℕ} (hr : 8 ≤ r) : 400 * r < 3 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [pow_succ]
      omega

/-- **THEOREM 1 (`[KK2A]` TRIPLED ZERO-EXCEPTION UPGRADE: `1 ≤ m ≤ 787`!)**:
For **EVERY `1 ≤ m ≤ 787`**, **EVERY** completely unrestricted nontrivial positive `3x + 1`
`m`-circuit `c` (ZERO topology/sign-pattern assumptions!), and **EVERY** `g ≥ 1` dividing
`gcd(S, K)`: **`(g : ℝ) < (Real.log 3 / Real.log 2) * geomSumW22 (Real.log 3 / Real.log 2) m`**!
(`3.25×` past Wave 18's `242`, `30×` past Wave 16's `26`, via 1-line `81^10 < 25^10 * 2^17`!) -/
theorem universal_tripled_zero_exception_upgrade_seven_eighty_seven {m : ℕ}
    (hm1 : 1 ≤ m) (hm787 : m ≤ 787)
    (c : W22GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW22 c)
    {g : ℕ} (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    (g : ℝ) < (Real.log 3 / Real.log 2) * geomSumW22 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  set S := ∑ j : Fin m, (c.a j + c.d j)
  set r := K / g
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w22.2.1
  have hx_hi : x < (24727 : ℝ) / 15601 := log3_div_log2_ultra_sharp_bounds_w22.2.2.1
  have hx_gt1 : 1 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  obtain ⟨h3lt, hdiv⟩ := w22_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, hbern⟩ := hdiv hgS hgK
  change 5 ≤ r at hr5
  have hK_eq : g * r = K := Nat.mul_div_cancel' hgK
  have hg1 : 1 ≤ g := by
    by_contra h; push Not at h
    have hg0 : g = 0 := by omega
    rw [hg0, zero_mul] at hK_eq
    have hK_pos : 0 < K := by
      have h1 : 1 ≤ c.a ⟨0, by omega⟩ := c.ha_pos _
      have h2 : c.a ⟨0, by omega⟩ ≤ K :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hK_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hK_eq.symm
  have hG_nn : 0 ≤ geomSumW22 x m := geomSumW22_nonneg (by linarith) m
  by_contra hge; push Not at hge
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have hG1 : geomSumW22 x 1 = 1 := by unfold geomSumW22; simp
    rw [hG1, mul_one] at hge
    have hg2 : 2 ≤ g := by
      by_contra h; push Not at h
      have : g = 1 := by omega
      rw [this, Nat.cast_one] at hge; linarith
    have h243 : 243 * 1 + 1 * g ≤ 243 * g := by omega
    have hL_le := L_le_r_x_of_243_w22 (by decide) h3lt hr5 hbern h243
    obtain ⟨r0, _, _, _, _, htrans⟩ :=
      universal_exact_propagated_drop_bonus_all_m_circuits_w22 (δ := 0) (le_refl 0) c hnt (fun _ _ => Nat.cast_nonneg _)
    have hK_lt := htrans (geomSumW22 x 1) (by
      have h0 : expandingPrefixCountW22 (rotateMCircuitW22 c r0.1) 0 = 0 := by
        unfold expandingPrefixCountW22; simp
      rw [hG1, Fin.sum_univ_one, h0, pow_zero]) (by rw [zero_mul]; positivity)
    rw [hG1, one_mul, zero_mul, sub_zero] at hK_lt
    have : (g : ℝ) * (r : ℝ) < (r : ℝ) * x := lt_of_lt_of_le (by rwa [hK_r] at hK_lt) hL_le
    nlinarith only [this, hge, hr_pos]
  · -- `2 ≤ m ≤ 787`: obtain `K < G_m * L - δ * ((G_m - m) / (x - 1))` directly from universal bonus!
    have hm2 : 2 ≤ m := by omega
    obtain ⟨r0, _, _, _, _, htrans⟩ :=
      universal_exact_propagated_drop_bonus_all_m_circuits_w22 (δ := 1) (by norm_num) c hnt
        (fun j _ => by exact_mod_cast c.hd_pos j)
    have hWE_le : (∑ k : Fin m, x ^ expandingPrefixCountW22 (rotateMCircuitW22 c r0.1) k) ≤ geomSumW22 x m := by
      unfold geomSumW22
      rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ k) m]
      refine Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) ?_)
      unfold expandingPrefixCountW22
      calc ((expandingSetW22 (rotateMCircuitW22 c r0.1)).filter (fun j : Fin m => j.1 < k.1)).card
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
    have h1W_le : 1 * geomSumW22 x m ≤ (x - 1) * (K : ℝ) := by
      nlinarith
    have hK_lt := htrans (geomSumW22 x m) hWE_le h1W_le
    rw [one_mul] at hK_lt
    by_cases hm242 : m ≤ 242
    · -- Branch A: `2 ≤ m ≤ 242` -> `243 * m + m * g ≤ 243 * g` -> `L ≤ r * x` -> contradiction!
      have h243 : 243 * m + m * g ≤ 243 * g := by
        by_cases hm121 : m ≤ 121
        · have h2m : 2 * (m : ℝ) < (g : ℝ) := lt_of_lt_of_le (two_mul_lt_x_geomSumW22 hm2) hge
          have h2m_nat : 2 * m ≤ g := by
            have : (2 * m : ℕ) < g := by exact_mod_cast h2m
            omega
          nlinarith
        · have hG122 : (59049 : ℝ) < geomSumW22 x m := geomSumW22_gt_59049_of_ge_122 (by omega)
          have hg_gt : (59049 : ℝ) < (g : ℝ) := by nlinarith
          have hg_nat : 59049 ≤ g := by
            have : (59049 : ℕ) < g := by exact_mod_cast hg_gt
            omega
          nlinarith
      have hL_le := L_le_r_x_of_243_w22 hm1 h3lt hr5 hbern h243
      have hbon_nn : 0 ≤ (geomSumW22 x m - (m : ℝ)) / (x - 1) := by
        rw [← geomBonusW22_eq_div (ne_of_gt hx_gt1)]; exact geomBonusW22_nonneg (by linarith) m
      have h1 : (K : ℝ) < geomSumW22 x m * ((r : ℝ) * x) := by
        have := mul_le_mul_of_nonneg_left hL_le hG_nn
        linarith
      nlinarith
    · -- Branch B: `243 ≤ m ≤ 787` -> `m/g + m/243 < 81/25` -> `L < r*x + 17/10` -> `-E(m)` wins!
      have hm243 : 243 ≤ m := by omega
      have hG243 : (4782969 : ℝ) < geomSumW22 x m := geomSumW22_gt_4782969_of_ge_243 hm243
      have hg_gt_1000m : (1000 : ℝ) * (m : ℝ) < (g : ℝ) := by
        have hm_r : (m : ℝ) ≤ 787 := by exact_mod_cast hm787
        nlinarith
      have hpow5 : (243 : ℝ) ≤ (3 : ℝ) ^ r := by
        exact_mod_cast (calc 243 = 3 ^ 5 := by decide
          _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr5)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
      have hα_lt : (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r < (81 : ℝ) / 25 := by
        have h1 : (m : ℝ) / (g : ℝ) < 1 / 1000 := by
          rw [div_lt_div_iff₀ hg_pos (by norm_num)]; linarith
        have h2 : (m : ℝ) / (3 : ℝ) ^ r ≤ (787 : ℝ) / 243 := by
          have hm_le : (m : ℝ) ≤ 787 := by exact_mod_cast hm787
          calc (m : ℝ) / (3 : ℝ) ^ r ≤ (m : ℝ) / 243 := div_le_div_of_nonneg_left (le_of_lt hm_pos) (by norm_num) hpow5
            _ ≤ 787 / 243 := div_le_div_of_nonneg_right hm_le (by norm_num)
        linarith
      have hfrac_pow : ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ 10 < (2 : ℝ) ^ 17 := by
        have hpow_lt : ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ 10 < ((81 : ℝ) / 25) ^ 10 :=
          pow_lt_pow_left₀ hα_lt (by positivity) (by decide)
        have hnum : ((81 : ℝ) / 25) ^ 10 < (2 : ℝ) ^ 17 := by norm_num
        exact lt_trans hpow_lt hnum
      have hL_lt := L_lt_rx_plus_frac_w22 hm1 hg1 (by decide) h3lt hbern hfrac_pow
      have hK_lt2 : (K : ℝ) < geomSumW22 x m * ((r : ℝ) * x + (17 : ℝ) / 10) -
          (geomSumW22 x m - (m : ℝ)) / (x - 1) := by
        have hG_pos : 0 < geomSumW22 x m := lt_trans (by norm_num) hG243
        have := mul_lt_mul_of_pos_left hL_lt hG_pos
        linarith
      -- Multiply by `(x - 1) > 0` to clear denominator cleanly:
      have hmul := mul_lt_mul_of_pos_left hK_lt2 hxm1_pos
      have hdiv_c : (x - 1) * ((geomSumW22 x m - (m : ℝ)) / (x - 1)) = geomSumW22 x m - (m : ℝ) :=
        mul_div_cancel₀ _ (ne_of_gt hxm1_pos)
      have hm_le : (m : ℝ) ≤ 787 := by exact_mod_cast hm787
      -- `(x - 1) * K < (x - 1) * G_m * (r * x + 17/10) - (G_m - m)`
      -- i.e. `G_m * (1 - (17/10) * (x - 1)) - m < (x - 1) * (x * G_m - g) * r ≤ 0`!
      -- Check `1 - (17/10) * (x_hi - 1) > 1/200` (`1 - 1.7 * 0.5849625 = 0.00556 > 0.005 = 1/200`!)
      have hcoeff : (1 : ℝ) / 200 < 1 - ((17 : ℝ) / 10) * (x - 1) := by linarith
      have hR_le : (x - 1) * (x * geomSumW22 x m - (g : ℝ)) * (r : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hxm1_pos) (by linarith)) (le_of_lt hr_pos)
      have hrew : (x - 1) * (geomSumW22 x m * ((r : ℝ) * x + (17 : ℝ) / 10) - (geomSumW22 x m - (m : ℝ)) / (x - 1)) -
          (x - 1) * ((g : ℝ) * (r : ℝ)) =
          (x - 1) * (x * geomSumW22 x m - (g : ℝ)) * (r : ℝ) -
            (geomSumW22 x m * (1 - ((17 : ℝ) / 10) * (x - 1)) - (m : ℝ)) := by
        rw [mul_sub, hdiv_c]; ring
      rw [hK_r] at hmul
      nlinarith only [hmul, hrew, hR_le, hcoeff, hG243, hm_le]

/-- **THEOREM 2 (`[KK2A]` UPGRADED `3.25×` — UNIVERSAL ALL-`m ∈ [6, 787]` SELF-BOOTSTRAPPED SUPER-GROWTH!)**:
For **EVERY `6 ≤ m ≤ 787`**, **EVERY** completely unrestricted nontrivial positive `3x + 1`
`m`-circuit `c` (ZERO topology/sign-pattern assumptions, ZERO resonance luck!), and **EVERY**
top-band divisor `g ∣ gcd(S, K)` (`x * G_m(x) - 1 < g`):
1. **Automatic Exponential Self-Bootstrap**: **`g < 3 ^ (K / g)`**;
2. **Unconditional (`δ = 1`) Closed-Form `Ω(m (log_2 3)^{2m})` Kill**:
   **`(g : ℝ) * (G_m(x) * (Real.log (g / (2 * m)) / Real.log 2) + (G_m(x) - m) / (x - 1)) < (K : ℝ)`**;
3. **General `δ`-Drop-Amplified Super-Growth**: for ANY `δ ≥ 1` with `∀ j ∈ E(c), δ ≤ c.d j` and
   `δ * G_m(x) ≤ (x - 1) * K` (which holds AUTOMATICALLY whenever `δ ≤ 4`!):
   **`(g : ℝ) * (G_m(x) * (Real.log (g / (2 * m)) / Real.log 2) + δ * ((G_m(x) - m) / (x - 1))) < (K : ℝ)`**! -/
theorem universal_unrestricted_all_m_self_bootstrapped_super_growth_six_to_seven_eighty_seven {m : ℕ}
    (hm6 : 6 ≤ m) (hm787 : m ≤ 787)
    (c : W22GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW22 c)
    {g : ℕ} (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (htop : (Real.log 3 / Real.log 2) * geomSumW22 (Real.log 3 / Real.log 2) m - 1 < (g : ℝ)) :
    let x := Real.log 3 / Real.log 2
    let K := ∑ j : Fin m, c.a j
    let G := geomSumW22 x m
    g < 3 ^ (K / g) ∧
    (g : ℝ) * (G * (Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) + (G - (m : ℝ)) / (x - 1)) < (K : ℝ) ∧
    (∀ δ : ℝ, 1 ≤ δ → (∀ j : Fin m, j ∈ expandingSetW22 c → δ ≤ (c.d j : ℝ)) →
      (δ ≤ 4 ∨ δ * G ≤ (x - 1) * (K : ℝ)) →
      (g : ℝ) * (G * (Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) + δ * ((G - (m : ℝ)) / (x - 1))) < (K : ℝ)) := by
  dsimp only
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  set S := ∑ j : Fin m, (c.a j + c.d j)
  set G := geomSumW22 x m
  set r := K / g
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w22.2.1
  have hx_hi : x < (24727 : ℝ) / 15601 := log3_div_log2_ultra_sharp_bounds_w22.2.2.1
  have hx_gt1 : 1 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  have hG_gt25 : (25 : ℝ) < G := geomSumW22_gt_25_of_ge_6 hm6
  have hG_pos : 0 < G := lt_trans (by norm_num) hG_gt25
  have hg_lt_xG : (g : ℝ) < x * G :=
    universal_tripled_zero_exception_upgrade_seven_eighty_seven (by omega) hm787 c hnt hgS hgK
  have hdiff_lt1 : x * G - (g : ℝ) < 1 := by linarith
  obtain ⟨h3lt, hdiv⟩ := w22_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, hbern⟩ := hdiv hgS hgK
  change 5 ≤ r at hr5
  have hK_eq : g * r = K := Nat.mul_div_cancel' hgK
  have hg_gt38 : (38 : ℝ) < (g : ℝ) := by nlinarith
  have hg1 : 1 ≤ g := by
    have : (38 : ℕ) < g := by exact_mod_cast hg_gt38
    omega
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hK_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hK_eq.symm
  have hK_ge_5g : 5 * (g : ℝ) ≤ (K : ℝ) := by
    have : 5 * g ≤ K := calc 5 * g = g * 5 := mul_comm _ _
      _ ≤ g * r := Nat.mul_le_mul_left g hr5
      _ = K := hK_eq
    exact_mod_cast this
  -- Helper: any `δ ≥ 0` with `∀ j ∈ E, δ ≤ c.d j` and `δ * G ≤ (x - 1) * K` yields `K < G * L - δ * ((G - m)/(x - 1))`!
  have hmaster_δ : ∀ δ : ℝ, 0 ≤ δ → (∀ j : Fin m, j ∈ expandingSetW22 c → δ ≤ (c.d j : ℝ)) →
      δ * G ≤ (x - 1) * (K : ℝ) →
      (K : ℝ) < G * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2) -
        δ * ((G - (m : ℝ)) / (x - 1)) := by
    intro δ hδ_nn hδ hδG
    obtain ⟨r0, _, _, _, _, htrans⟩ :=
      universal_exact_propagated_drop_bonus_all_m_circuits_w22 hδ_nn c hnt hδ
    have hWE_le : (∑ k : Fin m, x ^ expandingPrefixCountW22 (rotateMCircuitW22 c r0.1) k) ≤ G := by
      dsimp only [G]; unfold geomSumW22
      rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ k) m]
      refine Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) ?_)
      unfold expandingPrefixCountW22
      calc ((expandingSetW22 (rotateMCircuitW22 c r0.1)).filter (fun j : Fin m => j.1 < k.1)).card
          ≤ (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        _ ≤ k.1 := by
            have hinj : (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card ≤ (Finset.range k.1).card :=
              Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
                (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
                (fun i _ j _ hij => Fin.ext hij)
            simpa [Finset.card_range] using hinj
    exact htrans G hWE_le hδG
  have h4G_le : 4 * G ≤ (x - 1) * (K : ℝ) := by
    -- `g > x * G - 1 > 1.54 * G`, so `(x - 1) * 5 * g > 0.5849 * 5 * 1.54 * G = 4.50 * G > 4 * G`!
    nlinarith
  have h1G_le : 1 * G ≤ (x - 1) * (K : ℝ) := by linarith
  have hK_lt_1 := hmaster_δ 1 (by norm_num) (fun j _ => by exact_mod_cast c.hd_pos j) h1G_le
  rw [one_mul] at hK_lt_1
  -- STEP 1: Automatic Exponential Self-Bootstrap `g < 3 ^ r`!
  have hg_lt_3r : g < 3 ^ r := by
    by_cases hm242 : m ≤ 242
    · have h243 : 243 * m + m * g ≤ 243 * g := by
        by_cases hm121 : m ≤ 121
        · have h2m1 : 2 * (m : ℝ) + 1 < x * G := two_mul_add_one_lt_x_geomSumW22 (by omega)
          have h2m_nat : 2 * m ≤ g := by
            have : (2 * m : ℕ) < g := by exact_mod_cast (show (2 * m : ℝ) < (g : ℝ) by linarith)
            omega
          nlinarith
        · have hG122 : (59049 : ℝ) < G := geomSumW22_gt_59049_of_ge_122 (by omega)
          have hg_nat : 59049 ≤ g := by
            have : (59049 : ℕ) < g := by exact_mod_cast (show (59049 : ℝ) < (g : ℝ) by nlinarith)
            omega
          nlinarith
      have hL_le := L_le_r_x_of_243_w22 (by omega) h3lt hr5 hbern h243
      have hK_lt_rx : (K : ℝ) < G * ((r : ℝ) * x) - (G - (m : ℝ)) / (x - 1) := by
        have := mul_le_mul_of_nonneg_left hL_le (le_of_lt hG_pos)
        linarith
      have hbon_gt_G : G < (G - (m : ℝ)) / (x - 1) := geomBonusW22_gt_geomSumW22_of_ge_6 hm6
      have hG_lt_r : G < (r : ℝ) := by nlinarith
      have hg_lt_2r : (g : ℝ) < 2 * (r : ℝ) := by nlinarith
      have hg_lt_2r_nat : g < 2 * r := by exact_mod_cast hg_lt_2r
      exact lt_trans hg_lt_2r_nat (two_mul_lt_three_pow_w22 (by omega))
    · have hm243 : 243 ≤ m := by omega
      have hG243 : (4782969 : ℝ) < G := geomSumW22_gt_4782969_of_ge_243 hm243
      have hm_le : (m : ℝ) ≤ 787 := by exact_mod_cast hm787
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hg_gt_1000m : (1000 : ℝ) * (m : ℝ) < (g : ℝ) := by nlinarith
      have hpow5 : (243 : ℝ) ≤ (3 : ℝ) ^ r := by
        exact_mod_cast (calc 243 = 3 ^ 5 := by decide
          _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr5)
      have hα_lt : (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r < (81 : ℝ) / 25 := by
        have h1 : (m : ℝ) / (g : ℝ) < 1 / 1000 := by
          rw [div_lt_div_iff₀ hg_pos (by norm_num)]; linarith
        have h2 : (m : ℝ) / (3 : ℝ) ^ r ≤ (787 : ℝ) / 243 := by
          calc (m : ℝ) / (3 : ℝ) ^ r ≤ (m : ℝ) / 243 := div_le_div_of_nonneg_left (le_of_lt hm_pos) (by norm_num) hpow5
            _ ≤ 787 / 243 := div_le_div_of_nonneg_right hm_le (by norm_num)
        linarith
      have hfrac_pow : ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ 10 < (2 : ℝ) ^ 17 := by
        have hpow_lt : ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ 10 < ((81 : ℝ) / 25) ^ 10 :=
          pow_lt_pow_left₀ hα_lt (by positivity) (by decide)
        have hnum : ((81 : ℝ) / 25) ^ 10 < (2 : ℝ) ^ 17 := by norm_num
        exact lt_trans hpow_lt hnum
      have hL_lt := L_lt_rx_plus_frac_w22 (by omega) hg1 (by decide) h3lt hbern hfrac_pow
      have hK_lt2 : (K : ℝ) < G * ((r : ℝ) * x + (17 : ℝ) / 10) - (G - (m : ℝ)) / (x - 1) := by
        have := mul_lt_mul_of_pos_left hL_lt hG_pos
        linarith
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
        rw [mul_one] at h
        exact mul_lt_mul_of_pos_right h hr_pos
      have hcoeff : (1 : ℝ) / 200 < 1 - ((17 : ℝ) / 10) * (x - 1) := by linarith only [hx_hi]
      have hG_div200 : G < 200 * (r : ℝ) := by
        nlinarith only [hmul, hrew, h1_r, hcoeff, hG243, hm_le, hx_hi]
      have hr8 : 8 ≤ r := by
        have : (8 : ℝ) < (r : ℝ) := by linarith only [hG243, hG_div200]
        have : (8 : ℕ) < r := by exact_mod_cast this
        omega
      have hg_lt_400r : (g : ℝ) < 400 * (r : ℝ) := by nlinarith only [hg_lt_xG, hx_hi, hG_div200, hG_pos]
      have hg_lt_400r_nat : g < 400 * r := by exact_mod_cast hg_lt_400r
      exact lt_trans hg_lt_400r_nat (four_hundred_mul_lt_three_pow_w22 hr8)
  -- STEP 2: Plug `g < 3 ^ r` into exact Bernoulli to prove closed-form super-growth for ANY `δ`!
  have hL_boot := L_lt_rx_minus_log2_half_w22 (m := m) (by omega) hg1 h3lt hbern hg_lt_3r
  have hstep2 : ∀ δ : ℝ, 1 ≤ δ → (∀ j : Fin m, j ∈ expandingSetW22 c → δ ≤ (c.d j : ℝ)) →
      (δ ≤ 4 ∨ δ * G ≤ (x - 1) * (K : ℝ)) →
      (g : ℝ) * (G * (Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) + δ * ((G - (m : ℝ)) / (x - 1))) < (K : ℝ) := by
    intro δ hδ1 hδ hδ_or
    have hδG : δ * G ≤ (x - 1) * (K : ℝ) := by
      rcases hδ_or with hle4 | hdirect
      · nlinarith only [hle4, h4G_le, hG_pos]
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

end TripledZeroExceptionAndAllMSelfBootstrap


/-! ### §2. COMPLETELY UNRESTRICTED `63.72 BILLION` Odd-Step Kills (`49.51B` Unconditional! `[KK2A]` + `[KL2A]`) -/

section UnrestrictedSixtyThreeBillionKills

/-- General-`m` propagated `-d_j`-bonus two-branch kill wrapper (`ZERO` topology assumptions!). -/
private lemma general_m_propagated_r_kill_w22 {m g p1 p2 q2 Rmax : ℕ} {δ : ℝ}
    (c : W22GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW22 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq2 : 1 ≤ q2) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW22 c → δ ≤ (c.d j : ℝ))
    (hwk : δ * geomSumW22 (24727 / 15601 : ℝ) m ≤ 5 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (ha1 : ((m : ℝ) / (g : ℝ) + (m : ℝ) / 243) * (2 : ℝ) ^ p1 < 1)
    (hb1 : ((24727 / 15601 : ℝ) * geomSumW22 (24727 / 15601 : ℝ) m - (g : ℝ)) * 10 ≤
      geomSumW22 (1054 / 665 : ℝ) m * (p1 : ℝ) + δ * geomBonusW22 (1054 / 665 : ℝ) m)
    (ha2 : (((m : ℝ) / (g : ℝ) + (m : ℝ) / 177147) ^ q2) * (2 : ℝ) ^ p2 < 1)
    (hb2 : ((24727 / 15601 : ℝ) * geomSumW22 (24727 / 15601 : ℝ) m - (g : ℝ)) * (Rmax : ℝ) ≤
      geomSumW22 (1054 / 665 : ℝ) m * ((p2 : ℝ) / (q2 : ℝ)) + δ * geomBonusW22 (1054 / 665 : ℝ) m) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w22.2.1
  have hx_hi := log3_div_log2_ultra_sharp_bounds_w22.2.2.1
  have hx_gt1 : 1 < x := by linarith
  obtain ⟨_, hdiv⟩ := w22_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  obtain ⟨r0, _, _, _, _, htrans⟩ :=
    universal_exact_propagated_drop_bonus_all_m_circuits_w22 hδ_nn c hnt hδ
  have hWE_le : (∑ k : Fin m, x ^ expandingPrefixCountW22 (rotateMCircuitW22 c r0.1) k) ≤ geomSumW22 x m := by
    unfold geomSumW22
    rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ k) m]
    refine Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) ?_)
    unfold expandingPrefixCountW22
    calc ((expandingSetW22 (rotateMCircuitW22 c r0.1)).filter (fun j : Fin m => j.1 < k.1)).card
        ≤ (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ ≤ k.1 := by
          have hinj : (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card ≤ (Finset.range k.1).card :=
            Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
              (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
              (fun i _ j _ hij => Fin.ext hij)
          simpa [Finset.card_range] using hinj
  have hW_lo := geomSumW22_mono (by norm_num) (le_of_lt hx_lo) m
  have hW_hi := geomSumW22_mono (by linarith) (le_of_lt hx_hi) m
  have hWlo_pos : 0 < geomSumW22 (1054 / 665 : ℝ) m := by
    have h1 : (m : ℝ) ≤ geomSumW22 (1054 / 665 : ℝ) m := by
      unfold geomSumW22
      calc (m : ℝ) = ∑ _k ∈ Finset.range m, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range m, (1054 / 665 : ℝ) ^ k :=
          Finset.sum_le_sum (fun k _ => one_le_pow₀ (by norm_num))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast c.hm
    linarith
  have hK_ge_5g : 5 * (g : ℝ) ≤ (K : ℝ) := by
    have hK_eq : g * (K / g) = K := Nat.mul_div_cancel' hgK
    have hnat : 5 * g ≤ K := calc 5 * g ≤ (K / g) * g := Nat.mul_le_mul_right g hr5
      _ = g * (K / g) := mul_comm _ _
      _ = K := hK_eq
    exact_mod_cast hnat
  have hδW_le : δ * geomSumW22 x m ≤ (x - 1) * (K : ℝ) := by
    calc δ * geomSumW22 x m ≤ δ * geomSumW22 (24727 / 15601 : ℝ) m := mul_le_mul_of_nonneg_left hW_hi hδ_nn
      _ ≤ 5 * ((1054 / 665 : ℝ) - 1) * (g : ℝ) := hwk
      _ = ((1054 / 665 : ℝ) - 1) * (5 * (g : ℝ)) := by ring
      _ ≤ (x - 1) * (K : ℝ) := mul_le_mul (by linarith) hK_ge_5g (by positivity) (by linarith)
  have hK_lt := htrans (geomSumW22 x m) hWE_le hδW_le
  rw [← geomBonusW22_eq_div (ne_of_gt hx_gt1) m] at hK_lt
  exact two_branch_propagated_bonus_r_kill_helper_w22 c hnt hgS hgK hq2 hδ_nn hWlo_pos hW_lo hW_hi
    (geomBonusW22_nonneg (by norm_num) m)
    (geomBonusW22_mono (by norm_num) (le_of_lt hx_lo) m) hx_hi hK_lt ha1 hb1 ha2 hb2

/-- Compact degree-bounded pure-`ℕ` signature weight (`q ^ eMax * sigWeight (p/q)`) for instant `decide`! -/
def sigWeightNumDegAuxW22 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (eMax p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigWeightNumDegAuxW22 hm σ r eMax p q k +
      p ^ (sigPrefixCountW22 hm σ r k) * q ^ (eMax - sigPrefixCountW22 hm σ r k)

def sigWeightNumDegW22 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (eMax p q : ℕ) : ℕ :=
  sigWeightNumDegAuxW22 hm σ r eMax p q m

private lemma sigWeightNumDegAuxW22_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {eMax p q : ℕ} (hq : 1 ≤ q) (hdeg : ∀ k < m, sigPrefixCountW22 hm σ r k ≤ eMax) :
    ∀ n : ℕ, n ≤ m →
    (sigWeightNumDegAuxW22 hm σ r eMax p q n : ℝ) =
      (q : ℝ) ^ eMax * ∑ k ∈ Finset.range n, ((p : ℝ) / (q : ℝ)) ^ (sigPrefixCountW22 hm σ r k) := by
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  intro n; induction n with
  | zero => intro _; simp [sigWeightNumDegAuxW22]
  | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [sigWeightNumDegAuxW22, Nat.cast_add, ih', Finset.sum_range_succ, mul_add]
      congr 1
      have he_le : sigPrefixCountW22 hm σ r n ≤ eMax := hdeg n (by omega)
      have hqm : (q : ℝ) ^ eMax = (q : ℝ) ^ (sigPrefixCountW22 hm σ r n) * (q : ℝ) ^ (eMax - sigPrefixCountW22 hm σ r n) := by
        rw [← pow_add, Nat.add_sub_cancel' he_le]
      push_cast; rw [div_pow, hqm]; field_simp

private lemma sig_dom_from_deg_nat_w22 {m eMax : ℕ} (hm : 0 < m) (σ : Fin m → Bool)
    (hdeg : ∀ r : Fin m, ∀ k : Fin m, sigPrefixCountW22 hm σ r k.1 ≤ eMax)
    (hdom : ∀ r : Fin m, r ≠ ⟨0, hm⟩ →
      sigWeightNumDegW22 hm σ r eMax 485 306 * 53 ^ eMax ≤
        sigWeightNumDegW22 hm σ ⟨0, hm⟩ eMax 84 53 * 306 ^ eMax) :
    ∀ r : Fin m, sigWeightW22 (Real.log 3 / Real.log 2) hm σ r ≤
      sigWeightW22 (Real.log 3 / Real.log 2) hm σ ⟨0, hm⟩ := by
  intro r
  set x := Real.log 3 / Real.log 2
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w22.1
  have hx_hi := log3_div_log2_ultra_sharp_bounds_w22.2.2.2
  by_cases hr0 : r = ⟨0, hm⟩
  · rw [hr0]
  · have hnat_r : (sigWeightNumDegW22 hm σ r eMax 485 306 : ℝ) * (53 : ℝ) ^ eMax ≤
        (sigWeightNumDegW22 hm σ ⟨0, hm⟩ eMax 84 53 : ℝ) * (306 : ℝ) ^ eMax := by
      exact_mod_cast hdom r hr0
    unfold sigWeightNumDegW22 at hnat_r
    rw [sigWeightNumDegAuxW22_cast hm σ r (by decide : 1 ≤ 306) (fun k hk => hdeg r ⟨k, hk⟩) m le_rfl,
        sigWeightNumDegAuxW22_cast hm σ ⟨0, hm⟩ (by decide : 1 ≤ 53) (fun k hk => hdeg ⟨0, hm⟩ ⟨k, hk⟩) m le_rfl] at hnat_r
    push_cast at hnat_r
    change ((306 : ℝ) ^ eMax * sigWeightW22 (485 / 306 : ℝ) hm σ r) * (53 : ℝ) ^ eMax ≤
      ((53 : ℝ) ^ eMax * sigWeightW22 (84 / 53 : ℝ) hm σ ⟨0, hm⟩) * (306 : ℝ) ^ eMax at hnat_r
    have hpos : (0 : ℝ) < (306 : ℝ) ^ eMax * (53 : ℝ) ^ eMax := by positivity
    have hrat : sigWeightW22 (485 / 306 : ℝ) hm σ r ≤ sigWeightW22 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := by
      have hmul : ((306 : ℝ) ^ eMax * (53 : ℝ) ^ eMax) * sigWeightW22 (485 / 306 : ℝ) hm σ r ≤
          ((306 : ℝ) ^ eMax * (53 : ℝ) ^ eMax) * sigWeightW22 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := by linarith
      exact le_of_mul_le_mul_left hmul hpos
    calc sigWeightW22 x hm σ r
        ≤ sigWeightW22 (485 / 306 : ℝ) hm σ r := sigWeightW22_mono (by linarith) (le_of_lt hx_hi) hm σ r
      _ ≤ sigWeightW22 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := hrat
      _ ≤ sigWeightW22 x hm σ ⟨0, hm⟩ := sigWeightW22_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩

/-- Cyclic-signature propagated `-d_j`-bonus kill wrapper with degree-bounded pure-`ℕ` dominance. -/
private lemma sig_propagated_r_kill_deg_w22 {m eMax g p1 p2 q2 Rmax : ℕ} {δ : ℝ}
    (hm : 0 < m) (σ : Fin m → Bool)
    (c : W22GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW22 c)
    (hmask : HasExpandingMaskW22 σ c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq2 : 1 ≤ q2) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW22 c → δ ≤ (c.d j : ℝ))
    (hdeg : ∀ r : Fin m, ∀ k : Fin m, sigPrefixCountW22 hm σ r k.1 ≤ eMax)
    (hdom : ∀ r : Fin m, r ≠ ⟨0, hm⟩ →
      sigWeightNumDegW22 hm σ r eMax 485 306 * 53 ^ eMax ≤
        sigWeightNumDegW22 hm σ ⟨0, hm⟩ eMax 84 53 * 306 ^ eMax)
    (hwk : δ * sigWeightW22 (24727 / 15601 : ℝ) hm σ ⟨0, hm⟩ ≤ 5 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (ha1 : ((m : ℝ) / (g : ℝ) + (m : ℝ) / 243) * (2 : ℝ) ^ p1 < 1)
    (hb1 : ((24727 / 15601 : ℝ) * sigWeightW22 (24727 / 15601 : ℝ) hm σ ⟨0, hm⟩ - (g : ℝ)) * 10 ≤
      sigWeightW22 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ * (p1 : ℝ) + δ * sigBonusW22 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩)
    (ha2 : (((m : ℝ) / (g : ℝ) + (m : ℝ) / 177147) ^ q2) * (2 : ℝ) ^ p2 < 1)
    (hb2 : ((24727 / 15601 : ℝ) * sigWeightW22 (24727 / 15601 : ℝ) hm σ ⟨0, hm⟩ - (g : ℝ)) * (Rmax : ℝ) ≤
      sigWeightW22 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ * ((p2 : ℝ) / (q2 : ℝ)) + δ * sigBonusW22 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w22.2.1
  have hx_hi := log3_div_log2_ultra_sharp_bounds_w22.2.2.1
  have hx_gt1 : 1 < x := by linarith
  obtain ⟨_, hdiv⟩ := w22_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  obtain ⟨_, r_opt, _, _, _, htrans⟩ := universal_cyclic_mask_propagated_drop_bonus_w22 hδ_nn σ c hnt hmask hδ
  have hdom_x := sig_dom_from_deg_nat_w22 hm σ hdeg hdom r_opt
  have hW_hi := sigWeightW22_mono (by linarith) (le_of_lt hx_hi) hm σ ⟨0, hm⟩
  have hW_lo := sigWeightW22_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩
  have hWlo_pos : 0 < sigWeightW22 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ := by
    have h1 : (m : ℝ) ≤ sigWeightW22 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ := by
      unfold sigWeightW22
      calc (m : ℝ) = ∑ _k ∈ Finset.range m, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range m, (1054 / 665 : ℝ) ^ (sigPrefixCountW22 hm σ ⟨0, hm⟩ k) :=
          Finset.sum_le_sum (fun k _ => one_le_pow₀ (by norm_num))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hK_ge_5g : 5 * (g : ℝ) ≤ (K : ℝ) := by
    have hK_eq : g * (K / g) = K := Nat.mul_div_cancel' hgK
    have hnat : 5 * g ≤ K := calc 5 * g ≤ (K / g) * g := Nat.mul_le_mul_right g hr5
      _ = g * (K / g) := mul_comm _ _
      _ = K := hK_eq
    exact_mod_cast hnat
  have hδW_le : δ * sigWeightW22 x hm σ ⟨0, hm⟩ ≤ (x - 1) * (K : ℝ) := by
    calc δ * sigWeightW22 x hm σ ⟨0, hm⟩ ≤ δ * sigWeightW22 (24727 / 15601 : ℝ) hm σ ⟨0, hm⟩ :=
          mul_le_mul_of_nonneg_left hW_hi hδ_nn
      _ ≤ 5 * ((1054 / 665 : ℝ) - 1) * (g : ℝ) := hwk
      _ = ((1054 / 665 : ℝ) - 1) * (5 * (g : ℝ)) := by ring
      _ ≤ (x - 1) * (K : ℝ) := mul_le_mul (by linarith) hK_ge_5g (by positivity) (by linarith)
  have hK_lt := htrans (sigWeightW22 x hm σ ⟨0, hm⟩) hdom_x hδW_le
  rw [← sigBonusW22_eq_div (ne_of_gt hx_gt1) hm σ ⟨0, hm⟩] at hK_lt
  exact two_branch_propagated_bonus_r_kill_helper_w22 c hnt hgS hgK hq2 hδ_nn hWlo_pos hW_lo hW_hi
    (sigBonusW22_nonneg (by norm_num) hm σ ⟨0, hm⟩)
    (sigBonusW22_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩) hx_hi hK_lt ha1 hb1 ha2 hb2

/-- Flagship `KJ2A_1B` (`m = 11, σ = +++++-+-+--`) signature for `δ = 3` (`1.696B`!) kill. -/
def sigKJ2AW22 : Fin 11 → Bool := ![true, true, true, true, true, false, true, false, true, false, false]

private lemma sigKJ2AW22_poly (x : ℝ) :
    sigWeightW22 x (by decide) sigKJ2AW22 0 = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 + 2 * x ^ 5 + 2 * x ^ 6 + 2 * x ^ 7 := by
  rw [sigWeightW22_eq_sum_pow (by decide) sigKJ2AW22 0 ![0, 1, 2, 3, 4, 5, 5, 6, 6, 7, 7]
    (fun k => by fin_cases k <;> rfl)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

/-- **THEOREM 3 (`[KK2A]` + `[KL2A]` COMPLETELY UNRESTRICTED `63.72 BILLION` ODD-STEP KILLS!!)**:
ZERO Baker, ZERO Sieves, ZERO Floors!
- **7 UNCONDITIONAL (`δ = 1`) COMPLETELY UNRESTRICTED General `m`-Circuit Kills (`m = 14..20`)**:
  1. `Gen(14, g = 1,707)`: `10,031 ≤ K / 1,707` (`K > 17,121,210`);
  2. `Gen(15, g = 2,708)`: `27,028 ≤ K / 2,708` (`K > 73,189,116`);
  3. `Gen(16, g = 4,294)`: `45,142 ≤ K / 4,294` (`K > 193,835,454`);
  4. `Gen(17, g = 6,808)`: `131,284 ≤ K / 6,808` (`K > 893,774,664`);
  5. **`Gen(18, g = 10,792)`: `135,823 ≤ K / 10,792` (`K > 1,465,791,024` — `1.465 BILLION` UNRESTRICTED!!)**;
  6. **`Gen(19, g = 17,107)`: `339,572 ≤ K / 17,107` (`K > 5,809,041,097` — `5.809 BILLION` UNRESTRICTED!!)**;
  7. **`Gen(20, g = 27,116)`: `1,825,750 ≤ K / 27,116` (`K > 49,507,009,884` — `49.507 BILLION` UNRESTRICTED!!)**;
- **2 Drop-Amplified `δ = 3` (`8 ∣` every expanding drop, `[KL2A]`) Super-Kills**:
  8. **`Gen(20, g = 27,116, δ = 3)`: `2,349,918 ≤ K / 27,116` (`K > 63,720,349,372` — `63.720 BILLION` UNRESTRICTED!!)**;
  9. **`KJ2A_1B (m = 11, g = 186, δ = 3)`: `9,119,863 ≤ K / 186` (`K > 1,696,294,332` — `1.696 BILLION`!!)**! -/
theorem universal_unrestricted_general_m_fourteen_to_twenty_sixty_three_billion_kills :
    (∀ c : W22GeneralMCircuitPos 14, IsNontrivialMCircuitW22 c →
      1707 ∣ ∑ j : Fin 14, (c.a j + c.d j) → 1707 ∣ ∑ j : Fin 14, c.a j → 10031 ≤ (∑ j : Fin 14, c.a j) / 1707) ∧
    (∀ c : W22GeneralMCircuitPos 15, IsNontrivialMCircuitW22 c →
      2708 ∣ ∑ j : Fin 15, (c.a j + c.d j) → 2708 ∣ ∑ j : Fin 15, c.a j → 27028 ≤ (∑ j : Fin 15, c.a j) / 2708) ∧
    (∀ c : W22GeneralMCircuitPos 16, IsNontrivialMCircuitW22 c →
      4294 ∣ ∑ j : Fin 16, (c.a j + c.d j) → 4294 ∣ ∑ j : Fin 16, c.a j → 45142 ≤ (∑ j : Fin 16, c.a j) / 4294) ∧
    (∀ c : W22GeneralMCircuitPos 17, IsNontrivialMCircuitW22 c →
      6808 ∣ ∑ j : Fin 17, (c.a j + c.d j) → 6808 ∣ ∑ j : Fin 17, c.a j → 131284 ≤ (∑ j : Fin 17, c.a j) / 6808) ∧
    (∀ c : W22GeneralMCircuitPos 18, IsNontrivialMCircuitW22 c →
      10792 ∣ ∑ j : Fin 18, (c.a j + c.d j) → 10792 ∣ ∑ j : Fin 18, c.a j → 135823 ≤ (∑ j : Fin 18, c.a j) / 10792) ∧
    (∀ c : W22GeneralMCircuitPos 19, IsNontrivialMCircuitW22 c →
      17107 ∣ ∑ j : Fin 19, (c.a j + c.d j) → 17107 ∣ ∑ j : Fin 19, c.a j → 339572 ≤ (∑ j : Fin 19, c.a j) / 17107) ∧
    (∀ c : W22GeneralMCircuitPos 20, IsNontrivialMCircuitW22 c →
      27116 ∣ ∑ j : Fin 20, (c.a j + c.d j) → 27116 ∣ ∑ j : Fin 20, c.a j → 1825750 ≤ (∑ j : Fin 20, c.a j) / 27116) ∧
    (∀ c : W22GeneralMCircuitPos 20, IsNontrivialMCircuitW22 c →
      (∀ j : Fin 20, j ∈ expandingSetW22 c → 3 ≤ c.d j) →
      27116 ∣ ∑ j : Fin 20, (c.a j + c.d j) → 27116 ∣ ∑ j : Fin 20, c.a j → 2349918 ≤ (∑ j : Fin 20, c.a j) / 27116) ∧
    (∀ c : W22GeneralMCircuitPos 11, IsNontrivialMCircuitW22 c → HasExpandingMaskW22 sigKJ2AW22 c →
      (∀ j : Fin 11, j ∈ expandingSetW22 c → 3 ≤ c.d j) →
      186 ∣ ∑ j : Fin 11, (c.a j + c.d j) → 186 ∣ ∑ j : Fin 11, c.a j → 9119863 ≤ (∑ j : Fin 11, c.a j) / 186) := by
  have hne_lo : (1054 / 665 : ℝ) ≠ 1 := by norm_num
  have hne_hi : (24727 / 15601 : ℝ) ≠ 1 := by norm_num
  have hδ1 : ∀ {m : ℕ} (c : W22GeneralMCircuitPos m),
      ∀ j : Fin m, j ∈ expandingSetW22 c → (1 : ℝ) ≤ (c.d j : ℝ) := fun c j _ => by exact_mod_cast c.hd_pos j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hnt hgS hgK
    exact general_m_propagated_r_kill_w22 (p1 := 3) (p2 := 76) (q2 := 11) (Rmax := 10030) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW22_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
      (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_propagated_r_kill_w22 (p1 := 3) (p2 := 142) (q2 := 19) (Rmax := 27027) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW22_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
      (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_propagated_r_kill_w22 (p1 := 3) (p2 := 8) (q2 := 1) (Rmax := 45141) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW22_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
      (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_propagated_r_kill_w22 (p1 := 3) (p2 := 146) (q2 := 17) (Rmax := 131283) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW22_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
      (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_propagated_r_kill_w22 (p1 := 3) (p2 := 137) (q2 := 15) (Rmax := 135822) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW22_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
      (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_propagated_r_kill_w22 (p1 := 3) (p2 := 29) (q2 := 3) (Rmax := 339571) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW22_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
      (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
  · intro c hnt hgS hgK
    exact general_m_propagated_r_kill_w22 (p1 := 3) (p2 := 163) (q2 := 16) (Rmax := 1825749) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (hδ1 c)
      (by rw [geomSumW22_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
      (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
  · intro c hnt hδ3 hgS hgK
    exact general_m_propagated_r_kill_w22 (p1 := 3) (p2 := 163) (q2 := 16) (Rmax := 2349917) (δ := 3)
      c hnt hgS hgK (by decide) (by norm_num) (fun j hj => by exact_mod_cast hδ3 j hj)
      (by rw [geomSumW22_eq_div hne_hi]; norm_num) (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
      (by norm_num)
      (by rw [geomBonusW22_eq_div hne_lo, geomSumW22_eq_div hne_hi, geomSumW22_eq_div hne_lo]; norm_num)
  · intro c hnt hmask hδ3 hgS hgK
    exact sig_propagated_r_kill_deg_w22 (eMax := 7) (p1 := 3) (p2 := 53) (q2 := 13) (Rmax := 9119862) (δ := 3)
      (by decide) sigKJ2AW22 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j hj => by exact_mod_cast hδ3 j hj) (by decide) (by decide)
      (by simp only [Fin.mk_zero, sigKJ2AW22_poly]; norm_num) (by norm_num)
      (by simp only [sigBonusW22_eq_div hne_lo, Fin.mk_zero, sigKJ2AW22_poly]; norm_num) (by norm_num)
      (by simp only [sigBonusW22_eq_div hne_lo, Fin.mk_zero, sigKJ2AW22_poly]; norm_num)

end UnrestrictedSixtyThreeBillionKills


/-! ### §3. Exact-Polynomial Low-`E` (`E ≤ 1, 2, 3`) Propagated Bonus & `730.7M` Super-Resonances (`[KM2A]` + `[KN2A]`!) -/

section LowExpandingExactPolynomialBonusAndSuperResonances

/-- Two-branch propagated-bonus kill helper where Branch 1 (`5 ≤ r ≤ 10`) permits positive log slack `α^2 < 2` (`+1/2`)! -/
private lemma two_branch_pos_half_first_r_kill_helper_w22
    {m g p2 q2 Rmax : ℕ} {W Wlo Whi E_bon Elo δ xhi : ℝ}
    (c : W22GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW22 c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq2 : 1 ≤ q2) (hδ_nn : 0 ≤ δ) (hWlo_pos : 0 < Wlo) (hW_lo : Wlo ≤ W) (hW_hi : W ≤ Whi)
    (_hElo_nn : 0 ≤ Elo) (hE_lo : Elo ≤ E_bon)
    (hx_hi : Real.log 3 / Real.log 2 < xhi)
    (hK_lt : ((∑ j : Fin m, c.a j : ℕ) : ℝ) <
      W * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ (∑ j : Fin m, c.a j) /
        (2 : ℝ) ^ (∑ j : Fin m, (c.a j + c.d j)))) / Real.log 2) - δ * E_bon)
    (ha1 : ((m : ℝ) / (g : ℝ) + (m : ℝ) / 243) ^ 2 < 2)
    (heps_nn : (g : ℝ) ≤ xhi * Whi)
    (hb1 : (xhi * Whi - (g : ℝ)) * 10 + Whi * (1 / 2 : ℝ) ≤ δ * Elo)
    (ha2 : (((m : ℝ) / (g : ℝ) + (m : ℝ) / 177147) ^ q2) * (2 : ℝ) ^ p2 < 1)
    (hb2 : (xhi * Whi - (g : ℝ)) * (Rmax : ℝ) ≤ Wlo * ((p2 : ℝ) / (q2 : ℝ)) + δ * Elo) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set K := ∑ j : Fin m, c.a j
  set S := ∑ j : Fin m, (c.a j + c.d j)
  set r := K / g
  have hm1 := c.hm
  obtain ⟨h3lt, hdiv⟩ := w22_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, hbern⟩ := hdiv hgS hgK
  have hg1 : 1 ≤ g := by
    by_contra h; push Not at h
    have hg0 : g = 0 := by omega
    have hK_eq : g * r = K := Nat.mul_div_cancel' hgK
    rw [hg0, zero_mul] at hK_eq
    have hK_pos : 0 < K := by
      have h1 : 1 ≤ c.a ⟨0, by omega⟩ := c.ha_pos _
      have h2 : c.a ⟨0, by omega⟩ ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    omega
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hxW_lt : (Real.log 3 / Real.log 2) * W ≤ xhi * Whi :=
    mul_le_mul (le_of_lt hx_hi) hW_hi (le_of_lt hW_pos) (by linarith [log3_div_log2_ultra_sharp_bounds_w22.1])
  have hδE_le : δ * Elo ≤ δ * E_bon := mul_le_mul_of_nonneg_left hE_lo hδ_nn
  by_contra hlt; push Not at hlt
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  by_cases hr10 : r ≤ 10
  · have hpow5 : (243 : ℝ) ≤ (3 : ℝ) ^ r := by
      exact_mod_cast (calc 243 = 3 ^ 5 := by decide
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr5)
    have hα_le : (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r ≤ (m : ℝ) / (g : ℝ) + (m : ℝ) / 243 := by
      have := div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) hpow5; linarith
    have hfp : ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ 2 < (2 : ℝ) ^ 1 := by
      rw [pow_one]
      exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) hα_le 2) ha1
    have hL_lt := L_lt_rx_plus_frac_w22 hm1 hg1 (by decide) h3lt hbern hfp
    have hK_eq_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hgK).symm
    have h1 : (g : ℝ) * (r : ℝ) < W * ((r : ℝ) * (Real.log 3 / Real.log 2) + (1 : ℝ) / 2) - δ * E_bon := by
      have hmul_L := mul_lt_mul_of_pos_left hL_lt hW_pos
      push_cast at hmul_L
      linarith only [hK_lt, hK_eq_r, hmul_L]
    have hr10_r : (r : ℝ) ≤ 10 := by exact_mod_cast hr10
    have h2 : ((Real.log 3 / Real.log 2) * W - (g : ℝ)) * (r : ℝ) ≤ (xhi * Whi - (g : ℝ)) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hxW_lt]) hr_nn
    have hW_half : W * (1 / 2 : ℝ) ≤ Whi * (1 / 2 : ℝ) := by linarith only [hW_hi]
    have h4 : (xhi * Whi - (g : ℝ)) * (r : ℝ) ≤ (xhi * Whi - (g : ℝ)) * 10 :=
      mul_le_mul_of_nonneg_left hr10_r (by linarith only [heps_nn])
    linarith only [h1, h2, h4, hW_half, hδE_le, hb1]
  · have hr11 : 11 ≤ r := by omega
    have hpow11 : (177147 : ℝ) ≤ (3 : ℝ) ^ r := by
      exact_mod_cast (calc 177147 = 3 ^ 11 := by decide
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr11)
    have hα_le : (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r ≤ (m : ℝ) / (g : ℝ) + (m : ℝ) / 177147 := by
      have := div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) hpow11; linarith
    have hα_nn : (0 : ℝ) ≤ (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r := by positivity
    have hfp : (((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ q2) * (2 : ℝ) ^ p2 < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα_nn hα_le q2) (by positivity)) ha2
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w22 c hnt hgS hgK hq2 hW_pos hK_lt hfp
    dsimp only at hkill
    have hrR_r : (r : ℝ) ≤ (Rmax : ℝ) := by exact_mod_cast (by omega : r ≤ Rmax)
    have h1 : Wlo * ((p2 : ℝ) / (q2 : ℝ)) ≤ W * ((p2 : ℝ) / (q2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hW_lo (by positivity)
    have h2 : ((Real.log 3 / Real.log 2) * W - (g : ℝ)) * (r : ℝ) ≤ (xhi * Whi - (g : ℝ)) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hxW_lt]) hr_nn
    have h4 : (xhi * Whi - (g : ℝ)) * (r : ℝ) ≤ (xhi * Whi - (g : ℝ)) * (Rmax : ℝ) :=
      mul_le_mul_of_nonneg_left hrR_r (by linarith only [heps_nn])
    linarith only [hkill, h1, h2, h4, hδE_le, hb2]

/-- Universal `E ≤ 1` Exact-Integer Bonus Lemma (`W* = 1 + (m - 1) x`, `(W* - m)/(x - 1) = m - 1`!). -/
private lemma e_le_one_weight_le_w22 {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 1 ≤ x)
    (c' : W22GeneralMCircuitPos m) (hcard : (expandingSetW22 c').card ≤ 1) :
    (∑ k : Fin m, x ^ expandingPrefixCountW22 c' k) ≤ 1 + ((m - 1 : ℕ) : ℝ) * x := by
  have hm0 : 0 < m := by omega
  have he0 : expandingPrefixCountW22 c' ⟨0, hm0⟩ = 0 := by
    unfold expandingPrefixCountW22
    simp
  have he_le1 : ∀ k : Fin m, expandingPrefixCountW22 c' k ≤ 1 := fun k => by
    unfold expandingPrefixCountW22
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hcard
  have hsplit : ∑ k : Fin m, x ^ expandingPrefixCountW22 c' k =
      x ^ expandingPrefixCountW22 c' ⟨0, hm0⟩ +
      ∑ k ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), x ^ expandingPrefixCountW22 c' k :=
    (Finset.add_sum_erase Finset.univ (fun k : Fin m => x ^ expandingPrefixCountW22 c' k) (Finset.mem_univ _)).symm
  rw [hsplit, he0, pow_zero]
  have hsum_le : ∑ k ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), x ^ expandingPrefixCountW22 c' k ≤
      ∑ _k ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), x := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    calc x ^ expandingPrefixCountW22 c' k ≤ x ^ 1 := pow_le_pow_right₀ hx (he_le1 k)
      _ = x := pow_one x
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  linarith

/-- Rotation invariance of minimum cyclic expanding gap `d1 ≤ (j.1 + m - i.1) % m`. -/
private lemma rotate_expanding_gap_w22 {m d1 : ℕ} (c : W22GeneralMCircuitPos m) (r0 : ℕ)
    (hgap : ∀ i ∈ expandingSetW22 c, ∀ j ∈ expandingSetW22 c, i ≠ j → d1 ≤ (j.1 + m - i.1) % m) :
    ∀ i ∈ expandingSetW22 (rotateMCircuitW22 c r0), ∀ j ∈ expandingSetW22 (rotateMCircuitW22 c r0),
      i ≠ j → d1 ≤ (j.1 + m - i.1) % m := by
  have hm0 : 0 < m := by have := c.hm; omega
  intro i hi j hj hij
  set i' : Fin m := ⟨(i.1 + r0) % m, Nat.mod_lt _ hm0⟩
  set j' : Fin m := ⟨(j.1 + r0) % m, Nat.mod_lt _ hm0⟩
  have hi' : i' ∈ expandingSetW22 c := by
    simp only [expandingSetW22, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
  have hj' : j' ∈ expandingSetW22 c := by
    simp only [expandingSetW22, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  have hij' : i' ≠ j' := by
    intro heq
    have hv : (i.1 + r0) % m = (j.1 + r0) % m := congrArg Fin.val heq
    have hbij := (rotate_bijective_w22 hm0 r0).1 (Fin.ext hv : (⟨(i.1 + r0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨(j.1 + r0) % m, Nat.mod_lt _ hm0⟩)
    exact hij hbij
  have hdist := hgap i' hi' j' hj' hij'
  have hmod_eq : (j'.1 + m - i'.1) % m = (j.1 + m - i.1) % m := by
    dsimp only [i', j']
    have hi_lt : i.1 < m := i.2
    have hj_lt : j.1 < m := j.2
    have hi_m : (i.1 + r0) % m = (i.1 + r0 % m) % m := by rw [Nat.add_mod_mod]
    have hj_m : (j.1 + r0) % m = (j.1 + r0 % m) % m := by rw [Nat.add_mod_mod]
    set s := r0 % m
    have hs : s < m := Nat.mod_lt r0 hm0
    rw [hi_m, hj_m]
    have hmod_step : ∀ u < m, (u + s) % m = if u + s < m then u + s else u + s - m := fun u hu => by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod_step i.1 hi_lt, hmod_step j.1 hj_lt]
    split_ifs with h1 h2 h2
    · rw [show j.1 + s + m - (i.1 + s) = j.1 + m - i.1 by omega]
    · have hsub : j.1 + s + m - (i.1 + s - m) = (j.1 + m - i.1) + m := by omega
      rw [hsub, Nat.add_mod_right]
    · have hsub : j.1 + s - m + m - (i.1 + s) = j.1 - i.1 := by omega
      rw [hsub, show j.1 + m - i.1 = (j.1 - i.1) + m by omega, Nat.add_mod_right]
    · rw [show j.1 + s - m + m - (i.1 + s - m) = j.1 + m - i.1 by omega]
  rwa [hmod_eq] at hdist

/-- Universal `E ≤ 2` Cyclic-Gap Weight Dominance (`W(E) ≤ 1 + d1*x + (m - 1 - d1)*x^2` for ANY shift!). -/
private lemma e_le_two_weight_le_w22 {m d1 : ℕ} (hm : 2 ≤ m) (hd1 : 1 ≤ d1) (hd1m : d1 < m)
    {x : ℝ} (hx : 1 ≤ x) (c' : W22GeneralMCircuitPos m)
    (hcard : (expandingSetW22 c').card ≤ 2)
    (hgap : ∀ i ∈ expandingSetW22 c', ∀ j ∈ expandingSetW22 c', i ≠ j → d1 ≤ (j.1 + m - i.1) % m) :
    (∑ k : Fin m, x ^ expandingPrefixCountW22 c' k) ≤
      1 + (d1 : ℝ) * x + ((m - 1 - d1 : ℕ) : ℝ) * x ^ 2 := by
  by_cases hc1 : (expandingSetW22 c').card ≤ 1
  · have hle1 := e_le_one_weight_le_w22 hm hx c' hc1
    have hx_le_x2 : x ≤ x ^ 2 := by nlinarith
    have hsplit : ((m - 1 : ℕ) : ℝ) = (d1 : ℝ) + ((m - 1 - d1 : ℕ) : ℝ) := by
      exact_mod_cast (show m - 1 = d1 + (m - 1 - d1) by omega)
    nlinarith
  · have hc2 : (expandingSetW22 c').card = 2 := by omega
    obtain ⟨p, q, hpq, hE_eq⟩ := Finset.card_eq_two.mp hc2
    -- WLOG `p.1 < q.1`!
    have hordered : ∃ a b : Fin m, a.1 < b.1 ∧ expandingSetW22 c' = {a, b} := by
      by_cases hlt : p.1 < q.1
      · exact ⟨p, q, hlt, hE_eq⟩
      · have hgt : q.1 < p.1 := by
          have : p.1 ≠ q.1 := fun h => hpq (Fin.ext h)
          omega
        exact ⟨q, p, hgt, by rw [hE_eq, Finset.pair_comm]⟩
    obtain ⟨a, b, hab, hEab⟩ := hordered
    have haE : a ∈ expandingSetW22 c' := by rw [hEab]; simp
    have hbE : b ∈ expandingSetW22 c' := by rw [hEab]; simp
    have hab_ne : a ≠ b := fun h => by rw [h] at hab; omega
    have hgap_ab : d1 ≤ b.1 - a.1 := by
      have h1 := hgap a haE b hbE hab_ne
      have h2 : (b.1 + m - a.1) % m = b.1 - a.1 := by
        rw [show b.1 + m - a.1 = (b.1 - a.1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by have := b.2; omega)]
      rwa [h2] at h1
    -- Exact evaluation of `expandingPrefixCountW22 c' k` for every `k : Fin m`!
    have he_val : ∀ k : Fin m,
        x ^ expandingPrefixCountW22 c' k =
          if k.1 ≤ a.1 then (1 : ℝ) else if k.1 ≤ b.1 then x else x ^ 2 := by
      intro k
      unfold expandingPrefixCountW22
      rw [hEab]
      by_cases hka : k.1 ≤ a.1
      · simp only [hka, ↓reduceIte]
        have hflt : ({a, b} : Finset (Fin m)).filter (fun j : Fin m => j.1 < k.1) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) <;> omega
        rw [hflt, Finset.card_empty, pow_zero]
      · simp only [hka, ↓reduceIte]
        by_cases hkb : k.1 ≤ b.1
        · simp only [hkb, ↓reduceIte]
          have hflt : ({a, b} : Finset (Fin m)).filter (fun j : Fin m => j.1 < k.1) = {a} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hlt⟩
              · rfl
              · omega
            · rintro rfl; exact ⟨Or.inl rfl, by omega⟩
          rw [hflt, Finset.card_singleton, pow_one]
        · simp only [hkb, ↓reduceIte]
          have hflt : ({a, b} : Finset (Fin m)).filter (fun j : Fin m => j.1 < k.1) = {a, b} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
            rintro (rfl | rfl) <;> omega
          rw [hflt, Finset.card_pair hab_ne]
    -- Sum over `Fin m` by splitting `range m` into `0..a`, `a+1..b`, `b+1..m-1`!
    have hsum_eq : (∑ k : Fin m, x ^ expandingPrefixCountW22 c' k) =
        ((a.1 + 1 : ℕ) : ℝ) * 1 + ((b.1 - a.1 : ℕ) : ℝ) * x + ((m - 1 - b.1 : ℕ) : ℝ) * x ^ 2 := by
      rw [Finset.sum_congr rfl (fun k _ => he_val k),
          Fin.sum_univ_eq_sum_range (fun k => if k ≤ a.1 then (1 : ℝ) else if k ≤ b.1 then x else x ^ 2) m]
      have hm_split : m = (a.1 + 1 + (b.1 - a.1)) + (m - 1 - b.1) := by have := b.2; omega
      have hrange : Finset.range m = Finset.range ((a.1 + 1 + (b.1 - a.1)) + (m - 1 - b.1)) :=
        congrArg Finset.range hm_split
      rw [hrange, Finset.sum_range_add, Finset.sum_range_add]
      have hS0 : ∑ k ∈ Finset.range (a.1 + 1), (if k ≤ a.1 then (1 : ℝ) else if k ≤ b.1 then x else x ^ 2) =
          ((a.1 + 1 : ℕ) : ℝ) * 1 := by
        calc ∑ k ∈ Finset.range (a.1 + 1), (if k ≤ a.1 then (1 : ℝ) else if k ≤ b.1 then x else x ^ 2)
            = ∑ _k ∈ Finset.range (a.1 + 1), (1 : ℝ) :=
              Finset.sum_congr rfl (fun k hk => by rw [Finset.mem_range] at hk; split_ifs <;> first | rfl | omega)
          _ = ((a.1 + 1 : ℕ) : ℝ) * 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hS1 : ∑ k ∈ Finset.range (b.1 - a.1),
          (if a.1 + 1 + k ≤ a.1 then (1 : ℝ) else if a.1 + 1 + k ≤ b.1 then x else x ^ 2) =
          ((b.1 - a.1 : ℕ) : ℝ) * x := by
        calc ∑ k ∈ Finset.range (b.1 - a.1),
              (if a.1 + 1 + k ≤ a.1 then (1 : ℝ) else if a.1 + 1 + k ≤ b.1 then x else x ^ 2)
            = ∑ _k ∈ Finset.range (b.1 - a.1), x :=
              Finset.sum_congr rfl (fun k hk => by rw [Finset.mem_range] at hk; split_ifs <;> first | rfl | omega)
          _ = ((b.1 - a.1 : ℕ) : ℝ) * x := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hS2 : ∑ k ∈ Finset.range (m - 1 - b.1),
          (if a.1 + 1 + (b.1 - a.1) + k ≤ a.1 then (1 : ℝ) else if a.1 + 1 + (b.1 - a.1) + k ≤ b.1 then x else x ^ 2) =
          ((m - 1 - b.1 : ℕ) : ℝ) * x ^ 2 := by
        calc ∑ k ∈ Finset.range (m - 1 - b.1),
              (if a.1 + 1 + (b.1 - a.1) + k ≤ a.1 then (1 : ℝ) else if a.1 + 1 + (b.1 - a.1) + k ≤ b.1 then x else x ^ 2)
            = ∑ _k ∈ Finset.range (m - 1 - b.1), x ^ 2 :=
              Finset.sum_congr rfl (fun k hk => by rw [Finset.mem_range] at hk; split_ifs <;> first | rfl | omega)
          _ = ((m - 1 - b.1 : ℕ) : ℝ) * x ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hS0, hS1, hS2]
    rw [hsum_eq]
    have hcard_id : (a.1 : ℝ) + ((b.1 - a.1 : ℕ) : ℝ) + ((m - 1 - b.1 : ℕ) : ℝ) =
        (d1 : ℝ) + ((m - 1 - d1 : ℕ) : ℝ) := by
      exact_mod_cast (show a.1 + (b.1 - a.1) + (m - 1 - b.1) = d1 + (m - 1 - d1) by have := b.2; omega)
    have hgap_r : (d1 : ℝ) ≤ ((b.1 - a.1 : ℕ) : ℝ) := by exact_mod_cast hgap_ab
    have ha_nn : (0 : ℝ) ≤ (a.1 : ℝ) := Nat.cast_nonneg a.1
    have ha1_cast : ((a.1 + 1 : ℕ) : ℝ) = (a.1 : ℝ) + 1 := by push_cast; ring
    rw [ha1_cast]
    have hdiff_id : (1 + (d1 : ℝ) * x + ((m - 1 - d1 : ℕ) : ℝ) * x ^ 2) -
        (((a.1 : ℝ) + 1) * 1 + ((b.1 - a.1 : ℕ) : ℝ) * x + ((m - 1 - b.1 : ℕ) : ℝ) * x ^ 2) =
        (a.1 : ℝ) * (x ^ 2 - 1) + (((b.1 - a.1 : ℕ) : ℝ) - (d1 : ℝ)) * (x ^ 2 - x) := by
      have hm_sub : ((m - 1 - d1 : ℕ) : ℝ) - ((m - 1 - b.1 : ℕ) : ℝ) =
          (a.1 : ℝ) + (((b.1 - a.1 : ℕ) : ℝ) - (d1 : ℝ)) := by linarith only [hcard_id]
      linear_combination x ^ 2 * hm_sub
    have h1 : 0 ≤ (a.1 : ℝ) * (x ^ 2 - 1) := mul_nonneg ha_nn (by nlinarith only [hx])
    have h2 : 0 ≤ (((b.1 - a.1 : ℕ) : ℝ) - (d1 : ℝ)) * (x ^ 2 - x) :=
      mul_nonneg (by linarith only [hgap_r]) (by nlinarith only [hx])
    linarith only [hdiff_id, h1, h2]

/-- Flagship `[KN2A]` `E = 3` (`m = 25, c = (2, 4, 16)`) cyclic expanding signature! -/
def sigKN2AW22 : Fin 25 → Bool :=
  ![true, false, false, true, false, false, false, false, true,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false]

private lemma sigKN2AW22_poly (x : ℝ) :
    sigWeightW22 x (by decide) sigKN2AW22 0 = 1 + 3 * x + 5 * x ^ 2 + 16 * x ^ 3 := by
  rw [sigWeightW22_eq_sum_pow (by decide) sigKN2AW22 0
    ![0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
    (fun k => by fin_cases k <;> rfl)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

private lemma sigKN2AW22_bonus_exact (x : ℝ) :
    sigBonusW22 x (by decide) sigKN2AW22 0 = 24 + 21 * x + 16 * x ^ 2 := by
  have h : ∀ k : Fin 25, sigPrefixCountW22 (by decide) sigKN2AW22 0 k.1 =
      (![0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : Fin 25 → ℕ) k :=
    fun k => by fin_cases k <;> rfl
  unfold sigBonusW22
  rw [← Fin.sum_univ_eq_sum_range (fun k => geomSumW22 x (sigPrefixCountW22 (by decide) sigKN2AW22 0 k)) 25]
  rw [Finset.sum_congr rfl (fun k _ => by rw [h k])]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    geomSumW22, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Helper wrapper for `E ≤ 1` propagated `-d_j`-bonus kills (with `α_1 < 1` OR `α_1^2 < 2`!). -/
private lemma e_le_one_r_kill_neg0_w22 {m g p2 q2 Rmax : ℕ} (hm : 2 ≤ m)
    (c : W22GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW22 c)
    (hE1 : expandingCountW22 c ≤ 1)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq2 : 1 ≤ q2)
    (hwk : (1 + ((m - 1 : ℕ) : ℝ) * (24727 / 15601 : ℝ)) ≤ 5 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (ha1 : (m : ℝ) / (g : ℝ) + (m : ℝ) / 243 < 1)
    (hb1 : ((24727 / 15601 : ℝ) * (1 + ((m - 1 : ℕ) : ℝ) * (24727 / 15601 : ℝ)) - (g : ℝ)) * 10 ≤ ((m - 1 : ℕ) : ℝ))
    (ha2 : (((m : ℝ) / (g : ℝ) + (m : ℝ) / 177147) ^ q2) * (2 : ℝ) ^ p2 < 1)
    (hb2 : ((24727 / 15601 : ℝ) * (1 + ((m - 1 : ℕ) : ℝ) * (24727 / 15601 : ℝ)) - (g : ℝ)) * (Rmax : ℝ) ≤
      (1 + ((m - 1 : ℕ) : ℝ) * (1054 / 665 : ℝ)) * ((p2 : ℝ) / (q2 : ℝ)) + ((m - 1 : ℕ) : ℝ)) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w22.2.1
  have hx_hi := log3_div_log2_ultra_sharp_bounds_w22.2.2.1
  have hx_gt1 : 1 < x := by linarith
  obtain ⟨_, hdiv⟩ := w22_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  obtain ⟨r0, _, _, _, _, htrans⟩ :=
    universal_exact_propagated_drop_bonus_all_m_circuits_w22 (δ := 1) (by norm_num) c hnt
      (fun j _ => by exact_mod_cast c.hd_pos j)
  have hcard' : (expandingSetW22 (rotateMCircuitW22 c r0.1)).card ≤ 1 := by
    have := rotateMCircuitW22_expandingCount c r0.1
    unfold expandingCountW22 at this hE1; omega
  have hWE_le := e_le_one_weight_le_w22 hm (le_of_lt hx_gt1) (rotateMCircuitW22 c r0.1) hcard'
  have hW_lo : 1 + ((m - 1 : ℕ) : ℝ) * (1054 / 665 : ℝ) ≤ 1 + ((m - 1 : ℕ) : ℝ) * x := by
    have : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith
  have hW_hi : 1 + ((m - 1 : ℕ) : ℝ) * x ≤ 1 + ((m - 1 : ℕ) : ℝ) * (24727 / 15601 : ℝ) := by
    have : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith
  have hK_ge_5g : 5 * (g : ℝ) ≤ (K : ℝ) := by
    have hK_eq : g * (K / g) = K := Nat.mul_div_cancel' hgK
    exact_mod_cast (calc 5 * g = g * 5 := mul_comm _ _
      _ ≤ g * (K / g) := Nat.mul_le_mul_left g hr5
      _ = K := hK_eq)
  have h1W_le : 1 * (1 + ((m - 1 : ℕ) : ℝ) * x) ≤ (x - 1) * (K : ℝ) := by
    rw [one_mul]; nlinarith only [hwk, hW_hi, hx_lo, hK_ge_5g]
  have hK_lt := htrans (1 + ((m - 1 : ℕ) : ℝ) * x) hWE_le h1W_le
  have hbon_exact : (1 + ((m - 1 : ℕ) : ℝ) * x - (m : ℝ)) / (x - 1) = ((m - 1 : ℕ) : ℝ) := by
    have hm_cast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show m = (m - 1) + 1 by omega)
    rw [hm_cast]; field_simp [ne_of_gt (show 0 < x - 1 by linarith)]; ring
  rw [hbon_exact] at hK_lt
  exact two_branch_propagated_bonus_r_kill_helper_w22 (p1 := 0) (δ := 1) c hnt hgS hgK hq2
    (by norm_num) (by positivity) hW_lo hW_hi (Nat.cast_nonneg _) le_rfl hx_hi hK_lt
    (by simpa using ha1) (by simpa using hb1) ha2 (by simpa using hb2)

private lemma e_le_one_r_kill_pos_half_w22 {m g p2 q2 Rmax : ℕ} (hm : 2 ≤ m)
    (c : W22GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW22 c)
    (hE1 : expandingCountW22 c ≤ 1)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq2 : 1 ≤ q2)
    (hwk : (1 + ((m - 1 : ℕ) : ℝ) * (24727 / 15601 : ℝ)) ≤ 5 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (ha1 : ((m : ℝ) / (g : ℝ) + (m : ℝ) / 243) ^ 2 < 2)
    (heps_nn : (g : ℝ) ≤ (24727 / 15601 : ℝ) * (1 + ((m - 1 : ℕ) : ℝ) * (24727 / 15601 : ℝ)))
    (hb1 : ((24727 / 15601 : ℝ) * (1 + ((m - 1 : ℕ) : ℝ) * (24727 / 15601 : ℝ)) - (g : ℝ)) * 10 +
      (1 + ((m - 1 : ℕ) : ℝ) * (24727 / 15601 : ℝ)) * (1 / 2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ))
    (ha2 : (((m : ℝ) / (g : ℝ) + (m : ℝ) / 177147) ^ q2) * (2 : ℝ) ^ p2 < 1)
    (hb2 : ((24727 / 15601 : ℝ) * (1 + ((m - 1 : ℕ) : ℝ) * (24727 / 15601 : ℝ)) - (g : ℝ)) * (Rmax : ℝ) ≤
      (1 + ((m - 1 : ℕ) : ℝ) * (1054 / 665 : ℝ)) * ((p2 : ℝ) / (q2 : ℝ)) + ((m - 1 : ℕ) : ℝ)) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w22.2.1
  have hx_hi := log3_div_log2_ultra_sharp_bounds_w22.2.2.1
  have hx_gt1 : 1 < x := by linarith
  obtain ⟨_, hdiv⟩ := w22_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  obtain ⟨r0, _, _, _, _, htrans⟩ :=
    universal_exact_propagated_drop_bonus_all_m_circuits_w22 (δ := 1) (by norm_num) c hnt
      (fun j _ => by exact_mod_cast c.hd_pos j)
  have hcard' : (expandingSetW22 (rotateMCircuitW22 c r0.1)).card ≤ 1 := by
    have := rotateMCircuitW22_expandingCount c r0.1
    unfold expandingCountW22 at this hE1; omega
  have hWE_le := e_le_one_weight_le_w22 hm (le_of_lt hx_gt1) (rotateMCircuitW22 c r0.1) hcard'
  have hW_lo : 1 + ((m - 1 : ℕ) : ℝ) * (1054 / 665 : ℝ) ≤ 1 + ((m - 1 : ℕ) : ℝ) * x := by
    have : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith
  have hW_hi : 1 + ((m - 1 : ℕ) : ℝ) * x ≤ 1 + ((m - 1 : ℕ) : ℝ) * (24727 / 15601 : ℝ) := by
    have : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith
  have hK_ge_5g : 5 * (g : ℝ) ≤ (K : ℝ) := by
    have hK_eq : g * (K / g) = K := Nat.mul_div_cancel' hgK
    exact_mod_cast (calc 5 * g = g * 5 := mul_comm _ _
      _ ≤ g * (K / g) := Nat.mul_le_mul_left g hr5
      _ = K := hK_eq)
  have h1W_le : 1 * (1 + ((m - 1 : ℕ) : ℝ) * x) ≤ (x - 1) * (K : ℝ) := by
    rw [one_mul]; nlinarith only [hwk, hW_hi, hx_lo, hK_ge_5g]
  have hK_lt := htrans (1 + ((m - 1 : ℕ) : ℝ) * x) hWE_le h1W_le
  have hbon_exact : (1 + ((m - 1 : ℕ) : ℝ) * x - (m : ℝ)) / (x - 1) = ((m - 1 : ℕ) : ℝ) := by
    have hm_cast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show m = (m - 1) + 1 by omega)
    rw [hm_cast]; field_simp [ne_of_gt (show 0 < x - 1 by linarith)]; ring
  rw [hbon_exact] at hK_lt
  exact two_branch_pos_half_first_r_kill_helper_w22 (δ := 1) c hnt hgS hgK hq2
    (by norm_num) (by positivity) hW_lo hW_hi (Nat.cast_nonneg _) le_rfl hx_hi hK_lt
    ha1 heps_nn (by simpa using hb1) ha2 (by simpa using hb2)

/-- **THEOREM 4 (`[KM2A]` + `[KN2A]` UNIVERSAL EXACT-POLYNOMIAL LOW-`E` (`E ≤ 1, 2, 3`) BONUS & `730.7M` SUPER-RESONANCES!)**:
ZERO Baker, ZERO Sieves, ZERO Floors!
1. **Universal `E ≤ 1` Exact-Integer Bonus (`∀ m ≥ 2, δ ≥ 0`)**:
   `(K : ℝ) < (1 + (m - 1) * x) * L - δ * (m - 1)` (ZERO division by `x - 1`!);
2. **Universal `E ≤ 2` Exact-Linear Bonus (`∀ m ≥ 2, 1 ≤ d_1 < m, δ ≥ 0`, cyclic expanding gap `≥ d_1`)**:
   `(K : ℝ) < (1 + d_1 * x + (m - 1 - d_1) * x^2) * L - δ * ((m - 1) + (m - 1 - d_1) * x)`;
3. **6-Term `E ≤ 1` Arithmetic Super-Resonance Ladder (`m = 37 + 41 t, g = 92 + 103 t, t = 0..5`) — ALL 6 UNCONDITIONAL**:
   - `m = 37, g = 92`: `5,399 ≤ K / 92` (`K > 496,616`);
   - `m = 78, g = 195`: `13,960 ≤ K / 195` (`K > 2,722,005`);
   - `m = 119, g = 298`: `27,128 ≤ K / 298` (`K > 8,083,846`);
   - `m = 160, g = 401`: `50,064 ≤ K / 401` (`K > 20,075,263`);
   - `m = 201, g = 504`: `100,039 ≤ K / 504` (`K > 50,419,152`);
   - **`m = 242, g = 607`: `293,542 ≤ K / 607` (`K > 178,179,387` — `178.18 MILLION` WITH `E ≤ 1`, `22×` PAST `[KM2A]`!!)**;
4. **`[KM2A]` `E ≤ 2` (`m = 46, d_1 = 8, g = 169`)**: **`384,033 ≤ K / 169` (`K > 64,901,408` — `64.90M`!)**;
5. **`[KN2A]` `E = 3` (`m = 25, c = (2, 4, 16), g = 130`, exact quadratic bonus `24 + 21 x + 16 x^2`)**:
   - **`δ = 1` UNCONDITIONAL**: **`3,371,733 ≤ K / 130` (`K > 438,325,160` — `438.33 MILLION`!)**;
   - **`δ = 2`**: **`4,496,244 ≤ K / 130` (`K > 584,511,590` — `584.51 MILLION`!)**;
   - **`δ = 3`**: **`5,620,755 ≤ K / 130` (`K > 730,698,020` — `730.70 MILLION`!)**! -/
theorem universal_low_expanding_exact_polynomial_bonus_and_seven_thirty_million_kills :
    -- (1) Universal E <= 1 Exact-Integer Bonus (m - 1):
    (∀ {m : ℕ} {δ : ℝ}, 2 ≤ m → 0 ≤ δ → ∀ c : W22GeneralMCircuitPos m, IsNontrivialMCircuitW22 c →
      expandingCountW22 c ≤ 1 → (∀ j : Fin m, j ∈ expandingSetW22 c → δ ≤ (c.d j : ℝ)) →
      let x := Real.log 3 / Real.log 2
      let K := ∑ j : Fin m, c.a j
      let S := ∑ j : Fin m, (c.a j + c.d j)
      δ * (1 + ((m - 1 : ℕ) : ℝ) * x) ≤ (x - 1) * (K : ℝ) →
      (K : ℝ) < (1 + ((m - 1 : ℕ) : ℝ) * x) * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2) -
        δ * ((m - 1 : ℕ) : ℝ)) ∧
    -- (2) Universal E <= 2 Exact-Linear Bonus ((m - 1) + (m - 1 - d1) * x):
    (∀ {m d1 : ℕ} {δ : ℝ}, 2 ≤ m → 1 ≤ d1 → d1 < m → 0 ≤ δ → ∀ c : W22GeneralMCircuitPos m, IsNontrivialMCircuitW22 c →
      expandingCountW22 c ≤ 2 →
      (∀ i ∈ expandingSetW22 c, ∀ j ∈ expandingSetW22 c, i ≠ j → d1 ≤ (j.1 + m - i.1) % m) →
      (∀ j : Fin m, j ∈ expandingSetW22 c → δ ≤ (c.d j : ℝ)) →
      let x := Real.log 3 / Real.log 2
      let K := ∑ j : Fin m, c.a j
      let S := ∑ j : Fin m, (c.a j + c.d j)
      let W2 := 1 + (d1 : ℝ) * x + ((m - 1 - d1 : ℕ) : ℝ) * x ^ 2
      δ * W2 ≤ (x - 1) * (K : ℝ) →
      (K : ℝ) < W2 * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2) -
        δ * (((m - 1 : ℕ) : ℝ) + ((m - 1 - d1 : ℕ) : ℝ) * x)) ∧
    -- (3) 6-Term E <= 1 Arithmetic Super-Resonance Ladder (496K -> 178.18M!):
    ((∀ c : W22GeneralMCircuitPos 37, IsNontrivialMCircuitW22 c → expandingCountW22 c ≤ 1 →
        92 ∣ ∑ j : Fin 37, (c.a j + c.d j) → 92 ∣ ∑ j : Fin 37, c.a j → 5399 ≤ (∑ j : Fin 37, c.a j) / 92) ∧
     (∀ c : W22GeneralMCircuitPos 78, IsNontrivialMCircuitW22 c → expandingCountW22 c ≤ 1 →
        195 ∣ ∑ j : Fin 78, (c.a j + c.d j) → 195 ∣ ∑ j : Fin 78, c.a j → 13960 ≤ (∑ j : Fin 78, c.a j) / 195) ∧
     (∀ c : W22GeneralMCircuitPos 119, IsNontrivialMCircuitW22 c → expandingCountW22 c ≤ 1 →
        298 ∣ ∑ j : Fin 119, (c.a j + c.d j) → 298 ∣ ∑ j : Fin 119, c.a j → 27128 ≤ (∑ j : Fin 119, c.a j) / 298) ∧
     (∀ c : W22GeneralMCircuitPos 160, IsNontrivialMCircuitW22 c → expandingCountW22 c ≤ 1 →
        401 ∣ ∑ j : Fin 160, (c.a j + c.d j) → 401 ∣ ∑ j : Fin 160, c.a j → 50064 ≤ (∑ j : Fin 160, c.a j) / 401) ∧
     (∀ c : W22GeneralMCircuitPos 201, IsNontrivialMCircuitW22 c → expandingCountW22 c ≤ 1 →
        504 ∣ ∑ j : Fin 201, (c.a j + c.d j) → 504 ∣ ∑ j : Fin 201, c.a j → 100039 ≤ (∑ j : Fin 201, c.a j) / 504) ∧
     (∀ c : W22GeneralMCircuitPos 242, IsNontrivialMCircuitW22 c → expandingCountW22 c ≤ 1 →
        607 ∣ ∑ j : Fin 242, (c.a j + c.d j) → 607 ∣ ∑ j : Fin 242, c.a j → 293542 ≤ (∑ j : Fin 242, c.a j) / 607)) ∧
    -- (4) [KM2A] E <= 2 m=46, d1=8, g=169 => 64.90M!:
    (∀ c : W22GeneralMCircuitPos 46, IsNontrivialMCircuitW22 c → expandingCountW22 c ≤ 2 →
      (∀ i ∈ expandingSetW22 c, ∀ j ∈ expandingSetW22 c, i ≠ j → 8 ≤ (j.1 + 46 - i.1) % 46) →
      169 ∣ ∑ j : Fin 46, (c.a j + c.d j) → 169 ∣ ∑ j : Fin 46, c.a j → 384033 ≤ (∑ j : Fin 46, c.a j) / 169) ∧
    -- (5) [KN2A] E = 3 m=25, c=(2,4,16), g=130 => 438.33M (d=1), 584.51M (d=2), 730.70M (d=3)!:
    ((∀ c : W22GeneralMCircuitPos 25, IsNontrivialMCircuitW22 c → HasExpandingMaskW22 sigKN2AW22 c →
        130 ∣ ∑ j : Fin 25, (c.a j + c.d j) → 130 ∣ ∑ j : Fin 25, c.a j → 3371733 ≤ (∑ j : Fin 25, c.a j) / 130) ∧
     (∀ c : W22GeneralMCircuitPos 25, IsNontrivialMCircuitW22 c → HasExpandingMaskW22 sigKN2AW22 c →
        (∀ j : Fin 25, j ∈ expandingSetW22 c → 2 ≤ c.d j) →
        130 ∣ ∑ j : Fin 25, (c.a j + c.d j) → 130 ∣ ∑ j : Fin 25, c.a j → 4496244 ≤ (∑ j : Fin 25, c.a j) / 130) ∧
     (∀ c : W22GeneralMCircuitPos 25, IsNontrivialMCircuitW22 c → HasExpandingMaskW22 sigKN2AW22 c →
        (∀ j : Fin 25, j ∈ expandingSetW22 c → 3 ≤ c.d j) →
        130 ∣ ∑ j : Fin 25, (c.a j + c.d j) → 130 ∣ ∑ j : Fin 25, c.a j → 5620755 ≤ (∑ j : Fin 25, c.a j) / 130)) := by
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w22.2.1
  have hx_hi := log3_div_log2_ultra_sharp_bounds_w22.2.2.1
  have hx_gt1 : 1 < Real.log 3 / Real.log 2 := by linarith
  have hxm1_ne : Real.log 3 / Real.log 2 - 1 ≠ 0 := by linarith
  have hE1_law : ∀ {m : ℕ} {δ : ℝ}, 2 ≤ m → 0 ≤ δ → ∀ c : W22GeneralMCircuitPos m, IsNontrivialMCircuitW22 c →
      expandingCountW22 c ≤ 1 → (∀ j : Fin m, j ∈ expandingSetW22 c → δ ≤ (c.d j : ℝ)) →
      let x := Real.log 3 / Real.log 2
      let K := ∑ j : Fin m, c.a j
      let S := ∑ j : Fin m, (c.a j + c.d j)
      δ * (1 + ((m - 1 : ℕ) : ℝ) * x) ≤ (x - 1) * (K : ℝ) →
      (K : ℝ) < (1 + ((m - 1 : ℕ) : ℝ) * x) * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2) -
        δ * ((m - 1 : ℕ) : ℝ) := by
    intro m δ hm hδ_nn c hnt hE1 hδ
    dsimp only
    intro hδW
    obtain ⟨r0, _, _, _, _, htrans⟩ :=
      universal_exact_propagated_drop_bonus_all_m_circuits_w22 hδ_nn c hnt hδ
    have hcard' : (expandingSetW22 (rotateMCircuitW22 c r0.1)).card ≤ 1 := by
      have := rotateMCircuitW22_expandingCount c r0.1
      unfold expandingCountW22 at this hE1; omega
    have hK_lt := htrans _ (e_le_one_weight_le_w22 hm (le_of_lt hx_gt1) _ hcard') hδW
    have hbon : (1 + ((m - 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2) - (m : ℝ)) / (Real.log 3 / Real.log 2 - 1) =
        ((m - 1 : ℕ) : ℝ) := by
      have hm_cast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show m = (m - 1) + 1 by omega)
      rw [div_eq_iff hxm1_ne, hm_cast]; ring
    rwa [hbon] at hK_lt
  have hE2_law : ∀ {m d1 : ℕ} {δ : ℝ}, 2 ≤ m → 1 ≤ d1 → d1 < m → 0 ≤ δ → ∀ c : W22GeneralMCircuitPos m, IsNontrivialMCircuitW22 c →
      expandingCountW22 c ≤ 2 →
      (∀ i ∈ expandingSetW22 c, ∀ j ∈ expandingSetW22 c, i ≠ j → d1 ≤ (j.1 + m - i.1) % m) →
      (∀ j : Fin m, j ∈ expandingSetW22 c → δ ≤ (c.d j : ℝ)) →
      let x := Real.log 3 / Real.log 2
      let K := ∑ j : Fin m, c.a j
      let S := ∑ j : Fin m, (c.a j + c.d j)
      let W2 := 1 + (d1 : ℝ) * x + ((m - 1 - d1 : ℕ) : ℝ) * x ^ 2
      δ * W2 ≤ (x - 1) * (K : ℝ) →
      (K : ℝ) < W2 * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2) -
        δ * (((m - 1 : ℕ) : ℝ) + ((m - 1 - d1 : ℕ) : ℝ) * x) := by
    intro m d1 δ hm hd1 hd1m hδ_nn c hnt hE2 hgap hδ
    dsimp only
    intro hδW
    obtain ⟨r0, _, _, _, _, htrans⟩ :=
      universal_exact_propagated_drop_bonus_all_m_circuits_w22 hδ_nn c hnt hδ
    have hcard' : (expandingSetW22 (rotateMCircuitW22 c r0.1)).card ≤ 2 := by
      have := rotateMCircuitW22_expandingCount c r0.1
      unfold expandingCountW22 at this hE2; omega
    have hgap' := rotate_expanding_gap_w22 c r0.1 hgap
    have hK_lt := htrans _ (e_le_two_weight_le_w22 hm hd1 hd1m (le_of_lt hx_gt1) _ hcard' hgap') hδW
    have hbon : (1 + (d1 : ℝ) * (Real.log 3 / Real.log 2) + ((m - 1 - d1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2) ^ 2 - (m : ℝ)) /
        (Real.log 3 / Real.log 2 - 1) = ((m - 1 : ℕ) : ℝ) + ((m - 1 - d1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2) := by
      have hm_cast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show m = (m - 1) + 1 by omega)
      have hd_cast : ((m - 1 : ℕ) : ℝ) = (d1 : ℝ) + ((m - 1 - d1 : ℕ) : ℝ) := by
        exact_mod_cast (show m - 1 = d1 + (m - 1 - d1) by omega)
      rw [div_eq_iff hxm1_ne, hm_cast, hd_cast]; ring
    rwa [hbon] at hK_lt
  refine ⟨hE1_law, hE2_law, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro c hnt hE1 hgS hgK
    exact e_le_one_r_kill_neg0_w22 (p2 := 21) (q2 := 16) (Rmax := 5398) (by decide) c hnt hE1 hgS hgK (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro c hnt hE1 hgS hgK
    exact e_le_one_r_kill_neg0_w22 (p2 := 29) (q2 := 22) (Rmax := 13959) (by decide) c hnt hE1 hgS hgK (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro c hnt hE1 hgS hgK
    exact e_le_one_r_kill_neg0_w22 (p2 := 29) (q2 := 22) (Rmax := 27127) (by decide) c hnt hE1 hgS hgK (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro c hnt hE1 hgS hgK
    exact e_le_one_r_kill_pos_half_w22 (p2 := 29) (q2 := 22) (Rmax := 50063) (by decide) c hnt hE1 hgS hgK (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro c hnt hE1 hgS hgK
    exact e_le_one_r_kill_pos_half_w22 (p2 := 29) (q2 := 22) (Rmax := 100038) (by decide) c hnt hE1 hgS hgK (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro c hnt hE1 hgS hgK
    exact e_le_one_r_kill_pos_half_w22 (p2 := 29) (q2 := 22) (Rmax := 293541) (by decide) c hnt hE1 hgS hgK (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- [KM2A] E <= 2 m=46, d1=8, g=169 => 384,033 <= K / 169 (64.90M!)
    intro c hnt hE2 hgap hgS hgK
    set x := Real.log 3 / Real.log 2
    set K := ∑ j : Fin 46, c.a j
    obtain ⟨_, hdiv⟩ := w22_nontrivial_r_ge_five_and_bernoulli c hnt
    obtain ⟨hr5, _⟩ := hdiv hgS hgK
    have hK_ge_5g : 5 * (169 : ℝ) ≤ (K : ℝ) := by
      have hK_eq : 169 * (K / 169) = K := Nat.mul_div_cancel' hgK
      exact_mod_cast (calc 5 * 169 = 169 * 5 := mul_comm _ _
        _ ≤ 169 * (K / 169) := Nat.mul_le_mul_left 169 hr5
        _ = K := hK_eq)
    have hW_lo : 1 + (8 : ℝ) * (1054 / 665 : ℝ) + (37 : ℝ) * (1054 / 665 : ℝ) ^ 2 ≤
        1 + (8 : ℝ) * x + (37 : ℝ) * x ^ 2 := by
      have hx2 : (1054 / 665 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) 2
      nlinarith only [hx_lo, hx2]
    have hW_hi : 1 + (8 : ℝ) * x + (37 : ℝ) * x ^ 2 ≤
        1 + (8 : ℝ) * (24727 / 15601 : ℝ) + (37 : ℝ) * (24727 / 15601 : ℝ) ^ 2 := by
      have hx2 : x ^ 2 ≤ (24727 / 15601 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith only [hx_lo]) (le_of_lt hx_hi) 2
      nlinarith only [hx_hi, hx2]
    have h1W_le : 1 * (1 + (8 : ℝ) * x + (37 : ℝ) * x ^ 2) ≤ (x - 1) * (K : ℝ) := by
      have hnum : 1 + (8 : ℝ) * (24727 / 15601 : ℝ) + (37 : ℝ) * (24727 / 15601 : ℝ) ^ 2 ≤
          5 * ((1054 / 665 : ℝ) - 1) * (169 : ℝ) := by norm_num
      rw [one_mul]; nlinarith only [hW_hi, hnum, hx_lo, hK_ge_5g]
    have h45 : ((46 - 1 : ℕ) : ℝ) = 45 := by norm_num
    have h37 : ((46 - 1 - 8 : ℕ) : ℝ) = 37 := by norm_num
    have hK_lt := hE2_law (m := 46) (d1 := 8) (δ := 1) (by decide) (by decide) (by decide) (by norm_num)
      c hnt hE2 hgap (fun j _ => by exact_mod_cast c.hd_pos j) (by rw [h37]; exact h1W_le)
    rw [h45, h37] at hK_lt
    exact two_branch_propagated_bonus_r_kill_helper_w22 (p1 := 1) (p2 := 15) (q2 := 8) (Rmax := 384032) (δ := 1)
      c hnt hgS hgK (by decide) (by norm_num) (by norm_num) hW_lo hW_hi (by norm_num)
      (by linarith only [hx_lo] : (45 : ℝ) + 37 * (1054 / 665 : ℝ) ≤ 45 + 37 * x) hx_hi
      hK_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- [KN2A] E = 3 m=25, c=(2,4,16), g=130, delta = 1 => 3,371,733 <= K / 130 (438.33M!)
    intro c hnt hmask hgS hgK
    exact sig_propagated_r_kill_deg_w22 (eMax := 3) (p1 := 1) (p2 := 19) (q2 := 8) (Rmax := 3371732) (δ := 1)
      (by decide) sigKN2AW22 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j _ => by exact_mod_cast c.hd_pos j) (by decide) (by decide)
      (by simp only [Fin.mk_zero, sigKN2AW22_poly]; norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKN2AW22_poly, sigKN2AW22_bonus_exact]; norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKN2AW22_poly, sigKN2AW22_bonus_exact]; norm_num)
  · -- [KN2A] E = 3 m=25, c=(2,4,16), g=130, delta = 2 => 4,496,244 <= K / 130 (584.51M!)
    intro c hnt hmask hδ2 hgS hgK
    exact sig_propagated_r_kill_deg_w22 (eMax := 3) (p1 := 1) (p2 := 19) (q2 := 8) (Rmax := 4496243) (δ := 2)
      (by decide) sigKN2AW22 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j hj => by exact_mod_cast hδ2 j hj) (by decide) (by decide)
      (by simp only [Fin.mk_zero, sigKN2AW22_poly]; norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKN2AW22_poly, sigKN2AW22_bonus_exact]; norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKN2AW22_poly, sigKN2AW22_bonus_exact]; norm_num)
  · -- [KN2A] E = 3 m=25, c=(2,4,16), g=130, delta = 3 => 5,620,755 <= K / 130 (730.70M!)
    intro c hnt hmask hδ3 hgS hgK
    exact sig_propagated_r_kill_deg_w22 (eMax := 3) (p1 := 1) (p2 := 19) (q2 := 8) (Rmax := 5620754) (δ := 3)
      (by decide) sigKN2AW22 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j hj => by exact_mod_cast hδ3 j hj) (by decide) (by decide)
      (by simp only [Fin.mk_zero, sigKN2AW22_poly]; norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKN2AW22_poly, sigKN2AW22_bonus_exact]; norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKN2AW22_poly, sigKN2AW22_bonus_exact]; norm_num)

end LowExpandingExactPolynomialBonusAndSuperResonances


/-! ### §4. Mandatory Brutal Double Falsification (`3x - 1` + `4` Exact `r = 5, d_j = 3`-on-`E` `ℤ_{(2)}` Witnesses) & Capstone -/

section MandatoryDoubleFalsificationAndCapstone

/-- Positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `3x + 1` `m`-circuit predicate. -/
def IsValidRationalMCircuitW22 {m : ℕ} (a d : Fin m → ℕ) (w : Fin m → ℚ) : Prop :=
  (∀ j : Fin m, 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j : Fin m, 0 < w j ∧ (w j).num % 2 ≠ 0 ∧ (w j).den % 2 = 1) ∧
  (∀ j : Fin m, w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := j.2; omega)⟩ *
      (2 : ℚ) ^ (a j + d j) =
    (3 : ℚ) ^ (a j) * w j + ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j)))

-- w22W1: m=37, K=460, S=736
def w22W1_a : Fin 37 → ℕ := ![100, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]
def w22W1_d : Fin 37 → ℕ := ![3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
def w22W1_w : Fin 37 → ℚ := ![(58841845793292841121394351081851077745967928761628920380220190615654994020632902445236131558978538208886008430894510222456212764461144468907345670678268777515981423300884457819500485104869626098791485622788038068538829565 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (6633983608393502175638909283403179710860902217686699893124048791590560126429197543069120840830354204273074974064968416910092661675470325429052765582290239799930167261337088313391605076968204310327195982812001964460568851857007546816599805 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (1494331734054671913640967675530651784032804287158669999557496311623254186604810207471453643732457599050940838529419765735282041440741700584889626805193631475693758432647185970041448623577376127901092526881572670549263078067139685262628605 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (336604288346078208880544190715951079262630814945879940714984724901492679796757199278602957386656449141876360344763194144013912800603110464867848005569083040719714758463111402351616361857577035249424043264797465409459402848489220796913405 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (75821482172193818345577735810161658501621700258177608467855411683058173512010182063714803631341766749830964026992099265272489277380974509068111920291411377295099642660745454065495354997635870767351700243072920547474130563080852586174205 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (17079096606391437300429900285671456526688735119955352696749688049347925855729562940172282760760801018904875285048490479663044401195580580334215221913568534988733302126482198448936672235212676563014046956750087869421730572308304923531005 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (3847135831874130788226933443456407025583172305445442185625947376866555258440613818216173466300750644128208208468335468747470859577724264348314853633107254183722979394671777531798863784749087106181412645439979887525077713363876796503805 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (866582961030348621787598615781707402510424584215905344152002663390937077596058319320962064443101739021902459700552978057034679237938506891911385132615317804271019605431232088317149722281800066094627430258436284684595174500467615012605 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (195201329291859496932266118225542325137596366935010412541151522849777341112712686179393544590302093797818566271793257091536456837715693506736945086360021664476636466412734743757855083935582596192266208291673863251613098094578299377405 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (43969891713558851738851320831003477581336702772490710329049971802204475513633263070810172364395850470346147207939677519653428675672095684237992181501131200614337386609637019991979118436826968063205357019413753452433415821890928318205 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (9904396575157534912885628801622204657487303552471843233398785859332885316031788861449135886095611814325338517672152723586683184871190808212827882188491494954070898102201726830010086581297102472564662566076323553096558756614146955005 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (2231005528910207652843636047094407779128908263840808065204561010621396479445143923596048106069554409237399322605292251163338555635722393813070776513320360083415548828994838150806635950967272176003450534616050199039467719445534807805 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (502543050692669096255578986234300823142180040427821326439985879809458367904903456771375482157663754814495416624216796313614445941336199958199952336481750986974937107064931040141182779159616272447988615801590660451069096346133796605 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (113199861925169423449914231798843762732404059042348250812432333288026889220136079583531801701985840183536658291863110807093759016043954623817829164415470513129563260750542440830558296653549860670315005709141390988077952946336241405 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (25498728374403095860872719940249616155954237856928025124522599063539556361642927516099468758156016952627372858028452087174401555062273583054241246372937417960131649685561619599887119485654675012585479180405135676035090906332862205 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (5743692077409073957623695611109426942419747305254597898855096102488559512731023614313382378150343612928724803590804219008362512728642892380225808398032263782810150044997454435512186850968995317825077218142611491156478538320779005 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (1293789969021317612389962862652857145399795932780826978107566567778246429344033969322207242908053096892250694068981598741118404868998732477233797911505109054810816730957562663084912539348074372482414500439212631778056061671511805 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (291431457675688399324980696119913458173572526587270386695133433717923563816238743999163798995844491387498497973880799546170218662165358460999303789118398088572288926160422277380650298644858731836285308782459094609795606258980605 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (65646134584379578973287993057460028810240671147804584821686915265744590097401844203248606126383409133279013922292332552218438543881881050550731083152162371388531798988080577263726085039801281104957173718755025028769103147505405 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (14787074132037757177072544971160847633195296346760059160885434140551123074988208582944512865622882682055997893841376636668745763560679506324741666211090850148359700437667044815131961622271078589415353011904356675917105839806205 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (3330864336466116265036694468964038439304334369271052371698320725933397572186302875610618506207262540384748986889470448248282930212647012790651818337581129316637737519181904291003870215709261693586232486853906863723969285003005 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (750306581115202934139153665801580454036438045842904628874873078763284683030153087279170416496519766392036673402977877294761545605835601082985530239883392555955249312800567839247432267611770521246549954033380698867277846615805 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (169025472656813341868611952522085285075546284055075435507938263860986724687480781786068616534172163313211030248589831708234734999269717256058396123211053467585726279282304838225986404280133114952734669760159684811557430564605 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (76179087301545941595628311573094289694765529216950751698828387118596739305866280315132165731486236308111701285269723049046819550639739122588743979397990794202122986983952389256268487394266953139695576084578496980779085010685 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (34351037002144202713796867676633037205753972267820316104314462620905499019619372528897680231548787396642354087126037927767009832880403957158678904934966366401918589348107862895086287731535698646759285782687982147560468322045 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (15507160795712826987224717021709479937812356771839457557710666786065334471412328630358250496091890265497994630467205662092788915949473001779346075787878281706680327354707415529505174237542947742268662262513322339312130791165 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (7017841596237986401299737437796965189317754923830930058943519414761952540816337608897871571157546403369215932070542862594825423183248773994661137522601149190436399342253931822151970115329370867274255919108220662239559358205 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (3193334383333705839789391067477979567797844153238770480431699307278329802018099435785277614107619106045285166066937655933179562249160834339678678113830783300302063212436993349896268285704512004271137784253119275753824261885 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (1470362837810750037813191399959624908029707471928525493313592728246954381613305384545305991107732349303335796241598271105271798254585648573938785187588097330403515741355752506327642359972713519457667914677169555213997512445 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (694150170028271574442733833375676205754250449111381814691636281521309795435611567927957630157107401954890908402727533383232571294474639782731090657850972972519762311028327956676429345076038648167456562682920172827551667965 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (344460062149490669416777497550972326049481606488018189516557651282184832291639993698238061021262579903054343903845406065813944030317573757096148379664575754130802378263098981515033491525060907118142520599878548525357143805 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (186921829879180201423020664099793284052053510570758983103569232420871279826671293390844332094394134336198743187487291930329229359593005643786534529379018431829703020125174743277230881079415119831605770790906953726923577085 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (115949577397112613955343759356914017306248673261354694777454172413076297225475486624705932593336281840797312167130310411879545852882075601345590710367239605500985857049260067803414914708222660011943992993437137890950190845 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (83976001524206051360900601793420076402981538875040197238935128083240131395870298684232709081541503917206010437385899693473361760262952462337295334018160260439611804906394423943144536608761725869707601413520793017152640765 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (69571646042339141459172742212680073073536493263639709223554184413863790483453026172201128155424790648085658448862967957395734467743828604951272127856380580214017655088095524068990594070347200264201340073169838973170161405 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (63082366967870458881756296439493454599717519735292026905284612402045831235579128432310435848095492233258024289238558502411849168092020860697829101880985924317707924919785497986616661018659278187178488313172406376253036285 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507, (60158894066958736793790417331362834526318650656652788218063085624962711456925367235084441813858677794650564500026051224676379784401075460532869711310756744660563811327953995223722233736180029295530215809692728051245717245 : ℚ) / 71696611392652009005202413304622842677723711435063082474585328415453825548512016879577579164703039983089801187284221372026974055568324393961537064436935289808066947346646655602791786364115072505799808534313275778052789507]

-- w22W2: m=11, K=930, S=1488
def w22W2_a : Fin 11 → ℕ := ![132, 132, 132, 132, 132, 1, 133, 1, 133, 1, 1]
def w22W2_d : Fin 11 → ℕ := ![3, 3, 3, 3, 3, 135, 3, 134, 3, 134, 134]
def w22W2_w : Fin 11 → ℚ := ![(75451668723369805989909836151528549820589278284514264808027808560335605257420220396071114079944928894546959621949209156885326900546755795311243955339528688097278097671621699923249575588700138314789691783416950078264509123213595957822178867327756916836792780383086095544085129904169760033292515575851137834390765940733048035533045410644775897932086495593590480954470919966362283796752447246759251260663637371800575732256505623871892304815111919 : ℚ) / 1223231681089160236068298177727123639884955259263672613505767949110489556454543781887528502501666765180327117726040944551080012673753839784836406701686985463581149743676941838540715502130930351885394583479582370168956798606820699194623271455874691469483717584092070139573832210261359384281291779375501929149337390180774684163133465345546245060595864926533129680415097727764556944112209268456983618320124176901119237349789877215000774705628055421201, (26822034472703712525997637121176386917586995514033665252537194198555785966348609227405987197373472672117189117617978442878554572794332643416657012165354694127717038431903198802429366434058771725871995736113869789075273886021115603506998422521686084062397701720255183721990260851403623660913955277122335216760986781525153291332963115766122102908988282828466458712953521668230306487257380765901558991605211511344865694112153399440509158794658521268749006148819438683733743 : ℚ) / 1223231681089160236068298177727123639884955259263672613505767949110489556454543781887528502501666765180327117726040944551080012673753839784836406701686985463581149743676941838540715502130930351885394583479582370168956798606820699194623271455874691469483717584092070139573832210261359384281291779375501929149337390180774684163133465345546245060595864926533129680415097727764556944112209268456983618320124176901119237349789877215000774705628055421201, (588095592668545247781235159735584514416260755350018433264715422135755083384281786102396461906605530347820802302794746610933435349461510311878882149132778383035706191025537082222196316138508323604338544500616249656526481449105657021945595897961572744792033297478817423086513102428706909125429799392692758063836577799444054731087609395873802392060679071405885093661728555764598532762217072849623291693852937728607490558517223843971421417481803578247435087413778216475871268650409831611320418031 : ℚ) / 1223231681089160236068298177727123639884955259263672613505767949110489556454543781887528502501666765180327117726040944551080012673753839784836406701686985463581149743676941838540715502130930351885394583479582370168956798606820699194623271455874691469483717584092070139573832210261359384281291779375501929149337390180774684163133465345546245060595864926533129680415097727764556944112209268456983618320124176901119237349789877215000774705628055421201, (12894488912395484659279091981235865849152729712629684112010132611803010466756795213460648782332913878536600732692589515507234330799453462129192527480726040777786179459633765772241510654551353698624080004992396941611393839542550428336136320457408974540190720669866453005556016583441038350458375964658404583504735743292571808942386428338832121299514149364023839731222763638164854047558723932302733226276665831395123163560507335259831710346222916715208692107956692963018238889499891493528505369857084525072032345538287 : ℚ) / 1223231681089160236068298177727123639884955259263672613505767949110489556454543781887528502501666765180327117726040944551080012673753839784836406701686985463581149743676941838540715502130930351885394583479582370168956798606820699194623271455874691469483717584092070139573832210261359384281291779375501929149337390180774684163133465345546245060595864926533129680415097727764556944112209268456983618320124176901119237349789877215000774705628055421201, (282722479788417320000188677574247349771786900834995540981016400123590237224741785067926922994076897927122960541513720755156249079108516053244625337047741165046281796550355879089430118600160294609653973001981067186223451837928606566309129496889780892711336178943000750369505009203301934754519735376224170763942054712007997852273854002207466786897266433656124796360485063320900214750136849733230742713461557175701623385331309662749837731379134560107246329249163778076391486367574843312341988111411034447737432836182573149118568608204766959 : ℚ) / 1223231681089160236068298177727123639884955259263672613505767949110489556454543781887528502501666765180327117726040944551080012673753839784836406701686985463581149743676941838540715502130930351885394583479582370168956798606820699194623271455874691469483717584092070139573832210261359384281291779375501929149337390180774684163133465345546245060595864926533129680415097727764556944112209268456983618320124176901119237349789877215000774705628055421201, (6198927396096585927750963357772134429183849347971381630547630200789859771716881249319700328063880815742285171171229441866745500528070352377531857085597558329044643325165180254054857733925184993195872979335526064544813710827824217884708275208206455638990494070142025182525393645190673906975075834377386366223202430658278734006655357104164324067598698825019413736862252169083377110292980293584226332155964387916957096378744997922663538250541314744448082210125812369239627365414710810695084688448823515699560202025375469358425721736450939186594097845305909591973 : ℚ) / 1223231681089160236068298177727123639884955259263672613505767949110489556454543781887528502501666765180327117726040944551080012673753839784836406701686985463581149743676941838540715502130930351885394583479582370168956798606820699194623271455874691469483717584092070139573832210261359384281291779375501929149337390180774684163133465345546245060595864926533129680415097727764556944112209268456983618320124176901119237349789877215000774705628055421201, (213480589900460430848910828165425190683304761726745477884610821457596804295015139257808893416631083702878221331314513590871587559409225108615354038176478593834356539696345179126545473382749470911107838325978636277543134618868490199205754377612593649310264495377015070519354563199759215241632127899185807488605005930373249119938993608020556129812897519554292468113197821353291499589251633557990676609524147950355139656813911699380006446668475926166654091116064890080064008164792518971298666424165614555286463451542765295 : ℚ) / 1223231681089160236068298177727123639884955259263672613505767949110489556454543781887528502501666765180327117726040944551080012673753839784836406701686985463581149743676941838540715502130930351885394583479582370168956798606820699194623271455874691469483717584092070139573832210261359384281291779375501929149337390180774684163133465345546245060595864926533129680415097727764556944112209268456983618320124176901119237349789877215000774705628055421201, (7021111364716318302942394279362303556960162706621300701533075978571059679037978427360547498141986381143183302530256869216600582069293871265412053024583055807493399817467498466484060714417174392222534873519055838580552196998125462933328328650666630435812491081211795793027734718216740165797914781996036611318336707236498326808470482920766097977960299998116441593341991055801845050771440355183432275096214607896727543209330839479036939577743283165618152609191864632001527600664609878795065090182356397827602063423969197673324190322903584489381 : ℚ) / 1223231681089160236068298177727123639884955259263672613505767949110489556454543781887528502501666765180327117726040944551080012673753839784836406701686985463581149743676941838540715502130930351885394583479582370168956798606820699194623271455874691469483717584092070139573832210261359384281291779375501929149337390180774684163133465345546245060595864926533129680415097727764556944112209268456983618320124176901119237349789877215000774705628055421201, (483590434319425411240659908280159575698436170415703472086761985338570190497664931949414969218363136634486401319212972029828950319876627077058548342518110355093017790859154625838342220267533658933644947666417189258042696457430558536751936303326230806941665509005392989712718428958253851613503657344520979028039448134575292123353849579100989667813667086863154110151043210693135578837604469824048943494820424567869849592186381947743503737443782484288055144478665013413763270253105881131158648659726483183 : ℚ) / 1223231681089160236068298177727123639884955259263672613505767949110489556454543781887528502501666765180327117726040944551080012673753839784836406701686985463581149743676941838540715502130930351885394583479582370168956798606820699194623271455874691469483717584092070139573832210261359384281291779375501929149337390180774684163133465345546245060595864926533129680415097727764556944112209268456983618320124176901119237349789877215000774705628055421201, (15904688552019478145499391639103770933144231398447496089936338620277200602643905760603599603687969217878575306600601537525882724611546965010261977655375211876006956544007390529256018430723553638502978317475367977957625010130540117206227109746818476078987542451333691692803811267747904368133711847908460705039994279856694519746867351376106648324592408584291207149052174152438279332007647134340329515699529141587727301795564935138712902957872887641741092763578570763230842977762987023243676815758543583939597831048275407814565 : ℚ) / 1223231681089160236068298177727123639884955259263672613505767949110489556454543781887528502501666765180327117726040944551080012673753839784836406701686985463581149743676941838540715502130930351885394583479582370168956798606820699194623271455874691469483717584092070139573832210261359384281291779375501929149337390180774684163133465345546245060595864926533129680415097727764556944112209268456983618320124176901119237349789877215000774705628055421201, (1095461223309773693229023567190764163251786566248802402270100147249095430888016811270829550682293055828865794693042776197770937738920248752115156855941727836587019610197701392930107000905087758175652860660741209544771417300095266770722147990986372957925940589943503338528040659824337117471756487308074485748308178832204281456921899868633808887756232285656232096046047610866013730457140007218716532762666535279901707566151425515934357555154625847145807248691463360243956507280160472997 : ℚ) / 1223231681089160236068298177727123639884955259263672613505767949110489556454543781887528502501666765180327117726040944551080012673753839784836406701686985463581149743676941838540715502130930351885394583479582370168956798606820699194623271455874691469483717584092070139573832210261359384281291779375501929149337390180774684163133465345546245060595864926533129680415097727764556944112209268456983618320124176901119237349789877215000774705628055421201]

-- w22W3: m=6, K=200, S=320
def w22W3_a : Fin 6 → ℕ := ![49, 50, 1, 49, 50, 1]
def w22W3_d : Fin 6 → ℕ := ![3, 3, 54, 3, 3, 54]
def w22W3_w : Fin 6 → ℚ := ![(515377529218964769769495771083175107429802709969 : ℚ) / 946124116598891587167223702950661746953825020975, (77657072546041495478512656385197192720696931553799312337 : ℚ) / 946124116598891587167223702950661746953825020975, (6189477462788417422026765405619561357591502904185523725780125339 : ℚ) / 946124116598891587167223702950661746953825020975, (515377529218964769769495771083175107429802709969 : ℚ) / 946124116598891587167223702950661746953825020975, (77657072546041495478512656385197192720696931553799312337 : ℚ) / 946124116598891587167223702950661746953825020975, (6189477462788417422026765405619561357591502904185523725780125339 : ℚ) / 946124116598891587167223702950661746953825020975]

-- w22W4: m=25, K=650, S=1040
def w22W4_a : Fin 25 → ℕ := ![200, 3, 3, 200, 3, 3, 3, 3, 200, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
def w22W4_d : Fin 25 → ℕ := ![3, 18, 18, 3, 18, 18, 18, 18, 3, 18, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]
def w22W4_w : Fin 25 → ℚ := ![(4913164442834687076568306560677890154755315353103922628279858870533100446129949500252460647975691469206717300091690091561776593389294555488185176724614643084235789815891398939252898634444083880576795559475479405190771710048243304017923818999448825101540233166019306855209318768191894073329253313100186922721 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (88164764106385156155087688747215659910167583881800459686052671126700379375794502691590920600746355186036878844982906553029528026594146385515442946686357267190239620829755210015593736848843755672895429488820820807737385661565872648329173733637461211014838049832897356344197517785071496466719423080858364437763005750593701988622113218223036664137 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (1135086360393714531034168050849353265073847886992482435076453547590027207770362353384011975888426215835676159123659397698105030098748376867988178397520540685095903206279830386426727387698587887458355339559445654617446246417851059975977002896603345646210301152440364205548722331438706203789369133681075205899144394698874464429747341833767241 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (14613786568942209404908436476237068072544568250135988130404501149857720465267770087239914685350836301690530900199448259807681761298104626474582196275605817924226684254522111409578937318536788868711692703493450189537407905534078822986674062850533281824977438689204661908612312013641908340905771716966349010747558670471546896001676357345 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (301942734897673368617357501111468635302210726837698542686547376658774258072388679529170316941076327843837083583634734046463630375355937402045134919001851443653274978404732169219496311117654358047251436270728232948288076952766695208610264157063011417345949361640576731502877961791380024314456220991966708682303586426696167419412651591949916865065534792882643522158299465 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (3887392922514524914106680169110132767276615917500429464596204829889480620098403219852537332544115321809281686683065823301192946128277756603858429142071415227433233716541533829821169421172383365652071434909325569959335455233059711571163556870421892966730717953075572088539379219515513234556375059301498298090641461076465022412553775398234425001524245445381118986569 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (50048641637750707951011831553446571691736521612411306202449396079115592410478076708714064824282976658964938243618483760119168160012942077910307259654777820004098651451495534958775209527066764381761780758953036294504616504746542274515530230143929355014601620437358137713338774234711286252080778005487856500880803147944886205444885848101536513412538083817785673 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (644356405362734372461948133441475599134867707984536289735609430113903597409962599633109776418217573559131799121343818067272750989163258401242093858281439627788260352392723149137863688468449961119111885347039304180071599596294548410957823574309691637910372809341192702702657632218960681146304908067398173037727327038241534113083974553474722308434990696777 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (8295833084484972027050304223499222362824167345315983439423990595453944072667885153664371176120236927573572064230683940630114723671430149172375172524517562242731275672577523644053977857962943196231893771439051358094950485593476307297359400335413983819001251546598816447222777425295600674426387646631054547440050230224000325879464788474461528233094881 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (171404346024009557666617515818878794414573948778556638527270437436859020943866734216715223546978104092383055014481650370445545501608176047983486006048095752796018159375563892132179927293069120450812808188505927105062448607618870286782822408384501527707432155369364106846730094794737435702550330015015556302236884325971447319033118205943680339992476490080091249463525577735013767788157 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (1471175302711568850516851084108266019564786471373567339654382645541888416782485544227488189350633418572404533183187189113890168235687916922921744298053750696155497940968938504910994002233090970426482103720553416999332602571239835686473699516401682567410106892670496659224666212671788453518330896440427281126123484838096195396378291601263404148032764954593212920436746496669070973 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (25254397820289840039542502893399036743322521671985828508166205997232469676964651763326849805844082445740313639612890202736940279445523778005963023815915229891536809614854779196358097007009825396467272306748998037604520022755665313000739947404032861399722531539493165065321849461315554744783227625720709808798628257891041590246286807372243180558069594007349022742510976054909 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (433520470395295258247151424485380803470425977798218644282333095543676721889739054839455602520231061302989310140214155880095617787414418977159147508909265601335910642756698825865109227012046915555067303845731979262564143311568130656540978387973836134647530607563078367335878321200035783069279706278725602308342332141254566102618853520098695295962024559315286444776044157 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (7441872088542284630249715462433676207034747696273742291528738347715690503409128609477580934224579449774898658465310733851631313903092220196432371834102553906737769538710665466879523557153924121230017976297746627640611694809688235866201864667151050173895069238306372074796711683594232225596487675874393976794040000860083938933902124399228218794335001345696361821821 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (127748200982819674820418241809660121657014330418517457285060118108533588875597015699059274797020057156087256354558764168134496154348331254149771349098765597718374304001502041913069413583211885316849341186237848305702113193391973635165305383241541280532166230412776330540952249685526962364850024007259514052965277954738631550598974712180644140695889867758581373 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (2192943208399538180129555084775812330080278346570355275191525475731880238973721831230526412982671339020383335685295859775743691515063837187428496384661533948071702345899328195271146873330583377832888109637268770590949380183178330320996309339365375742978977146230889242623331116942895193832309846106812059738784970941268309157419355623649378620067377002109 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (37644365073386847727138511205639478627629289894951155758227106085422082581126512790362499990693339509228818444606551423310930516134945887100652885432977498589685124324221760657825465579806129466374478054942823799073107475445434226328942351106416944795049900874256841877722644932670892807654035430175796848759302037175618966528865407373420910752773757 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (646208354302371272171490861608038535401697006242053694663539279211960360318747280025369217879816983588796394764620983043123593195322193821980308341976252423897771306119327880089315644004555388921230386617191436936585245151244492757232291703611790465323567566368565281619105870236095206831357905523725061208804538060598139591876748691665009194621 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (11092901589815791033827624806351369552471594104049924785039337529063804435019611737260647762965129081377762694406007313148300768522778276317126991893252916648261196993644002454250309755728812912035975929650535360082622629405559879565588704678349384882729484611691584679691416046091818187974778729070239560841669038490476307706913820459611773 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (190422276131328810318848845018737100460658631477666950065680633396589276794156612821348688078746185206021323008668658451670219969439583621893674603562593180578317837941425232379642407132955647759613863494501602118664490216051791207953957058779254814743988302183605644640973268404272114546611026408844282843989044300080060808290673309309 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (3268815012325209222544936421355415301497595590640741791002819742828636492584222886702054855779519198412589687129596520680241798898482043924306077538808752669400284537130303757834112220632639119122355884338846713700413046392553074526752360615725824858614663569691755496248797852121636717820647136068181381039834947183365330029983357 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (56112928602079168325282552235168806757339643795868313369144700092575082818587183168529533231564170710808019577295185197362350695014164617218214610050150115395432455024295624484769333705830387056449204807083864221662597675854575285089272937601972963709918873267230316155532522904844901490390433389182928354157643654527977207421 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (963242258870530197598451697468114804349722815881682352220800359935308988186632904119458568052721884164917279748968695282349123960630407149443733567773870232561183357981128662295090240483036868945643787438080828318702935311484347685409210909262135863043537451274114910229668324922287600343380040758815653372899032148162173 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (16535149249756017174643537370542068652780600554641532910662612584974693302961758335055866738108262522618913437601574303898601644819302116336227286883931660153686181585681710061882900354953326323237531030056095214107117298376984812806346274668451684699431773360785844596305099823968093336533979565459116043188032976509 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207, (283844689481274086031790828822573279199955104352208088822462170974504438867326201741506033803478884263879496525469341245710235885576903803550188865443287938220453258525046652234731776489850585315169377504534916673393981549982511989659474346142130787169296785167259677810665333578165005370173267702643850831672957 : ℚ) / 4262190814689128742745370136306032131351767335655317506686221748703643378928629582961556794913874126507186220249588702669720724938865935167586029121034109872746888853729979390087546169352916348664518549093179265622696873586155494002794820060769706062530939928118650441599063226861342317217630338975228770898207]

/-- **THEOREM 5 (MANDATORY BRUTAL DOUBLE FALSIFICATION — `3x - 1` + `4` EXACT `r = 5, d_j = 3`-ON-`E`
ODD/ODD `ℤ_{(2)}` RATIONAL `m`-CIRCUITS `w22W1..w22W4`)**:
Proves that our Wave 22 `63.72 BILLION` & `E = 1 / 2 / 3` theorems CANNOT hold without BOTH `+1` AND integrality:
1. **`3x - 1` genuine integer cycles**: `{5, 7}` (`K = 2, S = 3`) & `{17, 25, 37, 55, 41, 61, 91}` (`K = 7, S = 11`);
2. **`4` explicit `r = 5`, `7^K * 2^S ≤ 22^K`, `d_j = 3`-on-`E` odd/odd `ℤ_{(2)}` rational circuits**:
   - `w22W1`: **`E = 1` (`m = 37, g = 92, r = 5, K = 460, S = 736, d_0 = 3`)** vs Theorem 4's `E ≤ 1` ladder;
   - `w22W2`: **`KJ2A_1B` (`m = 11, g = 186, r = 5, K = 930, S = 1,488, d_j = 3` on `E`)** vs **`r ≥ 9,119,863` (`1.696B`!)**;
   - `w22W3`: **`Gen(6)` (`m = 6, g = 40, r = 5, K = 200, S = 320, d_j = 3` on `E`)** vs Theorems 2–3 unrestricted kills;
   - `w22W4`: **`KN2A E = 3` (`m = 25, g = 130, r = 5, K = 650, S = 1,040, d_j = 3` on `E`)** vs **`r ≥ 5,620,755` (`730.7M`!)**! -/
theorem wave22_mandatory_double_falsification :
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2) ∧
     (3 * 17 - 1 = 2 * 25 ∧ 3 * 25 - 1 = 2 * 37 ∧ 3 * 37 - 1 = 2 * 55 ∧ 3 * 55 - 1 = 4 * 41 ∧
      3 * 41 - 1 = 2 * 61 ∧ 3 * 61 - 1 = 2 * 91 ∧ 3 * 91 - 1 = 16 * 17 ∧ 2 ^ 11 < 3 ^ 7)) ∧
    -- w22W1: E = 1 (m=37, g=92, r=5, d_j >= 3 on E)
    (IsValidRationalMCircuitW22 w22W1_a w22W1_d w22W1_w ∧
      ∑ j : Fin 37, w22W1_a j = 460 ∧ ∑ j : Fin 37, (w22W1_a j + w22W1_d j) = 736 ∧
      3 ^ 460 < 2 ^ 736 ∧ 7 ^ 460 * 2 ^ 736 ≤ 22 ^ 460 ∧
      (∀ j : Fin 37, 2 ^ (w22W1_a j + w22W1_d j) ≤ 3 ^ w22W1_a j ↔ j = 0) ∧
      (∀ j : Fin 37, 2 ^ (w22W1_a j + w22W1_d j) ≤ 3 ^ w22W1_a j → 3 ≤ w22W1_d j)) ∧
    -- w22W2: KJ2A_1B (m=11, g=186, r=5, exact sigKJ2AW22, d_j >= 3 on E)
    (IsValidRationalMCircuitW22 w22W2_a w22W2_d w22W2_w ∧
      ∑ j : Fin 11, w22W2_a j = 930 ∧ ∑ j : Fin 11, (w22W2_a j + w22W2_d j) = 1488 ∧
      3 ^ 930 < 2 ^ 1488 ∧ 7 ^ 930 * 2 ^ 1488 ≤ 22 ^ 930 ∧
      (∀ j : Fin 11, 2 ^ (w22W2_a j + w22W2_d j) ≤ 3 ^ w22W2_a j ↔ sigKJ2AW22 j = true) ∧
      (∀ j : Fin 11, 2 ^ (w22W2_a j + w22W2_d j) ≤ 3 ^ w22W2_a j → 3 ≤ w22W2_d j)) ∧
    -- w22W3: Gen(6) (m=6, g=40, r=5, d_j >= 3 on E)
    (IsValidRationalMCircuitW22 w22W3_a w22W3_d w22W3_w ∧
      ∑ j : Fin 6, w22W3_a j = 200 ∧ ∑ j : Fin 6, (w22W3_a j + w22W3_d j) = 320 ∧
      3 ^ 200 < 2 ^ 320 ∧ 7 ^ 200 * 2 ^ 320 ≤ 22 ^ 200 ∧
      (∀ j : Fin 6, 2 ^ (w22W3_a j + w22W3_d j) ≤ 3 ^ w22W3_a j → 3 ≤ w22W3_d j)) ∧
    -- w22W4: KN2A E = 3 (m=25, g=130, r=5, exact sigKN2AW22, d_j >= 3 on E)
    (IsValidRationalMCircuitW22 w22W4_a w22W4_d w22W4_w ∧
      ∑ j : Fin 25, w22W4_a j = 650 ∧ ∑ j : Fin 25, (w22W4_a j + w22W4_d j) = 1040 ∧
      3 ^ 650 < 2 ^ 1040 ∧ 7 ^ 650 * 2 ^ 1040 ≤ 22 ^ 650 ∧
      (∀ j : Fin 25, 2 ^ (w22W4_a j + w22W4_d j) ≤ 3 ^ w22W4_a j ↔ sigKN2AW22 j = true) ∧
      (∀ j : Fin 25, 2 ^ (w22W4_a j + w22W4_d j) ≤ 3 ^ w22W4_a j → 3 ≤ w22W4_d j)) := by
  have h3lt_58 : ∀ g : ℕ, 1 ≤ g → 3 ^ (5 * g) < 2 ^ (8 * g) := fun g hg => by
    rw [pow_mul, pow_mul]; exact Nat.pow_lt_pow_left (by decide : 3 ^ 5 < 2 ^ 8) (by omega)
  have h722_58 : ∀ g : ℕ, 7 ^ (5 * g) * 2 ^ (8 * g) ≤ 22 ^ (5 * g) := fun g => by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left (by decide : 7 ^ 5 * 2 ^ 8 ≤ 22 ^ 5) g
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w22W1_w],
      fun j => by fin_cases j <;> norm_num [w22W1_a, w22W1_d, w22W1_w]⟩,
      by decide, by decide,
      by rw [show (460 : ℕ) = 5 * 92 by rfl, show (736 : ℕ) = 8 * 92 by rfl]; exact h3lt_58 92 (by decide),
      by rw [show (460 : ℕ) = 5 * 92 by rfl, show (736 : ℕ) = 8 * 92 by rfl]; exact h722_58 92,
      fun j => by fin_cases j <;> norm_num [w22W1_a, w22W1_d],
      fun j _ => by fin_cases j <;> decide⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w22W2_w],
      fun j => by fin_cases j <;> norm_num [w22W2_a, w22W2_d, w22W2_w]⟩,
      by decide, by decide,
      by rw [show (930 : ℕ) = 5 * 186 by rfl, show (1488 : ℕ) = 8 * 186 by rfl]; exact h3lt_58 186 (by decide),
      by rw [show (930 : ℕ) = 5 * 186 by rfl, show (1488 : ℕ) = 8 * 186 by rfl]; exact h722_58 186,
      fun j => by fin_cases j <;> norm_num [w22W2_a, w22W2_d, sigKJ2AW22],
      fun j _ => by fin_cases j <;> decide⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w22W3_w],
      fun j => by fin_cases j <;> norm_num [w22W3_a, w22W3_d, w22W3_w]⟩,
      by decide, by decide,
      by rw [show (200 : ℕ) = 5 * 40 by rfl, show (320 : ℕ) = 8 * 40 by rfl]; exact h3lt_58 40 (by decide),
      by rw [show (200 : ℕ) = 5 * 40 by rfl, show (320 : ℕ) = 8 * 40 by rfl]; exact h722_58 40,
      fun j _ => by fin_cases j <;> decide⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w22W4_w],
      fun j => by fin_cases j <;> norm_num [w22W4_a, w22W4_d, w22W4_w]⟩,
      by decide, by decide,
      by rw [show (650 : ℕ) = 5 * 130 by rfl, show (1040 : ℕ) = 8 * 130 by rfl]; exact h3lt_58 130 (by decide),
      by rw [show (650 : ℕ) = 5 * 130 by rfl, show (1040 : ℕ) = 8 * 130 by rfl]; exact h722_58 130,
      fun j => by fin_cases j <;> norm_num [w22W4_a, w22W4_d, sigKN2AW22],
      fun j _ => by fin_cases j <;> decide⟩

/-- **CAPSTONE THEOREM 6 (`PHASE 25 PILLAR 2 WAVE 22 — 787 BOOTSTRAP, 63.72 BILLION UNRESTRICTED, & LOW-E MASTER`)**:
Unifies the Tripled Zero-Exception `1 ≤ m ≤ 787` Upgrade (Theorem 1), Universal ALL-`m ∈ [6, 787]`
Self-Bootstrapped `Ω(m (log_2 3)^{2m})` Super-Growth (Theorem 2), Completely Unrestricted `49.51B` / `63.72B`
& `KJ2A_1B δ = 3` (`1.696B`) Kills (Theorem 3), Exact-Polynomial Low-`E` (`E ≤ 1: 178.18M`, `E ≤ 2: 64.90M`,
`E = 3: 438.33M / 584.51M / 730.70M`) Super-Resonances (Theorem 4), and Mandatory Double Falsification (Theorem 5)! -/
theorem phase25_pillar2_wave22_seven_eighty_seven_sixty_three_billion_and_low_e_master :
    -- (1) Tripled Zero-Exception Upgrade (1 <= m <= 787):
    (∀ {m : ℕ}, 1 ≤ m → m ≤ 787 → ∀ c : W22GeneralMCircuitPos m, IsNontrivialMCircuitW22 c →
      ∀ {g : ℕ}, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j →
        (g : ℝ) < (Real.log 3 / Real.log 2) * geomSumW22 (Real.log 3 / Real.log 2) m) ∧
    -- (2) Completely Unrestricted Gen(20) 49.51B (delta=1) & 63.72B (delta=3) + KJ2A_1B 1.696B (delta=3):
    ((∀ c : W22GeneralMCircuitPos 20, IsNontrivialMCircuitW22 c →
        27116 ∣ ∑ j : Fin 20, (c.a j + c.d j) → 27116 ∣ ∑ j : Fin 20, c.a j → 1825750 ≤ (∑ j : Fin 20, c.a j) / 27116) ∧
     (∀ c : W22GeneralMCircuitPos 20, IsNontrivialMCircuitW22 c →
        (∀ j : Fin 20, j ∈ expandingSetW22 c → 3 ≤ c.d j) →
        27116 ∣ ∑ j : Fin 20, (c.a j + c.d j) → 27116 ∣ ∑ j : Fin 20, c.a j → 2349918 ≤ (∑ j : Fin 20, c.a j) / 27116) ∧
     (∀ c : W22GeneralMCircuitPos 11, IsNontrivialMCircuitW22 c → HasExpandingMaskW22 sigKJ2AW22 c →
        (∀ j : Fin 11, j ∈ expandingSetW22 c → 3 ≤ c.d j) →
        186 ∣ ∑ j : Fin 11, (c.a j + c.d j) → 186 ∣ ∑ j : Fin 11, c.a j → 9119863 ≤ (∑ j : Fin 11, c.a j) / 186)) ∧
    -- (3) Low-E Super-Resonances: E<=1 (178.18M!), E<=2 (64.90M!), E=3 (438.33M & 730.70M!):
    ((∀ c : W22GeneralMCircuitPos 242, IsNontrivialMCircuitW22 c → expandingCountW22 c ≤ 1 →
        607 ∣ ∑ j : Fin 242, (c.a j + c.d j) → 607 ∣ ∑ j : Fin 242, c.a j → 293542 ≤ (∑ j : Fin 242, c.a j) / 607) ∧
     (∀ c : W22GeneralMCircuitPos 46, IsNontrivialMCircuitW22 c → expandingCountW22 c ≤ 2 →
        (∀ i ∈ expandingSetW22 c, ∀ j ∈ expandingSetW22 c, i ≠ j → 8 ≤ (j.1 + 46 - i.1) % 46) →
        169 ∣ ∑ j : Fin 46, (c.a j + c.d j) → 169 ∣ ∑ j : Fin 46, c.a j → 384033 ≤ (∑ j : Fin 46, c.a j) / 169) ∧
     (∀ c : W22GeneralMCircuitPos 25, IsNontrivialMCircuitW22 c → HasExpandingMaskW22 sigKN2AW22 c →
        130 ∣ ∑ j : Fin 25, (c.a j + c.d j) → 130 ∣ ∑ j : Fin 25, c.a j → 3371733 ≤ (∑ j : Fin 25, c.a j) / 130) ∧
     (∀ c : W22GeneralMCircuitPos 25, IsNontrivialMCircuitW22 c → HasExpandingMaskW22 sigKN2AW22 c →
        (∀ j : Fin 25, j ∈ expandingSetW22 c → 3 ≤ c.d j) →
        130 ∣ ∑ j : Fin 25, (c.a j + c.d j) → 130 ∣ ∑ j : Fin 25, c.a j → 5620755 ≤ (∑ j : Fin 25, c.a j) / 130)) ∧
    -- (4) Mandatory Double Falsification (3x - 1 + w22W1..w22W4):
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2) ∧
      IsValidRationalMCircuitW22 w22W1_a w22W1_d w22W1_w ∧
      IsValidRationalMCircuitW22 w22W2_a w22W2_d w22W2_w ∧
      IsValidRationalMCircuitW22 w22W4_a w22W4_d w22W4_w) := by
  have h63 := universal_unrestricted_general_m_fourteen_to_twenty_sixty_three_billion_kills
  have hlow := universal_low_expanding_exact_polynomial_bonus_and_seven_thirty_million_kills
  have hfal := wave22_mandatory_double_falsification
  exact ⟨fun {_m} hm1 hm787 c hnt {_g} hgS hgK =>
      universal_tripled_zero_exception_upgrade_seven_eighty_seven hm1 hm787 c hnt hgS hgK,
    ⟨h63.2.2.2.2.2.2.1, h63.2.2.2.2.2.2.2.1, h63.2.2.2.2.2.2.2.2⟩,
    ⟨hlow.2.2.1.2.2.2.2.2, hlow.2.2.2.1, hlow.2.2.2.2.1, hlow.2.2.2.2.2.2⟩,
    ⟨hfal.1.1, hfal.2.1.1, hfal.2.2.1.1, hfal.2.2.2.2.1⟩⟩

end MandatoryDoubleFalsificationAndCapstone

end UniversalSevenEightySevenBootstrapSixtyThreeBillionAndLowEExactBonusZeroPNT
end
