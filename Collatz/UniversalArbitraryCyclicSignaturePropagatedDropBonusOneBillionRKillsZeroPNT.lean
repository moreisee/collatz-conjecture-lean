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
# Phase 25 Pillar 2 Wave 21 (`[KI2A]` + `[KJ2A]`++):
# Universal Arbitrary-Topology Cyclic Expanding-Signature Propagated `-d_j`-Bonus Theorem,
# BREAKING ONE BILLION ODD STEPS (`K ≤ 1,093,864,698` Unconditional, `1.395B` at `δ = 2`!),
# & Unique-Orientation-Locked Five-Parts-Per-Million ALL-`r` Razor Cones (ZERO Baker/Sieves/Floors!)

100% standalone pure-Mathlib module on `HEAD` — ZERO Baker, ZERO PNT, ZERO `MeasureTheory`,
ZERO `2^{71}`, ZERO numerical `2^X - 3^Y` prime sieves or floors!

## Main Results
- **§0 (`CoreStructuresAndUltraSharpLogBounds`)**:
  Reused pure-`ℕ` `y_j ≥ 7 ⇒ 7^K 2^S ≤ 22^K ⇒ 5 ≤ K / g` (`3^5 = 243`) + Bernoulli,
  **7-step 15-digit binary-squaring proof of `3 ^ 15601 < 2 ^ 24727`** (`Real.log 3 / Real.log 2 < 24727 / 15601`,
  error `+1.68 × 10^{-9}`, ZERO big-exponent warnings!), Raney `(- | +)` boundary rotation,
  and 12-line exact propagated `-d_j`-bonus induction.
- **§1 (`UniversalCyclicSignaturePropagatedBonus` — `[KI2A]` + `[KJ2A]`++!)**:
  * **Theorem 1 (`universal_cyclic_mask_propagated_drop_bonus_theorem`)**:
    For **EVERY `m ≥ 1`**, **EVERY** cyclic boolean expanding mask `σ : Fin m → Bool`, **EVERY**
    nontrivial `m`-circuit `c` whose expanding set `E(c)` is contained in some cyclic shift of `σ`
    (`HasExpandingMaskW21 σ c`), and **EVERY** `δ ≥ 0` with `∀ j ∈ E(c), δ ≤ c.d j` (`δ = 1`
    unconditionally via `c.hd_pos`!):
    1. On the Raney-boundary rotation `c'`, `∃ r_opt : Fin m` with pointwise `e(c', k) ≤ sigPrefixCount σ r_opt k.1`
       and `W_E(c') ≤ sigWeightW21 x hm σ r_opt`;
    2. For ANY envelope `W*` dominating all cyclic shifts (`∀ r, sigWeightW21 x hm σ r ≤ W*`) with
       `δ * W* ≤ (x - 1) * K`: **`(K : ℝ) < W* * L - δ * ((W* - m) / (x - 1))`**;
    3. **Exact-Signature `(- | +)` Boundary Sharpening**: if `HasExactExpandingSignatureW21 σ c` and
       `E(c) ≠ ∅`, then `σ ⟨r_opt.1, _⟩ = true ∧ σ ⟨(m - 1 + r_opt.1) % m, _⟩ = false`!
  * **Theorem 2 (`universal_eight_non_periodic_signature_all_r_ceilings_and_orientation_lock`)**:
    Unconditional ALL-`r` (`∀ K ≥ 1`) sharp `9×`-upgraded ceilings `g ≤ 186 / 71 / 288 / 571 / 627 / 347 / 196 / 149`
    AND **Unique Cyclic Orientation Locking** (`r_opt = 0` FORCED for ALL `r ≥ 1`!) across all 8 flagship
    non-periodic signatures!
- **§2 (`OneBillionOddStepsZeroBakerKills` — `[KI2A]` + `[KJ2A]`++!)**:
  * **Theorem 3 (`universal_non_periodic_signature_one_billion_r_kills`)**:
    **8 UNCONDITIONAL (`δ = 1`) NON-PERIODIC TOTAL `r`-KILLS SHATTERING ONE BILLION ODD STEPS**:
    1. **`KJ2A_1B` (`m = 11, g = 186, σ = +++++-+-+--`)**: **`5,880,994 ≤ K / 186` (`K ≤ 1,093,864,698` — `1.093 BILLION`!!)**;
    2. **`NP13_423M` (`m = 13, g = 288, σ = +++-+++--++--`)**: **`1,465,195 ≤ K / 288` (`K ≤ 421,975,872` — `422M`!!)**;
    3. **`NP14_416M` (`m = 14, g = 571, σ = +-++++++++----`)**: **`726,653 ≤ K / 571` (`K ≤ 414,918,292` — `415M`!!)**;
    4. **`NP13_136M` (`m = 13, g = 627, σ = +++++++++--+-`)**: **`217,058 ≤ K / 627` (`K ≤ 136,094,739` — `136M`!!)**;
    5. **`NP14_133M` (`m = 14, g = 347, σ = +++--++++-+---`)**: **`385,232 ≤ K / 347` (`K ≤ 133,675,157` — `133.6M`!!)**;
    6. **`NP12_58M` (`m = 12, g = 196, σ = ++++-+-+-+--`)**: **`298,188 ≤ K / 196` (`K ≤ 58,444,652` — `58.4M`!!)**;
    7. **`NP10_36M` (`m = 10, g = 149, σ = ++-+++++--`)**: **`247,388 ≤ K / 149` (`K ≤ 36,860,663` — `36.8M`!!)**;
    8. **`KI2A_12M` (`m = 11, g = 71, σ = ++-+--+----`)**: **`172,066 ≤ K / 71` (`K ≤ 12,216,615` — `12.2M` EXACT `[KI2A]`!!)**!
  * **Theorem 4 (`universal_non_periodic_signature_delta_two_billion_super_kills`)**:
    4 Drop-Amplified (`δ = 2`) super-kills pushing **`KJ2A_1B ⇒ K ≤ 1,395,079,422` (`1.395 BILLION`!!)**,
    `NP13_423M ⇒ 532.6M`, `NP14_416M ⇒ 512.6M`, & `KI2A_12M ⇒ 16.17M`!
- **§3 (`UniqueOrientationLockedAllRRazorCones`)**:
  * **Theorem 5 (`universal_non_periodic_signature_all_r_razor_freezing_cones`)**:
    For ALL `r ≥ 1` (`∀ K ≥ 1`), proves unique orientation locking (`r_opt = 0`) + blockwise freezing to
    **`0.0005%` (`5` parts per million!)** on `KJ2A_1B` (`15848 r < 10000 a'_0 < 15850 r`,
    `398245 r < 10000 a'_{10} < 398247 r`, `251264 a'_0 < 10000 a'_{10} < 251284 a'_0` [`0.0080%`-wide!])
    AND `KI2A_12M` (`1583 r < 1000 a'_0 < 1585 r`, `10001 r < 1000 a'_{10} < 10003 r`,
    `6310 a'_0 < 1000 a'_{10} < 6315 a'_0` [`0.079%`-wide!])!
- **§4 (`MandatoryDoubleFalsificationAndCapstone`)**:
  * **Theorem 6 (`wave21_mandatory_double_falsification`)**: `3x - 1` (`{5, 7}` & `{17..91}`) +
    **4 exact-signature `r = 5, d_j ≥ 2`-on-`E` odd/odd `ℤ_{(2)}` witnesses (`w21W1..w21W4`)** explicitly
    separating `KI2A_12M`, `NP10_36M`, **`KJ2A_1B` (`1.093B / 1.395B`!)**, & `NP12_58M`!
  * **Theorem 7 (`phase25_pillar2_wave21_arbitrary_signature_one_billion_r_kills_master`)**.
-/

@[expose] public section
namespace UniversalArbitraryCyclicSignaturePropagatedDropBonusOneBillionRKillsZeroPNT

/-! ### §0. Core Structures, `r ≥ 5` Bernoulli, 15-Digit Binary-Squaring `3^15601 < 2^24727`, & Propagated `-d_j`-Bonus -/

section CoreStructuresAndUltraSharpLogBounds

structure W21GeneralMCircuitPos (m : ℕ) where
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

private lemma w21_eq {m : ℕ} {c1 c2 : W21GeneralMCircuitPos m}
    (ha : c1.a = c2.a) (hd : c1.d = c2.d) (hw : c1.w = c2.w) : c1 = c2 := by
  cases c1; cases c2; simp only at ha hd hw; subst ha; subst hd; subst hw; rfl

/-- A positive `m`-circuit is nontrivial iff at least one valley `2^{a_j} w_j - 1 ≠ 1`. -/
def IsNontrivialMCircuitW21 {m : ℕ} (c : W21GeneralMCircuitPos m) : Prop :=
  ∃ j : Fin m, 2 ^ c.a j * c.w j ≠ 2

/-- Set of expanding blocks `E(c) = {j : Fin m | 2^{a_j + d_j} ≤ 3^{a_j}}`. -/
def expandingSetW21 {m : ℕ} (c : W21GeneralMCircuitPos m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)

/-- Number of expanding blocks `p = |E(c)|`. -/
def expandingCountW21 {m : ℕ} (c : W21GeneralMCircuitPos m) : ℕ :=
  (expandingSetW21 c).card

/-- Number of expanding blocks strictly preceding block `k`. -/
def expandingPrefixCountW21 {m : ℕ} (c : W21GeneralMCircuitPos m) (k : Fin m) : ℕ :=
  ((expandingSetW21 c).filter (fun j : Fin m => j.1 < k.1)).card

/-- Geometric sum `G_k(x) = ∑_{i < k} x ^ i`. -/
def geomSumW21 (x : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, x ^ i


/-- Cumulative geometric drop-bonus sum `E(m) = ∑_{k < m} G_k(x) = (G_m(x) - m) / (x - 1)`. -/
def geomBonusW21 (x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, geomSumW21 x k

/-- Cyclic expanding-mask prefix count for signature `σ : Fin m → Bool` rotated by `r : Fin m`. -/
def sigPrefixCountW21 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigPrefixCountW21 hm σ r k + if σ ⟨(k + r.1) % m, Nat.mod_lt _ hm⟩ then 1 else 0

/-- Cyclic expanding-mask weight `∑_{k < m} x ^ e(rot(σ, r), k)` over `ℝ`. -/
def sigWeightW21 (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℝ :=
  ∑ k ∈ Finset.range m, x ^ (sigPrefixCountW21 hm σ r k)

/-- Cyclic expanding-mask propagated `-d_j`-bonus `∑_{k < m} G_{e(rot(σ, r), k)}(x)` over `ℝ`. -/
def sigBonusW21 (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℝ :=
  ∑ k ∈ Finset.range m, geomSumW21 x (sigPrefixCountW21 hm σ r k)

/-- Pure-`ℕ` numerator of `q ^ m * sigWeightW21 (p / q) hm σ r` (100% kernel-computable for `decide`!). -/
def sigWeightNumAuxW21 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigWeightNumAuxW21 hm σ r p q k +
      p ^ (sigPrefixCountW21 hm σ r k) * q ^ (m - sigPrefixCountW21 hm σ r k)

/-- Pure-`ℕ` scaled weight `q ^ m * sigWeightW21 (p / q) hm σ r` (instant `decide` dominance & orientation checks!). -/
def sigWeightNumW21 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (p q : ℕ) : ℕ :=
  sigWeightNumAuxW21 hm σ r p q m

/-- Cyclic expanding-mask predicate: `E(c)` is contained in some cyclic shift of `σ`. -/
def HasExpandingMaskW21 {m : ℕ} (σ : Fin m → Bool) (c : W21GeneralMCircuitPos m) : Prop :=
  ∃ s : Fin m, ∀ j : Fin m, j ∈ expandingSetW21 c →
    σ ⟨(j.1 + s.1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ = true

/-- Exact cyclic expanding-signature predicate: `E(c)` equals some cyclic shift of `σ` identically. -/
def HasExactExpandingSignatureW21 {m : ℕ} (σ : Fin m → Bool) (c : W21GeneralMCircuitPos m) : Prop :=
  ∃ s : Fin m, ∀ j : Fin m, j ∈ expandingSetW21 c ↔
    σ ⟨(j.1 + s.1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ = true

/-- Cyclic rotation of a `W21GeneralMCircuitPos m` by shift `r : ℕ`. -/
def rotateMCircuitW21 {m : ℕ} (c : W21GeneralMCircuitPos m) (r : ℕ) : W21GeneralMCircuitPos m where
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

private lemma rotateMCircuitW21_rotate {m : ℕ} (c : W21GeneralMCircuitPos m) (r1 r2 : ℕ) :
    rotateMCircuitW21 (rotateMCircuitW21 c r1) r2 = rotateMCircuitW21 c ((r1 + r2) % m) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hidx : ∀ j : Fin m, (⟨((j.1 + r2) % m + r1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
      ⟨(j.1 + (r1 + r2) % m) % m, Nat.mod_lt _ hm0⟩ := by
    intro j; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
  refine w21_eq ?_ ?_ ?_
  · funext j; dsimp only [rotateMCircuitW21]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW21]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW21]; rw [hidx j]

/-- Partial ascent sum `A(c, u) = ∑_{j < u} c.a j`. -/
def partialAscentW21 {m : ℕ} (c : W21GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.a ⟨j, h⟩ else 0

/-- Partial drop sum `D(c, u) = ∑_{j < u} c.d j`. -/
def partialDropW21 {m : ℕ} (c : W21GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.d ⟨j, h⟩ else 0

/-- Partial total-step sum `S(c, u) = A(c, u) + D(c, u)`. -/
def partialStepW21 {m : ℕ} (c : W21GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  partialAscentW21 c u + partialDropW21 c u

private lemma partialAscentW21_zero {m : ℕ} (c : W21GeneralMCircuitPos m) :
    partialAscentW21 c 0 = 0 := by simp [partialAscentW21]

private lemma partialDropW21_zero {m : ℕ} (c : W21GeneralMCircuitPos m) :
    partialDropW21 c 0 = 0 := by simp [partialDropW21]

private lemma partialStepW21_zero {m : ℕ} (c : W21GeneralMCircuitPos m) :
    partialStepW21 c 0 = 0 := by simp [partialStepW21, partialAscentW21_zero, partialDropW21_zero]

private lemma partialAscentW21_succ {m : ℕ} (c : W21GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialAscentW21 c (u + 1) = partialAscentW21 c u + c.a ⟨u, hu⟩ := by
  simp only [partialAscentW21, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialDropW21_succ {m : ℕ} (c : W21GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialDropW21 c (u + 1) = partialDropW21 c u + c.d ⟨u, hu⟩ := by
  simp only [partialDropW21, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialStepW21_succ {m : ℕ} (c : W21GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialStepW21 c (u + 1) = partialStepW21 c u + (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩) := by
  unfold partialStepW21; rw [partialAscentW21_succ c hu, partialDropW21_succ c hu]; omega

private lemma partialAscentW21_full {m : ℕ} (c : W21GeneralMCircuitPos m) :
    partialAscentW21 c m = ∑ j : Fin m, c.a j := by
  unfold partialAscentW21; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialDropW21_full {m : ℕ} (c : W21GeneralMCircuitPos m) :
    partialDropW21 c m = ∑ j : Fin m, c.d j := by
  unfold partialDropW21; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialStepW21_full {m : ℕ} (c : W21GeneralMCircuitPos m) :
    partialStepW21 c m = ∑ j : Fin m, (c.a j + c.d j) := by
  unfold partialStepW21; rw [partialAscentW21_full, partialDropW21_full, Finset.sum_add_distrib]

private lemma partialAscentW21_mono {m : ℕ} (c : W21GeneralMCircuitPos m) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    partialAscentW21 c u₁ ≤ partialAscentW21 c u₂ := by
  unfold partialAscentW21; exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma rotate_bijective_w21 {m : ℕ} (hm0 : 0 < m) (r : ℕ) :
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

private lemma rotateMCircuitW21_sums {m : ℕ} (c : W21GeneralMCircuitPos m) (r : ℕ) :
    (∑ j : Fin m, (rotateMCircuitW21 c r).a j) = (∑ j : Fin m, c.a j) ∧
    (∑ j : Fin m, (rotateMCircuitW21 c r).d j) = (∑ j : Fin m, c.d j) ∧
    (∑ j : Fin m, ((rotateMCircuitW21 c r).a j + (rotateMCircuitW21 c r).d j)) =
      (∑ j : Fin m, (c.a j + c.d j)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hbij := rotate_bijective_w21 hm0 r
  exact ⟨Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)⟩

private lemma rotateMCircuitW21_nontrivial {m : ℕ} (c : W21GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW21 c) (r : ℕ) :
    IsNontrivialMCircuitW21 (rotateMCircuitW21 c r) := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨j, hj⟩ := hnt
  obtain ⟨k, hk⟩ := (rotate_bijective_w21 hm0 r).2 j
  dsimp only at hk
  refine ⟨k, ?_⟩; dsimp only [rotateMCircuitW21]; rw [hk]; exact hj

private lemma rotateMCircuitW21_expandingCount {m : ℕ} (c : W21GeneralMCircuitPos m) (r : ℕ) :
    expandingCountW21 (rotateMCircuitW21 c r) = expandingCountW21 c := by
  have hm0 : 0 < m := by have := c.hm; omega
  unfold expandingCountW21 expandingSetW21
  refine Finset.card_bij (fun j _ => (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m)) ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  · intro i _ k _ hik; exact (rotate_bijective_w21 hm0 r).1 hik
  · intro j hj
    obtain ⟨k, hk⟩ := (rotate_bijective_w21 hm0 r).2 j
    dsimp only at hk; refine ⟨k, ?_, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    dsimp only [rotateMCircuitW21]; rw [hk]; exact hj

private lemma rotateMCircuitW21_partial_rel {m : ℕ} (c : W21GeneralMCircuitPos m) (r : Fin m) :
    ∀ u : ℕ, u ≤ m →
      (r.1 + u ≤ m →
        partialAscentW21 (rotateMCircuitW21 c r.1) u + partialAscentW21 c r.1 =
          partialAscentW21 c (r.1 + u) ∧
        partialDropW21 (rotateMCircuitW21 c r.1) u + partialDropW21 c r.1 =
          partialDropW21 c (r.1 + u)) ∧
      (m ≤ r.1 + u →
        partialAscentW21 (rotateMCircuitW21 c r.1) u + partialAscentW21 c r.1 =
          (∑ j : Fin m, c.a j) + partialAscentW21 c (r.1 + u - m) ∧
        partialDropW21 (rotateMCircuitW21 c r.1) u + partialDropW21 c r.1 =
          (∑ j : Fin m, c.d j) + partialDropW21 c (r.1 + u - m)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  intro u; induction u with
  | zero =>
      intro _; refine ⟨fun _ => ?_, fun h => ?_⟩
      · simp [partialAscentW21_zero, partialDropW21_zero]
      · have := r.2; omega
  | succ u ih =>
      intro hu; have hult : u < m := by omega
      have ih' := ih (by omega)
      refine ⟨fun hle => ?_, fun hge => ?_⟩
      · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
        have hrult : r.1 + u < m := by omega
        have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
          apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
        have ha_eq : (rotateMCircuitW21 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW21]; rw [hidx]
        have hd_eq : (rotateMCircuitW21 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW21]; rw [hidx]
        constructor
        · rw [partialAscentW21_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialAscentW21_succ c hrult, ha_eq]; omega
        · rw [partialDropW21_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialDropW21_succ c hrult, hd_eq]; omega
      · by_cases heq : r.1 + u = m - 1
        · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
          have hrult : r.1 + u < m := by omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
            apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
          have ha_eq : (rotateMCircuitW21 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW21]; rw [hidx]
          have hd_eq : (rotateMCircuitW21 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW21]; rw [hidx]
          have hsub0 : r.1 + (u + 1) - m = 0 := by omega
          have hsum_m : (r.1 + u) + 1 = m := by omega
          have hfullA : partialAscentW21 c m = partialAscentW21 c (r.1 + u) + c.a ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialAscentW21 c) hsum_m.symm]; exact partialAscentW21_succ c hrult
          have hfullD : partialDropW21 c m = partialDropW21 c (r.1 + u) + c.d ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialDropW21 c) hsum_m.symm]; exact partialDropW21_succ c hrult
          constructor
          · rw [partialAscentW21_succ _ hult, hsub0, partialAscentW21_zero, add_zero, ← partialAscentW21_full c,
                hfullA, ha_eq]; omega
          · rw [partialDropW21_succ _ hult, hsub0, partialDropW21_zero, add_zero, ← partialDropW21_full c,
                hfullD, hd_eq]; omega
        · have hge' : m ≤ r.1 + u := by omega
          obtain ⟨ihA, ihD⟩ := ih'.2 hge'
          have hlt2 : r.1 + u - m < m := by have := r.2; omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u - m, hlt2⟩ := by
            apply Fin.ext; dsimp only
            calc (u + r.1) % m = ((r.1 + u - m) + m) % m := by congr 1; omega
              _ = (r.1 + u - m) % m := Nat.add_mod_right _ _
              _ = r.1 + u - m := Nat.mod_eq_of_lt hlt2
          have ha_eq : (rotateMCircuitW21 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW21]; rw [hidx]
          have hd_eq : (rotateMCircuitW21 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW21]; rw [hidx]
          have hsub_s : r.1 + (u + 1) - m = (r.1 + u - m) + 1 := by omega
          constructor
          · rw [partialAscentW21_succ _ hult, hsub_s, partialAscentW21_succ c hlt2, ha_eq]; omega
          · rw [partialDropW21_succ _ hult, hsub_s, partialDropW21_succ c hlt2, hd_eq]; omega

private lemma pure_nat_bernoulli_w21 {a b g : ℕ} (hba : b < a) (hg : 1 ≤ g) :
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

private lemma seven_pow_three_sub_two_le_w21 :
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

private lemma w21_nontrivial_r_ge_five_and_bernoulli {m : ℕ}
    (c : W21GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW21 c) :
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
    have h7ind := seven_pow_three_sub_two_le_w21 (c.a j) (c.ha_pos j)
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
    Fintype.prod_bijective nxt (rotate_bijective_w21 hm0 1) _ _ (fun _ => rfl)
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
  have hbern := pure_nat_bernoulli_w21 h3r_lt hg1
  rw [← pow_mul, ← pow_mul, mul_comm s g, mul_comm r g, hS_eq, hK_eq] at hbern
  exact ⟨hr5, hbern⟩



/-- **7-STEP 15-DIGIT BINARY-SQUARING PROOF OF `84/53 < 1054/665 < log 3 / log 2 < 24727/15601 < 485/306`**
(error `+1.68 × 10^{-9}`, ZERO big-exponent threshold issues!). -/
private lemma log3_div_log2_ultra_sharp_bounds_w21 :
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

private lemma L_le_r_x_of_243_w21 {m K S g : ℕ} (hm : 1 ≤ m)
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

private lemma L_lt_rx_minus_frac_w21 {m K S g p q : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 1 ≤ q)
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

private lemma w21_X0_exact_sum {m : ℕ} (c : W21GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) =
      ∑ j ∈ Finset.range m,
        2 ^ (partialAscentW21 c (j + 1) + partialDropW21 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW21 c (j + 1)) := by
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
      2 ^ (partialAscentW21 c k + partialDropW21 c k) * X k =
        3 ^ partialAscentW21 c k * X 0 +
          ∑ j ∈ Finset.range k,
            2 ^ (partialAscentW21 c (j + 1) + partialDropW21 c j) *
              (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
              3 ^ (partialAscentW21 c k - partialAscentW21 c (j + 1)) := by
    intro k; induction k with
    | zero => intro _; simp [partialAscentW21_zero, partialDropW21_zero]
    | succ k ih =>
        intro hk; have hlt : k < m := by omega
        have ih' := ih (by omega); have hst := hstepX k hlt
        rw [partialAscentW21_succ c hlt, partialDropW21_succ c hlt]
        have hpow_l : 2 ^ (partialAscentW21 c k + c.a ⟨k, hlt⟩ + (partialDropW21 c k + c.d ⟨k, hlt⟩)) * X (k + 1) =
            2 ^ (partialAscentW21 c k + partialDropW21 c k) * (2 ^ (c.a ⟨k, hlt⟩ + c.d ⟨k, hlt⟩) * X (k + 1)) := by
          conv_rhs => rw [← mul_assoc, ← pow_add]
          congr 1; exact congrArg (fun e => (2 : ℕ) ^ e) (by omega)
        rw [hpow_l, hst, mul_add]
        have h1 : 2 ^ (partialAscentW21 c k + partialDropW21 c k) * (3 ^ c.a ⟨k, hlt⟩ * X k) =
            3 ^ c.a ⟨k, hlt⟩ * (2 ^ (partialAscentW21 c k + partialDropW21 c k) * X k) := by ring
        rw [h1, ih', mul_add, ← mul_assoc, ← pow_add, add_comm (c.a ⟨k, hlt⟩), Finset.mul_sum]
        rw [Finset.sum_range_succ, add_assoc]
        congr 1
        rw [partialAscentW21_succ c hlt, Nat.sub_self, pow_zero, mul_one]; simp only [hlt, ↓reduceDIte]
        congr 1
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt : j < k := Finset.mem_range.mp hj
          have hle : partialAscentW21 c (j + 1) ≤ partialAscentW21 c k := partialAscentW21_mono c (by omega)
          have hsub : partialAscentW21 c k + c.a ⟨k, hlt⟩ - partialAscentW21 c (j + 1) =
              (partialAscentW21 c k - partialAscentW21 c (j + 1)) + c.a ⟨k, hlt⟩ := by omega
          rw [hsub, pow_add]; ring
        · rw [← mul_assoc, ← pow_add,
              show partialAscentW21 c k + partialDropW21 c k + c.a ⟨k, hlt⟩ =
                partialAscentW21 c k + c.a ⟨k, hlt⟩ + partialDropW21 c k by omega]
  have hm_eq := hrec m (le_refl m)
  have hAm : partialAscentW21 c m = K := partialAscentW21_full c
  have hDm : partialDropW21 c m = ∑ j : Fin m, c.d j := partialDropW21_full c
  have hADm : partialAscentW21 c m + partialDropW21 c m = S := by rw [hAm, hDm, ← Finset.sum_add_distrib]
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
      Fintype.prod_bijective nxt (rotate_bijective_w21 hm0 1) _ _ (fun _ => rfl)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  have hle : 3 ^ K * X 0 ≤ 2 ^ S * X 0 := Nat.mul_le_mul_right _ (le_of_lt h3lt)
  have hX0_val : X 0 = 2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩ := by dsimp only [X]; simp [Nat.zero_mod]
  rw [← hX0_val, Nat.sub_mul]; omega

private lemma w21_X0_strict_lt_sum {m : ℕ} (c : W21GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW21 c (j + 1) * 3 ^ (K - partialAscentW21 c (j + 1)) := by
  intro hm0 K S
  have hX0 := w21_X0_exact_sum c
  have hw0 : 1 ≤ c.w ⟨0, hm0⟩ := by have := c.hw_odd ⟨0, hm0⟩; omega
  have hle1 : (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ ≤ (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) := by
    rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hw0
  have hsum_lt : (∑ j ∈ Finset.range m,
        2 ^ (partialAscentW21 c (j + 1) + partialDropW21 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW21 c (j + 1))) <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW21 c (j + 1) * 3 ^ (K - partialAscentW21 c (j + 1)) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hm0⟩ (fun j hj => ?_)
    have hjlt : j < m := Finset.mem_range.mp hj; simp only [hjlt, ↓reduceDIte]
    have hbm : 2 ^ c.d ⟨j, hjlt⟩ - 1 < 2 ^ c.d ⟨j, hjlt⟩ := by
      have := Nat.one_le_pow (c.d ⟨j, hjlt⟩) 2 (by decide); omega
    have h1 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hbm (by positivity : 0 < 2 ^ (partialAscentW21 c (j + 1) + partialDropW21 c j)))
      (by positivity : 0 < 3 ^ (K - partialAscentW21 c (j + 1)))
    have h2 : 2 ^ (partialAscentW21 c (j + 1) + partialDropW21 c j) * 2 ^ c.d ⟨j, hjlt⟩ =
        2 ^ partialStepW21 c (j + 1) := by
      rw [← pow_add]; congr 1; unfold partialStepW21; rw [partialDropW21_succ c hjlt]; omega
    rwa [h2] at h1
  exact lt_of_le_of_lt (le_trans hle1 (le_of_eq hX0)) hsum_lt

private noncomputable def prefixRatioW21 {m : ℕ} (c : W21GeneralMCircuitPos m) (u : ℕ) : ℝ :=
  (3 : ℝ) ^ partialAscentW21 c u / (2 : ℝ) ^ partialStepW21 c u

private lemma prefixRatioW21_pos {m : ℕ} (c : W21GeneralMCircuitPos m) (u : ℕ) :
    0 < prefixRatioW21 c u := by unfold prefixRatioW21; positivity

private lemma prefixRatioW21_zero {m : ℕ} (c : W21GeneralMCircuitPos m) :
    prefixRatioW21 c 0 = 1 := by simp [prefixRatioW21, partialAscentW21_zero, partialStepW21_zero]

private lemma prefixRatioW21_succ {m : ℕ} (c : W21GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    prefixRatioW21 c (u + 1) =
      prefixRatioW21 c u * ((3 : ℝ) ^ c.a ⟨u, hu⟩ / (2 : ℝ) ^ (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩)) := by
  unfold prefixRatioW21; rw [partialAscentW21_succ c hu, partialStepW21_succ c hu, pow_add, pow_add]; ring

private lemma prefixRatioW21_full_lt_one {m : ℕ} (c : W21GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW21 c) : prefixRatioW21 c m < 1 := by
  have h3lt := (w21_nontrivial_r_ge_five_and_bernoulli c hnt).1
  unfold prefixRatioW21; rw [partialAscentW21_full, partialStepW21_full, div_lt_one (by positivity)]
  exact_mod_cast h3lt

private noncomputable def blockRatioW21 {m : ℕ} (c : W21GeneralMCircuitPos m) (j : Fin m) : ℝ :=
  (3 : ℝ) ^ c.a j / (2 : ℝ) ^ (c.a j + c.d j)

private lemma blockRatioW21_pos {m : ℕ} (c : W21GeneralMCircuitPos m) (j : Fin m) :
    0 < blockRatioW21 c j := by unfold blockRatioW21; positivity

private lemma prefixRatioW21_eq_prod {m : ℕ} (c : W21GeneralMCircuitPos m) {u : ℕ} (hu : u ≤ m) :
    prefixRatioW21 c u = ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW21 c j := by
  induction u with
  | zero => simp [prefixRatioW21_zero]
  | succ u ih =>
      have hlt : u < m := by omega
      rw [prefixRatioW21_succ c hlt, ih (by omega)]
      have hset : Finset.univ.filter (fun j : Fin m => j.1 < u + 1) =
          insert ⟨u, hlt⟩ (Finset.univ.filter (fun j : Fin m => j.1 < u)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨u, hlt⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => j.1 < u) := by simp
      rw [hset, Finset.prod_insert hnotmem, mul_comm]; rfl

private lemma prod_le_one_real_w21 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s); have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma one_le_prod_real_w21 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs1 := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma prod_le_prod_subset_one_le_real_w21 {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) (f : α → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0
  have hd1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real_w21 (t \ s) f (fun i hi => by
    have := Finset.mem_sdiff.mp hi; exact h1 i this.1 this.2)
  nlinarith

private lemma exists_min_prefix_suffix_le_one_w21 {m : ℕ} (c : W21GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW21 c) :
    ∃ rstar : Fin m, ∀ s : ℕ, s ≤ m →
      prefixRatioW21 (rotateMCircuitW21 c rstar.1) m ≤ prefixRatioW21 (rotateMCircuitW21 c rstar.1) s := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨rstar, _, hr_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin m => prefixRatioW21 c j.1) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  refine ⟨rstar, ?_⟩
  set c' := rotateMCircuitW21 c rstar.1
  have hrel := rotateMCircuitW21_partial_rel c rstar
  have hPm_eq : prefixRatioW21 c' m = prefixRatioW21 c m := by
    unfold prefixRatioW21
    rw [partialAscentW21_full, partialStepW21_full, partialAscentW21_full, partialStepW21_full,
        (rotateMCircuitW21_sums c rstar.1).1, (rotateMCircuitW21_sums c rstar.1).2.2]
  have hPm_lt : prefixRatioW21 c m < 1 := prefixRatioW21_full_lt_one c hnt
  intro s hs
  by_cases hsm : s = m
  · rw [hsm]
  · by_cases hlt : rstar.1 + s < m
    · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_lt hlt)
      change partialAscentW21 c' s + partialAscentW21 c rstar.1 = partialAscentW21 c (rstar.1 + s) at hA
      change partialDropW21 c' s + partialDropW21 c rstar.1 = partialDropW21 c (rstar.1 + s) at hD
      have hS : partialStepW21 c' s + partialStepW21 c rstar.1 = partialStepW21 c (rstar.1 + s) := by
        unfold partialStepW21; omega
      have hmin := hr_min ⟨rstar.1 + s, hlt⟩ (Finset.mem_univ _)
      have hmul : prefixRatioW21 c' s * prefixRatioW21 c rstar.1 = prefixRatioW21 c (rstar.1 + s) := by
        unfold prefixRatioW21; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have hpos := prefixRatioW21_pos c rstar.1
      have h1le : 1 ≤ prefixRatioW21 c' s := by nlinarith
      linarith
    · by_cases heq : rstar.1 + s = m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_eq heq)
        change partialAscentW21 c' s + partialAscentW21 c rstar.1 = partialAscentW21 c (rstar.1 + s) at hA
        change partialDropW21 c' s + partialDropW21 c rstar.1 = partialDropW21 c (rstar.1 + s) at hD
        rw [heq] at hA hD
        have hS : partialStepW21 c' s + partialStepW21 c rstar.1 = partialStepW21 c m := by
          unfold partialStepW21; omega
        have hmul : prefixRatioW21 c' s * prefixRatioW21 c rstar.1 = prefixRatioW21 c m := by
          unfold prefixRatioW21; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hmin0 := hr_min ⟨0, hm0⟩ (Finset.mem_univ _)
        rw [prefixRatioW21_zero] at hmin0
        have hpos_s := prefixRatioW21_pos c' s
        rw [hPm_eq, ← hmul]; nlinarith
      · have hgt : m < rstar.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 (le_of_lt hgt)
        change partialAscentW21 c' s + partialAscentW21 c rstar.1 =
          (∑ j : Fin m, c.a j) + partialAscentW21 c (rstar.1 + s - m) at hA
        change partialDropW21 c' s + partialDropW21 c rstar.1 =
          (∑ j : Fin m, c.d j) + partialDropW21 c (rstar.1 + s - m) at hD
        have hS : partialStepW21 c' s + partialStepW21 c rstar.1 =
            (∑ j : Fin m, (c.a j + c.d j)) + partialStepW21 c (rstar.1 + s - m) := by
          unfold partialStepW21; rw [Finset.sum_add_distrib]; omega
        have hlt2 : rstar.1 + s - m < m := by have := rstar.2; omega
        have hmin := hr_min ⟨rstar.1 + s - m, hlt2⟩ (Finset.mem_univ _)
        have hmul : prefixRatioW21 c' s * prefixRatioW21 c rstar.1 =
            prefixRatioW21 c m * prefixRatioW21 c (rstar.1 + s - m) := by
          unfold prefixRatioW21
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW21_full, partialStepW21_full, hA, hS]
        have hpos2 := prefixRatioW21_pos c (rstar.1 + s - m)
        have hpos_s := prefixRatioW21_pos c' s
        rw [hPm_eq]; nlinarith

private lemma exists_raney_boundary_suffix_le_one_w21 {m : ℕ} (c : W21GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW21 c) :
    have hm0 : 0 < m := by have := c.hm; omega
    ∃ r0 : Fin m,
      (∀ s : ℕ, s ≤ m →
        prefixRatioW21 (rotateMCircuitW21 c r0.1) m ≤ prefixRatioW21 (rotateMCircuitW21 c r0.1) s) ∧
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW21 (rotateMCircuitW21 c r0.1) ∧
      ((expandingSetW21 c).Nonempty → ⟨0, hm0⟩ ∈ expandingSetW21 (rotateMCircuitW21 c r0.1)) := by
  intro hm0
  have hlast_of_suf : ∀ (c' : W21GeneralMCircuitPos m),
      (∀ s : ℕ, s ≤ m → prefixRatioW21 c' m ≤ prefixRatioW21 c' s) →
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW21 c' := by
    intro c' hsuf hmem
    have hle := hsuf (m - 1) (by omega)
    have hsucc := prefixRatioW21_succ c' (by omega : m - 1 < m)
    have hmeq : m - 1 + 1 = m := by omega
    rw [hmeq] at hsucc
    have hpos := prefixRatioW21_pos c' (m - 1)
    have hRle1 : (3 : ℝ) ^ c'.a ⟨m - 1, by omega⟩ / (2 : ℝ) ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) ≤ 1 := by
      nlinarith
    rw [div_le_one (by positivity)] at hRle1
    have h3le2 : 3 ^ c'.a ⟨m - 1, by omega⟩ ≤ 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by
      exact_mod_cast hRle1
    simp only [expandingSetW21, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have heq : 3 ^ c'.a ⟨m - 1, by omega⟩ = 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by omega
    have hodd : 3 ^ c'.a ⟨m - 1, by omega⟩ % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have heven : 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) % 2 = 0 := by
      have := dvd_pow_self 2 (by have := c'.ha_pos ⟨m - 1, by omega⟩; omega : c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩ ≠ 0)
      omega
    omega
  obtain ⟨rstar, hsuf1⟩ := exists_min_prefix_suffix_le_one_w21 c hnt
  by_cases hne : (expandingSetW21 c).Nonempty
  · set c1 := rotateMCircuitW21 c rstar.1
    have hcard_eq : (expandingSetW21 c1).card = (expandingSetW21 c).card :=
      rotateMCircuitW21_expandingCount c rstar.1
    have hne1 : (expandingSetW21 c1).Nonempty := Finset.card_pos.mp (by rw [hcard_eq]; exact Finset.card_pos.mpr hne)
    obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image (expandingSetW21 c1) (fun j : Fin m => j.1) hne1
    have hlt_contr : ∀ i : Fin m, i.1 < j0.1 → blockRatioW21 c1 i ≤ 1 := by
      intro i hi; have hnot : i ∉ expandingSetW21 c1 := by intro hmem; have := hj0_min i hmem; omega
      simp only [expandingSetW21, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      unfold blockRatioW21; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot)
    have hpre_le : ∀ u : ℕ, u ≤ j0.1 → prefixRatioW21 c1 j0.1 ≤ prefixRatioW21 c1 u := by
      intro u hu; have hj0m : j0.1 ≤ m := le_of_lt j0.2
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < u))
          (Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : Finset.univ.filter (fun j : Fin m => j.1 < j0.1) =
          Finset.univ.filter (fun j : Fin m => j.1 < u) ∪
            Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      rw [prefixRatioW21_eq_prod c1 hj0m, prefixRatioW21_eq_prod c1 (le_trans hu hj0m),
          hunion, Finset.prod_union hdisj]
      have hpos : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW21 c1 j :=
        Finset.prod_nonneg (fun j _ => le_of_lt (blockRatioW21_pos c1 j))
      have hle1 : (∏ j ∈ Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1), blockRatioW21 c1 j) ≤ 1 :=
        prod_le_one_real_w21 _ _ (fun j _ => le_of_lt (blockRatioW21_pos c1 j))
          (fun j hj => hlt_contr j (Finset.mem_filter.mp hj).2.2)
      nlinarith
    set r0 : Fin m := ⟨(rstar.1 + j0.1) % m, Nat.mod_lt _ hm0⟩
    set c2 := rotateMCircuitW21 c1 j0.1
    have hc2_eq : c2 = rotateMCircuitW21 c r0.1 := rotateMCircuitW21_rotate c rstar.1 j0.1
    have hsuf2 : ∀ s : ℕ, s ≤ m → prefixRatioW21 c2 m ≤ prefixRatioW21 c2 s := by
      have hrel := rotateMCircuitW21_partial_rel c1 j0
      have hPm_eq : prefixRatioW21 c2 m = prefixRatioW21 c1 m := by
        unfold prefixRatioW21
        rw [partialAscentW21_full, partialStepW21_full, partialAscentW21_full, partialStepW21_full,
            (rotateMCircuitW21_sums c1 j0.1).1, (rotateMCircuitW21_sums c1 j0.1).2.2]
      have hP0_le1 : prefixRatioW21 c1 j0.1 ≤ 1 := by
        have := hpre_le 0 (Nat.zero_le _); rwa [prefixRatioW21_zero] at this
      have hPj0_pos := prefixRatioW21_pos c1 j0.1
      have hPm_pos := prefixRatioW21_pos c1 m
      intro s hs
      by_cases hle : j0.1 + s ≤ m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 hle
        change partialAscentW21 c2 s + partialAscentW21 c1 j0.1 = partialAscentW21 c1 (j0.1 + s) at hA
        change partialDropW21 c2 s + partialDropW21 c1 j0.1 = partialDropW21 c1 (j0.1 + s) at hD
        have hS : partialStepW21 c2 s + partialStepW21 c1 j0.1 = partialStepW21 c1 (j0.1 + s) := by
          unfold partialStepW21; omega
        have hmul : prefixRatioW21 c2 s * prefixRatioW21 c1 j0.1 = prefixRatioW21 c1 (j0.1 + s) := by
          unfold prefixRatioW21; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hsuf_js := hsuf1 (j0.1 + s) hle
        rw [hPm_eq]; nlinarith
      · have hgt : m ≤ j0.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 hgt
        change partialAscentW21 c2 s + partialAscentW21 c1 j0.1 =
          (∑ j : Fin m, c1.a j) + partialAscentW21 c1 (j0.1 + s - m) at hA
        change partialDropW21 c2 s + partialDropW21 c1 j0.1 =
          (∑ j : Fin m, c1.d j) + partialDropW21 c1 (j0.1 + s - m) at hD
        have hS : partialStepW21 c2 s + partialStepW21 c1 j0.1 =
            (∑ j : Fin m, (c1.a j + c1.d j)) + partialStepW21 c1 (j0.1 + s - m) := by
          unfold partialStepW21; rw [Finset.sum_add_distrib]; omega
        have hmul : prefixRatioW21 c2 s * prefixRatioW21 c1 j0.1 =
            prefixRatioW21 c1 m * prefixRatioW21 c1 (j0.1 + s - m) := by
          unfold prefixRatioW21
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW21_full, partialStepW21_full, hA, hS]
        have hpu := hpre_le (j0.1 + s - m) (by omega)
        rw [hPm_eq]; nlinarith
    refine ⟨r0, by rw [← hc2_eq]; exact hsuf2, by rw [← hc2_eq]; exact hlast_of_suf c2 hsuf2, ?_⟩
    intro _; rw [← hc2_eq]
    simp only [expandingSetW21, Finset.mem_filter, Finset.mem_univ, true_and] at hj0_mem ⊢
    dsimp only [c2, rotateMCircuitW21]
    have hidx : (⟨(0 + j0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j0 :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt j0.2)
    rw [hidx]; exact hj0_mem
  · exact ⟨rstar, hsuf1, hlast_of_suf _ hsuf1, fun h => absurd h hne⟩

private lemma interval_prod_le_expanding_prefix_w21 {m : ℕ} (c : W21GeneralMCircuitPos m)
    {s k : ℕ} (hsk : s ≤ k) (hkm : k ≤ m) :
    prefixRatioW21 c k / prefixRatioW21 c s ≤
      ∏ j ∈ (expandingSetW21 c).filter (fun j : Fin m => j.1 < k), blockRatioW21 c j := by
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < s))
      (Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Finset.univ.filter (fun j : Fin m => j.1 < k) =
      Finset.univ.filter (fun j : Fin m => j.1 < s) ∪
        Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdiv : prefixRatioW21 c k / prefixRatioW21 c s =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k), blockRatioW21 c j := by
    rw [prefixRatioW21_eq_prod c hkm, prefixRatioW21_eq_prod c (le_trans hsk hkm),
        hunion, Finset.prod_union hdisj, mul_div_cancel_left₀ _
          (ne_of_gt (Finset.prod_pos (fun j _ => blockRatioW21_pos c j)))]
  rw [hdiv]
  set I := Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)
  set I_E := I.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)
  set I_C := I.filter (fun j => ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j))
  have hsplit : (∏ j ∈ I, blockRatioW21 c j) = (∏ j ∈ I_E, blockRatioW21 c j) * (∏ j ∈ I_C, blockRatioW21 c j) :=
    (Finset.prod_filter_mul_prod_filter_not I (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) (blockRatioW21 c)).symm
  rw [hsplit]
  have hC_le1 : (∏ j ∈ I_C, blockRatioW21 c j) ≤ 1 :=
    prod_le_one_real_w21 I_C (blockRatioW21 c) (fun j _ => le_of_lt (blockRatioW21_pos c j)) (fun j hj => by
      have hnot : ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) := (Finset.mem_filter.mp hj).2
      unfold blockRatioW21; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot))
  have hsub : I_E ⊆ (expandingSetW21 c).filter (fun j : Fin m => j.1 < k) := by
    intro j hj; simp only [I_E, I, expandingSetW21, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.2, hj.1.2⟩
  have hE_le : (∏ j ∈ I_E, blockRatioW21 c j) ≤
      ∏ j ∈ (expandingSetW21 c).filter (fun j : Fin m => j.1 < k), blockRatioW21 c j :=
    prod_le_prod_subset_one_le_real_w21 hsub (blockRatioW21 c) (fun j _ => le_of_lt (blockRatioW21_pos c j))
      (fun j hj _ => by
        have hexp : 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j := by
          simp only [expandingSetW21, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj.1
        unfold blockRatioW21; rw [one_le_div (by positivity)]; exact_mod_cast hexp)
  have hIE_pos : 0 < ∏ j ∈ I_E, blockRatioW21 c j := Finset.prod_pos (fun j _ => blockRatioW21_pos c j)
  calc (∏ j ∈ I_E, blockRatioW21 c j) * (∏ j ∈ I_C, blockRatioW21 c j)
      ≤ (∏ j ∈ I_E, blockRatioW21 c j) * 1 := mul_le_mul_of_nonneg_left hC_le1 (le_of_lt hIE_pos)
    _ = ∏ j ∈ I_E, blockRatioW21 c j := mul_one _
    _ ≤ ∏ j ∈ (expandingSetW21 c).filter (fun j : Fin m => j.1 < k), blockRatioW21 c j := hE_le

private lemma universal_master_block_log_bound_with_drop_w21 {m : ℕ} (c : W21GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW21 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW21 c m ≤ prefixRatioW21 c s)
    (k : Fin m) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    let Elt := (expandingSetW21 c).filter (fun j : Fin m => j.1 < k.1)
    (c.a k : ℝ) < L + (x - 1) * (∑ j ∈ Elt, (c.a j : ℝ)) - ∑ j ∈ Elt, (c.d j : ℝ) := by
  intro K S x L Elt
  have hm0 : 0 < m := by have := c.hm; omega
  have h3lt := (w21_nontrivial_r_ge_five_and_bernoulli c hnt).1
  set ck := rotateMCircuitW21 c k.1
  have hsum_ck := rotateMCircuitW21_sums c k.1
  have hX0 := w21_X0_strict_lt_sum ck; dsimp only at hX0; rw [hsum_ck.1, hsum_ck.2.2] at hX0
  have ha_eq : ck.a ⟨0, hm0⟩ = c.a k := by
    dsimp only [ck, rotateMCircuitW21]
    have : (⟨(0 + k.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = k :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt k.2)
    rw [this]
  rw [ha_eq] at hX0
  have hX0_r : ((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW21 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW21 ck (t + 1)) := by
    have hcast : (((2 ^ S - 3 ^ K) * 2 ^ c.a k : ℕ) : ℝ) <
        ((∑ t ∈ Finset.range m, 2 ^ partialStepW21 ck (t + 1) * 3 ^ (K - partialAscentW21 ck (t + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hX0
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt h3lt), Nat.cast_sum] at hcast
    push_cast at hcast; exact hcast
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hdiv_lt : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, prefixRatioW21 ck m / prefixRatioW21 ck (t + 1) := by
    have hL : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k =
        (((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k) / (2 : ℝ) ^ S := by field_simp
    rw [hL]
    have hR : (∑ t ∈ Finset.range m, prefixRatioW21 ck m / prefixRatioW21 ck (t + 1)) =
        (∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW21 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW21 ck (t + 1))) /
          (2 : ℝ) ^ S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htlt : t < m := Finset.mem_range.mp ht
      have hAle : partialAscentW21 ck (t + 1) ≤ K := by
        dsimp only [K]; rw [← hsum_ck.1, ← partialAscentW21_full ck]; exact partialAscentW21_mono ck (by omega)
      unfold prefixRatioW21
      rw [partialAscentW21_full, partialStepW21_full, hsum_ck.1, hsum_ck.2.2]
      have h3split : (3 : ℝ) ^ K = (3 : ℝ) ^ partialAscentW21 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW21 ck (t + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hAle]
      dsimp only [K, S] at h3split ⊢; rw [h3split]; field_simp
    rw [hR]; exact div_lt_div_of_pos_right hX0_r h2S_pos
  have hrel := rotateMCircuitW21_partial_rel c k
  have hPck_m : prefixRatioW21 ck m = prefixRatioW21 c m := by
    unfold prefixRatioW21
    rw [partialAscentW21_full, partialStepW21_full, partialAscentW21_full, partialStepW21_full,
        hsum_ck.1, hsum_ck.2.2]
  have hterm_le : ∀ t ∈ Finset.range m,
      prefixRatioW21 ck m / prefixRatioW21 ck (t + 1) ≤ ∏ j ∈ Elt, blockRatioW21 c j := by
    intro t ht; have htlt : t < m := Finset.mem_range.mp ht
    by_cases hle : k.1 + (t + 1) ≤ m
    · obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).1 hle
      change partialAscentW21 ck (t + 1) + partialAscentW21 c k.1 = partialAscentW21 c (k.1 + (t + 1)) at hA
      change partialDropW21 ck (t + 1) + partialDropW21 c k.1 = partialDropW21 c (k.1 + (t + 1)) at hD
      have hS : partialStepW21 ck (t + 1) + partialStepW21 c k.1 = partialStepW21 c (k.1 + (t + 1)) := by
        unfold partialStepW21; omega
      have hmul : prefixRatioW21 ck (t + 1) * prefixRatioW21 c k.1 = prefixRatioW21 c (k.1 + (t + 1)) := by
        unfold prefixRatioW21; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have heq : prefixRatioW21 ck m / prefixRatioW21 ck (t + 1) =
          (prefixRatioW21 c m / prefixRatioW21 c (k.1 + (t + 1))) * prefixRatioW21 c k.1 := by
        rw [hPck_m, ← hmul]
        have hp1 := ne_of_gt (prefixRatioW21_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW21_pos c k.1)
        field_simp
      rw [heq]
      have hsuf1 : prefixRatioW21 c m / prefixRatioW21 c (k.1 + (t + 1)) ≤ 1 := by
        rw [div_le_one (prefixRatioW21_pos c _)]; exact hsuf (k.1 + (t + 1)) hle
      have hint := interval_prod_le_expanding_prefix_w21 c (Nat.zero_le k.1) (le_of_lt k.2)
      rw [prefixRatioW21_zero, div_one] at hint
      calc (prefixRatioW21 c m / prefixRatioW21 c (k.1 + (t + 1))) * prefixRatioW21 c k.1
          ≤ 1 * prefixRatioW21 c k.1 := mul_le_mul_of_nonneg_right hsuf1 (le_of_lt (prefixRatioW21_pos c k.1))
        _ = prefixRatioW21 c k.1 := one_mul _
        _ ≤ ∏ j ∈ Elt, blockRatioW21 c j := hint
    · have hgt : m < k.1 + (t + 1) := by omega
      obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).2 (le_of_lt hgt)
      change partialAscentW21 ck (t + 1) + partialAscentW21 c k.1 =
        (∑ j : Fin m, c.a j) + partialAscentW21 c (k.1 + (t + 1) - m) at hA
      change partialDropW21 ck (t + 1) + partialDropW21 c k.1 =
        (∑ j : Fin m, c.d j) + partialDropW21 c (k.1 + (t + 1) - m) at hD
      have hS : partialStepW21 ck (t + 1) + partialStepW21 c k.1 =
          S + partialStepW21 c (k.1 + (t + 1) - m) := by
        unfold partialStepW21; dsimp only [S]; rw [Finset.sum_add_distrib]; omega
      have hmul : prefixRatioW21 ck (t + 1) * prefixRatioW21 c k.1 =
          prefixRatioW21 c m * prefixRatioW21 c (k.1 + (t + 1) - m) := by
        unfold prefixRatioW21
        rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
            partialAscentW21_full, partialStepW21_full, hA, hS]
      have heq : prefixRatioW21 ck m / prefixRatioW21 ck (t + 1) =
          prefixRatioW21 c k.1 / prefixRatioW21 c (k.1 + (t + 1) - m) := by
        rw [hPck_m]
        have hp1 := ne_of_gt (prefixRatioW21_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW21_pos c (k.1 + (t + 1) - m))
        rw [div_eq_div_iff hp1 hp2]; linarith
      rw [heq]; exact interval_prod_le_expanding_prefix_w21 c (by omega) (le_of_lt k.2)
  have hprod_eq : (∏ j ∈ Elt, blockRatioW21 c j) =
      ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) / (2 : ℝ) ^ (∑ j ∈ Elt, c.d j) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_); unfold blockRatioW21; rw [div_pow, pow_add, div_div]
  set Asum := ∑ j ∈ Elt, c.a j
  set Dsum := ∑ j ∈ Elt, c.d j
  have hmb : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
    have hsum_ub : (∑ t ∈ Finset.range m, prefixRatioW21 ck m / prefixRatioW21 ck (t + 1)) ≤
        (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
      calc (∑ t ∈ Finset.range m, prefixRatioW21 ck m / prefixRatioW21 ck (t + 1))
          ≤ ∑ _t ∈ Finset.range m, (∏ j ∈ Elt, blockRatioW21 c j) :=
            Finset.sum_le_sum (fun t ht => hterm_le t ht)
        _ = (m : ℝ) * (∏ j ∈ Elt, blockRatioW21 c j) := by simp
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


private lemma geomSumW21_succ (x : ℝ) (p : ℕ) :
    geomSumW21 x (p + 1) = geomSumW21 x p + x ^ p := by
  unfold geomSumW21; exact Finset.sum_range_succ _ p

private lemma geomSumW21_mul_sub_one (x : ℝ) (p : ℕ) :
    (x - 1) * geomSumW21 x p = x ^ p - 1 := by
  induction p with
  | zero => simp [geomSumW21]
  | succ p ih => rw [geomSumW21_succ, mul_add, ih]; ring

private lemma geomSumW21_eq_div {x : ℝ} (hx : x ≠ 1) (p : ℕ) :
    geomSumW21 x p = (x ^ p - 1) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact geomSumW21_mul_sub_one x p

private lemma geomSumW21_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (p : ℕ) :
    geomSumW21 x p ≤ geomSumW21 y p := by
  unfold geomSumW21
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ hx hxy i)

private lemma geomSumW21_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    0 ≤ geomSumW21 x p := by
  unfold geomSumW21
  exact Finset.sum_nonneg (fun i _ => pow_nonneg hx i)

private lemma geomSumW21_le_of_le {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    geomSumW21 x a ≤ geomSumW21 x b := by
  unfold geomSumW21
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun i _ _ => pow_nonneg hx i)

private lemma geomBonusW21_succ (x : ℝ) (m : ℕ) :
    geomBonusW21 x (m + 1) = geomBonusW21 x m + geomSumW21 x m := by
  unfold geomBonusW21; exact Finset.sum_range_succ _ m

private lemma geomBonusW21_mul_sub_one (x : ℝ) (m : ℕ) :
    (x - 1) * geomBonusW21 x m = geomSumW21 x m - (m : ℝ) := by
  induction m with
  | zero => simp [geomBonusW21, geomSumW21]
  | succ m ih =>
      rw [geomBonusW21_succ, geomSumW21_succ, mul_add, ih, geomSumW21_mul_sub_one]
      push_cast; ring

private lemma geomBonusW21_eq_div {x : ℝ} (hx : x ≠ 1) (m : ℕ) :
    geomBonusW21 x m = (geomSumW21 x m - (m : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact geomBonusW21_mul_sub_one x m

private lemma geomBonusW21_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) :
    geomBonusW21 x m ≤ geomBonusW21 y m := by
  unfold geomBonusW21
  exact Finset.sum_le_sum (fun i _ => geomSumW21_mono hx hxy i)

private lemma geomBonusW21_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ geomBonusW21 x m := by
  unfold geomBonusW21
  exact Finset.sum_nonneg (fun i _ => geomSumW21_nonneg hx i)

private lemma expanding_prefix_sum_le_propagated_bonus_w21 {m : ℕ} {δ : ℝ}
    (c : W21GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW21 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW21 c m ≤ prefixRatioW21 c s)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW21 c → δ ≤ (c.d j : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∀ u : ℕ, u ≤ m →
      ∑ j ∈ (expandingSetW21 c).filter (fun j : Fin m => j.1 < u), (c.a j : ℝ) ≤
        geomSumW21 x ((expandingSetW21 c).filter (fun j : Fin m => j.1 < u)).card * L -
          δ * geomBonusW21 x ((expandingSetW21 c).filter (fun j : Fin m => j.1 < u)).card := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  intro u; induction u with
  | zero => intro _; simp [geomSumW21, geomBonusW21]
  | succ u ih =>
      intro hu
      have hlt : u < m := by omega
      have ih' := ih (by omega)
      set E_u := (expandingSetW21 c).filter (fun j : Fin m => j.1 < u)
      set E_u1 := (expandingSetW21 c).filter (fun j : Fin m => j.1 < u + 1)
      by_cases hmem : (⟨u, hlt⟩ : Fin m) ∈ expandingSetW21 c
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
        have hmb := universal_master_block_log_bound_with_drop_w21 c hnt hsuf ⟨u, hlt⟩; dsimp only at hmb
        change (c.a ⟨u, hlt⟩ : ℝ) < L + (x - 1) * (∑ j ∈ E_u, (c.a j : ℝ)) - ∑ j ∈ E_u, (c.d j : ℝ) at hmb
        have hD_ge : δ * (E_u.card : ℝ) ≤ ∑ j ∈ E_u, (c.d j : ℝ) := by
          calc δ * (E_u.card : ℝ) = ∑ _j ∈ E_u, δ := by simp [mul_comm]
            _ ≤ ∑ j ∈ E_u, (c.d j : ℝ) :=
              Finset.sum_le_sum (fun j hj => hδ j (Finset.mem_filter.mp hj).1)
        have hmul := mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ x - 1)
        have hgs := geomSumW21_mul_sub_one x E_u.card
        have hgb := geomBonusW21_mul_sub_one x E_u.card
        have ha_lt : (c.a ⟨u, hlt⟩ : ℝ) < x ^ E_u.card * L - δ * geomSumW21 x E_u.card := by
          have h1 : (x - 1) * (geomSumW21 x E_u.card * L - δ * geomBonusW21 x E_u.card) =
              x ^ E_u.card * L - L - δ * geomSumW21 x E_u.card + δ * (E_u.card : ℝ) := by
            calc (x - 1) * (geomSumW21 x E_u.card * L - δ * geomBonusW21 x E_u.card)
                = ((x - 1) * geomSumW21 x E_u.card) * L - δ * ((x - 1) * geomBonusW21 x E_u.card) := by ring
              _ = (x ^ E_u.card - 1) * L - δ * (geomSumW21 x E_u.card - (E_u.card : ℝ)) := by rw [hgs, hgb]
              _ = x ^ E_u.card * L - L - δ * geomSumW21 x E_u.card + δ * (E_u.card : ℝ) := by ring
          linarith
        rw [hset, Finset.sum_insert hnotmem, Finset.card_insert_of_notMem hnotmem,
            geomSumW21_succ, geomBonusW21_succ]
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
private lemma block_lt_x_pow_e_sub_bonus_w21 {m : ℕ} {δ : ℝ} (c' : W21GeneralMCircuitPos m)
    (hnt' : IsNontrivialMCircuitW21 c')
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW21 c' m ≤ prefixRatioW21 c' s)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW21 c' → δ ≤ (c'.d j : ℝ))
    (k : Fin m) :
    let K := ∑ j : Fin m, c'.a j
    let S := ∑ j : Fin m, (c'.a j + c'.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    (c'.a k : ℝ) < x ^ (expandingPrefixCountW21 c' k) * L - δ * geomSumW21 x (expandingPrefixCountW21 c' k) := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hmb := universal_master_block_log_bound_with_drop_w21 c' hnt' hsuf k
  have hpre := expanding_prefix_sum_le_propagated_bonus_w21 c' hnt' hsuf hδ k.1 (le_of_lt k.2)
  dsimp only at hmb hpre
  set E_k := (expandingSetW21 c').filter (fun j : Fin m => j.1 < k.1)
  change (c'.a k : ℝ) < L + (x - 1) * (∑ j ∈ E_k, (c'.a j : ℝ)) - ∑ j ∈ E_k, (c'.d j : ℝ) at hmb
  change ∑ j ∈ E_k, (c'.a j : ℝ) ≤ geomSumW21 x E_k.card * L - δ * geomBonusW21 x E_k.card at hpre
  have hD_ge : δ * (E_k.card : ℝ) ≤ ∑ j ∈ E_k, (c'.d j : ℝ) := by
    calc δ * (E_k.card : ℝ) = ∑ _j ∈ E_k, δ := by simp [mul_comm]
      _ ≤ ∑ j ∈ E_k, (c'.d j : ℝ) :=
        Finset.sum_le_sum (fun j hj => hδ j (Finset.mem_filter.mp hj).1)
  have hmul := mul_le_mul_of_nonneg_left hpre (by linarith : (0 : ℝ) ≤ x - 1)
  have hgs := geomSumW21_mul_sub_one x E_k.card
  have hgb := geomBonusW21_mul_sub_one x E_k.card
  have h1 : (x - 1) * (geomSumW21 x E_k.card * L - δ * geomBonusW21 x E_k.card) =
      x ^ E_k.card * L - L - δ * geomSumW21 x E_k.card + δ * (E_k.card : ℝ) := by
    calc (x - 1) * (geomSumW21 x E_k.card * L - δ * geomBonusW21 x E_k.card)
        = ((x - 1) * geomSumW21 x E_k.card) * L - δ * ((x - 1) * geomBonusW21 x E_k.card) := by ring
      _ = (x ^ E_k.card - 1) * L - δ * (geomSumW21 x E_k.card - (E_k.card : ℝ)) := by rw [hgs, hgb]
      _ = x ^ E_k.card * L - L - δ * geomSumW21 x E_k.card + δ * (E_k.card : ℝ) := by ring
  change (c'.a k : ℝ) < x ^ E_k.card * L - δ * geomSumW21 x E_k.card
  linarith

private lemma rotateMCircuitW21_expanding_drop_ge {m : ℕ} {δ : ℝ} (c : W21GeneralMCircuitPos m)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW21 c → δ ≤ (c.d j : ℝ)) (r : ℕ) :
    ∀ j : Fin m, j ∈ expandingSetW21 (rotateMCircuitW21 c r) → δ ≤ ((rotateMCircuitW21 c r).d j : ℝ) := by
  intro j hj
  have hm0 : 0 < m := by have := c.hm; omega
  have hmem : (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW21 c := by
    simp only [expandingSetW21, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  exact hδ _ hmem


private lemma sigPrefixCountW21_eq_card {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (k : ℕ) :
    sigPrefixCountW21 hm σ r k =
      ((Finset.range k).filter (fun i => σ ⟨(i + r.1) % m, Nat.mod_lt _ hm⟩)).card := by
  induction k with
  | zero => simp [sigPrefixCountW21]
  | succ k ih =>
      simp only [sigPrefixCountW21, Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), ih]
      · rw [ih, add_zero]

private lemma sigPrefixCountW21_le_self {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (k : ℕ) :
    sigPrefixCountW21 hm σ r k ≤ k := by
  induction k with
  | zero => simp [sigPrefixCountW21]
  | succ k ih => simp only [sigPrefixCountW21]; split_ifs <;> omega

private lemma sigWeightNumAuxW21_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {p q : ℕ} (hq : 1 ≤ q) : ∀ n : ℕ, n ≤ m →
    (sigWeightNumAuxW21 hm σ r p q n : ℝ) =
      (q : ℝ) ^ m * ∑ k ∈ Finset.range n, ((p : ℝ) / (q : ℝ)) ^ (sigPrefixCountW21 hm σ r k) := by
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  intro n; induction n with
  | zero => intro _; simp [sigWeightNumAuxW21]
  | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [sigWeightNumAuxW21, Nat.cast_add, ih', Finset.sum_range_succ, mul_add]
      congr 1
      have he_le : sigPrefixCountW21 hm σ r n ≤ m := le_trans (sigPrefixCountW21_le_self hm σ r n) (by omega)
      have hqm : (q : ℝ) ^ m = (q : ℝ) ^ (sigPrefixCountW21 hm σ r n) * (q : ℝ) ^ (m - sigPrefixCountW21 hm σ r n) := by
        rw [← pow_add, Nat.add_sub_cancel' he_le]
      push_cast; rw [div_pow, hqm]; field_simp

private lemma sigWeightNumW21_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {p q : ℕ} (hq : 1 ≤ q) :
    (sigWeightNumW21 hm σ r p q : ℝ) = (q : ℝ) ^ m * sigWeightW21 ((p : ℝ) / (q : ℝ)) hm σ r :=
  sigWeightNumAuxW21_cast hm σ r hq m le_rfl

private lemma sigWeightW21_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    sigWeightW21 x hm σ r ≤ sigWeightW21 y hm σ r := by
  unfold sigWeightW21
  exact Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ hx hxy _)

private lemma sigBonusW21_mul_sub_one (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) :
    (x - 1) * sigBonusW21 x hm σ r = sigWeightW21 x hm σ r - (m : ℝ) := by
  unfold sigBonusW21 sigWeightW21
  rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.range m, (x - 1) * geomSumW21 x (sigPrefixCountW21 hm σ r k)
      = ∑ k ∈ Finset.range m, (x ^ (sigPrefixCountW21 hm σ r k) - 1) :=
        Finset.sum_congr rfl (fun k _ => geomSumW21_mul_sub_one x _)
    _ = (∑ k ∈ Finset.range m, x ^ (sigPrefixCountW21 hm σ r k)) - ∑ _k ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_sub_distrib _ _
    _ = (∑ k ∈ Finset.range m, x ^ (sigPrefixCountW21 hm σ r k)) - (m : ℝ) := by simp

private lemma sigBonusW21_eq_div {x : ℝ} (hx : x ≠ 1) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) :
    sigBonusW21 x hm σ r = (sigWeightW21 x hm σ r - (m : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact sigBonusW21_mul_sub_one x hm σ r

private lemma sigBonusW21_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    sigBonusW21 x hm σ r ≤ sigBonusW21 y hm σ r := by
  unfold sigBonusW21
  exact Finset.sum_le_sum (fun k _ => geomSumW21_mono hx hxy _)

private lemma sigBonusW21_nonneg {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    0 ≤ sigBonusW21 x hm σ r := by
  unfold sigBonusW21
  exact Finset.sum_nonneg (fun k _ => geomSumW21_nonneg hx _)

private lemma sigWeightW21_eq_sum_pow {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    (p : Fin m → ℕ) (hp : ∀ k : Fin m, sigPrefixCountW21 hm σ r k.1 = p k) (x : ℝ) :
    sigWeightW21 x hm σ r = ∑ k : Fin m, x ^ (p k) := by
  unfold sigWeightW21
  rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ sigPrefixCountW21 hm σ r k) m]
  exact Finset.sum_congr rfl (fun k _ => by rw [hp k])

end CoreStructuresAndUltraSharpLogBounds


/-! ### §1. Universal Arbitrary-Topology Cyclic Signature Propagated `-d_j`-Bonus Theorem (`[KI2A]` + `[KJ2A]`++!) -/

section UniversalCyclicSignaturePropagatedBonus

private lemma universal_exact_propagated_drop_bonus_all_m_circuits_w21 {m : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (c : W21GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW21 c)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW21 c → δ ≤ (c.d j : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∃ r0 : Fin m,
      let c' := rotateMCircuitW21 c r0.1
      let W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW21 c' k)
      (⟨m - 1, by have := c.hm; omega⟩ ∉ expandingSetW21 c') ∧
      ((expandingSetW21 c).Nonempty → ⟨0, by have := c.hm; omega⟩ ∈ expandingSetW21 c') ∧
      (∀ k : Fin m, (c'.a k : ℝ) < x ^ (expandingPrefixCountW21 c' k) * L - δ * geomSumW21 x (expandingPrefixCountW21 c' k)) ∧
      ((K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1))) ∧
      (∀ W_star : ℝ, W_E ≤ W_star → δ * W_star ≤ (x - 1) * (K : ℝ) →
        (K : ℝ) < W_star * L - δ * ((W_star - (m : ℝ)) / (x - 1))) := by
  intro K S x L
  have hm1 := c.hm
  have hm0 : 0 < m := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w21.1
  have hx_gt1 : 1 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  have hxm1_ne : x - 1 ≠ 0 := ne_of_gt hxm1_pos
  have h3lt := (w21_nontrivial_r_ge_five_and_bernoulli c hnt).1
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
  obtain ⟨r0, hsuf, hlast_notE, hstart⟩ := exists_raney_boundary_suffix_le_one_w21 c hnt
  refine ⟨r0, hlast_notE, hstart, ?_⟩
  set c' := rotateMCircuitW21 c r0.1
  set W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW21 c' k)
  have hnt' := rotateMCircuitW21_nontrivial c hnt r0.1
  have hsums := rotateMCircuitW21_sums c r0.1
  have hδ' := rotateMCircuitW21_expanding_drop_ge c hδ r0.1
  have hpt : ∀ k : Fin m,
      (c'.a k : ℝ) < x ^ (expandingPrefixCountW21 c' k) * L - δ * geomSumW21 x (expandingPrefixCountW21 c' k) := by
    intro k
    have hb := block_lt_x_pow_e_sub_bonus_w21 c' hnt' hsuf hδ' k
    dsimp only at hb; rw [hsums.1, hsums.2.2] at hb; exact hb
  have hbon_sum : (∑ k : Fin m, geomSumW21 x (expandingPrefixCountW21 c' k)) = (W_E - (m : ℝ)) / (x - 1) := by
    rw [eq_div_iff hxm1_ne, mul_comm, Finset.mul_sum]
    calc ∑ k : Fin m, (x - 1) * geomSumW21 x (expandingPrefixCountW21 c' k)
        = ∑ k : Fin m, (x ^ (expandingPrefixCountW21 c' k) - 1) :=
          Finset.sum_congr rfl (fun k _ => geomSumW21_mul_sub_one x _)
      _ = (∑ k : Fin m, x ^ (expandingPrefixCountW21 c' k)) - ∑ _k : Fin m, (1 : ℝ) :=
          Finset.sum_sub_distrib _ _
      _ = W_E - (m : ℝ) := by simp [W_E]
  have hglob : (K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1)) := by
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hpt k)
    rw [← Nat.cast_sum, hsums.1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hbon_sum] at hsum
    exact hsum
  have hWE_pos : 0 < W_E := by
    have h1 : (m : ℝ) ≤ W_E := by
      calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
        _ ≤ ∑ k : Fin m, x ^ (expandingPrefixCountW21 c' k) :=
          Finset.sum_le_sum (fun k _ => one_le_pow₀ (le_of_lt hx_gt1))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    linarith
  have hWE_ge_m : (m : ℝ) ≤ W_E := by
    calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
      _ ≤ ∑ k : Fin m, x ^ (expandingPrefixCountW21 c' k) :=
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
private lemma neg_log_bernoulli_bound_w21 {m g p q K S : ℕ}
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
private lemma universal_propagated_bonus_fractional_resonance_r_kill_w21 {m g p q : ℕ} {W E_bon δ : ℝ}
    (c : W21GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW21 c)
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
  obtain ⟨h3lt, hdiv⟩ := w21_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨_, hbern⟩ := hdiv hgS hgK
  have hL_lt := neg_log_bernoulli_bound_w21 hm1 h3lt hgK hK1 hq hbern hfrac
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
private lemma two_branch_propagated_bonus_r_kill_helper_w21
    {m g p1 p2 q2 Rmax : ℕ} {W Wlo Whi E_bon Elo δ xhi : ℝ}
    (c : W21GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW21 c)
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
  obtain ⟨_, hdiv⟩ := w21_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hxW_lt : (Real.log 3 / Real.log 2) * W ≤ xhi * Whi :=
    mul_le_mul (le_of_lt hx_hi) hW_hi (le_of_lt hW_pos) (by linarith [log3_div_log2_ultra_sharp_bounds_w21.1])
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
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w21 c hnt hgS hgK (by decide) hW_pos hK_lt hfp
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
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w21 c hnt hgS hgK hq2 hW_pos hK_lt hfp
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
nontrivial positive `3x + 1` `m`-circuit `c` satisfying `HasExpandingMaskW21 σ c`, and **EVERY**
`δ ≥ 0` with `∀ j ∈ expandingSetW21 c, δ ≤ (c.d j : ℝ)` (`δ = 1` unconditionally via `c.hd_pos`!):
there exist a Raney-boundary rotation `r0 : Fin m` (`c' := rotateMCircuitW21 c r0.1`) and a
cyclic signature alignment `r_opt : Fin m` such that:
1. **Pointwise Prefix Dominance**: `∀ k : Fin m, expandingPrefixCountW21 c' k ≤ sigPrefixCountW21 hm0 σ r_opt k.1`;
2. **Weight Dominance**: `W_E(c') ≤ sigWeightW21 x hm0 σ r_opt`;
3. **Exact-Signature `(- | +)` Boundary Sharpening**: if `HasExactExpandingSignatureW21 σ c` and
   `(expandingSetW21 c).Nonempty`, then `σ r_opt = true ∧ σ ⟨(m - 1 + r_opt.1) % m, _⟩ = false`;
4. **Universal Propagated `-d_j`-Bonus Ceiling**: for **ANY** upper envelope `W_star` dominating
   `sigWeightW21 x hm0 σ r_opt` (in particular, ANY `W_star` with `∀ r : Fin m, sigWeightW21 x hm0 σ r ≤ W_star`!)
   satisfying `δ * W_star ≤ (x - 1) * K`:
   **`(K : ℝ) < W_star * L - δ * ((W_star - m) / (x - 1))`**! -/
theorem universal_cyclic_mask_propagated_drop_bonus_theorem {m : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (σ : Fin m → Bool) (c : W21GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW21 c)
    (hmask : HasExpandingMaskW21 σ c)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW21 c → δ ≤ (c.d j : ℝ)) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∃ r0 r_opt : Fin m,
      let c' := rotateMCircuitW21 c r0.1
      (∀ k : Fin m, expandingPrefixCountW21 c' k ≤ sigPrefixCountW21 hm0 σ r_opt k.1) ∧
      ((∑ k : Fin m, x ^ (expandingPrefixCountW21 c' k)) ≤ sigWeightW21 x hm0 σ r_opt) ∧
      ((∀ j : Fin m, j ∈ expandingSetW21 c ↔ σ ⟨(j.1 + (r_opt.1 + m - r0.1) % m) % m, Nat.mod_lt _ hm0⟩ = true) →
        (expandingSetW21 c).Nonempty →
        σ r_opt = true ∧ σ ⟨(m - 1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = false) ∧
      (∀ W_star : ℝ, sigWeightW21 x hm0 σ r_opt ≤ W_star → δ * W_star ≤ (x - 1) * (K : ℝ) →
        (K : ℝ) < W_star * L - δ * ((W_star - (m : ℝ)) / (x - 1))) := by
  intro hm0 K S x L
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w21.1
  have hx_gt1 : 1 < x := by linarith
  obtain ⟨r0, hlast_notE, hstart, _, _, htrans⟩ :=
    universal_exact_propagated_drop_bonus_all_m_circuits_w21 hδ_nn c hnt hδ
  obtain ⟨s, hs⟩ := hmask
  set c' := rotateMCircuitW21 c r0.1
  set r_opt : Fin m := ⟨(r0.1 + s.1) % m, Nat.mod_lt _ hm0⟩
  refine ⟨r0, r_opt, ?_⟩
  have hmask' : ∀ j : Fin m, j ∈ expandingSetW21 c' →
      σ ⟨(j.1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = true := by
    intro j hj
    have hj_c : (⟨(j.1 + r0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW21 c := by
      simp only [expandingSetW21, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    have h1 := hs _ hj_c
    have hidx : (⟨((j.1 + r0.1) % m + s.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨(j.1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ := by
      apply Fin.ext; dsimp only [r_opt]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
    rwa [hidx] at h1
  have hpt : ∀ k : Fin m, expandingPrefixCountW21 c' k ≤ sigPrefixCountW21 hm0 σ r_opt k.1 := by
    intro k
    rw [sigPrefixCountW21_eq_card]
    unfold expandingPrefixCountW21
    refine Finset.card_le_card_of_injOn (fun j : Fin m => j.1) ?_ (fun i _ j _ hij => Fin.ext hij)
    intro j hj
    have hjE := (Finset.mem_filter.mp hj).1
    have hjlt := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨hjlt, hmask' j hjE⟩
  have hWE_le : (∑ k : Fin m, x ^ (expandingPrefixCountW21 c' k)) ≤ sigWeightW21 x hm0 σ r_opt := by
    unfold sigWeightW21
    rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ sigPrefixCountW21 hm0 σ r_opt k) m]
    exact Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) (hpt k))
  have hbdry : (∀ j : Fin m, j ∈ expandingSetW21 c ↔ σ ⟨(j.1 + (r_opt.1 + m - r0.1) % m) % m, Nat.mod_lt _ hm0⟩ = true) →
      (expandingSetW21 c).Nonempty →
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
      have hj0E : j0 ∈ expandingSetW21 c := (hexact j0).mpr (by rw [hj0_idx]; exact htrue)
      have hlastE : ⟨m - 1, by omega⟩ ∈ expandingSetW21 c' := by
        simp only [expandingSetW21, Finset.mem_filter, Finset.mem_univ, true_and] at hj0E ⊢
        exact hj0E
      exact hlast_notE hlastE
    exact ⟨h0_true, hm1_false⟩
  exact ⟨hpt, hWE_le, hbdry, fun W_star hW hδW => htrans W_star (le_trans hWE_le hW) hδW⟩

/-- The 8 flagship non-periodic cyclic expanding signatures (oriented so `r_opt = 0` uniquely maximizes `sigWeight`!). -/
def sigKJ2A : Fin 11 → Bool := ![true, true, true, true, true, false, true, false, true, false, false]
def sigKI2A : Fin 11 → Bool := ![true, true, false, true, false, false, true, false, false, false, false]
def sigNP13_423 : Fin 13 → Bool := ![true, true, true, false, true, true, true, false, false, true, true, false, false]
def sigNP14_416 : Fin 14 → Bool := ![true, false, true, true, true, true, true, true, true, true, false, false, false, false]
def sigNP13_136 : Fin 13 → Bool := ![true, true, true, true, true, true, true, true, true, false, false, true, false]
def sigNP14_133 : Fin 14 → Bool := ![true, true, true, false, false, true, true, true, true, false, true, false, false, false]
def sigNP12_58 : Fin 12 → Bool := ![true, true, true, true, false, true, false, true, false, true, false, false]
def sigNP10_36 : Fin 10 → Bool := ![true, true, false, true, true, true, true, true, false, false]

/-- Fast pure-`ℕ` dominance helper: `∀ r ≠ 0, W_num(485,306,r) * 53^m ≤ W_num(84,53,0) * 306^m ⇒ ∀ r, W(x,r) ≤ W(x,0)`! -/
private lemma sig_dom_from_nat_w21 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool)
    (hdom : ∀ r : Fin m, r ≠ ⟨0, hm⟩ →
      sigWeightNumW21 hm σ r 485 306 * 53 ^ m ≤ sigWeightNumW21 hm σ ⟨0, hm⟩ 84 53 * 306 ^ m) :
    ∀ r : Fin m, sigWeightW21 (Real.log 3 / Real.log 2) hm σ r ≤
      sigWeightW21 (Real.log 3 / Real.log 2) hm σ ⟨0, hm⟩ := by
  intro r
  set x := Real.log 3 / Real.log 2
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w21.1
  have hx_hi := log3_div_log2_ultra_sharp_bounds_w21.2.2.2
  by_cases hr0 : r = ⟨0, hm⟩
  · rw [hr0]
  · have hnat_r : (sigWeightNumW21 hm σ r 485 306 : ℝ) * (53 : ℝ) ^ m ≤
        (sigWeightNumW21 hm σ ⟨0, hm⟩ 84 53 : ℝ) * (306 : ℝ) ^ m := by
      exact_mod_cast hdom r hr0
    rw [sigWeightNumW21_cast hm σ r (by decide : 1 ≤ 306),
        sigWeightNumW21_cast hm σ ⟨0, hm⟩ (by decide : 1 ≤ 53)] at hnat_r
    push_cast at hnat_r
    have hpos : (0 : ℝ) < (306 : ℝ) ^ m * (53 : ℝ) ^ m := by positivity
    have hrat : sigWeightW21 (485 / 306 : ℝ) hm σ r ≤ sigWeightW21 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := by
      have hmul : ((306 : ℝ) ^ m * (53 : ℝ) ^ m) * sigWeightW21 (485 / 306 : ℝ) hm σ r ≤
          ((306 : ℝ) ^ m * (53 : ℝ) ^ m) * sigWeightW21 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := by
        linarith
      exact le_of_mul_le_mul_left hmul hpos
    calc sigWeightW21 x hm σ r
        ≤ sigWeightW21 (485 / 306 : ℝ) hm σ r := sigWeightW21_mono (by linarith) (le_of_lt hx_hi) hm σ r
      _ ≤ sigWeightW21 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := hrat
      _ ≤ sigWeightW21 x hm σ ⟨0, hm⟩ := sigWeightW21_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩

/-- Fast pure-`ℕ` ALL-`r` sharp ceiling & unique-orientation-lock helper for any non-periodic signature `σ`! -/
private lemma sig_all_r_ceiling_and_ori_lock_w21 {m G : ℕ} (hm : 0 < m) (σ : Fin m → Bool)
    (hdom : ∀ r : Fin m, r ≠ ⟨0, hm⟩ →
      sigWeightNumW21 hm σ r 485 306 * 53 ^ m ≤ sigWeightNumW21 hm σ ⟨0, hm⟩ 84 53 * 306 ^ m)
    (h243 : 243 * m + m * (G + 1) ≤ 243 * (G + 1))
    (hceil : 485 * sigWeightNumW21 hm σ ⟨0, hm⟩ 485 306 ≤ (G + 1) * 306 * 306 ^ m)
    (hori : ∀ r : Fin m, r ≠ ⟨0, hm⟩ → 485 * sigWeightNumW21 hm σ r 485 306 ≤ G * 306 * 306 ^ m)
    (h243G : 243 * m + m * G ≤ 243 * G) :
    (∀ (c : W21GeneralMCircuitPos m), IsNontrivialMCircuitW21 c → HasExpandingMaskW21 σ c →
      ∀ g : ℕ, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j → g ≤ G) ∧
    (∀ (c : W21GeneralMCircuitPos m), IsNontrivialMCircuitW21 c → HasExpandingMaskW21 σ c →
      G ∣ ∑ j : Fin m, (c.a j + c.d j) → G ∣ ∑ j : Fin m, c.a j →
      ∃ r0 : Fin m, ∀ k : Fin m,
        expandingPrefixCountW21 (rotateMCircuitW21 c r0.1) k ≤ sigPrefixCountW21 hm σ ⟨0, hm⟩ k.1) := by
  set x := Real.log 3 / Real.log 2
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w21.1
  have hx_hi := log3_div_log2_ultra_sharp_bounds_w21.2.2.2
  have hx_gt1 : 1 < x := by linarith
  have hdom_x := sig_dom_from_nat_w21 hm σ hdom
  constructor
  · intro c hnt hmask g hgS hgK
    by_contra hgt; push Not at hgt
    have hge : G + 1 ≤ g := by omega
    have h243g : 243 * m + m * g ≤ 243 * g := by nlinarith
    obtain ⟨h3lt, hdiv⟩ := w21_nontrivial_r_ge_five_and_bernoulli c hnt
    obtain ⟨hr5, hbern⟩ := hdiv hgS hgK
    have hL_le := L_le_r_x_of_243_w21 c.hm h3lt hr5 hbern h243g
    obtain ⟨r0, r_opt, _, hWE_le, _, htrans⟩ :=
      universal_cyclic_mask_propagated_drop_bonus_theorem (δ := 0) (le_refl 0) σ c hnt hmask (fun _ _ => Nat.cast_nonneg _)
    have hK_lt := htrans (sigWeightW21 x hm σ ⟨0, hm⟩) (hdom_x r_opt) (by rw [zero_mul]; positivity)
    rw [zero_mul, sub_zero] at hK_lt
    have hW_nn : 0 ≤ sigWeightW21 x hm σ ⟨0, hm⟩ := by
      unfold sigWeightW21; exact Finset.sum_nonneg (fun _ _ => by positivity)
    have hK_eq : ((∑ j : Fin m, c.a j : ℕ) : ℝ) = (g : ℝ) * (((∑ j : Fin m, c.a j) / g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hgK).symm
    have hr_pos : (0 : ℝ) < (((∑ j : Fin m, c.a j) / g : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < (∑ j : Fin m, c.a j) / g from Nat.lt_of_lt_of_le (by decide) hr5)
    have hg_lt : (g : ℝ) < x * sigWeightW21 x hm σ ⟨0, hm⟩ := by
      have h1 := lt_of_lt_of_le hK_lt (mul_le_mul_of_nonneg_left hL_le hW_nn)
      have h2 : (g : ℝ) * (((∑ j : Fin m, c.a j) / g : ℕ) : ℝ) <
          (x * sigWeightW21 x hm σ ⟨0, hm⟩) * (((∑ j : Fin m, c.a j) / g : ℕ) : ℝ) := by
        calc (g : ℝ) * (((∑ j : Fin m, c.a j) / g : ℕ) : ℝ)
            = ((∑ j : Fin m, c.a j : ℕ) : ℝ) := hK_eq.symm
          _ < sigWeightW21 x hm σ ⟨0, hm⟩ * ((((∑ j : Fin m, c.a j) / g : ℕ) : ℝ) * x) := h1
          _ = (x * sigWeightW21 x hm σ ⟨0, hm⟩) * (((∑ j : Fin m, c.a j) / g : ℕ) : ℝ) := by ring
      exact lt_of_mul_lt_mul_right h2 (le_of_lt hr_pos)
    have hceil_r : (485 / 306 : ℝ) * sigWeightW21 (485 / 306 : ℝ) hm σ ⟨0, hm⟩ ≤ ((G + 1 : ℕ) : ℝ) := by
      have hq : (485 : ℝ) * (sigWeightNumW21 hm σ ⟨0, hm⟩ 485 306 : ℝ) ≤
          ((G + 1 : ℕ) : ℝ) * 306 * (306 : ℝ) ^ m := by exact_mod_cast hceil
      rw [sigWeightNumW21_cast hm σ ⟨0, hm⟩ (by decide : 1 ≤ 306)] at hq
      push_cast at hq
      have hpos : (0 : ℝ) < 306 * (306 : ℝ) ^ m := by positivity
      have hmul : (306 * (306 : ℝ) ^ m) * ((485 / 306 : ℝ) * sigWeightW21 (485 / 306 : ℝ) hm σ ⟨0, hm⟩) ≤
          (306 * (306 : ℝ) ^ m) * ((G + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact le_of_mul_le_mul_left hmul hpos
    have hW_hi := sigWeightW21_mono (by linarith) (le_of_lt hx_hi) hm σ ⟨0, hm⟩
    have hlt : (g : ℝ) < ((G + 1 : ℕ) : ℝ) := by
      calc (g : ℝ) < x * sigWeightW21 x hm σ ⟨0, hm⟩ := hg_lt
        _ ≤ (485 / 306 : ℝ) * sigWeightW21 (485 / 306 : ℝ) hm σ ⟨0, hm⟩ :=
          mul_le_mul (le_of_lt hx_hi) hW_hi hW_nn (by norm_num)
        _ ≤ ((G + 1 : ℕ) : ℝ) := hceil_r
    have hge_r : ((G + 1 : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast hge
    linarith
  · intro c hnt hmask hgS hgK
    obtain ⟨h3lt, hdiv⟩ := w21_nontrivial_r_ge_five_and_bernoulli c hnt
    obtain ⟨hr5, hbern⟩ := hdiv hgS hgK
    have hL_le := L_le_r_x_of_243_w21 c.hm h3lt hr5 hbern h243G
    obtain ⟨r0, r_opt, hpt, _, _, htrans⟩ :=
      universal_cyclic_mask_propagated_drop_bonus_theorem (δ := 0) (le_refl 0) σ c hnt hmask (fun _ _ => Nat.cast_nonneg _)
    have hr_eq : r_opt = ⟨0, hm⟩ := by
      by_contra hne
      have hK_lt := htrans (sigWeightW21 x hm σ r_opt) le_rfl (by rw [zero_mul]; positivity)
      rw [zero_mul, sub_zero] at hK_lt
      have hW_nn : 0 ≤ sigWeightW21 x hm σ r_opt := by
        unfold sigWeightW21; exact Finset.sum_nonneg (fun _ _ => by positivity)
      have hK_eq : ((∑ j : Fin m, c.a j : ℕ) : ℝ) = (G : ℝ) * (((∑ j : Fin m, c.a j) / G : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hgK).symm
      have hr_pos : (0 : ℝ) < (((∑ j : Fin m, c.a j) / G : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < (∑ j : Fin m, c.a j) / G from Nat.lt_of_lt_of_le (by decide) hr5)
      have hG_lt : (G : ℝ) < x * sigWeightW21 x hm σ r_opt := by
        have h1 := lt_of_lt_of_le hK_lt (mul_le_mul_of_nonneg_left hL_le hW_nn)
        have h2 : (G : ℝ) * (((∑ j : Fin m, c.a j) / G : ℕ) : ℝ) <
            (x * sigWeightW21 x hm σ r_opt) * (((∑ j : Fin m, c.a j) / G : ℕ) : ℝ) := by
          calc (G : ℝ) * (((∑ j : Fin m, c.a j) / G : ℕ) : ℝ)
              = ((∑ j : Fin m, c.a j : ℕ) : ℝ) := hK_eq.symm
            _ < sigWeightW21 x hm σ r_opt * ((((∑ j : Fin m, c.a j) / G : ℕ) : ℝ) * x) := h1
            _ = (x * sigWeightW21 x hm σ r_opt) * (((∑ j : Fin m, c.a j) / G : ℕ) : ℝ) := by ring
        exact lt_of_mul_lt_mul_right h2 (le_of_lt hr_pos)
      have hori_r : (485 / 306 : ℝ) * sigWeightW21 (485 / 306 : ℝ) hm σ r_opt ≤ (G : ℝ) := by
        have hq : (485 : ℝ) * (sigWeightNumW21 hm σ r_opt 485 306 : ℝ) ≤
            (G : ℝ) * 306 * (306 : ℝ) ^ m := by exact_mod_cast hori r_opt hne
        rw [sigWeightNumW21_cast hm σ r_opt (by decide : 1 ≤ 306)] at hq
        push_cast at hq
        have hpos : (0 : ℝ) < 306 * (306 : ℝ) ^ m := by positivity
        have hmul : (306 * (306 : ℝ) ^ m) * ((485 / 306 : ℝ) * sigWeightW21 (485 / 306 : ℝ) hm σ r_opt) ≤
            (306 * (306 : ℝ) ^ m) * (G : ℝ) := by linarith
        exact le_of_mul_le_mul_left hmul hpos
      have hW_hi := sigWeightW21_mono (by linarith) (le_of_lt hx_hi) hm σ r_opt
      have hlt : (G : ℝ) < (G : ℝ) := by
        calc (G : ℝ) < x * sigWeightW21 x hm σ r_opt := hG_lt
          _ ≤ (485 / 306 : ℝ) * sigWeightW21 (485 / 306 : ℝ) hm σ r_opt :=
            mul_le_mul (le_of_lt hx_hi) hW_hi hW_nn (by norm_num)
          _ ≤ (G : ℝ) := hori_r
      linarith
    rw [hr_eq] at hpt
    exact ⟨r0, hpt⟩

/-- **THEOREM 2 (8 NON-PERIODIC SIGNATURES — UNCONDITIONAL ALL-`r` CEILINGS & UNIQUE CYCLIC ORIENTATION LOCK)**:
For ALL `K ≥ 1` (`∀ r ≥ 1`), every nontrivial `m`-circuit matching any of the 8 flagship non-periodic
signatures satisfies BOTH its exact ALL-`r` divisor ceiling (`g ≤ 186 / 71 / 288 / 571 / 627 / 347 / 196 / 149`)
AND unique cyclic orientation locking (`r_opt = 0` forced at the ceiling `g = G`!)! -/
theorem universal_eight_non_periodic_signature_all_r_ceilings_and_orientation_lock :
    ((∀ c : W21GeneralMCircuitPos 11, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigKJ2A c →
      ∀ g, g ∣ ∑ j : Fin 11, (c.a j + c.d j) → g ∣ ∑ j : Fin 11, c.a j → g ≤ 186) ∧
     (∀ c : W21GeneralMCircuitPos 11, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigKJ2A c →
      186 ∣ ∑ j : Fin 11, (c.a j + c.d j) → 186 ∣ ∑ j : Fin 11, c.a j →
      ∃ r0 : Fin 11, ∀ k : Fin 11, expandingPrefixCountW21 (rotateMCircuitW21 c r0.1) k ≤ sigPrefixCountW21 (by decide) sigKJ2A 0 k.1)) ∧
    ((∀ c : W21GeneralMCircuitPos 11, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigKI2A c →
      ∀ g, g ∣ ∑ j : Fin 11, (c.a j + c.d j) → g ∣ ∑ j : Fin 11, c.a j → g ≤ 71) ∧
     (∀ c : W21GeneralMCircuitPos 11, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigKI2A c →
      71 ∣ ∑ j : Fin 11, (c.a j + c.d j) → 71 ∣ ∑ j : Fin 11, c.a j →
      ∃ r0 : Fin 11, ∀ k : Fin 11, expandingPrefixCountW21 (rotateMCircuitW21 c r0.1) k ≤ sigPrefixCountW21 (by decide) sigKI2A 0 k.1)) ∧
    ((∀ c : W21GeneralMCircuitPos 13, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP13_423 c →
      ∀ g, g ∣ ∑ j : Fin 13, (c.a j + c.d j) → g ∣ ∑ j : Fin 13, c.a j → g ≤ 288) ∧
     (∀ c : W21GeneralMCircuitPos 13, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP13_423 c →
      288 ∣ ∑ j : Fin 13, (c.a j + c.d j) → 288 ∣ ∑ j : Fin 13, c.a j →
      ∃ r0 : Fin 13, ∀ k : Fin 13, expandingPrefixCountW21 (rotateMCircuitW21 c r0.1) k ≤ sigPrefixCountW21 (by decide) sigNP13_423 0 k.1)) ∧
    ((∀ c : W21GeneralMCircuitPos 14, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP14_416 c →
      ∀ g, g ∣ ∑ j : Fin 14, (c.a j + c.d j) → g ∣ ∑ j : Fin 14, c.a j → g ≤ 571) ∧
     (∀ c : W21GeneralMCircuitPos 14, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP14_416 c →
      571 ∣ ∑ j : Fin 14, (c.a j + c.d j) → 571 ∣ ∑ j : Fin 14, c.a j →
      ∃ r0 : Fin 14, ∀ k : Fin 14, expandingPrefixCountW21 (rotateMCircuitW21 c r0.1) k ≤ sigPrefixCountW21 (by decide) sigNP14_416 0 k.1)) ∧
    ((∀ c : W21GeneralMCircuitPos 13, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP13_136 c →
      ∀ g, g ∣ ∑ j : Fin 13, (c.a j + c.d j) → g ∣ ∑ j : Fin 13, c.a j → g ≤ 627) ∧
     (∀ c : W21GeneralMCircuitPos 13, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP13_136 c →
      627 ∣ ∑ j : Fin 13, (c.a j + c.d j) → 627 ∣ ∑ j : Fin 13, c.a j →
      ∃ r0 : Fin 13, ∀ k : Fin 13, expandingPrefixCountW21 (rotateMCircuitW21 c r0.1) k ≤ sigPrefixCountW21 (by decide) sigNP13_136 0 k.1)) ∧
    ((∀ c : W21GeneralMCircuitPos 14, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP14_133 c →
      ∀ g, g ∣ ∑ j : Fin 14, (c.a j + c.d j) → g ∣ ∑ j : Fin 14, c.a j → g ≤ 347) ∧
     (∀ c : W21GeneralMCircuitPos 14, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP14_133 c →
      347 ∣ ∑ j : Fin 14, (c.a j + c.d j) → 347 ∣ ∑ j : Fin 14, c.a j →
      ∃ r0 : Fin 14, ∀ k : Fin 14, expandingPrefixCountW21 (rotateMCircuitW21 c r0.1) k ≤ sigPrefixCountW21 (by decide) sigNP14_133 0 k.1)) ∧
    ((∀ c : W21GeneralMCircuitPos 12, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP12_58 c →
      ∀ g, g ∣ ∑ j : Fin 12, (c.a j + c.d j) → g ∣ ∑ j : Fin 12, c.a j → g ≤ 196) ∧
     (∀ c : W21GeneralMCircuitPos 12, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP12_58 c →
      196 ∣ ∑ j : Fin 12, (c.a j + c.d j) → 196 ∣ ∑ j : Fin 12, c.a j →
      ∃ r0 : Fin 12, ∀ k : Fin 12, expandingPrefixCountW21 (rotateMCircuitW21 c r0.1) k ≤ sigPrefixCountW21 (by decide) sigNP12_58 0 k.1)) ∧
    ((∀ c : W21GeneralMCircuitPos 10, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP10_36 c →
      ∀ g, g ∣ ∑ j : Fin 10, (c.a j + c.d j) → g ∣ ∑ j : Fin 10, c.a j → g ≤ 149) ∧
     (∀ c : W21GeneralMCircuitPos 10, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP10_36 c →
      149 ∣ ∑ j : Fin 10, (c.a j + c.d j) → 149 ∣ ∑ j : Fin 10, c.a j →
      ∃ r0 : Fin 10, ∀ k : Fin 10, expandingPrefixCountW21 (rotateMCircuitW21 c r0.1) k ≤ sigPrefixCountW21 (by decide) sigNP10_36 0 k.1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sig_all_r_ceiling_and_ori_lock_w21 (by decide) sigKJ2A (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sig_all_r_ceiling_and_ori_lock_w21 (by decide) sigKI2A (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sig_all_r_ceiling_and_ori_lock_w21 (by decide) sigNP13_423 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sig_all_r_ceiling_and_ori_lock_w21 (by decide) sigNP14_416 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sig_all_r_ceiling_and_ori_lock_w21 (by decide) sigNP13_136 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sig_all_r_ceiling_and_ori_lock_w21 (by decide) sigNP14_133 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sig_all_r_ceiling_and_ori_lock_w21 (by decide) sigNP12_58 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sig_all_r_ceiling_and_ori_lock_w21 (by decide) sigNP10_36 (by decide) (by decide) (by decide) (by decide) (by decide)

end UniversalCyclicSignaturePropagatedBonus


/-! ### §2. Breaking ONE BILLION Odd Steps (`1.093B` Unconditional, `1.395B` at `δ = 2`! ZERO Baker/Sieves/Floors!) -/

section OneBillionOddStepsZeroBakerKills

/-- Closed-form polynomial expressions for `sigWeightW21 x hm σ 0` across all 8 flagship signatures! -/
private lemma sigKJ2A_poly_w21 (x : ℝ) :
    sigWeightW21 x (by decide) sigKJ2A 0 = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 + 2 * x ^ 5 + 2 * x ^ 6 + 2 * x ^ 7 := by
  rw [sigWeightW21_eq_sum_pow (by decide) sigKJ2A 0 ![0, 1, 2, 3, 4, 5, 5, 6, 6, 7, 7] (by decide) x]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]; ring

private lemma sigKI2A_poly_w21 (x : ℝ) :
    sigWeightW21 x (by decide) sigKI2A 0 = 1 + x + 2 * x ^ 2 + 3 * x ^ 3 + 4 * x ^ 4 := by
  rw [sigWeightW21_eq_sum_pow (by decide) sigKI2A 0 ![0, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4] (by decide) x]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]; ring

private lemma sigNP13_423_poly_w21 (x : ℝ) :
    sigWeightW21 x (by decide) sigNP13_423 0 = 1 + x + x ^ 2 + 2 * x ^ 3 + x ^ 4 + x ^ 5 + 3 * x ^ 6 + x ^ 7 + 2 * x ^ 8 := by
  rw [sigWeightW21_eq_sum_pow (by decide) sigNP13_423 0 ![0, 1, 2, 3, 3, 4, 5, 6, 6, 6, 7, 8, 8] (by decide) x]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]; ring

private lemma sigNP14_416_poly_w21 (x : ℝ) :
    sigWeightW21 x (by decide) sigNP14_416 0 = 1 + 2 * x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + 4 * x ^ 9 := by
  rw [sigWeightW21_eq_sum_pow (by decide) sigNP14_416 0 ![0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 9, 9] (by decide) x]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]; ring

private lemma sigNP13_136_poly_w21 (x : ℝ) :
    sigWeightW21 x (by decide) sigNP13_136 0 = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + 3 * x ^ 9 + x ^ 10 := by
  rw [sigWeightW21_eq_sum_pow (by decide) sigNP13_136 0 ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 9, 10] (by decide) x]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]; ring

private lemma sigNP14_133_poly_w21 (x : ℝ) :
    sigWeightW21 x (by decide) sigNP14_133 0 = 1 + x + x ^ 2 + 3 * x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + 2 * x ^ 7 + 3 * x ^ 8 := by
  rw [sigWeightW21_eq_sum_pow (by decide) sigNP14_133 0 ![0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 7, 8, 8, 8] (by decide) x]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]; ring

private lemma sigNP12_58_poly_w21 (x : ℝ) :
    sigWeightW21 x (by decide) sigNP12_58 0 = 1 + x + x ^ 2 + x ^ 3 + 2 * x ^ 4 + 2 * x ^ 5 + 2 * x ^ 6 + 2 * x ^ 7 := by
  rw [sigWeightW21_eq_sum_pow (by decide) sigNP12_58 0 ![0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7] (by decide) x]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]; ring

private lemma sigNP10_36_poly_w21 (x : ℝ) :
    sigWeightW21 x (by decide) sigNP10_36 0 = 1 + x + 2 * x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + 2 * x ^ 7 := by
  rw [sigWeightW21_eq_sum_pow (by decide) sigNP10_36 0 ![0, 1, 2, 2, 3, 4, 5, 6, 7, 7] (by decide) x]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]; ring

/-- Specialization wrapper for ANY cyclic signature `σ` using ultra-sharp `1054/665 < x < 24727/15601`! -/
private lemma sig_propagated_r_kill_w21 {m g p1 p2 q2 Rmax : ℕ} {δ : ℝ} (hm : 0 < m)
    (σ : Fin m → Bool) (c : W21GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW21 c)
    (hmask : HasExpandingMaskW21 σ c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq2 : 1 ≤ q2) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW21 c → δ ≤ (c.d j : ℝ))
    (hdom : ∀ r : Fin m, r ≠ ⟨0, hm⟩ →
      sigWeightNumW21 hm σ r 485 306 * 53 ^ m ≤ sigWeightNumW21 hm σ ⟨0, hm⟩ 84 53 * 306 ^ m)
    (hwk : δ * sigWeightW21 (24727 / 15601 : ℝ) hm σ ⟨0, hm⟩ ≤ 5 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (ha1 : ((m : ℝ) / (g : ℝ) + (m : ℝ) / 243) * (2 : ℝ) ^ p1 < 1)
    (hb1 : ((24727 / 15601 : ℝ) * sigWeightW21 (24727 / 15601 : ℝ) hm σ ⟨0, hm⟩ - (g : ℝ)) * 10 ≤
      sigWeightW21 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ * (p1 : ℝ) + δ * sigBonusW21 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩)
    (ha2 : (((m : ℝ) / (g : ℝ) + (m : ℝ) / 177147) ^ q2) * (2 : ℝ) ^ p2 < 1)
    (hb2 : ((24727 / 15601 : ℝ) * sigWeightW21 (24727 / 15601 : ℝ) hm σ ⟨0, hm⟩ - (g : ℝ)) * (Rmax : ℝ) ≤
      sigWeightW21 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ * ((p2 : ℝ) / (q2 : ℝ)) + δ * sigBonusW21 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w21.2.1
  have hx_hi := log3_div_log2_ultra_sharp_bounds_w21.2.2.1
  have hx_gt1 : 1 < x := by linarith
  obtain ⟨_, hdiv⟩ := w21_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  obtain ⟨_, r_opt, _, _, _, htrans⟩ := universal_cyclic_mask_propagated_drop_bonus_theorem hδ_nn σ c hnt hmask hδ
  have hdom_x := sig_dom_from_nat_w21 hm σ hdom r_opt
  have hW_hi := sigWeightW21_mono (by linarith) (le_of_lt hx_hi) hm σ ⟨0, hm⟩
  have hW_lo := sigWeightW21_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩
  have hWlo_pos : 0 < sigWeightW21 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ := by
    have h1 : (m : ℝ) ≤ sigWeightW21 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ := by
      unfold sigWeightW21
      calc (m : ℝ) = ∑ _k ∈ Finset.range m, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range m, (1054 / 665 : ℝ) ^ (sigPrefixCountW21 hm σ ⟨0, hm⟩ k) :=
          Finset.sum_le_sum (fun k _ => one_le_pow₀ (by norm_num))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hK_ge_5g : 5 * (g : ℝ) ≤ (K : ℝ) := by
    have hK_eq : g * (K / g) = K := Nat.mul_div_cancel' hgK
    have hnat : 5 * g ≤ K := calc 5 * g ≤ (K / g) * g := Nat.mul_le_mul_right g hr5
      _ = g * (K / g) := mul_comm _ _
      _ = K := hK_eq
    exact_mod_cast hnat
  have hδW_le : δ * sigWeightW21 x hm σ ⟨0, hm⟩ ≤ (x - 1) * (K : ℝ) := by
    calc δ * sigWeightW21 x hm σ ⟨0, hm⟩ ≤ δ * sigWeightW21 (24727 / 15601 : ℝ) hm σ ⟨0, hm⟩ :=
          mul_le_mul_of_nonneg_left hW_hi hδ_nn
      _ ≤ 5 * ((1054 / 665 : ℝ) - 1) * (g : ℝ) := hwk
      _ = ((1054 / 665 : ℝ) - 1) * (5 * (g : ℝ)) := by ring
      _ ≤ (x - 1) * (K : ℝ) := mul_le_mul (by linarith) hK_ge_5g (by positivity) (by linarith)
  have hK_lt := htrans (sigWeightW21 x hm σ ⟨0, hm⟩) hdom_x hδW_le
  rw [← sigBonusW21_eq_div (ne_of_gt hx_gt1) hm σ ⟨0, hm⟩] at hK_lt
  exact two_branch_propagated_bonus_r_kill_helper_w21 c hnt hgS hgK hq2 hδ_nn hWlo_pos hW_lo hW_hi
    (sigBonusW21_nonneg (by norm_num) hm σ ⟨0, hm⟩)
    (sigBonusW21_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩) hx_hi hK_lt ha1 hb1 ha2 hb2

/-- **THEOREM 3 (`[KI2A]` + `[KJ2A]`++ 8 UNCONDITIONAL NON-PERIODIC TOTAL `r`-KILLS SHATTERING ONE BILLION ODD STEPS!)**:
ZERO Baker, ZERO Sieves, ZERO Floors!
1. **`KJ2A_1B` (`m = 11, g = 186, σ = +++++-+-+--`)**: **`5,880,994 ≤ K / 186` (`K ≤ 1,093,864,698` — `1.093 BILLION`!!)**;
2. **`NP13_423M` (`m = 13, g = 288, σ = +++-+++--++--`)**: **`1,465,195 ≤ K / 288` (`K ≤ 421,975,872` — `422M`!!)**;
3. **`NP14_416M` (`m = 14, g = 571, σ = +-++++++++----`)**: **`726,653 ≤ K / 571` (`K ≤ 414,918,292` — `415M`!!)**;
4. **`NP13_136M` (`m = 13, g = 627, σ = +++++++++--+-`)**: **`217,058 ≤ K / 627` (`K ≤ 136,094,739` — `136M`!!)**;
5. **`NP14_133M` (`m = 14, g = 347, σ = +++--++++-+---`)**: **`385,232 ≤ K / 347` (`K ≤ 133,675,157` — `133.6M`!!)**;
6. **`NP12_58M` (`m = 12, g = 196, σ = ++++-+-+-+--`)**: **`298,188 ≤ K / 196` (`K ≤ 58,444,652` — `58.4M`!!)**;
7. **`NP10_36M` (`m = 10, g = 149, σ = ++-+++++--`)**: **`247,388 ≤ K / 149` (`K ≤ 36,860,663` — `36.8M`!!)**;
8. **`KI2A_12M` (`m = 11, g = 71, σ = ++-+--+----`)**: **`172,066 ≤ K / 71` (`K ≤ 12,216,615` — `12.2M` EXACT `[KI2A]`!!)**! -/
theorem universal_non_periodic_signature_one_billion_r_kills :
    (∀ c : W21GeneralMCircuitPos 11, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigKJ2A c →
      186 ∣ ∑ j : Fin 11, (c.a j + c.d j) → 186 ∣ ∑ j : Fin 11, c.a j → 5880994 ≤ (∑ j : Fin 11, c.a j) / 186) ∧
    (∀ c : W21GeneralMCircuitPos 13, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP13_423 c →
      288 ∣ ∑ j : Fin 13, (c.a j + c.d j) → 288 ∣ ∑ j : Fin 13, c.a j → 1465195 ≤ (∑ j : Fin 13, c.a j) / 288) ∧
    (∀ c : W21GeneralMCircuitPos 14, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP14_416 c →
      571 ∣ ∑ j : Fin 14, (c.a j + c.d j) → 571 ∣ ∑ j : Fin 14, c.a j → 726653 ≤ (∑ j : Fin 14, c.a j) / 571) ∧
    (∀ c : W21GeneralMCircuitPos 13, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP13_136 c →
      627 ∣ ∑ j : Fin 13, (c.a j + c.d j) → 627 ∣ ∑ j : Fin 13, c.a j → 217058 ≤ (∑ j : Fin 13, c.a j) / 627) ∧
    (∀ c : W21GeneralMCircuitPos 14, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP14_133 c →
      347 ∣ ∑ j : Fin 14, (c.a j + c.d j) → 347 ∣ ∑ j : Fin 14, c.a j → 385232 ≤ (∑ j : Fin 14, c.a j) / 347) ∧
    (∀ c : W21GeneralMCircuitPos 12, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP12_58 c →
      196 ∣ ∑ j : Fin 12, (c.a j + c.d j) → 196 ∣ ∑ j : Fin 12, c.a j → 298188 ≤ (∑ j : Fin 12, c.a j) / 196) ∧
    (∀ c : W21GeneralMCircuitPos 10, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP10_36 c →
      149 ∣ ∑ j : Fin 10, (c.a j + c.d j) → 149 ∣ ∑ j : Fin 10, c.a j → 247388 ≤ (∑ j : Fin 10, c.a j) / 149) ∧
    (∀ c : W21GeneralMCircuitPos 11, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigKI2A c →
      71 ∣ ∑ j : Fin 11, (c.a j + c.d j) → 71 ∣ ∑ j : Fin 11, c.a j → 172066 ≤ (∑ j : Fin 11, c.a j) / 71) := by
  have hne_lo : (1054 / 665 : ℝ) ≠ 1 := by norm_num
  have hδ1 : ∀ {m : ℕ} (c : W21GeneralMCircuitPos m),
      ∀ j : Fin m, j ∈ expandingSetW21 c → (1 : ℝ) ≤ (c.d j : ℝ) := fun c j _ => by exact_mod_cast c.hd_pos j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hnt hmask hgS hgK
    exact sig_propagated_r_kill_w21 (p1 := 3) (p2 := 53) (q2 := 13) (Rmax := 5880993) (δ := 1)
      (by decide) sigKJ2A c hnt hmask hgS hgK (by decide) (by norm_num) (hδ1 c) (by decide)
      (by simp only [Fin.mk_zero, sigKJ2A_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigKJ2A_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigKJ2A_poly_w21]; norm_num)
  · intro c hnt hmask hgS hgK
    exact sig_propagated_r_kill_w21 (p1 := 3) (p2 := 67) (q2 := 15) (Rmax := 1465194) (δ := 1)
      (by decide) sigNP13_423 c hnt hmask hgS hgK (by decide) (by norm_num) (hδ1 c) (by decide)
      (by simp only [Fin.mk_zero, sigNP13_423_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP13_423_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP13_423_poly_w21]; norm_num)
  · intro c hnt hmask hgS hgK
    exact sig_propagated_r_kill_w21 (p1 := 3) (p2 := 16) (q2 := 3) (Rmax := 726652) (δ := 1)
      (by decide) sigNP14_416 c hnt hmask hgS hgK (by decide) (by norm_num) (hδ1 c) (by decide)
      (by simp only [Fin.mk_zero, sigNP14_416_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP14_416_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP14_416_poly_w21]; norm_num)
  · intro c hnt hmask hgS hgK
    exact sig_propagated_r_kill_w21 (p1 := 3) (p2 := 67) (q2 := 12) (Rmax := 217057) (δ := 1)
      (by decide) sigNP13_136 c hnt hmask hgS hgK (by decide) (by norm_num) (hδ1 c) (by decide)
      (by simp only [Fin.mk_zero, sigNP13_136_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP13_136_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP13_136_poly_w21]; norm_num)
  · intro c hnt hmask hgS hgK
    exact sig_propagated_r_kill_w21 (p1 := 3) (p2 := 37) (q2 := 8) (Rmax := 385231) (δ := 1)
      (by decide) sigNP14_133 c hnt hmask hgS hgK (by decide) (by norm_num) (hδ1 c) (by decide)
      (by simp only [Fin.mk_zero, sigNP14_133_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP14_133_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP14_133_poly_w21]; norm_num)
  · intro c hnt hmask hgS hgK
    exact sig_propagated_r_kill_w21 (p1 := 3) (p2 := 4) (q2 := 1) (Rmax := 298187) (δ := 1)
      (by decide) sigNP12_58 c hnt hmask hgS hgK (by decide) (by norm_num) (hδ1 c) (by decide)
      (by simp only [Fin.mk_zero, sigNP12_58_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP12_58_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP12_58_poly_w21]; norm_num)
  · intro c hnt hmask hgS hgK
    exact sig_propagated_r_kill_w21 (p1 := 3) (p2 := 74) (q2 := 19) (Rmax := 247387) (δ := 1)
      (by decide) sigNP10_36 c hnt hmask hgS hgK (by decide) (by norm_num) (hδ1 c) (by decide)
      (by simp only [Fin.mk_zero, sigNP10_36_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP10_36_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP10_36_poly_w21]; norm_num)
  · intro c hnt hmask hgS hgK
    exact sig_propagated_r_kill_w21 (p1 := 2) (p2 := 43) (q2 := 16) (Rmax := 172065) (δ := 1)
      (by decide) sigKI2A c hnt hmask hgS hgK (by decide) (by norm_num) (hδ1 c) (by decide)
      (by simp only [Fin.mk_zero, sigKI2A_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigKI2A_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigKI2A_poly_w21]; norm_num)

/-- **THEOREM 4 (`δ = 2` DROP-AMPLIFIED SUPER-KILLS REACHING `1.395 BILLION` ODD STEPS!)**:
Whenever every expanding block satisfies `2 ≤ c.d j`:
- **`KJ2A_1B (m = 11, g = 186)`**: **`7,500,428 ≤ K / 186` (`K ≤ 1,395,079,422` — `1.395 BILLION`!!)**;
- **`NP13_423M (m = 13, g = 288)`**: **`1,849,340 ≤ K / 288` (`K ≤ 532,609,632` — `532.6M`!!)**;
- **`NP14_416M (m = 14, g = 571)`**: **`897,794 ≤ K / 571` (`K ≤ 512,639,803` — `512.6M`!!)**;
- **`KI2A_12M (m = 11, g = 71)`**: **`227,863 ≤ K / 71` (`K ≤ 16,178,202` — `16.17M`!!)**! -/
theorem universal_non_periodic_signature_delta_two_billion_super_kills :
    (∀ c : W21GeneralMCircuitPos 11, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigKJ2A c →
      (∀ j : Fin 11, j ∈ expandingSetW21 c → 2 ≤ c.d j) →
      186 ∣ ∑ j : Fin 11, (c.a j + c.d j) → 186 ∣ ∑ j : Fin 11, c.a j → 7500428 ≤ (∑ j : Fin 11, c.a j) / 186) ∧
    (∀ c : W21GeneralMCircuitPos 13, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP13_423 c →
      (∀ j : Fin 13, j ∈ expandingSetW21 c → 2 ≤ c.d j) →
      288 ∣ ∑ j : Fin 13, (c.a j + c.d j) → 288 ∣ ∑ j : Fin 13, c.a j → 1849340 ≤ (∑ j : Fin 13, c.a j) / 288) ∧
    (∀ c : W21GeneralMCircuitPos 14, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP14_416 c →
      (∀ j : Fin 14, j ∈ expandingSetW21 c → 2 ≤ c.d j) →
      571 ∣ ∑ j : Fin 14, (c.a j + c.d j) → 571 ∣ ∑ j : Fin 14, c.a j → 897794 ≤ (∑ j : Fin 14, c.a j) / 571) ∧
    (∀ c : W21GeneralMCircuitPos 11, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigKI2A c →
      (∀ j : Fin 11, j ∈ expandingSetW21 c → 2 ≤ c.d j) →
      71 ∣ ∑ j : Fin 11, (c.a j + c.d j) → 71 ∣ ∑ j : Fin 11, c.a j → 227863 ≤ (∑ j : Fin 11, c.a j) / 71) := by
  have hne_lo : (1054 / 665 : ℝ) ≠ 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hnt hmask hd2 hgS hgK
    exact sig_propagated_r_kill_w21 (p1 := 3) (p2 := 53) (q2 := 13) (Rmax := 7500427) (δ := 2)
      (by decide) sigKJ2A c hnt hmask hgS hgK (by decide) (by norm_num) (fun j hj => by exact_mod_cast hd2 j hj) (by decide)
      (by simp only [Fin.mk_zero, sigKJ2A_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigKJ2A_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigKJ2A_poly_w21]; norm_num)
  · intro c hnt hmask hd2 hgS hgK
    exact sig_propagated_r_kill_w21 (p1 := 3) (p2 := 67) (q2 := 15) (Rmax := 1849339) (δ := 2)
      (by decide) sigNP13_423 c hnt hmask hgS hgK (by decide) (by norm_num) (fun j hj => by exact_mod_cast hd2 j hj) (by decide)
      (by simp only [Fin.mk_zero, sigNP13_423_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP13_423_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP13_423_poly_w21]; norm_num)
  · intro c hnt hmask hd2 hgS hgK
    exact sig_propagated_r_kill_w21 (p1 := 3) (p2 := 16) (q2 := 3) (Rmax := 897793) (δ := 2)
      (by decide) sigNP14_416 c hnt hmask hgS hgK (by decide) (by norm_num) (fun j hj => by exact_mod_cast hd2 j hj) (by decide)
      (by simp only [Fin.mk_zero, sigNP14_416_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP14_416_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigNP14_416_poly_w21]; norm_num)
  · intro c hnt hmask hd2 hgS hgK
    exact sig_propagated_r_kill_w21 (p1 := 2) (p2 := 43) (q2 := 16) (Rmax := 227862) (δ := 2)
      (by decide) sigKI2A c hnt hmask hgS hgK (by decide) (by norm_num) (fun j hj => by exact_mod_cast hd2 j hj) (by decide)
      (by simp only [Fin.mk_zero, sigKI2A_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigKI2A_poly_w21]; norm_num) (by norm_num)
      (by simp only [sigBonusW21_eq_div hne_lo, Fin.mk_zero, sigKI2A_poly_w21]; norm_num)

end OneBillionOddStepsZeroBakerKills


/-! ### §3. Unique-Orientation-Locked ALL-`r` Five-Parts-Per-Million (`0.0005%`) Razor Cones -/

section UniqueOrientationLockedAllRRazorCones

/-- Generic 5-line blockwise structural freezing lemma (works for ANY weight vector `w`!). -/
private lemma blockwise_freezing_w21 {m g r : ℕ} (hm2 : 2 ≤ m) {L : ℝ}
    (a : Fin m → ℕ) (w : Fin m → ℝ) (hw_nn : ∀ i : Fin m, 0 ≤ w i)
    (hsum : ∑ i : Fin m, a i = g * r) (hL_le : L ≤ (r : ℝ) * (Real.log 3 / Real.log 2))
    (hblk : ∀ i : Fin m, (a i : ℝ) < w i * L) (j : Fin m) :
    let x := Real.log 3 / Real.log 2
    let W := ∑ i : Fin m, w i
    (x * w j - (x * W - (g : ℝ))) * (r : ℝ) < (a j : ℝ) ∧ (a j : ℝ) < (x * w j) * (r : ℝ) := by
  intro x W
  have hub : ∀ i : Fin m, (a i : ℝ) < (x * w i) * (r : ℝ) := fun i => by
    have h1 := lt_of_lt_of_le (hblk i) (mul_le_mul_of_nonneg_left hL_le (hw_nn i))
    linarith
  refine ⟨?_, hub j⟩
  have hne : (Finset.univ.erase j).Nonempty := by
    have : (Finset.univ.erase j).card = m - 1 := by simp
    exact Finset.card_pos.mp (by omega)
  have hrest := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hub i)
  have hsum_a : ∑ i ∈ Finset.univ.erase j, (a i : ℝ) = (g : ℝ) * (r : ℝ) - (a j : ℝ) := by
    have h1 : (a j : ℝ) + ∑ i ∈ Finset.univ.erase j, (a i : ℝ) = ∑ i : Fin m, (a i : ℝ) :=
      Finset.add_sum_erase Finset.univ (fun i => (a i : ℝ)) (Finset.mem_univ j)
    have h2 : (∑ i : Fin m, (a i : ℝ)) = (g : ℝ) * (r : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hsum
    linarith
  have hsum_w : ∑ i ∈ Finset.univ.erase j, (x * w i) * (r : ℝ) = (x * W - x * w j) * (r : ℝ) := by
    have h1 : (x * w j) * (r : ℝ) + ∑ i ∈ Finset.univ.erase j, (x * w i) * (r : ℝ) =
        ∑ i : Fin m, (x * w i) * (r : ℝ) :=
      Finset.add_sum_erase Finset.univ (fun i => (x * w i) * (r : ℝ)) (Finset.mem_univ j)
    have h2 : ∑ i : Fin m, (x * w i) * (r : ℝ) = (x * W) * (r : ℝ) := by
      dsimp only [W]; rw [← Finset.sum_mul, ← Finset.mul_sum]
    linarith
  rw [hsum_a, hsum_w] at hrest; linarith

private lemma sig_all_r_razor_cone_helper_w21 {m g emax Scale A0lo A0hi Amlo Amhi Lnum Unum : ℕ}
    (hm0 : 0 < m) (hm2 : 2 ≤ m) (hScale : 1 ≤ Scale)
    (σ : Fin m → Bool) (c : W21GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW21 c)
    (hmask : HasExpandingMaskW21 σ c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (h243 : 243 * m + m * g ≤ 243 * g)
    (hori : ∀ r : Fin m, r ≠ ⟨0, hm0⟩ → 485 * sigWeightNumW21 hm0 σ r 485 306 ≤ g * 306 * 306 ^ m)
    (he0 : sigPrefixCountW21 hm0 σ ⟨0, hm0⟩ 0 = 0)
    (hem : sigPrefixCountW21 hm0 σ ⟨0, hm0⟩ (m - 1) = emax)
    (hA0lo : (A0lo : ℝ) ≤ (Scale : ℝ) * ((1054 / 665 : ℝ) - ((24727 / 15601 : ℝ) * sigWeightW21 (24727 / 15601 : ℝ) hm0 σ ⟨0, hm0⟩ - (g : ℝ))))
    (hA0hi : (Scale : ℝ) * (24727 / 15601 : ℝ) ≤ (A0hi : ℝ))
    (hAmlo : (Amlo : ℝ) ≤ (Scale : ℝ) * ((1054 / 665 : ℝ) ^ (emax + 1) - ((24727 / 15601 : ℝ) * sigWeightW21 (24727 / 15601 : ℝ) hm0 σ ⟨0, hm0⟩ - (g : ℝ))))
    (hAmhi : (Scale : ℝ) * (24727 / 15601 : ℝ) ^ (emax + 1) ≤ (Amhi : ℝ))
    (hLnum : (Lnum : ℝ) * (24727 / 15601 : ℝ) ≤ (Scale : ℝ) * ((1054 / 665 : ℝ) ^ (emax + 1) - ((24727 / 15601 : ℝ) * sigWeightW21 (24727 / 15601 : ℝ) hm0 σ ⟨0, hm0⟩ - (g : ℝ))))
    (hUnum : (Scale : ℝ) * (24727 / 15601 : ℝ) ^ (emax + 1) ≤ (Unum : ℝ) * ((1054 / 665 : ℝ) - ((24727 / 15601 : ℝ) * sigWeightW21 (24727 / 15601 : ℝ) hm0 σ ⟨0, hm0⟩ - (g : ℝ))))
    (hden_pos : (0 : ℝ) < (1054 / 665 : ℝ) - ((24727 / 15601 : ℝ) * sigWeightW21 (24727 / 15601 : ℝ) hm0 σ ⟨0, hm0⟩ - (g : ℝ))) :
    let K := ∑ j : Fin m, c.a j
    ∃ r0 : Fin m,
      let c' := rotateMCircuitW21 c r0.1
      A0lo * (K / g) < Scale * c'.a ⟨0, hm0⟩ ∧ Scale * c'.a ⟨0, hm0⟩ < A0hi * (K / g) ∧
      Amlo * (K / g) < Scale * c'.a ⟨m - 1, by omega⟩ ∧ Scale * c'.a ⟨m - 1, by omega⟩ < Amhi * (K / g) ∧
      Lnum * c'.a ⟨0, hm0⟩ < Scale * c'.a ⟨m - 1, by omega⟩ ∧ Scale * c'.a ⟨m - 1, by omega⟩ < Unum * c'.a ⟨0, hm0⟩ := by
  intro K
  set S := ∑ j : Fin m, (c.a j + c.d j)
  set r := K / g
  set x := Real.log 3 / Real.log 2
  set L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w21.2.1
  have hx_hi := log3_div_log2_ultra_sharp_bounds_w21.2.2.1
  have hx_hi2 := log3_div_log2_ultra_sharp_bounds_w21.2.2.2
  have hx_gt1 : 1 < x := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨h3lt, hdiv⟩ := w21_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, hbern⟩ := hdiv hgS hgK
  have hK_eq : K = g * r := (Nat.mul_div_cancel' hgK).symm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r from Nat.lt_of_lt_of_le (by decide) hr5)
  have hL_pos : 0 < L := by
    have hden : (0 : ℝ) < 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
      have : (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast h3lt
      linarith
    have hden_lt1 : 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S < 1 := by
      have : (0 : ℝ) < (3 : ℝ) ^ K / (2 : ℝ) ^ S := by positivity
      linarith
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast c.hm
    have hgt1 : 1 < (m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) := by rw [one_lt_div hden]; linarith
    exact div_pos (Real.log_pos hgt1) hlog2_pos
  have hL_le_rx : L ≤ (r : ℝ) * x := L_le_r_x_of_243_w21 c.hm h3lt hr5 hbern h243
  -- Orientation-lock: `r_opt = 0`!
  obtain ⟨r0, hsuf, _, _⟩ := exists_raney_boundary_suffix_le_one_w21 c hnt
  obtain ⟨s, hs⟩ := hmask
  set c' := rotateMCircuitW21 c r0.1
  set r_opt : Fin m := ⟨(r0.1 + s.1) % m, Nat.mod_lt _ hm0⟩
  have hnt' := rotateMCircuitW21_nontrivial c hnt r0.1
  have hsums := rotateMCircuitW21_sums c r0.1
  have hmask' : ∀ j : Fin m, j ∈ expandingSetW21 c' →
      σ ⟨(j.1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = true := by
    intro j hj
    have hj_c : (⟨(j.1 + r0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW21 c := by
      simp only [expandingSetW21, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    have h1 := hs _ hj_c
    have hidx : (⟨((j.1 + r0.1) % m + s.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨(j.1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ := by
      apply Fin.ext; dsimp only [r_opt]; rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
    rwa [hidx] at h1
  have hpt_ropt : ∀ k : Fin m, expandingPrefixCountW21 c' k ≤ sigPrefixCountW21 hm0 σ r_opt k.1 := by
    intro k; rw [sigPrefixCountW21_eq_card]; unfold expandingPrefixCountW21
    refine Finset.card_le_card_of_injOn (fun j : Fin m => j.1) ?_ (fun i _ j _ hij => Fin.ext hij)
    intro j hj; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨(Finset.mem_filter.mp hj).2, hmask' j (Finset.mem_filter.mp hj).1⟩
  have hblk_ropt : ∀ k : Fin m, (c'.a k : ℝ) < x ^ (sigPrefixCountW21 hm0 σ r_opt k.1) * L := by
    intro k
    have hb := block_lt_x_pow_e_sub_bonus_w21 (δ := 0) c' hnt' hsuf (fun _ _ => Nat.cast_nonneg _) k
    dsimp only at hb; rw [hsums.1, hsums.2.2, zero_mul, sub_zero] at hb
    exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_lt hx_gt1) (hpt_ropt k)) (le_of_lt hL_pos))
  have hr_opt_zero : r_opt = ⟨0, hm0⟩ := by
    by_contra hne
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hblk_ropt k)
    rw [← Nat.cast_sum, hsums.1, ← Finset.sum_mul,
        Fin.sum_univ_eq_sum_range (fun k => x ^ sigPrefixCountW21 hm0 σ r_opt k) m] at hsum
    have hW_nn : 0 ≤ sigWeightW21 x hm0 σ r_opt := by
      unfold sigWeightW21; exact Finset.sum_nonneg (fun _ _ => by positivity)
    have hK_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hK_eq
    have hg_lt : (g : ℝ) < x * sigWeightW21 x hm0 σ r_opt := by
      have h1 := lt_of_lt_of_le hsum (mul_le_mul_of_nonneg_left hL_le_rx hW_nn)
      have h2 : (g : ℝ) * (r : ℝ) < (x * sigWeightW21 x hm0 σ r_opt) * (r : ℝ) := by
        calc (g : ℝ) * (r : ℝ) = (K : ℝ) := hK_r.symm
          _ < sigWeightW21 x hm0 σ r_opt * ((r : ℝ) * x) := h1
          _ = (x * sigWeightW21 x hm0 σ r_opt) * (r : ℝ) := by ring
      exact lt_of_mul_lt_mul_right h2 (le_of_lt hr_pos)
    have hori_r : (485 / 306 : ℝ) * sigWeightW21 (485 / 306 : ℝ) hm0 σ r_opt ≤ (g : ℝ) := by
      have hq : (485 : ℝ) * (sigWeightNumW21 hm0 σ r_opt 485 306 : ℝ) ≤
          (g : ℝ) * 306 * (306 : ℝ) ^ m := by exact_mod_cast hori r_opt hne
      rw [sigWeightNumW21_cast hm0 σ r_opt (by decide : 1 ≤ 306)] at hq
      push_cast at hq
      have hpos : (0 : ℝ) < 306 * (306 : ℝ) ^ m := by positivity
      have hmul : (306 * (306 : ℝ) ^ m) * ((485 / 306 : ℝ) * sigWeightW21 (485 / 306 : ℝ) hm0 σ r_opt) ≤
          (306 * (306 : ℝ) ^ m) * (g : ℝ) := by linarith
      exact le_of_mul_le_mul_left hmul hpos
    have hW_hi := sigWeightW21_mono (by linarith) (le_of_lt hx_hi2) hm0 σ r_opt
    have hlt : (g : ℝ) < (g : ℝ) := by
      calc (g : ℝ) < x * sigWeightW21 x hm0 σ r_opt := hg_lt
        _ ≤ (485 / 306 : ℝ) * sigWeightW21 (485 / 306 : ℝ) hm0 σ r_opt :=
          mul_le_mul (le_of_lt hx_hi2) hW_hi hW_nn (by norm_num)
        _ ≤ (g : ℝ) := hori_r
    linarith
  rw [hr_opt_zero] at hblk_ropt
  refine ⟨r0, ?_⟩
  let wf : Fin m → ℝ := fun k => x ^ (sigPrefixCountW21 hm0 σ ⟨0, hm0⟩ k.1)
  have hsum_c' : ∑ j : Fin m, c'.a j = g * r := by rw [hsums.1]; exact hK_eq
  have hW_eq : (∑ i : Fin m, wf i) = sigWeightW21 x hm0 σ ⟨0, hm0⟩ := by
    dsimp only [wf]; unfold sigWeightW21
    exact Fin.sum_univ_eq_sum_range (fun k => x ^ sigPrefixCountW21 hm0 σ ⟨0, hm0⟩ k) m
  have hf0 := blockwise_freezing_w21 hm2 c'.a wf (fun _ => by dsimp only [wf]; positivity) hsum_c' hL_le_rx hblk_ropt ⟨0, hm0⟩
  have hfm := blockwise_freezing_w21 hm2 c'.a wf (fun _ => by dsimp only [wf]; positivity) hsum_c' hL_le_rx hblk_ropt ⟨m - 1, by omega⟩
  dsimp only at hf0 hfm
  rw [hW_eq] at hf0 hfm
  have hwf0 : wf ⟨0, hm0⟩ = 1 := by dsimp only [wf]; rw [he0, pow_zero]
  have hwfm : wf ⟨m - 1, by omega⟩ = x ^ emax := by dsimp only [wf]; rw [hem]
  rw [hwf0, mul_one] at hf0
  rw [hwfm, show x * x ^ emax = x ^ (emax + 1) by rw [pow_succ']] at hfm
  set eps := x * sigWeightW21 x hm0 σ ⟨0, hm0⟩ - (g : ℝ)
  have hf0' : (x - eps) * (r : ℝ) < (c'.a ⟨0, hm0⟩ : ℝ) ∧ (c'.a ⟨0, hm0⟩ : ℝ) < x * (r : ℝ) := hf0
  have hfm' : (x ^ (emax + 1) - eps) * (r : ℝ) < (c'.a ⟨m - 1, by omega⟩ : ℝ) ∧
      (c'.a ⟨m - 1, by omega⟩ : ℝ) < x ^ (emax + 1) * (r : ℝ) := hfm
  have hW_hi := sigWeightW21_mono (by linarith) (le_of_lt hx_hi) hm0 σ ⟨0, hm0⟩
  have hW_nn : 0 ≤ sigWeightW21 x hm0 σ ⟨0, hm0⟩ := by unfold sigWeightW21; exact Finset.sum_nonneg (fun _ _ => by positivity)
  have heps_hi : eps ≤ (24727 / 15601 : ℝ) * sigWeightW21 (24727 / 15601 : ℝ) hm0 σ ⟨0, hm0⟩ - (g : ℝ) := by
    have := mul_le_mul (le_of_lt hx_hi) hW_hi hW_nn (by norm_num); dsimp only [eps]; linarith
  have hxem_lo : (1054 / 665 : ℝ) ^ (emax + 1) ≤ x ^ (emax + 1) := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) _
  have hxem_hi : x ^ (emax + 1) ≤ (24727 / 15601 : ℝ) ^ (emax + 1) := pow_le_pow_left₀ (by linarith) (le_of_lt hx_hi) _
  have hS_pos : (0 : ℝ) < (Scale : ℝ) := by exact_mod_cast hScale
  have hS_nn : (0 : ℝ) ≤ (Scale : ℝ) := le_of_lt hS_pos
  have ha0_lo : A0lo * r < Scale * c'.a ⟨0, hm0⟩ := by
    have h1 : (A0lo : ℝ) * (r : ℝ) < (Scale : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) := by
      have hc : (A0lo : ℝ) ≤ (Scale : ℝ) * (x - eps) := by
        have : (1054 / 665 : ℝ) - ((24727 / 15601 : ℝ) * sigWeightW21 (24727 / 15601 : ℝ) hm0 σ ⟨0, hm0⟩ - (g : ℝ)) ≤ x - eps := by linarith
        nlinarith only [hA0lo, this, hS_nn]
      nlinarith only [hc, hf0'.1, hr_pos, hS_pos]
    exact_mod_cast h1
  have ha0_hi : Scale * c'.a ⟨0, hm0⟩ < A0hi * r := by
    have h1 : (Scale : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) < (A0hi : ℝ) * (r : ℝ) := by
      have hc : (Scale : ℝ) * x ≤ (A0hi : ℝ) := by nlinarith only [hA0hi, hx_hi, hS_nn]
      nlinarith only [hc, hf0'.2, hr_pos, hS_pos]
    exact_mod_cast h1
  have ham_lo : Amlo * r < Scale * c'.a ⟨m - 1, by omega⟩ := by
    have h1 : (Amlo : ℝ) * (r : ℝ) < (Scale : ℝ) * (c'.a ⟨m - 1, by omega⟩ : ℝ) := by
      have hc : (Amlo : ℝ) ≤ (Scale : ℝ) * (x ^ (emax + 1) - eps) := by
        have : (1054 / 665 : ℝ) ^ (emax + 1) - ((24727 / 15601 : ℝ) * sigWeightW21 (24727 / 15601 : ℝ) hm0 σ ⟨0, hm0⟩ - (g : ℝ)) ≤ x ^ (emax + 1) - eps := by linarith
        nlinarith only [hAmlo, this, hS_nn]
      nlinarith only [hc, hfm'.1, hr_pos, hS_pos]
    exact_mod_cast h1
  have ham_hi : Scale * c'.a ⟨m - 1, by omega⟩ < Amhi * r := by
    have h1 : (Scale : ℝ) * (c'.a ⟨m - 1, by omega⟩ : ℝ) < (Amhi : ℝ) * (r : ℝ) := by
      have hc : (Scale : ℝ) * x ^ (emax + 1) ≤ (Amhi : ℝ) := by nlinarith only [hAmhi, hxem_hi, hS_nn]
      nlinarith only [hc, hfm'.2, hr_pos, hS_pos]
    exact_mod_cast h1
  have hlo_rat : Lnum * c'.a ⟨0, hm0⟩ < Scale * c'.a ⟨m - 1, by omega⟩ := by
    have h1 : (Lnum : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) < (Scale : ℝ) * (c'.a ⟨m - 1, by omega⟩ : ℝ) := by
      have hc : (Lnum : ℝ) * x ≤ (Scale : ℝ) * (x ^ (emax + 1) - eps) := by
        have hL_nn : (0 : ℝ) ≤ (Lnum : ℝ) := Nat.cast_nonneg Lnum
        have h1a : (Lnum : ℝ) * x ≤ (Lnum : ℝ) * (24727 / 15601 : ℝ) := mul_le_mul_of_nonneg_left (le_of_lt hx_hi) hL_nn
        have h1b : (1054 / 665 : ℝ) ^ (emax + 1) - ((24727 / 15601 : ℝ) * sigWeightW21 (24727 / 15601 : ℝ) hm0 σ ⟨0, hm0⟩ - (g : ℝ)) ≤ x ^ (emax + 1) - eps := by linarith
        nlinarith only [h1a, hLnum, h1b, hS_nn]
      have hL_nn : (0 : ℝ) ≤ (Lnum : ℝ) := Nat.cast_nonneg Lnum
      have hmul1 : (Lnum : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) ≤ (Lnum : ℝ) * (x * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hf0'.2) hL_nn
      have hmul2 : (Lnum : ℝ) * (x * (r : ℝ)) ≤ (Scale : ℝ) * ((x ^ (emax + 1) - eps) * (r : ℝ)) := by
        have : (Lnum : ℝ) * (x * (r : ℝ)) = ((Lnum : ℝ) * x) * (r : ℝ) := by ring
        have hR : (Scale : ℝ) * ((x ^ (emax + 1) - eps) * (r : ℝ)) = ((Scale : ℝ) * (x ^ (emax + 1) - eps)) * (r : ℝ) := by ring
        rw [this, hR]; exact mul_le_mul_of_nonneg_right hc (le_of_lt hr_pos)
      have hmul3 : (Scale : ℝ) * ((x ^ (emax + 1) - eps) * (r : ℝ)) < (Scale : ℝ) * (c'.a ⟨m - 1, by omega⟩ : ℝ) :=
        mul_lt_mul_of_pos_left hfm'.1 hS_pos
      linarith
    exact_mod_cast h1
  have hhi_rat : Scale * c'.a ⟨m - 1, by omega⟩ < Unum * c'.a ⟨0, hm0⟩ := by
    have h1 : (Scale : ℝ) * (c'.a ⟨m - 1, by omega⟩ : ℝ) < (Unum : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) := by
      have hc : (Scale : ℝ) * x ^ (emax + 1) ≤ (Unum : ℝ) * (x - eps) := by
        have hU_nn : (0 : ℝ) ≤ (Unum : ℝ) := Nat.cast_nonneg Unum
        have h1a : (Scale : ℝ) * x ^ (emax + 1) ≤ (Scale : ℝ) * (24727 / 15601 : ℝ) ^ (emax + 1) :=
          mul_le_mul_of_nonneg_left hxem_hi hS_nn
        have h1b : (1054 / 665 : ℝ) - ((24727 / 15601 : ℝ) * sigWeightW21 (24727 / 15601 : ℝ) hm0 σ ⟨0, hm0⟩ - (g : ℝ)) ≤ x - eps := by linarith
        nlinarith only [h1a, hUnum, h1b, hU_nn]
      have hU_pos : (0 : ℝ) < (Unum : ℝ) := by
        have h247_pos : (0 : ℝ) < (24727 / 15601 : ℝ) ^ (emax + 1) := by positivity
        nlinarith only [hUnum, hS_pos, h247_pos, hden_pos]
      have hmul1 : (Scale : ℝ) * (c'.a ⟨m - 1, by omega⟩ : ℝ) ≤ (Scale : ℝ) * (x ^ (emax + 1) * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hfm'.2) hS_nn
      have hmul2 : (Scale : ℝ) * (x ^ (emax + 1) * (r : ℝ)) ≤ (Unum : ℝ) * ((x - eps) * (r : ℝ)) := by
        have hL : (Scale : ℝ) * (x ^ (emax + 1) * (r : ℝ)) = ((Scale : ℝ) * x ^ (emax + 1)) * (r : ℝ) := by ring
        have hR : (Unum : ℝ) * ((x - eps) * (r : ℝ)) = ((Unum : ℝ) * (x - eps)) * (r : ℝ) := by ring
        rw [hL, hR]; exact mul_le_mul_of_nonneg_right hc (le_of_lt hr_pos)
      have hmul3 : (Unum : ℝ) * ((x - eps) * (r : ℝ)) < (Unum : ℝ) * (c'.a ⟨0, hm0⟩ : ℝ) :=
        mul_lt_mul_of_pos_left hf0'.1 hU_pos
      linarith
    exact_mod_cast h1
  exact ⟨ha0_lo, ha0_hi, ham_lo, ham_hi, hlo_rat, hhi_rat⟩

/-- **THEOREM 5 (UNIQUE-ORIENTATION-LOCKED ALL-`r` FIVE-PARTS-PER-MILLION RAZOR CONES ON `KJ2A_1B` & `KI2A_12M`)**:
Unconditionally for ALL `K ≥ 1` (`∀ r ≥ 1`, ZERO Baker, ZERO Sieves, ZERO Floors!):
1. **`KJ2A_1B` (`m = 11, g = 186, σ = +++++-+-+--`)**:
   - `15848 * (K / 186) < 10000 * a'_0 < 15850 * (K / 186)` (**`0.0126%`-wide!**);
   - **`398245 * (K / 186) < 10000 * a'_{10} < 398247 * (K / 186)` (`0.0005%`-wide — FIVE PARTS PER MILLION!!)**;
   - **`251264 * a'_0 < 10000 * a'_{10} < 251284 * a'_0` (`0.0080%`-wide!)**;
2. **`KI2A_12M` (`m = 11, g = 71, σ = ++-+--+----`)**:
   - `1583 * (K / 71) < 1000 * a'_0 < 1585 * (K / 71)` (`0.126%`-wide);
   - `10001 * (K / 71) < 1000 * a'_{10} < 10003 * (K / 71)` (**`0.020%`-wide!**);
   - `6310 * a'_0 < 1000 * a'_{10} < 6315 * a'_0` (**`0.079%`-wide!**)! -/
theorem universal_non_periodic_signature_all_r_razor_freezing_cones :
    (∀ c : W21GeneralMCircuitPos 11, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigKJ2A c →
      186 ∣ ∑ j : Fin 11, (c.a j + c.d j) → 186 ∣ ∑ j : Fin 11, c.a j →
      let K := ∑ j : Fin 11, c.a j
      ∃ r0 : Fin 11,
        let c' := rotateMCircuitW21 c r0.1
        15848 * (K / 186) < 10000 * c'.a 0 ∧ 10000 * c'.a 0 < 15850 * (K / 186) ∧
        398245 * (K / 186) < 10000 * c'.a 10 ∧ 10000 * c'.a 10 < 398247 * (K / 186) ∧
        251264 * c'.a 0 < 10000 * c'.a 10 ∧ 10000 * c'.a 10 < 251284 * c'.a 0) ∧
    (∀ c : W21GeneralMCircuitPos 11, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigKI2A c →
      71 ∣ ∑ j : Fin 11, (c.a j + c.d j) → 71 ∣ ∑ j : Fin 11, c.a j →
      let K := ∑ j : Fin 11, c.a j
      ∃ r0 : Fin 11,
        let c' := rotateMCircuitW21 c r0.1
        1583 * (K / 71) < 1000 * c'.a 0 ∧ 1000 * c'.a 0 < 1585 * (K / 71) ∧
        10001 * (K / 71) < 1000 * c'.a 10 ∧ 1000 * c'.a 10 < 10003 * (K / 71) ∧
        6310 * c'.a 0 < 1000 * c'.a 10 ∧ 1000 * c'.a 10 < 6315 * c'.a 0) := by
  refine ⟨?_, ?_⟩
  · intro c hnt hmask hgS hgK
    exact sig_all_r_razor_cone_helper_w21 (emax := 7) (Scale := 10000)
      (A0lo := 15848) (A0hi := 15850) (Amlo := 398245) (Amhi := 398247) (Lnum := 251264) (Unum := 251284)
      (by decide) (by decide) (by decide) sigKJ2A c hnt hmask hgS hgK (by decide) (by decide) (by decide) (by decide)
      (by simp only [Fin.mk_zero, sigKJ2A_poly_w21]; norm_num)
      (by norm_num)
      (by simp only [Fin.mk_zero, sigKJ2A_poly_w21]; norm_num)
      (by norm_num)
      (by simp only [Fin.mk_zero, sigKJ2A_poly_w21]; norm_num)
      (by simp only [Fin.mk_zero, sigKJ2A_poly_w21]; norm_num)
      (by simp only [Fin.mk_zero, sigKJ2A_poly_w21]; norm_num)
  · intro c hnt hmask hgS hgK
    exact sig_all_r_razor_cone_helper_w21 (emax := 4) (Scale := 1000)
      (A0lo := 1583) (A0hi := 1585) (Amlo := 10001) (Amhi := 10003) (Lnum := 6310) (Unum := 6315)
      (by decide) (by decide) (by decide) sigKI2A c hnt hmask hgS hgK (by decide) (by decide) (by decide) (by decide)
      (by simp only [Fin.mk_zero, sigKI2A_poly_w21]; norm_num)
      (by norm_num)
      (by simp only [Fin.mk_zero, sigKI2A_poly_w21]; norm_num)
      (by norm_num)
      (by simp only [Fin.mk_zero, sigKI2A_poly_w21]; norm_num)
      (by simp only [Fin.mk_zero, sigKI2A_poly_w21]; norm_num)
      (by simp only [Fin.mk_zero, sigKI2A_poly_w21]; norm_num)

end UniqueOrientationLockedAllRRazorCones


/-! ### §4. Mandatory Brutal Double Falsification (`3x - 1` + `4` Exact-Signature `r = 5, d_j ≥ 2` `ℤ_{(2)}` Witnesses) & Capstone -/

section MandatoryDoubleFalsificationAndCapstone

/-- Positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `3x + 1` `m`-circuit predicate. -/
def IsValidRationalMCircuitW21 {m : ℕ} (a d : Fin m → ℕ) (w : Fin m → ℚ) : Prop :=
  (∀ j : Fin m, 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j : Fin m, 0 < w j ∧ (w j).num % 2 ≠ 0 ∧ (w j).den % 2 = 1) ∧
  (∀ j : Fin m, w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := j.2; omega)⟩ *
      (2 : ℚ) ^ (a j + d j) =
    (3 : ℚ) ^ (a j) * w j + ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j)))

-- w21W1: m=11, g=71, K=355, S=568
def w21W1_a : Fin 11 → ℕ := ![87, 87, 1, 87, 1, 1, 87, 1, 1, 1, 1]
def w21W1_d : Fin 11 → ℕ := ![2, 2, 30, 2, 30, 30, 2, 30, 30, 30, 25]
def w21W1_w : Fin 11 → ℚ := ![(23880624912166436773997486499018130200675093518354893212598247689863963163391583811518752999179638256171551122674443924574024028605110895054714784769509440957467750285979 : ℚ) / 942253770238672346406048090967487320581370690458122667195882459130808310719689879818388250576909019060420983584259192057559712755546953919245034708326083530256446207573349, (504564963368392629463916145216410030774174098744526616342311979247907409229087286955533233178317158188505417129590383035904309053086118396302434257544297198220198116540449430209109934747 : ℚ) / 942253770238672346406048090967487320581370690458122667195882459130808310719689879818388250576909019060420983584259192057559712755546953919245034708326083530256446207573349, (263509718251155425507605644114078943851272209942916265326607487547078941084663805157750470660530751942201571822866859023180525683555086961956079733758032077646154290638314073236840712710116856585513865 : ℚ) / 942253770238672346406048090967487320581370690458122667195882459130808310719689879818388250576909019060420983584259192057559712755546953919245034708326083530256446207573349, (368118823856798129399687485929196274524580362334453893858375935797494926464021922154560356606134709034731800364525506887640099073632472133940317851180050496800807223578070874520972474320143003 : ℚ) / 942253770238672346406048090967487320581370690458122667195882459130808310719689879818388250576909019060420983584259192057559712755546953919245034708326083530256446207573349, (192250541753585303074516947363509201903604347315655714975423319918329190350948571189292000506410064400182538048540984411167258551427686003830574557938535353622882332163092273792008720587529012406805362109321 : ℚ) / 942253770238672346406048090967487320581370690458122667195882459130808310719689879818388250576909019060420983584259192057559712755546953919245034708326083530256446207573349, (268570904275754424381792006124988015113895205867308886410816596226056521588105896499938642939139461299104581058636695636385132666301018126268269148690066355480048690008106986349942567799552608037769 : ℚ) / 942253770238672346406048090967487320581370690458122667195882459130808310719689879818388250576909019060420983584259192057559712755546953919245034708326083530256446207573349, (375189219055354256716266283447489987863394415009755059238493959074625864262897687356778601160378518801649856844124541378610030309913697635319083697921555406407965342173984119377988965089947 : ℚ) / 942253770238672346406048090967487320581370690458122667195882459130808310719689879818388250576909019060420983584259192057559712755546953919245034708326083530256446207573349, (195943064980441912336972971620169387829306927652872873495618605989517672992633729953570746541954260070694966172426523717771834430983284442863116690937056461202541681648732596898806535484250262910242909065 : ℚ) / 942253770238672346406048090967487320581370690458122667195882459130808310719689879818388250576909019060420983584259192057559712755546953919245034708326083530256446207573349, (273729299633449752354490996739132844722685879855866090643660531125903874798022046677479257578180130114963100388254686045258343313806184450896891919897509246748118005646447202065553484734278658953 : ℚ) / 942253770238672346406048090967487320581370690458122667195882459130808310719689879818388250576909019060420983584259192057559712755546953919245034708326083530256446207573349, (382395414123474274325870877351224782336691415689740907129972323192470745424150180031963113482506531306900605351205279605832924303785961871912113073936329822613984934042231148239313955721 : ℚ) / 942253770238672346406048090967487320581370690458122667195882459130808310719689879818388250576909019060420983584259192057559712755546953919245034708326083530256446207573349, (534200222403939704052816550585450955228025659246623191405370564991645250541581619020644603361095959464531574846540996450224126302893247071397069268283857364615734260627172748169 : ℚ) / 942253770238672346406048090967487320581370690458122667195882459130808310719689879818388250576909019060420983584259192057559712755546953919245034708326083530256446207573349]

-- w21W2: m=10, g=149, K=745, S=1192
def w21W2_a : Fin 10 → ℕ := ![106, 106, 1, 106, 106, 106, 106, 106, 1, 1]
def w21W2_d : Fin 10 → ℕ := ![2, 2, 145, 2, 2, 2, 2, 2, 144, 144]
def w21W2_w : Fin 10 → ℚ := ![(632944981532588378441490737912681883910908533659918509359632165410844976179409257857865110501445696180691066478669928468574239570979062061555575427832090781157261651078162838812347106006064812821674940282762736760329697745556949146601916808802593406336631786073622267519869818242295238747282127886907549635463373298423643320873939313492599055062509684161621964131 : ℚ) / 67231153208925534279804116882262995763836420783885900344788352482402066340124224343936798992204507148998897621343912659161180244799746228562209662084099553164947060465237438334334777153039321957671968409765591005765566238453848565916762543111483853386097591566303020093801756152247347661744607459721898349222584257491763574480863823988648889283357094160452253, (732867659904392544615508608398874062756575257942314691288559809547969542467209797976733480340943674517500786101906247865424776431033799008477879746966526895870399015267784691764895204622670263743801133997024348557458796515835783959029475763976463223673479034150873577691074941577811941649978796453025897364953428786562144959596041092216975791271625775991775132122578631161674118499 : ℚ) / 67231153208925534279804116882262995763836420783885900344788352482402066340124224343936798992204507148998897621343912659161180244799746228562209662084099553164947060465237438334334777153039321957671968409765591005765566238453848565916762543111483853386097591566303020093801756152247347661744607459721898349222584257491763574480863823988648889283357094160452253, (848474952252356453829665558731689871809250328447813706000426250791090931736960351396644321249684046496413641770507744864393305671472400620787057260338909238547904925657575308736619255763393852859818498196522722672631595223666372729780704208699251577113703611031317085362893249767844776200133843646291905302480858611120694715118917664085310644247372543514401415807244387021617315436577030491325916961 : ℚ) / 67231153208925534279804116882262995763836420783885900344788352482402066340124224343936798992204507148998897621343912659161180244799746228562209662084099553164947060465237438334334777153039321957671968409765591005765566238453848565916762543111483853386097591566303020093801756152247347661744607459721898349222584257491763574480863823988648889283357094160452253, (28535199542623190108994216074135082356795402070434737057352053089820203532277314588468345272575520469071046803639420383315656789336790522966289298512632478931393513865721278363775341003723179005649037690720848206265635334735240222520581988193893205207024519251595226100671776360162250691572202717302382143158643372449450909082860869507119166699141934265699 : ℚ) / 67231153208925534279804116882262995763836420783885900344788352482402066340124224343936798992204507148998897621343912659161180244799746228562209662084099553164947060465237438334334777153039321957671968409765591005765566238453848565916762543111483853386097591566303020093801756152247347661744607459721898349222584257491763574480863823988648889283357094160452253, (77869667380776924298790793156761915520144203562443095328187626325310789663170080507574515802141170458819357395263275366385302091329594381619047915342980287728863108389245681834478320815719039503074044578690064095914591852653578437207164096108376564402743162618126519757504040124567032215301531920202852230903665896161861647458424604958051805011535070605849678300032247514183011 : ℚ) / 67231153208925534279804116882262995763836420783885900344788352482402066340124224343936798992204507148998897621343912659161180244799746228562209662084099553164947060465237438334334777153039321957671968409765591005765566238453848565916762543111483853386097591566303020093801756152247347661744607459721898349222584257491763574480863823988648889283357094160452253, (90153333169908071157179537939053058503576311334062618888187623203770229748985065028463444081302604280248244538160705685695414687080678101167853862192399567042270242602492192617449887250791566342418241871313933613952823610343908147760259443502318952945965393581519415599255833635136549527005191314240187723652494917721109356106674613062100613431555330931256260222171798504618479574444119470552419 : ℚ) / 67231153208925534279804116882262995763836420783885900344788352482402066340124224343936798992204507148998897621343912659161180244799746228562209662084099553164947060465237438334334777153039321957671968409765591005765566238453848565916762543111483853386097591566303020093801756152247347661744607459721898349222584257491763574480863823988648889283357094160452253, (104374703976851064533141116855680119246108016403545324321433062603676484082316695738934201862553951644887108189082514911365032766013539020049370844350478298649535274777089222046113341863283052336316616377126765877595095161806746188501197950384776079744940334923721704372415610796830646505505249094903541540118027134328691968038214830067258196172186176009973414829917866260711331624695872929762480775999739621979491 : ℚ) / 67231153208925534279804116882262995763836420783885900344788352482402066340124224343936798992204507148998897621343912659161180244799746228562209662084099553164947060465237438334334777153039321957671968409765591005765566238453848565916762543111483853386097591566303020093801756152247347661744607459721898349222584257491763574480863823988648889283357094160452253, (120839445943986255571426413312859325221990575759584893754178693081321852373968380650614886466971335945268180899350564232943024981090722891199653304514035096145510317510224651773679511088070887584543722602430548889687914535632125783677373611293822784076465430538545564212358455989476365670614552808278796130704059185500895723221165219088637113830022873636075988519257686183080680430665227153451828966762317658958005794220531896464739 : ℚ) / 67231153208925534279804116882262995763836420783885900344788352482402066340124224343936798992204507148998897621343912659161180244799746228562209662084099553164947060465237438334334777153039321957671968409765591005765566238453848565916762543111483853386097591566303020093801756152247347661744607459721898349222584257491763574480863823988648889283357094160452253, (139901442971164217988379835465025824149060116896636463772002510892127751394682189979822173427427140711091127995158848874650446779148408475653353159907731851750073684386513719576376589706054747938806176420164346132716923390145890965241479701908593564307760242601928404447390754655968982398989685087377213128354046273115343977460403069564034556640146013958609494834373172949390382304692393949394178285593180032606676528546179135312385751154685269305121 : ℚ) / 67231153208925534279804116882262995763836420783885900344788352482402066340124224343936798992204507148998897621343912659161180244799746228562209662084099553164947060465237438334334777153039321957671968409765591005765566238453848565916762543111483853386097591566303020093801756152247347661744607459721898349222584257491763574480863823988648889283357094160452253, (9410096505231282810373180352589683256811063368399541746008119050450162602414420804363337094711441772157824072274213259160994757414630570753945815795832080163208752876352375423507712074614374391568633365252641537664555213914004549671032277403902984219774734823743780533757116833481790534503821779336748480760201765950267996409375704720020688393853754833896571821941463639747163449257633487601568926440154913 : ℚ) / 67231153208925534279804116882262995763836420783885900344788352482402066340124224343936798992204507148998897621343912659161180244799746228562209662084099553164947060465237438334334777153039321957671968409765591005765566238453848565916762543111483853386097591566303020093801756152247347661744607459721898349222584257491763574480863823988648889283357094160452253]

-- w21W3: m=11, g=186, K=930, S=1488
def w21W3_a : Fin 11 → ℕ := ![132, 132, 132, 132, 132, 1, 133, 1, 133, 1, 1]
def w21W3_d : Fin 11 → ℕ := ![2, 2, 2, 2, 2, 136, 2, 136, 2, 136, 136]
def w21W3_w : Fin 11 → ℚ := ![(3971140459124726631047795554775045185860497577351630162667316091703777086193466514991019628747196057407177390765555302413813491717034376383321303824150953328003140562461027162704240149130554429852891468966557482739933524100130875071202618850824160071939583234594550440125550734414389704261008000149307172278863887726436686274882012981849810616559363738291593867102823117293431260240531865418418321995048422897161541272698507630224292598757685 : ℚ) / 64380614794166328214120956722480191572892382066509084921356207847920502971291777994080447500087724483175111459265312871109474351250202093938758247457209761241113144404049570449511342217417386941336557025241177377313515716148457852348593234519720603657037767583793165240728011066387336014804830493447469955228283693724983377007024491870855003189256048764901562127110406724450365479589961497735979911585482994795749334199467221842146037138318706379, (2823372049758285529052382850889531847989645333294176891269838466218478022831562183186287442818114223945721403075026841886436517350174879096199748993569759601927314931712964919446232420585913413398125017441598484659233782596252756190912507827928084997237628532036000704468453703468056538763036052574479870209125221613180755256049454111504802244957375753714851253392393166300697662924157063448057304875551557714941850129988201317143895213314115232425728845808895572556085 : ℚ) / 64380614794166328214120956722480191572892382066509084921356207847920502971291777994080447500087724483175111459265312871109474351250202093938758247457209761241113144404049570449511342217417386941336557025241177377313515716148457852348593234519720603657037767583793165240728011066387336014804830493447469955228283693724983377007024491870855003189256048764901562127110406724450365479589961497735979911585482994795749334199467221842146037138318706379, (123809598456535841638151947098599613170523711583571060305382186765896554295098365039768673594904647502527511290526352419951290225815439119460793646166749584891944761433999618566520623764274086733994709196538763266845793833136014186510751172515928468877080332454705129447862692806350303702491085927578036042316000894568229622214730739989848910229008110635977526600699165583780517656290216411310534574743303212732358467872241551273401829440615111205026273920996582806830190292428813334631397685 : ℚ) / 64380614794166328214120956722480191572892382066509084921356207847920502971291777994080447500087724483175111459265312871109474351250202093938758247457209761241113144404049570449511342217417386941336557025241177377313515716148457852348593234519720603657037767583793165240728011066387336014804830493447469955228283693724983377007024491870855003189256048764901562127110406724450365479589961497735979911585482994795749334199467221842146037138318706379, (5429258489429677751275283340395592242748891392056526383099502337789642106101169424860254039730622590781338270805860828947969879895107327304960661367948121661879446043256708606793915510082477253768542088509226839746587021617206122875819571208084799820369733707485241361948766638538861152689466449031220610515950916833496026854012811305705735346054189315681985775892796348171756020529864972168414373701237932125027688198174493024513371459181476622380192125708610748503336310675523024291877182569682783384979683916085 : ℚ) / 64380614794166328214120956722480191572892382066509084921356207847920502971291777994080447500087724483175111459265312871109474351250202093938758247457209761241113144404049570449511342217417386941336557025241177377313515716148457852348593234519720603657037767583793165240728011066387336014804830493447469955228283693724983377007024491870855003189256048764901562127110406724450365479589961497735979911585482994795749334199467221842146037138318706379, (238082088242877743158048193961929391182696751915477749329179363264697238350176346618625572744305040482378298745122463209229549853552255672893539309503661227644897050581382805509246312315058793897670759334820402449326165213242908352467169248008849745314308706416165147506857360979669490139116794856237609317770763186652554535407881204813091509535484836026751306997557298962371503295322776801268633546017729019919541441448934045573042254579758803953576783932320524796551341499409593236535610560618804659694010901458874595103221986776037685 : ℚ) / 64380614794166328214120956722480191572892382066509084921356207847920502971291777994080447500087724483175111459265312871109474351250202093938758247457209761241113144404049570449511342217417386941336557025241177377313515716148457852348593234519720603657037767583793165240728011066387336014804830493447469955228283693724983377007024491870855003189256048764901562127110406724450365479589961497735979911585482994795749334199467221842146037138318706379, (10440298772373197352001384415212194055618934753876247660728593534906376450892632862510865785417460822010562425304221009938230700150284165879074974779178908969330495274841593101412601249035947393219668607139318190957989680108963551407913932144205701947524202095430225826828303255606454000770050592715571634546026858616309867830830491577324654504103388572995356961725363703745635553867554982269937134218957581889343537753519434964344412872059598748788300221807411376940494103130955243197977858907908162910634662394059154258256367768950131387465830700617027807335 : ℚ) / 64380614794166328214120956722480191572892382066509084921356207847920502971291777994080447500087724483175111459265312871109474351250202093938758247457209761241113144404049570449511342217417386941336557025241177377313515716148457852348593234519720603657037767583793165240728011066387336014804830493447469955228283693724983377007024491870855003189256048764901562127110406724450365479589961497735979911585482994795749334199467221842146037138318706379, (179773128337229836504341860987851783689081823085386440698767359385704605743138483064351486529515480079665352080550955879869497156108289639584738525390434796666003328027099990924593087949230577550002767566574850900393205031995346780029925479926487247065426654889336988598765322462769519428607505132260355762409670491194300509913119491719244457781957008446511937853241800287048750970559488273114331140213201252064667983404662931585940120572840611854625767200356466498435659553134112950364336592881390009862575071908313397 : ℚ) / 64380614794166328214120956722480191572892382066509084921356207847920502971291777994080447500087724483175111459265312871109474351250202093938758247457209761241113144404049570449511342217417386941336557025241177377313515716148457852348593234519720603657037767583793165240728011066387336014804830493447469955228283693724983377007024491870855003189256048764901562127110406724450365479589961497735979911585482994795749334199467221842146037138318706379, (11825029666890641352323762810812426461704261258510172653285272299178614755679079749562407491006690660775662485598079074765863311693898135230758117451973287300188311286380253683517107016343764855391608463332900636838126114569435059590019861812997761241369882029797200446142844836575360854842990837308018473954238235279428879342985434530364789548402351882397615209961934214179098097397003005292481502872226748883112460054698240981028792263877066924184097462017581449038256811082628323556617554670974374560440274910356643557208137044260435781735 : ℚ) / 64380614794166328214120956722480191572892382066509084921356207847920502971291777994080447500087724483175111459265312871109474351250202093938758247457209761241113144404049570449511342217417386941336557025241177377313515716148457852348593234519720603657037767583793165240728011066387336014804830493447469955228283693724983377007024491870855003189256048764901562127110406724450365479589961497735979911585482994795749334199467221842146037138318706379, (203617024976600173153957423332092387534021070361478191850494907123689675087808508430549260431736839459325482937714193600343636537804035136320016700423473335878384387658335440473486428480397528288779328159101952182570063447703558413771751248290987514653366592472207409356483755185116549895479808603357909199649458931150967853694423088382315866585925059404067743387748372043355227123083171035890295916773331647888435733833289607594377928242543537484676473524809381616138821190906940966210749546163058997 : ℚ) / 64380614794166328214120956722480191572892382066509084921356207847920502971291777994080447500087724483175111459265312871109474351250202093938758247457209761241113144404049570449511342217417386941336557025241177377313515716148457852348593234519720603657037767583793165240728011066387336014804830493447469955228283693724983377007024491870855003189256048764901562127110406724450365479589961497735979911585482994795749334199467221842146037138318706379, (13393421938542718438314971744234131675019391183106996767588091339148828082936171126020393741246817207467641141559761247676104711466883701558225783184111703090240456297908000286456664099669291751827627616717259618404328887708692252081488171265589976966100405554169822120574326219879725343136349563087996272055858640599874980337387658497023783028900593205339379420793615981236528173381570557661429465233659873147212381051064366527751257313949290680171050841751566296983789566376383382315244306069147426276405908728957358303335 : ℚ) / 64380614794166328214120956722480191572892382066509084921356207847920502971291777994080447500087724483175111459265312871109474351250202093938758247457209761241113144404049570449511342217417386941336557025241177377313515716148457852348593234519720603657037767583793165240728011066387336014804830493447469955228283693724983377007024491870855003189256048764901562127110406724450365479589961497735979911585482994795749334199467221842146037138318706379, (230623415433636566995578649712433812710329523820068387764863428532540081906378212876247163475039625752880006073027754597286692125697520706445683672537907334200351662993700795380287156193442691553352243521876608251941444337672987659831688838998474754382999856012985572040653664457775074986704190195031328684904167133600929374048195691472667799401201313592638641538231840676149942492835828460539927414657693563571640400312850361577985869808741872042237221888765163679194013218007148647 : ℚ) / 64380614794166328214120956722480191572892382066509084921356207847920502971291777994080447500087724483175111459265312871109474351250202093938758247457209761241113144404049570449511342217417386941336557025241177377313515716148457852348593234519720603657037767583793165240728011066387336014804830493447469955228283693724983377007024491870855003189256048764901562127110406724450365479589961497735979911585482994795749334199467221842146037138318706379]

-- w21W4: m=12, g=196, K=980, S=1568
def w21W4_a : Fin 12 → ℕ := ![139, 139, 139, 139, 1, 139, 1, 139, 1, 141, 1, 1]
def w21W4_d : Fin 12 → ℕ := ![2, 2, 2, 2, 115, 2, 115, 2, 115, 2, 115, 114]
def w21W4_w : Fin 12 → ℚ := ![(379166208011496331370233345021928578259517169609832033070477439662746382596936469063050943186882258207731496714376138579624618082167359512841267831844428183858144866531659821427163910672396945483899327854205275837714822313809342231337417535616681863601453822939715056553821460677071739072008357431062800793594212190959206973571942572092991284969785599174827959376432217368147477035924167289119997880888922949152369823890371859550220998989052061476916713881342526217873 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (7756364652849202570405914462145277959251716399566172069386153831978507599793593228508052363494657301305548354550661004071480040684359592013516455421233243359341171905847201674588486162998332548136830763767677973153650433919127076905072701067744358141199223231725947941252220999230690497731285274652686573745595210857397082424134740042290259158525358571172188730983065569386139161758681737103968140887897969182155595454032623385053484391322235454142231162675733235229493966422475339788911508315793 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (5811433010137844386246883556922517876756934098041218744728117336743340985431929876321885316915330632639689043042891288805255280910558926325445034206385160909484524135287348873067255673160454344193654699796698379003515264839704509060731121740227239921681343813629990224872202908453027637180390618233033924556571393894303080774471424428232264816830485039975458573377498781784438237145015378895520071609692794077276294342701959949707538480847328857862660239468119899052255878273290597709068454623370681665676959556508180113 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (4354198795812650779884088111135217756648413912769603051525842632308490093565846854499157562104799012865207448989215118903635291947391302939882808305434590965168538169945362316821109663166282196433475660862406428050533365654410863639746993858916558695022385312998188634833077814646121199008436927150614951717580660579781836981018445185863789966503415712931417195313830163869041873182962448412379227654884117301790626667693889056928751394402236432105980005414015512798825740860449878391826484696610546354946336641932691418865319281417837256498833 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (3262370420580076284898923180333988933812322004752349963781997182775939234707645113606280457979317678137709713645473190052709007006673544059080846044394236789816980246151596431650343194712864529380773247082443217713205910726982105125925548646376870584329081307517157066101544858235818100726630961776968120825857936838690540006149143171799813315842378758023082943935281886157242105050081322757584771433377587230124677069600960578659156386922366534471695648240770225289729845027208012578873358038147234937282403593402096666729775101549242243364171605845337448925622826203 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (117808066550219054244169247727053314573714882095296756346095989423332974103853016959296732597424668101741246684132342460651308021533421540390283689398580350808867484194043063539948785930072072336547081341188463694306434843979075905751394863512643831590044976177710157246830724614320341836617485739719667553768071897887140398394217612589103321661848133753371947277052942635671534775626726915161096622434236828868695504230481009535523668173409900259244216782690507521498909590102108818713997704299960191912765437391237063533170555477649 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (88267341396715725478903700812845676659791238170320087171341897827147696808294981508391138693538956306999879260745138854914400359993237404716436558549744833888516309215296906830950491026103721756727208182678040248402220503600289453217376773658156788518462205622402611164342852039680069852363009913726239459372596400321740962788256777646456748830637097956177559213812463970453745346199193588437376069047934018929441370793706072096864675247607728516198411588716081871741959967669874191428229272916308321801648956019363184119884680206970772203261380106998379739 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (3187438423263485216217090510207061271403131889926643962480855183383734020044213642294978978421562960597377035308852114730874948947325135540915948981818458053931937691593324966346629477539965945637895062320345699319771505629010483013136935863053533565227461942637716171533580051467882853036102953164332024499737890315645020914813793294012811149001808735457721440815856283682333204574704390984603754457468866872483722720745010993413837596378635632069298988987985871069344590175781529736615074088337097309022252298772475141777 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (2388178702239165033237183056578242813713946757146836390660542992303260647170401629740328651044625628897730653845547938580028164039070306637235081531427169569441890336920680317429431926580646576391178311767397310883222825601298702003374983866625583029779063049899554492008621525427593251313724334889876606075598353995018535647870652151499026021349223231144029410243878035275625228434725858076262190811040604787496756865483862969025629849185331239277373635613761564066014868802818442060214776542781618444051625833649655162942109766774258018151953627 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (86239966409817303826517765902562778017161207986816298370706873381706656968450201771059532490518973469054867199216017154790042137585455020064196915850430846042628511368808017757700446408178312567281060872673373330575032089220620068346295152495813265674113802673312208519332476275174722634572704000732993093009976229194235449064992388687982034381671895294028998501256106706350561237015046638594774376744788124158429446684118856332420254633861035081462318759197228662800508313622400623611503968459278139158777683601 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (145383832831654211361097565174763306530436177760507746702350484081952224879270061313066240522657570331484838340371873711266940174852147897670076881527618731793122517405656028991781915770841809985415546736875685236642382869016834377326784967564601539051832206532170366829280056850165560648496156085044855149404009709010730498134995166096866481937240689824036438950853461587957880158306959045447047767940597865532103088614060331808065084083660971869893124600927002058485639124729993471968228393834060852126553434932562581087934434712876251 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255, (5249982695255081048271677048625978047451163672357730651551673688007961238829586917915079664455655439453553927076312172864110425121537007961012294126630258377227132344837864525064311807796129247053140162309673210771139566936767686577015184541565543390397141002771128441320687979145311584875469131338298886703797223082152889492483017240838770040314924662337534153485226834143077488822414841266466514844594182234221404347081666006746335759031343714099800035069788578007984897615366467008897875807774045403 : ℚ) / 10351833880560213446170453665792651154968881144994027700196083469739968071161295297039279422779019923136694441019663945999562032075230186509896753824045636065658071360802781735977926243561518764408312629717500255174107529546484816933595690074883682106919133334933271030221607239149990840491205940758121484597576923592722699736270223455325757154802486363029714735955968850623937496116577616158407109085867431534199239023749662182311044683555191724187323804025135286005670255]

/-- **THEOREM 6 (MANDATORY BRUTAL DOUBLE FALSIFICATION — `3x - 1` + `4` EXACT-SIGNATURE `r = 5, d_j ≥ 2`-ON-`E`
ODD/ODD `ℤ_{(2)}` RATIONAL `m`-CIRCUITS `w21W1..w21W4`)**:
Proves that our Wave 21 ONE-BILLION-ODD-STEP theorems CANNOT hold without BOTH `+1` AND integrality:
1. **`3x - 1` genuine integer cycles**: `{5, 7}` (`K = 2, S = 3`) & `{17, 25, 37, 55, 41, 61, 91}` (`K = 7, S = 11`);
2. **`4` explicit exact-signature `r = 5`, `7^K * 2^S ≤ 22^K`, `d_j ≥ 2`-on-`E` odd/odd `ℤ_{(2)}` rational circuits**:
   - `w21W1`: **`KI2A_12M` (`m = 11, g = 71, r = 5, K = 355, S = 568`)** matching `sigKI2A` identically vs `r ≥ 172,066` & `r ≥ 227,863`;
   - `w21W2`: **`NP10_36M` (`m = 10, g = 149, r = 5, K = 745, S = 1,192`)** matching `sigNP10_36` identically vs `r ≥ 247,388`;
   - `w21W3`: **`KJ2A_1B` (`m = 11, g = 186, r = 5, K = 930, S = 1,488`)** matching `sigKJ2A` identically vs
     **`r ≥ 5,880,994 (K ≤ 1.093B)` & `r ≥ 7,500,428 (K ≤ 1.395B)`!!**;
   - `w21W4`: **`NP12_58M` (`m = 12, g = 196, r = 5, K = 980, S = 1,568`)** matching `sigNP12_58` identically vs `r ≥ 298,188`! -/
theorem wave21_mandatory_double_falsification :
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2) ∧
     (3 * 17 - 1 = 2 * 25 ∧ 3 * 25 - 1 = 2 * 37 ∧ 3 * 37 - 1 = 2 * 55 ∧ 3 * 55 - 1 = 4 * 41 ∧
      3 * 41 - 1 = 2 * 61 ∧ 3 * 61 - 1 = 2 * 91 ∧ 3 * 91 - 1 = 16 * 17 ∧ 2 ^ 11 < 3 ^ 7)) ∧
    -- w21W1: KI2A_12M (m=11, g=71, r=5, exact sigKI2A, d_j >= 2 on E)
    (IsValidRationalMCircuitW21 w21W1_a w21W1_d w21W1_w ∧
      ∑ j : Fin 11, w21W1_a j = 355 ∧ ∑ j : Fin 11, (w21W1_a j + w21W1_d j) = 568 ∧
      3 ^ 355 < 2 ^ 568 ∧ 7 ^ 355 * 2 ^ 568 ≤ 22 ^ 355 ∧
      (∀ j : Fin 11, 2 ^ (w21W1_a j + w21W1_d j) ≤ 3 ^ w21W1_a j ↔ sigKI2A j = true) ∧
      (∀ j : Fin 11, 2 ^ (w21W1_a j + w21W1_d j) ≤ 3 ^ w21W1_a j → 2 ≤ w21W1_d j)) ∧
    -- w21W2: NP10_36M (m=10, g=149, r=5, exact sigNP10_36, d_j >= 2 on E)
    (IsValidRationalMCircuitW21 w21W2_a w21W2_d w21W2_w ∧
      ∑ j : Fin 10, w21W2_a j = 745 ∧ ∑ j : Fin 10, (w21W2_a j + w21W2_d j) = 1192 ∧
      3 ^ 745 < 2 ^ 1192 ∧ 7 ^ 745 * 2 ^ 1192 ≤ 22 ^ 745 ∧
      (∀ j : Fin 10, 2 ^ (w21W2_a j + w21W2_d j) ≤ 3 ^ w21W2_a j ↔ sigNP10_36 j = true) ∧
      (∀ j : Fin 10, 2 ^ (w21W2_a j + w21W2_d j) ≤ 3 ^ w21W2_a j → 2 ≤ w21W2_d j)) ∧
    -- w21W3: KJ2A_1B (m=11, g=186, r=5, exact sigKJ2A, d_j >= 2 on E)
    (IsValidRationalMCircuitW21 w21W3_a w21W3_d w21W3_w ∧
      ∑ j : Fin 11, w21W3_a j = 930 ∧ ∑ j : Fin 11, (w21W3_a j + w21W3_d j) = 1488 ∧
      3 ^ 930 < 2 ^ 1488 ∧ 7 ^ 930 * 2 ^ 1488 ≤ 22 ^ 930 ∧
      (∀ j : Fin 11, 2 ^ (w21W3_a j + w21W3_d j) ≤ 3 ^ w21W3_a j ↔ sigKJ2A j = true) ∧
      (∀ j : Fin 11, 2 ^ (w21W3_a j + w21W3_d j) ≤ 3 ^ w21W3_a j → 2 ≤ w21W3_d j)) ∧
    -- w21W4: NP12_58M (m=12, g=196, r=5, exact sigNP12_58, d_j >= 2 on E)
    (IsValidRationalMCircuitW21 w21W4_a w21W4_d w21W4_w ∧
      ∑ j : Fin 12, w21W4_a j = 980 ∧ ∑ j : Fin 12, (w21W4_a j + w21W4_d j) = 1568 ∧
      3 ^ 980 < 2 ^ 1568 ∧ 7 ^ 980 * 2 ^ 1568 ≤ 22 ^ 980 ∧
      (∀ j : Fin 12, 2 ^ (w21W4_a j + w21W4_d j) ≤ 3 ^ w21W4_a j ↔ sigNP12_58 j = true) ∧
      (∀ j : Fin 12, 2 ^ (w21W4_a j + w21W4_d j) ≤ 3 ^ w21W4_a j → 2 ≤ w21W4_d j)) := by
  have h3lt_58 : ∀ g : ℕ, 1 ≤ g → 3 ^ (5 * g) < 2 ^ (8 * g) := fun g hg => by
    rw [pow_mul, pow_mul]; exact Nat.pow_lt_pow_left (by decide : 3 ^ 5 < 2 ^ 8) (by omega)
  have h722_58 : ∀ g : ℕ, 7 ^ (5 * g) * 2 ^ (8 * g) ≤ 22 ^ (5 * g) := fun g => by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left (by decide : 7 ^ 5 * 2 ^ 8 ≤ 22 ^ 5) g
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w21W1_w],
      fun j => by fin_cases j <;> norm_num [w21W1_a, w21W1_d, w21W1_w]⟩,
      by decide, by decide,
      by rw [show (355 : ℕ) = 5 * 71 by rfl, show (568 : ℕ) = 8 * 71 by rfl]; exact h3lt_58 71 (by decide),
      by rw [show (355 : ℕ) = 5 * 71 by rfl, show (568 : ℕ) = 8 * 71 by rfl]; exact h722_58 71,
      fun j => by fin_cases j <;> norm_num [w21W1_a, w21W1_d, sigKI2A],
      fun j _ => by fin_cases j <;> decide⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w21W2_w],
      fun j => by fin_cases j <;> norm_num [w21W2_a, w21W2_d, w21W2_w]⟩,
      by decide, by decide,
      by rw [show (745 : ℕ) = 5 * 149 by rfl, show (1192 : ℕ) = 8 * 149 by rfl]; exact h3lt_58 149 (by decide),
      by rw [show (745 : ℕ) = 5 * 149 by rfl, show (1192 : ℕ) = 8 * 149 by rfl]; exact h722_58 149,
      fun j => by fin_cases j <;> norm_num [w21W2_a, w21W2_d, sigNP10_36],
      fun j _ => by fin_cases j <;> decide⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w21W3_w],
      fun j => by fin_cases j <;> norm_num [w21W3_a, w21W3_d, w21W3_w]⟩,
      by decide, by decide,
      by rw [show (930 : ℕ) = 5 * 186 by rfl, show (1488 : ℕ) = 8 * 186 by rfl]; exact h3lt_58 186 (by decide),
      by rw [show (930 : ℕ) = 5 * 186 by rfl, show (1488 : ℕ) = 8 * 186 by rfl]; exact h722_58 186,
      fun j => by fin_cases j <;> norm_num [w21W3_a, w21W3_d, sigKJ2A],
      fun j _ => by fin_cases j <;> decide⟩
  · refine ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w21W4_w],
      fun j => by fin_cases j <;> norm_num [w21W4_a, w21W4_d, w21W4_w]⟩,
      by decide, by decide,
      by rw [show (980 : ℕ) = 5 * 196 by rfl, show (1568 : ℕ) = 8 * 196 by rfl]; exact h3lt_58 196 (by decide),
      by rw [show (980 : ℕ) = 5 * 196 by rfl, show (1568 : ℕ) = 8 * 196 by rfl]; exact h722_58 196,
      fun j => by fin_cases j <;> norm_num [w21W4_a, w21W4_d, sigNP12_58],
      fun j _ => by fin_cases j <;> decide⟩

/-- **CAPSTONE THEOREM 7 (`PHASE 25 PILLAR 2 WAVE 21 ONE-BILLION-ODD-STEP MASTER`)**:
Unifies the Universal Arbitrary-Topology Cyclic Signature Propagated `-d_j`-Bonus Theorem (Theorem 1),
ALL-`r` Ceilings & Unique Orientation Locking (Theorem 2), the 8 Unconditional Total `r`-Kills shattering
**`K ≤ 1,093,864,698` (`1.093 BILLION`!!)** (Theorem 3), the 4 Drop-Amplified `δ = 2` Super-Kills reaching
**`K ≤ 1,395,079,422` (`1.395 BILLION`!!)** (Theorem 4), the Unique-Orientation-Locked Five-Parts-Per-Million
(`0.0005%`) ALL-`r` Razor Cones (Theorem 5), and Mandatory Brutal Double Falsification (Theorem 6)! -/
theorem phase25_pillar2_wave21_arbitrary_signature_one_billion_r_kills_master :
    -- (1) ONE-BILLION-ODD-STEP Unconditional (δ = 1) Total r-Kills (KJ2A_1B 1.093B, NP13 422M, KI2A 12.2M):
    ((∀ c : W21GeneralMCircuitPos 11, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigKJ2A c →
      186 ∣ ∑ j : Fin 11, (c.a j + c.d j) → 186 ∣ ∑ j : Fin 11, c.a j → 5880994 ≤ (∑ j : Fin 11, c.a j) / 186) ∧
     (∀ c : W21GeneralMCircuitPos 13, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigNP13_423 c →
      288 ∣ ∑ j : Fin 13, (c.a j + c.d j) → 288 ∣ ∑ j : Fin 13, c.a j → 1465195 ≤ (∑ j : Fin 13, c.a j) / 288) ∧
     (∀ c : W21GeneralMCircuitPos 11, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigKI2A c →
      71 ∣ ∑ j : Fin 11, (c.a j + c.d j) → 71 ∣ ∑ j : Fin 11, c.a j → 172066 ≤ (∑ j : Fin 11, c.a j) / 71)) ∧
    -- (2) 1.395 BILLION Drop-Amplified (δ = 2) Super-Kill on KJ2A_1B:
    (∀ c : W21GeneralMCircuitPos 11, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigKJ2A c →
      (∀ j : Fin 11, j ∈ expandingSetW21 c → 2 ≤ c.d j) →
      186 ∣ ∑ j : Fin 11, (c.a j + c.d j) → 186 ∣ ∑ j : Fin 11, c.a j → 7500428 ≤ (∑ j : Fin 11, c.a j) / 186) ∧
    -- (3) Five-Parts-Per-Million (0.0005%) Unique-Orientation-Locked ALL-r Razor Cone on KJ2A_1B:
    (∀ c : W21GeneralMCircuitPos 11, IsNontrivialMCircuitW21 c → HasExpandingMaskW21 sigKJ2A c →
      186 ∣ ∑ j : Fin 11, (c.a j + c.d j) → 186 ∣ ∑ j : Fin 11, c.a j →
      let K := ∑ j : Fin 11, c.a j
      ∃ r0 : Fin 11,
        let c' := rotateMCircuitW21 c r0.1
        15848 * (K / 186) < 10000 * c'.a 0 ∧ 10000 * c'.a 0 < 15850 * (K / 186) ∧
        398245 * (K / 186) < 10000 * c'.a 10 ∧ 10000 * c'.a 10 < 398247 * (K / 186) ∧
        251264 * c'.a 0 < 10000 * c'.a 10 ∧ 10000 * c'.a 10 < 251284 * c'.a 0) ∧
    -- (4) Mandatory Double Falsification (3x - 1 + Exact-Signature KJ2A_1B & KI2A_12M Z_(2) Witnesses):
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2) ∧
      IsValidRationalMCircuitW21 w21W1_a w21W1_d w21W1_w ∧
      IsValidRationalMCircuitW21 w21W3_a w21W3_d w21W3_w) := by
  have h1b := universal_non_periodic_signature_one_billion_r_kills
  have hd2 := universal_non_periodic_signature_delta_two_billion_super_kills
  have hcone := universal_non_periodic_signature_all_r_razor_freezing_cones
  have hfal := wave21_mandatory_double_falsification
  exact ⟨⟨h1b.1, h1b.2.1, h1b.2.2.2.2.2.2.2⟩, hd2.1, hcone.1,
    ⟨hfal.1.1, hfal.2.1.1, hfal.2.2.2.1.1⟩⟩

end MandatoryDoubleFalsificationAndCapstone

end UniversalArbitraryCyclicSignaturePropagatedDropBonusOneBillionRKillsZeroPNT
end
