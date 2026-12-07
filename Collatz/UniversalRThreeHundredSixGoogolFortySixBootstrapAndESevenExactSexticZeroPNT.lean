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
# Phase 25 Pillar 2 Wave 26 (`[KT2A]` + `[KU2A]`++):
# Mod-32 Algebraic Sieve + Incremental `O(R_0)` 5-Rung Semiconvergent Ladder up to `r ≥ 306` (`3^{306} = 9.979 × 10^{145}`!!),
# `3.23 × 10^{146}`-Block (`3.23 × 10^{46}` GOOGOL!) Zero-Exception & ALL-`m` Self-Bootstrapped Super-Growth
# (Automatic `∀ δ ≤ 270` + Universal `10 ^ (2k)` Googol-to-Googolplex-Exponent Tower!),
# & `[KU2A]` `E = 7` Exact-Sextic Super-Resonances (`137.788B` Unconditional / `211.450B` at `δ = 3`!)
# Completing the `E = 1..7` Tower (ZERO Baker, ZERO PNT, ZERO `2^{71}`, ZERO Sieves/Floors!)

100% standalone pure-Mathlib module on `HEAD` — ZERO Baker, ZERO PNT, ZERO `MeasureTheory`,
ZERO `2^{71}`, ZERO numerical `2^X - 3^Y` prime sieves or floors!

## Main Results
- **§1 (`Mod32SieveAndRThreeHundredSixLadder` — `[KT2A]`!)**:
  * **Theorem 1 (`universal_mod32_sieve_and_five_rung_r_three_hundred_six_ladder`)**:
    1. **Exact Mod-32 Algebraic Drop Sieve**: kills `75%` of ALL odd integers (`1,5,9,13,17,21,25,29` in 1 step;
       `3,19` in 2 steps; `11,23` in 3 steps), leaving ONLY `{7, 15, 27, 31} (mod 32)`;
    2. **5-Rung Sharp Semiconvergent Ladder (`r = 94 → 147 → 200 → 253 → 306`)** via 9 compact `decide` chunks +
       incremental `O(R_0)` `checkRRangeFastAuxW26`:
       - `y_min ≥ 1,193 ⇒ 94 ≤ K / g` (`3^{94} = 7.07 × 10^{44}`);
       - `y_min ≥ 3,343 ⇒ 147 ≤ K / g` (`3^{147} = 1.37 × 10^{70}`);
       - `y_min ≥ 6,725 ⇒ 200 ≤ K / g` (`3^{200} = 2.66 × 10^{95}`);
       - `y_min ≥ 12,825 ⇒ 253 ≤ K / g` (`3^{253} = 5.15 × 10^{120}`);
       - **`y_min ≥ 27,115 ⇒ 306 ≤ K / g` (`3^{306} = 9.979 × 10^{145}`!!)**!
- **§2 (`GoogolFortySixZeroExceptionAndSelfBootstrap` — `1.41 × 10^{101}×` PAST WAVE 23!!)**:
  * **Theorem 2 (`universal_googol_forty_six_zero_exception_upgrade`)**:
    For **EVERY `1 ≤ m ≤ 3.23 × 10^{146}`** (`323 * 10^{144}` blocks!), EVERY completely unrestricted nontrivial
    `m`-circuit `c`, and EVERY `g ∣ gcd(S, K)`: **`(g : ℝ) < (Real.log 3 / Real.log 2) * geomSumW26 (Real.log 3 / Real.log 2) m`**!
  * **Theorem 3 (`universal_unrestricted_all_m_self_bootstrapped_super_growth_six_to_ten_pow_146`)**:
    For **EVERY `6 ≤ m ≤ 3.23 × 10^{146}`**, completely unrestricted nontrivial `m`-circuit, and top-band
    `g ∣ gcd(S, K)` (`x · G_m - 1 < g`):
    1. Automatic exponential self-bootstrap **`g < 3 ^ (K / g)`**;
    2. Unconditional (`δ = 1`) closed-form `Ω(m (log_2 3)^{2m})` super-growth;
    3. General `δ`-drop-amplified super-growth (**automatic for ALL `δ ≤ 270` [`2^{270} ∣` every expanding drop!!]**);
    4. **Universal `10 ^ (2k)` Googol-to-Googolplex-Exponent Tower**: for EVERY `k ≥ 2` and EVERY
       `5 * k + 1 ≤ m ≤ 3.23 × 10^{146}`, top-band `g ∣ gcd(S, K)` forces **`10 ^ (2 * k) < K`**
       (in particular, `∀ m ∈ [251, 3.23 × 10^{146}] ⇒ 10 ^ 100 < K` [ONE GOOGOL!!])!
- **§3 (`ESevenExactSexticSuperResonances` — `[KU2A]` `E = 7` CRUSHED, Completing the `E = 1..7` Tower!)**:
  * **Theorem 4 (`universal_e_seven_exact_sextic_super_resonances`)**:
    - Exact symbolic sextic identities: `W(x) = 1+3x+3x^2+x^3+8x^4+x^5+4x^6+10x^7`,
      `E_bon(x) = 30+27x+24x^2+23x^3+15x^4+14x^5+10x^6`;
    - **`[KU2A]` `E = 7` (`m = 31, g = 622`)**:
      * `δ = 1` (unconditional): **`221,524,368 ≤ K / 622` (`K > 137.788 BILLION`, crushes `[KU2A]`'s `95.19B`!)**;
      * `δ = 2`: **`280,738,011 ≤ K / 622` (`K > 174.619 BILLION`)**;
      * `δ = 3`: **`339,951,654 ≤ K / 622` (`K > 211.450 BILLION`, crushes `[KU2A]`'s `168.85B`!)**!
- **§4 (`MandatoryDoubleFalsificationAndCapstone`)**:
  * **Theorem 5 (`wave26_mandatory_double_falsification`)**: `3x - 1` (`{5, 7}` & `{17..91}`) +
    5 sharp semiconvergent ladder `ℤ_{(2)}` rational circuits (`w26W1..w26W5` at `r = 94, 147, 200, 253, 306`,
    tightly attaining `27115^{306} · 2^{485} ≤ 81346^{306}`!) + `w26W6` (exact `[KU2A]` `E = 7, m = 31, g = 622, r = 5, d_j = 3` on `E`!).
  * **Theorem 6 (`phase25_pillar2_wave26_r_306_googol_forty_six_and_e_seven_master`)**.
-/

@[expose] public section
namespace UniversalRThreeHundredSixGoogolFortySixBootstrapAndESevenExactSexticZeroPNT

/-! ### §0. Core Structures, Pure-`ℕ` Bernoulli, Raney Rotation, & Propagated `-d_j`-Bonus -/


section CoreStructuresAndUltraSharpLogBounds

structure W26GeneralMCircuitPos (m : ℕ) where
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

private lemma w26_eq {m : ℕ} {c1 c2 : W26GeneralMCircuitPos m}
    (ha : c1.a = c2.a) (hd : c1.d = c2.d) (hw : c1.w = c2.w) : c1 = c2 := by
  cases c1; cases c2; simp only at ha hd hw; subst ha; subst hd; subst hw; rfl

/-- A positive `m`-circuit is nontrivial iff at least one valley `2^{a_j} w_j - 1 ≠ 1`. -/
def IsNontrivialMCircuitW26 {m : ℕ} (c : W26GeneralMCircuitPos m) : Prop :=
  ∃ j : Fin m, 2 ^ c.a j * c.w j ≠ 2

/-- Set of expanding blocks `E(c) = {j : Fin m | 2^{a_j + d_j} ≤ 3^{a_j}}`. -/
def expandingSetW26 {m : ℕ} (c : W26GeneralMCircuitPos m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)

/-- Number of expanding blocks `p = |E(c)|`. -/
def expandingCountW26 {m : ℕ} (c : W26GeneralMCircuitPos m) : ℕ :=
  (expandingSetW26 c).card

/-- Number of expanding blocks strictly preceding block `k`. -/
def expandingPrefixCountW26 {m : ℕ} (c : W26GeneralMCircuitPos m) (k : Fin m) : ℕ :=
  ((expandingSetW26 c).filter (fun j : Fin m => j.1 < k.1)).card

/-- Geometric sum `G_k(x) = ∑_{i < k} x ^ i`. -/
def geomSumW26 (x : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, x ^ i


/-- Cumulative geometric drop-bonus sum `E(m) = ∑_{k < m} G_k(x) = (G_m(x) - m) / (x - 1)`. -/
def geomBonusW26 (x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, geomSumW26 x k

/-- Cyclic expanding-mask prefix count for signature `σ : Fin m → Bool` rotated by `r : Fin m`. -/
def sigPrefixCountW26 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigPrefixCountW26 hm σ r k + if σ ⟨(k + r.1) % m, Nat.mod_lt _ hm⟩ then 1 else 0

/-- Cyclic expanding-mask weight `∑_{k < m} x ^ e(rot(σ, r), k)` over `ℝ`. -/
def sigWeightW26 (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℝ :=
  ∑ k ∈ Finset.range m, x ^ (sigPrefixCountW26 hm σ r k)

/-- Cyclic expanding-mask propagated `-d_j`-bonus `∑_{k < m} G_{e(rot(σ, r), k)}(x)` over `ℝ`. -/
def sigBonusW26 (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) : ℝ :=
  ∑ k ∈ Finset.range m, geomSumW26 x (sigPrefixCountW26 hm σ r k)

/-- Pure-`ℕ` numerator of `q ^ m * sigWeightW26 (p / q) hm σ r` (100% kernel-computable for `decide`!). -/
def sigWeightNumAuxW26 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigWeightNumAuxW26 hm σ r p q k +
      p ^ (sigPrefixCountW26 hm σ r k) * q ^ (m - sigPrefixCountW26 hm σ r k)

/-- Pure-`ℕ` scaled weight `q ^ m * sigWeightW26 (p / q) hm σ r` (instant `decide` dominance & orientation checks!). -/
def sigWeightNumW26 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (p q : ℕ) : ℕ :=
  sigWeightNumAuxW26 hm σ r p q m

/-- Cyclic expanding-mask predicate: `E(c)` is contained in some cyclic shift of `σ`. -/
def HasExpandingMaskW26 {m : ℕ} (σ : Fin m → Bool) (c : W26GeneralMCircuitPos m) : Prop :=
  ∃ s : Fin m, ∀ j : Fin m, j ∈ expandingSetW26 c →
    σ ⟨(j.1 + s.1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ = true

/-- Exact cyclic expanding-signature predicate: `E(c)` equals some cyclic shift of `σ` identically. -/
def HasExactExpandingSignatureW26 {m : ℕ} (σ : Fin m → Bool) (c : W26GeneralMCircuitPos m) : Prop :=
  ∃ s : Fin m, ∀ j : Fin m, j ∈ expandingSetW26 c ↔
    σ ⟨(j.1 + s.1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ = true

/-- Cyclic rotation of a `W26GeneralMCircuitPos m` by shift `r : ℕ`. -/
def rotateMCircuitW26 {m : ℕ} (c : W26GeneralMCircuitPos m) (r : ℕ) : W26GeneralMCircuitPos m where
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

private lemma rotateMCircuitW26_rotate {m : ℕ} (c : W26GeneralMCircuitPos m) (r1 r2 : ℕ) :
    rotateMCircuitW26 (rotateMCircuitW26 c r1) r2 = rotateMCircuitW26 c ((r1 + r2) % m) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hidx : ∀ j : Fin m, (⟨((j.1 + r2) % m + r1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
      ⟨(j.1 + (r1 + r2) % m) % m, Nat.mod_lt _ hm0⟩ := by
    intro j; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
  refine w26_eq ?_ ?_ ?_
  · funext j; dsimp only [rotateMCircuitW26]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW26]; rw [hidx j]
  · funext j; dsimp only [rotateMCircuitW26]; rw [hidx j]

/-- Partial ascent sum `A(c, u) = ∑_{j < u} c.a j`. -/
def partialAscentW26 {m : ℕ} (c : W26GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.a ⟨j, h⟩ else 0

/-- Partial drop sum `D(c, u) = ∑_{j < u} c.d j`. -/
def partialDropW26 {m : ℕ} (c : W26GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range u, if h : j < m then c.d ⟨j, h⟩ else 0

/-- Partial total-step sum `S(c, u) = A(c, u) + D(c, u)`. -/
def partialStepW26 {m : ℕ} (c : W26GeneralMCircuitPos m) (u : ℕ) : ℕ :=
  partialAscentW26 c u + partialDropW26 c u

private lemma partialAscentW26_zero {m : ℕ} (c : W26GeneralMCircuitPos m) :
    partialAscentW26 c 0 = 0 := by simp [partialAscentW26]

private lemma partialDropW26_zero {m : ℕ} (c : W26GeneralMCircuitPos m) :
    partialDropW26 c 0 = 0 := by simp [partialDropW26]

private lemma partialStepW26_zero {m : ℕ} (c : W26GeneralMCircuitPos m) :
    partialStepW26 c 0 = 0 := by simp [partialStepW26, partialAscentW26_zero, partialDropW26_zero]

private lemma partialAscentW26_succ {m : ℕ} (c : W26GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialAscentW26 c (u + 1) = partialAscentW26 c u + c.a ⟨u, hu⟩ := by
  simp only [partialAscentW26, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialDropW26_succ {m : ℕ} (c : W26GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialDropW26 c (u + 1) = partialDropW26 c u + c.d ⟨u, hu⟩ := by
  simp only [partialDropW26, Finset.sum_range_succ, hu, ↓reduceDIte]

private lemma partialStepW26_succ {m : ℕ} (c : W26GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    partialStepW26 c (u + 1) = partialStepW26 c u + (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩) := by
  unfold partialStepW26; rw [partialAscentW26_succ c hu, partialDropW26_succ c hu]; omega

private lemma partialAscentW26_full {m : ℕ} (c : W26GeneralMCircuitPos m) :
    partialAscentW26 c m = ∑ j : Fin m, c.a j := by
  unfold partialAscentW26; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialDropW26_full {m : ℕ} (c : W26GeneralMCircuitPos m) :
    partialDropW26 c m = ∑ j : Fin m, c.d j := by
  unfold partialDropW26; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialStepW26_full {m : ℕ} (c : W26GeneralMCircuitPos m) :
    partialStepW26 c m = ∑ j : Fin m, (c.a j + c.d j) := by
  unfold partialStepW26; rw [partialAscentW26_full, partialDropW26_full, Finset.sum_add_distrib]

private lemma partialAscentW26_mono {m : ℕ} (c : W26GeneralMCircuitPos m) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    partialAscentW26 c u₁ ≤ partialAscentW26 c u₂ := by
  unfold partialAscentW26; exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma rotate_bijective_w26 {m : ℕ} (hm0 : 0 < m) (r : ℕ) :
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

private lemma rotateMCircuitW26_sums {m : ℕ} (c : W26GeneralMCircuitPos m) (r : ℕ) :
    (∑ j : Fin m, (rotateMCircuitW26 c r).a j) = (∑ j : Fin m, c.a j) ∧
    (∑ j : Fin m, (rotateMCircuitW26 c r).d j) = (∑ j : Fin m, c.d j) ∧
    (∑ j : Fin m, ((rotateMCircuitW26 c r).a j + (rotateMCircuitW26 c r).d j)) =
      (∑ j : Fin m, (c.a j + c.d j)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hbij := rotate_bijective_w26 hm0 r
  exact ⟨Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)⟩

private lemma rotateMCircuitW26_nontrivial {m : ℕ} (c : W26GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW26 c) (r : ℕ) :
    IsNontrivialMCircuitW26 (rotateMCircuitW26 c r) := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨j, hj⟩ := hnt
  obtain ⟨k, hk⟩ := (rotate_bijective_w26 hm0 r).2 j
  dsimp only at hk
  refine ⟨k, ?_⟩; dsimp only [rotateMCircuitW26]; rw [hk]; exact hj

private lemma rotateMCircuitW26_expandingCount {m : ℕ} (c : W26GeneralMCircuitPos m) (r : ℕ) :
    expandingCountW26 (rotateMCircuitW26 c r) = expandingCountW26 c := by
  have hm0 : 0 < m := by have := c.hm; omega
  unfold expandingCountW26 expandingSetW26
  refine Finset.card_bij (fun j _ => (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m)) ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  · intro i _ k _ hik; exact (rotate_bijective_w26 hm0 r).1 hik
  · intro j hj
    obtain ⟨k, hk⟩ := (rotate_bijective_w26 hm0 r).2 j
    dsimp only at hk; refine ⟨k, ?_, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    dsimp only [rotateMCircuitW26]; rw [hk]; exact hj

private lemma rotateMCircuitW26_partial_rel {m : ℕ} (c : W26GeneralMCircuitPos m) (r : Fin m) :
    ∀ u : ℕ, u ≤ m →
      (r.1 + u ≤ m →
        partialAscentW26 (rotateMCircuitW26 c r.1) u + partialAscentW26 c r.1 =
          partialAscentW26 c (r.1 + u) ∧
        partialDropW26 (rotateMCircuitW26 c r.1) u + partialDropW26 c r.1 =
          partialDropW26 c (r.1 + u)) ∧
      (m ≤ r.1 + u →
        partialAscentW26 (rotateMCircuitW26 c r.1) u + partialAscentW26 c r.1 =
          (∑ j : Fin m, c.a j) + partialAscentW26 c (r.1 + u - m) ∧
        partialDropW26 (rotateMCircuitW26 c r.1) u + partialDropW26 c r.1 =
          (∑ j : Fin m, c.d j) + partialDropW26 c (r.1 + u - m)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  intro u; induction u with
  | zero =>
      intro _; refine ⟨fun _ => ?_, fun h => ?_⟩
      · simp [partialAscentW26_zero, partialDropW26_zero]
      · have := r.2; omega
  | succ u ih =>
      intro hu; have hult : u < m := by omega
      have ih' := ih (by omega)
      refine ⟨fun hle => ?_, fun hge => ?_⟩
      · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
        have hrult : r.1 + u < m := by omega
        have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
          apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
        have ha_eq : (rotateMCircuitW26 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW26]; rw [hidx]
        have hd_eq : (rotateMCircuitW26 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
          dsimp only [rotateMCircuitW26]; rw [hidx]
        constructor
        · rw [partialAscentW26_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialAscentW26_succ c hrult, ha_eq]; omega
        · rw [partialDropW26_succ _ hult, show r.1 + (u + 1) = (r.1 + u) + 1 by omega,
              partialDropW26_succ c hrult, hd_eq]; omega
      · by_cases heq : r.1 + u = m - 1
        · obtain ⟨ihA, ihD⟩ := ih'.1 (by omega)
          have hrult : r.1 + u < m := by omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u, hrult⟩ := by
            apply Fin.ext; dsimp only; rw [add_comm, Nat.mod_eq_of_lt hrult]
          have ha_eq : (rotateMCircuitW26 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW26]; rw [hidx]
          have hd_eq : (rotateMCircuitW26 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u, hrult⟩ := by
            dsimp only [rotateMCircuitW26]; rw [hidx]
          have hsub0 : r.1 + (u + 1) - m = 0 := by omega
          have hsum_m : (r.1 + u) + 1 = m := by omega
          have hfullA : partialAscentW26 c m = partialAscentW26 c (r.1 + u) + c.a ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialAscentW26 c) hsum_m.symm]; exact partialAscentW26_succ c hrult
          have hfullD : partialDropW26 c m = partialDropW26 c (r.1 + u) + c.d ⟨r.1 + u, hrult⟩ := by
            rw [congrArg (partialDropW26 c) hsum_m.symm]; exact partialDropW26_succ c hrult
          constructor
          · rw [partialAscentW26_succ _ hult, hsub0, partialAscentW26_zero, add_zero, ← partialAscentW26_full c,
                hfullA, ha_eq]; omega
          · rw [partialDropW26_succ _ hult, hsub0, partialDropW26_zero, add_zero, ← partialDropW26_full c,
                hfullD, hd_eq]; omega
        · have hge' : m ≤ r.1 + u := by omega
          obtain ⟨ihA, ihD⟩ := ih'.2 hge'
          have hlt2 : r.1 + u - m < m := by have := r.2; omega
          have hidx : (⟨(u + r.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨r.1 + u - m, hlt2⟩ := by
            apply Fin.ext; dsimp only
            calc (u + r.1) % m = ((r.1 + u - m) + m) % m := by congr 1; omega
              _ = (r.1 + u - m) % m := Nat.add_mod_right _ _
              _ = r.1 + u - m := Nat.mod_eq_of_lt hlt2
          have ha_eq : (rotateMCircuitW26 c r.1).a ⟨u, hult⟩ = c.a ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW26]; rw [hidx]
          have hd_eq : (rotateMCircuitW26 c r.1).d ⟨u, hult⟩ = c.d ⟨r.1 + u - m, hlt2⟩ := by
            dsimp only [rotateMCircuitW26]; rw [hidx]
          have hsub_s : r.1 + (u + 1) - m = (r.1 + u - m) + 1 := by omega
          constructor
          · rw [partialAscentW26_succ _ hult, hsub_s, partialAscentW26_succ c hlt2, ha_eq]; omega
          · rw [partialDropW26_succ _ hult, hsub_s, partialDropW26_succ c hlt2, hd_eq]; omega

private lemma pure_nat_bernoulli_w26 {a b g : ℕ} (hba : b < a) (hg : 1 ≤ g) :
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

private lemma seven_pow_three_sub_two_le_w26 :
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

private lemma w26_nontrivial_r_ge_five_and_bernoulli {m : ℕ}
    (c : W26GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW26 c) :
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
    have h7ind := seven_pow_three_sub_two_le_w26 (c.a j) (c.ha_pos j)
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
    Fintype.prod_bijective nxt (rotate_bijective_w26 hm0 1) _ _ (fun _ => rfl)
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
  have hbern := pure_nat_bernoulli_w26 h3r_lt hg1
  rw [← pow_mul, ← pow_mul, mul_comm s g, mul_comm r g, hS_eq, hK_eq] at hbern
  exact ⟨hr5, hbern⟩



/-- **7-STEP 15-DIGIT BINARY-SQUARING PROOF OF `84/53 < 1054/665 < log 3 / log 2 < 24727/15601 < 485/306`**
(error `+1.68 × 10^{-9}`, ZERO big-exponent threshold issues!). -/
private lemma log3_div_log2_ultra_sharp_bounds_w26 :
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

private lemma L_le_r_x_of_243_w26 {m K S g : ℕ} (hm : 1 ≤ m)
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

private lemma L_lt_rx_minus_frac_w26 {m K S g p q : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 1 ≤ q)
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

private lemma w26_X0_exact_sum {m : ℕ} (c : W26GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) =
      ∑ j ∈ Finset.range m,
        2 ^ (partialAscentW26 c (j + 1) + partialDropW26 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW26 c (j + 1)) := by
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
      2 ^ (partialAscentW26 c k + partialDropW26 c k) * X k =
        3 ^ partialAscentW26 c k * X 0 +
          ∑ j ∈ Finset.range k,
            2 ^ (partialAscentW26 c (j + 1) + partialDropW26 c j) *
              (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
              3 ^ (partialAscentW26 c k - partialAscentW26 c (j + 1)) := by
    intro k; induction k with
    | zero => intro _; simp [partialAscentW26_zero, partialDropW26_zero]
    | succ k ih =>
        intro hk; have hlt : k < m := by omega
        have ih' := ih (by omega); have hst := hstepX k hlt
        rw [partialAscentW26_succ c hlt, partialDropW26_succ c hlt]
        have hpow_l : 2 ^ (partialAscentW26 c k + c.a ⟨k, hlt⟩ + (partialDropW26 c k + c.d ⟨k, hlt⟩)) * X (k + 1) =
            2 ^ (partialAscentW26 c k + partialDropW26 c k) * (2 ^ (c.a ⟨k, hlt⟩ + c.d ⟨k, hlt⟩) * X (k + 1)) := by
          conv_rhs => rw [← mul_assoc, ← pow_add]
          congr 1; exact congrArg (fun e => (2 : ℕ) ^ e) (by omega)
        rw [hpow_l, hst, mul_add]
        have h1 : 2 ^ (partialAscentW26 c k + partialDropW26 c k) * (3 ^ c.a ⟨k, hlt⟩ * X k) =
            3 ^ c.a ⟨k, hlt⟩ * (2 ^ (partialAscentW26 c k + partialDropW26 c k) * X k) := by ring
        rw [h1, ih', mul_add, ← mul_assoc, ← pow_add, add_comm (c.a ⟨k, hlt⟩), Finset.mul_sum]
        rw [Finset.sum_range_succ, add_assoc]
        congr 1
        rw [partialAscentW26_succ c hlt, Nat.sub_self, pow_zero, mul_one]; simp only [hlt, ↓reduceDIte]
        congr 1
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt : j < k := Finset.mem_range.mp hj
          have hle : partialAscentW26 c (j + 1) ≤ partialAscentW26 c k := partialAscentW26_mono c (by omega)
          have hsub : partialAscentW26 c k + c.a ⟨k, hlt⟩ - partialAscentW26 c (j + 1) =
              (partialAscentW26 c k - partialAscentW26 c (j + 1)) + c.a ⟨k, hlt⟩ := by omega
          rw [hsub, pow_add]; ring
        · rw [← mul_assoc, ← pow_add,
              show partialAscentW26 c k + partialDropW26 c k + c.a ⟨k, hlt⟩ =
                partialAscentW26 c k + c.a ⟨k, hlt⟩ + partialDropW26 c k by omega]
  have hm_eq := hrec m (le_refl m)
  have hAm : partialAscentW26 c m = K := partialAscentW26_full c
  have hDm : partialDropW26 c m = ∑ j : Fin m, c.d j := partialDropW26_full c
  have hADm : partialAscentW26 c m + partialDropW26 c m = S := by rw [hAm, hDm, ← Finset.sum_add_distrib]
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
      Fintype.prod_bijective nxt (rotate_bijective_w26 hm0 1) _ _ (fun _ => rfl)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  have hle : 3 ^ K * X 0 ≤ 2 ^ S * X 0 := Nat.mul_le_mul_right _ (le_of_lt h3lt)
  have hX0_val : X 0 = 2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩ := by dsimp only [X]; simp [Nat.zero_mod]
  rw [← hX0_val, Nat.sub_mul]; omega

private lemma w26_X0_strict_lt_sum {m : ℕ} (c : W26GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW26 c (j + 1) * 3 ^ (K - partialAscentW26 c (j + 1)) := by
  intro hm0 K S
  have hX0 := w26_X0_exact_sum c
  have hw0 : 1 ≤ c.w ⟨0, hm0⟩ := by have := c.hw_odd ⟨0, hm0⟩; omega
  have hle1 : (2 ^ S - 3 ^ K) * 2 ^ c.a ⟨0, hm0⟩ ≤ (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) := by
    rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hw0
  have hsum_lt : (∑ j ∈ Finset.range m,
        2 ^ (partialAscentW26 c (j + 1) + partialDropW26 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW26 c (j + 1))) <
      ∑ j ∈ Finset.range m, 2 ^ partialStepW26 c (j + 1) * 3 ^ (K - partialAscentW26 c (j + 1)) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hm0⟩ (fun j hj => ?_)
    have hjlt : j < m := Finset.mem_range.mp hj; simp only [hjlt, ↓reduceDIte]
    have hbm : 2 ^ c.d ⟨j, hjlt⟩ - 1 < 2 ^ c.d ⟨j, hjlt⟩ := by
      have := Nat.one_le_pow (c.d ⟨j, hjlt⟩) 2 (by decide); omega
    have h1 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hbm (by positivity : 0 < 2 ^ (partialAscentW26 c (j + 1) + partialDropW26 c j)))
      (by positivity : 0 < 3 ^ (K - partialAscentW26 c (j + 1)))
    have h2 : 2 ^ (partialAscentW26 c (j + 1) + partialDropW26 c j) * 2 ^ c.d ⟨j, hjlt⟩ =
        2 ^ partialStepW26 c (j + 1) := by
      rw [← pow_add]; congr 1; unfold partialStepW26; rw [partialDropW26_succ c hjlt]; omega
    rwa [h2] at h1
  exact lt_of_le_of_lt (le_trans hle1 (le_of_eq hX0)) hsum_lt

private noncomputable def prefixRatioW26 {m : ℕ} (c : W26GeneralMCircuitPos m) (u : ℕ) : ℝ :=
  (3 : ℝ) ^ partialAscentW26 c u / (2 : ℝ) ^ partialStepW26 c u

private lemma prefixRatioW26_pos {m : ℕ} (c : W26GeneralMCircuitPos m) (u : ℕ) :
    0 < prefixRatioW26 c u := by unfold prefixRatioW26; positivity

private lemma prefixRatioW26_zero {m : ℕ} (c : W26GeneralMCircuitPos m) :
    prefixRatioW26 c 0 = 1 := by simp [prefixRatioW26, partialAscentW26_zero, partialStepW26_zero]

private lemma prefixRatioW26_succ {m : ℕ} (c : W26GeneralMCircuitPos m) {u : ℕ} (hu : u < m) :
    prefixRatioW26 c (u + 1) =
      prefixRatioW26 c u * ((3 : ℝ) ^ c.a ⟨u, hu⟩ / (2 : ℝ) ^ (c.a ⟨u, hu⟩ + c.d ⟨u, hu⟩)) := by
  unfold prefixRatioW26; rw [partialAscentW26_succ c hu, partialStepW26_succ c hu, pow_add, pow_add]; ring

private lemma prefixRatioW26_full_lt_one {m : ℕ} (c : W26GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW26 c) : prefixRatioW26 c m < 1 := by
  have h3lt := (w26_nontrivial_r_ge_five_and_bernoulli c hnt).1
  unfold prefixRatioW26; rw [partialAscentW26_full, partialStepW26_full, div_lt_one (by positivity)]
  exact_mod_cast h3lt

private noncomputable def blockRatioW26 {m : ℕ} (c : W26GeneralMCircuitPos m) (j : Fin m) : ℝ :=
  (3 : ℝ) ^ c.a j / (2 : ℝ) ^ (c.a j + c.d j)

private lemma blockRatioW26_pos {m : ℕ} (c : W26GeneralMCircuitPos m) (j : Fin m) :
    0 < blockRatioW26 c j := by unfold blockRatioW26; positivity

private lemma prefixRatioW26_eq_prod {m : ℕ} (c : W26GeneralMCircuitPos m) {u : ℕ} (hu : u ≤ m) :
    prefixRatioW26 c u = ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW26 c j := by
  induction u with
  | zero => simp [prefixRatioW26_zero]
  | succ u ih =>
      have hlt : u < m := by omega
      rw [prefixRatioW26_succ c hlt, ih (by omega)]
      have hset : Finset.univ.filter (fun j : Fin m => j.1 < u + 1) =
          insert ⟨u, hlt⟩ (Finset.univ.filter (fun j : Fin m => j.1 < u)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨u, hlt⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => j.1 < u) := by simp
      rw [hset, Finset.prod_insert hnotmem, mul_comm]; rfl

private lemma prod_le_one_real_w26 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s); have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma one_le_prod_real_w26 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs1 := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma prod_le_prod_subset_one_le_real_w26 {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) (f : α → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0
  have hd1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real_w26 (t \ s) f (fun i hi => by
    have := Finset.mem_sdiff.mp hi; exact h1 i this.1 this.2)
  nlinarith

private lemma exists_min_prefix_suffix_le_one_w26 {m : ℕ} (c : W26GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW26 c) :
    ∃ rstar : Fin m, ∀ s : ℕ, s ≤ m →
      prefixRatioW26 (rotateMCircuitW26 c rstar.1) m ≤ prefixRatioW26 (rotateMCircuitW26 c rstar.1) s := by
  have hm0 : 0 < m := by have := c.hm; omega
  obtain ⟨rstar, _, hr_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin m => prefixRatioW26 c j.1) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  refine ⟨rstar, ?_⟩
  set c' := rotateMCircuitW26 c rstar.1
  have hrel := rotateMCircuitW26_partial_rel c rstar
  have hPm_eq : prefixRatioW26 c' m = prefixRatioW26 c m := by
    unfold prefixRatioW26
    rw [partialAscentW26_full, partialStepW26_full, partialAscentW26_full, partialStepW26_full,
        (rotateMCircuitW26_sums c rstar.1).1, (rotateMCircuitW26_sums c rstar.1).2.2]
  have hPm_lt : prefixRatioW26 c m < 1 := prefixRatioW26_full_lt_one c hnt
  intro s hs
  by_cases hsm : s = m
  · rw [hsm]
  · by_cases hlt : rstar.1 + s < m
    · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_lt hlt)
      change partialAscentW26 c' s + partialAscentW26 c rstar.1 = partialAscentW26 c (rstar.1 + s) at hA
      change partialDropW26 c' s + partialDropW26 c rstar.1 = partialDropW26 c (rstar.1 + s) at hD
      have hS : partialStepW26 c' s + partialStepW26 c rstar.1 = partialStepW26 c (rstar.1 + s) := by
        unfold partialStepW26; omega
      have hmin := hr_min ⟨rstar.1 + s, hlt⟩ (Finset.mem_univ _)
      have hmul : prefixRatioW26 c' s * prefixRatioW26 c rstar.1 = prefixRatioW26 c (rstar.1 + s) := by
        unfold prefixRatioW26; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have hpos := prefixRatioW26_pos c rstar.1
      have h1le : 1 ≤ prefixRatioW26 c' s := by nlinarith
      linarith
    · by_cases heq : rstar.1 + s = m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 (le_of_eq heq)
        change partialAscentW26 c' s + partialAscentW26 c rstar.1 = partialAscentW26 c (rstar.1 + s) at hA
        change partialDropW26 c' s + partialDropW26 c rstar.1 = partialDropW26 c (rstar.1 + s) at hD
        rw [heq] at hA hD
        have hS : partialStepW26 c' s + partialStepW26 c rstar.1 = partialStepW26 c m := by
          unfold partialStepW26; omega
        have hmul : prefixRatioW26 c' s * prefixRatioW26 c rstar.1 = prefixRatioW26 c m := by
          unfold prefixRatioW26; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hmin0 := hr_min ⟨0, hm0⟩ (Finset.mem_univ _)
        rw [prefixRatioW26_zero] at hmin0
        have hpos_s := prefixRatioW26_pos c' s
        rw [hPm_eq, ← hmul]; nlinarith
      · have hgt : m < rstar.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 (le_of_lt hgt)
        change partialAscentW26 c' s + partialAscentW26 c rstar.1 =
          (∑ j : Fin m, c.a j) + partialAscentW26 c (rstar.1 + s - m) at hA
        change partialDropW26 c' s + partialDropW26 c rstar.1 =
          (∑ j : Fin m, c.d j) + partialDropW26 c (rstar.1 + s - m) at hD
        have hS : partialStepW26 c' s + partialStepW26 c rstar.1 =
            (∑ j : Fin m, (c.a j + c.d j)) + partialStepW26 c (rstar.1 + s - m) := by
          unfold partialStepW26; rw [Finset.sum_add_distrib]; omega
        have hlt2 : rstar.1 + s - m < m := by have := rstar.2; omega
        have hmin := hr_min ⟨rstar.1 + s - m, hlt2⟩ (Finset.mem_univ _)
        have hmul : prefixRatioW26 c' s * prefixRatioW26 c rstar.1 =
            prefixRatioW26 c m * prefixRatioW26 c (rstar.1 + s - m) := by
          unfold prefixRatioW26
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW26_full, partialStepW26_full, hA, hS]
        have hpos2 := prefixRatioW26_pos c (rstar.1 + s - m)
        have hpos_s := prefixRatioW26_pos c' s
        rw [hPm_eq]; nlinarith

private lemma exists_raney_boundary_suffix_le_one_w26 {m : ℕ} (c : W26GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW26 c) :
    have hm0 : 0 < m := by have := c.hm; omega
    ∃ r0 : Fin m,
      (∀ s : ℕ, s ≤ m →
        prefixRatioW26 (rotateMCircuitW26 c r0.1) m ≤ prefixRatioW26 (rotateMCircuitW26 c r0.1) s) ∧
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW26 (rotateMCircuitW26 c r0.1) ∧
      ((expandingSetW26 c).Nonempty → ⟨0, hm0⟩ ∈ expandingSetW26 (rotateMCircuitW26 c r0.1)) := by
  intro hm0
  have hlast_of_suf : ∀ (c' : W26GeneralMCircuitPos m),
      (∀ s : ℕ, s ≤ m → prefixRatioW26 c' m ≤ prefixRatioW26 c' s) →
      (⟨m - 1, by omega⟩ : Fin m) ∉ expandingSetW26 c' := by
    intro c' hsuf hmem
    have hle := hsuf (m - 1) (by omega)
    have hsucc := prefixRatioW26_succ c' (by omega : m - 1 < m)
    have hmeq : m - 1 + 1 = m := by omega
    rw [hmeq] at hsucc
    have hpos := prefixRatioW26_pos c' (m - 1)
    have hRle1 : (3 : ℝ) ^ c'.a ⟨m - 1, by omega⟩ / (2 : ℝ) ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) ≤ 1 := by
      nlinarith
    rw [div_le_one (by positivity)] at hRle1
    have h3le2 : 3 ^ c'.a ⟨m - 1, by omega⟩ ≤ 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by
      exact_mod_cast hRle1
    simp only [expandingSetW26, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have heq : 3 ^ c'.a ⟨m - 1, by omega⟩ = 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) := by omega
    have hodd : 3 ^ c'.a ⟨m - 1, by omega⟩ % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have heven : 2 ^ (c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩) % 2 = 0 := by
      have := dvd_pow_self 2 (by have := c'.ha_pos ⟨m - 1, by omega⟩; omega : c'.a ⟨m - 1, by omega⟩ + c'.d ⟨m - 1, by omega⟩ ≠ 0)
      omega
    omega
  obtain ⟨rstar, hsuf1⟩ := exists_min_prefix_suffix_le_one_w26 c hnt
  by_cases hne : (expandingSetW26 c).Nonempty
  · set c1 := rotateMCircuitW26 c rstar.1
    have hcard_eq : (expandingSetW26 c1).card = (expandingSetW26 c).card :=
      rotateMCircuitW26_expandingCount c rstar.1
    have hne1 : (expandingSetW26 c1).Nonempty := Finset.card_pos.mp (by rw [hcard_eq]; exact Finset.card_pos.mpr hne)
    obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image (expandingSetW26 c1) (fun j : Fin m => j.1) hne1
    have hlt_contr : ∀ i : Fin m, i.1 < j0.1 → blockRatioW26 c1 i ≤ 1 := by
      intro i hi; have hnot : i ∉ expandingSetW26 c1 := by intro hmem; have := hj0_min i hmem; omega
      simp only [expandingSetW26, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      unfold blockRatioW26; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot)
    have hpre_le : ∀ u : ℕ, u ≤ j0.1 → prefixRatioW26 c1 j0.1 ≤ prefixRatioW26 c1 u := by
      intro u hu; have hj0m : j0.1 ≤ m := le_of_lt j0.2
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < u))
          (Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : Finset.univ.filter (fun j : Fin m => j.1 < j0.1) =
          Finset.univ.filter (fun j : Fin m => j.1 < u) ∪
            Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      rw [prefixRatioW26_eq_prod c1 hj0m, prefixRatioW26_eq_prod c1 (le_trans hu hj0m),
          hunion, Finset.prod_union hdisj]
      have hpos : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u), blockRatioW26 c1 j :=
        Finset.prod_nonneg (fun j _ => le_of_lt (blockRatioW26_pos c1 j))
      have hle1 : (∏ j ∈ Finset.univ.filter (fun j : Fin m => u ≤ j.1 ∧ j.1 < j0.1), blockRatioW26 c1 j) ≤ 1 :=
        prod_le_one_real_w26 _ _ (fun j _ => le_of_lt (blockRatioW26_pos c1 j))
          (fun j hj => hlt_contr j (Finset.mem_filter.mp hj).2.2)
      nlinarith
    set r0 : Fin m := ⟨(rstar.1 + j0.1) % m, Nat.mod_lt _ hm0⟩
    set c2 := rotateMCircuitW26 c1 j0.1
    have hc2_eq : c2 = rotateMCircuitW26 c r0.1 := rotateMCircuitW26_rotate c rstar.1 j0.1
    have hsuf2 : ∀ s : ℕ, s ≤ m → prefixRatioW26 c2 m ≤ prefixRatioW26 c2 s := by
      have hrel := rotateMCircuitW26_partial_rel c1 j0
      have hPm_eq : prefixRatioW26 c2 m = prefixRatioW26 c1 m := by
        unfold prefixRatioW26
        rw [partialAscentW26_full, partialStepW26_full, partialAscentW26_full, partialStepW26_full,
            (rotateMCircuitW26_sums c1 j0.1).1, (rotateMCircuitW26_sums c1 j0.1).2.2]
      have hP0_le1 : prefixRatioW26 c1 j0.1 ≤ 1 := by
        have := hpre_le 0 (Nat.zero_le _); rwa [prefixRatioW26_zero] at this
      have hPj0_pos := prefixRatioW26_pos c1 j0.1
      have hPm_pos := prefixRatioW26_pos c1 m
      intro s hs
      by_cases hle : j0.1 + s ≤ m
      · obtain ⟨hA, hD⟩ := (hrel s hs).1 hle
        change partialAscentW26 c2 s + partialAscentW26 c1 j0.1 = partialAscentW26 c1 (j0.1 + s) at hA
        change partialDropW26 c2 s + partialDropW26 c1 j0.1 = partialDropW26 c1 (j0.1 + s) at hD
        have hS : partialStepW26 c2 s + partialStepW26 c1 j0.1 = partialStepW26 c1 (j0.1 + s) := by
          unfold partialStepW26; omega
        have hmul : prefixRatioW26 c2 s * prefixRatioW26 c1 j0.1 = prefixRatioW26 c1 (j0.1 + s) := by
          unfold prefixRatioW26; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
        have hsuf_js := hsuf1 (j0.1 + s) hle
        rw [hPm_eq]; nlinarith
      · have hgt : m ≤ j0.1 + s := by omega
        obtain ⟨hA, hD⟩ := (hrel s hs).2 hgt
        change partialAscentW26 c2 s + partialAscentW26 c1 j0.1 =
          (∑ j : Fin m, c1.a j) + partialAscentW26 c1 (j0.1 + s - m) at hA
        change partialDropW26 c2 s + partialDropW26 c1 j0.1 =
          (∑ j : Fin m, c1.d j) + partialDropW26 c1 (j0.1 + s - m) at hD
        have hS : partialStepW26 c2 s + partialStepW26 c1 j0.1 =
            (∑ j : Fin m, (c1.a j + c1.d j)) + partialStepW26 c1 (j0.1 + s - m) := by
          unfold partialStepW26; rw [Finset.sum_add_distrib]; omega
        have hmul : prefixRatioW26 c2 s * prefixRatioW26 c1 j0.1 =
            prefixRatioW26 c1 m * prefixRatioW26 c1 (j0.1 + s - m) := by
          unfold prefixRatioW26
          rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
              partialAscentW26_full, partialStepW26_full, hA, hS]
        have hpu := hpre_le (j0.1 + s - m) (by omega)
        rw [hPm_eq]; nlinarith
    refine ⟨r0, by rw [← hc2_eq]; exact hsuf2, by rw [← hc2_eq]; exact hlast_of_suf c2 hsuf2, ?_⟩
    intro _; rw [← hc2_eq]
    simp only [expandingSetW26, Finset.mem_filter, Finset.mem_univ, true_and] at hj0_mem ⊢
    dsimp only [c2, rotateMCircuitW26]
    have hidx : (⟨(0 + j0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j0 :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt j0.2)
    rw [hidx]; exact hj0_mem
  · exact ⟨rstar, hsuf1, hlast_of_suf _ hsuf1, fun h => absurd h hne⟩

private lemma interval_prod_le_expanding_prefix_w26 {m : ℕ} (c : W26GeneralMCircuitPos m)
    {s k : ℕ} (hsk : s ≤ k) (hkm : k ≤ m) :
    prefixRatioW26 c k / prefixRatioW26 c s ≤
      ∏ j ∈ (expandingSetW26 c).filter (fun j : Fin m => j.1 < k), blockRatioW26 c j := by
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.1 < s))
      (Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Finset.univ.filter (fun j : Fin m => j.1 < k) =
      Finset.univ.filter (fun j : Fin m => j.1 < s) ∪
        Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdiv : prefixRatioW26 c k / prefixRatioW26 c s =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k), blockRatioW26 c j := by
    rw [prefixRatioW26_eq_prod c hkm, prefixRatioW26_eq_prod c (le_trans hsk hkm),
        hunion, Finset.prod_union hdisj, mul_div_cancel_left₀ _
          (ne_of_gt (Finset.prod_pos (fun j _ => blockRatioW26_pos c j)))]
  rw [hdiv]
  set I := Finset.univ.filter (fun j : Fin m => s ≤ j.1 ∧ j.1 < k)
  set I_E := I.filter (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j)
  set I_C := I.filter (fun j => ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j))
  have hsplit : (∏ j ∈ I, blockRatioW26 c j) = (∏ j ∈ I_E, blockRatioW26 c j) * (∏ j ∈ I_C, blockRatioW26 c j) :=
    (Finset.prod_filter_mul_prod_filter_not I (fun j => 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) (blockRatioW26 c)).symm
  rw [hsplit]
  have hC_le1 : (∏ j ∈ I_C, blockRatioW26 c j) ≤ 1 :=
    prod_le_one_real_w26 I_C (blockRatioW26 c) (fun j _ => le_of_lt (blockRatioW26_pos c j)) (fun j hj => by
      have hnot : ¬(2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j) := (Finset.mem_filter.mp hj).2
      unfold blockRatioW26; rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (lt_of_not_ge hnot))
  have hsub : I_E ⊆ (expandingSetW26 c).filter (fun j : Fin m => j.1 < k) := by
    intro j hj; simp only [I_E, I, expandingSetW26, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.2, hj.1.2⟩
  have hE_le : (∏ j ∈ I_E, blockRatioW26 c j) ≤
      ∏ j ∈ (expandingSetW26 c).filter (fun j : Fin m => j.1 < k), blockRatioW26 c j :=
    prod_le_prod_subset_one_le_real_w26 hsub (blockRatioW26 c) (fun j _ => le_of_lt (blockRatioW26_pos c j))
      (fun j hj _ => by
        have hexp : 2 ^ (c.a j + c.d j) ≤ 3 ^ c.a j := by
          simp only [expandingSetW26, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj.1
        unfold blockRatioW26; rw [one_le_div (by positivity)]; exact_mod_cast hexp)
  have hIE_pos : 0 < ∏ j ∈ I_E, blockRatioW26 c j := Finset.prod_pos (fun j _ => blockRatioW26_pos c j)
  calc (∏ j ∈ I_E, blockRatioW26 c j) * (∏ j ∈ I_C, blockRatioW26 c j)
      ≤ (∏ j ∈ I_E, blockRatioW26 c j) * 1 := mul_le_mul_of_nonneg_left hC_le1 (le_of_lt hIE_pos)
    _ = ∏ j ∈ I_E, blockRatioW26 c j := mul_one _
    _ ≤ ∏ j ∈ (expandingSetW26 c).filter (fun j : Fin m => j.1 < k), blockRatioW26 c j := hE_le

private lemma universal_master_block_log_bound_with_drop_w26 {m : ℕ} (c : W26GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW26 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW26 c m ≤ prefixRatioW26 c s)
    (k : Fin m) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    let Elt := (expandingSetW26 c).filter (fun j : Fin m => j.1 < k.1)
    (c.a k : ℝ) < L + (x - 1) * (∑ j ∈ Elt, (c.a j : ℝ)) - ∑ j ∈ Elt, (c.d j : ℝ) := by
  intro K S x L Elt
  have hm0 : 0 < m := by have := c.hm; omega
  have h3lt := (w26_nontrivial_r_ge_five_and_bernoulli c hnt).1
  set ck := rotateMCircuitW26 c k.1
  have hsum_ck := rotateMCircuitW26_sums c k.1
  have hX0 := w26_X0_strict_lt_sum ck; dsimp only at hX0; rw [hsum_ck.1, hsum_ck.2.2] at hX0
  have ha_eq : ck.a ⟨0, hm0⟩ = c.a k := by
    dsimp only [ck, rotateMCircuitW26]
    have : (⟨(0 + k.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = k :=
      Fin.ext (by dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt k.2)
    rw [this]
  rw [ha_eq] at hX0
  have hX0_r : ((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW26 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW26 ck (t + 1)) := by
    have hcast : (((2 ^ S - 3 ^ K) * 2 ^ c.a k : ℕ) : ℝ) <
        ((∑ t ∈ Finset.range m, 2 ^ partialStepW26 ck (t + 1) * 3 ^ (K - partialAscentW26 ck (t + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hX0
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt h3lt), Nat.cast_sum] at hcast
    push_cast at hcast; exact hcast
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hdiv_lt : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      ∑ t ∈ Finset.range m, prefixRatioW26 ck m / prefixRatioW26 ck (t + 1) := by
    have hL : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k =
        (((2 : ℝ) ^ S - (3 : ℝ) ^ K) * (2 : ℝ) ^ c.a k) / (2 : ℝ) ^ S := by field_simp
    rw [hL]
    have hR : (∑ t ∈ Finset.range m, prefixRatioW26 ck m / prefixRatioW26 ck (t + 1)) =
        (∑ t ∈ Finset.range m, (2 : ℝ) ^ partialStepW26 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW26 ck (t + 1))) /
          (2 : ℝ) ^ S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htlt : t < m := Finset.mem_range.mp ht
      have hAle : partialAscentW26 ck (t + 1) ≤ K := by
        dsimp only [K]; rw [← hsum_ck.1, ← partialAscentW26_full ck]; exact partialAscentW26_mono ck (by omega)
      unfold prefixRatioW26
      rw [partialAscentW26_full, partialStepW26_full, hsum_ck.1, hsum_ck.2.2]
      have h3split : (3 : ℝ) ^ K = (3 : ℝ) ^ partialAscentW26 ck (t + 1) * (3 : ℝ) ^ (K - partialAscentW26 ck (t + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hAle]
      dsimp only [K, S] at h3split ⊢; rw [h3split]; field_simp
    rw [hR]; exact div_lt_div_of_pos_right hX0_r h2S_pos
  have hrel := rotateMCircuitW26_partial_rel c k
  have hPck_m : prefixRatioW26 ck m = prefixRatioW26 c m := by
    unfold prefixRatioW26
    rw [partialAscentW26_full, partialStepW26_full, partialAscentW26_full, partialStepW26_full,
        hsum_ck.1, hsum_ck.2.2]
  have hterm_le : ∀ t ∈ Finset.range m,
      prefixRatioW26 ck m / prefixRatioW26 ck (t + 1) ≤ ∏ j ∈ Elt, blockRatioW26 c j := by
    intro t ht; have htlt : t < m := Finset.mem_range.mp ht
    by_cases hle : k.1 + (t + 1) ≤ m
    · obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).1 hle
      change partialAscentW26 ck (t + 1) + partialAscentW26 c k.1 = partialAscentW26 c (k.1 + (t + 1)) at hA
      change partialDropW26 ck (t + 1) + partialDropW26 c k.1 = partialDropW26 c (k.1 + (t + 1)) at hD
      have hS : partialStepW26 ck (t + 1) + partialStepW26 c k.1 = partialStepW26 c (k.1 + (t + 1)) := by
        unfold partialStepW26; omega
      have hmul : prefixRatioW26 ck (t + 1) * prefixRatioW26 c k.1 = prefixRatioW26 c (k.1 + (t + 1)) := by
        unfold prefixRatioW26; rw [div_mul_div_comm, ← pow_add, ← pow_add, hA, hS]
      have heq : prefixRatioW26 ck m / prefixRatioW26 ck (t + 1) =
          (prefixRatioW26 c m / prefixRatioW26 c (k.1 + (t + 1))) * prefixRatioW26 c k.1 := by
        rw [hPck_m, ← hmul]
        have hp1 := ne_of_gt (prefixRatioW26_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW26_pos c k.1)
        field_simp
      rw [heq]
      have hsuf1 : prefixRatioW26 c m / prefixRatioW26 c (k.1 + (t + 1)) ≤ 1 := by
        rw [div_le_one (prefixRatioW26_pos c _)]; exact hsuf (k.1 + (t + 1)) hle
      have hint := interval_prod_le_expanding_prefix_w26 c (Nat.zero_le k.1) (le_of_lt k.2)
      rw [prefixRatioW26_zero, div_one] at hint
      calc (prefixRatioW26 c m / prefixRatioW26 c (k.1 + (t + 1))) * prefixRatioW26 c k.1
          ≤ 1 * prefixRatioW26 c k.1 := mul_le_mul_of_nonneg_right hsuf1 (le_of_lt (prefixRatioW26_pos c k.1))
        _ = prefixRatioW26 c k.1 := one_mul _
        _ ≤ ∏ j ∈ Elt, blockRatioW26 c j := hint
    · have hgt : m < k.1 + (t + 1) := by omega
      obtain ⟨hA, hD⟩ := (hrel (t + 1) (by omega)).2 (le_of_lt hgt)
      change partialAscentW26 ck (t + 1) + partialAscentW26 c k.1 =
        (∑ j : Fin m, c.a j) + partialAscentW26 c (k.1 + (t + 1) - m) at hA
      change partialDropW26 ck (t + 1) + partialDropW26 c k.1 =
        (∑ j : Fin m, c.d j) + partialDropW26 c (k.1 + (t + 1) - m) at hD
      have hS : partialStepW26 ck (t + 1) + partialStepW26 c k.1 =
          S + partialStepW26 c (k.1 + (t + 1) - m) := by
        unfold partialStepW26; dsimp only [S]; rw [Finset.sum_add_distrib]; omega
      have hmul : prefixRatioW26 ck (t + 1) * prefixRatioW26 c k.1 =
          prefixRatioW26 c m * prefixRatioW26 c (k.1 + (t + 1) - m) := by
        unfold prefixRatioW26
        rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
            partialAscentW26_full, partialStepW26_full, hA, hS]
      have heq : prefixRatioW26 ck m / prefixRatioW26 ck (t + 1) =
          prefixRatioW26 c k.1 / prefixRatioW26 c (k.1 + (t + 1) - m) := by
        rw [hPck_m]
        have hp1 := ne_of_gt (prefixRatioW26_pos ck (t + 1))
        have hp2 := ne_of_gt (prefixRatioW26_pos c (k.1 + (t + 1) - m))
        rw [div_eq_div_iff hp1 hp2]; linarith
      rw [heq]; exact interval_prod_le_expanding_prefix_w26 c (by omega) (le_of_lt k.2)
  have hprod_eq : (∏ j ∈ Elt, blockRatioW26 c j) =
      ((3 : ℝ) / 2) ^ (∑ j ∈ Elt, c.a j) / (2 : ℝ) ^ (∑ j ∈ Elt, c.d j) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_); unfold blockRatioW26; rw [div_pow, pow_add, div_div]
  set Asum := ∑ j ∈ Elt, c.a j
  set Dsum := ∑ j ∈ Elt, c.d j
  have hmb : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S) * (2 : ℝ) ^ c.a k <
      (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
    have hsum_ub : (∑ t ∈ Finset.range m, prefixRatioW26 ck m / prefixRatioW26 ck (t + 1)) ≤
        (m : ℝ) * (((3 : ℝ) / 2) ^ Asum / (2 : ℝ) ^ Dsum) := by
      calc (∑ t ∈ Finset.range m, prefixRatioW26 ck m / prefixRatioW26 ck (t + 1))
          ≤ ∑ _t ∈ Finset.range m, (∏ j ∈ Elt, blockRatioW26 c j) :=
            Finset.sum_le_sum (fun t ht => hterm_le t ht)
        _ = (m : ℝ) * (∏ j ∈ Elt, blockRatioW26 c j) := by simp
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


private lemma geomSumW26_succ (x : ℝ) (p : ℕ) :
    geomSumW26 x (p + 1) = geomSumW26 x p + x ^ p := by
  unfold geomSumW26; exact Finset.sum_range_succ _ p

private lemma geomSumW26_mul_sub_one (x : ℝ) (p : ℕ) :
    (x - 1) * geomSumW26 x p = x ^ p - 1 := by
  induction p with
  | zero => simp [geomSumW26]
  | succ p ih => rw [geomSumW26_succ, mul_add, ih]; ring

private lemma geomSumW26_eq_div {x : ℝ} (hx : x ≠ 1) (p : ℕ) :
    geomSumW26 x p = (x ^ p - 1) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact geomSumW26_mul_sub_one x p

private lemma geomSumW26_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (p : ℕ) :
    geomSumW26 x p ≤ geomSumW26 y p := by
  unfold geomSumW26
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ hx hxy i)

private lemma geomSumW26_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    0 ≤ geomSumW26 x p := by
  unfold geomSumW26
  exact Finset.sum_nonneg (fun i _ => pow_nonneg hx i)

private lemma geomSumW26_le_of_le {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    geomSumW26 x a ≤ geomSumW26 x b := by
  unfold geomSumW26
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun i _ _ => pow_nonneg hx i)

private lemma geomBonusW26_succ (x : ℝ) (m : ℕ) :
    geomBonusW26 x (m + 1) = geomBonusW26 x m + geomSumW26 x m := by
  unfold geomBonusW26; exact Finset.sum_range_succ _ m

private lemma geomBonusW26_mul_sub_one (x : ℝ) (m : ℕ) :
    (x - 1) * geomBonusW26 x m = geomSumW26 x m - (m : ℝ) := by
  induction m with
  | zero => simp [geomBonusW26, geomSumW26]
  | succ m ih =>
      rw [geomBonusW26_succ, geomSumW26_succ, mul_add, ih, geomSumW26_mul_sub_one]
      push_cast; ring

private lemma geomBonusW26_eq_div {x : ℝ} (hx : x ≠ 1) (m : ℕ) :
    geomBonusW26 x m = (geomSumW26 x m - (m : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact geomBonusW26_mul_sub_one x m

private lemma geomBonusW26_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) :
    geomBonusW26 x m ≤ geomBonusW26 y m := by
  unfold geomBonusW26
  exact Finset.sum_le_sum (fun i _ => geomSumW26_mono hx hxy i)

private lemma geomBonusW26_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ geomBonusW26 x m := by
  unfold geomBonusW26
  exact Finset.sum_nonneg (fun i _ => geomSumW26_nonneg hx i)

private lemma expanding_prefix_sum_le_propagated_bonus_w26 {m : ℕ} {δ : ℝ}
    (c : W26GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW26 c)
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW26 c m ≤ prefixRatioW26 c s)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW26 c → δ ≤ (c.d j : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∀ u : ℕ, u ≤ m →
      ∑ j ∈ (expandingSetW26 c).filter (fun j : Fin m => j.1 < u), (c.a j : ℝ) ≤
        geomSumW26 x ((expandingSetW26 c).filter (fun j : Fin m => j.1 < u)).card * L -
          δ * geomBonusW26 x ((expandingSetW26 c).filter (fun j : Fin m => j.1 < u)).card := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  intro u; induction u with
  | zero => intro _; simp [geomSumW26, geomBonusW26]
  | succ u ih =>
      intro hu
      have hlt : u < m := by omega
      have ih' := ih (by omega)
      set E_u := (expandingSetW26 c).filter (fun j : Fin m => j.1 < u)
      set E_u1 := (expandingSetW26 c).filter (fun j : Fin m => j.1 < u + 1)
      by_cases hmem : (⟨u, hlt⟩ : Fin m) ∈ expandingSetW26 c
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
        have hmb := universal_master_block_log_bound_with_drop_w26 c hnt hsuf ⟨u, hlt⟩; dsimp only at hmb
        change (c.a ⟨u, hlt⟩ : ℝ) < L + (x - 1) * (∑ j ∈ E_u, (c.a j : ℝ)) - ∑ j ∈ E_u, (c.d j : ℝ) at hmb
        have hD_ge : δ * (E_u.card : ℝ) ≤ ∑ j ∈ E_u, (c.d j : ℝ) := by
          calc δ * (E_u.card : ℝ) = ∑ _j ∈ E_u, δ := by simp [mul_comm]
            _ ≤ ∑ j ∈ E_u, (c.d j : ℝ) :=
              Finset.sum_le_sum (fun j hj => hδ j (Finset.mem_filter.mp hj).1)
        have hmul := mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ x - 1)
        have hgs := geomSumW26_mul_sub_one x E_u.card
        have hgb := geomBonusW26_mul_sub_one x E_u.card
        have ha_lt : (c.a ⟨u, hlt⟩ : ℝ) < x ^ E_u.card * L - δ * geomSumW26 x E_u.card := by
          have h1 : (x - 1) * (geomSumW26 x E_u.card * L - δ * geomBonusW26 x E_u.card) =
              x ^ E_u.card * L - L - δ * geomSumW26 x E_u.card + δ * (E_u.card : ℝ) := by
            calc (x - 1) * (geomSumW26 x E_u.card * L - δ * geomBonusW26 x E_u.card)
                = ((x - 1) * geomSumW26 x E_u.card) * L - δ * ((x - 1) * geomBonusW26 x E_u.card) := by ring
              _ = (x ^ E_u.card - 1) * L - δ * (geomSumW26 x E_u.card - (E_u.card : ℝ)) := by rw [hgs, hgb]
              _ = x ^ E_u.card * L - L - δ * geomSumW26 x E_u.card + δ * (E_u.card : ℝ) := by ring
          linarith
        rw [hset, Finset.sum_insert hnotmem, Finset.card_insert_of_notMem hnotmem,
            geomSumW26_succ, geomBonusW26_succ]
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
private lemma block_lt_x_pow_e_sub_bonus_w26 {m : ℕ} {δ : ℝ} (c' : W26GeneralMCircuitPos m)
    (hnt' : IsNontrivialMCircuitW26 c')
    (hsuf : ∀ s : ℕ, s ≤ m → prefixRatioW26 c' m ≤ prefixRatioW26 c' s)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW26 c' → δ ≤ (c'.d j : ℝ))
    (k : Fin m) :
    let K := ∑ j : Fin m, c'.a j
    let S := ∑ j : Fin m, (c'.a j + c'.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    (c'.a k : ℝ) < x ^ (expandingPrefixCountW26 c' k) * L - δ * geomSumW26 x (expandingPrefixCountW26 c' k) := by
  intro K S x L
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_gt1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hmb := universal_master_block_log_bound_with_drop_w26 c' hnt' hsuf k
  have hpre := expanding_prefix_sum_le_propagated_bonus_w26 c' hnt' hsuf hδ k.1 (le_of_lt k.2)
  dsimp only at hmb hpre
  set E_k := (expandingSetW26 c').filter (fun j : Fin m => j.1 < k.1)
  change (c'.a k : ℝ) < L + (x - 1) * (∑ j ∈ E_k, (c'.a j : ℝ)) - ∑ j ∈ E_k, (c'.d j : ℝ) at hmb
  change ∑ j ∈ E_k, (c'.a j : ℝ) ≤ geomSumW26 x E_k.card * L - δ * geomBonusW26 x E_k.card at hpre
  have hD_ge : δ * (E_k.card : ℝ) ≤ ∑ j ∈ E_k, (c'.d j : ℝ) := by
    calc δ * (E_k.card : ℝ) = ∑ _j ∈ E_k, δ := by simp [mul_comm]
      _ ≤ ∑ j ∈ E_k, (c'.d j : ℝ) :=
        Finset.sum_le_sum (fun j hj => hδ j (Finset.mem_filter.mp hj).1)
  have hmul := mul_le_mul_of_nonneg_left hpre (by linarith : (0 : ℝ) ≤ x - 1)
  have hgs := geomSumW26_mul_sub_one x E_k.card
  have hgb := geomBonusW26_mul_sub_one x E_k.card
  have h1 : (x - 1) * (geomSumW26 x E_k.card * L - δ * geomBonusW26 x E_k.card) =
      x ^ E_k.card * L - L - δ * geomSumW26 x E_k.card + δ * (E_k.card : ℝ) := by
    calc (x - 1) * (geomSumW26 x E_k.card * L - δ * geomBonusW26 x E_k.card)
        = ((x - 1) * geomSumW26 x E_k.card) * L - δ * ((x - 1) * geomBonusW26 x E_k.card) := by ring
      _ = (x ^ E_k.card - 1) * L - δ * (geomSumW26 x E_k.card - (E_k.card : ℝ)) := by rw [hgs, hgb]
      _ = x ^ E_k.card * L - L - δ * geomSumW26 x E_k.card + δ * (E_k.card : ℝ) := by ring
  change (c'.a k : ℝ) < x ^ E_k.card * L - δ * geomSumW26 x E_k.card
  linarith

private lemma rotateMCircuitW26_expanding_drop_ge {m : ℕ} {δ : ℝ} (c : W26GeneralMCircuitPos m)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW26 c → δ ≤ (c.d j : ℝ)) (r : ℕ) :
    ∀ j : Fin m, j ∈ expandingSetW26 (rotateMCircuitW26 c r) → δ ≤ ((rotateMCircuitW26 c r).d j : ℝ) := by
  intro j hj
  have hm0 : 0 < m := by have := c.hm; omega
  have hmem : (⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW26 c := by
    simp only [expandingSetW26, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  exact hδ _ hmem


private lemma sigPrefixCountW26_eq_card {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (k : ℕ) :
    sigPrefixCountW26 hm σ r k =
      ((Finset.range k).filter (fun i => σ ⟨(i + r.1) % m, Nat.mod_lt _ hm⟩)).card := by
  induction k with
  | zero => simp [sigPrefixCountW26]
  | succ k ih =>
      simp only [sigPrefixCountW26, Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), ih]
      · rw [ih, add_zero]

private lemma sigPrefixCountW26_le_self {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (k : ℕ) :
    sigPrefixCountW26 hm σ r k ≤ k := by
  induction k with
  | zero => simp [sigPrefixCountW26]
  | succ k ih => simp only [sigPrefixCountW26]; split_ifs <;> omega

private lemma sigWeightNumAuxW26_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {p q : ℕ} (hq : 1 ≤ q) : ∀ n : ℕ, n ≤ m →
    (sigWeightNumAuxW26 hm σ r p q n : ℝ) =
      (q : ℝ) ^ m * ∑ k ∈ Finset.range n, ((p : ℝ) / (q : ℝ)) ^ (sigPrefixCountW26 hm σ r k) := by
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  intro n; induction n with
  | zero => intro _; simp [sigWeightNumAuxW26]
  | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [sigWeightNumAuxW26, Nat.cast_add, ih', Finset.sum_range_succ, mul_add]
      congr 1
      have he_le : sigPrefixCountW26 hm σ r n ≤ m := le_trans (sigPrefixCountW26_le_self hm σ r n) (by omega)
      have hqm : (q : ℝ) ^ m = (q : ℝ) ^ (sigPrefixCountW26 hm σ r n) * (q : ℝ) ^ (m - sigPrefixCountW26 hm σ r n) := by
        rw [← pow_add, Nat.add_sub_cancel' he_le]
      push_cast; rw [div_pow, hqm]; field_simp

private lemma sigWeightNumW26_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {p q : ℕ} (hq : 1 ≤ q) :
    (sigWeightNumW26 hm σ r p q : ℝ) = (q : ℝ) ^ m * sigWeightW26 ((p : ℝ) / (q : ℝ)) hm σ r :=
  sigWeightNumAuxW26_cast hm σ r hq m le_rfl

private lemma sigWeightW26_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    sigWeightW26 x hm σ r ≤ sigWeightW26 y hm σ r := by
  unfold sigWeightW26
  exact Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ hx hxy _)

private lemma sigBonusW26_mul_sub_one (x : ℝ) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) :
    (x - 1) * sigBonusW26 x hm σ r = sigWeightW26 x hm σ r - (m : ℝ) := by
  unfold sigBonusW26 sigWeightW26
  rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.range m, (x - 1) * geomSumW26 x (sigPrefixCountW26 hm σ r k)
      = ∑ k ∈ Finset.range m, (x ^ (sigPrefixCountW26 hm σ r k) - 1) :=
        Finset.sum_congr rfl (fun k _ => geomSumW26_mul_sub_one x _)
    _ = (∑ k ∈ Finset.range m, x ^ (sigPrefixCountW26 hm σ r k)) - ∑ _k ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_sub_distrib _ _
    _ = (∑ k ∈ Finset.range m, x ^ (sigPrefixCountW26 hm σ r k)) - (m : ℝ) := by simp

private lemma sigBonusW26_eq_div {x : ℝ} (hx : x ≠ 1) {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) :
    sigBonusW26 x hm σ r = (sigWeightW26 x hm σ r - (m : ℝ)) / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff hne, mul_comm]; exact sigBonusW26_mul_sub_one x hm σ r

private lemma sigBonusW26_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    sigBonusW26 x hm σ r ≤ sigBonusW26 y hm σ r := by
  unfold sigBonusW26
  exact Finset.sum_le_sum (fun k _ => geomSumW26_mono hx hxy _)

private lemma sigBonusW26_nonneg {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m)
    (σ : Fin m → Bool) (r : Fin m) :
    0 ≤ sigBonusW26 x hm σ r := by
  unfold sigBonusW26
  exact Finset.sum_nonneg (fun k _ => geomSumW26_nonneg hx _)

private lemma sigWeightW26_eq_sum_pow {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    (p : Fin m → ℕ) (hp : ∀ k : Fin m, sigPrefixCountW26 hm σ r k.1 = p k) (x : ℝ) :
    sigWeightW26 x hm σ r = ∑ k : Fin m, x ^ (p k) := by
  unfold sigWeightW26
  rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ sigPrefixCountW26 hm σ r k) m]
  exact Finset.sum_congr rfl (fun k _ => by rw [hp k])

end CoreStructuresAndUltraSharpLogBounds


/-! ### §1. Universal Arbitrary-Topology Cyclic Signature Propagated `-d_j`-Bonus Theorem (`[KI2A]` + `[KJ2A]`++!) -/

section UniversalCyclicSignaturePropagatedBonus

private lemma universal_exact_propagated_drop_bonus_all_m_circuits_w26 {m : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (c : W26GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW26 c)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW26 c → δ ≤ (c.d j : ℝ)) :
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∃ r0 : Fin m,
      let c' := rotateMCircuitW26 c r0.1
      let W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW26 c' k)
      (⟨m - 1, by have := c.hm; omega⟩ ∉ expandingSetW26 c') ∧
      ((expandingSetW26 c).Nonempty → ⟨0, by have := c.hm; omega⟩ ∈ expandingSetW26 c') ∧
      (∀ k : Fin m, (c'.a k : ℝ) < x ^ (expandingPrefixCountW26 c' k) * L - δ * geomSumW26 x (expandingPrefixCountW26 c' k)) ∧
      ((K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1))) ∧
      (∀ W_star : ℝ, W_E ≤ W_star → δ * W_star ≤ (x - 1) * (K : ℝ) →
        (K : ℝ) < W_star * L - δ * ((W_star - (m : ℝ)) / (x - 1))) := by
  intro K S x L
  have hm1 := c.hm
  have hm0 : 0 < m := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w26.1
  have hx_gt1 : 1 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  have hxm1_ne : x - 1 ≠ 0 := ne_of_gt hxm1_pos
  have h3lt := (w26_nontrivial_r_ge_five_and_bernoulli c hnt).1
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
  obtain ⟨r0, hsuf, hlast_notE, hstart⟩ := exists_raney_boundary_suffix_le_one_w26 c hnt
  refine ⟨r0, hlast_notE, hstart, ?_⟩
  set c' := rotateMCircuitW26 c r0.1
  set W_E : ℝ := ∑ k : Fin m, x ^ (expandingPrefixCountW26 c' k)
  have hnt' := rotateMCircuitW26_nontrivial c hnt r0.1
  have hsums := rotateMCircuitW26_sums c r0.1
  have hδ' := rotateMCircuitW26_expanding_drop_ge c hδ r0.1
  have hpt : ∀ k : Fin m,
      (c'.a k : ℝ) < x ^ (expandingPrefixCountW26 c' k) * L - δ * geomSumW26 x (expandingPrefixCountW26 c' k) := by
    intro k
    have hb := block_lt_x_pow_e_sub_bonus_w26 c' hnt' hsuf hδ' k
    dsimp only at hb; rw [hsums.1, hsums.2.2] at hb; exact hb
  have hbon_sum : (∑ k : Fin m, geomSumW26 x (expandingPrefixCountW26 c' k)) = (W_E - (m : ℝ)) / (x - 1) := by
    rw [eq_div_iff hxm1_ne, mul_comm, Finset.mul_sum]
    calc ∑ k : Fin m, (x - 1) * geomSumW26 x (expandingPrefixCountW26 c' k)
        = ∑ k : Fin m, (x ^ (expandingPrefixCountW26 c' k) - 1) :=
          Finset.sum_congr rfl (fun k _ => geomSumW26_mul_sub_one x _)
      _ = (∑ k : Fin m, x ^ (expandingPrefixCountW26 c' k)) - ∑ _k : Fin m, (1 : ℝ) :=
          Finset.sum_sub_distrib _ _
      _ = W_E - (m : ℝ) := by simp [W_E]
  have hglob : (K : ℝ) < W_E * L - δ * ((W_E - (m : ℝ)) / (x - 1)) := by
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hpt k)
    rw [← Nat.cast_sum, hsums.1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hbon_sum] at hsum
    exact hsum
  have hWE_pos : 0 < W_E := by
    have h1 : (m : ℝ) ≤ W_E := by
      calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
        _ ≤ ∑ k : Fin m, x ^ (expandingPrefixCountW26 c' k) :=
          Finset.sum_le_sum (fun k _ => one_le_pow₀ (le_of_lt hx_gt1))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    linarith
  have hWE_ge_m : (m : ℝ) ≤ W_E := by
    calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
      _ ≤ ∑ k : Fin m, x ^ (expandingPrefixCountW26 c' k) :=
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
private lemma neg_log_bernoulli_bound_w26 {m g p q K S : ℕ}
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
private lemma universal_propagated_bonus_fractional_resonance_r_kill_w26 {m g p q : ℕ} {W E_bon δ : ℝ}
    (c : W26GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW26 c)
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
  obtain ⟨h3lt, hdiv⟩ := w26_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨_, hbern⟩ := hdiv hgS hgK
  have hL_lt := neg_log_bernoulli_bound_w26 hm1 h3lt hgK hK1 hq hbern hfrac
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
private lemma two_branch_propagated_bonus_r_kill_helper_w26
    {m g p1 p2 q2 Rmax : ℕ} {W Wlo Whi E_bon Elo δ xhi : ℝ}
    (c : W26GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW26 c)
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
  obtain ⟨_, hdiv⟩ := w26_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨hr5, _⟩ := hdiv hgS hgK
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hxW_lt : (Real.log 3 / Real.log 2) * W ≤ xhi * Whi :=
    mul_le_mul (le_of_lt hx_hi) hW_hi (le_of_lt hW_pos) (by linarith [log3_div_log2_ultra_sharp_bounds_w26.1])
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
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w26 c hnt hgS hgK (by decide) hW_pos hK_lt hfp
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
    have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w26 c hnt hgS hgK hq2 hW_pos hK_lt hfp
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
nontrivial positive `3x + 1` `m`-circuit `c` satisfying `HasExpandingMaskW26 σ c`, and **EVERY**
`δ ≥ 0` with `∀ j ∈ expandingSetW26 c, δ ≤ (c.d j : ℝ)` (`δ = 1` unconditionally via `c.hd_pos`!):
there exist a Raney-boundary rotation `r0 : Fin m` (`c' := rotateMCircuitW26 c r0.1`) and a
cyclic signature alignment `r_opt : Fin m` such that:
1. **Pointwise Prefix Dominance**: `∀ k : Fin m, expandingPrefixCountW26 c' k ≤ sigPrefixCountW26 hm0 σ r_opt k.1`;
2. **Weight Dominance**: `W_E(c') ≤ sigWeightW26 x hm0 σ r_opt`;
3. **Exact-Signature `(- | +)` Boundary Sharpening**: if `HasExactExpandingSignatureW26 σ c` and
   `(expandingSetW26 c).Nonempty`, then `σ r_opt = true ∧ σ ⟨(m - 1 + r_opt.1) % m, _⟩ = false`;
4. **Universal Propagated `-d_j`-Bonus Ceiling**: for **ANY** upper envelope `W_star` dominating
   `sigWeightW26 x hm0 σ r_opt` (in particular, ANY `W_star` with `∀ r : Fin m, sigWeightW26 x hm0 σ r ≤ W_star`!)
   satisfying `δ * W_star ≤ (x - 1) * K`:
   **`(K : ℝ) < W_star * L - δ * ((W_star - m) / (x - 1))`**! -/
private lemma universal_cyclic_mask_propagated_drop_bonus_w26 {m : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (σ : Fin m → Bool) (c : W26GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW26 c)
    (hmask : HasExpandingMaskW26 σ c)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW26 c → δ ≤ (c.d j : ℝ)) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    let x : ℝ := Real.log 3 / Real.log 2
    let L : ℝ := Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2
    ∃ r0 r_opt : Fin m,
      let c' := rotateMCircuitW26 c r0.1
      (∀ k : Fin m, expandingPrefixCountW26 c' k ≤ sigPrefixCountW26 hm0 σ r_opt k.1) ∧
      ((∑ k : Fin m, x ^ (expandingPrefixCountW26 c' k)) ≤ sigWeightW26 x hm0 σ r_opt) ∧
      ((∀ j : Fin m, j ∈ expandingSetW26 c ↔ σ ⟨(j.1 + (r_opt.1 + m - r0.1) % m) % m, Nat.mod_lt _ hm0⟩ = true) →
        (expandingSetW26 c).Nonempty →
        σ r_opt = true ∧ σ ⟨(m - 1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = false) ∧
      (∀ W_star : ℝ, sigWeightW26 x hm0 σ r_opt ≤ W_star → δ * W_star ≤ (x - 1) * (K : ℝ) →
        (K : ℝ) < W_star * L - δ * ((W_star - (m : ℝ)) / (x - 1))) := by
  intro hm0 K S x L
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w26.1
  have hx_gt1 : 1 < x := by linarith
  obtain ⟨r0, hlast_notE, hstart, _, _, htrans⟩ :=
    universal_exact_propagated_drop_bonus_all_m_circuits_w26 hδ_nn c hnt hδ
  obtain ⟨s, hs⟩ := hmask
  set c' := rotateMCircuitW26 c r0.1
  set r_opt : Fin m := ⟨(r0.1 + s.1) % m, Nat.mod_lt _ hm0⟩
  refine ⟨r0, r_opt, ?_⟩
  have hmask' : ∀ j : Fin m, j ∈ expandingSetW26 c' →
      σ ⟨(j.1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ = true := by
    intro j hj
    have hj_c : (⟨(j.1 + r0.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ expandingSetW26 c := by
      simp only [expandingSetW26, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    have h1 := hs _ hj_c
    have hidx : (⟨((j.1 + r0.1) % m + s.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨(j.1 + r_opt.1) % m, Nat.mod_lt _ hm0⟩ := by
      apply Fin.ext; dsimp only [r_opt]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
    rwa [hidx] at h1
  have hpt : ∀ k : Fin m, expandingPrefixCountW26 c' k ≤ sigPrefixCountW26 hm0 σ r_opt k.1 := by
    intro k
    rw [sigPrefixCountW26_eq_card]
    unfold expandingPrefixCountW26
    refine Finset.card_le_card_of_injOn (fun j : Fin m => j.1) ?_ (fun i _ j _ hij => Fin.ext hij)
    intro j hj
    have hjE := (Finset.mem_filter.mp hj).1
    have hjlt := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨hjlt, hmask' j hjE⟩
  have hWE_le : (∑ k : Fin m, x ^ (expandingPrefixCountW26 c' k)) ≤ sigWeightW26 x hm0 σ r_opt := by
    unfold sigWeightW26
    rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ sigPrefixCountW26 hm0 σ r_opt k) m]
    exact Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) (hpt k))
  have hbdry : (∀ j : Fin m, j ∈ expandingSetW26 c ↔ σ ⟨(j.1 + (r_opt.1 + m - r0.1) % m) % m, Nat.mod_lt _ hm0⟩ = true) →
      (expandingSetW26 c).Nonempty →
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
      have hj0E : j0 ∈ expandingSetW26 c := (hexact j0).mpr (by rw [hj0_idx]; exact htrue)
      have hlastE : ⟨m - 1, by omega⟩ ∈ expandingSetW26 c' := by
        simp only [expandingSetW26, Finset.mem_filter, Finset.mem_univ, true_and] at hj0E ⊢
        exact hj0E
      exact hlast_notE hlastE
    exact ⟨h0_true, hm1_false⟩
  exact ⟨hpt, hWE_le, hbdry, fun W_star hW hδW => htrans W_star (le_trans hWE_le hW) hδW⟩


end UniversalCyclicSignaturePropagatedBonus

/-! ### §1. Mod-32 Algebraic Sieve & Incremental `O(R_0)` 5-Rung Ladder up to `r ≥ 306` (`3^{306} = 9.979 × 10^{145}`!) -/

section Mod32SieveAndRThreeHundredSixLadder

/-- Odd part of a natural number (well-founded recursion on all `ℕ`). -/
def oddPartW26 (x : ℕ) : ℕ :=
  if h : x = 0 then 0
  else if x % 2 = 0 then oddPartW26 (x / 2)
  else x
termination_by x

/-- Exact Syracuse map `x ↦ oddPart (3 * x + 1)` on all `ℕ`. -/
def syrStepW26 (x : ℕ) : ℕ := oddPartW26 (3 * x + 1)

/-- Pure structural-recursion fuel-bounded halving (for instant kernel `decide`!). -/
def divTwoFuelW26 : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % 2 = 0 then divTwoFuelW26 fuel (x / 2) else x

/-- Pure structural-recursion drop-below verifier (returns `true` iff `cur` drops `< n` in `≤ steps` verified Syracuse steps). -/
def dropsBelowAuxW26 (n : ℕ) : ℕ → ℕ → Bool
  | 0, cur => decide (cur < n)
  | steps + 1, cur =>
      if cur < n then true
      else
        let nxt := divTwoFuelW26 16 (3 * cur + 1)
        if nxt % 2 == 1 then dropsBelowAuxW26 n steps nxt else false

/-- Checks that every odd integer `2 * (start + k) + 3` for `0 ≤ k < count` drops strictly below itself in `≤ maxSteps` Syracuse steps. -/
def checkOddRangeDropW26 (start count maxSteps : ℕ) : Bool :=
  (List.range count).all (fun k => dropsBelowAuxW26 (2 * (start + k) + 3) maxSteps (2 * (start + k) + 3))

/-- Block entry valley `y_j = 2 ^ (c.a j) * c.w j - 1` of an `m`-circuit `c`. -/
def valleyW26 {m : ℕ} (c : W26GeneralMCircuitPos m) (j : Fin m) : ℕ :=
  2 ^ c.a j * c.w j - 1

private lemma valleyW26_odd {m : ℕ} (c : W26GeneralMCircuitPos m) (j : Fin m) :
    valleyW26 c j % 2 = 1 := by
  unfold valleyW26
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

private lemma valleyW26_eq {m : ℕ} (c : W26GeneralMCircuitPos m) (j : Fin m) :
    have hm0 : 0 < m := by have := c.hm; omega
    valleyW26 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j) =
      3 ^ c.a j * valleyW26 c j + (3 ^ c.a j - 2 ^ c.a j) := by
  have hm0 : 0 < m := by have := c.hm; omega
  dsimp only
  unfold valleyW26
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

private lemma oddPartW26_mul_two_pow (k : ℕ) {z : ℕ} (hz : z % 2 = 1) :
    oddPartW26 (2 ^ k * z) = z := by
  induction k with
  | zero =>
      rw [pow_zero, one_mul]
      unfold oddPartW26
      have hne : z ≠ 0 := by omega
      have hno : ¬ z % 2 = 0 := by omega
      simp [hne, hno]
  | succ k ih =>
      rw [pow_succ', mul_assoc]
      have hne : 2 * (2 ^ k * z) ≠ 0 := by
        have hz0 : 0 < z := by omega
        positivity
      have hev : (2 * (2 ^ k * z)) % 2 = 0 := by omega
      conv_lhs => unfold oddPartW26
      simp only [hne, hev, ↓reduceDIte, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ih

private lemma divTwoFuelW26_eq_oddPartW26 (fuel : ℕ) : ∀ x : ℕ,
    divTwoFuelW26 fuel x % 2 = 1 → divTwoFuelW26 fuel x = oddPartW26 x := by
  induction fuel with
  | zero =>
      intro x hx
      dsimp only [divTwoFuelW26] at hx ⊢
      unfold oddPartW26
      have hne : x ≠ 0 := by omega
      have hno : ¬ x % 2 = 0 := by omega
      simp [hne, hno]
  | succ fuel ih =>
      intro x hx
      dsimp only [divTwoFuelW26] at hx ⊢
      by_cases hev : x % 2 = 0
      · simp only [hev, ↓reduceIte] at hx ⊢
        have hne : x ≠ 0 := by
          intro h0; subst h0
          have hz : ∀ f : ℕ, divTwoFuelW26 f 0 = 0 := fun f => by
            induction f with
            | zero => rfl
            | succ f ihf => simp [divTwoFuelW26, ihf]
          rw [Nat.zero_div, hz] at hx; omega
        conv_rhs => unfold oddPartW26
        simp only [hne, hev, ↓reduceDIte, ↓reduceIte]
        exact ih (x / 2) hx
      · simp only [hev, ↓reduceIte] at hx ⊢
        have hne : x ≠ 0 := by omega
        conv_rhs => unfold oddPartW26
        simp only [hne, hev, ↓reduceDIte, ↓reduceIte]

private lemma dropsBelowAuxW26_sound (n : ℕ) : ∀ steps cur : ℕ,
    dropsBelowAuxW26 n steps cur = true → ∃ k ≤ steps, syrStepW26^[k] cur < n := by
  intro steps; induction steps with
  | zero =>
      intro cur h
      simp only [dropsBelowAuxW26, decide_eq_true_eq] at h
      exact ⟨0, le_rfl, h⟩
  | succ steps ih =>
      intro cur h
      dsimp only [dropsBelowAuxW26] at h
      by_cases hlt : cur < n
      · exact ⟨0, Nat.zero_le _, hlt⟩
      · simp only [hlt, ↓reduceIte] at h
        by_cases hodd : (divTwoFuelW26 16 (3 * cur + 1) % 2 == 1) = true
        · simp only [hodd, ↓reduceIte] at h
          have hodd' : divTwoFuelW26 16 (3 * cur + 1) % 2 = 1 := by simpa using hodd
          have heq : divTwoFuelW26 16 (3 * cur + 1) = syrStepW26 cur :=
            divTwoFuelW26_eq_oddPartW26 16 (3 * cur + 1) hodd'
          obtain ⟨k, hk, hlt'⟩ := ih (divTwoFuelW26 16 (3 * cur + 1)) h
          rw [heq] at hlt'
          exact ⟨k + 1, by omega, by simpa [Function.iterate_succ_apply] using hlt'⟩
        · simp only [hodd] at h; contradiction

private lemma checkOddRangeDropW26_sound {start count maxSteps : ℕ}
    (hcert : checkOddRangeDropW26 start count maxSteps = true) :
    ∀ k < count, ∃ t ≤ maxSteps, syrStepW26^[t] (2 * (start + k) + 3) < 2 * (start + k) + 3 := by
  intro k hk
  unfold checkOddRangeDropW26 at hcert
  rw [List.all_eq_true] at hcert
  have hmem : k ∈ List.range count := List.mem_range.mpr hk
  exact dropsBelowAuxW26_sound _ maxSteps _ (hcert k hmem)

/-- **EXACT SYRACUSE ORBIT EMBEDDING FOR ANY `m`-CIRCUIT**:
Every `W26GeneralMCircuitPos m` embeds faithfully into `syrStepW26` with strictly increasing ascent states,
so the minimum block valley `y_min := min_j valleyW26 c j` satisfies `∀ k : ℕ, y_min ≤ syrStepW26^[k] y_min`
AND (for nontrivial circuits) `3 ≤ y_min`! -/
private lemma mcircuit_ymin_syracuse_invariant_w26 {m : ℕ} (c : W26GeneralMCircuitPos m)
    (hnt : IsNontrivialMCircuitW26 c) :
    ∃ j_min : Fin m, 3 ≤ valleyW26 c j_min ∧ valleyW26 c j_min % 2 = 1 ∧
      (∀ j : Fin m, valleyW26 c j_min ≤ valleyW26 c j) ∧
      (∀ k : ℕ, valleyW26 c j_min ≤ syrStepW26^[k] (valleyW26 c j_min)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hw_pos : ∀ j : Fin m, 1 ≤ c.w j := fun j => by have := c.hw_odd j; omega
  -- Define intermediate odd states `orbitState j t := 3^t * 2^(c.a j - t) * c.w j - 1` for `t < c.a j`!
  let orbitState : Fin m → ℕ → ℕ := fun j t => 3 ^ t * 2 ^ (c.a j - t) * c.w j - 1
  have horb0 : ∀ j : Fin m, orbitState j 0 = valleyW26 c j := fun j => by
    dsimp only [orbitState, valleyW26]; rw [pow_zero, one_mul, Nat.sub_zero]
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
  have horb_ge_y : ∀ (j : Fin m) {t : ℕ}, t < c.a j → valleyW26 c j ≤ orbitState j t := by
    intro j t ht
    have hle : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by decide) t
    have hprod : 2 ^ c.a j * c.w j ≤ 3 ^ t * 2 ^ (c.a j - t) * c.w j := by
      rw [show 2 ^ c.a j = 2 ^ t * 2 ^ (c.a j - t) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      exact Nat.mul_le_mul_right (c.w j) (Nat.mul_le_mul_right _ hle)
    dsimp only [orbitState, valleyW26]; omega
  have horb_step_inner : ∀ (j : Fin m) {t : ℕ}, t + 1 < c.a j →
      syrStepW26 (orbitState j t) = orbitState j (t + 1) := by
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
    unfold syrStepW26; rw [heq3]; exact oddPartW26_mul_two_pow 1 hodd'
  have horb_step_end : ∀ (j : Fin m),
      syrStepW26 (orbitState j (c.a j - 1)) = valleyW26 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ := by
    intro j
    have haj := c.ha_pos j
    have hsub1 : c.a j - (c.a j - 1) = 1 := by omega
    have h3a : 3 ^ c.a j = 3 * 3 ^ (c.a j - 1) := by rw [← pow_succ', Nat.sub_add_cancel haj]
    have h3w : 3 * (3 ^ (c.a j - 1) * 2 ^ (c.a j - (c.a j - 1)) * c.w j) = 2 * (3 ^ c.a j * c.w j) := by
      rw [hsub1, pow_one, h3a]; ring
    obtain ⟨hge2, _⟩ := horb_even_pos j (by omega : c.a j - 1 < c.a j)
    have hst := c.hstep j
    have heq3 : 3 * orbitState j (c.a j - 1) + 1 =
        2 ^ (c.d j + 1) * valleyW26 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ := by
      dsimp only [orbitState, valleyW26]
      have h3w_pos : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) (hw_pos j)
      rw [pow_succ', show 2 * 2 ^ c.d j * (2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1) =
          2 * (2 ^ c.d j * (2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1)) by ring, ← hst]
      omega
    unfold syrStepW26; rw [heq3]
    exact oddPartW26_mul_two_pow (c.d j + 1) (valleyW26_odd c _)
  -- Pick minimum `j_min` of `valleyW26 c`: prove `3 ≤ valleyW26 c j_min` AND orbit invariance!
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ (valleyW26 c) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  have hmin_all : ∀ j : Fin m, valleyW26 c j_min ≤ valleyW26 c j := fun j => hj_min j (Finset.mem_univ j)
  have hge3 : 3 ≤ valleyW26 c j_min := by
    have hodd := valleyW26_odd c j_min
    by_contra hlt; push Not at hlt
    have hy1 : valleyW26 c j_min = 1 := by omega
    have hstep1 : ∀ j : Fin m, valleyW26 c j = 1 → valleyW26 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ = 1 := by
      intro j hj1
      have h2w : 2 ^ c.a j * c.w j = 2 := by
        unfold valleyW26 at hj1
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
      have hyn := valleyW26_odd c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩
      unfold valleyW26 at hyn ⊢
      have hyn1 : 1 ≤ 2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1 := by omega
      have hst' : 2 ^ c.d j * (2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ - 1) = 2 := by
        simpa using hst.symm
      nlinarith only [hst', hd1, hyn1]
    have hall1 : ∀ k : ℕ, valleyW26 c ⟨(j_min.1 + k) % m, Nat.mod_lt _ hm0⟩ = 1 := fun k => by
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
    unfold valleyW26 at hreach
    have hpos : 1 ≤ 2 ^ c.a j_nt * c.w j_nt := Nat.mul_pos (by positivity) (hw_pos j_nt)
    omega
  have horb_mem : ∀ k : ℕ, ∃ (j : Fin m) (t : ℕ), t < c.a j ∧ syrStepW26^[k] (valleyW26 c j_min) = orbitState j t := by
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
  refine ⟨j_min, hge3, valleyW26_odd c j_min, hmin_all, fun k => ?_⟩
  obtain ⟨j, t, ht, heqk⟩ := horb_mem k
  rw [heqk]
  exact le_trans (hmin_all j) (horb_ge_y j ht)

/-- **UNIVERSAL PURE-`ℕ` `Y`-FLOOR PRODUCT IDENTITY (`∀ Y ≥ 1, ∀ a ≥ 1`)**:
`Y ^ (a - 1) * (Y * 3 ^ a + (3 ^ a - 2 ^ a)) ≤ (3 * Y + 1) ^ a`! -/
private lemma Y_pow_three_sub_two_le_w26 (Y : ℕ) : ∀ a : ℕ, 1 ≤ a →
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
private lemma mcircuit_Y_floor_product_bound_w26 {m Y : ℕ} (c : W26GeneralMCircuitPos m)
    (hY : ∀ j : Fin m, Y ≤ valleyW26 c j) :
    Y ^ (∑ j : Fin m, c.a j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j)) ≤
      (3 * Y + 1) ^ (∑ j : Fin m, c.a j) := by
  have hm0 : 0 < m := by have := c.hm; omega
  have hblk : ∀ j : Fin m,
      Y ^ (c.a j) * (valleyW26 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j)) ≤
        (3 * Y + 1) ^ (c.a j) * valleyW26 c j := by
    intro j
    have heq := valleyW26_eq c j
    dsimp only at heq
    have hYj := hY j
    have h1 : Y * (valleyW26 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j)) ≤
        valleyW26 c j * (Y * 3 ^ (c.a j) + (3 ^ (c.a j) - 2 ^ (c.a j))) := by
      rw [heq]; nlinarith
    have h2 := Y_pow_three_sub_two_le_w26 Y (c.a j) (c.ha_pos j)
    have hYa : Y ^ (c.a j) = Y ^ (c.a j - 1) * Y := by
      rw [← pow_succ, Nat.sub_add_cancel (c.ha_pos j)]
    calc Y ^ (c.a j) * (valleyW26 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j))
        = Y ^ (c.a j - 1) * (Y * (valleyW26 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ * 2 ^ (c.a j + c.d j))) := by
          rw [hYa, mul_assoc]
      _ ≤ Y ^ (c.a j - 1) * (valleyW26 c j * (Y * 3 ^ (c.a j) + (3 ^ (c.a j) - 2 ^ (c.a j)))) :=
          Nat.mul_le_mul_left _ h1
      _ = (Y ^ (c.a j - 1) * (Y * 3 ^ (c.a j) + (3 ^ (c.a j) - 2 ^ (c.a j)))) * valleyW26 c j := by ring
      _ ≤ (3 * Y + 1) ^ (c.a j) * valleyW26 c j := Nat.mul_le_mul_right _ h2
  have hprod := Finset.prod_le_prod (s := Finset.univ) (fun j _ => hblk j)
  have hpy_eq : ∏ j : Fin m, valleyW26 c ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩ = ∏ j : Fin m, valleyW26 c j :=
    Fintype.prod_bijective (fun j : Fin m => ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩)
      (rotate_bijective_w26 hm0 1) _ _ (fun _ => rfl)
  have hpy_pos : 0 < ∏ j : Fin m, valleyW26 c j :=
    Finset.prod_pos (fun j _ => by have := valleyW26_odd c j; omega)
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
  rw [hpy_eq] at hprod
  have hrew : (∏ j : Fin m, valleyW26 c j) * (Y ^ (∑ j : Fin m, c.a j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j))) ≤
      (∏ j : Fin m, valleyW26 c j) * (3 * Y + 1) ^ (∑ j : Fin m, c.a j) := by
    calc (∏ j : Fin m, valleyW26 c j) * (Y ^ (∑ j : Fin m, c.a j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j)))
        = Y ^ (∑ j : Fin m, c.a j) * ((∏ j : Fin m, valleyW26 c j) * 2 ^ (∑ j : Fin m, (c.a j + c.d j))) := by ring
      _ ≤ (3 * Y + 1) ^ (∑ j : Fin m, c.a j) * ∏ j : Fin m, valleyW26 c j := hprod
      _ = (∏ j : Fin m, valleyW26 c j) * (3 * Y + 1) ^ (∑ j : Fin m, c.a j) := by ring
  exact Nat.le_of_mul_le_mul_left hrew hpy_pos


private lemma oddPartW26_le_self (x : ℕ) : oddPartW26 x ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
      unfold oddPartW26
      split_ifs with h0 hev
      · omega
      · exact le_trans (ih (x / 2) (Nat.div_lt_self (by omega) (by decide))) (Nat.div_le_self x 2)
      · exact le_rfl

private lemma oddPartW26_two_mul (q : ℕ) : oddPartW26 (2 * q) = oddPartW26 q := by
  by_cases hq : q = 0
  · subst hq; rfl
  · have hne : 2 * q ≠ 0 := by omega
    have hev : (2 * q) % 2 = 0 := by omega
    conv_lhs => unfold oddPartW26
    simp only [hne, hev, ↓reduceDIte, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private lemma oddPartW26_two_pow_mul (k q : ℕ) : oddPartW26 (2 ^ k * q) = oddPartW26 q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, oddPartW26_two_mul, ih]

private lemma oddPartW26_le_of_two_pow_mul (k q : ℕ) : oddPartW26 (2 ^ k * q) ≤ q := by
  rw [oddPartW26_two_pow_mul]; exact oddPartW26_le_self q

/-- **EXACT MOD-32 ALGEBRAIC SYRACUSE DROP SIEVE**:
Kills `75%` (`12/16`) of ALL odd integers `n ≥ 3` symbolically in `≤ 3` Syracuse steps:
- `n ≡ 1 (mod 4)` (`1, 5, 9, 13, 17, 21, 25, 29 mod 32`): drops in **1 step**;
- `n ≡ 3 (mod 16)` (`3, 19 mod 32`): drops in **2 steps**;
- `n ≡ 11 (mod 32)` & `n ≡ 23 (mod 32)`: drop in **3 steps**!
Only `{7, 15, 27, 31} (mod 32)` remain! -/
private lemma mod32_algebraic_sieve_drop_w26 {n : ℕ} (hn3 : 3 ≤ n) (hodd : n % 2 = 1)
    (hnot : n % 32 ≠ 7 ∧ n % 32 ≠ 15 ∧ n % 32 ≠ 27 ∧ n % 32 ≠ 31) :
    ∃ t ≤ 3, syrStepW26^[t] n < n := by
  by_cases h4 : n % 4 = 1
  · refine ⟨1, by decide, ?_⟩
    set k := n / 4
    have hnk : n = 4 * k + 1 := by omega
    have hk1 : 1 ≤ k := by omega
    have heq : 3 * n + 1 = 2 ^ 2 * (3 * k + 1) := by omega
    have hle : syrStepW26 n ≤ 3 * k + 1 := by
      unfold syrStepW26; rw [heq]; exact oddPartW26_le_of_two_pow_mul 2 (3 * k + 1)
    simp only [Function.iterate_one]; omega
  · by_cases h16 : n % 16 = 3
    · refine ⟨2, by decide, ?_⟩
      set k := n / 16
      have hnk : n = 16 * k + 3 := by omega
      have hs1 : syrStepW26 n = 24 * k + 5 := by
        unfold syrStepW26
        rw [show 3 * n + 1 = 2 ^ 1 * (24 * k + 5) by omega]
        exact oddPartW26_mul_two_pow 1 (by omega)
      have hs2 : syrStepW26 (24 * k + 5) ≤ 9 * k + 2 := by
        unfold syrStepW26
        rw [show 3 * (24 * k + 5) + 1 = 2 ^ 3 * (9 * k + 2) by omega]
        exact oddPartW26_le_of_two_pow_mul 3 (9 * k + 2)
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hs1]
      omega
    · by_cases h11 : n % 32 = 11
      · refine ⟨3, le_rfl, ?_⟩
        set k := n / 32
        have hnk : n = 32 * k + 11 := by omega
        have hs1 : syrStepW26 n = 48 * k + 17 := by
          unfold syrStepW26
          rw [show 3 * n + 1 = 2 ^ 1 * (48 * k + 17) by omega]
          exact oddPartW26_mul_two_pow 1 (by omega)
        have hs2 : syrStepW26 (48 * k + 17) = 36 * k + 13 := by
          unfold syrStepW26
          rw [show 3 * (48 * k + 17) + 1 = 2 ^ 2 * (36 * k + 13) by omega]
          exact oddPartW26_mul_two_pow 2 (by omega)
        have hs3 : syrStepW26 (36 * k + 13) ≤ 27 * k + 10 := by
          unfold syrStepW26
          rw [show 3 * (36 * k + 13) + 1 = 2 ^ 2 * (27 * k + 10) by omega]
          exact oddPartW26_le_of_two_pow_mul 2 (27 * k + 10)
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hs1, hs2]
        omega
      · have h23 : n % 32 = 23 := by omega
        refine ⟨3, le_rfl, ?_⟩
        set k := n / 32
        have hnk : n = 32 * k + 23 := by omega
        have hs1 : syrStepW26 n = 48 * k + 35 := by
          unfold syrStepW26
          rw [show 3 * n + 1 = 2 ^ 1 * (48 * k + 35) by omega]
          exact oddPartW26_mul_two_pow 1 (by omega)
        have hs2 : syrStepW26 (48 * k + 35) = 72 * k + 53 := by
          unfold syrStepW26
          rw [show 3 * (48 * k + 35) + 1 = 2 ^ 1 * (72 * k + 53) by omega]
          exact oddPartW26_mul_two_pow 1 (by omega)
        have hs3 : syrStepW26 (72 * k + 53) ≤ 27 * k + 20 := by
          unfold syrStepW26
          rw [show 3 * (72 * k + 53) + 1 = 2 ^ 3 * (27 * k + 20) by omega]
          exact oddPartW26_le_of_two_pow_mul 3 (27 * k + 20)
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hs1, hs2]
        omega

/-- Mod-32 sieved range drop checker: ONLY tests the 4 surviving residues `{7, 15, 27, 31} (mod 32)` (`4×` faster!). -/
def checkMod32BlockDropW26 (start count maxSteps : ℕ) : Bool :=
  (List.range count).all (fun k =>
    let b := 32 * (start + k)
    dropsBelowAuxW26 (b + 7) maxSteps (b + 7) &&
    dropsBelowAuxW26 (b + 15) maxSteps (b + 15) &&
    dropsBelowAuxW26 (b + 27) maxSteps (b + 27) &&
    dropsBelowAuxW26 (b + 31) maxSteps (b + 31))

private lemma checkMod32BlockDropW26_sound {start count maxSteps : ℕ}
    (hcert : checkMod32BlockDropW26 start count maxSteps = true) :
    ∀ n : ℕ, 3 ≤ n → n % 2 = 1 → 32 * start ≤ n → n < 32 * (start + count) →
      ∃ t, syrStepW26^[t] n < n := by
  intro n hn3 hodd hlo hhi
  by_cases hrem : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31
  · set q := n / 32
    set k := q - start
    have hk_lt : k < count := by omega
    have hq_eq : start + k = q := by omega
    unfold checkMod32BlockDropW26 at hcert
    rw [List.all_eq_true] at hcert
    have hchk := hcert k (List.mem_range.mpr hk_lt)
    dsimp only at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hrem with h7 | h15 | h27 | h31
    · have hn_eq : n = 32 * (start + k) + 7 := by omega
      rw [hn_eq]
      obtain ⟨t, _, ht⟩ := dropsBelowAuxW26_sound _ maxSteps _ hchk.1.1.1
      exact ⟨t, ht⟩
    · have hn_eq : n = 32 * (start + k) + 15 := by omega
      rw [hn_eq]
      obtain ⟨t, _, ht⟩ := dropsBelowAuxW26_sound _ maxSteps _ hchk.1.1.2
      exact ⟨t, ht⟩
    · have hn_eq : n = 32 * (start + k) + 27 := by omega
      rw [hn_eq]
      obtain ⟨t, _, ht⟩ := dropsBelowAuxW26_sound _ maxSteps _ hchk.1.2
      exact ⟨t, ht⟩
    · have hn_eq : n = 32 * (start + k) + 31 := by omega
      rw [hn_eq]
      obtain ⟨t, _, ht⟩ := dropsBelowAuxW26_sound _ maxSteps _ hchk.2
      exact ⟨t, ht⟩
  · have hnot : n % 32 ≠ 7 ∧ n % 32 ≠ 15 ∧ n % 32 ≠ 27 ∧ n % 32 ≠ 31 := by tauto
    obtain ⟨t, _, ht⟩ := mod32_algebraic_sieve_drop_w26 hn3 hodd hnot
    exact ⟨t, ht⟩

/-- Pure structural binary exponentiation (`fuel = 10` handles all `e < 1024`, depth `≤ 10`, ZERO `exponent > 256`!). -/
def powFastFuelW26 (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, e =>
      let h := powFastFuelW26 b fuel (e / 2)
      let sq := h * h
      if e % 2 = 0 then sq else sq * b

private lemma powFastFuelW26_eq (b : ℕ) :
    ∀ (fuel e : ℕ), e < 2 ^ fuel → powFastFuelW26 b fuel e = b ^ e := by
  intro fuel; induction fuel with
  | zero =>
      intro e he
      have : e = 0 := by omega
      subst this; rfl
  | succ fuel ih =>
      intro e he
      cases e with
      | zero => rfl
      | succ e' =>
          simp only [powFastFuelW26]
          have hhalf : (e' + 1) / 2 < 2 ^ fuel := by
            have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
            omega
          rw [ih _ hhalf]
          by_cases hev : (e' + 1) % 2 = 0
          · simp only [hev, ↓reduceIte, ← pow_add]
            congr 1; omega
          · simp only [hev, ↓reduceIte, ← pow_add, ← pow_succ]
            congr 1; omega

/-- **INCREMENTAL `O(len)` CHUNKED `r`-RANGE KILL VERIFIER** (depth `≤ 93` for ALL 5 rungs to `r = 306`!): -/
def checkRRangeFastStep1W26 (Y : ℕ) (st : Bool × ℕ × ℕ × ℕ × ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  let (ok, p3, p2, pY, p3Y1) := st
  let p3' := 3 * p3
  let pY' := Y * pY
  let p3Y1' := (3 * Y + 1) * p3Y1
  let p2' := if p3' < 2 * p2 then 2 * p2 else 4 * p2
  (ok && decide (p2' < 2 * p3' ∧ p3' < p2' ∧ p3Y1' < pY' * p2'), p3', p2', pY', p3Y1')

def checkRRangeChunkAuxW26 (Y : ℕ) : ℕ → Bool × ℕ × ℕ × ℕ × ℕ → Bool × ℕ × ℕ × ℕ × ℕ
  | 0, st => st
  | n + 1, st => checkRRangeChunkAuxW26 Y n (checkRRangeFastStep1W26 Y st)

def checkRRangeChunkW26 (Y r0 s0 len : ℕ) : Bool :=
  (checkRRangeChunkAuxW26 Y len
    (true, powFastFuelW26 3 10 r0, powFastFuelW26 2 10 s0,
      powFastFuelW26 Y 10 r0, powFastFuelW26 (3 * Y + 1) 10 r0)).1

private def rFastRangeInvW26 (Y r0 r : ℕ) (st : Bool × ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ s : ℕ, st.2 = (3 ^ r, 2 ^ s, Y ^ r, (3 * Y + 1) ^ r) ∧
    (st.1 = true → ∀ k : ℕ, r0 + 1 ≤ k → k ≤ r →
      ∃ s' : ℕ, 1 ≤ s' ∧ 2 ^ (s' - 1) < 3 ^ k ∧ (3 * Y + 1) ^ k < Y ^ k * 2 ^ s')

private lemma checkRRangeFastStep1W26_preserves (Y r0 r : ℕ) {st : Bool × ℕ × ℕ × ℕ × ℕ}
    (hinv : rFastRangeInvW26 Y r0 r st) : rFastRangeInvW26 Y r0 (r + 1) (checkRRangeFastStep1W26 Y st) := by
  rcases st with ⟨ok, p3, p2, pY, p3Y1⟩
  rcases hinv with ⟨s, heq, hok⟩
  dsimp only at heq hok
  rcases Prod.mk.inj heq with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
  rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
  dsimp only [rFastRangeInvW26, checkRRangeFastStep1W26]
  have hp3 : 3 * 3 ^ r = 3 ^ (r + 1) := by rw [pow_succ']
  have hpY : Y * Y ^ r = Y ^ (r + 1) := by rw [pow_succ']
  have hp3Y1 : (3 * Y + 1) * (3 * Y + 1) ^ r = (3 * Y + 1) ^ (r + 1) := by rw [pow_succ']
  by_cases hlt2 : 3 * 3 ^ r < 2 * 2 ^ s
  · simp only [hlt2, ↓reduceIte]
    have hp2 : 2 * 2 ^ s = 2 ^ (s + 1) := by rw [pow_succ']
    refine ⟨s + 1, by rw [hp3, hp2, hpY, hp3Y1], fun htr k hk1 hkr => ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at htr
    rw [hp3, hp2, hpY, hp3Y1] at htr
    by_cases hkeq : k = r + 1
    · subst hkeq
      refine ⟨s + 1, by omega, ?_, htr.2.2.2⟩
      have h1 : 2 * 2 ^ s < 2 * 3 ^ (r + 1) := by rw [← pow_succ']; exact htr.2.1
      simpa using (show 2 ^ s < 3 ^ (r + 1) by omega)
    · exact hok htr.1 k hk1 (by omega)
  · simp only [hlt2, ↓reduceIte]
    have hp2 : 4 * 2 ^ s = 2 ^ (s + 2) := by rw [show s + 2 = (s + 1) + 1 by rfl, pow_succ', pow_succ']; ring
    refine ⟨s + 2, by rw [hp3, hp2, hpY, hp3Y1], fun htr k hk1 hkr => ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at htr
    rw [hp3, hp2, hpY, hp3Y1] at htr
    by_cases hkeq : k = r + 1
    · subst hkeq
      refine ⟨s + 2, by omega, ?_, htr.2.2.2⟩
      have h1 : 2 * 2 ^ (s + 1) < 2 * 3 ^ (r + 1) := by rw [← pow_succ']; exact htr.2.1
      simpa using (show 2 ^ (s + 1) < 3 ^ (r + 1) by omega)
    · exact hok htr.1 k hk1 (by omega)

private lemma checkRRangeChunkAuxW26_preserves (Y r0 : ℕ) :
    ∀ (len r : ℕ) (st : Bool × ℕ × ℕ × ℕ × ℕ),
    rFastRangeInvW26 Y r0 r st → rFastRangeInvW26 Y r0 (r + len) (checkRRangeChunkAuxW26 Y len st) := by
  intro len; induction len with
  | zero => intro r st h; simpa [checkRRangeChunkAuxW26] using h
  | succ len ih =>
      intro r st h
      have h1 := checkRRangeFastStep1W26_preserves Y r0 r h
      have h2 := ih (r + 1) _ h1
      simpa [checkRRangeChunkAuxW26, show r + 1 + len = r + (len + 1) by omega] using h2

private lemma checkRRangeChunkW26_sound {Y r0 s0 len : ℕ}
    (hr0 : r0 < 1024) (hs0 : s0 < 1024)
    (hcert : checkRRangeChunkW26 Y r0 s0 len = true) :
    ∀ k : ℕ, r0 + 1 ≤ k → k ≤ r0 + len →
      ∃ s' : ℕ, 1 ≤ s' ∧ 2 ^ (s' - 1) < 3 ^ k ∧ (3 * Y + 1) ^ k < Y ^ k * 2 ^ s' := by
  have hbase : rFastRangeInvW26 Y r0 r0
      (true, powFastFuelW26 3 10 r0, powFastFuelW26 2 10 s0,
        powFastFuelW26 Y 10 r0, powFastFuelW26 (3 * Y + 1) 10 r0) := by
    refine ⟨s0, ?_, fun _ k hk1 hk2 => by omega⟩
    dsimp only
    rw [powFastFuelW26_eq 3 10 r0 (by omega), powFastFuelW26_eq 2 10 s0 (by omega),
      powFastFuelW26_eq Y 10 r0 (by omega), powFastFuelW26_eq (3 * Y + 1) 10 r0 (by omega)]
  obtain ⟨_, _, hok⟩ := checkRRangeChunkAuxW26_preserves Y r0 len r0 _ hbase
  exact hok hcert

private lemma r_ineq_mono_Y_w26 {Y1 Y2 k s' : ℕ} (hY1 : 1 ≤ Y1) (hY12 : Y1 ≤ Y2)
    (h : (3 * Y1 + 1) ^ k < Y1 ^ k * 2 ^ s') : (3 * Y2 + 1) ^ k < Y2 ^ k * 2 ^ s' := by
  have hstep : Y1 * (3 * Y2 + 1) ≤ Y2 * (3 * Y1 + 1) := by nlinarith
  have hpow : (Y1 * (3 * Y2 + 1)) ^ k ≤ (Y2 * (3 * Y1 + 1)) ^ k := Nat.pow_le_pow_left hstep k
  rw [mul_pow, mul_pow] at hpow
  have hY2_pos : 0 < Y2 ^ k := Nat.pow_pos (by omega)
  have hlt : Y1 ^ k * (3 * Y2 + 1) ^ k < Y1 ^ k * (Y2 ^ k * 2 ^ s') :=
    calc Y1 ^ k * (3 * Y2 + 1) ^ k ≤ Y2 ^ k * (3 * Y1 + 1) ^ k := hpow
      _ < Y2 ^ k * (Y1 ^ k * 2 ^ s') := Nat.mul_lt_mul_of_pos_left h hY2_pos
      _ = Y1 ^ k * (Y2 ^ k * 2 ^ s') := by ring
  exact Nat.lt_of_mul_lt_mul_left hlt

private lemma r_ge_of_Y_floor_and_range_w26 {m Y R0 g : ℕ}
    (c : W26GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW26 c)
    (hY : ∀ j : Fin m, Y ≤ valleyW26 c j)
    (hrange : ∀ k : ℕ, 1 ≤ k → k < R0 →
      ∃ s' : ℕ, 1 ≤ s' ∧ 2 ^ (s' - 1) < 3 ^ k ∧ (3 * Y + 1) ^ k < Y ^ k * 2 ^ s')
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    R0 ≤ (∑ j : Fin m, c.a j) / g := by
  set K := ∑ j : Fin m, c.a j
  set S := ∑ j : Fin m, (c.a j + c.d j)
  set r := K / g
  set s := S / g
  have hK_eq : g * r = K := Nat.mul_div_cancel' hgK
  have hS_eq : g * s = S := Nat.mul_div_cancel' hgS
  obtain ⟨h3lt, _⟩ := w26_nontrivial_r_ge_five_and_bernoulli c hnt
  have hYprod := mcircuit_Y_floor_product_bound_w26 c hY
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
  obtain ⟨sc, hsc1, h2lt3, hYlt⟩ := hrange r hr1 hlt
  have hsc_le : sc ≤ s := by
    by_contra hgt; push Not at hgt
    have hs_le : s ≤ sc - 1 := by omega
    have hpow_le : 2 ^ s ≤ 2 ^ (sc - 1) := Nat.pow_le_pow_right (by decide) hs_le
    omega
  have h2le : Y ^ r * 2 ^ sc ≤ Y ^ r * 2 ^ s :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hsc_le)
  omega

/-- 9 compact mod-32 sieved kernel `decide` chunks covering ALL odd integers `3..27,167` (`3,396` surviving ints!). -/
private lemma mod32_cert_0_38_w26 : checkMod32BlockDropW26 0 38 70 = true := by decide
private lemma mod32_cert_38_67_w26 : checkMod32BlockDropW26 38 67 70 = true := by decide
private lemma mod32_cert_105_106_w26 : checkMod32BlockDropW26 105 106 70 = true := by decide
private lemma mod32_cert_211_95_w26 : checkMod32BlockDropW26 211 95 70 = true := by decide
private lemma mod32_cert_306_95_w26 : checkMod32BlockDropW26 306 95 70 = true := by decide
private lemma mod32_cert_401_112_w26 : checkMod32BlockDropW26 401 112 70 = true := by decide
private lemma mod32_cert_513_112_w26 : checkMod32BlockDropW26 513 112 70 = true := by decide
private lemma mod32_cert_625_112_w26 : checkMod32BlockDropW26 625 112 70 = true := by decide
private lemma mod32_cert_737_112_w26 : checkMod32BlockDropW26 737 112 70 = true := by decide

/-- 5 incremental disjoint rung chunks (`len ≤ 93`, rungs 2..5 have `len = 53`!, `< 30 ms` total!). -/
private lemma r_chunk_1_93_w26 : checkRRangeChunkW26 1193 0 0 93 = true := by decide
private lemma r_chunk_94_146_w26 : checkRRangeChunkW26 3343 93 148 53 = true := by decide
private lemma r_chunk_147_199_w26 : checkRRangeChunkW26 6725 146 232 53 = true := by decide
private lemma r_chunk_200_252_w26 : checkRRangeChunkW26 12825 199 316 53 = true := by decide
private lemma r_chunk_253_305_w26 : checkRRangeChunkW26 27115 252 400 53 = true := by decide

private lemma r_range_94_w26 : ∀ k : ℕ, 1 ≤ k → k < 94 →
    ∃ s' : ℕ, 1 ≤ s' ∧ 2 ^ (s' - 1) < 3 ^ k ∧ (3 * 1193 + 1) ^ k < 1193 ^ k * 2 ^ s' := fun k h1 h2 =>
  checkRRangeChunkW26_sound (by decide) (by decide) r_chunk_1_93_w26 k h1 (by omega)

private lemma r_range_147_w26 : ∀ k : ℕ, 1 ≤ k → k < 147 →
    ∃ s' : ℕ, 1 ≤ s' ∧ 2 ^ (s' - 1) < 3 ^ k ∧ (3 * 3343 + 1) ^ k < 3343 ^ k * 2 ^ s' := by
  intro k h1 h2
  by_cases hk : k < 94
  · obtain ⟨s', hs1, hs2, hs3⟩ := r_range_94_w26 k h1 hk
    exact ⟨s', hs1, hs2, r_ineq_mono_Y_w26 (by decide) (by decide) hs3⟩
  · exact checkRRangeChunkW26_sound (by decide) (by decide) r_chunk_94_146_w26 k (by omega) (by omega)

private lemma r_range_200_w26 : ∀ k : ℕ, 1 ≤ k → k < 200 →
    ∃ s' : ℕ, 1 ≤ s' ∧ 2 ^ (s' - 1) < 3 ^ k ∧ (3 * 6725 + 1) ^ k < 6725 ^ k * 2 ^ s' := by
  intro k h1 h2
  by_cases hk : k < 147
  · obtain ⟨s', hs1, hs2, hs3⟩ := r_range_147_w26 k h1 hk
    exact ⟨s', hs1, hs2, r_ineq_mono_Y_w26 (by decide) (by decide) hs3⟩
  · exact checkRRangeChunkW26_sound (by decide) (by decide) r_chunk_147_199_w26 k (by omega) (by omega)

private lemma r_range_253_w26 : ∀ k : ℕ, 1 ≤ k → k < 253 →
    ∃ s' : ℕ, 1 ≤ s' ∧ 2 ^ (s' - 1) < 3 ^ k ∧ (3 * 12825 + 1) ^ k < 12825 ^ k * 2 ^ s' := by
  intro k h1 h2
  by_cases hk : k < 200
  · obtain ⟨s', hs1, hs2, hs3⟩ := r_range_200_w26 k h1 hk
    exact ⟨s', hs1, hs2, r_ineq_mono_Y_w26 (by decide) (by decide) hs3⟩
  · exact checkRRangeChunkW26_sound (by decide) (by decide) r_chunk_200_252_w26 k (by omega) (by omega)

private lemma r_range_306_w26 : ∀ k : ℕ, 1 ≤ k → k < 306 →
    ∃ s' : ℕ, 1 ≤ s' ∧ 2 ^ (s' - 1) < 3 ^ k ∧ (3 * 27115 + 1) ^ k < 27115 ^ k * 2 ^ s' := by
  intro k h1 h2
  by_cases hk : k < 253
  · obtain ⟨s', hs1, hs2, hs3⟩ := r_range_253_w26 k h1 hk
    exact ⟨s', hs1, hs2, r_ineq_mono_Y_w26 (by decide) (by decide) hs3⟩
  · exact checkRRangeChunkW26_sound (by decide) (by decide) r_chunk_253_305_w26 k (by omega) (by omega)

/-- **THEOREM 1 (`[KT2A]` MOD-32 ALGEBRAIC SIEVE & 5-RUNG SEMICONVERGENT LADDER TO `r ≥ 306` [`3^{306} = 9.979 × 10^{145}`!!])**:
For **EVERY `m ≥ 1`** and **EVERY** nontrivial positive `3x + 1` `m`-circuit `c` (`ZERO` Baker, `ZERO` PNT, `ZERO` `2^{71}`, `ZERO` sieves!):
1. **Rung 1**: `∀ j, 1193 ≤ valleyW26 c j` AND `∀ g ∣ gcd(S, K), 94 ≤ K / g` (`3^{94} = 7.07 × 10^{44}`);
2. **Rung 2**: `∀ j, 3343 ≤ valleyW26 c j` AND `∀ g ∣ gcd(S, K), 147 ≤ K / g` (`3^{147} = 1.37 × 10^{70}`);
3. **Rung 3**: `∀ j, 6725 ≤ valleyW26 c j` AND `∀ g ∣ gcd(S, K), 200 ≤ K / g` (`3^{200} = 2.66 × 10^{95}`);
4. **Rung 4**: `∀ j, 12825 ≤ valleyW26 c j` AND `∀ g ∣ gcd(S, K), 253 ≤ K / g` (`3^{253} = 5.15 × 10^{120}`);
5. **Rung 5**: **`∀ j, 27115 ≤ valleyW26 c j` AND `∀ g ∣ gcd(S, K), 306 ≤ K / g` (`3^{306} = 9.979 × 10^{145}`!!)**! -/
theorem universal_mod32_sieve_and_five_rung_r_three_hundred_six_ladder {m : ℕ}
    (c : W26GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW26 c) :
    ((∀ j : Fin m, 1193 ≤ valleyW26 c j) ∧
      ∀ g : ℕ, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j → 94 ≤ (∑ j : Fin m, c.a j) / g) ∧
    ((∀ j : Fin m, 3343 ≤ valleyW26 c j) ∧
      ∀ g : ℕ, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j → 147 ≤ (∑ j : Fin m, c.a j) / g) ∧
    ((∀ j : Fin m, 6725 ≤ valleyW26 c j) ∧
      ∀ g : ℕ, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j → 200 ≤ (∑ j : Fin m, c.a j) / g) ∧
    ((∀ j : Fin m, 12825 ≤ valleyW26 c j) ∧
      ∀ g : ℕ, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j → 253 ≤ (∑ j : Fin m, c.a j) / g) ∧
    ((∀ j : Fin m, 27115 ≤ valleyW26 c j) ∧
      ∀ g : ℕ, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j → 306 ≤ (∑ j : Fin m, c.a j) / g) := by
  obtain ⟨j_min, hge3, hodd, hmin, hinv⟩ := mcircuit_ymin_syracuse_invariant_w26 c hnt
  have hstep : ∀ start count : ℕ, checkMod32BlockDropW26 start count 70 = true →
      32 * start ≤ valleyW26 c j_min → 32 * (start + count) ≤ valleyW26 c j_min := by
    intro start count hcert hlo
    by_contra hlt; push Not at hlt
    obtain ⟨t, ht⟩ := checkMod32BlockDropW26_sound hcert (valleyW26 c j_min) hge3 hodd hlo hlt
    exact Nat.not_lt_of_ge (hinv t) ht
  have hb0 : 32 * 0 ≤ valleyW26 c j_min := by omega
  have hb38 : 32 * 38 ≤ valleyW26 c j_min := hstep 0 38 mod32_cert_0_38_w26 hb0
  have hb105 : 32 * 105 ≤ valleyW26 c j_min := hstep 38 67 mod32_cert_38_67_w26 hb38
  have hb211 : 32 * 211 ≤ valleyW26 c j_min := hstep 105 106 mod32_cert_105_106_w26 hb105
  have hb306 : 32 * 306 ≤ valleyW26 c j_min := hstep 211 95 mod32_cert_211_95_w26 hb211
  have hb401 : 32 * 401 ≤ valleyW26 c j_min := hstep 306 95 mod32_cert_306_95_w26 hb306
  have hb513 : 32 * 513 ≤ valleyW26 c j_min := hstep 401 112 mod32_cert_401_112_w26 hb401
  have hb625 : 32 * 625 ≤ valleyW26 c j_min := hstep 513 112 mod32_cert_513_112_w26 hb513
  have hb737 : 32 * 737 ≤ valleyW26 c j_min := hstep 625 112 mod32_cert_625_112_w26 hb625
  have hb849 : 32 * 849 ≤ valleyW26 c j_min := hstep 737 112 mod32_cert_737_112_w26 hb737
  have h1193 : ∀ j : Fin m, 1193 ≤ valleyW26 c j := fun j => le_trans (by omega : 1193 ≤ valleyW26 c j_min) (hmin j)
  have h3343 : ∀ j : Fin m, 3343 ≤ valleyW26 c j := fun j => le_trans (by omega : 3343 ≤ valleyW26 c j_min) (hmin j)
  have h6725 : ∀ j : Fin m, 6725 ≤ valleyW26 c j := fun j => le_trans (by omega : 6725 ≤ valleyW26 c j_min) (hmin j)
  have h12825 : ∀ j : Fin m, 12825 ≤ valleyW26 c j := fun j => le_trans (by omega : 12825 ≤ valleyW26 c j_min) (hmin j)
  have h27115 : ∀ j : Fin m, 27115 ≤ valleyW26 c j := fun j => le_trans (by omega : 27115 ≤ valleyW26 c j_min) (hmin j)
  exact ⟨⟨h1193, fun _ hgS hgK => r_ge_of_Y_floor_and_range_w26 c hnt h1193 r_range_94_w26 hgS hgK⟩,
    ⟨h3343, fun _ hgS hgK => r_ge_of_Y_floor_and_range_w26 c hnt h3343 r_range_147_w26 hgS hgK⟩,
    ⟨h6725, fun _ hgS hgK => r_ge_of_Y_floor_and_range_w26 c hnt h6725 r_range_200_w26 hgS hgK⟩,
    ⟨h12825, fun _ hgS hgK => r_ge_of_Y_floor_and_range_w26 c hnt h12825 r_range_253_w26 hgS hgK⟩,
    ⟨h27115, fun _ hgS hgK => r_ge_of_Y_floor_and_range_w26 c hnt h27115 r_range_306_w26 hgS hgK⟩⟩

end Mod32SieveAndRThreeHundredSixLadder


/-! ### §2. `3.23 × 10^{146}`-Block (`3.23 × 10^{46}` GOOGOL!) Zero-Exception Upgrade & ALL-`m` Self-Bootstrapped Super-Growth -/

section GoogolFortySixZeroExceptionAndSelfBootstrap

/-- Positive-slack Bernoulli log bound: `((m/g + m/3^r)^q < 2^p) ⇒ L < r * x + p / q`. -/
private lemma L_lt_rx_plus_frac_w26 {m K S g p q : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 1 ≤ q)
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
private lemma L_lt_rx_minus_log2_half_w26 {m K S g : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g)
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
private lemma geomSumW26_ge_pow_pred {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    x ^ (m - 1) ≤ geomSumW26 x m := by
  unfold geomSumW26
  exact Finset.single_le_sum (f := fun k => x ^ k) (fun k _ => pow_nonneg hx k)
    (Finset.mem_range.mpr (by omega))

private lemma geomSumW26_succ_mul (x : ℝ) (k : ℕ) :
    geomSumW26 x (k + 1) = 1 + x * geomSumW26 x k := by
  unfold geomSumW26
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ'])

private lemma two_mul_lt_x_geomSumW26 {m : ℕ} (hm : 2 ≤ m) :
    2 * (m : ℝ) < (Real.log 3 / Real.log 2) * geomSumW26 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w26.2.1
  induction m, hm using Nat.le_induction with
  | base =>
      have hG2 : geomSumW26 x 2 = 1 + x := by
        unfold geomSumW26; simp [Finset.sum_range_succ]
      rw [hG2]; push_cast; nlinarith
  | succ k hk ih =>
      rw [geomSumW26_succ_mul, Nat.cast_add, Nat.cast_one]
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : x * (2 * (k : ℝ)) < x * (x * geomSumW26 x k) := mul_lt_mul_of_pos_left ih (by linarith)
      nlinarith only [h1, hx_lo, hk_r]

private lemma two_mul_add_one_lt_x_geomSumW26 {m : ℕ} (hm : 3 ≤ m) :
    2 * (m : ℝ) + 1 < (Real.log 3 / Real.log 2) * geomSumW26 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w26.2.1
  induction m, hm using Nat.le_induction with
  | base =>
      have hG3 : geomSumW26 x 3 = 1 + x + x ^ 2 := by
        unfold geomSumW26; simp [Finset.sum_range_succ]
      rw [hG3]; push_cast
      have hx2 : (1054 / 665 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) 2
      nlinarith only [hx_lo, hx2]
  | succ k hk ih =>
      rw [geomSumW26_succ_mul, Nat.cast_add, Nat.cast_one]
      have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : x * (2 * (k : ℝ) + 1) < x * (x * geomSumW26 x k) := mul_lt_mul_of_pos_left ih (by linarith)
      nlinarith only [h1, hx_lo, hk_r]

private lemma geomSumW26_gt_59049_of_ge_122 {m : ℕ} (hm : 122 ≤ m) :
    (59049 : ℝ) < geomSumW26 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w26.2.1
  have hx_gt1 : 1 < x := by linarith
  have hx5 : (9 : ℝ) < x ^ 5 := by
    have h1 : (9 : ℝ) < (1054 / 665 : ℝ) ^ 5 := by norm_num
    have h2 : (1054 / 665 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) 5
    linarith
  have h25 : (59049 : ℝ) < x ^ 25 := by
    have hpow : (9 : ℝ) ^ 5 < (x ^ 5) ^ 5 := pow_lt_pow_left₀ hx5 (by norm_num) (by decide)
    rw [← pow_mul] at hpow; norm_num at hpow; exact hpow
  have hmono : x ^ 25 ≤ x ^ (m - 1) := pow_le_pow_right₀ (le_of_lt hx_gt1) (by omega)
  exact lt_of_lt_of_le h25 (le_trans hmono (geomSumW26_ge_pow_pred (by linarith) (by omega)))

private lemma geomSumW26_gt_4782969_of_ge_243 {m : ℕ} (hm : 243 ≤ m) :
    (4782969 : ℝ) < geomSumW26 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w26.2.1
  have hx_gt1 : 1 < x := by linarith
  have hx5 : (9 : ℝ) < x ^ 5 := by
    have h1 : (9 : ℝ) < (1054 / 665 : ℝ) ^ 5 := by norm_num
    have h2 : (1054 / 665 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) 5
    linarith
  have h35 : (4782969 : ℝ) < x ^ 35 := by
    have hpow : (9 : ℝ) ^ 7 < (x ^ 5) ^ 7 := pow_lt_pow_left₀ hx5 (by norm_num) (by decide)
    rw [← pow_mul] at hpow; norm_num at hpow; exact hpow
  have hmono : x ^ 35 ≤ x ^ (m - 1) := pow_le_pow_right₀ (le_of_lt hx_gt1) (by omega)
  exact lt_of_lt_of_le h35 (le_trans hmono (geomSumW26_ge_pow_pred (by linarith) (by omega)))

private lemma geomSumW26_gt_25_of_ge_6 {m : ℕ} (hm : 6 ≤ m) :
    (25 : ℝ) < geomSumW26 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w26.2.1
  have h6 : (25 : ℝ) < geomSumW26 (1054 / 665 : ℝ) 6 := by
    rw [geomSumW26_eq_div (by norm_num)]; norm_num
  have hmono_x : geomSumW26 (1054 / 665 : ℝ) 6 ≤ geomSumW26 x 6 :=
    geomSumW26_mono (by norm_num) (le_of_lt hx_lo) 6
  have hmono_m : geomSumW26 x 6 ≤ geomSumW26 x m :=
    geomSumW26_le_of_le (by linarith) hm
  linarith

private lemma geomBonusW26_gt_geomSumW26_of_ge_6 {m : ℕ} (hm : 6 ≤ m) :
    geomSumW26 (Real.log 3 / Real.log 2) m <
      (geomSumW26 (Real.log 3 / Real.log 2) m - (m : ℝ)) / ((Real.log 3 / Real.log 2) - 1) := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w26.2.1
  have hx_hi : x < (24727 : ℝ) / 15601 := log3_div_log2_ultra_sharp_bounds_w26.2.2.1
  have hxm1_pos : 0 < x - 1 := by linarith
  rw [lt_div_iff₀ hxm1_pos]
  -- Equivalent to `(m : ℝ) < (2 - x) * geomSumW26 x m`!
  suffices h : (m : ℝ) < (2 - x) * geomSumW26 x m by linarith
  induction m, hm using Nat.le_induction with
  | base =>
      have hG6 := geomSumW26_gt_25_of_ge_6 le_rfl
      push_cast; nlinarith
  | succ k hk ih =>
      rw [geomSumW26_succ_mul, Nat.cast_add, Nat.cast_one]
      have hk_r : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : x * (k : ℝ) < x * ((2 - x) * geomSumW26 x k) := mul_lt_mul_of_pos_left ih (by linarith)
      have hrew : (2 - x) * (1 + x * geomSumW26 x k) = (2 - x) + x * ((2 - x) * geomSumW26 x k) := by ring
      rw [hrew]; nlinarith only [h1, hx_lo, hx_hi, hk_r]

private lemma two_mul_lt_three_pow_w26 {r : ℕ} (hr : 1 ≤ r) : 2 * r < 3 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [pow_succ]
      omega

private lemma four_hundred_mul_lt_three_pow_w26 {r : ℕ} (hr : 8 ≤ r) : 400 * r < 3 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [pow_succ]
      omega


/-- Variable-exponent helpers (NEVER trigger Lean's `exponent > 256` literal check!). -/
private lemma nat_pow_le_pow_right_w26 (a : ℕ) (ha : 0 < a) {i j : ℕ} (h : i ≤ j) : a ^ i ≤ a ^ j :=
  Nat.pow_le_pow_right ha h

private lemma three_pow_sq_le_w26 {a b : ℕ} (h : 2 * a ≤ b) : 3 ^ a * 3 ^ a ≤ 3 ^ b := by
  rw [← pow_add]; exact nat_pow_le_pow_right_w26 3 (by decide) (by omega)

private lemma nat_sum_le_of_two_mul_le_w26 (B m g : ℕ) (h1 : 2 * m ≤ g) (h2 : 2 * m ≤ B) :
    B * m + m * g ≤ B * g := by nlinarith

private lemma nat_sum_le_of_sq_le_w26 (B m g : ℕ) (hm : m < B) (hmg : B * m ≤ g) :
    B * m + m * g ≤ B * g := by nlinarith

/-- `L ≤ r * x` for ANY `r ≥ R0` whenever `3^R0 * m + m * g ≤ 3^R0 * g`! -/
private lemma L_le_r_x_of_three_pow_R0_w26 {R0 m K S g : ℕ} (hm : 1 ≤ m)
    (h3lt : 3 ^ K < 2 ^ S) (hr0 : R0 ≤ K / g)
    (hbern : g * 2 ^ S ≤ (3 ^ (K / g) + g) * (2 ^ S - 3 ^ K))
    (h30 : 3 ^ R0 * m + m * g ≤ 3 ^ R0 * g) :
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
    rw [hg0, mul_zero] at h30
    have hpos : 0 < 3 ^ R0 * m := Nat.mul_pos (by positivity) (by omega)
    omega
  have h3r_ge : 3 ^ R0 ≤ 3 ^ r := nat_pow_le_pow_right_w26 3 (by decide) hr0
  have hm_le : m * (3 ^ r + g) ≤ g * 3 ^ r := by
    have h2 : 3 ^ R0 * (m * g) ≤ (m * g) * 3 ^ r := by rw [mul_comm (m * g)]; exact Nat.mul_le_mul_right _ h3r_ge
    have h3 : (3 ^ R0 * m + m * g) * 3 ^ r ≤ (3 ^ R0 * g) * 3 ^ r := Nat.mul_le_mul_right _ h30
    have h4 : 3 ^ R0 * (m * (3 ^ r + g)) ≤ 3 ^ R0 * (g * 3 ^ r) :=
      calc 3 ^ R0 * (m * (3 ^ r + g)) = 3 ^ R0 * m * 3 ^ r + 3 ^ R0 * (m * g) := by ring
        _ ≤ 3 ^ R0 * m * 3 ^ r + m * g * 3 ^ r := Nat.add_le_add_left h2 _
        _ = (3 ^ R0 * m + m * g) * 3 ^ r := by ring
        _ ≤ 3 ^ R0 * g * 3 ^ r := h3
        _ = 3 ^ R0 * (g * 3 ^ r) := by ring
    exact Nat.le_of_mul_le_mul_left h4 (by positivity)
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

/-- Zero-big-exponent geometric lower bound: `∀ m ≥ 1536, (3 : ℝ) ^ 614 < geomSumW26 x m`!
(Since `3^614 = 9^307 < (x^5)^307 = x^1535 ≤ G_m` — ZERO `norm_num` on big exponents!) -/
private lemma geomSumW26_gt_three_pow_614_of_ge_1536 {m : ℕ} (hm : 1536 ≤ m) :
    (3 : ℝ) ^ 614 < geomSumW26 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w26.2.1
  have hx_gt1 : 1 < x := by linarith
  have hx5 : (9 : ℝ) < x ^ 5 := by
    have h1 : (9 : ℝ) < (1054 / 665 : ℝ) ^ 5 := by norm_num
    have h2 : (1054 / 665 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) 5
    linarith
  have h614 : (3 : ℝ) ^ 614 < x ^ 1535 := by
    have hpow : (9 : ℝ) ^ 307 < (x ^ 5) ^ 307 := pow_lt_pow_left₀ hx5 (by norm_num) (by decide)
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul] at hpow
    exact hpow
  have hmono : x ^ 1535 ≤ x ^ (m - 1) := pow_le_pow_right₀ (le_of_lt hx_gt1) (by omega)
  exact lt_of_lt_of_le h614 (le_trans hmono (geomSumW26_ge_pow_pred (by linarith) (by omega)))

/-- `3.23 × 10^{146}` (`323 * 10^144 = 3.23 × 10^{46}` GOOGOLS!) upper bound for zero-exception & all-`m` bootstrap! -/
def mGoogolFortySixW26 : ℕ := 323 * 10 ^ 144

private lemma mGoogolFortySix_ratio_w26 :
    (mGoogolFortySixW26 : ℝ) / (3 : ℝ) ^ 306 + (1 : ℝ) / 1000 < (81 : ℝ) / 25 := by
  have h306 : (3 : ℝ) ^ 306 = ((3 : ℝ) ^ 153) ^ 2 := by rw [← pow_mul]
  have h1 : (mGoogolFortySixW26 : ℝ) * 25000 + 25 * ((3 : ℝ) ^ 153) ^ 2 < 81000 * ((3 : ℝ) ^ 153) ^ 2 := by
    unfold mGoogolFortySixW26; push_cast; norm_num
  rw [h306]
  have hpos : (0 : ℝ) < ((3 : ℝ) ^ 153) ^ 2 := by positivity
  rw [div_add_div _ _ (ne_of_gt hpos) (by norm_num), div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma three_pow_614_gt_1000_mMax_w26 :
    (1000 : ℝ) * (mGoogolFortySixW26 : ℝ) < (3 : ℝ) ^ 614 := by
  have h1 : (mGoogolFortySixW26 : ℝ) < 4 * ((3 : ℝ) ^ 153) ^ 2 := by
    unfold mGoogolFortySixW26; push_cast; norm_num
  have h2 : (4000 : ℝ) < (3 : ℝ) ^ 308 :=
    calc (4000 : ℝ) < (3 : ℝ) ^ 8 := by norm_num
      _ ≤ (3 : ℝ) ^ 308 := pow_le_pow_right₀ (by norm_num) (by decide)
  have h3 : (3 : ℝ) ^ 614 = (3 : ℝ) ^ 308 * ((3 : ℝ) ^ 153) ^ 2 := by
    rw [← pow_mul, ← pow_add]
  rw [h3]
  calc (1000 : ℝ) * (mGoogolFortySixW26 : ℝ)
      < 1000 * (4 * ((3 : ℝ) ^ 153) ^ 2) := mul_lt_mul_of_pos_left h1 (by norm_num)
    _ = 4000 * ((3 : ℝ) ^ 153) ^ 2 := by ring
    _ < (3 : ℝ) ^ 308 * ((3 : ℝ) ^ 153) ^ 2 := mul_lt_mul_of_pos_right h2 (by positivity)

/-- **THEOREM 2 (`3.23 × 10^{146}` [`3.23 × 10^{46}` GOOGOL!] ZERO-EXCEPTION ALL-`m` UPGRADE — `1.41 × 10^{101}×` PAST WAVE 23!)**:
For **EVERY `1 ≤ m ≤ 3.23 × 10^{146}`** (`mGoogolFortySixW26 = 323 * 10^{144}` blocks!),
**EVERY** completely unrestricted nontrivial positive `3x + 1` `m`-circuit `c` (ZERO topology assumptions!),
and **EVERY** `g ∣ gcd(S, K)`:
**`(g : ℝ) < (Real.log 3 / Real.log 2) * geomSumW26 (Real.log 3 / Real.log 2) m`**! -/
theorem universal_googol_forty_six_zero_exception_upgrade {m : ℕ}
    (hm1 : 1 ≤ m) (hmM : m ≤ mGoogolFortySixW26)
    (c : W26GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW26 c)
    {g : ℕ} (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j) :
    (g : ℝ) < (Real.log 3 / Real.log 2) * geomSumW26 (Real.log 3 / Real.log 2) m := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  set S := ∑ j : Fin m, (c.a j + c.d j)
  set r := K / g
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w26.2.1
  have hx_hi : x < (24727 : ℝ) / 15601 := log3_div_log2_ultra_sharp_bounds_w26.2.2.1
  have hx_gt1 : 1 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  obtain ⟨h3lt, hdiv⟩ := w26_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨_, hbern⟩ := hdiv hgS hgK
  have hr306 : 306 ≤ r :=
    (universal_mod32_sieve_and_five_rung_r_three_hundred_six_ladder c hnt).2.2.2.2.2 g hgS hgK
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
  have hG_nn : 0 ≤ geomSumW26 x m := geomSumW26_nonneg (by linarith) m
  by_contra hge; push Not at hge
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have hG1 : geomSumW26 x 1 = 1 := by unfold geomSumW26; simp
    rw [hG1, mul_one] at hge
    have hg2 : 2 ≤ g := by
      by_contra h; push Not at h
      have : g = 1 := by omega
      rw [this, Nat.cast_one] at hge; linarith
    have h243 : 243 * 1 + 1 * g ≤ 243 * g := by omega
    have hL_le := L_le_r_x_of_243_w26 (by decide) h3lt hr5 hbern h243
    obtain ⟨r0, _, _, _, _, htrans⟩ :=
      universal_exact_propagated_drop_bonus_all_m_circuits_w26 (δ := 0) (le_refl 0) c hnt (fun _ _ => Nat.cast_nonneg _)
    have hK_lt := htrans (geomSumW26 x 1) (by
      have h0 : expandingPrefixCountW26 (rotateMCircuitW26 c r0.1) 0 = 0 := by
        unfold expandingPrefixCountW26; simp
      rw [hG1, Fin.sum_univ_one, h0, pow_zero]) (by rw [zero_mul]; positivity)
    rw [hG1, one_mul, zero_mul, sub_zero] at hK_lt
    have : (g : ℝ) * (r : ℝ) < (r : ℝ) * x := lt_of_lt_of_le (by rwa [hK_r] at hK_lt) hL_le
    nlinarith only [this, hge, hr_pos]
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨r0, _, _, _, _, htrans⟩ :=
      universal_exact_propagated_drop_bonus_all_m_circuits_w26 (δ := 1) (by norm_num) c hnt
        (fun j _ => by exact_mod_cast c.hd_pos j)
    have hWE_le : (∑ k : Fin m, x ^ expandingPrefixCountW26 (rotateMCircuitW26 c r0.1) k) ≤ geomSumW26 x m := by
      unfold geomSumW26
      rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ k) m]
      refine Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) ?_)
      unfold expandingPrefixCountW26
      calc ((expandingSetW26 (rotateMCircuitW26 c r0.1)).filter (fun j : Fin m => j.1 < k.1)).card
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
    have h1W_le : 1 * geomSumW26 x m ≤ (x - 1) * (K : ℝ) := by nlinarith
    have hK_lt := htrans (geomSumW26 x m) hWE_le h1W_le
    rw [one_mul] at hK_lt
    by_cases hm3306 : m < 3 ^ 306
    · have h3306_nat : 3 ^ 306 * m + m * g ≤ 3 ^ 306 * g := by
        by_cases hm_small : m ≤ 1535
        · have h2m : 2 * (m : ℝ) < (g : ℝ) := lt_of_lt_of_le (two_mul_lt_x_geomSumW26 hm2) hge
          have h2m_nat : 2 * m ≤ g := by
            have : (2 * m : ℕ) < g := by exact_mod_cast h2m
            omega
          have h3306_big : 2 * m ≤ 3 ^ 306 :=
            le_trans (Nat.mul_le_mul_left 2 hm_small)
              (le_trans (by decide : 2 * 1535 ≤ 3 ^ 8) (nat_pow_le_pow_right_w26 3 (by decide) (by decide)))
          exact nat_sum_le_of_two_mul_le_w26 (3 ^ 306) m g h2m_nat h3306_big
        · have hG614 : (3 : ℝ) ^ 614 < geomSumW26 x m := geomSumW26_gt_three_pow_614_of_ge_1536 (by omega)
          have hG_pos : 0 < geomSumW26 x m := lt_trans (by positivity) hG614
          have hg_gt : (3 : ℝ) ^ 614 < (g : ℝ) := lt_trans hG614 (by nlinarith only [hge, hx_lo, hG_pos])
          have hg_nat : 3 ^ 614 ≤ g := le_of_lt (by exact_mod_cast hg_gt : 3 ^ 614 < g)
          have hsq : 3 ^ 306 * 3 ^ 306 ≤ 3 ^ 614 := three_pow_sq_le_w26 (by decide)
          have hmg : 3 ^ 306 * m ≤ g := le_trans (Nat.mul_le_mul_left _ (le_of_lt hm3306)) (le_trans hsq hg_nat)
          exact nat_sum_le_of_sq_le_w26 (3 ^ 306) m g hm3306 hmg
      have hL_le := L_le_r_x_of_three_pow_R0_w26 hm1 h3lt hr306 hbern h3306_nat
      have hbon_nn : 0 ≤ (geomSumW26 x m - (m : ℝ)) / (x - 1) := by
        rw [← geomBonusW26_eq_div (ne_of_gt hx_gt1)]; exact geomBonusW26_nonneg (by linarith) m
      have h1 : (K : ℝ) < geomSumW26 x m * ((r : ℝ) * x) := by
        have := mul_le_mul_of_nonneg_left hL_le hG_nn; linarith
      nlinarith only [h1, hK_r, hge, hr_pos]
    · have hm1536 : 1536 ≤ m :=
        le_trans (le_trans (by decide : 1536 ≤ 3 ^ 8) (nat_pow_le_pow_right_w26 3 (by decide) (by decide)))
          (not_lt.mp hm3306)
      have hG614 : (3 : ℝ) ^ 614 < geomSumW26 x m := geomSumW26_gt_three_pow_614_of_ge_1536 hm1536
      have hm_le_mM : (m : ℝ) ≤ (mGoogolFortySixW26 : ℝ) := by exact_mod_cast hmM
      have h1000m_lt_G : (1000 : ℝ) * (m : ℝ) < geomSumW26 x m :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm_le_mM (by norm_num))
          (lt_trans three_pow_614_gt_1000_mMax_w26 hG614)
      have hg_gt_1000m : (1000 : ℝ) * (m : ℝ) < (g : ℝ) := by nlinarith only [h1000m_lt_G, hge, hx_lo, hG_nn]
      have hpow306 : (3 : ℝ) ^ 306 ≤ (3 : ℝ) ^ r := by
        exact_mod_cast nat_pow_le_pow_right_w26 3 (by decide) hr306
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
      have hα_lt : (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r < (81 : ℝ) / 25 := by
        have h1 : (m : ℝ) / (g : ℝ) < 1 / 1000 := by
          rw [div_lt_div_iff₀ hg_pos (by norm_num)]; linarith
        have h2 : (m : ℝ) / (3 : ℝ) ^ r ≤ (mGoogolFortySixW26 : ℝ) / (3 : ℝ) ^ 306 := by
          calc (m : ℝ) / (3 : ℝ) ^ r ≤ (m : ℝ) / (3 : ℝ) ^ 306 :=
                div_le_div_of_nonneg_left (le_of_lt hm_pos) (by positivity) hpow306
            _ ≤ (mGoogolFortySixW26 : ℝ) / (3 : ℝ) ^ 306 :=
                div_le_div_of_nonneg_right hm_le_mM (by positivity)
        exact lt_of_le_of_lt (add_le_add (le_of_lt h1) h2) (by rw [add_comm]; exact mGoogolFortySix_ratio_w26)
      have hfrac_pow : ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ 10 < (2 : ℝ) ^ 17 := by
        have hpow_lt : ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ 10 < ((81 : ℝ) / 25) ^ 10 :=
          pow_lt_pow_left₀ hα_lt (by positivity) (by decide)
        have hnum : ((81 : ℝ) / 25) ^ 10 < (2 : ℝ) ^ 17 := by norm_num
        exact lt_trans hpow_lt hnum
      have hL_lt := L_lt_rx_plus_frac_w26 hm1 hg1 (by decide) h3lt hbern hfrac_pow
      have hK_lt2 : (K : ℝ) < geomSumW26 x m * ((r : ℝ) * x + (17 : ℝ) / 10) -
          (geomSumW26 x m - (m : ℝ)) / (x - 1) := by
        have hG_pos : 0 < geomSumW26 x m := lt_trans (by positivity) hG614
        have := mul_lt_mul_of_pos_left hL_lt hG_pos
        linarith
      have hmul := mul_lt_mul_of_pos_left hK_lt2 hxm1_pos
      have hdiv_c : (x - 1) * ((geomSumW26 x m - (m : ℝ)) / (x - 1)) = geomSumW26 x m - (m : ℝ) :=
        mul_div_cancel₀ _ (ne_of_gt hxm1_pos)
      have hcoeff : (1 : ℝ) / 200 < 1 - ((17 : ℝ) / 10) * (x - 1) := by linarith
      have hR_le : (x - 1) * (x * geomSumW26 x m - (g : ℝ)) * (r : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hxm1_pos) (by linarith)) (le_of_lt hr_pos)
      have hrew : (x - 1) * (geomSumW26 x m * ((r : ℝ) * x + (17 : ℝ) / 10) - (geomSumW26 x m - (m : ℝ)) / (x - 1)) -
          (x - 1) * ((g : ℝ) * (r : ℝ)) =
          (x - 1) * (x * geomSumW26 x m - (g : ℝ)) * (r : ℝ) -
            (geomSumW26 x m * (1 - ((17 : ℝ) / 10) * (x - 1)) - (m : ℝ)) := by
        rw [mul_sub, hdiv_c]; ring
      rw [hK_r] at hmul
      nlinarith only [hmul, hrew, hR_le, hcoeff, h1000m_lt_G, hm_pos]

/-- **THEOREM 3 (UNIVERSAL ALL-`m ∈ [6, 3.23 × 10^{146}]` SELF-BOOTSTRAPPED SUPER-GROWTH + `10^(2k)` GOOGOL-TO-GOOGOLPLEX TOWER!)**:
For **EVERY `6 ≤ m ≤ 3.23 × 10^{146}`**, completely unrestricted nontrivial `m`-circuit `c`, and every top-band
`g ∣ gcd(S, K)` (`x · G_m - 1 < g`):
1. **Automatic Exponential Self-Bootstrap**: **`g < 3 ^ (K / g)`**;
2. **Unconditional (`δ = 1`) Closed-Form `Ω(m (log_2 3)^{2m})` Kill**:
   **`(g : ℝ) * (G_m * (Real.log (g / (2 * m)) / Real.log 2) + (G_m - m) / (x - 1)) < (K : ℝ)`**;
3. **General `δ`-Drop-Amplified Super-Growth (AUTOMATIC FOR ALL `δ ≤ 270` [`2^{270} ∣` every expanding drop!!])**:
   `∀ δ ≥ 1`, `(∀ j ∈ E, δ ≤ c.d j)`, `(δ ≤ 270 ∨ δ * G_m ≤ (x - 1) * K)` ⇒
   **`(g : ℝ) * (G_m * (Real.log (g / (2 * m)) / Real.log 2) + δ * ((G_m - m) / (x - 1))) < (K : ℝ)`**;
4. **Universal `10 ^ (2k)` Googol-to-Googolplex-Exponent Tower (ZERO big-integer computation!)**:
   `∀ k : ℕ, 2 ≤ k → 5 * k + 1 ≤ m → 10 ^ (2 * k) < K`
   (e.g. `k = 50 ⇒ ∀ m ∈ [251, 3.23 × 10^{146}], 10 ^ 100 < K` [ONE GOOGOL!!];
   `k = 10 ^ 100 ⇒ 10 ^ (2 · 10 ^ 100) < K` [GOOGOLPLEX-SCALE EXPONENT!!])! -/
theorem universal_unrestricted_all_m_self_bootstrapped_super_growth_six_to_ten_pow_146 {m : ℕ}
    (hm6 : 6 ≤ m) (hmM : m ≤ mGoogolFortySixW26)
    (c : W26GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW26 c)
    {g : ℕ} (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (htop : (Real.log 3 / Real.log 2) * geomSumW26 (Real.log 3 / Real.log 2) m - 1 < (g : ℝ)) :
    let x := Real.log 3 / Real.log 2
    let K := ∑ j : Fin m, c.a j
    let G := geomSumW26 x m
    g < 3 ^ (K / g) ∧
    (g : ℝ) * (G * (Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) + (G - (m : ℝ)) / (x - 1)) < (K : ℝ) ∧
    (∀ δ : ℝ, 1 ≤ δ → (∀ j : Fin m, j ∈ expandingSetW26 c → δ ≤ (c.d j : ℝ)) →
      (δ ≤ 270 ∨ δ * G ≤ (x - 1) * (K : ℝ)) →
      (g : ℝ) * (G * (Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) + δ * ((G - (m : ℝ)) / (x - 1))) < (K : ℝ)) ∧
    (∀ k : ℕ, 2 ≤ k → 5 * k + 1 ≤ m → 10 ^ (2 * k) < K) := by
  dsimp only
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  set S := ∑ j : Fin m, (c.a j + c.d j)
  set G := geomSumW26 x m
  set r := K / g
  have hx_lo : (1054 : ℝ) / 665 < x := log3_div_log2_ultra_sharp_bounds_w26.2.1
  have hx_hi : x < (24727 : ℝ) / 15601 := log3_div_log2_ultra_sharp_bounds_w26.2.2.1
  have hx_gt1 : 1 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  have hG_gt25 : (25 : ℝ) < G := geomSumW26_gt_25_of_ge_6 hm6
  have hG_pos : 0 < G := lt_trans (by norm_num) hG_gt25
  have hg_lt_xG : (g : ℝ) < x * G :=
    universal_googol_forty_six_zero_exception_upgrade (by omega) hmM c hnt hgS hgK
  have hdiff_lt1 : x * G - (g : ℝ) < 1 := by linarith
  obtain ⟨h3lt, hdiv⟩ := w26_nontrivial_r_ge_five_and_bernoulli c hnt
  obtain ⟨_, hbern⟩ := hdiv hgS hgK
  have hr306 : 306 ≤ r :=
    (universal_mod32_sieve_and_five_rung_r_three_hundred_six_ladder c hnt).2.2.2.2.2 g hgS hgK
  have hK_eq : g * r = K := Nat.mul_div_cancel' hgK
  have hg_gt38 : (38 : ℝ) < (g : ℝ) := by nlinarith
  have hg1 : 1 ≤ g := by
    have : (38 : ℕ) < g := by exact_mod_cast hg_gt38
    omega
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hK_r : (K : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hK_eq.symm
  have hK_ge_306g : 306 * (g : ℝ) ≤ (K : ℝ) := by
    have : 306 * g ≤ K := calc 306 * g = g * 306 := mul_comm _ _
      _ ≤ g * r := Nat.mul_le_mul_left g hr306
      _ = K := hK_eq
    exact_mod_cast this
  have hmaster_δ : ∀ δ : ℝ, 0 ≤ δ → (∀ j : Fin m, j ∈ expandingSetW26 c → δ ≤ (c.d j : ℝ)) →
      δ * G ≤ (x - 1) * (K : ℝ) →
      (K : ℝ) < G * (Real.log ((m : ℝ) / (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ S)) / Real.log 2) -
        δ * ((G - (m : ℝ)) / (x - 1)) := by
    intro δ hδ_nn hδ hδG
    obtain ⟨r0, _, _, _, _, htrans⟩ :=
      universal_exact_propagated_drop_bonus_all_m_circuits_w26 hδ_nn c hnt hδ
    have hWE_le : (∑ k : Fin m, x ^ expandingPrefixCountW26 (rotateMCircuitW26 c r0.1) k) ≤ G := by
      dsimp only [G]; unfold geomSumW26
      rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ k) m]
      refine Finset.sum_le_sum (fun k _ => pow_le_pow_right₀ (le_of_lt hx_gt1) ?_)
      unfold expandingPrefixCountW26
      calc ((expandingSetW26 (rotateMCircuitW26 c r0.1)).filter (fun j : Fin m => j.1 < k.1)).card
          ≤ (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        _ ≤ k.1 := by
            have hinj : (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card ≤ (Finset.range k.1).card :=
              Finset.card_le_card_of_injOn (fun j : Fin m => j.1)
                (fun j hj => by rw [Finset.mem_coe, Finset.mem_range]; exact (Finset.mem_filter.mp hj).2)
                (fun i _ j _ hij => Fin.ext hij)
            simpa [Finset.card_range] using hinj
    exact htrans G hWE_le hδG
  have h270G_le : 270 * G ≤ (x - 1) * (K : ℝ) := by
    nlinarith only [hx_lo, hG_gt25, htop, hK_ge_306g]
  have h1G_le : 1 * G ≤ (x - 1) * (K : ℝ) := by linarith only [h270G_le, hG_pos]
  have hK_lt_1 := hmaster_δ 1 (by norm_num) (fun j _ => by exact_mod_cast c.hd_pos j) h1G_le
  rw [one_mul] at hK_lt_1
  -- STEP 1: Automatic Exponential Self-Bootstrap `g < 3 ^ r`!
  have hg_lt_3r : g < 3 ^ r := by
    by_cases hm3306 : m < 3 ^ 306
    · have h3306_nat : 3 ^ 306 * m + m * g ≤ 3 ^ 306 * g := by
        by_cases hm_small : m ≤ 1535
        · have h2m1 : 2 * (m : ℝ) + 1 < x * G := two_mul_add_one_lt_x_geomSumW26 (by omega)
          have h2m_nat : 2 * m ≤ g := by
            have : (2 * m : ℕ) < g := by exact_mod_cast (show (2 * m : ℝ) < (g : ℝ) by linarith)
            omega
          have h3306_big : 2 * m ≤ 3 ^ 306 :=
            le_trans (Nat.mul_le_mul_left 2 hm_small)
              (le_trans (by decide : 2 * 1535 ≤ 3 ^ 8) (nat_pow_le_pow_right_w26 3 (by decide) (by decide)))
          exact nat_sum_le_of_two_mul_le_w26 (3 ^ 306) m g h2m_nat h3306_big
        · have hG614 : (3 : ℝ) ^ 614 < G := geomSumW26_gt_three_pow_614_of_ge_1536 (by omega)
          have hg_gt_G : G < (g : ℝ) := by nlinarith only [htop, hx_lo, hG_gt25]
          have hg_nat : 3 ^ 614 ≤ g := le_of_lt (by exact_mod_cast lt_trans hG614 hg_gt_G : 3 ^ 614 < g)
          have hsq : 3 ^ 306 * 3 ^ 306 ≤ 3 ^ 614 := three_pow_sq_le_w26 (by decide)
          have hmg : 3 ^ 306 * m ≤ g := le_trans (Nat.mul_le_mul_left _ (le_of_lt hm3306)) (le_trans hsq hg_nat)
          exact nat_sum_le_of_sq_le_w26 (3 ^ 306) m g hm3306 hmg
      have hL_le := L_le_r_x_of_three_pow_R0_w26 (by omega) h3lt hr306 hbern h3306_nat
      have hK_lt_rx : (K : ℝ) < G * ((r : ℝ) * x) - (G - (m : ℝ)) / (x - 1) := by
        have := mul_le_mul_of_nonneg_left hL_le (le_of_lt hG_pos)
        linarith only [hK_lt_1, this]
      have hbon_gt_G : G < (G - (m : ℝ)) / (x - 1) := geomBonusW26_gt_geomSumW26_of_ge_6 hm6
      have hG_lt_r : G < (r : ℝ) := by nlinarith only [hK_lt_rx, hK_r, hdiff_lt1, hr_pos, hbon_gt_G]
      have hg_lt_2r : (g : ℝ) < 2 * (r : ℝ) := by nlinarith only [hg_lt_xG, hx_hi, hG_lt_r, hG_pos]
      have hg_lt_2r_nat : g < 2 * r := by exact_mod_cast hg_lt_2r
      exact lt_trans hg_lt_2r_nat (two_mul_lt_three_pow_w26 (by omega))
    · have hm1536 : 1536 ≤ m :=
        le_trans (le_trans (by decide : 1536 ≤ 3 ^ 8) (nat_pow_le_pow_right_w26 3 (by decide) (by decide)))
          (not_lt.mp hm3306)
      have hG614 : (3 : ℝ) ^ 614 < G := geomSumW26_gt_three_pow_614_of_ge_1536 hm1536
      have hm_le_mM : (m : ℝ) ≤ (mGoogolFortySixW26 : ℝ) := by exact_mod_cast hmM
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h1000m_lt_G : (1000 : ℝ) * (m : ℝ) < G :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm_le_mM (by norm_num))
          (lt_trans three_pow_614_gt_1000_mMax_w26 hG614)
      have hg_gt_1000m : (1000 : ℝ) * (m : ℝ) < (g : ℝ) := by
        nlinarith only [htop, hx_lo, hG_gt25, h1000m_lt_G]
      have hpow306 : (3 : ℝ) ^ 306 ≤ (3 : ℝ) ^ r := by
        exact_mod_cast nat_pow_le_pow_right_w26 3 (by decide) hr306
      have hα_lt : (m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r < (81 : ℝ) / 25 := by
        have h1 : (m : ℝ) / (g : ℝ) < 1 / 1000 := by
          rw [div_lt_div_iff₀ hg_pos (by norm_num)]; linarith
        have h2 : (m : ℝ) / (3 : ℝ) ^ r ≤ (mGoogolFortySixW26 : ℝ) / (3 : ℝ) ^ 306 := by
          calc (m : ℝ) / (3 : ℝ) ^ r ≤ (m : ℝ) / (3 : ℝ) ^ 306 :=
                div_le_div_of_nonneg_left (le_of_lt hm_pos) (by positivity) hpow306
            _ ≤ (mGoogolFortySixW26 : ℝ) / (3 : ℝ) ^ 306 :=
                div_le_div_of_nonneg_right hm_le_mM (by positivity)
        exact lt_of_le_of_lt (add_le_add (le_of_lt h1) h2) (by rw [add_comm]; exact mGoogolFortySix_ratio_w26)
      have hfrac_pow : ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ 10 < (2 : ℝ) ^ 17 := by
        have hpow_lt : ((m : ℝ) / (g : ℝ) + (m : ℝ) / (3 : ℝ) ^ r) ^ 10 < ((81 : ℝ) / 25) ^ 10 :=
          pow_lt_pow_left₀ hα_lt (by positivity) (by decide)
        have hnum : ((81 : ℝ) / 25) ^ 10 < (2 : ℝ) ^ 17 := by norm_num
        exact lt_trans hpow_lt hnum
      have hL_lt := L_lt_rx_plus_frac_w26 (by omega) hg1 (by decide) h3lt hbern hfrac_pow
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
      exact lt_trans hg_lt_400r_nat (four_hundred_mul_lt_three_pow_w26 (by omega))
  -- STEP 2: Exact Bernoulli super-growth for ANY `δ` (automatic `∀ δ ≤ 270`!)!
  have hL_boot := L_lt_rx_minus_log2_half_w26 (m := m) (by omega) hg1 h3lt hbern hg_lt_3r
  have hstep2 : ∀ δ : ℝ, 1 ≤ δ → (∀ j : Fin m, j ∈ expandingSetW26 c → δ ≤ (c.d j : ℝ)) →
      (δ ≤ 270 ∨ δ * G ≤ (x - 1) * (K : ℝ)) →
      (g : ℝ) * (G * (Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) + δ * ((G - (m : ℝ)) / (x - 1))) < (K : ℝ) := by
    intro δ hδ1 hδ hδ_or
    have hδG : δ * G ≤ (x - 1) * (K : ℝ) := by
      rcases hδ_or with hle270 | hdirect
      · nlinarith only [hle270, h270G_le, hG_pos]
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
  -- STEP 3: Universal `10 ^ (2 * k)` Googol-to-Googolplex-Exponent Tower!
  have hgoogol : ∀ k : ℕ, 2 ≤ k → 5 * k + 1 ≤ m → 10 ^ (2 * k) < K := by
    intro k hk2 hmk
    have hx5_gt10 : (10 : ℝ) < x ^ 5 := by
      have h1 : (10 : ℝ) < (1054 / 665 : ℝ) ^ 5 := by norm_num
      have h2 : (1054 / 665 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) (le_of_lt hx_lo) 5
      linarith
    have h10k_lt_G : (10 : ℝ) ^ k < G := by
      have h1 : (10 : ℝ) ^ k < (x ^ 5) ^ k := pow_lt_pow_left₀ hx5_gt10 (by norm_num) (by omega)
      rw [← pow_mul] at h1
      have h2 : x ^ (5 * k) ≤ x ^ (m - 1) := pow_le_pow_right₀ (le_of_lt hx_gt1) (by omega)
      exact lt_of_lt_of_le h1 (le_trans h2 (geomSumW26_ge_pow_pred (by linarith) (by omega)))
    have h10k_lt_g : (10 : ℝ) ^ k < (g : ℝ) := by
      have hG_ge10 : (10 : ℝ) < G :=
        calc (10 : ℝ) = (10 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (10 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          _ < G := h10k_lt_G
      nlinarith only [hx_lo, htop, hG_ge10, h10k_lt_G]
    have h2m_lt_g : 2 * (m : ℝ) < (g : ℝ) := by
      have h2m1 := two_mul_add_one_lt_x_geomSumW26 (by omega : 3 ≤ m)
      linarith
    have hlog_pos : 0 < Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2 := by
      have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
      have hgt1 : 1 < (g : ℝ) / (2 * (m : ℝ)) := (one_lt_div hm_pos).mpr h2m_lt_g
      exact div_pos (Real.log_pos hgt1) (Real.log_pos (by norm_num))
    have hbon_gt_G : G < (G - (m : ℝ)) / (x - 1) := geomBonusW26_gt_geomSumW26_of_ge_6 hm6
    have hgG_lt_K : (g : ℝ) * G < (K : ℝ) := by
      have h1 : G < G * (Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) + (G - (m : ℝ)) / (x - 1) := by
        have : 0 < G * (Real.log ((g : ℝ) / (2 * (m : ℝ))) / Real.log 2) := mul_pos hG_pos hlog_pos
        linarith
      exact lt_trans (mul_lt_mul_of_pos_left h1 hg_pos) hδ1_res
    have h10_2k : (10 : ℝ) ^ (2 * k) < (K : ℝ) := by
      have hrew : (10 : ℝ) ^ (2 * k) = (10 : ℝ) ^ k * (10 : ℝ) ^ k := by
        rw [show 2 * k = k + k by omega, pow_add]
      rw [hrew]
      have hmul : (10 : ℝ) ^ k * (10 : ℝ) ^ k < (g : ℝ) * G :=
        mul_lt_mul'' h10k_lt_g h10k_lt_G (by positivity) (by positivity)
      exact lt_trans hmul hgG_lt_K
    exact_mod_cast h10_2k
  exact ⟨hg_lt_3r, hδ1_res, hstep2, hgoogol⟩

end GoogolFortySixZeroExceptionAndSelfBootstrap


/-! ### §3. `[KU2A]` `E = 7` Exact-Sextic Super-Resonances (`137.788B` / `211.450B`!) Completing the `E = 1..7` Tower -/

section ESevenExactSexticSuperResonances

private lemma log3_div_log2_sixteen_digit_cascade_w26 :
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


/-- Single-branch (`r ≥ 306`, `10^{-18}` slack) propagated-bonus kill helper. -/
private lemma single_branch_r306_propagated_bonus_kill_w26
    {m g p q Rmax : ℕ} {W Wlo Whi E_bon Elo δ xhi : ℝ}
    (c : W26GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW26 c)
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
  have hr94 : 94 ≤ r :=
    (universal_mod32_sieve_and_five_rung_r_three_hundred_six_ladder c hnt).1.2 g hgS hgK
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hxW_lt : (Real.log 3 / Real.log 2) * W ≤ xhi * Whi :=
    mul_le_mul (le_of_lt hx_hi) hW_hi (le_of_lt hW_pos) (by linarith [log3_div_log2_ultra_sharp_bounds_w26.1])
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
  have hkill := universal_propagated_bonus_fractional_resonance_r_kill_w26 c hnt hgS hgK hq hW_pos hK_lt hfp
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
def sigWeightNumDegAuxW26 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (eMax p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigWeightNumDegAuxW26 hm σ r eMax p q k +
      p ^ (sigPrefixCountW26 hm σ r k) * q ^ (eMax - sigPrefixCountW26 hm σ r k)

def sigWeightNumDegW26 {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m) (eMax p q : ℕ) : ℕ :=
  sigWeightNumDegAuxW26 hm σ r eMax p q m

private lemma sigWeightNumDegAuxW26_cast {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) (r : Fin m)
    {eMax p q : ℕ} (hq : 1 ≤ q) (hdeg : ∀ k < m, sigPrefixCountW26 hm σ r k ≤ eMax) :
    ∀ n : ℕ, n ≤ m →
    (sigWeightNumDegAuxW26 hm σ r eMax p q n : ℝ) =
      (q : ℝ) ^ eMax * ∑ k ∈ Finset.range n, ((p : ℝ) / (q : ℝ)) ^ (sigPrefixCountW26 hm σ r k) := by
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  intro n; induction n with
  | zero => intro _; simp [sigWeightNumDegAuxW26]
  | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [sigWeightNumDegAuxW26, Nat.cast_add, ih', Finset.sum_range_succ, mul_add]
      congr 1
      have he_le : sigPrefixCountW26 hm σ r n ≤ eMax := hdeg n (by omega)
      have hqm : (q : ℝ) ^ eMax = (q : ℝ) ^ (sigPrefixCountW26 hm σ r n) * (q : ℝ) ^ (eMax - sigPrefixCountW26 hm σ r n) := by
        rw [← pow_add, Nat.add_sub_cancel' he_le]
      push_cast; rw [div_pow, hqm]; field_simp

private lemma sig_dom_from_deg_nat_w26 {m eMax : ℕ} (hm : 0 < m) (σ : Fin m → Bool)
    (hdeg : ∀ r : Fin m, ∀ k : Fin m, sigPrefixCountW26 hm σ r k.1 ≤ eMax)
    (hdom : ∀ r : Fin m, r ≠ ⟨0, hm⟩ →
      sigWeightNumDegW26 hm σ r eMax 485 306 * 53 ^ eMax ≤
        sigWeightNumDegW26 hm σ ⟨0, hm⟩ eMax 84 53 * 306 ^ eMax) :
    ∀ r : Fin m, sigWeightW26 (Real.log 3 / Real.log 2) hm σ r ≤
      sigWeightW26 (Real.log 3 / Real.log 2) hm σ ⟨0, hm⟩ := by
  intro r
  set x := Real.log 3 / Real.log 2
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w26.1
  have hx_hi := log3_div_log2_ultra_sharp_bounds_w26.2.2.2
  by_cases hr0 : r = ⟨0, hm⟩
  · rw [hr0]
  · have hnat_r : (sigWeightNumDegW26 hm σ r eMax 485 306 : ℝ) * (53 : ℝ) ^ eMax ≤
        (sigWeightNumDegW26 hm σ ⟨0, hm⟩ eMax 84 53 : ℝ) * (306 : ℝ) ^ eMax := by
      exact_mod_cast hdom r hr0
    unfold sigWeightNumDegW26 at hnat_r
    rw [sigWeightNumDegAuxW26_cast hm σ r (by decide : 1 ≤ 306) (fun k hk => hdeg r ⟨k, hk⟩) m le_rfl,
        sigWeightNumDegAuxW26_cast hm σ ⟨0, hm⟩ (by decide : 1 ≤ 53) (fun k hk => hdeg ⟨0, hm⟩ ⟨k, hk⟩) m le_rfl] at hnat_r
    push_cast at hnat_r
    change ((306 : ℝ) ^ eMax * sigWeightW26 (485 / 306 : ℝ) hm σ r) * (53 : ℝ) ^ eMax ≤
      ((53 : ℝ) ^ eMax * sigWeightW26 (84 / 53 : ℝ) hm σ ⟨0, hm⟩) * (306 : ℝ) ^ eMax at hnat_r
    have hpos : (0 : ℝ) < (306 : ℝ) ^ eMax * (53 : ℝ) ^ eMax := by positivity
    have hrat : sigWeightW26 (485 / 306 : ℝ) hm σ r ≤ sigWeightW26 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := by
      have hmul : ((306 : ℝ) ^ eMax * (53 : ℝ) ^ eMax) * sigWeightW26 (485 / 306 : ℝ) hm σ r ≤
          ((306 : ℝ) ^ eMax * (53 : ℝ) ^ eMax) * sigWeightW26 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := by linarith
      exact le_of_mul_le_mul_left hmul hpos
    calc sigWeightW26 x hm σ r
        ≤ sigWeightW26 (485 / 306 : ℝ) hm σ r := sigWeightW26_mono (by linarith) (le_of_lt hx_hi) hm σ r
      _ ≤ sigWeightW26 (84 / 53 : ℝ) hm σ ⟨0, hm⟩ := hrat
      _ ≤ sigWeightW26 x hm σ ⟨0, hm⟩ := sigWeightW26_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩


private lemma sig_r306_propagated_kill_deg_w26 {m eMax g p q Rmax : ℕ} {δ : ℝ}
    (hm : 0 < m) (σ : Fin m → Bool)
    (c : W26GeneralMCircuitPos m) (hnt : IsNontrivialMCircuitW26 c)
    (hmask : HasExpandingMaskW26 σ c)
    (hgS : g ∣ ∑ j : Fin m, (c.a j + c.d j)) (hgK : g ∣ ∑ j : Fin m, c.a j)
    (hq : 1 ≤ q) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ j : Fin m, j ∈ expandingSetW26 c → δ ≤ (c.d j : ℝ))
    (hdeg : ∀ r : Fin m, ∀ k : Fin m, sigPrefixCountW26 hm σ r k.1 ≤ eMax)
    (hdom : ∀ r : Fin m, r ≠ ⟨0, hm⟩ →
      sigWeightNumDegW26 hm σ r eMax 485 306 * 53 ^ eMax ≤
        sigWeightNumDegW26 hm σ ⟨0, hm⟩ eMax 84 53 * 306 ^ eMax)
    (hwk : δ * sigWeightW26 (24727 / 15601 : ℝ) hm σ ⟨0, hm⟩ ≤ 306 * ((1054 / 665 : ℝ) - 1) * (g : ℝ))
    (hm_tiny : (m : ℝ) * 10 ^ 18 ≤ (3 : ℝ) ^ 94)
    (ha : (((m : ℝ) / (g : ℝ) + (1 : ℝ) / 10 ^ 18) ^ q) * (2 : ℝ) ^ p < 1)
    (hb : ((17087915 / 10781274 : ℝ) * sigWeightW26 (17087915 / 10781274 : ℝ) hm σ ⟨0, hm⟩ - (g : ℝ)) * (Rmax : ℝ) ≤
      sigWeightW26 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ * ((p : ℝ) / (q : ℝ)) + δ * sigBonusW26 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩) :
    Rmax + 1 ≤ (∑ j : Fin m, c.a j) / g := by
  set x := Real.log 3 / Real.log 2
  set K := ∑ j : Fin m, c.a j
  have hx_lo := log3_div_log2_ultra_sharp_bounds_w26.2.1
  have hx_hi5 := log3_div_log2_ultra_sharp_bounds_w26.2.2.1
  have hx_hi := log3_div_log2_sixteen_digit_cascade_w26.2
  have hx_gt1 : 1 < x := by linarith
  have hr306 : 306 ≤ K / g :=
    (universal_mod32_sieve_and_five_rung_r_three_hundred_six_ladder c hnt).2.2.2.2.2 g hgS hgK
  obtain ⟨_, r_opt, _, _, _, htrans⟩ := universal_cyclic_mask_propagated_drop_bonus_w26 hδ_nn σ c hnt hmask hδ
  have hdom_x := sig_dom_from_deg_nat_w26 hm σ hdeg hdom r_opt
  have hW_hi5 := sigWeightW26_mono (by linarith) (le_of_lt hx_hi5) hm σ ⟨0, hm⟩
  have hW_hi := sigWeightW26_mono (by linarith) (le_of_lt hx_hi) hm σ ⟨0, hm⟩
  have hW_lo := sigWeightW26_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩
  have hWlo_pos : 0 < sigWeightW26 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ := by
    have h1 : (m : ℝ) ≤ sigWeightW26 (1054 / 665 : ℝ) hm σ ⟨0, hm⟩ := by
      unfold sigWeightW26
      calc (m : ℝ) = ∑ _k ∈ Finset.range m, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range m, (1054 / 665 : ℝ) ^ (sigPrefixCountW26 hm σ ⟨0, hm⟩ k) :=
          Finset.sum_le_sum (fun k _ => one_le_pow₀ (by norm_num))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hK_ge_306g : 306 * (g : ℝ) ≤ (K : ℝ) := by
    have hK_eq : g * (K / g) = K := Nat.mul_div_cancel' hgK
    exact_mod_cast (calc 306 * g = g * 306 := mul_comm _ _
      _ ≤ g * (K / g) := Nat.mul_le_mul_left g hr306
      _ = K := hK_eq)
  have hδW_le : δ * sigWeightW26 x hm σ ⟨0, hm⟩ ≤ (x - 1) * (K : ℝ) := by
    calc δ * sigWeightW26 x hm σ ⟨0, hm⟩ ≤ δ * sigWeightW26 (24727 / 15601 : ℝ) hm σ ⟨0, hm⟩ :=
          mul_le_mul_of_nonneg_left hW_hi5 hδ_nn
      _ ≤ 306 * ((1054 / 665 : ℝ) - 1) * (g : ℝ) := hwk
      _ = ((1054 / 665 : ℝ) - 1) * (306 * (g : ℝ)) := by ring
      _ ≤ (x - 1) * (K : ℝ) := mul_le_mul (by linarith) hK_ge_306g (by positivity) (by linarith)
  have hK_lt := htrans (sigWeightW26 x hm σ ⟨0, hm⟩) hdom_x hδW_le
  rw [← sigBonusW26_eq_div (ne_of_gt hx_gt1) hm σ ⟨0, hm⟩] at hK_lt
  exact single_branch_r306_propagated_bonus_kill_w26 c hnt hgS hgK hq hδ_nn hWlo_pos hW_lo hW_hi
    (sigBonusW26_nonneg (by norm_num) hm σ ⟨0, hm⟩)
    (sigBonusW26_mono (by norm_num) (le_of_lt hx_lo) hm σ ⟨0, hm⟩) hx_hi hK_lt hm_tiny ha hb

/-- Flagship `[KU2A]` `E = 7` (`m = 31, c = (7, 0, 3, 10, 2, 2, 0), g = 622`) cyclic expanding signature. -/
def sigKU2AW26 : Fin 31 → Bool :=
  ![true, false, false, true, false, false, true, true, false, false,
    false, false, false, false, false, true, true, false, false, false,
    true, false, false, false, false, false, false, false, false, false, false]

private lemma sigKU2AW26_poly (x : ℝ) :
    sigWeightW26 x (by decide) sigKU2AW26 0 =
      1 + 3 * x + 3 * x ^ 2 + x ^ 3 + 8 * x ^ 4 + x ^ 5 + 4 * x ^ 6 + 10 * x ^ 7 := by
  rw [sigWeightW26_eq_sum_pow (by decide) sigKU2AW26 0
    ![0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
    (fun k => by fin_cases k <;> rfl)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

private lemma sigKU2AW26_bonus_poly {x : ℝ} (hx : x ≠ 1) :
    sigBonusW26 x (by decide) sigKU2AW26 0 =
      30 + 27 * x + 24 * x ^ 2 + 23 * x ^ 3 + 15 * x ^ 4 + 14 * x ^ 5 + 10 * x ^ 6 := by
  rw [sigBonusW26_eq_div hx, sigKU2AW26_poly]
  have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [div_eq_iff hxm1]; push_cast; ring

private lemma sigKU2AW26_deg_cert :
    ∀ r : Fin 31, ∀ k : Fin 31, sigPrefixCountW26 (by decide) sigKU2AW26 r k.1 ≤ 7 := by decide

private lemma sigKU2AW26_dom_cert :
    ∀ r : Fin 31, r ≠ ⟨0, by decide⟩ →
      sigWeightNumDegW26 (by decide) sigKU2AW26 r 7 485 306 * 53 ^ 7 ≤
        sigWeightNumDegW26 (by decide) sigKU2AW26 ⟨0, by decide⟩ 7 84 53 * 306 ^ 7 := by decide

/-- **THEOREM 4 (`[KU2A]` `E = 7` EXACT-SEXTIC SUPER-RESONANCES — `137.788B` / `211.450B`! Completing the `E = 1..7` Tower!)**:
ZERO Baker, ZERO Sieves, ZERO Floors!
1. **Exact Symbolic Sextic Weight & Bonus Identities**:
   `W(x) = 1 + 3x + 3x^2 + x^3 + 8x^4 + x^5 + 4x^6 + 10x^7`,
   `E_bon(x) = 30 + 27x + 24x^2 + 23x^3 + 15x^4 + 14x^5 + 10x^6`;
2. **`[KU2A]` `E = 7` (`m = 31, g = 622`)**:
   - `δ = 1` (unconditional): **`221,524,368 ≤ K / 622` (`K > 137,788,156,274` — `137.788B`, crushes `[KU2A]`'s `95.19B`!)**;
   - `δ = 2`: **`280,738,011 ≤ K / 622` (`K > 174,619,042,220` — `174.619B`)**;
   - `δ = 3`: **`339,951,654 ≤ K / 622` (`K > 211,449,928,166` — `211.450B`, crushes `[KU2A]`'s `168.85B`!)**! -/
theorem universal_e_seven_exact_sextic_super_resonances :
    ((∀ x : ℝ, sigWeightW26 x (by decide) sigKU2AW26 0 =
        1 + 3 * x + 3 * x ^ 2 + x ^ 3 + 8 * x ^ 4 + x ^ 5 + 4 * x ^ 6 + 10 * x ^ 7) ∧
     (∀ x : ℝ, x ≠ 1 → sigBonusW26 x (by decide) sigKU2AW26 0 =
        30 + 27 * x + 24 * x ^ 2 + 23 * x ^ 3 + 15 * x ^ 4 + 14 * x ^ 5 + 10 * x ^ 6)) ∧
    (∀ c : W26GeneralMCircuitPos 31, IsNontrivialMCircuitW26 c → HasExpandingMaskW26 sigKU2AW26 c →
      622 ∣ ∑ j : Fin 31, (c.a j + c.d j) → 622 ∣ ∑ j : Fin 31, c.a j → 221524368 ≤ (∑ j : Fin 31, c.a j) / 622) ∧
    (∀ c : W26GeneralMCircuitPos 31, IsNontrivialMCircuitW26 c → HasExpandingMaskW26 sigKU2AW26 c →
      (∀ j : Fin 31, j ∈ expandingSetW26 c → 2 ≤ c.d j) →
      622 ∣ ∑ j : Fin 31, (c.a j + c.d j) → 622 ∣ ∑ j : Fin 31, c.a j → 280738011 ≤ (∑ j : Fin 31, c.a j) / 622) ∧
    (∀ c : W26GeneralMCircuitPos 31, IsNontrivialMCircuitW26 c → HasExpandingMaskW26 sigKU2AW26 c →
      (∀ j : Fin 31, j ∈ expandingSetW26 c → 3 ≤ c.d j) →
      622 ∣ ∑ j : Fin 31, (c.a j + c.d j) → 622 ∣ ∑ j : Fin 31, c.a j → 339951654 ≤ (∑ j : Fin 31, c.a j) / 622) := by
  have hne_lo : (1054 / 665 : ℝ) ≠ 1 := by norm_num
  refine ⟨⟨sigKU2AW26_poly, fun _ hx => sigKU2AW26_bonus_poly hx⟩, ?_, ?_, ?_⟩
  · intro c hnt hmask hgS hgK
    exact sig_r306_propagated_kill_deg_w26 (eMax := 7) (p := 82) (q := 19) (Rmax := 221524367) (δ := 1)
      (by decide) sigKU2AW26 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j _ => by exact_mod_cast c.hd_pos j) sigKU2AW26_deg_cert sigKU2AW26_dom_cert
      (by simp only [Fin.mk_zero, sigKU2AW26_poly]; norm_num) (by norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKU2AW26_poly, sigKU2AW26_bonus_poly hne_lo]; norm_num)
  · intro c hnt hmask hδ2 hgS hgK
    exact sig_r306_propagated_kill_deg_w26 (eMax := 7) (p := 82) (q := 19) (Rmax := 280738010) (δ := 2)
      (by decide) sigKU2AW26 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j hj => by exact_mod_cast hδ2 j hj) sigKU2AW26_deg_cert sigKU2AW26_dom_cert
      (by simp only [Fin.mk_zero, sigKU2AW26_poly]; norm_num) (by norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKU2AW26_poly, sigKU2AW26_bonus_poly hne_lo]; norm_num)
  · intro c hnt hmask hδ3 hgS hgK
    exact sig_r306_propagated_kill_deg_w26 (eMax := 7) (p := 82) (q := 19) (Rmax := 339951653) (δ := 3)
      (by decide) sigKU2AW26 c hnt hmask hgS hgK (by decide) (by norm_num)
      (fun j hj => by exact_mod_cast hδ3 j hj) sigKU2AW26_deg_cert sigKU2AW26_dom_cert
      (by simp only [Fin.mk_zero, sigKU2AW26_poly]; norm_num) (by norm_num) (by norm_num)
      (by simp only [Fin.mk_zero, sigKU2AW26_poly, sigKU2AW26_bonus_poly hne_lo]; norm_num)

end ESevenExactSexticSuperResonances


/-! ### §4. Mandatory Double Falsification (`3x - 1` + 5 Sharp Ladder Rungs `r = 94..306` & Exact `E = 7` `ℤ_{(2)}` Witnesses) & Capstone -/

section MandatoryDoubleFalsificationAndCapstone

/-- Positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `m`-circuit predicate. -/
def IsValidRationalMCircuitW26 {m : ℕ} (a d : Fin m → ℕ) (w : Fin m → ℚ) : Prop :=
  (∀ j : Fin m, 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j : Fin m, 0 < w j ∧ (w j).num % 2 = 1 ∧ (w j).den % 2 = 1) ∧
  (∀ j : Fin m, w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := j.2; omega)⟩ *
      (2 : ℚ) ^ (a j + d j) =
    (3 : ℚ) ^ (a j) * w j + ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j)))

-- w26W1: sharp ladder rung r=94, S=149, Y=1193
def w26W1_a : Fin 2 → ℕ := ![93,1]
def w26W1_d : Fin 2 → ℕ := ![1,54]
def w26W1_w : Fin 2 → ℚ := ![(706965049015104696593682881554572715350363577 : ℚ) / 6658797337875234031939788887132653648015943, (8490366750155706535767490555627273973035317177457206338192531 : ℚ) / 6658797337875234031939788887132653648015943]

-- w26W2: sharp ladder rung r=147, S=233, Y=3343
def w26W2_a : Fin 2 → ℕ := ![146,1]
def w26W2_d : Fin 2 → ℕ := ![1,85]
def w26W2_w : Fin 2 → ℚ := ![(13703277223523221219433362223822820842413548189032051865524494913180123 : ℚ) / 100215470057906355436149411528249268366177189165848154207107510496805, (353413240508891525309561012593304164643752093353058841273535546940298093973825835158020985346889 : ℚ) / 100215470057906355436149411528249268366177189165848154207107510496805]

-- w26W3: sharp ladder rung r=200, S=317, Y=6725
def w26W3_a : Fin 2 → ℕ := ![199,1]
def w26W3_d : Fin 2 → ℕ := ![1,116]
def w26W3_w : Fin 2 → ℚ := ![(265613988875874769338781322035779626025764430523899358203593915568511189640200686102988281393313 : ℚ) / 1384390614238990960596391235414387496104612641187100268805239238684974821277885758485561823071, (14710897920246498310551879801110733193806926969457668622596434340776742440375220255046714468502457021301299979779465925086355318155 : ℚ) / 1384390614238990960596391235414387496104612641187100268805239238684974821277885758485561823071]

-- w26W4: sharp ladder rung r=253, S=401, Y=12825
def w26W4_a : Fin 3 → ℕ := ![125,125,3]
def w26W4_d : Fin 3 → ℕ := ![1,1,146]
def w26W4_w : Fin 3 → ℚ := ![(5148461199153508620924197306013811161744039682903998591604207159757422439181988196236676907227855302083007292893249795603 : ℚ) / 16038557020308558388142536981531040725380074231441914861140030487366628116406984037002960111771606508411323925165378029, (26509750940708667414551407313898551638196601685850446562280980486462122735019821325036789616597174816352735862505848368778334777910510912665107 : ℚ) / 16038557020308558388142536981531040725380074231441914861140030487366628116406984037002960111771606508411323925165378029, (136076469768111196087106940942346715546152891563179051755281956210425227080901606461683707582392185570633278501094731735870675333254645535782705675299683879767665355 : ℚ) / 16038557020308558388142536981531040725380074231441914861140030487366628116406984037002960111771606508411323925165378029]

-- w26W5: sharp ladder rung r=306, S=485, Y=27115
def w26W5_a : Fin 3 → ℕ := ![150,150,6]
def w26W5_d : Fin 3 → ℕ := ![1,1,177]
def w26W5_w : Fin 3 → ℚ := ![(99793888233710926097676674346501921591693608256052250823909430976559808860167051090011221928551746885956668128619358349873706606185560894442403785 : ℚ) / 102065376400825306534437391838939444403106454408085639783964140880896699835673006969445010534504805079858638689074275443284439551032910142670903, (12948121312871200521992027205659757320399757295335254299125621555218780038548391410681571312940667617263803442289650854795653394470536660096050081744670972360284828353525705 : ℚ) / 102065376400825306534437391838939444403106454408085639783964140880896699835673006969445010534504805079858638689074275443284439551032910142670903, (1678284649918583131388615000002269309837020948202913228454261162620809851013668796801686616052981879341101541561061272189615411071476833862027024744580434081121722004464423344225078242204639297526665 : ℚ) / 102065376400825306534437391838939444403106454408085639783964140880896699835673006969445010534504805079858638689074275443284439551032910142670903]

-- w26W6: [KU2A] E=7, m=31, g=622, r=5 (K=3110, S=4976), d_j=3 on E
def w26W6_a : Fin 31 → ℕ := ![200,72,72,200,72,72,200,200,72,72,71,71,71,71,71,200,200,71,71,71,200,71,71,71,71,71,71,71,71,71,71]
def w26W6_d : Fin 31 → ℕ := ![3,77,77,3,77,77,3,3,77,77,77,77,77,77,77,3,3,77,77,77,3,77,77,77,77,77,77,77,76,76,76]
def w26W6_w : Fin 31 → ℚ := ![(354441301221542674426336240661708979113204403361478886003628106193929149421952813388360245159182719537246725504293887114229734164619028146193081315144595845020310438475026310063557669642634278875610599109005407975345529472995166629211190509821480649084748724973661152391145826561761426556728940685083168416939264757567593024407405590089640012330494422025699358229338062053789367254066195677733551932171829057930397527877021451755539452664823971687377127651429983651221771156472092467429105335211957655676297129505665620839056255973587737100102078662189754218090956131138446367930523041715259645539506898441619162140500687388770760148418009623751652417740052485174167757256589707566109075303670881346385234146002282094818354965816904556921537175227299482738962805524360842286041011813702998964731748725295799191308911077473073094421781416892089932008483473255780279260885719380943302099162931350715266868395633728823947408616475295255976266478575740558699005768855425247296783023878837584069595053427108875881478625568469480248790946895730673673523437873594133768080401609088439204621038943130746133656462322966709766309096894428840106141797956457354199471605776321831803169779667973300646415202419572857230322162483188803462904917769331030570564693864179636734764992711963699487108405864583002316443649461640711243107310535131498826605370684612950300398137023308429522816772830283985669623934783333313902396921707037709481185165110711975247569456600836036206223707214321316250419141930329 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (173948323790241559045225033148914860644306025234138189419197059060246111407479707165834079884154436241288032275182585274295257407540544141131955221836413381179681213163526819716306438200445698809885460918445714590609328947474657681849152243217055670127510375920508261996230230682830422543077584277779562663125717718184441486277371367719820423190372038225404924886422472583148593976657398828442024697277720436437716670147204408726526449082464889730026344780321859109337070304677224984718963526433492712808797210182070077622421589547200864660418241117756246164605929514037240405793509706397836720587482524646668361908253458821465783667465652226282189223832156388137466427080833468401617211616299383751904025643191865522432450314873216496928343650983976670910222558416480441121857016407775328369369794208840912590189606453562415611921748644239601826540608101703621581672398885539731813836347321561024350116467525800800981591891868781605627504982788764017210069574638035655700341826412370497002445791835649925228979330606128745099943126153697821668202421632756845114909485022609322225414804028644306016601418872072004063900880810407840261437697372800914335458004568141339206412392245574671247337096936657731286199635183993251376858793203727635580352635091796417625250190137941180839821857579357048680739600602802524152563188166834530038456809339418810843176996294105555413967062773157123042159515703133176937116803804213743176658227728037012802296305158653702552331802941742624635943759217763238573321773670266283123819240515526489402713 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (5491376666497582671819988831039748187714164689027242842107268433473227820409846975648564367470790790592297638234892083559581258764005149173749686730869895859213163656703540343587510447464383353761924914697646596980634894701436356950356085519944154997991226061123280137619259359574704156044745127643647635162607663010105717570675941320268668629193576320938440976384662856591254146150643309019979293457812227000699932767294020629179880489343991532234389535225156972120076111659853413818847791378304273064100120876065611971792526251214262093633317982019685599648229046610845576164899430451017428498612037635285337066436423376713574016805485480120039428263770007315893920852402515539770234618142062859549398762484231710600605517290048668076707664725855791195296199086423550320308153156644399879447023299081152492960024654550940479287828811431421880220173886135093140681415736939009595326357162519018174677921877327337940726166844605125638106216456857629836987206306216180197423872033447132714124644777291894075937001924896121845842978896646642320175124829657203727195763160312276250256343587209809253435210947835929554963114447984328833518522391889276542643711697411964916262085979193370715415345089231454673565584754513601004818011499602912859635114593470158020538831192447587853242134058389602337249439834484701589382125065510195442043573646380717792912625757144303325592443734118670732921293384024700712818252194794163385136143822234351865199246957513023876667316042317448717957833528738336309328587138351977487095818743129 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (173357334156995197286128207988059174044913376542289531995211299820647388892152063080176884291817254022584822335014511137091821308778103677823617892044145387400622176135564934214659162247038795564828636340359167590452224498722754311964407623907853211166988937177227858236029762621330808921272573976044966859957626645522903939747624628267006114315065438560906140600890251265965887486312205373665343334553302546369847939735915513194473978971453215657041314479448185709540837546893255959102590475045315899372922123642008693142405630494596693663763206095196771786698507620271816513458772414478005968521631416079829173086195622649056408327678605424362751759525795415803425877982246819436089520414576604793423370590849285167386492171568625475298239729882160273103002579549474383087096398681355484446998081183434845124616785732179391017564560648274147346120393401809917030694509303252733833891118931415949232424550144193367041532790378160064680088724087780448176036955002309036183839233896535122588833000322794408131514647437790578698105111598117746633064636197469304141747980322371905430969914461097452271039530140487019076373817702929994712002570105395614524149418268763248702033342624192179254398067087685654558138571475437894377635404810113562322582681737797604498639618421553366076897978838729040056429453081120750718136443092024495675583817851915827598070871642547331089074409411784461023368648515964597626992874635527365994199811963875724309038122135136863410900546884554190301170020901775508709030683549454953817 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (3581822366365949826293787552130990985506328426318709904976161920750544809521183852349766846651170010337543782167436596092154880224753723050637259844317865239598862896281430673313215855905400188952033620166215849829037894192230981326216217713259023695100255551722926460539550676923233922626256644337522163677699772204160454157520263935717256069186571562255189820065150263059279925843539945514244869849652597839532170388031239028351443208511501109326668224295331026782976329262728337133152285327649462955546550998222183995840512559360462187822620158892398219950237657404394062335858716697130574894839512142762888938584115351843772945538227582421743455560485467870881886410778545900978726999232119185461857200897518110473201201540143168091857926384967998886082825000484423527875567213688270187678181511486208956853774992090425105311463770064941634418541961949338672294942294472818049330391710156214776714560704388922430450022040897364093769801211144070370150429171925817655642659261097284912556493653622986155709789298073653834688558050901018235123424956868343229057958981038594010389686023523182031772825652809300967490786551189890298606133755264993542365934192232882820391178394840205219065835540156000669471664124275295529896047174123692981792571538451497713358202830552018494411729092851862529041269964065624022702198188817616690106956198739749804920050945177166816930991913630696316544610832026398377723261071982589823206821494862921312386983441283541568295362719899224999793276029324437025818742255301068395526653498640428446310844160556002649 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (113074592141051517088382171391348910400316605935453804973844612067262981785256049018972716717597375772234632732364435971355063537612232525764103764655059967663520082005445611348124186385454078166128802070344328159343159970050743088339007309540023868200403791893434756140294777194248261740683007168521650489513706689380321804015769765236743559102755364284634626231960949742305559210688485549952036769610181425886581672037709058904142536351676110142784015579773788146946708312636630413689485987334835334245894328411247309193402869721240041824095218865295125227190225956507200947409044594944334403550848012986748994097609329370487090478857948332263266049972367688520985122900795245289176786768436330533586813641833905095525837253363137642897366629527625508775977998824425927642169221848936734885347785728679901603866380719085828592797763756522902090848248807080462283703359436335642470447425944573765200935038767497802793810666358579843945594176822991880755849631424422456829303023972313300331469376835649060563707222356257587828835227797242007416174973432858626228139879691646923141408014230406261071303387815066520978322641064461599809717977458317941590016248355345449509271229778321641037856850079908230491540518607263217101849314648016995121304169956191771132592790999972669104911080890743813163039166278185978193485879528332058132250432381343689509626289251227650684798928791718094395407568165924318871715223641690226523012609215110507435958587421755043549660500477790697928135910372662419860377742325615160561612552219766746977529177 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (3569653120692707063170044879806514724124407106474016135580767837038568885439665782654704172850412063700412870833808037677672513245817935973639564319544479151021314946033202472615876920468322359549337611425053467105958613136808416582781897218209761559001012646172857265860664277199635061114281728795566772776460469993646054478055477359427774195579516802412940943248812064001619395823243605665573240669312619677973802347152407246060683182817324863922596077332488814365016596647325645990947927696061651900505123851833643439549116610318261553119240787483093024378290330363420553016809035543551771394046726370444917134588130435493251473744045857680496250687842328316200696931998100685718999660905861283056787334279924749690402063452931955045629244621540567373349377794401370024113149558867375626638053238710570495816690540094846820684605174030635648768995864476078109476523644177182076731173822660687034268882111903981982812228708296335410186486670535829826781014818109452801058391015573672574767657205919612470536110180842344956169596690913389387813102677448204159004881014864070926447961049044559688575811571511874899507403659600003793770458378446373873565378660769850340933106039928724272877775310558747524425436117914383415330719947402484614942240132799334239221761986174641717367702764194429498525859214805315190003980365426937676735721956532139890757627955544566412044425307022278055460762795791515533317313289576303243805900929484662982966212929606105684717136578325693392135495383549329913349632244410531880206073590312281 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (73754383972502971888910261573653178258354657108586010699374139285541829571718879812973434583803190816863981339735301863268701975199430045309527763442019613470671641959015687297395460685122365769301191838383858018719142097597168717228467718918594370274662921401231505168201204673317513390229064720082169731333730607715574209083994053486075134659327751229995411206902319008339410901727703360943606623233430637853150457915491842899160594088753962969064046671755147782076729060226658933658895532562085059804056042595477733549193213554710157750389272788948591010695359299843959814203922809766604258987896983712009291692266640051114991207027573819821234759542551789465911816078814243776017425413861064655460037812676675453734411539011815504135465601548143236497844342412756006163092510097091778618768979174635833565261739778654920669232342798327098193050709918033615779877500533848095366647950348127195643749539626075451871864546902322312503338898934518011475713766863881069680198893850085503426692941234542099776419940401013071975218911544676092753035955963520018041976798018808621471363070219652369483094672106735586277846675593937215208620334199522409310109947643052667806075312633644973095572284210727648417003859431649904019041600972897055466181754435768718903911017316185542409772328915398465570049269428363064160113322497230842173131445566678697239057080050177878668671669848593346766217047354207243154125646182377662143653021241211605318376688960128058175791874091420233690251099014961759765085127149486797550720662166717262111771228359550308574735077338457 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (1523876122200860655946076204823959589790577263582199311617656327273626316084198079259927271161237166604490145598495469425133161350225935779404544899782281810933071302153139620735110836053983076945136040453407627361151289245446524043927660913450444338294103140693816339985082704901246342761974575982772390910231260183933996172043667899392713144150830331472775681073226741392531566005010830090083681878755983291368712581813183210887947319467197624092063929612835199068619276379127369671635136192336908853728901592380269249510365397149829856951758896970360190369264560373691368793052555447268692544528191566591967828937127619946774580814536373046892955957740101935666940707530476242775018756680407025686178251603394816722419688731311025832996273629103131105942820513593995208137224360833532307336929893002870861731371169139191178047571847070177537762122400396766428103323135232562167437904269696762593113041123113535080513818109687547560850805775388913227426763819822008696951724966047126212493280058607529702097615955959776340140904453587365580822125157307325873874638370596428003587623534519355957729198337811040331577120142844873339828198334021367800417665533102538383500959224397160612741512492039398726169070295459672377179499272610859268915263017468760453734649916869278969803760079717591628068261286490905439726147166484075424342452358369148261747450411689710250348748964433759329458664080412938565897641814850602325049337790180887518770068435783844451061658402560728223271958087791436359111278390499997962227220030046520437093620906369690410592941773844904004913329583573300465376002960729 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (48107263109804551103929503538223562024995389725948647555242570974035941789445136007051108866452597717709668241603778736307541506390974844090009464852709082480827684832597876502183934412961197342006299947970531131710748593443822535683583039967644107652563866570570458526137692376241638373262828630057559483604210177997750802359924282127612663570903226512186718824459991697176612395862351403465476620126070355839367676118715675783123537208692058694949480956286651501929293264439509322468249987074440227564211558044329286409340039268493563816672162435269287906849328204422696907337597858966675777428991150301654884533681324070112422369445271517470126410083650041629437712913727759832960745249885752911204104425832555130620543630391023276746157535523090498694515331406976110657324808210245297296280378227020151401568231832237199757522976863031300344727640978763343829399666288102361598738638347717940596535730850229056432449032095246374615974506200594127326991389322964034035754585024501519895514042612289685833814994629083639089897509460393513876710569854841210939679301943828901087641022085278696901347751826894186384042159172118830061000010171720374313920734894556492930267106416990840807810378778823785538619851925615208451276527121511107344464869077939399490013828821109200271692266328503263860233156760023389358861952113763844882262689020572103820688976686565183620581202976341752471193015093822704305733166478664684270952337454849439994785976965476936490792974648111017005779521657571166429264420823121121293671122245444628742446630188517983643829124551064802215822464853614390617 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (1518698751295818927330517174465661010782396156427053829852480947507508591789277181080255123757699184037174499076273374761237119478160184833043185648699549294085044954895714773246190172654426829334365211791662725754321878805536199827492073005784634813194636756596646962031062732920951093027782130803501699333248310324743977421632759192796549563859901188276285147750852639746133462144530281733274742102913273742989591594716402132364662358495617650910269030222174378477300218352142989184704241139688321197902410084911662500597408869180609666167900243572267685950968658470091056243579174349423163362938744424713613296122273202201380915367090147088173006105298408792215064512763384824623589412953531660161009109405382906291726366265357428510725855512861420179937539505518517287889118311215608208776179664008826931401268794807202417732988722900202028055270001932559712931107003803435146109503828555966106586443400628121623362693547464897284058204992154713001191577918159128419512165640296500569393242836639775108149630007482030759751655197145401694407419726945014944853407255025149804605903839067101604131436738689768180164585198975370973919836422568333998541958446792733511478689850679558285404040368708410555353685541647884457596847022685281379710755858230188681919759561406995417603090101947872833242200651054963657243017690650030652513572802326452296083870527943310296083961584408272772143332691410340080183040937029317965924694881031859084205808457661876906054295020458513271508542219196736354414460760137851708406868703035470728059636514135198143339763129305937666026106201 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (31962545751466955408065015315547362404364477210629645866585821506366898813093029436322799755912595357556495864157056125916466908485126819438795759084168707811424712022267884881616820373580966798435702544612727974622024650539490962555644709801967785581861816710321813337548489042869935902950203354861846179104387286549005024825722478307256498417347444526550648669282143166326647016484145095534192144219856568574549042176633572088730625896457873894579745539488295479391774269988426938492428489988523940069790939777210174029203062526547998518031718817087024497453186790264994122270340783016341067013003734459859084953469164416343609761391454255873390148246383421568894049382657266055979870146690623962806610849924683507978293178381765085623011803042563212234756570829683408640355006891860833959368621357018600581068296997409989252782201840794501106783416783043512276910321790099963045412610932939628426305932680352285247864394875859856700509999985653193478942109475402440537557625154412387065711948128529831983407258622000950272689796818548932050308681993538989559179498879245612149328538765570349567143589698597348272260821814113824710274157149774735881555058723765366444957845808212896687617544288266699895205594155381727668985720943130171673955718597843917108692118745547826931711300841494195322609887013274169795251749868792685352529477382860946256204016826570318208252778020248352247648480059327024130108275230024200155854672025902079992049133671466003334385714986383387267407336071220281131638481843894260990499975314629358807187818802666429528875897979530585 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (672683986895321852907310462166099312602995783386018185263570149590680511271533408277218008362360520108215677578138776360292191455081957128003949244326759993388484674429583404693337150676113999741424169005633488123285276878039540602320346825553261101386792446604976302618034578390245355738112298085146709173716075947168452538561314928007042254735316640657167235982588208936706133833813012137877826306371286365831279729157458566247153671615265874446176242550552558237858743001061522021770219296665990358239823663259808785856598341206912275558039334965146252699470518121363797057055356464252694756151038707167935515759231363647278203602847640151058502368272047607087633293877975014462362910526656116695084036919266078710198659870306349587388007289886436651807201721089352790144752851699533634119321177475337968889968384605802711334511186548024941364965183205878219535601226331151107160862236859361336556237559531866414236599726425626456430165978620630564497969816590871910892680092672946825719110894417577175604865438175264548367495582314751428944194703555924858537257937384517190613682933578742197372281253288372768575133357964881368647131749963544759416990835040619252098981591634198310113666035207050807091482174447985571793595612512863480589229064185130743539981123794611354464019166128101687234354207294340454647742148771185661355145391935245074856554936989788735097394777947608028052681349267592191383132828109557189490456273425432987403141535432092049396711213936803299437141816353871890898598410564515864680704518226637903817215853139749983874393 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (14157312428864255792378594351633493442899596875528810460621489412843021228188553239505895372941743732484582697066678802417761799503812516327398185160812904658777996170732000746163076032476264807478834361782959884986800427275517013727935591621559660201214964642269335797103054616845035064155942174062110090430805403870124234049094553440393285611273824896752832822545048062591314114427633186620073213299141073953536750908206360686447411842478835908893006070852656791983245886863962528208157862693003014223589578085445841724870176369186472918223298935959352717297352253537511880455026674608213854229652552124380352966622568718741333718925650777430179750518040501965357722573747783017202691986857213741122469768902952073633551419358405715618395411188907721489776765147839027765574139315371156492248899363365379288838287231450252247630959300330356046144944318708214051193653264192126796491745649120376985582298494965370440116736665025831634489937769481420264754738855851375861736085190124263016082648597734332660024188170439725140971939964676822588122290894074129779343499297320500953096877566938454077156181219586717074707837973558569786475905566342935608320572801384120148304810799987160071257632633249974459691255686374355316089782129767221674779198064669267725657578153251523261131021485737494034212366590508034680698092880396642261529432005579304053414478002297514816523889245911906885805967334986159971830463587990244630949792243129918959327269831103638052214674932412383039410360909282226337044034896140800050408138930548506661463895174489 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (297954907672960113703361739842767071702091975457349005640912021654689309966947326110679568488786943074697019049254052812908693853942665347675627293080808262165808947563337699567832549409209089272727246682617458354273369216723437290584979438781027970302421560118025762732367019099074701194142927575079599127810546295456534061984337748129970010802347970933812414918822420778177563711185264795301374486823924852790748961171219737248907888053599465488037414323455654188914369817934019118642450463591677176717730676368550113258698309105591733628614706954089498910033894866288526363211378745754701133857497125728889035369808779218639033650342898987374299524116353099772903252658329691077117404313055934857784111470737773664192484137838615383444768911500010925653849971477034200989951511575296019881468493952986188400113757685308690550352153318883139960813003502029055650819808958210262427289963405909746143339052814521628353692508966270262553868535001725862406190353685781616338221147625089057914694161208338576904661575582752476299861174825965793461068216219755754020139033317124403916091284100186739521484937269308041107252736074425212291563680451082772072763007568560329633273030036200913215344017717601276130619868021480517792285533315470763061987183161867453756686477541249969248140549111760070575850392475136405662168257198050383705224895313067688217749973288748435669367189720726545763939253086161320150162174425391239602342949921506655362196868828586543164323553058332884201104937900888467527702380559469507898741638461030788441 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (6270761308156294356243107920321579975094162221072235847349300300479282484519288366917301357760881524859745856010689062333105855155570364689865323470216213491145356156059941957485817931998238127637647680873461646527404192745413745376784563362252788429125132526871820141154457223772627130237873039092742363880807926473303451934088743391421802401824605930725834395057385391714455190713327414806246418090480723988418163516790817347624463194205973195843350082472735652016063743737416610787786660691650607135797701397069563584279394264601959148711922047591368222282187967576081097507031180888918027484519178474581564713133883673255111192407979926352411931153730779937829686861087784480130491632147829914848717564842285992760304919734365686153449039652824913184169546798441836672295453221461964669711970296614846720791413809704762295275348587198995199510181296680114788550203616718230717471875791653229681300875603063233816576053655410402376319819470222394707517315777854607598551282565352816806763678196576189117099450949962112991123602605268247264425195866802249119748325765420434057097731512327602402797322428957492825898681514052623141679350413908333065562710235978587934759603604469488471119118448960191470671110092114701755980218807604424290255892555434428807945483919185616005937873646817325708826704540900732236737799265622908942716211187125865820673554786100772095041782912347185232834585591748057291298582874671083385567223472056042307301852291332834837452939374906920171388282642586522791110565692714360330393349465 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (129563327775648109394364156024456804212798079418165626453298212472506272470201133584560932674526348784457727186067354050687541259136061885421431521827345944132250098359783048036758835809538815925495564957218408815079252774249412868816677032443035924014468889891423454583952432421139561208913933534640835663774653416017699783003924693471667875292355761603810633706397092725927563230881495215048279011291757528196899703446453574992916592971594356156386128595583473059020115728047472163002439915782157197446637154167165807885752893968325366127448480474361065254955502577919548698417353334294959158878741584934002709217983139079044799100080439131744289909228328455973035480206632838046902161394066621225794421741721697574495977767235087073452833325321541769613652742686195476566763319632771639251556556530691532238088906013459629845684480538181206627212964882789734502133852111678303185271408143401851168667928838165913574263539119641101499224694463952933468122362757614443725531653778937327913406698507482732220650907942141461093808877097956966544241246479763143562305851069946401310847576866667415092158427493627089920521380062444020451113933312697940482487469907803875145312463519335992814309537882940151301904676435546555854971163600713194315891068939295043874945282479189484882396154832816516090745514837769937330566174765215706484237327138765113271584910600110277069869862797708046862009186935132930495007149727098051805639419068622355471486484037409837282593910253177415671629691562878970031683075164591472428501916260009299902763682252711013405814105 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (2676972552354345356728783109060463022938454532931650597969898352183427493250724327564024005526794167309184316242295767431846361557144417709754626368079834300937188663201720936491007388300262527192970647493109104631647800715516081603541376814175248583747079790974384183876532643396784245411323726192679051160545019508987277074171016343286705082296387252355716384780077948032011000167494034087117773783389065413138931440246192388746787886009298845436165815153657422907609675798570320700077374671992688938270588065983674666831121739498206710659518465289625497664910283501960209454024655679295077541231628744910638476687987302387541706325880087497974644436561069676151989634062214930794231115999329489623141628731373244388625347730115735024847160543780109218864843823991124398869502999700154493813104063579805409955917811556073493984173397511180178287277741491525353918340610392441061836909673436124233504729707065383364967058759617805718641702883566456922827062702763692844931401540618907822859497321937390112961912870479205601736599657939319413406370515636079944030970279445772464447552031445316753261929176944740384752343869206638974760787788464354692530507656038467090633682750152356398427495613566760234265541821707919645333682622421874380584609337360665186502920662949226832894353598288429190023067324440116475477702542628548599514605514149610542390488720123987125290941342486528115571229993995542216642206094995656584589771513724682692333510672308611965141401363101595693633299935371624000521198231414919969286215440106819004004810082311024595281592952447168844266069926749869546532185 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (56339585192284600345229160639941417571144767038083838816972062859473305926595205878315332001004835455874223228468913184766265837896771432754369815371526626117070339051219061944942837559256477520172471404681982561806523526014145223764028632791406477080060059965989752144165354610132452926530908982807300226937457660679756418189942779082454829915144044510909796857991006036662366391428763181420185280288006941997814676523407657325510387868826364042456122067437380657056803342947877809490879773200665809854211007536991144485386780068315645857116188366355964790210222892007341304496836187378746371682961198200793304424148986234060389187259565973812987531501029704227869511808658856005527558071982505859908486848251088981946250086108734531876686379732383240638229160951167193098637398938060337522613855672471915022776603507333426103989329617332317501948898719958235849011067482416901013039905244954135253875102947870458330526902442426391989968151705344214852091056524342719044094311392246101158377147028544221093059663302752295828370243385712862000779941778708400502788763407307420451289193676735194227089106559724368228586083441301608400226245498956367805852250758901345515541233432765272752208015458819708663509126540034758614959642191982733993218516885408467938595718263928285145601016953636224389663593139247330279766909603465513370898430158114589620991319150235081703523799616206565045014836719838843667935143535680109948978753227210732606275412120076200258064151109754188511370824797854377457075562766530665846473421249487259294838772745322676761504102544211070653207054773593 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (1185723348880470196399236464325391224056779739747701674307572449195258859099364059934807884164899009475567312388378758895529305901088359735691008267547300470390421839064290876625179026952614932384885874711746121724745574677150689237274764995286744007447697973691354307423108057381447960748162530706471524243575380026680060687088621125764072460943388910362643491749823813461845585781149990426103014074926901040127601291172288170680948781288298476833735265710737603304006272139722686852449904028967212326896545522142500980939986892954978061239118103576750009005960374049696539165195248964216779213616815192064521087595987322115265107025752469578361194681421964044968227499232592776655008033051982096198859700645254317188340922895290803541581524005903154696989814842062641463228539208934632042018483778264413890399400750365776494138910037486756668508823619923023538992525396868177591022338429679843711335617493948174580941227447375856621097208968701363574880650370828058812797504486827718437054981468774528397767995944058382660763789368698461121094488961119286426674213770633301929298878330851434852238613974477907478804095737924758803456024176018734639497058592322551589156954947829421401813521900356940339656188060123400653896391410282497923287802477283379033008429043340723380070466986629062019387555411969596141498983209362581071923859667190829601869658868913399393774541562445395311579720514840284556594178309794897860335278218714126513579781314096470638711905125206811423140633254099051920575381716568429604817016739063295726918199298796155607266662739763532524889 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (24954742838128901545957121814047866607316251659309781445079307781500270517635807939596178656680644533085221533437687568182185148792531526856534922518732406374057424918552609509879361891743821110961446105547065870852222853975474208360714223785847059131675307996482179430701949922077098032376864988092610766985191139688565344128586330274634435718859075070018779204157350632424662471103147360033530277643506401342498520646494467034140091005521459235857755756709131740360616096176710373264965795579871201114502929084630153321405816492783838810213035809572595253048468738005405587839968673941725619563676516534249602819314223892882657001344870087037358868838939013905094078485518606487395658761957492233167447673489456434015248441033345340310746511841987551227035003021437063379309843069973485108541024381250012817603964255948160108503670382062833339444605429786834127498930542685416289837439293032172845855028978351331903248441287361529550253614039319940979566311088858884432167107320031337020509768507507917656913015107505321579731969311902151158793969371334293934023652401974789119944209517828827523592718037008918108401011886261406802983715836525049732926591796974721498497721272872786435691461038984477881772041550150815372201171882512564175272922709729904681344191038066572118875034318488025904661440601405866852535416130029159433608680418658645371176658987071918060476868288871467651243074801049864538536442530913179956726898346393783674294531431939842705234063047388538704335696811877981898342762018832307838153816427144518097373533405801938072325713241 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (515602391321783715090418770382521808769595820694926446883156294645807849205839241958214796780680621791988976310558693713216244850925666740359491156213129483367721572628961936104096729728540726252672849391089830043436293530750017612894909901621894713143383621001722002880859289876928584156469816808270116150204887047683970316697562527264681527424684972891336427689877480524272933593524980963210788881305793333009251373438310013665526762048644957597441677249000740632208803963818315596565159679799416440348204832920151895534168857647396320787402860160803475821805733685800604613274764907913107040837357457721994132369560905068983074137814389217619090446445730396947556587440148114674058472117150531079421769483889818586981614420698765435666029681883762046484174646913641316643170752550795978772977696985155565272184152871776424691661158821325502031195270241601532123595224588974300178411698929230531808889252575917424043453721599867392048262150853297585165475529668565788123895653793519784981964909635722485557971293683436788985515151567431077116213656333299566920954627637338048988634390011484125391453048353086801441023531598864757723343792777113222352431692372380720191151790093085495815378650612064926332435969059196424850912622545679264387284461225558392194005893938119360727458906039038934723903614494032037253047433481277166580154537446258193083110555080951271467180903701447194840864714769224579458669362444176071372192252733919113421812731731208603565349829072462724250539423155868821922919978176138498417236622878070065360720379897315969076802963136331839861509981445846653041503577 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (10851371944651213763204069453624220049132061470755354887300625320959578274027811536903258933420745752390624781650314762758610347213791363669842813666079772377951528296784595985028784796445143986090140911611466119576222295283826038087086580232652406153305002414830962782861324972387374524147176934297859255141807087815590468851744885571152024834359412766944220904196704353752721028670011176728174909420880899341299250986256578901616200904777636308697336128234884048958892516678150530277328625702023432116194118169710762485106873120567754548202737211030893405651774270923378165766268196378405243894621033123986597526603425481046658073696441679216800823295501819749570802510637395818934158842041073460790863761715177629386089677549650868174743139929282694112432101832273926688724922646780464170503594814304014787776091176679321271867814494001213452819945237900743708997801521588449407865699641645783518902731121781410756702570962852405949174728627637834145808962985591472341612390358078896024133660699519775018752078582792150184569916642308456554956090556883682198752315676889624715803154503339822532007602796655146089889995592974704212423918659202871354446136213897287513419334260324330442992928788874951142886276887246766371002877330641715900816987426039561355400511666349325095414802426157433727468614707654378830220024508415302300057825586723364737958258507933791690331460314065125818820158360215904790633530047172175462707221947248227430712959394401783297597171415231459328147775597786994648265394921380894470117507576920915430525114398148678166050566307925637326639617710615897 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (228378058486689842659396585580101953088250068123749158029854944597194009006643826971079552450815536394828506540684421133380537377378174940735839019240583053662203316677089835100181172896798117992605640970721955641659758084883179841491370367916751148219253315201784767952814282215868967319644251246572580293014309236937170248046888045153744361985957770323038171689597976161097086802159160666289228452283148354832694741011029470437446635263619772612655108651989428295628534203360274759184854741549054470460826584919767540366606333523817696855605305997037838257247483488567207419517153745350812575805152016892368947608676529601005044266382234737198739692243320006209815490924647717742067339700416884023470764192658140333651086519247550452667516562851511330953896851675951473479526379523984110851401938779955650459544644868018438064434989633329162373478851825629778677749110689317210918351794013592355573572953567644456844677599951359032348142289779570875678610217481993977183247920529942163630062420602518427941346730821213482648234968060116894042388601723522053402764684143484338425826493707375207992470208449167797000459740970575940030566692692247510703306331763898337584254547166240354063061224007991778246214104692938578235201470159532831055592746611368255497405605170534816407757067904513651542577582098789533465248588811197205163604815466631687765875605091201018340729374731605161561389511120775681621652939847691238483387684021208137881947749970931372647608626872689967316508166849655341194479579400298674365506518918330772148200577777526876185656191083654154939737 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (4806446398131121181303274088457597783558527589890268880788184474723351709957863142782908948041731617981156026610234942288025987108582351699096991816811590078695108946883917629776317588937903090110822663121169343997648139398685479434113955622933429495864450004496383073544509654731065681424551128238310887719292241168538906376610850036213212153990126622499199599936579923174759990105308403673837942616160607732888065578627080949467454714862328145208577679541894746777516257254549791999383285150776780871635759421976299458841261260709773135385156215563328664176019178084542037074267459516975723064885627603720097478505857528687124275881073043825662619912401050577416196813234437528203570590316788022169525087169906999624039816199190863836666167778391383591544968468945210269822720594203469296455603776854491765663481800883650493184806956493772357553901334887497006533322583229119436456282797124530073176443277238398435875400876662105956267908363075680373512864072944465182820633084931787520480139385608706210862812644821111998982911698448337991538920818196139296157301328153988820278707917831034638630556923109619697378692968613445756274283475517938698053912802703961437871352031821369070910393328166555225194875706239067045909246099418079633103478312429233558682256638806697290151499268745847188786931609072006882957586913459369232091416574056300409624154799538370609299347203575546776717827757526128443187280085292435599054673802970825652204502617874000514858092762293337743791514066102263137334993767663190477492887245163109674683868637777157104498463337817 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (101156508340550750873509322842915101933099566896620593008605854909889642006056958571236235129287181904613801197113210543821527032398277773334543970832707479327953702342049833268757195552791840265419212937241831612673020200449074502821311451934636165598568477936277544041833027692364841983291670297392745760076909899324979535391672349108641339545508970113338711014788688385269064340292534776728407058153026817410915260282835088408109608963941394534203501557743278795544936059653287464397422959592647301417071635988559443200814060111900906189309045799429655508807395407137713153103124065028333275097492082759991756497019014656218199476526786662221964655768460978747333669932405725041189242332929846229614859621555947148577609175405713113075987466987705413733377788031200186153745456411912393925900694490361802817094381187873378079208013220079842247218856804375387864773886587696598403826221097721999724016742460693410154102023711274040489609156751728652799934920539844607600396999615173522285382945972895493576156170084557694034713408014930103459821075276328569615455133686742994732460249349190452174812588817103445476468313087875202749678353469156024161551924982547627469439736557129217235363145113037231002466877698542908731708626449138221946271063051816400142872729213565912615818020051932637235757268595523894282606956235060696384614341480443788022367060558382907123425595610649940472755541177332203055863951653427732024587136213868101300691527166816926794824721397606520073121797279376176328140678967619811146406941744537443367878546364083858777 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (2128940662613161718994521631905648615698050974376046196506245549100995164953703169409286489287778506753376331117971390711419744557499199546836890067624807971699724424566643253953037538220291618206498549986165571468590519427220567382857450631655080210471905858293057412622556995038871030329636969136847027603774278245005978030634038187911213393206868178067971454399355654343302586589534250433029651016212101322983009210922361209749572486706019894197457226281953212511799220352482840168532550461813521120906160799991188160105995602045031865256863705073966329354729731529984665586604762767509941065155262727195346653153326876416723793671064755919735357031682649543808067807829168422917911357111197255334570730430324274678979714929149834372034851514372509893220837555658695663284157322094986946143906718362122939765237561983320410085678668488601828396933284145675444943638673761577756554826719048129213022104039977347053113802897186776571293883761125729895142169038135577355628641347244279144897835617350082713644029725255864563820575531094903085370663383091641693887263134626321967509052856870677604192807023067840931582137431249748862140700289100530508987027840517087642114981586901702658378585025556320431390778938656353533779347830743819002220287020659588250551685082623839092636928195229242793879971317661778843461721059676369401135070078514619693154429076608519058607576435862442011597667575687312051424959501155461151145471520160066827466588493898171816675304418648939962726554699512630981734448992013619283736750393681379787866238297 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (44805701771250868947161233923090381843069576022028330432755906910171153717201339032547872909833037357123390675744815371459398850442099345709457863409005397339519446545248461999156039097607870871320239099436577842525700643255624964296480915578135624162388213689296736152155233394987855737932254789880807235832840027348970003001903664345141445314440225512355158814593574596446503075190740133834266044127638184977962183500643877978878877157637120886502897790574011066326229848360754036716515332618671584959338850251699984909155782970256727972708074878437279074668542388467182121151938420335282900023695318083615327666908887764874835363098292481784069048029336518591613589211829395513730052413167788692649049667554079784677179545604890239031664788168874666908268189401375922050074776912767310933001964206190725763029212980093046278340439743114499662837148106183832213719220898055121941863583475864126947920785931159811096732148973901718169357669128060513384267830928673194257485346279317278579138473619124535070600196302918400874268901189751773706449726350213955024293316158385159764424364616532125597326637449726864508398901873497368111213710347955329076943024287289370675359429555626178227539374026369625802920225267991062452079563664828493332234802164849438144554995817626570067147913850590381358574740058353194522767761588320982387092768761183918581835806730189620898785853431622459539070863216705438298380310905239557356541906293357185692160057941156051226892743365244491143163500814788497766971679764687579701751967438728537 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (942981148544605755141636788777911775540432663960710475859465616473165995608204390512349463333884313362020376258246807645898549247132363186469740612925066597372377172252429319321289366735270862397337016014251138619590969417685277663663002307712895614386477885765620618244113937068846908161091717585674288104664772046574989797484935974971963986535003556208879664349401036122871431912024791248876993812825986695146522994426479441668060081054286656956234383909651916627350677208047820847419945783970355923630717428517042428008151492690519750021245827399585489848980963814249959930936473512911062260695492444088964010063917405318233506287785738650751452214584356023870661183303775737102580012667811070642633684077485543505436414244792217616047535969536114443031548519385824644856358170989451691120543111929168871595696150579198997547645252018432256970807959313641260473662158028362365430097757812703959781090937880052802453286524998386040674085065443142471895099675332796744738616333088723950858827636363048785198523748428957865996497275843057723500900227679754367333907035164110166322985180231338622246934402934844856469567240905217752509615219685827112289695528942956496068658999768460835020622471213784080395194462099063868081121304666455100741063102442607632999351553776650608723924036859813697062345258243007869553472494571412347572445264247087464253202876446290409648954081661668929725806069492615170966710856343531175240373523935117433512105073294516823272973663150834239308628467942374894007956510540237040643417 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (39691977197467254478553341175602854054748748510484267948068141111019663089321772091220003804345040000832405164459744308714895551097804086932568292553100679537058963207622348705547211910193707457356228007912940325241548688957100967281066458451798605790091554055786572071996450252134052181637660654498540524543184859064456978470827556790690116597034648776642228606412608542558656759884848737735210006856804502776103706274260777105632195525017605269753496099454709560841145093186436708779521928676806427368327982438457392437130287983209098765593052544815984035070117314329707781753231332921246998900571126161605253682666465988628261537126434860649546943236153018382998479023723354320409549718290787034727298012854902476594430086116718475491380218166417802599765966382252487354852883234053641001875731672856274623525030577432122331919417884045903011964077680924699189783375559719881580777064229218206480183991026739411663760317079533786658647353758695597058867409684352416536134818795364230205319002275706823373260483974697344935088146126786446341360436104403542084049059268052041746566196888563955715448137658568127397175364180081627479963926411217507630181484331997253479946549005242272827432122491131113486276247916617230802524336417523624063775682875877168577268569237521825289518661597736907260313970546790558152650161684494917921425124342349242345626847626172435419849468228087400386904171080939133954107620123620293863920877261199421294681443850409543064831610217153819693116710140315588026666523946329 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087, (1670715677021711156230997568999070558105832629797654562223020233392245736675056146449131836451837127756678680297975781836046865312224943466213422061640741942627502537633499100321337264909965840000800466221234224905934675661925496904141559960960823416857932471286201514385665730106862021579555234538937928691548556391363403335352088328013075714434030582156586506746326221783602097523422681481100677399087940182020441803296479056272743150379338797099507061116177687557985318127646883732743251251530218238740724008384081682239823265265145109366519720276116446547786470923694825922979575866128266676743134598231812786078805998897563902464205107500442405461436035453681888382415434951419017746929747386263804539073983502918430194977190779621020360543021797949910443351908693735048378611210736232779582371743611981627886862219279097727543114755552505939543739585728429688928507093791790705405145535366123629041218425825958295263424200498185833880506886277467584312923265935513536940622561357608079702861951410869480775941146243939584475340779283228767394547802744950003567071376589149317866298390132962339006114850047542861621190477465233449694775767695093368115403796862311671678312084914728115103779087177403776941991860199546103576209109890426138001782791287319791013436110950060494810804594184376579845093318590662051183098614058545361303856649949542163426147159532822992013385286983827256018960706777206772759482842159993769119447253134268476052457103716917633275451115522790544501763741510659417 : ℚ) / 8418959570762003889462430004822452140033360481299226624298118889004843482464125154947654325878306814450979525702689659236489409181610967672198094774550708093325371793290424226770534033331702169154701286235463006426018540870286960212738736318807077801529589934193150131059027147296041447657558601453812533041661403690462588594076387345839917598452536036194531435101163448304424028903128738870712057635366749831172453919333918620335802362228661045261808099503016617699184588251563822650743955487853784793251005778174450245734840337830201458704695504261973001787935951728095495865828114498066973400829767138674686958460574151905700581198743907497016919639492651310068586446542386753823652219276118509761740262306443588283741697189836217003973627432150698099058332785554114414241226455883689287726640826960637578905131377298446375522274331277180038210606867214599032073331514066412323805594819440652270618390530199573121646958757701778888782956922479749467780048208051195325158598000218829551095358127720402749566380600283446796045870049314454430794007605581648621754656652308089419637532795991264691143613547236056547078194555602064584236560349453284491018436833565902363529029012080045612678153353728085061644797746402513074964205744576155939078663454849078301281414945363649335156869747455867101323821674291449881153546986157372649415572459397787980583553300711771125154046332698024198433598287249985406646784322538634298089416778116315266514269274322698068984342900491544666682430406346977335186087]

/-- **THEOREM 5 (MANDATORY BRUTAL DOUBLE FALSIFICATION — `3x - 1` + ALL 5 SHARP SEMICONVERGENT LADDER RUNGS
`r = 94, 147, 200, 253, 306` & EXACT `[KU2A]` `E = 7` `ℤ_{(2)}` RATIONAL CIRCUITS `w26W1..w26W6`)**:
Proves BOTH `+1` AND integrality are strictly necessary across every annihilated zone:
1. **`3x - 1` genuine integer cycles**: `{5, 7}` (`K = 2, S = 3`) & `{17, 25, 37, 55, 41, 61, 91}` (`K = 7, S = 11`);
2. **5 sharp semiconvergent ladder odd/odd `ℤ_{(2)}` circuits (`w26W1..w26W5`)**:
   - `r = 94, S = 149`: `1193^{94} · 2^{149} ≤ 3580^{94}`;
   - `r = 147, S = 233`: `3343^{147} · 2^{233} ≤ 10030^{147}`;
   - `r = 200, S = 317`: `6725^{200} · 2^{317} ≤ 20176^{200}`;
   - `r = 253, S = 401`: `12825^{253} · 2^{401} ≤ 38476^{253}`;
   - **`r = 306, S = 485`: `27115^{306} · 2^{485} ≤ 81346^{306}`**;
3. **`w26W6` (exact `[KU2A]` `E = 7, m = 31, g = 622, r = 5`)**: explicit positive odd/odd `ℤ_{(2)}` `31`-circuit
   with EXACT expanding mask `sigKU2AW26`, `d_j = 3` on ALL 7 expanding blocks, `K = 3110`, `S = 4976`! -/
theorem wave26_mandatory_double_falsification :
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2) ∧
     (3 * 17 - 1 = 2 * 25 ∧ 3 * 25 - 1 = 2 * 37 ∧ 3 * 37 - 1 = 2 * 55 ∧ 3 * 55 - 1 = 4 * 41 ∧
      3 * 41 - 1 = 2 * 61 ∧ 3 * 61 - 1 = 2 * 91 ∧ 3 * 91 - 1 = 16 * 17 ∧ 2 ^ 11 < 3 ^ 7)) ∧
    -- w26W1..w26W5: sharp semiconvergent ladder rungs r = 94, 147, 200, 253, 306
    (IsValidRationalMCircuitW26 w26W1_a w26W1_d w26W1_w ∧
      ∑ j : Fin 2, w26W1_a j = 94 ∧ ∑ j : Fin 2, (w26W1_a j + w26W1_d j) = 149 ∧
      3 ^ 94 < 2 ^ 149 ∧ 1193 ^ 94 * 2 ^ 149 ≤ 3580 ^ 94) ∧
    (IsValidRationalMCircuitW26 w26W2_a w26W2_d w26W2_w ∧
      ∑ j : Fin 2, w26W2_a j = 147 ∧ ∑ j : Fin 2, (w26W2_a j + w26W2_d j) = 233 ∧
      3 ^ 147 < 2 ^ 233 ∧ 3343 ^ 147 * 2 ^ 233 ≤ 10030 ^ 147) ∧
    (IsValidRationalMCircuitW26 w26W3_a w26W3_d w26W3_w ∧
      ∑ j : Fin 2, w26W3_a j = 200 ∧ ∑ j : Fin 2, (w26W3_a j + w26W3_d j) = 317 ∧
      3 ^ 200 < 2 ^ 317 ∧ 6725 ^ 200 * 2 ^ 317 ≤ 20176 ^ 200) ∧
    (IsValidRationalMCircuitW26 w26W4_a w26W4_d w26W4_w ∧
      ∑ j : Fin 3, w26W4_a j = 253 ∧ ∑ j : Fin 3, (w26W4_a j + w26W4_d j) = 401 ∧
      3 ^ 253 < 2 ^ 401 ∧ 12825 ^ 253 * 2 ^ 401 ≤ 38476 ^ 253) ∧
    (IsValidRationalMCircuitW26 w26W5_a w26W5_d w26W5_w ∧
      ∑ j : Fin 3, w26W5_a j = 306 ∧ ∑ j : Fin 3, (w26W5_a j + w26W5_d j) = 485 ∧
      3 ^ 306 < 2 ^ 485 ∧ 27115 ^ 306 * 2 ^ 485 ≤ 81346 ^ 306) ∧
    -- w26W6: exact [KU2A] E = 7, m = 31, g = 622, r = 5, d_j = 3 on E
    (IsValidRationalMCircuitW26 w26W6_a w26W6_d w26W6_w ∧
      ∑ j : Fin 31, w26W6_a j = 3110 ∧ ∑ j : Fin 31, (w26W6_a j + w26W6_d j) = 4976 ∧
      (∀ j : Fin 31, (2 ^ (w26W6_a j + w26W6_d j) < 3 ^ w26W6_a j ↔ sigKU2AW26 j = true) ∧
        (sigKU2AW26 j = true → 3 ≤ w26W6_d j))) := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w26W1_w],
      fun j => by fin_cases j <;> norm_num [w26W1_a, w26W1_d, w26W1_w]⟩,
      by decide, by decide, by decide, by decide⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w26W2_w],
      fun j => by fin_cases j <;> norm_num [w26W2_a, w26W2_d, w26W2_w]⟩,
      by decide, by decide, by decide, by decide⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w26W3_w],
      fun j => by fin_cases j <;> norm_num [w26W3_a, w26W3_d, w26W3_w]⟩,
      by decide, by decide,
      by rw [show (317 : ℕ) = 158 + 159 by rfl, pow_add]; decide,
      by rw [show (317 : ℕ) = 158 + 159 by rfl, pow_add]; decide⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w26W4_w],
      fun j => by fin_cases j <;> norm_num [w26W4_a, w26W4_d, w26W4_w]⟩,
      by decide, by decide,
      by rw [show (401 : ℕ) = 200 + 201 by rfl, pow_add]; decide,
      by rw [show (401 : ℕ) = 200 + 201 by rfl, pow_add]; decide⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w26W5_w],
      fun j => by fin_cases j <;> norm_num [w26W5_a, w26W5_d, w26W5_w]⟩,
      by decide, by decide,
      by rw [show (306 : ℕ) = 153 + 153 by rfl, show (485 : ℕ) = 242 + 243 by rfl, pow_add, pow_add]; decide,
      by rw [show (306 : ℕ) = 153 + 153 by rfl, show (485 : ℕ) = 242 + 243 by rfl, pow_add, pow_add, pow_add]; decide⟩
  · exact ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w26W6_w],
      fun j => by fin_cases j <;> norm_num [w26W6_a, w26W6_d, w26W6_w]⟩,
      by decide, by decide, fun j => by fin_cases j <;> decide⟩

/-- **CAPSTONE THEOREM 6 (`PHASE 25 PILLAR 2 WAVE 26 — r ≥ 306, 3.23 × 10^{146} BOOTSTRAP, GOOGOL TOWER, & E = 7 211.45B MASTER`)**:
Unifies the Mod-32 Sieved 5-Rung Semiconvergent Ladder up to `r ≥ 306` (`3^{306} = 9.979 × 10^{145}`, Theorem 1),
`3.23 × 10^{146}`-Block (`3.23 × 10^{46}` GOOGOL!) Zero-Exception Upgrade & ALL-`m` Self-Bootstrapped Super-Growth
with automatic `∀ δ ≤ 270` and the Universal `10 ^ (2k)` Googol-to-Googolplex-Exponent Tower (Theorems 2–3),
`[KU2A]` `E = 7` Exact-Sextic Super-Resonances (`137.788B` / `211.450B`, Theorem 4), and
6-Witness Mandatory Double Falsification (Theorem 5)! -/
theorem phase25_pillar2_wave26_r_306_googol_forty_six_and_e_seven_master :
    -- (1) Universal r >= 306 & y_min >= 27,115 across ALL nontrivial m-circuits:
    (∀ {m : ℕ} (c : W26GeneralMCircuitPos m), IsNontrivialMCircuitW26 c →
      (∀ j : Fin m, 27115 ≤ valleyW26 c j) ∧
      ∀ g : ℕ, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j → 306 ≤ (∑ j : Fin m, c.a j) / g) ∧
    -- (2) 3.23 x 10^146 Zero-Exception Upgrade & Universal 10^(2k) Googol Tower:
    ((∀ {m : ℕ}, 1 ≤ m → m ≤ mGoogolFortySixW26 → ∀ c : W26GeneralMCircuitPos m, IsNontrivialMCircuitW26 c →
        ∀ {g : ℕ}, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j →
          (g : ℝ) < (Real.log 3 / Real.log 2) * geomSumW26 (Real.log 3 / Real.log 2) m) ∧
     (∀ {m k : ℕ}, 2 ≤ k → 5 * k + 1 ≤ m → m ≤ mGoogolFortySixW26 →
        ∀ c : W26GeneralMCircuitPos m, IsNontrivialMCircuitW26 c →
        ∀ {g : ℕ}, g ∣ ∑ j : Fin m, (c.a j + c.d j) → g ∣ ∑ j : Fin m, c.a j →
          (Real.log 3 / Real.log 2) * geomSumW26 (Real.log 3 / Real.log 2) m - 1 < (g : ℝ) →
          10 ^ (2 * k) < ∑ j : Fin m, c.a j)) ∧
    -- (3) [KU2A] E = 7 (137.788B Unconditional / 211.450B at d = 3):
    ((∀ c : W26GeneralMCircuitPos 31, IsNontrivialMCircuitW26 c → HasExpandingMaskW26 sigKU2AW26 c →
        622 ∣ ∑ j : Fin 31, (c.a j + c.d j) → 622 ∣ ∑ j : Fin 31, c.a j → 221524368 ≤ (∑ j : Fin 31, c.a j) / 622) ∧
     (∀ c : W26GeneralMCircuitPos 31, IsNontrivialMCircuitW26 c → HasExpandingMaskW26 sigKU2AW26 c →
        (∀ j : Fin 31, j ∈ expandingSetW26 c → 3 ≤ c.d j) →
        622 ∣ ∑ j : Fin 31, (c.a j + c.d j) → 622 ∣ ∑ j : Fin 31, c.a j → 339951654 ≤ (∑ j : Fin 31, c.a j) / 622)) ∧
    -- (4) Mandatory Double Falsification (3x - 1 + Sharp r = 306 & Exact E = 7 Z_(2) Witnesses):
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2) ∧
      IsValidRationalMCircuitW26 w26W5_a w26W5_d w26W5_w ∧
      IsValidRationalMCircuitW26 w26W6_a w26W6_d w26W6_w) := by
  have he7 := universal_e_seven_exact_sextic_super_resonances
  have hfal := wave26_mandatory_double_falsification
  exact ⟨fun c hnt => (universal_mod32_sieve_and_five_rung_r_three_hundred_six_ladder c hnt).2.2.2.2,
    ⟨fun {_m} hm1 hmM c hnt {_g} hgS hgK =>
        universal_googol_forty_six_zero_exception_upgrade hm1 hmM c hnt hgS hgK,
     fun {_m k} hk2 hmk hmM c hnt {_g} hgS hgK htop =>
        (universal_unrestricted_all_m_self_bootstrapped_super_growth_six_to_ten_pow_146
          (by omega) hmM c hnt hgS hgK htop).2.2.2 k hk2 hmk⟩,
    ⟨he7.2.1, he7.2.2.2⟩,
    ⟨hfal.1.1, hfal.2.2.2.2.2.1.1, hfal.2.2.2.2.2.2.1⟩⟩

end MandatoryDoubleFalsificationAndCapstone

end UniversalRThreeHundredSixGoogolFortySixBootstrapAndESevenExactSexticZeroPNT
end
