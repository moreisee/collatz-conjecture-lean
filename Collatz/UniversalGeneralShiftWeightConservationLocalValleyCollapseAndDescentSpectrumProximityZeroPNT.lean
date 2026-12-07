module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Collatz.UniversalCycleNumeratorConjugacyExtremalSteinerRigidityAndTwoAdicQAdicDecodingZeroPNT
public import Collatz.UniversalGeneralShiftArgmaxArgminCycleSandwichHercherEliahouProximityAndZeroSieveSmallPeriodKillsZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal General-Shift Weight-Shift Flux Conservation, Ascent-Independent Local-Valley (`m`-Run) Collapse, Descent/Ascent-Spectrum Proximity (`B_{v₀+1} + 2 B_{≥ v₀+2}`), and Zero-Sieve All-`k` `3x + 1` Exclusions (`∀ k ≥ 1`, `∀ v : ℕ → ℕ`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`, BOTH `q x + c` & `q x - c`, ZERO Baker/PNT/`Real.log`/Sieves)

This module establishes the exact pure-`ℕ` weight-shift conservation theory for ARBITRARY `k`-step
shift sequences `v : ℕ → ℕ` across ALL odd multipliers `q ≥ 3`, ALL affine shifts `c ≥ 1`, and BOTH
signs `q x + c` and `q x - c`, slashing Stage 631's linear-in-`k` cycle-numerator ceiling `k / q`
down to **COMPLETELY `k`-INDEPENDENT** bounds governed solely by either:
  - the rotation-invariant **local-valley count `m`** (generalizing Simons–de Weger `m`-circuits from
    `{1, 2}`-blocks to ARBITRARY shift sequences `v : ℕ → ℕ`, independent of `k`, ascent count `A`,
    descent count `B`, and total shift `S`!), OR
  - the rotation-invariant **descent/ascent shift spectrum** `(B_{v₀+1} + 2 B_{≥ v₀+2})` on `q x + c`
    and `(2 ^ v₀ A_{v₀} + 2 ^ (v₀ + 1) A_{< v₀})` on `q x - c` (hitting EXACT asymptotic tightness
    `𝒩_3 < 3 ^ k` on ALL `1`-descent / `1`-circuit cycles of arbitrary length `k`!):

1. **§1. Universal General-Shift Exact Flux Conservation & Cyclic Run Symmetry (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, `∀ v : ℕ → ℕ`)**:
   - Define `stepW q v k i := 2 ^ qShiftSum v i * q ^ (k - i)` (so `q * cycNum q v k = ∑_{i < k} stepW q v k i`
     and `2 ^ v i * stepW q v k i = q * stepW q v k (i + 1)`), with ascent flux
     `ascFlux := ∑_{2 ^ v i < q} (q - 2 ^ v i) * stepW i` and descent flux
     `desFlux := ∑_{q < 2 ^ v i} (2 ^ v i - q) * stepW i`.
   - **Exact Pure-`ℕ` Flux Conservation**:
     `desFlux q v k k + q * q ^ k = ascFlux q v k k + q * 2 ^ qShiftSum v k`.
   - **Exact Rotation Invariance & Ascent/Descent Run Symmetry**:
     The cyclic local-valley count `m := cyclicValleyCount q v k` equals `cyclicDescentRunCount q v k`,
     and `m`, `B₁`, `B₂`, `A₁`, `A₂` are ALL strictly invariant under every cyclic rotation `rotSeq v k r`.
   - **Universal Flux-to-`cycNum` Coupling (`2 ^ v₀ < q < 2 ^ (v₀ + 1)`, `d₁ := q - 2 ^ v₀`, `d₂ := 2 ^ (v₀ + 1) - q`)**:
     * On `q ^ k < 2 ^ S`: `d₁ * d₂ * q * cycNum q v k ≤ 2 ^ v₀ * ascFlux + d₁ * q * (2 ^ S - q ^ k)`.
     * On `2 ^ S < q ^ k`: `d₁ * d₂ * q * cycNum q v k ≤ 2 ^ v₀ * desFlux + d₂ * q * (q ^ k - 2 ^ S)`.
   - **Exact `3x + 1` `{1, 2}`-Cycle Conservation Identity**:
     `2 * ascFlux 3 v k k + 3 * (2 ^ S - 3 ^ k) = 3 * cycNum 3 v k` AND
     `2 * desFlux 3 v k k = 3 * (cycNum 3 v k + (2 ^ S - 3 ^ k))`.

2. **§2. Universal `k`-Independent `m`-Valley Cycle Bound, Exponential Proximity, Strip Kills, & `m = 0` Collapse (`∀ q ≥ 3` Odd, `∀ c ≥ 1`, `∀ k ≥ 1`, BOTH `q x + c` & `q x - c`)**:
   - In the `argmax` rotation `v' = rotSeq v k r`, every ascent run telescopes without wrap-around on
     `q x + c` (`q < 2 ^ v' (k - 1)`), and every descent run telescopes without wrap-around on `q x - c`
     (`2 ^ v' 0 < q`), yielding:
     * **`q x + c` Master `m`-Valley Bound**:
       `∃ r < k, d₁ * d₂ * (2 ^ S - q ^ k) * x r ≤ c * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k))`
       (STRICT `<` whenever `1 ≤ m`!),
       `k`-independent proximity `d₁ * (d₂ * M - c) * (2 ^ S - q ^ k) ≤ c * 2 ^ v₀ * m * 2 ^ S`,
       depth-`d` upper-strip kill `2 ^ d * q ^ k < 2 ^ S ⇒ d₁ * (d₂ * M - c) * (2 ^ d - 1) < c * 2 ^ v₀ * m * 2 ^ d`,
       and **Universal `m = 0` All-Descent Collapse**: `(∀ i < k, q < 2 ^ v i) ⇒ ∃ r < k, d₂ * x r ≤ c`!
     * **Dual `q x - c` Master `m`-Valley Bound**:
       `∃ r < k, d₁ * d₂ * (q ^ k - 2 ^ S) * x r ≤ c * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S))`
       (STRICT `<` whenever `1 ≤ m`!),
       dual proximity `d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S) ≤ c * 2 ^ v₀ * m * q ^ k`,
       depth-`d` lower-strip kill `2 ^ d * 2 ^ S < q ^ k ⇒ d₂ * (d₁ * M - c) * (2 ^ d - 1) < c * 2 ^ v₀ * m * 2 ^ d`,
       and **Dual `m = 0` All-Ascent Collapse**: `(∀ i < k, 2 ^ v i < q) ⇒ ∃ r < k, d₁ * x r ≤ c`!

3. **§3. Universal Shifted-Conservation Descent/Ascent-Spectrum Bounds, `1`-Descent Collapse, & Total-Excess `S - k` Law**:
   - **`q x + c` Descent-Spectrum Bound (`B₁ := #{v_i = v₀ + 1}`, `B₂ := #{v_i ≥ v₀ + 2}`)**:
     `∃ r < k, 2 * (d₁ * x r + c) * (2 ^ S - q ^ k) ≤ c * (B₁ + 2 * B₂) * 2 ^ S` (STRICT `<` when `1 ≤ B₂`!).
   - **Universal `B₁ + 2 * B₂ ≤ 2` (`1`-Descent / `1`-Circuit) Collapse**:
     `∃ r < k, d₁ * x r * 2 ^ S ≤ (d₁ * x r + c) * q ^ k` (STRICT `<` when `1 ≤ B₂`!).
   - **Universal `3x + c` Total-Excess Law**: `B₁ + 2 * B₂ ≤ S - k`, hence
     `∃ r < k, 2 * (x r + c) * (2 ^ S - 3 ^ k) ≤ c * (S - k) * 2 ^ S`.
   - **Dual `q x - c` Ascent-Spectrum Bound (`A₁ := #{v_i = v₀}`, `A₂ := #{v_i < v₀}`)**:
     `∃ r < k, q * (d₂ * x r + c) * (q ^ k - 2 ^ S) ≤ c * (2 ^ v₀ * A₁ + 2 ^ (v₀ + 1) * A₂) * q ^ k`.

4. **§4. Zero-Sieve All-`k` `3x + 1` Flagship Exclusions (`∀ k ≥ 1`, ZERO Enumeration, ZERO Baker/Sieves)**:
   Composing §§2–3 with Stage 631's `7 ≤ x i` lift on EVERY nontrivial `3x + 1` cycle (`∀ i < k, 1 < x i`):
   - **Universal `m = 0` Exclusion**: `1 ≤ m` (NO nontrivial all-descent `3x + 1` cycle exists for ANY `k ≥ 1`!),
   - **Universal `k`-Independent `m`-Valley Proximity**: `3 * (2 ^ S - 3 ^ k) < m * 2 ^ S`, yielding
     **`2 * 2 ^ S < 3 * 3 ^ k`** for ALL `1`-valley cycles (`m = 1`, arbitrary `k, A, B, v_i`) and
     **`2 ^ S < 3 * 3 ^ k`** for ALL `2`-valley cycles (`m = 2`, arbitrary `k, A, B, v_i`)!
   - **Universal `k`-Independent `1`-Descent / `1`-Circuit Razor-Sharp Proximity**:
     `B₁ + 2 * B₂ ≤ 2 ⇒ 7 * 2 ^ S < 8 * 3 ^ k` for ALL `k ≥ 1`!
   - **Universal Total-Excess Bound**: `16 * (2 ^ S - 3 ^ k) ≤ (S - k) * 2 ^ S`, forcing `9 ≤ S - k`
     whenever `2 * 3 ^ k < 2 ^ S`!

5. **§5. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`)**:
   Verifies exact conservation & sharpness across `3x + 1 {1}`, `3x - 1 {1}`, `5x - 1 {1}`, `3x + 5 {5}`
   (ALL FOUR attaining literal equality!), `3x - 1 {5, 7}` (literal equality `18 = 18`!) & `{17..91}`,
   ALL THREE genuine positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`), and affine
   `3x + 5 {23, 37, 29}` & `3x + 13 {319, 485, 367, 557, 421}`!
-/

@[expose] public section

namespace UniversalGeneralShiftWeightConservationAndLocalValleyCollapse

open UniversalNineFourthsAndAllOddQEntropy
open UniversalNegativeRationalRepulsionAndDualQXTheory
open UniversalCycleNumeratorRigidityAndDecoding
open UniversalGeneralShiftArgmaxArgminCycleSandwich

/-! ## §0. Public Pure-`ℕ` Step-Weight, Flux, & Rotation-Invariant Spectrum Definitions -/

/-- Pure-`ℕ` prefix weight `W(i) = 2^{s_i} q^{k - i}` along shift sequence `v` of length `k`. -/
def stepW (q : ℕ) (v : ℕ → ℕ) (k i : ℕ) : ℕ :=
  2 ^ qShiftSum v i * q ^ (k - i)

/-- Prefix sum of ascent flux `∑_{i < n, 2^{v_i} < q} (q - 2^{v_i}) W(i)`. -/
def ascFlux (q : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ascFlux q v k n + if 2 ^ v n < q then (q - 2 ^ v n) * stepW q v k n else 0

/-- Prefix sum of descent flux `∑_{i < n, q < 2^{v_i}} (2^{v_i} - q) W(i)`. -/
def desFlux (q : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => desFlux q v k n + if q < 2 ^ v n then (2 ^ v n - q) * stepW q v k n else 0

/-- Pure-`ℕ` Boolean prefix counter `#{i < n : f i = true}`. -/
def countPrefix (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countPrefix f n + if f n then 1 else 0

/-- Rotation-invariant cyclic local-valley count `#{i < k : 2^{v_i} < q ∧ q < 2^{v_{(i+k-1)%k}}}`. -/
def cyclicValleyCount (q : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℕ :=
  countPrefix (fun i => decide (2 ^ v i < q ∧ q < 2 ^ v ((i + k - 1) % k))) k

/-- Rotation-invariant cyclic descent-run count `#{i < k : q < 2^{v_i} ∧ 2^{v_{(i+k-1)%k}} < q}`. -/
def cyclicDescentRunCount (q : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℕ :=
  countPrefix (fun i => decide (q < 2 ^ v i ∧ 2 ^ v ((i + k - 1) % k) < q)) k

/-- Exact shift-multiplicity counter `#{i < n : v i = a}`. -/
def countShiftEq (v : ℕ → ℕ) (a : ℕ) (n : ℕ) : ℕ :=
  countPrefix (fun i => decide (v i = a)) n

/-- Upper tail shift-multiplicity counter `#{i < n : a ≤ v i}`. -/
def countShiftGe (v : ℕ → ℕ) (a : ℕ) (n : ℕ) : ℕ :=
  countPrefix (fun i => decide (a ≤ v i)) n

/-- Lower tail shift-multiplicity counter `#{i < n : v i < a}`. -/
def countShiftLt (v : ℕ → ℕ) (a : ℕ) (n : ℕ) : ℕ :=
  countPrefix (fun i => decide (v i < a)) n

/-! ## §0b. Private Pure-`ℕ` Weight, Rotation, Conservation, & Telescoping Helpers -/

private def ascWeight (q : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ascWeight q v k n + if 2 ^ v n < q then stepW q v k n else 0

private def desWeight (q : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => desWeight q v k n + if q < 2 ^ v n then stepW q v k n else 0

private def desExcess (q v₀ : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => desExcess q v₀ v k n + if v₀ < v n then (2 ^ v n - 2 ^ v₀) * stepW q v k n else 0

private def deepAscDeficit (q v₀ : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => deepAscDeficit q v₀ v k n + if v n < v₀ then (2 ^ v₀ - 2 ^ v n) * stepW q v k n else 0

private def ascSurplus (q v₀ : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      ascSurplus q v₀ v k n +
        if v n ≤ v₀ then (2 ^ (v₀ + 1) - 2 ^ v n) * stepW q v k n else 0

private def deepDesExcess (q v₀ : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      deepDesExcess q v₀ v k n +
        if v₀ + 1 < v n then (2 ^ v n - 2 ^ (v₀ + 1)) * stepW q v k n else 0

private def ascentRunCount (q : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      ascentRunCount q v n + if 2 ^ v n < q ∧ (n = 0 ∨ q < 2 ^ v (n - 1)) then 1 else 0

private def descentRunCount (q : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      descentRunCount q v n + if q < 2 ^ v n ∧ (n = 0 ∨ 2 ^ v (n - 1) < q) then 1 else 0

private theorem two_pow_ne_odd_51 {q e : ℕ} (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) : 2 ^ e ≠ q := by
  cases e with
  | zero => simp; omega
  | succ e =>
    intro h
    have heven : 2 ^ (e + 1) % 2 = 0 := by rw [pow_succ]; omega
    omega

private theorem two_pow_lt_or_gt_odd_51 {q e : ℕ} (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) :
    2 ^ e < q ∨ q < 2 ^ e := by
  have hne := two_pow_ne_odd_51 (e := e) hqodd hq3
  omega

private theorem two_pow_lt_iff_le_v0 {q v₀ e : ℕ}
    (hlo : 2 ^ v₀ < q) (hhi : q < 2 ^ (v₀ + 1)) :
    (2 ^ e < q ↔ e ≤ v₀) ∧ (q < 2 ^ e ↔ v₀ + 1 ≤ e) := by
  constructor
  · constructor
    · intro hlt
      by_contra hgt
      have hge : v₀ + 1 ≤ e := by omega
      have hpow : 2 ^ (v₀ + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hge
      omega
    · intro hle
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hle) hlo
  · constructor
    · intro hgt
      by_contra hle
      have hle' : e ≤ v₀ := by omega
      have hpow : 2 ^ e ≤ 2 ^ v₀ := Nat.pow_le_pow_right (by decide) hle'
      omega
    · intro hge
      exact lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) hge)

private theorem stepW_zero_eq {q k : ℕ} {v : ℕ → ℕ} : stepW q v k 0 = q ^ k := by
  simp [stepW, qShiftSum]

private theorem stepW_self_eq {q k : ℕ} {v : ℕ → ℕ} : stepW q v k k = 2 ^ qShiftSum v k := by
  simp [stepW]

private theorem stepW_pos {q k i : ℕ} {v : ℕ → ℕ} (hq : 1 ≤ q) : 0 < stepW q v k i :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))

private theorem stepW_recurrence {q k i : ℕ} {v : ℕ → ℕ} (hi : i < k) :
    2 ^ v i * stepW q v k i = q * stepW q v k (i + 1) := by
  unfold stepW
  have hexp : k - i = (k - (i + 1)) + 1 := by omega
  rw [hexp, pow_succ, show qShiftSum v (i + 1) = qShiftSum v i + v i by rfl, pow_add]
  ring

private theorem weight_sum_eq_cycNum {q k : ℕ} {v : ℕ → ℕ} (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) :
    ∀ n, n ≤ k →
      ascWeight q v k n + desWeight q v k n = q ^ (k - n + 1) * cycNum q v n := by
  intro n
  induction n with
  | zero => intro _; simp [ascWeight, desWeight, cycNum]
  | succ n ih =>
    intro hnk
    have hprev := ih (by omega)
    have hstepW :
        (if 2 ^ v n < q then stepW q v k n else 0) +
        (if q < 2 ^ v n then stepW q v k n else 0) = stepW q v k n := by
      rcases two_pow_lt_or_gt_odd_51 (e := v n) hqodd hq3 with hlt | hgt
      · have hnot : ¬ (q < 2 ^ v n) := by omega
        simp [hlt, hnot]
      · have hnot : ¬ (2 ^ v n < q) := by omega
        simp [hgt, hnot]
    have hrec : q ^ (k - (n + 1) + 1) * cycNum q v (n + 1) =
        q ^ (k - n + 1) * cycNum q v n + stepW q v k n := by
      have hexp1 : k - (n + 1) + 1 + 1 = k - n + 1 := by omega
      have hexp2 : k - (n + 1) + 1 = k - n := by omega
      simp only [cycNum, stepW, Nat.mul_add]
      rw [← mul_assoc, ← pow_succ, hexp1, hexp2, mul_comm (q ^ (k - n)) (2 ^ qShiftSum v n)]
    simp only [ascWeight, desWeight]
    omega

private theorem flux_conservation_prefix {q k : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) :
    ∀ n, n ≤ k →
      desFlux q v k n + q * stepW q v k 0 = ascFlux q v k n + q * stepW q v k n := by
  intro n
  induction n with
  | zero => intro _; simp [ascFlux, desFlux]
  | succ n ih =>
    intro hnk
    have hprev := ih (by omega)
    have hstep := stepW_recurrence (q := q) (v := v) (k := k) (i := n) (by omega)
    simp only [ascFlux, desFlux]
    rcases two_pow_lt_or_gt_odd_51 (e := v n) hqodd hq3 with hlt | hgt
    · have hnot : ¬ (q < 2 ^ v n) := by omega
      simp only [hlt, hnot, ↓reduceIte, Nat.add_zero]
      have hsub : (q - 2 ^ v n) * stepW q v k n + 2 ^ v n * stepW q v k n =
          q * stepW q v k n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlt)]
      omega
    · have hnot : ¬ (2 ^ v n < q) := by omega
      simp only [hgt, hnot, ↓reduceIte, Nat.add_zero]
      have hsub : (2 ^ v n - q) * stepW q v k n + q * stepW q v k n =
          2 ^ v n * stepW q v k n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hgt)]
      omega

private theorem ascWeight_desWeight_le_flux {q v₀ k : ℕ} {v : ℕ → ℕ}
    (hlo : 2 ^ v₀ < q) (hhi : q < 2 ^ (v₀ + 1)) :
    ∀ n,
      (q - 2 ^ v₀) * ascWeight q v k n ≤ ascFlux q v k n ∧
      (2 ^ (v₀ + 1) - q) * desWeight q v k n ≤ desFlux q v k n := by
  intro n
  induction n with
  | zero => simp [ascWeight, desWeight, ascFlux, desFlux]
  | succ n ih =>
    obtain ⟨iha, ihd⟩ := ih
    simp only [ascWeight, desWeight, ascFlux, desFlux, Nat.mul_add]
    constructor
    · by_cases hlt : 2 ^ v n < q
      · simp only [hlt, ↓reduceIte]
        have hle : v n ≤ v₀ := (two_pow_lt_iff_le_v0 hlo hhi).1.mp hlt
        have hpow : 2 ^ v n ≤ 2 ^ v₀ := Nat.pow_le_pow_right (by decide) hle
        have hcoef : q - 2 ^ v₀ ≤ q - 2 ^ v n := by omega
        have hmul := Nat.mul_le_mul_right (stepW q v k n) hcoef
        omega
      · simp only [hlt, ↓reduceIte, mul_zero, Nat.add_zero]; exact iha
    · by_cases hgt : q < 2 ^ v n
      · simp only [hgt, ↓reduceIte]
        have hge : v₀ + 1 ≤ v n := (two_pow_lt_iff_le_v0 hlo hhi).2.mp hgt
        have hpow : 2 ^ (v₀ + 1) ≤ 2 ^ v n := Nat.pow_le_pow_right (by decide) hge
        have hcoef : 2 ^ (v₀ + 1) - q ≤ 2 ^ v n - q := by omega
        have hmul := Nat.mul_le_mul_right (stepW q v k n) hcoef
        omega
      · simp only [hgt, ↓reduceIte, mul_zero, Nat.add_zero]; exact ihd

private theorem desExcess_identity_prefix {q v₀ k : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hlo : 2 ^ v₀ < q) :
    ∀ n, n ≤ k →
      (q - 2 ^ v₀) * (ascWeight q v k n + desWeight q v k n) +
        q * stepW q v k n + deepAscDeficit q v₀ v k n =
      desExcess q v₀ v k n + q * stepW q v k 0 := by
  intro n
  induction n with
  | zero => intro _; simp [ascWeight, desWeight, deepAscDeficit, desExcess]
  | succ n ih =>
    intro hnk
    have hprev := ih (by omega)
    have hstep := stepW_recurrence (q := q) (v := v) (k := k) (i := n) (by omega)
    have hWadd :
        ascWeight q v k (n + 1) + desWeight q v k (n + 1) =
        ascWeight q v k n + desWeight q v k n + stepW q v k n := by
      simp only [ascWeight, desWeight]
      rcases two_pow_lt_or_gt_odd_51 (e := v n) hqodd hq3 with hlt | hgt
      · have hnot : ¬ (q < 2 ^ v n) := by omega
        simp only [hlt, hnot, ↓reduceIte]; omega
      · have hnot : ¬ (2 ^ v n < q) := by omega
        simp only [hgt, hnot, ↓reduceIte]; omega
    rw [hWadd, Nat.mul_add]
    simp only [deepAscDeficit, desExcess]
    have hqsplit : (q - 2 ^ v₀) * stepW q v k n + 2 ^ v₀ * stepW q v k n =
        q * stepW q v k n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlo)]
    by_cases hgt : v₀ < v n
    · have hnot : ¬ (v n < v₀) := by omega
      simp only [hgt, hnot, ↓reduceIte, Nat.add_zero]
      have hpow : 2 ^ v₀ ≤ 2 ^ v n := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
      have hsub : (2 ^ v n - 2 ^ v₀) * stepW q v k n + 2 ^ v₀ * stepW q v k n =
          2 ^ v n * stepW q v k n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
      omega
    · by_cases hlt : v n < v₀
      · simp only [hlt, hgt, ↓reduceIte, Nat.add_zero]
        have hpow : 2 ^ v n ≤ 2 ^ v₀ := Nat.pow_le_pow_right (by decide) (le_of_lt hlt)
        have hsub : (2 ^ v₀ - 2 ^ v n) * stepW q v k n + 2 ^ v n * stepW q v k n =
            2 ^ v₀ * stepW q v k n := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
        omega
      · have heq : v n = v₀ := by omega
        simp only [hlt, hgt, ↓reduceIte, Nat.add_zero]
        rw [heq] at hstep
        omega

private theorem ascSurplus_identity_prefix {q v₀ k : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hhi : q < 2 ^ (v₀ + 1)) :
    ∀ n, n ≤ k →
      (2 ^ (v₀ + 1) - q) * (ascWeight q v k n + desWeight q v k n) +
        q * stepW q v k 0 + deepDesExcess q v₀ v k n =
      ascSurplus q v₀ v k n + q * stepW q v k n := by
  intro n
  induction n with
  | zero => intro _; simp [ascWeight, desWeight, deepDesExcess, ascSurplus]
  | succ n ih =>
    intro hnk
    have hprev := ih (by omega)
    have hstep := stepW_recurrence (q := q) (v := v) (k := k) (i := n) (by omega)
    have hWadd :
        ascWeight q v k (n + 1) + desWeight q v k (n + 1) =
        ascWeight q v k n + desWeight q v k n + stepW q v k n := by
      simp only [ascWeight, desWeight]
      rcases two_pow_lt_or_gt_odd_51 (e := v n) hqodd hq3 with hlt | hgt
      · have hnot : ¬ (q < 2 ^ v n) := by omega
        simp only [hlt, hnot, ↓reduceIte]; omega
      · have hnot : ¬ (2 ^ v n < q) := by omega
        simp only [hgt, hnot, ↓reduceIte]; omega
    rw [hWadd, Nat.mul_add]
    simp only [deepDesExcess, ascSurplus]
    have hqsplit : (2 ^ (v₀ + 1) - q) * stepW q v k n + q * stepW q v k n =
        2 ^ (v₀ + 1) * stepW q v k n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hhi)]
    by_cases hle : v n ≤ v₀
    · have hnot : ¬ (v₀ + 1 < v n) := by omega
      simp only [hle, hnot, ↓reduceIte, Nat.add_zero]
      have hpow : 2 ^ v n ≤ 2 ^ (v₀ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hsub : (2 ^ (v₀ + 1) - 2 ^ v n) * stepW q v k n + 2 ^ v n * stepW q v k n =
          2 ^ (v₀ + 1) * stepW q v k n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
      omega
    · by_cases hgt : v₀ + 1 < v n
      · simp only [hgt, hle, ↓reduceIte, Nat.add_zero]
        have hpow : 2 ^ (v₀ + 1) ≤ 2 ^ v n := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
        have hsub : (2 ^ v n - 2 ^ (v₀ + 1)) * stepW q v k n + 2 ^ (v₀ + 1) * stepW q v k n =
            2 ^ v n * stepW q v k n := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
        omega
      · have heq : v n = v₀ + 1 := by omega
        simp only [hgt, hle, ↓reduceIte, Nat.add_zero]
        rw [heq] at hstep
        omega

/-! ### §0c. Rotation Invariance & Cyclic Run Symmetry Helpers -/

private theorem countPrefix_congr {f g : ℕ → Bool} :
    ∀ n, (∀ i < n, f i = g i) → countPrefix f n = countPrefix g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [countPrefix]
    rw [ih (fun i hi => hfg i (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem countPrefix_add (f : ℕ → Bool) (a : ℕ) :
    ∀ b, countPrefix f (a + b) = countPrefix f a + countPrefix (fun j => f (a + j)) b := by
  intro b
  induction b with
  | zero => simp [countPrefix]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [countPrefix, ih]; omega

private theorem rot_prev_mod_51 {k r i : ℕ} (hr : r < k) (hi : i < k) :
    (r + (i + k - 1) % k) % k = ((r + i) % k + k - 1) % k := by
  by_cases hi0 : i = 0
  · subst hi0
    have h1 : (0 + k - 1) % k = k - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (r + 0) % k = r := by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt hr
    rw [h1, h2]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [show r + (k - 1) = (r - 1) + k by omega, show r + k - 1 = (r - 1) + k by omega]
  · have h1 : (i + k - 1) % k = i - 1 := by
      rw [show i + k - 1 = (i - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    by_cases hri : r + i < k
    · have h2 : (r + i) % k = r + i := Nat.mod_eq_of_lt hri
      have h3 : (r + (i - 1)) % k = r + i - 1 := by
        rw [show r + (i - 1) = r + i - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [h2, h3, show r + i + k - 1 = (r + i - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · by_cases hrik : r + i = k
      · have h2 : (r + i) % k = 0 := by rw [hrik, Nat.mod_self]
        rw [h2, Nat.zero_add, show r + (i - 1) = k - 1 by omega]
      · have hmod1 : (r + i) % k = r + i - k := by
          conv_lhs => rw [show r + i = (r + i - k) + k by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, show r + (i - 1) = (r + i - k - 1) + k by omega,
          show r + i - k + k - 1 = (r + i - k - 1) + k by omega]

private theorem countPrefix_rot_pointwise (g : ℕ → Bool) {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
    countPrefix (fun i => g (rotSeq v k r i)) k = countPrefix (fun i => g (v i)) k := by
  have hsplit1 : countPrefix (fun i => g (rotSeq v k r i)) k =
      countPrefix (fun i => g (rotSeq v k r i)) (k - r) +
      countPrefix (fun j => g (rotSeq v k r (k - r + j))) r := by
    have h := countPrefix_add (fun i => g (rotSeq v k r i)) (k - r) r
    rwa [show k - r + r = k by omega] at h
  have hsplit2 : countPrefix (fun i => g (v i)) k =
      countPrefix (fun i => g (v i)) r +
      countPrefix (fun j => g (v (r + j))) (k - r) := by
    have h := countPrefix_add (fun i => g (v i)) r (k - r)
    rwa [show r + (k - r) = k by omega] at h
  have hpart1 : countPrefix (fun i => g (rotSeq v k r i)) (k - r) =
      countPrefix (fun j => g (v (r + j))) (k - r) := by
    apply countPrefix_congr
    intro i hi
    simp only [rotSeq]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hpart2 : countPrefix (fun j => g (rotSeq v k r (k - r + j))) r =
      countPrefix (fun i => g (v i)) r := by
    apply countPrefix_congr
    intro j hj
    simp only [rotSeq]
    rw [show r + (k - r + j) = j + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem countPrefix_rot_cyclic_pair (g : ℕ → ℕ → Bool) {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
    countPrefix (fun i => g (rotSeq v k r i) (rotSeq v k r ((i + k - 1) % k))) k =
    countPrefix (fun i => g (v i) (v ((i + k - 1) % k))) k := by
  let F : ℕ → Bool := fun j => g (v j) (v ((j + k - 1) % k))
  have hcongr :
      countPrefix (fun i => g (rotSeq v k r i) (rotSeq v k r ((i + k - 1) % k))) k =
      countPrefix (fun i => F ((r + i) % k)) k := by
    apply countPrefix_congr
    intro i hi
    simp only [F, rotSeq]
    rw [rot_prev_mod_51 hr hi]
  rw [hcongr]
  have hsplit1 : countPrefix (fun i => F ((r + i) % k)) k =
      countPrefix (fun i => F ((r + i) % k)) (k - r) +
      countPrefix (fun j => F ((r + (k - r + j)) % k)) r := by
    have h := countPrefix_add (fun i => F ((r + i) % k)) (k - r) r
    rwa [show k - r + r = k by omega] at h
  have hsplit2 : countPrefix F k =
      countPrefix F r + countPrefix (fun j => F (r + j)) (k - r) := by
    have h := countPrefix_add F r (k - r)
    rwa [show r + (k - r) = k by omega] at h
  have hpart1 : countPrefix (fun i => F ((r + i) % k)) (k - r) =
      countPrefix (fun j => F (r + j)) (k - r) := by
    apply countPrefix_congr
    intro i hi; rw [Nat.mod_eq_of_lt (by omega)]
  have hpart2 : countPrefix (fun j => F ((r + (k - r + j)) % k)) r = countPrefix F r := by
    apply countPrefix_congr
    intro j hj
    rw [show r + (k - r + j) = j + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  change countPrefix (fun i => F ((r + i) % k)) k = countPrefix F k
  omega

private theorem bool_up_down_prefix (f : ℕ → Bool) :
    ∀ n,
      countPrefix (fun i => !f i && f (i + 1)) n + (if f 0 then 1 else 0) =
      countPrefix (fun i => f i && !f (i + 1)) n + (if f n then 1 else 0) := by
  intro n
  induction n with
  | zero => simp [countPrefix]
  | succ n ih =>
    simp only [countPrefix]
    rcases Bool.eq_false_or_eq_true (f n) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (f (n + 1)) with h2 | h2 <;>
      simp [h1, h2] at ih ⊢ <;> omega

private theorem cyclicValleyCount_eq_cyclicDescentRunCount {q k : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hk : 1 ≤ k) :
    cyclicValleyCount q v k = cyclicDescentRunCount q v k := by
  let f : ℕ → Bool := fun i => decide (2 ^ v (i % k) < q)
  have hbal := bool_up_down_prefix f k
  have hfk : f k = f 0 := by simp only [f, Nat.mod_self, Nat.zero_mod] ; rfl
  rw [hfk] at hbal
  have heq_ud :
      countPrefix (fun i => !f i && f (i + 1)) k =
      countPrefix (fun i => f i && !f (i + 1)) k := by omega
  have hval :
      cyclicValleyCount q v k = countPrefix (fun i => !f i && f (i + 1)) k := by
    unfold cyclicValleyCount
    have hL :
        countPrefix (fun i => decide (2 ^ v i < q ∧ q < 2 ^ v ((i + k - 1) % k))) k =
        (if decide (2 ^ v 0 < q ∧ q < 2 ^ v ((0 + k - 1) % k)) then 1 else 0) +
        countPrefix (fun j => decide (2 ^ v (1 + j) < q ∧ q < 2 ^ v (((1 + j) + k - 1) % k)))
          (k - 1) := by
      have h := countPrefix_add
        (fun i => decide (2 ^ v i < q ∧ q < 2 ^ v ((i + k - 1) % k))) 1 (k - 1)
      rw [show 1 + (k - 1) = k by omega] at h
      simpa [countPrefix] using h
    have hR :
        countPrefix (fun i => !f i && f (i + 1)) k =
        countPrefix (fun i => !f i && f (i + 1)) (k - 1) +
        (if (!f (k - 1) && f k) then 1 else 0) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      simp only [countPrefix, show k - 1 + 1 = k by omega]
    have hmid :
        countPrefix (fun j => decide (2 ^ v (1 + j) < q ∧ q < 2 ^ v (((1 + j) + k - 1) % k)))
          (k - 1) =
        countPrefix (fun i => !f i && f (i + 1)) (k - 1) := by
      apply countPrefix_congr
      intro j hj
      have hmod1 : j % k = j := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (j + 1) % k = 1 + j := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hmod3 : ((1 + j) + k - 1) % k = j := by
        rw [show (1 + j) + k - 1 = j + k by omega, Nat.add_mod_right, hmod1]
      simp only [f, hmod1, hmod2, hmod3]
      rcases two_pow_lt_or_gt_odd_51 (e := v j) hqodd hq3 with h1 | h1 <;>
        rcases two_pow_lt_or_gt_odd_51 (e := v (1 + j)) hqodd hq3 with h2 | h2 <;>
        simp [h1, h2, Nat.not_lt_of_gt]
    have hend :
        decide (2 ^ v 0 < q ∧ q < 2 ^ v ((0 + k - 1) % k)) = (!f (k - 1) && f k) := by
      have hmod0 : (0 + k - 1) % k = k - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hmod1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
      simp only [f, hmod0, hmod1, Nat.mod_self]
      rcases two_pow_lt_or_gt_odd_51 (e := v (k - 1)) hqodd hq3 with h1 | h1 <;>
        rcases two_pow_lt_or_gt_odd_51 (e := v 0) hqodd hq3 with h2 | h2 <;>
        simp [h1, h2, Nat.not_lt_of_gt]
    rw [hL, hR, hmid, hend]; omega
  have hdes :
      cyclicDescentRunCount q v k = countPrefix (fun i => f i && !f (i + 1)) k := by
    unfold cyclicDescentRunCount
    have hL :
        countPrefix (fun i => decide (q < 2 ^ v i ∧ 2 ^ v ((i + k - 1) % k) < q)) k =
        (if decide (q < 2 ^ v 0 ∧ 2 ^ v ((0 + k - 1) % k) < q) then 1 else 0) +
        countPrefix (fun j => decide (q < 2 ^ v (1 + j) ∧ 2 ^ v (((1 + j) + k - 1) % k) < q))
          (k - 1) := by
      have h := countPrefix_add
        (fun i => decide (q < 2 ^ v i ∧ 2 ^ v ((i + k - 1) % k) < q)) 1 (k - 1)
      rw [show 1 + (k - 1) = k by omega] at h
      simpa [countPrefix] using h
    have hR :
        countPrefix (fun i => f i && !f (i + 1)) k =
        countPrefix (fun i => f i && !f (i + 1)) (k - 1) +
        (if (f (k - 1) && !f k) then 1 else 0) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      simp only [countPrefix, show k - 1 + 1 = k by omega]
    have hmid :
        countPrefix (fun j => decide (q < 2 ^ v (1 + j) ∧ 2 ^ v (((1 + j) + k - 1) % k) < q))
          (k - 1) =
        countPrefix (fun i => f i && !f (i + 1)) (k - 1) := by
      apply countPrefix_congr
      intro j hj
      have hmod1 : j % k = j := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (j + 1) % k = 1 + j := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hmod3 : ((1 + j) + k - 1) % k = j := by
        rw [show (1 + j) + k - 1 = j + k by omega, Nat.add_mod_right, hmod1]
      simp only [f, hmod1, hmod2, hmod3]
      rcases two_pow_lt_or_gt_odd_51 (e := v j) hqodd hq3 with h1 | h1 <;>
        rcases two_pow_lt_or_gt_odd_51 (e := v (1 + j)) hqodd hq3 with h2 | h2 <;>
        simp [h1, h2, Nat.not_lt_of_gt]
    have hend :
        decide (q < 2 ^ v 0 ∧ 2 ^ v ((0 + k - 1) % k) < q) = (f (k - 1) && !f k) := by
      have hmod0 : (0 + k - 1) % k = k - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hmod1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
      simp only [f, hmod0, hmod1, Nat.mod_self]
      rcases two_pow_lt_or_gt_odd_51 (e := v (k - 1)) hqodd hq3 with h1 | h1 <;>
        rcases two_pow_lt_or_gt_odd_51 (e := v 0) hqodd hq3 with h2 | h2 <;>
        simp [h1, h2, Nat.not_lt_of_gt]
    rw [hL, hR, hmid, hend]; omega
  rw [hval, hdes, heq_ud]

/-! ### §0d. Pure-`ℕ` Multi-Run Ascent/Descent Telescoping & Spectrum-Bound Helpers -/

private theorem ascFlux_telescoping_bound {q k M : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q)
    (hWle : ∀ i ≤ k, stepW q v k i ≤ M) :
    ∀ n, n ≤ k →
      ((n = 0 ∨ q < 2 ^ v (n - 1)) →
        ascFlux q v k n ≤ q * ascentRunCount q v n * M ∧
        (1 ≤ ascentRunCount q v n → ascFlux q v k n < q * ascentRunCount q v n * M)) ∧
      ((0 < n ∧ 2 ^ v (n - 1) < q) →
        ascFlux q v k n + q * stepW q v k n ≤ q * ascentRunCount q v n * M) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨fun _ => ⟨by simp [ascFlux, ascentRunCount], by simp [ascentRunCount]⟩,
      fun h => by omega⟩
  | succ n ih =>
    intro hnk
    obtain ⟨ih_out, ih_in⟩ := ih (by omega)
    have hstep := stepW_recurrence (q := q) (v := v) (k := k) (i := n) (by omega)
    have hWn : stepW q v k n ≤ M := hWle n (by omega)
    have hWn_pos : 0 < stepW q v k n := stepW_pos (by omega)
    simp only [ascFlux, ascentRunCount, Nat.add_sub_cancel]
    rcases two_pow_lt_or_gt_odd_51 (e := v n) hqodd hq3 with hlt | hgt
    · -- Step n is an ASCENT: n + 1 is inside an ascent run
      have hsub : (q - 2 ^ v n) * stepW q v k n + q * stepW q v k (n + 1) =
          q * stepW q v k n := by
        rw [← hstep, ← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlt)]
      refine ⟨fun h => by omega, fun _ => ?_⟩
      simp only [hlt, true_and, ↓reduceIte]
      by_cases hstart : n = 0 ∨ q < 2 ^ v (n - 1)
      · simp only [hstart, ↓reduceIte]
        have hprev := (ih_out hstart).1
        have hqM : q * stepW q v k n ≤ q * M := Nat.mul_le_mul_left q hWn
        have hmul : q * (ascentRunCount q v n + 1) * M =
            q * ascentRunCount q v n * M + q * M := by ring
        rw [hmul]; omega
      · have hin : 0 < n ∧ 2 ^ v (n - 1) < q := by
          have hn0 : 0 < n := by omega
          rcases two_pow_lt_or_gt_odd_51 (e := v (n - 1)) hqodd hq3 with ha | hd
          · exact ⟨hn0, ha⟩
          · exact False.elim (hstart (Or.inr hd))
        simp only [hstart, ↓reduceIte, Nat.add_zero]
        have hprev := ih_in hin
        omega
    · -- Step n is a DESCENT: n + 1 is outside any ascent run
      have hnot_lt : ¬ (2 ^ v n < q) := by omega
      refine ⟨fun _ => ?_, fun h => by omega⟩
      simp only [hnot_lt, false_and, ↓reduceIte, Nat.add_zero]
      by_cases hout : n = 0 ∨ q < 2 ^ v (n - 1)
      · exact ih_out hout
      · have hin : 0 < n ∧ 2 ^ v (n - 1) < q := by
          have hn0 : 0 < n := by omega
          rcases two_pow_lt_or_gt_odd_51 (e := v (n - 1)) hqodd hq3 with ha | hd
          · exact ⟨hn0, ha⟩
          · exact False.elim (hout (Or.inr hd))
        have hprev := ih_in hin
        have hqpos : 0 < q * stepW q v k n := Nat.mul_pos (by omega) hWn_pos
        exact ⟨by omega, fun _ => by omega⟩

private theorem desFlux_telescoping_bound {q k M : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q)
    (hWle : ∀ i ≤ k, stepW q v k i ≤ M) :
    ∀ n, n ≤ k →
      ((n = 0 ∨ 2 ^ v (n - 1) < q) →
        desFlux q v k n ≤ q * descentRunCount q v n * M ∧
        (1 ≤ descentRunCount q v n → desFlux q v k n < q * descentRunCount q v n * M)) ∧
      ((0 < n ∧ q < 2 ^ v (n - 1)) →
        desFlux q v k n + q * M < q * descentRunCount q v n * M + q * stepW q v k n) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨fun _ => ⟨by simp [desFlux, descentRunCount], by simp [descentRunCount]⟩,
      fun h => by omega⟩
  | succ n ih =>
    intro hnk
    obtain ⟨ih_out, ih_in⟩ := ih (by omega)
    have hstep := stepW_recurrence (q := q) (v := v) (k := k) (i := n) (by omega)
    have hWn : stepW q v k n ≤ M := hWle n (by omega)
    have hWn_pos : 0 < stepW q v k n := stepW_pos (by omega)
    simp only [desFlux, descentRunCount, Nat.add_sub_cancel]
    rcases two_pow_lt_or_gt_odd_51 (e := v n) hqodd hq3 with hlt | hgt
    · -- Step n is an ASCENT: n + 1 is outside any descent run
      have hnot_gt : ¬ (q < 2 ^ v n) := by omega
      refine ⟨fun _ => ?_, fun h => by omega⟩
      simp only [hnot_gt, false_and, ↓reduceIte, Nat.add_zero]
      by_cases hout : n = 0 ∨ 2 ^ v (n - 1) < q
      · exact ih_out hout
      · have hin : 0 < n ∧ q < 2 ^ v (n - 1) := by
          have hn0 : 0 < n := by omega
          rcases two_pow_lt_or_gt_odd_51 (e := v (n - 1)) hqodd hq3 with ha | hd
          · exact False.elim (hout (Or.inr ha))
          · exact ⟨hn0, hd⟩
        have hprev := ih_in hin
        have hqle : q * stepW q v k n ≤ q * M := Nat.mul_le_mul_left q hWn
        exact ⟨by omega, fun _ => by omega⟩
    · -- Step n is a DESCENT: n + 1 is inside a descent run
      have hsub : (2 ^ v n - q) * stepW q v k n + q * stepW q v k n =
          q * stepW q v k (n + 1) := by
        rw [← hstep, ← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hgt)]
      refine ⟨fun h => by omega, fun _ => ?_⟩
      simp only [hgt, true_and, ↓reduceIte]
      by_cases hstart : n = 0 ∨ 2 ^ v (n - 1) < q
      · simp only [hstart, ↓reduceIte]
        have hprev := (ih_out hstart).1
        have hqpos : 0 < q * stepW q v k n := Nat.mul_pos (by omega) hWn_pos
        have hmul : q * (descentRunCount q v n + 1) * M =
            q * descentRunCount q v n * M + q * M := by ring
        rw [hmul]; omega
      · have hin : 0 < n ∧ q < 2 ^ v (n - 1) := by
          have hn0 : 0 < n := by omega
          rcases two_pow_lt_or_gt_odd_51 (e := v (n - 1)) hqodd hq3 with ha | hd
          · exact False.elim (hstart (Or.inr ha))
          · exact ⟨hn0, hd⟩
        simp only [hstart, ↓reduceIte, Nat.add_zero]
        have hprev := ih_in hin
        omega

private theorem ascentRunCount_eq_cyclicValleyCount_of_last_des {q k : ℕ} {v : ℕ → ℕ}
    (hk : 1 ≤ k) (hlast : q < 2 ^ v (k - 1)) :
    ascentRunCount q v k = cyclicValleyCount q v k := by
  unfold cyclicValleyCount
  suffices h : ∀ n, n ≤ k →
      ascentRunCount q v n =
      countPrefix (fun i => decide (2 ^ v i < q ∧ q < 2 ^ v ((i + k - 1) % k))) n by
    exact h k le_rfl
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hnk
    simp only [ascentRunCount, countPrefix]
    rw [ih (by omega)]
    by_cases hn0 : n = 0
    · subst hn0
      simp [hlast]
    · have hmod : (n + k - 1) % k = n - 1 := by
        rw [show n + k - 1 = (n - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp [hn0, hmod]

private theorem descentRunCount_eq_cyclicDescentRunCount_of_first_asc {q k : ℕ} {v : ℕ → ℕ}
    (hk : 1 ≤ k) (hfirst : 2 ^ v 0 < q) :
    descentRunCount q v k = cyclicDescentRunCount q v k := by
  unfold cyclicDescentRunCount
  suffices h : ∀ n, n ≤ k →
      descentRunCount q v n =
      countPrefix (fun i => decide (q < 2 ^ v i ∧ 2 ^ v ((i + k - 1) % k) < q)) n by
    exact h k le_rfl
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hnk
    simp only [descentRunCount, countPrefix]
    rw [ih (by omega)]
    by_cases hn0 : n = 0
    · subst hn0
      have hnot : ¬ (q < 2 ^ v 0) := by omega
      simp [hnot]
    · have hmod : (n + k - 1) % k = n - 1 := by
        rw [show n + k - 1 = (n - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp [hn0, hmod]

private theorem desExcess_le_spectrum {q v₀ k M : ℕ} {v : ℕ → ℕ}
    (hq : 1 ≤ q) (hWle : ∀ i ≤ k, stepW q v k i ≤ M) :
    ∀ n, n ≤ k →
      2 * desExcess q v₀ v k n ≤
        q * (countShiftEq v (v₀ + 1) n + 2 * countShiftGe v (v₀ + 2) n) * M ∧
      (1 ≤ countShiftGe v (v₀ + 2) n →
        2 * desExcess q v₀ v k n <
          q * (countShiftEq v (v₀ + 1) n + 2 * countShiftGe v (v₀ + 2) n) * M) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [desExcess, countShiftEq, countShiftGe, countPrefix]
  | succ n ih =>
    intro hnk
    obtain ⟨ihle, ihlt⟩ := ih (by omega)
    simp only [countShiftEq, countShiftGe] at ihle ihlt
    have hstep := stepW_recurrence (q := q) (v := v) (k := k) (i := n) (by omega)
    have hW1 : stepW q v k (n + 1) ≤ M := hWle (n + 1) hnk
    have hWn_pos : 0 < stepW q v k n := stepW_pos hq
    simp only [desExcess, countShiftEq, countShiftGe, countPrefix]
    by_cases hgt : v₀ < v n
    · simp only [hgt, ↓reduceIte]
      by_cases heq : v n = v₀ + 1
      · have hnotge : ¬ (v₀ + 2 ≤ v n) := by omega
        simp only [show decide (v n = v₀ + 1) = true from decide_eq_true heq,
          show decide (v₀ + 2 ≤ v n) = false from decide_eq_false hnotge,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hterm : 2 * ((2 ^ (v₀ + 1) - 2 ^ v₀) * stepW q v k n) =
            q * stepW q v k (n + 1) := by
          have h2 : 2 * (2 ^ (v₀ + 1) - 2 ^ v₀) = 2 ^ (v₀ + 1) := by
            rw [pow_succ]; omega
          calc 2 * ((2 ^ (v₀ + 1) - 2 ^ v₀) * stepW q v k n)
              = (2 * (2 ^ (v₀ + 1) - 2 ^ v₀)) * stepW q v k n := by ring
            _ = 2 ^ (v₀ + 1) * stepW q v k n := by rw [h2]
            _ = q * stepW q v k (n + 1) := by rw [← heq]; exact hstep
        have hqle : q * stepW q v k (n + 1) ≤ q * M := Nat.mul_le_mul_left q hW1
        have hmul :
            q * (countPrefix (fun i => decide (v i = v₀ + 1)) n + 1 +
              2 * countPrefix (fun i => decide (v₀ + 2 ≤ v i)) n) * M =
            q * (countPrefix (fun i => decide (v i = v₀ + 1)) n +
              2 * countPrefix (fun i => decide (v₀ + 2 ≤ v i)) n) * M + q * M := by ring
        rw [heq, Nat.mul_add, hmul]
        exact ⟨by omega, fun hpos => by have := ihlt hpos; omega⟩
      · have hge2 : v₀ + 2 ≤ v n := by omega
        have hneq : v n ≠ v₀ + 1 := heq
        simp only [show decide (v n = v₀ + 1) = false from decide_eq_false hneq,
          show decide (v₀ + 2 ≤ v n) = true from decide_eq_true hge2,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hpow : 2 ^ v₀ < 2 ^ v n := Nat.pow_lt_pow_right (by decide) hgt
        have hterm_lt : 2 * ((2 ^ v n - 2 ^ v₀) * stepW q v k n) <
            2 * (q * stepW q v k (n + 1)) := by
          have h1 : (2 ^ v n - 2 ^ v₀) * stepW q v k n < 2 ^ v n * stepW q v k n := by
            have h2v0 : 0 < 2 ^ v₀ := Nat.pow_pos (by decide)
            exact Nat.mul_lt_mul_of_pos_right (by omega) hWn_pos
          omega
        have hqle : 2 * (q * stepW q v k (n + 1)) ≤ 2 * (q * M) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left q hW1)
        have hmul :
            q * (countPrefix (fun i => decide (v i = v₀ + 1)) n +
              2 * (countPrefix (fun i => decide (v₀ + 2 ≤ v i)) n + 1)) * M =
            q * (countPrefix (fun i => decide (v i = v₀ + 1)) n +
              2 * countPrefix (fun i => decide (v₀ + 2 ≤ v i)) n) * M + 2 * (q * M) := by ring
        rw [Nat.mul_add, hmul]
        exact ⟨by omega, fun _ => by omega⟩
    · have hneq : v n ≠ v₀ + 1 := by omega
      have hnotge : ¬ (v₀ + 2 ≤ v n) := by omega
      simp only [hgt,
        show decide (v n = v₀ + 1) = false from decide_eq_false hneq,
        show decide (v₀ + 2 ≤ v n) = false from decide_eq_false hnotge,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ⟨ihle, ihlt⟩

private theorem ascSurplus_le_spectrum {q v₀ k M : ℕ} {v : ℕ → ℕ}
    (hWle : ∀ i ≤ k, stepW q v k i ≤ M) :
    ∀ n, n ≤ k →
      ascSurplus q v₀ v k n ≤
        (2 ^ v₀ * countShiftEq v v₀ n + 2 ^ (v₀ + 1) * countShiftLt v v₀ n) * M := by
  intro n
  induction n with
  | zero => intro _; simp [ascSurplus, countShiftEq, countShiftLt, countPrefix]
  | succ n ih =>
    intro hnk
    have hprev := ih (by omega)
    simp only [countShiftEq, countShiftLt] at hprev
    have hWn : stepW q v k n ≤ M := hWle n (by omega)
    simp only [ascSurplus, countShiftEq, countShiftLt, countPrefix]
    by_cases hle : v n ≤ v₀
    · simp only [hle, ↓reduceIte]
      by_cases heq : v n = v₀
      · have hnotlt : ¬ (v n < v₀) := by omega
        simp only [show decide (v n = v₀) = true from decide_eq_true heq,
          show decide (v n < v₀) = false from decide_eq_false hnotlt,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have h2 : 2 ^ (v₀ + 1) - 2 ^ v₀ = 2 ^ v₀ := by rw [pow_succ]; omega
        rw [heq, h2]
        have hterm : 2 ^ v₀ * stepW q v k n ≤ 2 ^ v₀ * M := Nat.mul_le_mul_left _ hWn
        have hmul :
            (2 ^ v₀ * (countPrefix (fun i => decide (v i = v₀)) n + 1) +
              2 ^ (v₀ + 1) * countPrefix (fun i => decide (v i < v₀)) n) * M =
            (2 ^ v₀ * countPrefix (fun i => decide (v i = v₀)) n +
              2 ^ (v₀ + 1) * countPrefix (fun i => decide (v i < v₀)) n) * M + 2 ^ v₀ * M := by
          ring
        rw [hmul]; omega
      · have hlt : v n < v₀ := by omega
        simp only [show decide (v n = v₀) = false from decide_eq_false heq,
          show decide (v n < v₀) = true from decide_eq_true hlt,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hterm : (2 ^ (v₀ + 1) - 2 ^ v n) * stepW q v k n ≤ 2 ^ (v₀ + 1) * M :=
          Nat.mul_le_mul (Nat.sub_le _ _) hWn
        have hmul :
            (2 ^ v₀ * countPrefix (fun i => decide (v i = v₀)) n +
              2 ^ (v₀ + 1) * (countPrefix (fun i => decide (v i < v₀)) n + 1)) * M =
            (2 ^ v₀ * countPrefix (fun i => decide (v i = v₀)) n +
              2 ^ (v₀ + 1) * countPrefix (fun i => decide (v i < v₀)) n) * M +
              2 ^ (v₀ + 1) * M := by ring
        rw [hmul]; omega
    · have hneq : v n ≠ v₀ := by omega
      have hnotlt : ¬ (v n < v₀) := by omega
      simp only [hle,
        show decide (v n = v₀) = false from decide_eq_false hneq,
        show decide (v n < v₀) = false from decide_eq_false hnotlt,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact hprev

private theorem spectrum_le_shift_excess_q3 {v : ℕ → ℕ} :
    ∀ n, (∀ i < n, 1 ≤ v i) →
      countShiftEq v 2 n + 2 * countShiftGe v 3 n + n ≤ qShiftSum v n := by
  intro n
  induction n with
  | zero => intro _; simp [countShiftEq, countShiftGe, countPrefix, qShiftSum]
  | succ n ih =>
    intro hge1
    have hprev := ih (fun i hi => hge1 i (by omega))
    simp only [countShiftEq, countShiftGe] at hprev
    have hvn := hge1 n (Nat.lt_succ_self n)
    simp only [countShiftEq, countShiftGe, countPrefix, qShiftSum]
    by_cases h2 : v n = 2
    · simp only [show decide (v n = 2) = true from decide_eq_true h2,
        show decide (3 ≤ v n) = false from decide_eq_false (by omega),
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · by_cases h3 : 3 ≤ v n
      · simp only [show decide (v n = 2) = false from decide_eq_false h2,
          show decide (3 ≤ v n) = true from decide_eq_true h3,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · simp only [show decide (v n = 2) = false from decide_eq_false h2,
          show decide (3 ≤ v n) = false from decide_eq_false h3,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega

/-! ### §0e. Compact `argmax` Rotation Weight Helpers -/

private theorem qShiftSum_rot_before_51 {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
    ∀ n, n ≤ k - r → qShiftSum (rotSeq v k r) n + qShiftSum v r = qShiftSum v (r + n) := by
  intro n
  induction n with
  | zero => intro _; simp [qShiftSum]
  | succ n ih =>
    intro hle
    have h1 := ih (by omega)
    have hmod : (r + n) % k = r + n := Nat.mod_eq_of_lt (by omega)
    rw [show r + (n + 1) = (r + n) + 1 by omega]
    simp only [qShiftSum, rotSeq, hmod]; omega

private theorem qShiftSum_rot_after_51 {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
    ∀ t, t ≤ r →
      qShiftSum (rotSeq v k r) (k - r + t) + qShiftSum v r = qShiftSum v k + qShiftSum v t := by
  intro t
  induction t with
  | zero =>
    intro _
    have h := qShiftSum_rot_before_51 (v := v) hr (k - r) le_rfl
    rw [show r + (k - r) = k by omega] at h
    simpa [qShiftSum] using h
  | succ t ih =>
    intro hle
    have h1 := ih (by omega)
    have hmod : (r + (k - r + t)) % k = t := by
      rw [show r + (k - r + t) = t + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [show k - r + (t + 1) = (k - r + t) + 1 by omega]
    simp only [qShiftSum, rotSeq, hmod]; omega

private theorem qShiftSum_rot_full_51 {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
    qShiftSum (rotSeq v k r) k = qShiftSum v k := by
  have h := qShiftSum_rot_after_51 (v := v) hr r le_rfl
  rw [show k - r + r = k by omega] at h
  omega

private theorem exists_argmax_lt_51 (W : ℕ → ℕ) :
    ∀ k, 1 ≤ k → ∃ r < k, ∀ i < k, W i ≤ W r := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, by decide, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0; exact le_rfl
    · obtain ⟨r, hr, hmax⟩ := ih (by omega)
      by_cases hle : W k ≤ W r
      · refine ⟨r, by omega, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; exact hle
        · exact hmax i (by omega)
      · refine ⟨k, Nat.lt_succ_self k, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; exact le_rfl
        · have := hmax i (by omega); omega

private theorem rot_stepW_mul_51 {q k r i : ℕ} {v : ℕ → ℕ} (hr : r < k) (hi : i < k) :
    (i < k - r → stepW q (rotSeq v k r) k i * stepW q v k r = stepW q v k (r + i) * q ^ k) ∧
    (k - r ≤ i →
      stepW q (rotSeq v k r) k i * stepW q v k r = stepW q v k (i - (k - r)) * 2 ^ qShiftSum v k) := by
  constructor
  · intro hir
    have hs := qShiftSum_rot_before_51 (v := v) hr i (le_of_lt hir)
    unfold stepW
    have hqe : (k - i) + (k - r) = (k - (r + i)) + k := by omega
    calc (2 ^ qShiftSum (rotSeq v k r) i * q ^ (k - i)) *
          (2 ^ qShiftSum v r * q ^ (k - r))
        = (2 ^ qShiftSum (rotSeq v k r) i * 2 ^ qShiftSum v r) *
          (q ^ (k - i) * q ^ (k - r)) := by ring
      _ = 2 ^ qShiftSum v (r + i) * (q ^ (k - (r + i)) * q ^ k) := by
          rw [← pow_add, ← pow_add, hs, hqe, pow_add q]
      _ = 2 ^ qShiftSum v (r + i) * q ^ (k - (r + i)) * q ^ k := by ring
  · intro hir
    set t := i - (k - r)
    have hit : i = k - r + t := by omega
    have htr : t < r := by omega
    have hs := qShiftSum_rot_after_51 (v := v) hr t (le_of_lt htr)
    rw [← hit] at hs
    unfold stepW
    have hqe : (k - i) + (k - r) = k - t := by omega
    calc (2 ^ qShiftSum (rotSeq v k r) i * q ^ (k - i)) *
          (2 ^ qShiftSum v r * q ^ (k - r))
        = (2 ^ qShiftSum (rotSeq v k r) i * 2 ^ qShiftSum v r) *
          (q ^ (k - i) * q ^ (k - r)) := by ring
      _ = (2 ^ qShiftSum v k * 2 ^ qShiftSum v t) * q ^ (k - t) := by
          rw [← pow_add, ← pow_add, hs, hqe, pow_add 2]
      _ = 2 ^ qShiftSum v t * q ^ (k - t) * 2 ^ qShiftSum v k := by ring

private theorem exists_argmax_rot_plus_51 {q k : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hltD : q ^ k < 2 ^ qShiftSum v k) :
    ∃ r < k,
      (∀ i ≤ k, stepW q (rotSeq v k r) k i ≤ 2 ^ qShiftSum v k) ∧
      q < 2 ^ rotSeq v k r (k - 1) := by
  obtain ⟨r, hr, hmax⟩ := exists_argmax_lt_51 (stepW q v k) k hk
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = qShiftSum v k := qShiftSum_rot_full_51 hr
  have hWpos : 0 < stepW q v k r := stepW_pos (by omega)
  have hWle : ∀ i ≤ k, stepW q v' k i ≤ 2 ^ qShiftSum v k := by
    intro i hik
    by_cases hik_eq : i = k
    · subst hik_eq; rw [stepW_self_eq, hS']
    · have hi : i < k := by omega
      obtain ⟨h1, h2⟩ := rot_stepW_mul_51 (q := q) (v := v) hr hi
      by_cases hir : i < k - r
      · have hle := Nat.mul_le_mul (hmax (r + i) (by omega)) (le_of_lt hltD)
        have hle' : stepW q v' k i * stepW q v k r ≤ 2 ^ qShiftSum v k * stepW q v k r := by
          rw [h1 hir, mul_comm (2 ^ qShiftSum v k)]; exact hle
        exact Nat.le_of_mul_le_mul_right hle' hWpos
      · have hle := Nat.mul_le_mul_right (2 ^ qShiftSum v k) (hmax (i - (k - r)) (by omega))
        have hle' : stepW q v' k i * stepW q v k r ≤ 2 ^ qShiftSum v k * stepW q v k r := by
          rw [h2 (by omega), mul_comm (2 ^ qShiftSum v k)]; exact hle
        exact Nat.le_of_mul_le_mul_right hle' hWpos
  have hlast_des : q < 2 ^ v' (k - 1) := by
    have hstep := stepW_recurrence (q := q) (v := v') (k := k) (i := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, stepW_self_eq, hS'] at hstep
    have hle := hWle (k - 1) (by omega)
    have hpos : 0 < stepW q v' k (k - 1) := stepW_pos (by omega)
    rcases two_pow_lt_or_gt_odd_51 (e := v' (k - 1)) hqodd hq3 with hlt | hgt
    · exfalso
      have h1 : 2 ^ v' (k - 1) * stepW q v' k (k - 1) < q * stepW q v' k (k - 1) :=
        Nat.mul_lt_mul_of_pos_right hlt hpos
      have h2 : q * stepW q v' k (k - 1) ≤ q * 2 ^ qShiftSum v k :=
        Nat.mul_le_mul_left q hle
      omega
    · exact hgt
  exact ⟨r, hr, hWle, hlast_des⟩

private theorem exists_argmax_rot_minus_51 {q k : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hltD : 2 ^ qShiftSum v k < q ^ k) :
    ∃ r < k,
      (∀ i ≤ k, stepW q (rotSeq v k r) k i ≤ q ^ k) ∧
      2 ^ rotSeq v k r 0 < q := by
  obtain ⟨r, hr, hmax⟩ := exists_argmax_lt_51 (stepW q v k) k hk
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = qShiftSum v k := qShiftSum_rot_full_51 hr
  have hWpos : 0 < stepW q v k r := stepW_pos (by omega)
  have hWle : ∀ i ≤ k, stepW q v' k i ≤ q ^ k := by
    intro i hik
    by_cases hik_eq : i = k
    · subst hik_eq; rw [stepW_self_eq, hS']; exact le_of_lt hltD
    · have hi : i < k := by omega
      obtain ⟨h1, h2⟩ := rot_stepW_mul_51 (q := q) (v := v) hr hi
      by_cases hir : i < k - r
      · have hle := Nat.mul_le_mul_right (q ^ k) (hmax (r + i) (by omega))
        have hle' : stepW q v' k i * stepW q v k r ≤ q ^ k * stepW q v k r := by
          rw [h1 hir, mul_comm (q ^ k)]; exact hle
        exact Nat.le_of_mul_le_mul_right hle' hWpos
      · have hle := Nat.mul_le_mul (hmax (i - (k - r)) (by omega)) (le_of_lt hltD)
        have hle' : stepW q v' k i * stepW q v k r ≤ q ^ k * stepW q v k r := by
          rw [h2 (by omega), mul_comm (q ^ k)]; exact hle
        exact Nat.le_of_mul_le_mul_right hle' hWpos
  have hfirst_asc : 2 ^ v' 0 < q := by
    have hstep := stepW_recurrence (q := q) (v := v') (k := k) (i := 0) hk
    rw [stepW_zero_eq, Nat.zero_add] at hstep
    have hle := hWle 1 hk
    have hqk_pos : 0 < q ^ k := Nat.pow_pos (by omega)
    rcases two_pow_lt_or_gt_odd_51 (e := v' 0) hqodd hq3 with hlt | hgt
    · exact hlt
    · exfalso
      have h1 : q * q ^ k < 2 ^ v' 0 * q ^ k := Nat.mul_lt_mul_of_pos_right hgt hqk_pos
      have h2 : q * stepW q v' k 1 ≤ q * q ^ k := Nat.mul_le_mul_left q hle
      omega
  exact ⟨r, hr, hWle, hfirst_asc⟩

/-! ## §1. Universal General-Shift Exact Flux Conservation & Cyclic Run Symmetry -/

/-- **Theorem 1 (Universal General-Shift Exact Flux Conservation, Rotation Invariance, Cyclic Run
Symmetry, Universal Flux-to-`cycNum` Coupling, & Exact `3x + 1` `{1, 2}` Conservation)**:
For ALL odd `q ≥ 3`, ALL `k ≥ 1`, ALL shift sequences `v : ℕ → ℕ`, ALL rotations `r < k`, and
ALL `v₀` bracketing `2 ^ v₀ < q < 2 ^ (v₀ + 1)` (`d₁ := q - 2 ^ v₀`, `d₂ := 2 ^ (v₀ + 1) - q`):
1. **Exact Flux Conservation**: `desFlux q v k k + q * q ^ k = ascFlux q v k k + q * 2 ^ S`.
2. **Rotation Invariance & Ascent/Descent Symmetry**: `cyclicValleyCount`, `cyclicDescentRunCount`,
   `countShiftEq`, `countShiftGe`, `countShiftLt` are ALL strictly invariant under `rotSeq v k r`,
   and `cyclicValleyCount q v k = cyclicDescentRunCount q v k`.
3. **Universal Flux-to-`cycNum` Coupling**:
   - `q ^ k < 2 ^ S → d₁ * d₂ * q * cycNum q v k ≤ 2 ^ v₀ * ascFlux q v k k + d₁ * q * (2 ^ S - q ^ k)`,
   - `2 ^ S < q ^ k → d₁ * d₂ * q * cycNum q v k ≤ 2 ^ v₀ * desFlux q v k k + d₂ * q * (q ^ k - 2 ^ S)`.
4. **Exact `3x + 1` `{1, 2}`-Cycle Identity**: when `q = 3`, `∀ i < k, v i = 1 ∨ v i = 2`, and `3 ^ k < 2 ^ S`,
   `2 * ascFlux 3 v k k + 3 * (2 ^ S - 3 ^ k) = 3 * cycNum 3 v k` AND
   `2 * desFlux 3 v k k = 3 * (cycNum 3 v k + (2 ^ S - 3 ^ k))`. -/
theorem universal_general_shift_exact_flux_conservation_and_cyclic_run_symmetry
    {q v₀ k r a : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hr : r < k)
    (hlo : 2 ^ v₀ < q) (hhi : q < 2 ^ (v₀ + 1)) :
    let S := qShiftSum v k
    let d₁ := q - 2 ^ v₀
    let d₂ := 2 ^ (v₀ + 1) - q
    (desFlux q v k k + q * q ^ k = ascFlux q v k k + q * 2 ^ S) ∧
    (cyclicValleyCount q (rotSeq v k r) k = cyclicValleyCount q v k ∧
      cyclicDescentRunCount q (rotSeq v k r) k = cyclicDescentRunCount q v k ∧
      cyclicValleyCount q v k = cyclicDescentRunCount q v k ∧
      countShiftEq (rotSeq v k r) a k = countShiftEq v a k ∧
      countShiftGe (rotSeq v k r) a k = countShiftGe v a k ∧
      countShiftLt (rotSeq v k r) a k = countShiftLt v a k) ∧
    (q ^ k < 2 ^ S →
      d₁ * d₂ * q * cycNum q v k ≤ 2 ^ v₀ * ascFlux q v k k + d₁ * q * (2 ^ S - q ^ k)) ∧
    (2 ^ S < q ^ k →
      d₁ * d₂ * q * cycNum q v k ≤ 2 ^ v₀ * desFlux q v k k + d₂ * q * (q ^ k - 2 ^ S)) ∧
    (q = 3 → (∀ i < k, v i = 1 ∨ v i = 2) → 3 ^ k < 2 ^ S →
      2 * ascFlux 3 v k k + 3 * (2 ^ S - 3 ^ k) = 3 * cycNum 3 v k ∧
      2 * desFlux 3 v k k = 3 * (cycNum 3 v k + (2 ^ S - 3 ^ k))) := by
  intro S d₁ d₂
  have hcons : desFlux q v k k + q * q ^ k = ascFlux q v k k + q * 2 ^ S := by
    have h := flux_conservation_prefix (q := q) (v := v) (k := k) hqodd hq3 k le_rfl
    rwa [stepW_zero_eq, stepW_self_eq] at h
  have hWsum : ascWeight q v k k + desWeight q v k k = q * cycNum q v k := by
    have h := weight_sum_eq_cycNum (q := q) (v := v) (k := k) hqodd hq3 k le_rfl
    simpa [Nat.sub_self, pow_one] using h
  obtain ⟨hWa, hWd⟩ := ascWeight_desWeight_le_flux (q := q) (v₀ := v₀) (v := v) (k := k) hlo hhi k
  have hdsum : d₁ + d₂ = 2 ^ v₀ := by
    have h2 : 2 ^ (v₀ + 1) = 2 * 2 ^ v₀ := by rw [pow_succ]; ring
    omega
  have hcore : d₁ * d₂ * q * cycNum q v k ≤ d₂ * ascFlux q v k k + d₁ * desFlux q v k k := by
    have h1 : d₂ * (d₁ * ascWeight q v k k) ≤ d₂ * ascFlux q v k k := Nat.mul_le_mul_left d₂ hWa
    have h2 : d₁ * (d₂ * desWeight q v k k) ≤ d₁ * desFlux q v k k := Nat.mul_le_mul_left d₁ hWd
    have hlhs : d₁ * d₂ * q * cycNum q v k =
        d₂ * (d₁ * ascWeight q v k k) + d₁ * (d₂ * desWeight q v k k) := by
      calc d₁ * d₂ * q * cycNum q v k
          = d₁ * d₂ * (q * cycNum q v k) := by ring
        _ = d₁ * d₂ * (ascWeight q v k k + desWeight q v k k) := by rw [← hWsum]
        _ = d₂ * (d₁ * ascWeight q v k k) + d₁ * (d₂ * desWeight q v k k) := by ring
    omega
  refine ⟨hcons, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, cyclicValleyCount_eq_cyclicDescentRunCount hqodd hq3 hk, ?_, ?_, ?_⟩
    · exact countPrefix_rot_cyclic_pair (fun x y => decide (2 ^ x < q ∧ q < 2 ^ y)) hr
    · exact countPrefix_rot_cyclic_pair (fun x y => decide (q < 2 ^ x ∧ 2 ^ y < q)) hr
    · exact countPrefix_rot_pointwise (fun x => decide (x = a)) hr
    · exact countPrefix_rot_pointwise (fun x => decide (a ≤ x)) hr
    · exact countPrefix_rot_pointwise (fun x => decide (x < a)) hr
  · intro hlt
    have hdes : desFlux q v k k = ascFlux q v k k + q * (2 ^ S - q ^ k) := by
      have hmul : q * 2 ^ S = q * q ^ k + q * (2 ^ S - q ^ k) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hlt)]
      omega
    rw [hdes] at hcore
    calc d₁ * d₂ * q * cycNum q v k
        ≤ d₂ * ascFlux q v k k + d₁ * (ascFlux q v k k + q * (2 ^ S - q ^ k)) := hcore
      _ = (d₁ + d₂) * ascFlux q v k k + d₁ * q * (2 ^ S - q ^ k) := by ring
      _ = 2 ^ v₀ * ascFlux q v k k + d₁ * q * (2 ^ S - q ^ k) := by rw [hdsum]
  · intro hlt
    have hasc : ascFlux q v k k = desFlux q v k k + q * (q ^ k - 2 ^ S) := by
      have hmul : q * q ^ k = q * 2 ^ S + q * (q ^ k - 2 ^ S) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hlt)]
      omega
    rw [hasc] at hcore
    calc d₁ * d₂ * q * cycNum q v k
        ≤ d₂ * (desFlux q v k k + q * (q ^ k - 2 ^ S)) + d₁ * desFlux q v k k := hcore
      _ = (d₁ + d₂) * desFlux q v k k + d₂ * q * (q ^ k - 2 ^ S) := by ring
      _ = 2 ^ v₀ * desFlux q v k k + d₂ * q * (q ^ k - 2 ^ S) := by rw [hdsum]
  · intro hqeq hv12 hlt
    subst hqeq
    have heqW : ∀ n, n ≤ k → ascFlux 3 v k n = ascWeight 3 v k n ∧
        desFlux 3 v k n = desWeight 3 v k n := by
      intro n
      induction n with
      | zero => intro _; simp [ascFlux, ascWeight, desFlux, desWeight]
      | succ n ih =>
        intro hnk
        obtain ⟨iha, ihd⟩ := ih (by omega)
        simp only [ascFlux, ascWeight, desFlux, desWeight]
        rcases hv12 n (by omega) with h1 | h2
        · simp [h1, iha, ihd]
        · simp [h2, iha, ihd]
    obtain ⟨hfa, hfd⟩ := heqW k le_rfl
    have hdes : desFlux 3 v k k = ascFlux 3 v k k + 3 * (2 ^ S - 3 ^ k) := by
      have hmul : 3 * 2 ^ S = 3 * 3 ^ k + 3 * (2 ^ S - 3 ^ k) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hlt)]
      omega
    rw [← hfa, ← hfd] at hWsum
    omega

/-! ## §2. Universal `k`-Independent `m`-Valley Cycle Bound, Proximity, Strip Kills, & `m = 0` Collapse -/

private theorem m_valley_plus_branch {q v₀ c k : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hlo : 2 ^ v₀ < q) (hhi : q < 2 ^ (v₀ + 1))
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    let m := cyclicValleyCount q v k
    let d₁ := q - 2 ^ v₀
    let d₂ := 2 ^ (v₀ + 1) - q
    q ^ k < 2 ^ S ∧
    (∃ r < k,
      d₁ * d₂ * (2 ^ S - q ^ k) * x r ≤ c * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)) ∧
      (1 ≤ m →
        d₁ * d₂ * (2 ^ S - q ^ k) * x r < c * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)))) ∧
    (∀ M, (∀ i < k, M ≤ x i) →
      d₁ * (d₂ * M - c) * (2 ^ S - q ^ k) ≤ c * 2 ^ v₀ * m * 2 ^ S ∧
      (1 ≤ m → d₁ * (d₂ * M - c) * (2 ^ S - q ^ k) < c * 2 ^ v₀ * m * 2 ^ S) ∧
      (∀ d, 1 ≤ d → 2 ^ d * q ^ k < 2 ^ S → c < d₂ * M →
        d₁ * (d₂ * M - c) * (2 ^ d - 1) < c * 2 ^ v₀ * m * 2 ^ d)) ∧
    ((∀ i < k, q < 2 ^ v i) →
      m = 0 ∧ (∃ r < k, d₂ * x r ≤ c) ∧ (∀ M, (∀ i < k, M ≤ x i) → d₂ * M ≤ c)) := by
  intro S m d₁ d₂
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc
  have hltD : q ^ k < 2 ^ S := hfund0.1
  obtain ⟨r, hr, hWle, hlast_des⟩ := exists_argmax_rot_plus_51 hqodd hq3 hk hltD
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = S := qShiftSum_rot_full_51 hr
  have hfund' : (2 ^ S - q ^ k) * x r = c * cycNum q v' k := hfund0.2 r hr
  have hthm1 := universal_general_shift_exact_flux_conservation_and_cyclic_run_symmetry
    (v := v') (r := 0) (a := 0) hqodd hq3 hk (by omega) hlo hhi
  have hcouple := hthm1.2.2.1 (by rwa [hS'])
  rw [hS'] at hcouple
  have htel := (ascFlux_telescoping_bound (q := q) (v := v') (k := k) (M := 2 ^ S)
    hqodd hq3 hWle k le_rfl).1 (Or.inr hlast_des)
  have hrun_eq : ascentRunCount q v' k = m := by
    rw [ascentRunCount_eq_cyclicValleyCount_of_last_des hk hlast_des]
    exact countPrefix_rot_cyclic_pair (fun a b => decide (2 ^ a < q ∧ q < 2 ^ b)) hr
  rw [hrun_eq] at htel
  have hN_le : d₁ * d₂ * cycNum q v' k ≤ 2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k) := by
    have h1 : 2 ^ v₀ * ascFlux q v' k k ≤ 2 ^ v₀ * (q * m * 2 ^ S) :=
      Nat.mul_le_mul_left _ htel.1
    have hqle : q * (d₁ * d₂ * cycNum q v' k) ≤
        q * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)) := by
      calc q * (d₁ * d₂ * cycNum q v' k)
          = d₁ * d₂ * q * cycNum q v' k := by ring
        _ ≤ 2 ^ v₀ * ascFlux q v' k k + d₁ * q * (2 ^ S - q ^ k) := hcouple
        _ ≤ 2 ^ v₀ * (q * m * 2 ^ S) + d₁ * q * (2 ^ S - q ^ k) := by omega
        _ = q * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)) := by ring
    exact Nat.le_of_mul_le_mul_left hqle (by omega)
  have hN_lt : 1 ≤ m → d₁ * d₂ * cycNum q v' k < 2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k) := by
    intro hm1
    have h1 : 2 ^ v₀ * ascFlux q v' k k < 2 ^ v₀ * (q * m * 2 ^ S) :=
      Nat.mul_lt_mul_of_pos_left (htel.2 hm1) (Nat.pow_pos (by decide))
    have hqlt : q * (d₁ * d₂ * cycNum q v' k) <
        q * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)) := by
      calc q * (d₁ * d₂ * cycNum q v' k)
          = d₁ * d₂ * q * cycNum q v' k := by ring
        _ ≤ 2 ^ v₀ * ascFlux q v' k k + d₁ * q * (2 ^ S - q ^ k) := hcouple
        _ < 2 ^ v₀ * (q * m * 2 ^ S) + d₁ * q * (2 ^ S - q ^ k) := by omega
        _ = q * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hqlt
  have hxr_le :
      d₁ * d₂ * (2 ^ S - q ^ k) * x r ≤ c * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)) := by
    calc d₁ * d₂ * (2 ^ S - q ^ k) * x r
        = d₁ * d₂ * ((2 ^ S - q ^ k) * x r) := by ring
      _ = d₁ * d₂ * (c * cycNum q v' k) := by rw [hfund']
      _ = c * (d₁ * d₂ * cycNum q v' k) := by ring
      _ ≤ c * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)) := Nat.mul_le_mul_left c hN_le
  have hxr_lt : 1 ≤ m →
      d₁ * d₂ * (2 ^ S - q ^ k) * x r < c * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)) := by
    intro hm1
    calc d₁ * d₂ * (2 ^ S - q ^ k) * x r
        = c * (d₁ * d₂ * cycNum q v' k) := by
            calc d₁ * d₂ * (2 ^ S - q ^ k) * x r
                = d₁ * d₂ * ((2 ^ S - q ^ k) * x r) := by ring
              _ = d₁ * d₂ * (c * cycNum q v' k) := by rw [hfund']
              _ = c * (d₁ * d₂ * cycNum q v' k) := by ring
      _ < c * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)) :=
          Nat.mul_lt_mul_of_pos_left (hN_lt hm1) (by omega)
  refine ⟨hltD, ⟨r, hr, hxr_le, hxr_lt⟩, ?_, ?_⟩
  · intro M hM
    have hMr : M ≤ x r := hM r hr
    have hM_le : d₁ * d₂ * (2 ^ S - q ^ k) * M ≤ c * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)) :=
      le_trans (Nat.mul_le_mul_left _ hMr) hxr_le
    have hprox_le : d₁ * (d₂ * M - c) * (2 ^ S - q ^ k) ≤ c * 2 ^ v₀ * m * 2 ^ S := by
      by_cases hcm : d₂ * M ≤ c
      · rw [Nat.sub_eq_zero_of_le hcm]; simp
      · have hsplit : d₁ * (d₂ * M - c) * (2 ^ S - q ^ k) + c * d₁ * (2 ^ S - q ^ k) =
            d₁ * d₂ * (2 ^ S - q ^ k) * M := by
          calc d₁ * (d₂ * M - c) * (2 ^ S - q ^ k) + c * d₁ * (2 ^ S - q ^ k)
              = d₁ * ((d₂ * M - c) + c) * (2 ^ S - q ^ k) := by ring
            _ = d₁ * (d₂ * M) * (2 ^ S - q ^ k) := by rw [Nat.sub_add_cancel (by omega)]
            _ = d₁ * d₂ * (2 ^ S - q ^ k) * M := by ring
        have hrhs : c * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)) =
            c * 2 ^ v₀ * m * 2 ^ S + c * d₁ * (2 ^ S - q ^ k) := by ring
        omega
    have hprox_lt : 1 ≤ m → d₁ * (d₂ * M - c) * (2 ^ S - q ^ k) < c * 2 ^ v₀ * m * 2 ^ S := by
      intro hm1
      have hM_lt :
          d₁ * d₂ * (2 ^ S - q ^ k) * M < c * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hMr) (hxr_lt hm1)
      by_cases hcm : d₂ * M ≤ c
      · rw [Nat.sub_eq_zero_of_le hcm]
        simp only [mul_zero, zero_mul]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by decide))) (by omega))
          (Nat.pow_pos (by decide))
      · have hsplit : d₁ * (d₂ * M - c) * (2 ^ S - q ^ k) + c * d₁ * (2 ^ S - q ^ k) =
            d₁ * d₂ * (2 ^ S - q ^ k) * M := by
          calc d₁ * (d₂ * M - c) * (2 ^ S - q ^ k) + c * d₁ * (2 ^ S - q ^ k)
              = d₁ * ((d₂ * M - c) + c) * (2 ^ S - q ^ k) := by ring
            _ = d₁ * (d₂ * M) * (2 ^ S - q ^ k) := by rw [Nat.sub_add_cancel (by omega)]
            _ = d₁ * d₂ * (2 ^ S - q ^ k) * M := by ring
        have hrhs : c * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)) =
            c * 2 ^ v₀ * m * 2 ^ S + c * d₁ * (2 ^ S - q ^ k) := by ring
        omega
    refine ⟨hprox_le, hprox_lt, ?_⟩
    intro d hd hstrip hcdM
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hDmul : (2 ^ d - 1) * 2 ^ S < 2 ^ d * (2 ^ S - q ^ k) := by
      have h1 : (2 ^ d - 1) * 2 ^ S + 2 ^ S = 2 ^ d * 2 ^ S := by
        calc (2 ^ d - 1) * 2 ^ S + 2 ^ S
            = ((2 ^ d - 1) + 1) * 2 ^ S := by ring
          _ = 2 ^ d * 2 ^ S := by rw [Nat.sub_add_cancel h2d]
      have h2 : 2 ^ d * (2 ^ S - q ^ k) + 2 ^ d * q ^ k = 2 ^ d * 2 ^ S := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
      omega
    have hpos_coef : 0 < d₁ * (d₂ * M - c) := Nat.mul_pos (by omega) (by omega)
    have h1 : d₁ * (d₂ * M - c) * (2 ^ d - 1) * 2 ^ S <
        2 ^ d * (d₁ * (d₂ * M - c) * (2 ^ S - q ^ k)) := by
      calc d₁ * (d₂ * M - c) * (2 ^ d - 1) * 2 ^ S
          = d₁ * (d₂ * M - c) * ((2 ^ d - 1) * 2 ^ S) := by ring
        _ < d₁ * (d₂ * M - c) * (2 ^ d * (2 ^ S - q ^ k)) :=
            Nat.mul_lt_mul_of_pos_left hDmul hpos_coef
        _ = 2 ^ d * (d₁ * (d₂ * M - c) * (2 ^ S - q ^ k)) := by ring
    have h2 : 2 ^ d * (d₁ * (d₂ * M - c) * (2 ^ S - q ^ k)) ≤
        c * 2 ^ v₀ * m * 2 ^ d * 2 ^ S := by
      calc 2 ^ d * (d₁ * (d₂ * M - c) * (2 ^ S - q ^ k))
          ≤ 2 ^ d * (c * 2 ^ v₀ * m * 2 ^ S) := Nat.mul_le_mul_left _ hprox_le
        _ = c * 2 ^ v₀ * m * 2 ^ d * 2 ^ S := by ring
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
  · intro hall_des
    have hm0 : m = 0 := by
      unfold m cyclicValleyCount
      suffices h : ∀ n, n ≤ k →
          countPrefix (fun i => decide (2 ^ v i < q ∧ q < 2 ^ v ((i + k - 1) % k))) n = 0 by
        exact h k le_rfl
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hnk
        simp only [countPrefix, ih (by omega)]
        have hgt := hall_des n (by omega)
        have hnot : ¬ (2 ^ v n < q) := by omega
        simp [hnot]
    rw [hm0] at hxr_le
    simp only [mul_zero, zero_mul, Nat.zero_add] at hxr_le
    have hmul_le : (d₁ * (2 ^ S - q ^ k)) * (d₂ * x r) ≤ (d₁ * (2 ^ S - q ^ k)) * c := by
      calc (d₁ * (2 ^ S - q ^ k)) * (d₂ * x r)
          = d₁ * d₂ * (2 ^ S - q ^ k) * x r := by ring
        _ ≤ c * (d₁ * (2 ^ S - q ^ k)) := hxr_le
        _ = (d₁ * (2 ^ S - q ^ k)) * c := by ring
    have hxr_c : d₂ * x r ≤ c :=
      Nat.le_of_mul_le_mul_left hmul_le (Nat.mul_pos (by omega) (by omega))
    refine ⟨hm0, ⟨r, hr, hxr_c⟩, fun M hM => ?_⟩
    exact le_trans (Nat.mul_le_mul_left d₂ (hM r hr)) hxr_c

private theorem m_valley_minus_branch {q v₀ c k : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hlo : 2 ^ v₀ < q) (hhi : q < 2 ^ (v₀ + 1))
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hch : CycleMinusChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    let m := cyclicValleyCount q v k
    let d₁ := q - 2 ^ v₀
    let d₂ := 2 ^ (v₀ + 1) - q
    2 ^ S < q ^ k ∧
    (∃ r < k,
      d₁ * d₂ * (q ^ k - 2 ^ S) * x r ≤ c * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)) ∧
      (1 ≤ m →
        d₁ * d₂ * (q ^ k - 2 ^ S) * x r < c * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)))) ∧
    (∀ M, (∀ i < k, M ≤ x i) →
      d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S) ≤ c * 2 ^ v₀ * m * q ^ k ∧
      (1 ≤ m → d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S) < c * 2 ^ v₀ * m * q ^ k) ∧
      (∀ d, 1 ≤ d → 2 ^ d * 2 ^ S < q ^ k → c < d₁ * M →
        d₂ * (d₁ * M - c) * (2 ^ d - 1) < c * 2 ^ v₀ * m * 2 ^ d)) ∧
    ((∀ i < k, 2 ^ v i < q) →
      m = 0 ∧ (∃ r < k, d₁ * x r ≤ c) ∧ (∀ M, (∀ i < k, M ≤ x i) → d₁ * M ≤ c)) := by
  intro S m d₁ d₂
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.2 hc hk hch hcyc
  have hltD : 2 ^ S < q ^ k := hfund0.1
  obtain ⟨r, hr, hWle, hfirst_asc⟩ := exists_argmax_rot_minus_51 hqodd hq3 hk hltD
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = S := qShiftSum_rot_full_51 hr
  have hfund' : (q ^ k - 2 ^ S) * x r = c * cycNum q v' k := hfund0.2 r hr
  have hthm1 := universal_general_shift_exact_flux_conservation_and_cyclic_run_symmetry
    (v := v') (r := 0) (a := 0) hqodd hq3 hk (by omega) hlo hhi
  have hcouple := hthm1.2.2.2.1 (by rwa [hS'])
  rw [hS'] at hcouple
  have htel_pair := desFlux_telescoping_bound (q := q) (v := v') (k := k) (M := q ^ k)
    hqodd hq3 hWle k le_rfl
  have hrun_eq : descentRunCount q v' k = m := by
    rw [descentRunCount_eq_cyclicDescentRunCount_of_first_asc hk hfirst_asc]
    rw [← cyclicValleyCount_eq_cyclicDescentRunCount hqodd hq3 hk]
    exact countPrefix_rot_cyclic_pair (fun a b => decide (2 ^ a < q ∧ q < 2 ^ b)) hr
  have hdes_le : desFlux q v' k k ≤ q * m * q ^ k ∧ (1 ≤ m → desFlux q v' k k < q * m * q ^ k) := by
    rcases two_pow_lt_or_gt_odd_51 (e := v' (k - 1)) hqodd hq3 with hlt | hgt
    · have h := htel_pair.1 (Or.inr hlt)
      rwa [hrun_eq] at h
    · have h := htel_pair.2 ⟨by omega, hgt⟩
      rw [hrun_eq] at h
      have hWk : stepW q v' k k ≤ q ^ k := hWle k le_rfl
      have hqWk : q * stepW q v' k k ≤ q * q ^ k := Nat.mul_le_mul_left q hWk
      exact ⟨by omega, fun _ => by omega⟩
  have hN_le : d₁ * d₂ * cycNum q v' k ≤ 2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S) := by
    have h1 : 2 ^ v₀ * desFlux q v' k k ≤ 2 ^ v₀ * (q * m * q ^ k) :=
      Nat.mul_le_mul_left _ hdes_le.1
    have hqle : q * (d₁ * d₂ * cycNum q v' k) ≤
        q * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)) := by
      calc q * (d₁ * d₂ * cycNum q v' k)
          = d₁ * d₂ * q * cycNum q v' k := by ring
        _ ≤ 2 ^ v₀ * desFlux q v' k k + d₂ * q * (q ^ k - 2 ^ S) := hcouple
        _ ≤ 2 ^ v₀ * (q * m * q ^ k) + d₂ * q * (q ^ k - 2 ^ S) := by omega
        _ = q * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)) := by ring
    exact Nat.le_of_mul_le_mul_left hqle (by omega)
  have hN_lt : 1 ≤ m → d₁ * d₂ * cycNum q v' k < 2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S) := by
    intro hm1
    have h1 : 2 ^ v₀ * desFlux q v' k k < 2 ^ v₀ * (q * m * q ^ k) :=
      Nat.mul_lt_mul_of_pos_left (hdes_le.2 hm1) (Nat.pow_pos (by decide))
    have hqlt : q * (d₁ * d₂ * cycNum q v' k) <
        q * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)) := by
      calc q * (d₁ * d₂ * cycNum q v' k)
          = d₁ * d₂ * q * cycNum q v' k := by ring
        _ ≤ 2 ^ v₀ * desFlux q v' k k + d₂ * q * (q ^ k - 2 ^ S) := hcouple
        _ < 2 ^ v₀ * (q * m * q ^ k) + d₂ * q * (q ^ k - 2 ^ S) := by omega
        _ = q * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hqlt
  have hxr_le :
      d₁ * d₂ * (q ^ k - 2 ^ S) * x r ≤ c * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)) := by
    calc d₁ * d₂ * (q ^ k - 2 ^ S) * x r
        = d₁ * d₂ * ((q ^ k - 2 ^ S) * x r) := by ring
      _ = d₁ * d₂ * (c * cycNum q v' k) := by rw [hfund']
      _ = c * (d₁ * d₂ * cycNum q v' k) := by ring
      _ ≤ c * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)) := Nat.mul_le_mul_left c hN_le
  have hxr_lt : 1 ≤ m →
      d₁ * d₂ * (q ^ k - 2 ^ S) * x r < c * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)) := by
    intro hm1
    calc d₁ * d₂ * (q ^ k - 2 ^ S) * x r
        = c * (d₁ * d₂ * cycNum q v' k) := by
            calc d₁ * d₂ * (q ^ k - 2 ^ S) * x r
                = d₁ * d₂ * ((q ^ k - 2 ^ S) * x r) := by ring
              _ = d₁ * d₂ * (c * cycNum q v' k) := by rw [hfund']
              _ = c * (d₁ * d₂ * cycNum q v' k) := by ring
      _ < c * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)) :=
          Nat.mul_lt_mul_of_pos_left (hN_lt hm1) (by omega)
  refine ⟨hltD, ⟨r, hr, hxr_le, hxr_lt⟩, ?_, ?_⟩
  · intro M hM
    have hMr : M ≤ x r := hM r hr
    have hM_le : d₁ * d₂ * (q ^ k - 2 ^ S) * M ≤ c * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)) :=
      le_trans (Nat.mul_le_mul_left _ hMr) hxr_le
    have hprox_le : d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S) ≤ c * 2 ^ v₀ * m * q ^ k := by
      by_cases hcm : d₁ * M ≤ c
      · rw [Nat.sub_eq_zero_of_le hcm]; simp
      · have hsplit : d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S) + c * d₂ * (q ^ k - 2 ^ S) =
            d₁ * d₂ * (q ^ k - 2 ^ S) * M := by
          calc d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S) + c * d₂ * (q ^ k - 2 ^ S)
              = d₂ * ((d₁ * M - c) + c) * (q ^ k - 2 ^ S) := by ring
            _ = d₂ * (d₁ * M) * (q ^ k - 2 ^ S) := by rw [Nat.sub_add_cancel (by omega)]
            _ = d₁ * d₂ * (q ^ k - 2 ^ S) * M := by ring
        have hrhs : c * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)) =
            c * 2 ^ v₀ * m * q ^ k + c * d₂ * (q ^ k - 2 ^ S) := by ring
        omega
    have hprox_lt : 1 ≤ m → d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S) < c * 2 ^ v₀ * m * q ^ k := by
      intro hm1
      have hM_lt :
          d₁ * d₂ * (q ^ k - 2 ^ S) * M < c * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hMr) (hxr_lt hm1)
      by_cases hcm : d₁ * M ≤ c
      · rw [Nat.sub_eq_zero_of_le hcm]
        simp only [mul_zero, zero_mul]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by decide))) (by omega))
          (Nat.pow_pos (by omega))
      · have hsplit : d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S) + c * d₂ * (q ^ k - 2 ^ S) =
            d₁ * d₂ * (q ^ k - 2 ^ S) * M := by
          calc d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S) + c * d₂ * (q ^ k - 2 ^ S)
              = d₂ * ((d₁ * M - c) + c) * (q ^ k - 2 ^ S) := by ring
            _ = d₂ * (d₁ * M) * (q ^ k - 2 ^ S) := by rw [Nat.sub_add_cancel (by omega)]
            _ = d₁ * d₂ * (q ^ k - 2 ^ S) * M := by ring
        have hrhs : c * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)) =
            c * 2 ^ v₀ * m * q ^ k + c * d₂ * (q ^ k - 2 ^ S) := by ring
        omega
    refine ⟨hprox_le, hprox_lt, ?_⟩
    intro d hd hstrip hcdM
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hDmul : (2 ^ d - 1) * q ^ k < 2 ^ d * (q ^ k - 2 ^ S) := by
      have h1 : (2 ^ d - 1) * q ^ k + q ^ k = 2 ^ d * q ^ k := by
        calc (2 ^ d - 1) * q ^ k + q ^ k
            = ((2 ^ d - 1) + 1) * q ^ k := by ring
          _ = 2 ^ d * q ^ k := by rw [Nat.sub_add_cancel h2d]
      have h2 : 2 ^ d * (q ^ k - 2 ^ S) + 2 ^ d * 2 ^ S = 2 ^ d * q ^ k := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
      omega
    have hpos_coef : 0 < d₂ * (d₁ * M - c) := Nat.mul_pos (by omega) (by omega)
    have h1 : d₂ * (d₁ * M - c) * (2 ^ d - 1) * q ^ k <
        2 ^ d * (d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S)) := by
      calc d₂ * (d₁ * M - c) * (2 ^ d - 1) * q ^ k
          = d₂ * (d₁ * M - c) * ((2 ^ d - 1) * q ^ k) := by ring
        _ < d₂ * (d₁ * M - c) * (2 ^ d * (q ^ k - 2 ^ S)) :=
            Nat.mul_lt_mul_of_pos_left hDmul hpos_coef
        _ = 2 ^ d * (d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S)) := by ring
    have h2 : 2 ^ d * (d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S)) ≤
        c * 2 ^ v₀ * m * 2 ^ d * q ^ k := by
      calc 2 ^ d * (d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S))
          ≤ 2 ^ d * (c * 2 ^ v₀ * m * q ^ k) := Nat.mul_le_mul_left _ hprox_le
        _ = c * 2 ^ v₀ * m * 2 ^ d * q ^ k := by ring
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
  · intro hall_asc
    have hm0 : m = 0 := by
      unfold m cyclicValleyCount
      suffices h : ∀ n, n ≤ k →
          countPrefix (fun i => decide (2 ^ v i < q ∧ q < 2 ^ v ((i + k - 1) % k))) n = 0 by
        exact h k le_rfl
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hnk
        simp only [countPrefix, ih (by omega)]
        have hlt := hall_asc ((n + k - 1) % k) (Nat.mod_lt _ (by omega))
        have hnot : ¬ (q < 2 ^ v ((n + k - 1) % k)) := by omega
        simp [hnot]
    rw [hm0] at hxr_le
    simp only [mul_zero, zero_mul, Nat.zero_add] at hxr_le
    have hmul_le : (d₂ * (q ^ k - 2 ^ S)) * (d₁ * x r) ≤ (d₂ * (q ^ k - 2 ^ S)) * c := by
      calc (d₂ * (q ^ k - 2 ^ S)) * (d₁ * x r)
          = d₁ * d₂ * (q ^ k - 2 ^ S) * x r := by ring
        _ ≤ c * (d₂ * (q ^ k - 2 ^ S)) := hxr_le
        _ = (d₂ * (q ^ k - 2 ^ S)) * c := by ring
    have hxr_c : d₁ * x r ≤ c :=
      Nat.le_of_mul_le_mul_left hmul_le (Nat.mul_pos (by omega) (by omega))
    refine ⟨hm0, ⟨r, hr, hxr_c⟩, fun M hM => ?_⟩
    exact le_trans (Nat.mul_le_mul_left d₁ (hM r hr)) hxr_c

/-- **Theorem 2 (Universal `k`-Independent `m`-Valley Cycle Bound, Exponential Proximity, Depth-`d`
Strip Kills, & `m = 0` Collapse across ALL `q x ± c`)**:
For ALL odd `q ≥ 3` (`2 ^ v₀ < q < 2 ^ (v₀ + 1)`, `d₁ := q - 2 ^ v₀`, `d₂ := 2 ^ (v₀ + 1) - q`),
ALL `c ≥ 1`, ALL `k ≥ 1`, and ALL shift sequences `v : ℕ → ℕ` (with `m := cyclicValleyCount q v k`,
`S := qShiftSum v k`):
- **(a) `q x + c`**: `∃ r < k`,
  `d₁ * d₂ * (2 ^ S - q ^ k) * x r ≤ c * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k))` (strict for `1 ≤ m`),
  pure-`ℕ` `k`-independent proximity `d₁ * (d₂ * M - c) * (2 ^ S - q ^ k) ≤ c * 2 ^ v₀ * m * 2 ^ S`,
  depth-`d` upper-strip kill, and universal `m = 0` all-descent collapse `d₂ * M ≤ c`!
- **(b) `q x - c`**: Dual `m`-valley cycle bound, dual `k`-independent proximity, depth-`d` lower-strip
  kill, and dual `m = 0` all-ascent collapse `d₁ * M ≤ c`! -/
theorem universal_m_valley_ascent_independent_cycle_bound_proximity_and_zero_valley_collapse
    {q v₀ c k : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hlo : 2 ^ v₀ < q) (hhi : q < 2 ^ (v₀ + 1))
    (hc : 1 ≤ c) (hk : 1 ≤ k) :
    let S := qShiftSum v k
    let m := cyclicValleyCount q v k
    let d₁ := q - 2 ^ v₀
    let d₂ := 2 ^ (v₀ + 1) - q
    (CyclePlusChain q c x v k → x k = x 0 →
      q ^ k < 2 ^ S ∧
      (∃ r < k,
        d₁ * d₂ * (2 ^ S - q ^ k) * x r ≤ c * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)) ∧
        (1 ≤ m →
          d₁ * d₂ * (2 ^ S - q ^ k) * x r < c * (2 ^ v₀ * m * 2 ^ S + d₁ * (2 ^ S - q ^ k)))) ∧
      (∀ M, (∀ i < k, M ≤ x i) →
        d₁ * (d₂ * M - c) * (2 ^ S - q ^ k) ≤ c * 2 ^ v₀ * m * 2 ^ S ∧
        (1 ≤ m → d₁ * (d₂ * M - c) * (2 ^ S - q ^ k) < c * 2 ^ v₀ * m * 2 ^ S) ∧
        (∀ d, 1 ≤ d → 2 ^ d * q ^ k < 2 ^ S → c < d₂ * M →
          d₁ * (d₂ * M - c) * (2 ^ d - 1) < c * 2 ^ v₀ * m * 2 ^ d)) ∧
      ((∀ i < k, q < 2 ^ v i) →
        m = 0 ∧ (∃ r < k, d₂ * x r ≤ c) ∧ (∀ M, (∀ i < k, M ≤ x i) → d₂ * M ≤ c))) ∧
    (CycleMinusChain q c x v k → x k = x 0 →
      2 ^ S < q ^ k ∧
      (∃ r < k,
        d₁ * d₂ * (q ^ k - 2 ^ S) * x r ≤ c * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)) ∧
        (1 ≤ m →
          d₁ * d₂ * (q ^ k - 2 ^ S) * x r < c * (2 ^ v₀ * m * q ^ k + d₂ * (q ^ k - 2 ^ S)))) ∧
      (∀ M, (∀ i < k, M ≤ x i) →
        d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S) ≤ c * 2 ^ v₀ * m * q ^ k ∧
        (1 ≤ m → d₂ * (d₁ * M - c) * (q ^ k - 2 ^ S) < c * 2 ^ v₀ * m * q ^ k) ∧
        (∀ d, 1 ≤ d → 2 ^ d * 2 ^ S < q ^ k → c < d₁ * M →
          d₂ * (d₁ * M - c) * (2 ^ d - 1) < c * 2 ^ v₀ * m * 2 ^ d)) ∧
      ((∀ i < k, 2 ^ v i < q) →
        m = 0 ∧ (∃ r < k, d₁ * x r ≤ c) ∧ (∀ M, (∀ i < k, M ≤ x i) → d₁ * M ≤ c))) :=
  ⟨fun hch hcyc => m_valley_plus_branch hqodd hq3 hlo hhi hc hk hch hcyc,
   fun hch hcyc => m_valley_minus_branch hqodd hq3 hlo hhi hc hk hch hcyc⟩

/-! ## §3. Universal Descent/Ascent-Spectrum Bounds, `1`-Descent Collapse, & Excess `S - k` Law -/

private theorem descent_spectrum_plus_branch {q v₀ c k : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hlo : 2 ^ v₀ < q)
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    let d₁ := q - 2 ^ v₀
    let B₁ := countShiftEq v (v₀ + 1) k
    let B₂ := countShiftGe v (v₀ + 2) k
    (∃ r < k,
      2 * (d₁ * x r + c) * (2 ^ S - q ^ k) ≤ c * (B₁ + 2 * B₂) * 2 ^ S ∧
      (1 ≤ B₂ → 2 * (d₁ * x r + c) * (2 ^ S - q ^ k) < c * (B₁ + 2 * B₂) * 2 ^ S) ∧
      (B₁ + 2 * B₂ ≤ 2 →
        d₁ * x r * 2 ^ S ≤ (d₁ * x r + c) * q ^ k ∧
        (1 ≤ B₂ → d₁ * x r * 2 ^ S < (d₁ * x r + c) * q ^ k))) ∧
    (q = 3 → v₀ = 1 → (∀ i < k, 1 ≤ v i) →
      B₁ + 2 * B₂ + k ≤ S ∧
      ∃ r < k, 2 * (x r + c) * (2 ^ S - 3 ^ k) ≤ c * (S - k) * 2 ^ S) := by
  intro S d₁ B₁ B₂
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc
  have hltD : q ^ k < 2 ^ S := hfund0.1
  obtain ⟨r, hr, hWle, _⟩ := exists_argmax_rot_plus_51 hqodd hq3 hk hltD
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = S := qShiftSum_rot_full_51 hr
  have hfund' : (2 ^ S - q ^ k) * x r = c * cycNum q v' k := hfund0.2 r hr
  have hWsum' : ascWeight q v' k k + desWeight q v' k k = q * cycNum q v' k := by
    have h := weight_sum_eq_cycNum (q := q) (v := v') (k := k) hqodd hq3 k le_rfl
    simpa [Nat.sub_self, pow_one] using h
  have hid := desExcess_identity_prefix (q := q) (v₀ := v₀) (v := v') (k := k) hqodd hq3 hlo k le_rfl
  rw [hWsum', stepW_zero_eq, stepW_self_eq, hS'] at hid
  have hB1 : countShiftEq v' (v₀ + 1) k = B₁ :=
    countPrefix_rot_pointwise (fun a => decide (a = v₀ + 1)) hr
  have hB2 : countShiftGe v' (v₀ + 2) k = B₂ :=
    countPrefix_rot_pointwise (fun a => decide (v₀ + 2 ≤ a)) hr
  obtain ⟨hspec_le, hspec_lt⟩ := desExcess_le_spectrum (q := q) (v₀ := v₀) (v := v') (k := k)
    (M := 2 ^ S) (by omega) hWle k le_rfl
  rw [hB1, hB2] at hspec_le hspec_lt
  have hcore_le : 2 * (d₁ * cycNum q v' k + (2 ^ S - q ^ k)) ≤ (B₁ + 2 * B₂) * 2 ^ S := by
    have hqeq : q * (2 * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) ≤
        q * ((B₁ + 2 * B₂) * 2 ^ S) := by
      have hmul : q * 2 ^ S = q * q ^ k + q * (2 ^ S - q ^ k) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hltD)]
      have hlhs : q * (2 * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) =
          2 * (d₁ * (q * cycNum q v' k) + q * (2 ^ S - q ^ k)) := by ring
      have hrhs : q * ((B₁ + 2 * B₂) * 2 ^ S) = q * (B₁ + 2 * B₂) * 2 ^ S := by ring
      rw [hlhs, hrhs]
      dsimp only [d₁]
      omega
    exact Nat.le_of_mul_le_mul_left hqeq (by omega)
  have hcore_lt : 1 ≤ B₂ → 2 * (d₁ * cycNum q v' k + (2 ^ S - q ^ k)) < (B₁ + 2 * B₂) * 2 ^ S := by
    intro hB2pos
    have hspec' := hspec_lt hB2pos
    have hqlt : q * (2 * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) <
        q * ((B₁ + 2 * B₂) * 2 ^ S) := by
      have hmul : q * 2 ^ S = q * q ^ k + q * (2 ^ S - q ^ k) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hltD)]
      have hlhs : q * (2 * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) =
          2 * (d₁ * (q * cycNum q v' k) + q * (2 ^ S - q ^ k)) := by ring
      have hrhs : q * ((B₁ + 2 * B₂) * 2 ^ S) = q * (B₁ + 2 * B₂) * 2 ^ S := by ring
      rw [hlhs, hrhs]
      dsimp only [d₁]
      omega
    exact Nat.lt_of_mul_lt_mul_left hqlt
  have hmain_le : 2 * (d₁ * x r + c) * (2 ^ S - q ^ k) ≤ c * (B₁ + 2 * B₂) * 2 ^ S := by
    calc 2 * (d₁ * x r + c) * (2 ^ S - q ^ k)
        = 2 * (d₁ * ((2 ^ S - q ^ k) * x r) + c * (2 ^ S - q ^ k)) := by ring
      _ = 2 * (d₁ * (c * cycNum q v' k) + c * (2 ^ S - q ^ k)) := by rw [hfund']
      _ = c * (2 * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) := by ring
      _ ≤ c * ((B₁ + 2 * B₂) * 2 ^ S) := Nat.mul_le_mul_left c hcore_le
      _ = c * (B₁ + 2 * B₂) * 2 ^ S := by ring
  have hmain_lt : 1 ≤ B₂ → 2 * (d₁ * x r + c) * (2 ^ S - q ^ k) < c * (B₁ + 2 * B₂) * 2 ^ S := by
    intro hB2pos
    calc 2 * (d₁ * x r + c) * (2 ^ S - q ^ k)
        = c * (2 * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) := by
            calc 2 * (d₁ * x r + c) * (2 ^ S - q ^ k)
                = 2 * (d₁ * ((2 ^ S - q ^ k) * x r) + c * (2 ^ S - q ^ k)) := by ring
              _ = 2 * (d₁ * (c * cycNum q v' k) + c * (2 ^ S - q ^ k)) := by rw [hfund']
              _ = c * (2 * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) := by ring
      _ < c * ((B₁ + 2 * B₂) * 2 ^ S) := Nat.mul_lt_mul_of_pos_left (hcore_lt hB2pos) (by omega)
      _ = c * (B₁ + 2 * B₂) * 2 ^ S := by ring
  refine ⟨⟨r, hr, hmain_le, hmain_lt, ?_⟩, ?_⟩
  · intro hB2le
    have h2S : c * (B₁ + 2 * B₂) * 2 ^ S ≤ 2 * (c * 2 ^ S) := by
      calc c * (B₁ + 2 * B₂) * 2 ^ S
          = (B₁ + 2 * B₂) * (c * 2 ^ S) := by ring
        _ ≤ 2 * (c * 2 ^ S) := Nat.mul_le_mul_right _ hB2le
    have hassoc : 2 * (d₁ * x r + c) * (2 ^ S - q ^ k) =
        2 * ((d₁ * x r + c) * (2 ^ S - q ^ k)) := by ring
    have hle1 : (d₁ * x r + c) * (2 ^ S - q ^ k) ≤ c * 2 ^ S := by omega
    have hexpand : (d₁ * x r + c) * (2 ^ S - q ^ k) + (d₁ * x r + c) * q ^ k =
        d₁ * x r * 2 ^ S + c * 2 ^ S := by
      calc (d₁ * x r + c) * (2 ^ S - q ^ k) + (d₁ * x r + c) * q ^ k
          = (d₁ * x r + c) * ((2 ^ S - q ^ k) + q ^ k) := by ring
        _ = (d₁ * x r + c) * 2 ^ S := by rw [Nat.sub_add_cancel (le_of_lt hltD)]
        _ = d₁ * x r * 2 ^ S + c * 2 ^ S := by ring
    refine ⟨by omega, fun hB2pos => ?_⟩
    have hlt1 : (d₁ * x r + c) * (2 ^ S - q ^ k) < c * 2 ^ S := by
      have := hmain_lt hB2pos; omega
    omega
  · intro hqeq hv0 hvge1
    subst hqeq hv0
    have hex : B₁ + 2 * B₂ + k ≤ S := spectrum_le_shift_excess_q3 k hvge1
    have hsub : B₁ + 2 * B₂ ≤ S - k := by omega
    refine ⟨hex, r, hr, ?_⟩
    have hd1 : d₁ = 1 := by decide
    rw [hd1, one_mul] at hmain_le
    exact le_trans hmain_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c hsub))

private theorem ascent_spectrum_minus_branch {q v₀ c k : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hhi : q < 2 ^ (v₀ + 1))
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hch : CycleMinusChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    let d₂ := 2 ^ (v₀ + 1) - q
    let A₁ := countShiftEq v v₀ k
    let A₂ := countShiftLt v v₀ k
    ∃ r < k,
      q * (d₂ * x r + c) * (q ^ k - 2 ^ S) ≤ c * (2 ^ v₀ * A₁ + 2 ^ (v₀ + 1) * A₂) * q ^ k := by
  intro S d₂ A₁ A₂
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.2 hc hk hch hcyc
  have hltD : 2 ^ S < q ^ k := hfund0.1
  obtain ⟨r, hr, hWle, _⟩ := exists_argmax_rot_minus_51 hqodd hq3 hk hltD
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = S := qShiftSum_rot_full_51 hr
  have hfund' : (q ^ k - 2 ^ S) * x r = c * cycNum q v' k := hfund0.2 r hr
  have hWsum' : ascWeight q v' k k + desWeight q v' k k = q * cycNum q v' k := by
    have h := weight_sum_eq_cycNum (q := q) (v := v') (k := k) hqodd hq3 k le_rfl
    simpa [Nat.sub_self, pow_one] using h
  have hid := ascSurplus_identity_prefix (q := q) (v₀ := v₀) (v := v') (k := k) hqodd hq3 hhi k le_rfl
  rw [hWsum', stepW_zero_eq, stepW_self_eq, hS'] at hid
  have hA1 : countShiftEq v' v₀ k = A₁ := countPrefix_rot_pointwise (fun a => decide (a = v₀)) hr
  have hA2 : countShiftLt v' v₀ k = A₂ := countPrefix_rot_pointwise (fun a => decide (a < v₀)) hr
  have hspec := ascSurplus_le_spectrum (q := q) (v₀ := v₀) (v := v') (k := k) (M := q ^ k) hWle k le_rfl
  rw [hA1, hA2] at hspec
  have hcore : q * (d₂ * cycNum q v' k + (q ^ k - 2 ^ S)) ≤
      (2 ^ v₀ * A₁ + 2 ^ (v₀ + 1) * A₂) * q ^ k := by
    have hmul : q * q ^ k = q * 2 ^ S + q * (q ^ k - 2 ^ S) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hltD)]
    have hlhs : q * (d₂ * cycNum q v' k + (q ^ k - 2 ^ S)) =
        d₂ * (q * cycNum q v' k) + q * (q ^ k - 2 ^ S) := by ring
    rw [hlhs]
    dsimp only [d₂]
    omega
  refine ⟨r, hr, ?_⟩
  calc q * (d₂ * x r + c) * (q ^ k - 2 ^ S)
      = q * (d₂ * ((q ^ k - 2 ^ S) * x r) + c * (q ^ k - 2 ^ S)) := by ring
    _ = q * (d₂ * (c * cycNum q v' k) + c * (q ^ k - 2 ^ S)) := by rw [hfund']
    _ = c * (q * (d₂ * cycNum q v' k + (q ^ k - 2 ^ S))) := by ring
    _ ≤ c * ((2 ^ v₀ * A₁ + 2 ^ (v₀ + 1) * A₂) * q ^ k) := Nat.mul_le_mul_left c hcore
    _ = c * (2 ^ v₀ * A₁ + 2 ^ (v₀ + 1) * A₂) * q ^ k := by ring

/-- **Theorem 3 (Universal Shifted-Conservation Descent-Spectrum & Ascent-Spectrum Bounds,
`1`-Descent Collapse, and Total-Excess `S - k` Law across ALL `q x ± c`)**:
For ALL odd `q ≥ 3` (`2 ^ v₀ < q < 2 ^ (v₀ + 1)`, `d₁ := q - 2 ^ v₀`, `d₂ := 2 ^ (v₀ + 1) - q`),
ALL `c ≥ 1`, ALL `k ≥ 1`, and ALL shift sequences `v : ℕ → ℕ`:
- **(a) `q x + c` (`B₁ := #{v_i = v₀ + 1}`, `B₂ := #{v_i ≥ v₀ + 2}`)**:
  `∃ r < k, 2 * (d₁ * x r + c) * (2 ^ S - q ^ k) ≤ c * (B₁ + 2 * B₂) * 2 ^ S` (strict `<` when `1 ≤ B₂`),
  universal `B₁ + 2 * B₂ ≤ 2` (`1`-descent / `1`-circuit) collapse
  `d₁ * x r * 2 ^ S ≤ (d₁ * x r + c) * q ^ k` (strict `<` when `1 ≤ B₂`), and `3x + c` excess law
  `2 * (x r + c) * (2 ^ S - 3 ^ k) ≤ c * (S - k) * 2 ^ S`.
- **(b) `q x - c` (`A₁ := #{v_i = v₀}`, `A₂ := #{v_i < v₀}`)**:
  `∃ r < k, q * (d₂ * x r + c) * (q ^ k - 2 ^ S) ≤ c * (2 ^ v₀ * A₁ + 2 ^ (v₀ + 1) * A₂) * q ^ k`. -/
theorem universal_descent_spectrum_and_ascent_spectrum_bounds_one_descent_collapse_and_excess_law
    {q v₀ c k : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hlo : 2 ^ v₀ < q) (hhi : q < 2 ^ (v₀ + 1))
    (hc : 1 ≤ c) (hk : 1 ≤ k) :
    let S := qShiftSum v k
    let d₁ := q - 2 ^ v₀
    let d₂ := 2 ^ (v₀ + 1) - q
    let B₁ := countShiftEq v (v₀ + 1) k
    let B₂ := countShiftGe v (v₀ + 2) k
    let A₁ := countShiftEq v v₀ k
    let A₂ := countShiftLt v v₀ k
    (CyclePlusChain q c x v k → x k = x 0 →
      (∃ r < k,
        2 * (d₁ * x r + c) * (2 ^ S - q ^ k) ≤ c * (B₁ + 2 * B₂) * 2 ^ S ∧
        (1 ≤ B₂ → 2 * (d₁ * x r + c) * (2 ^ S - q ^ k) < c * (B₁ + 2 * B₂) * 2 ^ S) ∧
        (B₁ + 2 * B₂ ≤ 2 →
          d₁ * x r * 2 ^ S ≤ (d₁ * x r + c) * q ^ k ∧
          (1 ≤ B₂ → d₁ * x r * 2 ^ S < (d₁ * x r + c) * q ^ k))) ∧
      (q = 3 → v₀ = 1 → (∀ i < k, 1 ≤ v i) →
        B₁ + 2 * B₂ + k ≤ S ∧
        ∃ r < k, 2 * (x r + c) * (2 ^ S - 3 ^ k) ≤ c * (S - k) * 2 ^ S)) ∧
    (CycleMinusChain q c x v k → x k = x 0 →
      ∃ r < k,
        q * (d₂ * x r + c) * (q ^ k - 2 ^ S) ≤ c * (2 ^ v₀ * A₁ + 2 ^ (v₀ + 1) * A₂) * q ^ k) :=
  ⟨fun hch hcyc => descent_spectrum_plus_branch hqodd hq3 hlo hc hk hch hcyc,
   fun hch hcyc => ascent_spectrum_minus_branch hqodd hq3 hhi hc hk hch hcyc⟩

/-! ## §4. Zero-Sieve All-`k` `3x + 1` Flagship Exclusions (Composing Stage 631 `7 ≤ x i`) -/

private theorem three_pow_mod_seven_ne_zero : ∀ k, 3 ^ k % 7 ≠ 0 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    have hlt : 3 ^ k % 7 < 7 := Nat.mod_lt _ (by decide)
    omega

/-- **Theorem 4 (Zero-Sieve All-`k` `3x + 1` `m`-Valley, `1`-Valley, `2`-Valley, `1`-Descent / `1`-Circuit,
All-Descent, & Total-Excess Exclusions)**:
For EVERY nontrivial `k`-step `3x + 1` cycle (`k ≥ 1`, `CyclePlusChain 3 1 x v k`, `x k = x 0`,
`∀ i < k, 1 < x i`, with `S := qShiftSum v k`, `m := cyclicValleyCount 3 v k`,
`B₁ := countShiftEq v 2 k`, `B₂ := countShiftGe v 3 k`), with ZERO shift-vector enumeration,
ZERO valley sieves, and ZERO Baker/Rhin/PNT:
1. **Universal `m = 0` Exclusion**: `1 ≤ m` (NO nontrivial all-descent `3x + 1` cycle exists for ANY `k ≥ 1`!),
2. **Universal `k`-Independent `m`-Valley Proximity**: `3 * (2 ^ S - 3 ^ k) < m * 2 ^ S`,
   immediately yielding **`2 * 2 ^ S < 3 * 3 ^ k`** for ALL `1`-valley cycles (`m = 1`, arbitrary `k, A, B, v_i`)
   and **`2 ^ S < 3 * 3 ^ k`** for ALL `2`-valley cycles (`m = 2`, arbitrary `k, A, B, v_i`)!
3. **Universal `k`-Independent `1`-Descent / `1`-Circuit Razor-Sharp Proximity**:
   `B₁ + 2 * B₂ ≤ 2 → 7 * 2 ^ S < 8 * 3 ^ k` for ALL `k ≥ 1`!
4. **Universal Total-Excess `S - k` Proximity & Strip Bound**:
   `16 * (2 ^ S - 3 ^ k) ≤ (S - k) * 2 ^ S`, and whenever `2 * 3 ^ k < 2 ^ S`, `9 ≤ S - k`! -/
theorem collatz_all_k_m_valley_one_valley_one_descent_and_all_descent_exclusions
    {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hch : CyclePlusChain 3 1 x v k) (hcyc : x k = x 0)
    (hgt1 : ∀ i < k, 1 < x i) :
    let S := qShiftSum v k
    let m := cyclicValleyCount 3 v k
    let B₁ := countShiftEq v 2 k
    let B₂ := countShiftGe v 3 k
    1 ≤ m ∧
    3 * (2 ^ S - 3 ^ k) < m * 2 ^ S ∧
    (m = 1 → 2 * 2 ^ S < 3 * 3 ^ k) ∧
    (m = 2 → 2 ^ S < 3 * 3 ^ k) ∧
    (B₁ + 2 * B₂ ≤ 2 → 7 * 2 ^ S < 8 * 3 ^ k) ∧
    16 * (2 ^ S - 3 ^ k) ≤ (S - k) * 2 ^ S ∧
    (2 * 3 ^ k < 2 ^ S → 9 ≤ S - k) := by
  intro S m B₁ B₂
  have hge7 : ∀ i < k, 7 ≤ x i :=
    collatz_zero_sieve_min_ge_seven_and_small_period_kills_1_2_3_4_6_7.1 hk hch hcyc hgt1
  have hm := (universal_m_valley_ascent_independent_cycle_bound_proximity_and_zero_valley_collapse
    (q := 3) (v₀ := 1) (c := 1) (k := k) (x := x) (v := v)
    (by decide) (by decide) (by decide) (by decide) (by decide) hk).1 hch hcyc
  have hltD : 3 ^ k < 2 ^ S := hm.1
  have hprox7 := hm.2.2.1 7 hge7
  have hm_ge1 : 1 ≤ m := by
    by_contra hm0
    have hmz : cyclicValleyCount 3 v k = 0 := by dsimp only [m] at hm0; omega
    have hle0 := hprox7.1
    rw [hmz] at hle0
    simp only [mul_zero, zero_mul] at hle0
    have hpos : 0 < (3 - 2 ^ 1) * ((2 ^ (1 + 1) - 3) * 7 - 1) * (2 ^ qShiftSum v k - 3 ^ k) := by
      have : (3 - 2 ^ 1) * ((2 ^ (1 + 1) - 3) * 7 - 1) = 6 := by decide
      rw [this]; dsimp only [S] at hltD; omega
    omega
  have hm_prox : 3 * (2 ^ S - 3 ^ k) < m * 2 ^ S := by
    have hlt : (3 - 2 ^ 1) * ((2 ^ (1 + 1) - 3) * 7 - 1) * (2 ^ S - 3 ^ k) <
        1 * 2 ^ 1 * m * 2 ^ S := hprox7.2.1 hm_ge1
    have hL : (3 - 2 ^ 1) * ((2 ^ (1 + 1) - 3) * 7 - 1) = 6 := by decide
    have hR : 1 * 2 ^ 1 = 2 := by decide
    rw [hL, hR, mul_assoc 2 m (2 ^ S)] at hlt
    omega
  have hspec := (universal_descent_spectrum_and_ascent_spectrum_bounds_one_descent_collapse_and_excess_law
    (q := 3) (v₀ := 1) (c := 1) (k := k) (x := x) (v := v)
    (by decide) (by decide) (by decide) (by decide) (by decide) hk).1 hch hcyc
  have hvge1 : ∀ i < k, 1 ≤ v i := fun i hi => (hch.2 i hi).1
  obtain ⟨r, hr, _, _, h1des⟩ := hspec.1
  obtain ⟨_, r₂, hr₂, hex⟩ := hspec.2 rfl rfl hvge1
  have hxr7 : 7 ≤ x r := hge7 r hr
  have hxr27 : 7 ≤ x r₂ := hge7 r₂ hr₂
  have h16 : 16 * (2 ^ S - 3 ^ k) ≤ (S - k) * 2 ^ S := by
    have h1 : 16 * (2 ^ S - 3 ^ k) ≤ 2 * (x r₂ + 1) * (2 ^ S - 3 ^ k) :=
      Nat.mul_le_mul_right _ (by omega)
    simpa only [one_mul] using le_trans h1 hex
  refine ⟨hm_ge1, hm_prox, ?_, ?_, ?_, h16, ?_⟩
  · intro hm1; rw [hm1, one_mul] at hm_prox; omega
  · intro hm2; rw [hm2] at hm_prox; omega
  · intro hB2le
    have hle : (3 - 2 ^ 1) * x r * 2 ^ S ≤ ((3 - 2 ^ 1) * x r + 1) * 3 ^ k := (h1des hB2le).1
    have hd1 : 3 - 2 ^ 1 = 1 := by decide
    rw [hd1, one_mul] at hle
    have h78_le : 7 * 2 ^ S ≤ 8 * 3 ^ k := by
      have hdiff : x r * (2 ^ S - 3 ^ k) ≤ 3 ^ k := by
        have h1 : x r * (2 ^ S - 3 ^ k) + x r * 3 ^ k = x r * 2 ^ S := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
        have h2 : (x r + 1) * 3 ^ k = x r * 3 ^ k + 3 ^ k := by ring
        omega
      have h7 : 7 * (2 ^ S - 3 ^ k) ≤ x r * (2 ^ S - 3 ^ k) := Nat.mul_le_mul_right _ hxr7
      have h7e : 7 * (2 ^ S - 3 ^ k) + 7 * 3 ^ k = 7 * 2 ^ S := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
      omega
    have hne : 7 * 2 ^ S ≠ 8 * 3 ^ k := by
      intro heq
      have hL : 7 * 2 ^ S % 7 = 0 := by omega
      have hR : 8 * 3 ^ k % 7 = 3 ^ k % 7 := by
        rw [Nat.mul_mod, show 8 % 7 = 1 by decide, one_mul, Nat.mod_mod]
      have h3ne := three_pow_mod_seven_ne_zero k
      omega
    omega
  · intro hstrip
    have hlt8 : 8 * 2 ^ S < 16 * (2 ^ S - 3 ^ k) := by
      have h1 : 16 * (2 ^ S - 3 ^ k) + 16 * 3 ^ k = 16 * 2 ^ S := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
      omega
    have hlt9 : 8 * 2 ^ S < (S - k) * 2 ^ S := lt_of_lt_of_le hlt8 h16
    have h8lt : 8 < S - k := Nat.lt_of_mul_lt_mul_right hlt9
    omega

/-! ## §5. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Theorem 5 (Mandatory Triple Falsification of Flux Conservation, `m`-Valley Bounds, `m = 0`
Collapses, and Descent/Ascent-Spectrum Bounds across `3x + 1`, `3x - 1`, `5x - 1`, ALL THREE
Genuine Positive `5x + 1` Cycles, and Affine `3x + 5` / `3x + 13`)**:
Certifies with `0` non-standard assumptions (`decide`) that:
1. **`m = 0` Exact Equality Witnesses (`4` systems)**: `3x + 1 {1}` (`4 = 4`), `3x - 1 {1}` (`6 = 6`),
   `5x - 1 {1}` (`20 = 20`), and `3x + 5 {5}` (`20 = 20`) attain LITERAL EQUALITY on BOTH the `m`-valley
   and spectrum bounds!
2. **`3x - 1` Negative-Sign Witnesses**: `{5, 7}` (`k = 2, m = 1, A₁ = 1`, literal equality `18 = 18`!)
   & `{17, 25, 37, 55, 41, 61, 91}` (`k = 7, m = 2, A₁ = 5`, `2,224 < 8,748` & `7,506 ≤ 21,870`).
3. **ALL THREE Genuine Positive `5x + 1` Cycles**:
   - `{1, 3}` (`k = 2, S = 5, m = 1, B₁ = 0, B₂ = 1`: `14 < 128`, `28 < 64`, `1 * 32 < 2 * 25`),
   - `{13, 33, 83}` (`k = 3, S = 7, m = 1, B₁ = 0, B₂ = 1`: `114 < 512`, `84 < 256`, `13 * 128 = 1664 < 1750`),
   - `{17, 43, 27}` (`k = 3, S = 7, m = 1, B₁ = 2, B₂ = 0`: `150 < 512`, `108 ≤ 256`, `17 * 128 = 2176 < 2250`).
4. **Affine `3x + c` Witnesses**: `3x + 5 {23, 37, 29}` (`k = 3, m = 1, B₁ = 2`: `90 < 320`, `280 ≤ 320`)
   & `3x + 13 {319, 485, 367, 557, 421}` (`k = 5, m = 2, B₁ = 3`: `3,978 < 13,312`, `8,632 ≤ 9,984`)! -/
theorem falsification_flux_conservation_m_valley_descent_spectrum_and_triple_witnesses :
    -- (1) Four m = 0 exact equality witnesses: 3x+1 {1}, 3x-1 {1}, 5x-1 {1}, 3x+5 {5}
    (((2 : ℕ) ^ 2 * 1 = 3 * 1 + 1 ∧ (2 : ℕ) * (1 * 1 + 1) * (2 ^ 2 - 3 ^ 1) = 1 * 1 * 2 ^ 2) ∧
     ((2 : ℕ) ^ 1 * 1 = 3 * 1 - 1 ∧ (3 : ℕ) * (1 * 1 + 1) * (3 ^ 1 - 2 ^ 1) = 1 * (2 ^ 1 * 1) * 3 ^ 1) ∧
     ((2 : ℕ) ^ 2 * 1 = 5 * 1 - 1 ∧ (5 : ℕ) * (3 * 1 + 1) * (5 ^ 1 - 2 ^ 2) = 1 * (2 ^ 2 * 1) * 5 ^ 1) ∧
     ((2 : ℕ) ^ 2 * 5 = 3 * 5 + 5 ∧ (2 : ℕ) * (1 * 5 + 5) * (2 ^ 2 - 3 ^ 1) = 5 * 1 * 2 ^ 2)) ∧
    -- (2) 3x - 1 {5, 7} (k=2, m=1, A₁=1: EXACT EQUALITY 18 = 18!) & {17..91} (k=7, m=2, A₁=5)
    (((2 : ℕ) ^ 1 * 7 = 3 * 5 - 1 ∧ (2 : ℕ) ^ 2 * 5 = 3 * 7 - 1 ∧
        (1 : ℕ) * (1 * 5 - 1) * (3 ^ 2 - 2 ^ 3) < 1 * 2 ^ 1 * 1 * 3 ^ 2 ∧
        (3 : ℕ) * (1 * 5 + 1) * (3 ^ 2 - 2 ^ 3) = 1 * (2 ^ 1 * 1) * 3 ^ 2) ∧
     ((2 : ℕ) ^ 1 * 25 = 3 * 17 - 1 ∧ (2 : ℕ) ^ 1 * 37 = 3 * 25 - 1 ∧
        (2 : ℕ) ^ 1 * 55 = 3 * 37 - 1 ∧ (2 : ℕ) ^ 2 * 41 = 3 * 55 - 1 ∧
        (2 : ℕ) ^ 1 * 61 = 3 * 41 - 1 ∧ (2 : ℕ) ^ 1 * 91 = 3 * 61 - 1 ∧
        (2 : ℕ) ^ 4 * 17 = 3 * 91 - 1 ∧
        (1 : ℕ) * (1 * 17 - 1) * (3 ^ 7 - 2 ^ 11) < 1 * 2 ^ 1 * 2 * 3 ^ 7 ∧
        (3 : ℕ) * (1 * 17 + 1) * (3 ^ 7 - 2 ^ 11) ≤ 1 * (2 ^ 1 * 5) * 3 ^ 7)) ∧
    -- (3) ALL THREE genuine positive 5x + 1 cycles: {1, 3}, {13, 33, 83}, {17, 43, 27}
    (((2 : ℕ) ^ 1 * 3 = 5 * 1 + 1 ∧ (2 : ℕ) ^ 4 * 1 = 5 * 3 + 1 ∧
        (1 : ℕ) * (3 * 1 - 1) * (2 ^ 5 - 5 ^ 2) < 1 * 2 ^ 2 * 1 * 2 ^ 5 ∧
        (2 : ℕ) * (1 * 1 + 1) * (2 ^ 5 - 5 ^ 2) < 1 * (0 + 2 * 1) * 2 ^ 5 ∧
        (1 : ℕ) * 1 * 2 ^ 5 < (1 * 1 + 1) * 5 ^ 2) ∧
     ((2 : ℕ) ^ 1 * 33 = 5 * 13 + 1 ∧ (2 : ℕ) ^ 1 * 83 = 5 * 33 + 1 ∧
        (2 : ℕ) ^ 5 * 13 = 5 * 83 + 1 ∧
        (1 : ℕ) * (3 * 13 - 1) * (2 ^ 7 - 5 ^ 3) < 1 * 2 ^ 2 * 1 * 2 ^ 7 ∧
        (2 : ℕ) * (1 * 13 + 1) * (2 ^ 7 - 5 ^ 3) < 1 * (0 + 2 * 1) * 2 ^ 7 ∧
        (1 : ℕ) * 13 * 2 ^ 7 < (1 * 13 + 1) * 5 ^ 3) ∧
     ((2 : ℕ) ^ 1 * 43 = 5 * 17 + 1 ∧ (2 : ℕ) ^ 3 * 27 = 5 * 43 + 1 ∧
        (2 : ℕ) ^ 3 * 17 = 5 * 27 + 1 ∧
        (1 : ℕ) * (3 * 17 - 1) * (2 ^ 7 - 5 ^ 3) < 1 * 2 ^ 2 * 1 * 2 ^ 7 ∧
        (2 : ℕ) * (1 * 17 + 1) * (2 ^ 7 - 5 ^ 3) ≤ 1 * (2 + 2 * 0) * 2 ^ 7 ∧
        (1 : ℕ) * 17 * 2 ^ 7 < (1 * 17 + 1) * 5 ^ 3)) ∧
    -- (4) Affine 3x + 5 {23, 37, 29} & 3x + 13 {319, 485, 367, 557, 421}
    (((2 : ℕ) ^ 1 * 37 = 3 * 23 + 5 ∧ (2 : ℕ) ^ 2 * 29 = 3 * 37 + 5 ∧
        (2 : ℕ) ^ 2 * 23 = 3 * 29 + 5 ∧
        (1 : ℕ) * (1 * 23 - 5) * (2 ^ 5 - 3 ^ 3) < 5 * 2 ^ 1 * 1 * 2 ^ 5 ∧
        (2 : ℕ) * (1 * 23 + 5) * (2 ^ 5 - 3 ^ 3) ≤ 5 * (2 + 2 * 0) * 2 ^ 5) ∧
     ((2 : ℕ) ^ 1 * 485 = 3 * 319 + 13 ∧ (2 : ℕ) ^ 2 * 367 = 3 * 485 + 13 ∧
        (2 : ℕ) ^ 1 * 557 = 3 * 367 + 13 ∧ (2 : ℕ) ^ 2 * 421 = 3 * 557 + 13 ∧
        (2 : ℕ) ^ 2 * 319 = 3 * 421 + 13 ∧
        (1 : ℕ) * (1 * 319 - 13) * (2 ^ 8 - 3 ^ 5) < 13 * 2 ^ 1 * 2 * 2 ^ 8 ∧
        (2 : ℕ) * (1 * 319 + 13) * (2 ^ 8 - 3 ^ 5) ≤ 13 * (3 + 2 * 0) * 2 ^ 8)) := by
  decide

end UniversalGeneralShiftWeightConservationAndLocalValleyCollapse

end
