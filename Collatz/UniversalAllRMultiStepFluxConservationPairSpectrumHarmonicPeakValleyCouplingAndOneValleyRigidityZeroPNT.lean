module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Collatz.UniversalCycleNumeratorConjugacyExtremalSteinerRigidityAndTwoAdicQAdicDecodingZeroPNT
public import Collatz.UniversalGeneralShiftArgmaxArgminCycleSandwichHercherEliahouProximityAndZeroSieveSmallPeriodKillsZeroPNT
public import Collatz.UniversalGeneralShiftWeightConservationLocalValleyCollapseAndDescentSpectrumProximityZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal All-`r` Multi-Step Weight-Shift Flux Conservation, `2`-Step Pair-Spectrum Conservation Bounds, All-`t` Harmonic Descent-Spectrum Ceilings, Simultaneous Peak-Valley Exponential-Shift Dual Coupling, and Generalized `1`-Valley (`m = 1`, All-`B`) Super-Exponential `2^A`-Rigidity (`∀ r ≥ 1`, `∀ t ≥ 1`, `∀ k ≥ 1`, `∀ v : ℕ → ℕ`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`, BOTH `q x + c` & `q x - c`, ZERO Baker/PNT/`Real.log`/Sieves)

This module pushes Stage 636's exact `1`-step weight-shift flux conservation (`desFlux + q · q^k = ascFlux + q · 2^S`)
into four deeply coupled all-`k` / all-`q` / all-`c` pure-`ℕ` generalizations with ZERO valley sieves,
ZERO `ℝ`, ZERO `Real.log`, and ZERO Baker/Rhin/PNT:

1. **§1. Universal All-`r` Multi-Step Weight-Shift Flux Conservation (`∀ r : ℕ`, `∀ q ≥ 3` Odd, `∀ k ≥ 1`, `∀ v : ℕ → ℕ`)**:
   - Define the `r`-step periodic block shift `blockShift v k r i := qShiftSum (fun t => v ((i + t) % k)) r`
     and `r`-step ascent/descent fluxes `ascFluxR`, `desFluxR`.
   - **Master All-`r` Conservation Law** (interpolating continuously from Stage 636's `r = 1` flux conservation
     to `r = 2` pair conservation all the way to `r = k`!):
     `desFluxR q v k r k + q * cycNum q (fun i => v (i % k)) r * q ^ k = ascFluxR q v k r k + q * cycNum q (fun i => v (i % k)) r * 2 ^ S`.
   - Exact rotation invariance (`∀ r < k`) of `pairShiftEq`, `pairShiftGe`, `pairAscSpec`, `harmSpecPlus`,
     `exactAscSpec`, and `shiftPowExcess`.

2. **§2. Universal `2`-Step Pair-Spectrum Conservation Bounds & Consecutive-Pair Forcing (`∀ q ≥ 3` Odd, `∀ c ≥ 1`, `∀ k ≥ 2`, BOTH `q x + c` & `q x - c`)**:
   - Bracketing `2 ^ v₀₂ < q ^ 2 < 2 ^ (v₀₂ + 1)` (`d₁₂ := q ^ 2 - 2 ^ v₀₂`, `d₂₂ := 2 ^ (v₀₂ + 1) - q ^ 2`),
     with rotation-invariant pair counts `P₁ := #{i < k : v_i + v_{(i+1)%k} = v₀₂ + 1}`,
     `P₂ := #{i < k : v₀₂ + 2 ≤ v_i + v_{(i+1)%k}}`:
     * **`q x + c`**: Exploiting the universal `argmax` boundary cancelation
       `2 * 2 ^ v'_0 * q ^ k < (q + 2 ^ v'_0) * 2 ^ S` (valid for ALL `v'_0`!),
       `∃ r < k, 2 * (d₁₂ * x r + q * c) * (2 ^ S - q ^ k) ≤ q * c * (P₁ + 2 * P₂) * 2 ^ S`
       (STRICT `<` whenever `1 ≤ P₂`), unconditionally forcing `1 ≤ P₁ + P₂` on EVERY `k ≥ 2` cycle!
     * **`q x - c` (`∀ i < k, 1 ≤ v i`)**:
       `∃ r < k, q * (d₂₂ * x r + (q + 2) * c) * (q ^ k - 2 ^ S) ≤ c * pairAscSpec v₀₂ v k * q ^ k`,
       unconditionally forcing `1 ≤ pairAscSpec v₀₂ v k`!
     * **Zero-Sieve `3x + 1` Pair-Spectrum Corollary (`k ≥ 2`)**:
       `1 ≤ P_4 + P_{≥5}`, **`20 * (2 ^ S - 3 ^ k) ≤ 3 * (P_4 + 2 * P_{≥5}) * 2 ^ S`**, and whenever
       `P_4 = 1 ∧ P_{≥5} = 0`, **`17 * 2 ^ S ≤ 20 * 3 ^ k`** for ALL `k ≥ 2`!

3. **§3. Universal All-`t` Harmonic Descent-Spectrum Ceiling (`∀ t ≥ 1`), Exact `q x - c` Ascent-Spectrum Ceiling, & Simultaneous Peak-Valley Exponential-Shift Dual Coupling**:
   - **All-`t` Harmonic Descent-Spectrum (`q x + c`, `∀ t ≥ 1`)**:
     `∃ r < k, 2 ^ t * (d₁ * x r + c) * (2 ^ S - q ^ k) ≤ c * harmSpecPlus v₀ t v k * 2 ^ S`
     (STRICT `<` when `1 ≤ countShiftGe v (v₀ + t + 1) k`!), with explicit `t = 3`
     (`4 B₁ + 6 B₂ + 7 B₃ + 8 B_{≥4}`) decomposition and `t = 2` `1`-descent `v_desc = v₀ + 2` tightening
     `(4 * d₁ * x r + c) * 2 ^ S ≤ 4 * (d₁ * x r + c) * q ^ k`!
   - **Exact `q x - c` Ascent-Spectrum (zero truncation loss!)**:
     `∃ r < k, q * (d₂ * x r + c) * (q ^ k - 2 ^ S) ≤ c * exactAscSpec v₀ v k * q ^ k`!
   - **Simultaneous Peak-Valley Dual Coupling (`∀ i < k, v₀ ≤ v i ∧ M ≤ x i ∧ x i ≤ U`)**:
     `argmin` rotation yields exponential-shift peak lower bound
     `c * shiftPowExcess v₀ v k * q ^ k ≤ q * (d₁ * U + c) * (2 ^ S - q ^ k)`
     (crushing Stage 631's linear-`k` lower bound exponentially in `v_max`!), and multiplying with
     `argmax` valley upper bounds eliminates `D = 2 ^ S - q ^ k` completely to couple `M`, `U`, `m`,
     `harmSpecPlus`, and `shiftPowExcess` directly!

4. **§4. Exact Generalized `1`-Valley (`m = 1`, ALL `A ≥ 1`, ALL `B ≥ 1`, ARBITRARY Descent Shifts `d_j ≥ 2`!) Carry-Lift, Super-Exponential `2 ^ A`-Lock, & Zero-Sieve Total Elimination of ALL `1 ≤ A ≤ 8` and ALL `k ≤ 20`**:
   - For EVERY `3x + c` (`c` odd) cycle with `cyclicValleyCount 3 v k = 1`: rotating to the unique valley
     gives `A ≥ 1` ascents (`v' = 1`) followed by `B ≥ 1` arbitrary descents (`v' ≥ 2`), exact `2`-adic
     carry-lift **`2 ^ (A + 1) ∣ (x r + c)`** (`2 ^ (A + 1) ≤ x r + c`), exact unimodal bound
     **`cycNum 3 v' k + 2 * 2 ^ A * 3 ^ B ≤ 2 ^ S + 3 ^ k`** (literal equality on `{1, 2}`-descents!),
     and `(x r - c) * (2 ^ S - 3 ^ k) + 2 * c * 2 ^ A * 3 ^ B ≤ 2 * c * 3 ^ k`!
   - On **`3x + 1` (`c = 1`)**: proves the **super-exponential `2 ^ A`-lock**
     `(2 ^ A - 1) * 2 ^ S + 2 ^ A * 3 ^ B ≤ 2 ^ A * 3 ^ k` and `(2 ^ A - 1) * 4 ^ B + 3 ^ B ≤ 3 ^ k`
     for ALL `A, B ≥ 1`, AND unconditionally eliminates **100% of ALL generalized `1`-valley `3x + 1` cycles**
     with `1 ≤ A ≤ 8` OR `k ≤ 20` (for ALL `B ≥ 1` and ALL descent vectors `d_1, ..., d_B ≥ 2`!),
     forcing **`9 ≤ A`**, **`21 ≤ k`**, **`1,023 ≤ x r`**, AND **`511 * 2 ^ S < 512 * 3 ^ k`** with ZERO sieves!

5. **§5. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`)**:
   Verifies literal equalities & razor-sharp saturation across `3x + 1 {1}`, `3x + 5 {5}` (exact `6 = 6` / `30 = 30`),
   `3x + 5 {23, 37, 29}` (literal equality `59 = 59` and `270 = 270` on the `1`-valley identity!),
   `3x + 13 {319..421}` (`P_4 = 1, P_{≥5} = 0`: `9,308 ≤ 9,984`), `3x - 1 {5, 7}` & `{17..91}`,
   and ALL THREE genuine positive `5x + 1` `1`-valley cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`)!
-/

@[expose] public section

namespace UniversalAllRMultiStepFluxConservationAndOneValleyRigidity

open UniversalNineFourthsAndAllOddQEntropy
open UniversalNegativeRationalRepulsionAndDualQXTheory
open UniversalCycleNumeratorRigidityAndDecoding
open UniversalGeneralShiftArgmaxArgminCycleSandwich
open UniversalGeneralShiftWeightConservationAndLocalValleyCollapse

/-! ## §0. Public Pure-`ℕ` Multi-Step Block-Shift, Flux, Pair-Spectrum, & Harmonic-Spectrum Definitions -/

/-- Periodic `r`-step consecutive shift sum `∑_{t < r} v ((i + t) % k)`. -/
def blockShift (v : ℕ → ℕ) (k r i : ℕ) : ℕ :=
  qShiftSum (fun t => v ((i + t) % k)) r

/-- Prefix sum of `r`-step ascent flux `∑_{i < n, 2^{blockShift} < q^r} (q^r - 2^{blockShift}) W(i)`. -/
def ascFluxR (q : ℕ) (v : ℕ → ℕ) (k r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      ascFluxR q v k r n +
        if 2 ^ blockShift v k r n < q ^ r then
          (q ^ r - 2 ^ blockShift v k r n) * stepW q v k n
        else 0

/-- Prefix sum of `r`-step descent flux `∑_{i < n, q^r < 2^{blockShift}} (2^{blockShift} - q^r) W(i)`. -/
def desFluxR (q : ℕ) (v : ℕ → ℕ) (k r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      desFluxR q v k r n +
        if q ^ r < 2 ^ blockShift v k r n then
          (2 ^ blockShift v k r n - q ^ r) * stepW q v k n
        else 0

/-- Rotation-invariant cyclic consecutive-pair equality counter `#{i < k : v i + v ((i + 1) % k) = a}`. -/
def pairShiftEq (v : ℕ → ℕ) (k a : ℕ) : ℕ :=
  countPrefix (fun i => decide (v i + v ((i + 1) % k) = a)) k

/-- Rotation-invariant cyclic consecutive-pair tail counter `#{i < k : a ≤ v i + v ((i + 1) % k)}`. -/
def pairShiftGe (v : ℕ → ℕ) (k a : ℕ) : ℕ :=
  countPrefix (fun i => decide (a ≤ v i + v ((i + 1) % k))) k

/-- Pure-`ℕ` weighted prefix sum `∑_{i < n} f i`. -/
def sumPrefixNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumPrefixNat f n + f n

/-- Rotation-invariant `2`-step exact ascent spectrum `∑_{i < k, s_i ≤ v₀₂} (2^{v₀₂ + 1} - 2^{s_i})`. -/
def pairAscSpec (v₀₂ : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℕ :=
  sumPrefixNat
    (fun i =>
      let s := v i + v ((i + 1) % k)
      if s ≤ v₀₂ then 2 ^ (v₀₂ + 1) - 2 ^ s else 0) k

/-- Rotation-invariant `t`-order harmonic descent spectrum (`∀ t ≥ 1`):
`∑_{i < n, v₀ < v i} (if v i ≤ v₀ + t then 2^t - 2^(t - (v i - v₀)) else 2^t)`. -/
def harmSpecPlus (v₀ t : ℕ) (v : ℕ → ℕ) (n : ℕ) : ℕ :=
  sumPrefixNat
    (fun i =>
      if v₀ < v i then
        if v i ≤ v₀ + t then 2 ^ t - 2 ^ (t - (v i - v₀)) else 2 ^ t
      else 0) n

/-- Rotation-invariant exact `q x - c` ascent spectrum `∑_{i < n, v i ≤ v₀} (2^{v₀ + 1} - 2^{v i})`. -/
def exactAscSpec (v₀ : ℕ) (v : ℕ → ℕ) (n : ℕ) : ℕ :=
  sumPrefixNat (fun i => if v i ≤ v₀ then 2 ^ (v₀ + 1) - 2 ^ v i else 0) n

/-- Rotation-invariant exponential shift excess `∑_{i < n} (2^{v i} - 2^{v₀})`. -/
def shiftPowExcess (v₀ : ℕ) (v : ℕ → ℕ) (n : ℕ) : ℕ :=
  sumPrefixNat (fun i => 2 ^ v i - 2 ^ v₀) n

/-! ## §0b. Private Pure-`ℕ` Helpers: `sumPrefixNat`, Rotation Invariance, Multi-Step Conservation -/

private theorem odd_pow_52 {q : ℕ} (hqodd : q % 2 = 1) : ∀ n, q ^ n % 2 = 1
  | 0 => rfl
  | n + 1 => by rw [pow_succ, Nat.mul_mod, odd_pow_52 hqodd n, hqodd]

private theorem two_pow_lt_or_gt_odd_pow_52 {q r e : ℕ} (hqodd : q % 2 = 1) (hq3 : 3 ≤ q)
    (hr : 1 ≤ r) : 2 ^ e < q ^ r ∨ q ^ r < 2 ^ e := by
  have hqr_ge3 : 3 ≤ q ^ r := by
    calc 3 ≤ q := hq3
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ r := Nat.pow_le_pow_right (by omega) hr
  have hqr_odd : q ^ r % 2 = 1 := odd_pow_52 hqodd r
  have hne : 2 ^ e ≠ q ^ r := by
    cases e with
    | zero => simp; omega
    | succ e =>
      intro h
      have heven : 2 ^ (e + 1) % 2 = 0 := by rw [pow_succ]; omega
      omega
  omega

private theorem sumPrefixNat_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ i < n, f i = g i) → sumPrefixNat f n = sumPrefixNat g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [sumPrefixNat]
    rw [ih (fun i hi => hfg i (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem sumPrefixNat_add (f : ℕ → ℕ) (a : ℕ) :
    ∀ b, sumPrefixNat f (a + b) = sumPrefixNat f a + sumPrefixNat (fun j => f (a + j)) b := by
  intro b
  induction b with
  | zero => simp [sumPrefixNat]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [sumPrefixNat, ih]; omega

private theorem sumPrefixNat_mul_left (c : ℕ) (f : ℕ → ℕ) :
    ∀ n, c * sumPrefixNat f n = sumPrefixNat (fun i => c * f i) n := by
  intro n
  induction n with
  | zero => simp [sumPrefixNat]
  | succ n ih => simp only [sumPrefixNat, Nat.mul_add, ih]

private theorem sumPrefixNat_mul_right (c : ℕ) (f : ℕ → ℕ) :
    ∀ n, sumPrefixNat f n * c = sumPrefixNat (fun i => f i * c) n := by
  intro n
  induction n with
  | zero => simp [sumPrefixNat]
  | succ n ih => simp only [sumPrefixNat, Nat.add_mul, ih]

private theorem sumPrefixNat_le {f g : ℕ → ℕ} :
    ∀ n, (∀ i < n, f i ≤ g i) → sumPrefixNat f n ≤ sumPrefixNat g n := by
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hle
    simp only [sumPrefixNat]
    have h1 := ih (fun i hi => hle i (by omega))
    have h2 := hle n (Nat.lt_succ_self n)
    omega

private theorem rot_next_mod_52 {k r i : ℕ} (hr : r < k) (hi : i < k) :
    (r + (i + 1) % k) % k = ((r + i) % k + 1) % k := by
  by_cases hi_last : i + 1 = k
  · rw [hi_last, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hr]
    by_cases hr0 : r = 0
    · subst hr0
      rw [Nat.zero_add, Nat.mod_eq_of_lt hi, hi_last, Nat.mod_self]
    · have hri : (r + i) % k = r - 1 := by
        conv_lhs => rw [show r + i = (r - 1) + k by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hri, show r - 1 + 1 = r by omega, Nat.mod_eq_of_lt hr]
  · have hmod1 : (i + 1) % k = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod1]
    by_cases hri : r + i < k
    · rw [Nat.mod_eq_of_lt hri, show r + (i + 1) = r + i + 1 by omega]
    · have hmod2 : (r + i) % k = r + i - k := by
        conv_lhs => rw [show r + i = (r + i - k) + k by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod2]
      conv_lhs => rw [show r + (i + 1) = (r + i - k + 1) + k by omega]
      rw [Nat.add_mod_right]

private theorem sumPrefixNat_rot_pointwise (g : ℕ → ℕ) {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
    sumPrefixNat (fun i => g (rotSeq v k r i)) k = sumPrefixNat (fun i => g (v i)) k := by
  have hsplit1 : sumPrefixNat (fun i => g (rotSeq v k r i)) k =
      sumPrefixNat (fun i => g (rotSeq v k r i)) (k - r) +
      sumPrefixNat (fun j => g (rotSeq v k r (k - r + j))) r := by
    have h := sumPrefixNat_add (fun i => g (rotSeq v k r i)) (k - r) r
    rwa [show k - r + r = k by omega] at h
  have hsplit2 : sumPrefixNat (fun i => g (v i)) k =
      sumPrefixNat (fun i => g (v i)) r +
      sumPrefixNat (fun j => g (v (r + j))) (k - r) := by
    have h := sumPrefixNat_add (fun i => g (v i)) r (k - r)
    rwa [show r + (k - r) = k by omega] at h
  have hpart1 : sumPrefixNat (fun i => g (rotSeq v k r i)) (k - r) =
      sumPrefixNat (fun j => g (v (r + j))) (k - r) := by
    apply sumPrefixNat_congr
    intro i hi; simp only [rotSeq]; rw [Nat.mod_eq_of_lt (by omega)]
  have hpart2 : sumPrefixNat (fun j => g (rotSeq v k r (k - r + j))) r =
      sumPrefixNat (fun i => g (v i)) r := by
    apply sumPrefixNat_congr
    intro j hj; simp only [rotSeq]
    rw [show r + (k - r + j) = j + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sumPrefixNat_rot_next_pair (g : ℕ → ℕ → ℕ) {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
    sumPrefixNat (fun i => g (rotSeq v k r i) (rotSeq v k r ((i + 1) % k))) k =
    sumPrefixNat (fun i => g (v i) (v ((i + 1) % k))) k := by
  let F : ℕ → ℕ := fun j => g (v j) (v ((j + 1) % k))
  have hcongr :
      sumPrefixNat (fun i => g (rotSeq v k r i) (rotSeq v k r ((i + 1) % k))) k =
      sumPrefixNat (fun i => F ((r + i) % k)) k := by
    apply sumPrefixNat_congr
    intro i hi; simp only [F, rotSeq]; rw [rot_next_mod_52 hr hi]
  rw [hcongr]
  have hsplit1 : sumPrefixNat (fun i => F ((r + i) % k)) k =
      sumPrefixNat (fun i => F ((r + i) % k)) (k - r) +
      sumPrefixNat (fun j => F ((r + (k - r + j)) % k)) r := by
    have h := sumPrefixNat_add (fun i => F ((r + i) % k)) (k - r) r
    rwa [show k - r + r = k by omega] at h
  have hsplit2 : sumPrefixNat F k =
      sumPrefixNat F r + sumPrefixNat (fun j => F (r + j)) (k - r) := by
    have h := sumPrefixNat_add F r (k - r)
    rwa [show r + (k - r) = k by omega] at h
  have hpart1 : sumPrefixNat (fun i => F ((r + i) % k)) (k - r) =
      sumPrefixNat (fun j => F (r + j)) (k - r) := by
    apply sumPrefixNat_congr
    intro i hi; rw [Nat.mod_eq_of_lt (by omega)]
  have hpart2 : sumPrefixNat (fun j => F ((r + (k - r + j)) % k)) r = sumPrefixNat F r := by
    apply sumPrefixNat_congr
    intro j hj
    rw [show r + (k - r + j) = j + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  change sumPrefixNat (fun i => F ((r + i) % k)) k = sumPrefixNat F k
  omega

private theorem countPrefix_eq_sumPrefixNat (f : ℕ → Bool) :
    ∀ n, countPrefix f n = sumPrefixNat (fun i => if f i then 1 else 0) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [countPrefix, sumPrefixNat, ih]

private theorem countPrefix_rot_next_pair (g : ℕ → ℕ → Bool) {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
    countPrefix (fun i => g (rotSeq v k r i) (rotSeq v k r ((i + 1) % k))) k =
    countPrefix (fun i => g (v i) (v ((i + 1) % k))) k := by
  rw [countPrefix_eq_sumPrefixNat, countPrefix_eq_sumPrefixNat]
  exact sumPrefixNat_rot_next_pair (fun a b => if g a b then 1 else 0) hr

private theorem stepW_recurrence_52 {q k i : ℕ} {v : ℕ → ℕ} (hi : i < k) :
    2 ^ v i * stepW q v k i = q * stepW q v k (i + 1) := by
  unfold stepW
  have hexp : k - i = (k - (i + 1)) + 1 := by omega
  rw [hexp, pow_succ, show qShiftSum v (i + 1) = qShiftSum v i + v i by rfl, pow_add]
  ring

private theorem sum_stepW_eq_cycNum_52 {q k : ℕ} {v : ℕ → ℕ} :
    ∀ n, n ≤ k → sumPrefixNat (stepW q v k) n = q ^ (k - n + 1) * cycNum q v n := by
  intro n
  induction n with
  | zero => intro _; simp [sumPrefixNat, cycNum]
  | succ n ih =>
    intro hnk
    have hprev := ih (by omega)
    have hexp1 : k - (n + 1) + 1 + 1 = k - n + 1 := by omega
    have hexp2 : k - (n + 1) + 1 = k - n := by omega
    simp only [sumPrefixNat, cycNum, stepW, Nat.mul_add]
    rw [hprev, ← mul_assoc, ← pow_succ, hexp1, hexp2, mul_comm (q ^ (k - n)) (2 ^ qShiftSum v n)]

private theorem blockShift_succ_left {v : ℕ → ℕ} {k : ℕ} :
    ∀ r i, blockShift v k (r + 1) i = v (i % k) + blockShift v k r ((i + 1) % k) := by
  intro r
  induction r with
  | zero =>
    intro i
    simp [blockShift, qShiftSum]
  | succ r ih =>
    intro i
    have h1 := ih i
    unfold blockShift at h1 ⊢
    simp only [qShiftSum] at h1 ⊢
    have hmod : ((i + 1) % k + r) % k = (i + (r + 1)) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + 1 + r = i + (r + 1) by omega]
    rw [hmod]
    omega

private theorem blockShift_zero_eq_per {v : ℕ → ℕ} {k r : ℕ} :
    blockShift v k r 0 = qShiftSum (fun t => v (t % k)) r := by
  unfold blockShift
  simp only [Nat.zero_add]

private theorem shiftedWeightSum_rec {q k : ℕ} {v : ℕ → ℕ} (hk : 1 ≤ k) (r : ℕ) :
    let vper : ℕ → ℕ := fun t => v (t % k)
    sumPrefixNat (fun i => 2 ^ blockShift v k (r + 1) i * stepW q v k i) k +
      q * 2 ^ qShiftSum vper r * q ^ k =
    q * sumPrefixNat (fun i => 2 ^ blockShift v k r i * stepW q v k i) k +
      q * 2 ^ qShiftSum vper r * 2 ^ qShiftSum v k := by
  intro vper
  have h1 :
      sumPrefixNat (fun i => 2 ^ blockShift v k (r + 1) i * stepW q v k i) k =
      sumPrefixNat (fun i => 2 ^ blockShift v k (r + 1) i * stepW q v k i) (k - 1) +
      2 ^ blockShift v k (r + 1) (k - 1) * stepW q v k (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => arg 2; rw [hk1]
    simp only [sumPrefixNat]
  have h2 :
      sumPrefixNat (fun i => 2 ^ blockShift v k r i * stepW q v k i) k =
      2 ^ blockShift v k r 0 * stepW q v k 0 +
      sumPrefixNat (fun j => 2 ^ blockShift v k r (1 + j) * stepW q v k (1 + j)) (k - 1) := by
    have h := sumPrefixNat_add (fun i => 2 ^ blockShift v k r i * stepW q v k i) 1 (k - 1)
    rw [show 1 + (k - 1) = k by omega] at h
    simpa [sumPrefixNat] using h
  have hmid :
      sumPrefixNat (fun i => 2 ^ blockShift v k (r + 1) i * stepW q v k i) (k - 1) =
      q * sumPrefixNat (fun j => 2 ^ blockShift v k r (1 + j) * stepW q v k (1 + j)) (k - 1) := by
    rw [sumPrefixNat_mul_left]
    apply sumPrefixNat_congr
    intro i hi
    rw [blockShift_succ_left r i, Nat.mod_eq_of_lt (by omega),
      show (i + 1) % k = 1 + i by rw [Nat.mod_eq_of_lt (by omega)]; omega, pow_add]
    have hstep := stepW_recurrence_52 (q := q) (v := v) (k := k) (i := i) (by omega)
    rw [show i + 1 = 1 + i by omega] at hstep
    calc 2 ^ v i * 2 ^ blockShift v k r (1 + i) * stepW q v k i
        = 2 ^ blockShift v k r (1 + i) * (2 ^ v i * stepW q v k i) := by ring
      _ = 2 ^ blockShift v k r (1 + i) * (q * stepW q v k (1 + i)) := by rw [hstep]
      _ = q * (2 ^ blockShift v k r (1 + i) * stepW q v k (1 + i)) := by ring
  have hlast :
      2 ^ blockShift v k (r + 1) (k - 1) * stepW q v k (k - 1) =
      q * 2 ^ qShiftSum vper r * 2 ^ qShiftSum v k := by
    rw [blockShift_succ_left r (k - 1), Nat.mod_eq_of_lt (by omega),
      show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self],
      blockShift_zero_eq_per, pow_add]
    have hstep := stepW_recurrence_52 (q := q) (v := v) (k := k) (i := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hstep
    have hWk : stepW q v k k = 2 ^ qShiftSum v k := by simp [stepW]
    rw [hWk] at hstep
    calc 2 ^ v (k - 1) * 2 ^ qShiftSum vper r * stepW q v k (k - 1)
        = 2 ^ qShiftSum vper r * (2 ^ v (k - 1) * stepW q v k (k - 1)) := by ring
      _ = 2 ^ qShiftSum vper r * (q * 2 ^ qShiftSum v k) := by rw [hstep]
      _ = q * 2 ^ qShiftSum vper r * 2 ^ qShiftSum v k := by ring
  have hW0 : stepW q v k 0 = q ^ k := by simp [stepW, qShiftSum]
  rw [h1, h2, hmid, hlast, blockShift_zero_eq_per, hW0]
  ring

private theorem shiftedWeightSum_closed_form {q k : ℕ} {v : ℕ → ℕ} (hk : 1 ≤ k) :
    ∀ r,
      let vper : ℕ → ℕ := fun t => v (t % k)
      sumPrefixNat (fun i => 2 ^ blockShift v k r i * stepW q v k i) k +
        q * cycNum q vper r * q ^ k =
      q ^ r * (q * cycNum q v k) + q * cycNum q vper r * 2 ^ qShiftSum v k := by
  intro r
  induction r with
  | zero =>
    dsimp only
    have h0 : sumPrefixNat (fun i => 2 ^ blockShift v k 0 i * stepW q v k i) k =
        q * cycNum q v k := by
      have hcongr : sumPrefixNat (fun i => 2 ^ blockShift v k 0 i * stepW q v k i) k =
          sumPrefixNat (stepW q v k) k := by
        apply sumPrefixNat_congr; intro i _; simp [blockShift, qShiftSum]
      rw [hcongr]
      have h := sum_stepW_eq_cycNum_52 (q := q) (v := v) (k := k) k le_rfl
      simpa [Nat.sub_self, pow_one] using h
    rw [h0]; simp [cycNum]
  | succ r ih =>
    dsimp only at ih ⊢
    have hrec := shiftedWeightSum_rec (q := q) (v := v) hk r
    dsimp only at hrec
    have hih_q := congrArg (fun x => q * x) ih
    simp only [cycNum]
    have hpow : q ^ (r + 1) = q * q ^ r := by rw [pow_succ]; ring
    rw [hpow]
    linarith

private theorem fluxR_balance_prefix {q k r : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hr : 1 ≤ r) :
    ∀ n,
      sumPrefixNat (fun i => 2 ^ blockShift v k r i * stepW q v k i) n + ascFluxR q v k r n =
      q ^ r * sumPrefixNat (stepW q v k) n + desFluxR q v k r n := by
  intro n
  induction n with
  | zero => simp [sumPrefixNat, ascFluxR, desFluxR]
  | succ n ih =>
    simp only [sumPrefixNat, ascFluxR, desFluxR, Nat.mul_add]
    rcases two_pow_lt_or_gt_odd_pow_52 (e := blockShift v k r n) hqodd hq3 hr with hlt | hgt
    · have hnot : ¬ (q ^ r < 2 ^ blockShift v k r n) := by omega
      simp only [hlt, hnot, ↓reduceIte, Nat.add_zero]
      have hsub : 2 ^ blockShift v k r n * stepW q v k n +
          (q ^ r - 2 ^ blockShift v k r n) * stepW q v k n = q ^ r * stepW q v k n := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hlt)]
      omega
    · have hnot : ¬ (2 ^ blockShift v k r n < q ^ r) := by omega
      simp only [hgt, hnot, ↓reduceIte, Nat.add_zero]
      have hsub : q ^ r * stepW q v k n +
          (2 ^ blockShift v k r n - q ^ r) * stepW q v k n =
          2 ^ blockShift v k r n * stepW q v k n := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hgt)]
      omega

/-! ### §0c. Compact `argmax` / `argmin` Rotation Helpers -/

private theorem qShiftSum_rot_before_52 {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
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

private theorem qShiftSum_rot_after_52 {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
    ∀ t, t ≤ r →
      qShiftSum (rotSeq v k r) (k - r + t) + qShiftSum v r = qShiftSum v k + qShiftSum v t := by
  intro t
  induction t with
  | zero =>
    intro _
    have h := qShiftSum_rot_before_52 (v := v) hr (k - r) le_rfl
    rw [show r + (k - r) = k by omega] at h
    simpa [qShiftSum] using h
  | succ t ih =>
    intro hle
    have h1 := ih (by omega)
    have hmod : (r + (k - r + t)) % k = t := by
      rw [show r + (k - r + t) = t + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [show k - r + (t + 1) = (k - r + t) + 1 by omega]
    simp only [qShiftSum, rotSeq, hmod]; omega

private theorem qShiftSum_rot_full_52 {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
    qShiftSum (rotSeq v k r) k = qShiftSum v k := by
  have h := qShiftSum_rot_after_52 (v := v) hr r le_rfl
  rw [show k - r + r = k by omega] at h
  omega

private theorem exists_argmax_lt_52 (W : ℕ → ℕ) :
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

private theorem exists_argmin_lt_52 (W : ℕ → ℕ) :
    ∀ k, 1 ≤ k → ∃ r < k, ∀ i < k, W r ≤ W i := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, by decide, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0; exact le_rfl
    · obtain ⟨r, hr, hmin⟩ := ih (by omega)
      by_cases hle : W r ≤ W k
      · refine ⟨r, by omega, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; exact hle
        · exact hmin i (by omega)
      · refine ⟨k, Nat.lt_succ_self k, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; exact le_rfl
        · have := hmin i (by omega); omega

private theorem rot_stepW_mul_52 {q k r i : ℕ} {v : ℕ → ℕ} (hr : r < k) (hi : i < k) :
    (i < k - r → stepW q (rotSeq v k r) k i * stepW q v k r = stepW q v k (r + i) * q ^ k) ∧
    (k - r ≤ i →
      stepW q (rotSeq v k r) k i * stepW q v k r = stepW q v k (i - (k - r)) * 2 ^ qShiftSum v k) := by
  constructor
  · intro hir
    have hs := qShiftSum_rot_before_52 (v := v) hr i (le_of_lt hir)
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
    have hs := qShiftSum_rot_after_52 (v := v) hr t (le_of_lt htr)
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

private theorem exists_argmax_rot_plus_52 {q k : ℕ} {v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hltD : q ^ k < 2 ^ qShiftSum v k) :
    ∃ r < k, ∀ i ≤ k, stepW q (rotSeq v k r) k i ≤ 2 ^ qShiftSum v k := by
  obtain ⟨r, hr, hmax⟩ := exists_argmax_lt_52 (stepW q v k) k hk
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = qShiftSum v k := qShiftSum_rot_full_52 hr
  have hWpos : 0 < stepW q v k r :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  refine ⟨r, hr, fun i hik => ?_⟩
  by_cases hik_eq : i = k
  · subst hik_eq; dsimp only [v'] at hS'; simp only [stepW, Nat.sub_self, pow_zero, mul_one, hS', le_rfl]
  · have hi : i < k := by omega
    obtain ⟨h1, h2⟩ := rot_stepW_mul_52 (q := q) (v := v) hr hi
    by_cases hir : i < k - r
    · have hle := Nat.mul_le_mul (hmax (r + i) (by omega)) (le_of_lt hltD)
      have hle' : stepW q v' k i * stepW q v k r ≤ 2 ^ qShiftSum v k * stepW q v k r := by
        rw [h1 hir, mul_comm (2 ^ qShiftSum v k)]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos
    · have hle := Nat.mul_le_mul_right (2 ^ qShiftSum v k) (hmax (i - (k - r)) (by omega))
      have hle' : stepW q v' k i * stepW q v k r ≤ 2 ^ qShiftSum v k * stepW q v k r := by
        rw [h2 (by omega), mul_comm (2 ^ qShiftSum v k)]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos

private theorem exists_argmin_rot_plus_52 {q k : ℕ} {v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hltD : q ^ k < 2 ^ qShiftSum v k) :
    ∃ r < k, ∀ i ≤ k, q ^ k ≤ stepW q (rotSeq v k r) k i := by
  obtain ⟨r, hr, hmin⟩ := exists_argmin_lt_52 (stepW q v k) k hk
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = qShiftSum v k := qShiftSum_rot_full_52 hr
  have hWpos : 0 < stepW q v k r :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  refine ⟨r, hr, fun i hik => ?_⟩
  by_cases hik_eq : i = k
  · subst hik_eq; dsimp only [v'] at hS'; simp only [stepW, Nat.sub_self, pow_zero, mul_one, hS']; exact le_of_lt hltD
  · have hi : i < k := by omega
    obtain ⟨h1, h2⟩ := rot_stepW_mul_52 (q := q) (v := v) hr hi
    by_cases hir : i < k - r
    · have hle := Nat.mul_le_mul_right (q ^ k) (hmin (r + i) (by omega))
      have hle' : q ^ k * stepW q v k r ≤ stepW q v' k i * stepW q v k r := by
        rw [h1 hir, mul_comm (q ^ k)]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos
    · have hle := Nat.mul_le_mul (hmin (i - (k - r)) (by omega)) (le_of_lt hltD)
      have hle' : q ^ k * stepW q v k r ≤ stepW q v' k i * stepW q v k r := by
        rw [h2 (by omega), mul_comm (q ^ k)]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos

private theorem exists_argmax_rot_minus_52 {q k : ℕ} {v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hltD : 2 ^ qShiftSum v k < q ^ k) :
    ∃ r < k, ∀ i ≤ k, stepW q (rotSeq v k r) k i ≤ q ^ k := by
  obtain ⟨r, hr, hmax⟩ := exists_argmax_lt_52 (stepW q v k) k hk
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = qShiftSum v k := qShiftSum_rot_full_52 hr
  have hWpos : 0 < stepW q v k r :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  refine ⟨r, hr, fun i hik => ?_⟩
  by_cases hik_eq : i = k
  · subst hik_eq; dsimp only [v'] at hS'; simp only [stepW, Nat.sub_self, pow_zero, mul_one, hS']; exact le_of_lt hltD
  · have hi : i < k := by omega
    obtain ⟨h1, h2⟩ := rot_stepW_mul_52 (q := q) (v := v) hr hi
    by_cases hir : i < k - r
    · have hle := Nat.mul_le_mul_right (q ^ k) (hmax (r + i) (by omega))
      have hle' : stepW q v' k i * stepW q v k r ≤ q ^ k * stepW q v k r := by
        rw [h1 hir, mul_comm (q ^ k)]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos
    · have hle := Nat.mul_le_mul (hmax (i - (k - r)) (by omega)) (le_of_lt hltD)
      have hle' : stepW q v' k i * stepW q v k r ≤ q ^ k * stepW q v k r := by
        rw [h2 (by omega), mul_comm (q ^ k)]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos

/-! ## §1. Universal All-`r` Multi-Step Weight-Shift Flux Conservation & Invariance -/

/-- **Theorem 1 (Universal All-`r` Multi-Step Weight-Shift Flux Conservation & Spectrum Invariance)**:
For ALL odd `q ≥ 3`, ALL `k ≥ 1`, ALL `v : ℕ → ℕ`, ALL `r : ℕ`, ALL rotations `rot < k`, and
ALL parameters `a, v₀, v₀₂, t`:
1. **Master All-`r` Flux Conservation (`1 ≤ r`)**:
   `desFluxR q v k r k + q * cycNum q (fun i => v (i % k)) r * q ^ k = ascFluxR q v k r k + q * cycNum q (fun i => v (i % k)) r * 2 ^ S`.
2. **Exact `r = 1` Recovery**: `ascFluxR q v k 1 k = ascFlux q v k k`, `desFluxR q v k 1 k = desFlux q v k k`,
   and `cycNum q (fun i => v (i % k)) 1 = 1`.
3. **Exact `r = 2` Pair Conservation (`2 ≤ k`)**: `cycNum q (fun i => v (i % k)) 2 = q + 2 ^ v 0` and
   `desFluxR q v k 2 k + q * (q + 2 ^ v 0) * q ^ k = ascFluxR q v k 2 k + q * (q + 2 ^ v 0) * 2 ^ S`.
4. **Universal Rotation Invariance**: `pairShiftEq`, `pairShiftGe`, `pairAscSpec`, `harmSpecPlus`,
   `exactAscSpec`, and `shiftPowExcess` are ALL strictly invariant under every cyclic rotation `rotSeq v k rot`! -/
theorem universal_all_r_multi_step_flux_conservation_and_pair_spectrum_invariance
    {q k r rot a v₀ v₀₂ t : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hrot : rot < k) :
    let vper : ℕ → ℕ := fun i => v (i % k)
    let S := qShiftSum v k
    (1 ≤ r →
      desFluxR q v k r k + q * cycNum q vper r * q ^ k =
      ascFluxR q v k r k + q * cycNum q vper r * 2 ^ S) ∧
    (ascFluxR q v k 1 k = ascFlux q v k k ∧
      desFluxR q v k 1 k = desFlux q v k k ∧
      cycNum q vper 1 = 1) ∧
    (2 ≤ k →
      cycNum q vper 2 = q + 2 ^ v 0 ∧
      desFluxR q v k 2 k + q * (q + 2 ^ v 0) * q ^ k =
      ascFluxR q v k 2 k + q * (q + 2 ^ v 0) * 2 ^ S) ∧
    (pairShiftEq (rotSeq v k rot) k a = pairShiftEq v k a ∧
      pairShiftGe (rotSeq v k rot) k a = pairShiftGe v k a ∧
      pairAscSpec v₀₂ (rotSeq v k rot) k = pairAscSpec v₀₂ v k ∧
      harmSpecPlus v₀ t (rotSeq v k rot) k = harmSpecPlus v₀ t v k ∧
      exactAscSpec v₀ (rotSeq v k rot) k = exactAscSpec v₀ v k ∧
      shiftPowExcess v₀ (rotSeq v k rot) k = shiftPowExcess v₀ v k) ∧
    (1 ≤ r → q ^ k < 2 ^ S → ∃ i < k, q ^ r < 2 ^ blockShift v k r i) ∧
    (1 ≤ r → 2 ^ S < q ^ k → ∃ i < k, 2 ^ blockShift v k r i < q ^ r) ∧
    (q = 3 → 3 ^ k < 2 ^ S → ∃ i < k, 5 ≤ v i + v ((i + 1) % k) + v ((i + 2) % k)) := by
  intro vper S
  have hcons : ∀ m, 1 ≤ m →
      desFluxR q v k m k + q * cycNum q vper m * q ^ k =
      ascFluxR q v k m k + q * cycNum q vper m * 2 ^ S := by
    intro m hm
    have hclosed := shiftedWeightSum_closed_form (q := q) (v := v) hk m
    have hbal := fluxR_balance_prefix (q := q) (v := v) (k := k) (r := m) hqodd hq3 hm k
    have hWsum : sumPrefixNat (stepW q v k) k = q * cycNum q v k := by
      have h := sum_stepW_eq_cycNum_52 (q := q) (v := v) (k := k) k le_rfl
      simpa [Nat.sub_self, pow_one] using h
    rw [hWsum] at hbal
    dsimp only [vper, S] at hclosed ⊢
    omega
  have hcyc_pos : ∀ m, 1 ≤ m → 0 < cycNum q vper m := by
    intro m hm
    cases m with
    | zero => omega
    | succ m =>
      simp only [cycNum]
      have : 0 < 2 ^ qShiftSum vper m := Nat.pow_pos (by decide)
      omega
  have hex_des : ∀ m n, 0 < desFluxR q v k m n → ∃ i < n, q ^ m < 2 ^ blockShift v k m i := by
    intro m n
    induction n with
    | zero => intro h; simp [desFluxR] at h
    | succ n ih =>
      intro h
      simp only [desFluxR] at h
      by_cases hgt : q ^ m < 2 ^ blockShift v k m n
      · exact ⟨n, Nat.lt_succ_self n, hgt⟩
      · simp only [hgt, ↓reduceIte, Nat.add_zero] at h
        obtain ⟨i, hi, hlt⟩ := ih h
        exact ⟨i, by omega, hlt⟩
  have hex_asc : ∀ m n, 0 < ascFluxR q v k m n → ∃ i < n, 2 ^ blockShift v k m i < q ^ m := by
    intro m n
    induction n with
    | zero => intro h; simp [ascFluxR] at h
    | succ n ih =>
      intro h
      simp only [ascFluxR] at h
      by_cases hlt : 2 ^ blockShift v k m n < q ^ m
      · exact ⟨n, Nat.lt_succ_self n, hlt⟩
      · simp only [hlt, ↓reduceIte, Nat.add_zero] at h
        obtain ⟨i, hi, hlt'⟩ := ih h
        exact ⟨i, by omega, hlt'⟩
  have hforce_plus : ∀ m, 1 ≤ m → q ^ k < 2 ^ S → ∃ i < k, q ^ m < 2 ^ blockShift v k m i := by
    intro m hm hlt
    have hcm := hcons m hm
    have hpos : 0 < q * cycNum q vper m := Nat.mul_pos (by omega) (hcyc_pos m hm)
    have hlt_mul : q * cycNum q vper m * q ^ k < q * cycNum q vper m * 2 ^ S :=
      Nat.mul_lt_mul_of_pos_left hlt hpos
    exact hex_des m k (by omega)
  refine ⟨hcons r, ?_, ?_, ?_, hforce_plus r, ?_, ?_⟩
  · have hblk1 : ∀ i < k, blockShift v k 1 i = v i := by
      intro i hi; simp [blockShift, qShiftSum, Nat.mod_eq_of_lt hi]
    have ha1 : ∀ n, n ≤ k → ascFluxR q v k 1 n = ascFlux q v k n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hnk
        simp only [ascFluxR, ascFlux, pow_one, ih (by omega), hblk1 n (by omega)]
    have hd1 : ∀ n, n ≤ k → desFluxR q v k 1 n = desFlux q v k n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hnk
        simp only [desFluxR, desFlux, pow_one, ih (by omega), hblk1 n (by omega)]
    exact ⟨ha1 k le_rfl, hd1 k le_rfl, by simp [cycNum, qShiftSum]⟩
  · intro hk2
    have hcyc2 : cycNum q vper 2 = q + 2 ^ v 0 := by
      simp [cycNum, qShiftSum, vper, Nat.zero_mod]
    have h2 := hcons 2 (by decide)
    rw [hcyc2] at h2
    exact ⟨hcyc2, h2⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact countPrefix_rot_next_pair (fun x y => decide (x + y = a)) hrot
    · exact countPrefix_rot_next_pair (fun x y => decide (a ≤ x + y)) hrot
    · exact sumPrefixNat_rot_next_pair
        (fun x y => if x + y ≤ v₀₂ then 2 ^ (v₀₂ + 1) - 2 ^ (x + y) else 0) hrot
    · exact sumPrefixNat_rot_pointwise
        (fun x => if v₀ < x then if x ≤ v₀ + t then 2 ^ t - 2 ^ (t - (x - v₀)) else 2 ^ t else 0)
        hrot
    · exact sumPrefixNat_rot_pointwise
        (fun x => if x ≤ v₀ then 2 ^ (v₀ + 1) - 2 ^ x else 0) hrot
    · exact sumPrefixNat_rot_pointwise (fun x => 2 ^ x - 2 ^ v₀) hrot
  · intro hr1 hlt
    have hcm := hcons r hr1
    have hpos : 0 < q * cycNum q vper r := Nat.mul_pos (by omega) (hcyc_pos r hr1)
    have hlt_mul : q * cycNum q vper r * 2 ^ S < q * cycNum q vper r * q ^ k :=
      Nat.mul_lt_mul_of_pos_left hlt hpos
    exact hex_asc r k (by omega)
  · intro hqeq hlt
    subst hqeq
    obtain ⟨i, hi, h3lt⟩ := hforce_plus 3 (by decide) hlt
    have hblk3 : blockShift v k 3 i = v i + v ((i + 1) % k) + v ((i + 2) % k) := by
      simp [blockShift, qShiftSum, Nat.mod_eq_of_lt hi]
    rw [hblk3] at h3lt
    refine ⟨i, hi, ?_⟩
    by_contra hle4
    have hpow : 2 ^ (v i + v ((i + 1) % k) + v ((i + 2) % k)) ≤ 2 ^ 4 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-! ## §2. Universal `2`-Step Pair-Spectrum Conservation Bounds & Consecutive-Pair Forcing -/

private theorem blockShift_two_eq {v : ℕ → ℕ} {k i : ℕ} (hi : i < k) :
    blockShift v k 2 i = v i + v ((i + 1) % k) := by
  simp [blockShift, qShiftSum, Nat.mod_eq_of_lt hi]

private theorem two_step_shifted_plus_identity {q v₀₂ k : ℕ} {v : ℕ → ℕ}
    (hk2 : 2 ≤ k) (hlo : 2 ^ v₀₂ < q ^ 2) :
    let d₁₂ := q ^ 2 - 2 ^ v₀₂
    let S := qShiftSum v k
    d₁₂ * (q * cycNum q v k) + q * (q + 2 ^ v 0) * 2 ^ S +
      sumPrefixNat (fun i => if v i + v ((i + 1) % k) < v₀₂ then
        (2 ^ v₀₂ - 2 ^ (v i + v ((i + 1) % k))) * stepW q v k i else 0) k =
    sumPrefixNat (fun i => if v₀₂ < v i + v ((i + 1) % k) then
      (2 ^ (v i + v ((i + 1) % k)) - 2 ^ v₀₂) * stepW q v k i else 0) k +
      q * (q + 2 ^ v 0) * q ^ k := by
  intro d₁₂ S
  have hclosed := shiftedWeightSum_closed_form (q := q) (v := v) (k := k) (by omega) 2
  dsimp only at hclosed
  have hcyc2 : cycNum q (fun t => v (t % k)) 2 = q + 2 ^ v 0 := by
    simp [cycNum, qShiftSum, Nat.zero_mod]
  rw [hcyc2] at hclosed
  have hWsum : sumPrefixNat (stepW q v k) k = q * cycNum q v k := by
    have h := sum_stepW_eq_cycNum_52 (q := q) (v := v) (k := k) k le_rfl
    simpa [Nat.sub_self, pow_one] using h
  have hpoint : ∀ n, n ≤ k →
      d₁₂ * sumPrefixNat (stepW q v k) n +
      sumPrefixNat (fun i => 2 ^ blockShift v k 2 i * stepW q v k i) n +
      sumPrefixNat (fun i => if v i + v ((i + 1) % k) < v₀₂ then
        (2 ^ v₀₂ - 2 ^ (v i + v ((i + 1) % k))) * stepW q v k i else 0) n =
      q ^ 2 * sumPrefixNat (stepW q v k) n +
      sumPrefixNat (fun i => if v₀₂ < v i + v ((i + 1) % k) then
        (2 ^ (v i + v ((i + 1) % k)) - 2 ^ v₀₂) * stepW q v k i else 0) n := by
    intro n
    induction n with
    | zero => intro _; simp [sumPrefixNat]
    | succ n ih =>
      intro hnk
      have hprev := ih (by omega)
      have hblk := blockShift_two_eq (v := v) (k := k) (i := n) (by omega)
      simp only [sumPrefixNat, Nat.mul_add, hblk]
      set s := v n + v ((n + 1) % k)
      have hqsplit : d₁₂ * stepW q v k n + 2 ^ v₀₂ * stepW q v k n = q ^ 2 * stepW q v k n := by
        dsimp only [d₁₂]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlo)]
      by_cases hgt : v₀₂ < s
      · have hnot : ¬ (s < v₀₂) := by omega
        simp only [hgt, hnot, ↓reduceIte, Nat.add_zero]
        have hpow : 2 ^ v₀₂ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
        have hsub : (2 ^ s - 2 ^ v₀₂) * stepW q v k n + 2 ^ v₀₂ * stepW q v k n =
            2 ^ s * stepW q v k n := by rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
        omega
      · by_cases hlt : s < v₀₂
        · simp only [hlt, hgt, ↓reduceIte, Nat.add_zero]
          have hpow : 2 ^ s ≤ 2 ^ v₀₂ := Nat.pow_le_pow_right (by decide) (le_of_lt hlt)
          have hsub : (2 ^ v₀₂ - 2 ^ s) * stepW q v k n + 2 ^ s * stepW q v k n =
              2 ^ v₀₂ * stepW q v k n := by rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
          omega
        · have heq : s = v₀₂ := by omega
          simp only [hlt, hgt, ↓reduceIte, Nat.add_zero]
          rw [heq]
          omega
  have hp := hpoint k le_rfl
  rw [hWsum] at hp
  dsimp only [S]
  omega

private theorem two_step_shifted_minus_identity {q v₀₂ k : ℕ} {v : ℕ → ℕ}
    (hk2 : 2 ≤ k) (hhi : q ^ 2 < 2 ^ (v₀₂ + 1)) :
    let d₂₂ := 2 ^ (v₀₂ + 1) - q ^ 2
    let S := qShiftSum v k
    d₂₂ * (q * cycNum q v k) + q * (q + 2 ^ v 0) * q ^ k +
      sumPrefixNat (fun i => if v₀₂ + 1 < v i + v ((i + 1) % k) then
        (2 ^ (v i + v ((i + 1) % k)) - 2 ^ (v₀₂ + 1)) * stepW q v k i else 0) k =
    sumPrefixNat (fun i => if v i + v ((i + 1) % k) ≤ v₀₂ then
      (2 ^ (v₀₂ + 1) - 2 ^ (v i + v ((i + 1) % k))) * stepW q v k i else 0) k +
      q * (q + 2 ^ v 0) * 2 ^ S := by
  intro d₂₂ S
  have hclosed := shiftedWeightSum_closed_form (q := q) (v := v) (k := k) (by omega) 2
  dsimp only at hclosed
  have hcyc2 : cycNum q (fun t => v (t % k)) 2 = q + 2 ^ v 0 := by
    simp [cycNum, qShiftSum, Nat.zero_mod]
  rw [hcyc2] at hclosed
  have hWsum : sumPrefixNat (stepW q v k) k = q * cycNum q v k := by
    have h := sum_stepW_eq_cycNum_52 (q := q) (v := v) (k := k) k le_rfl
    simpa [Nat.sub_self, pow_one] using h
  have hpoint : ∀ n, n ≤ k →
      d₂₂ * sumPrefixNat (stepW q v k) n + q ^ 2 * sumPrefixNat (stepW q v k) n +
      sumPrefixNat (fun i => if v₀₂ + 1 < v i + v ((i + 1) % k) then
        (2 ^ (v i + v ((i + 1) % k)) - 2 ^ (v₀₂ + 1)) * stepW q v k i else 0) n =
      sumPrefixNat (fun i => 2 ^ blockShift v k 2 i * stepW q v k i) n +
      sumPrefixNat (fun i => if v i + v ((i + 1) % k) ≤ v₀₂ then
        (2 ^ (v₀₂ + 1) - 2 ^ (v i + v ((i + 1) % k))) * stepW q v k i else 0) n := by
    intro n
    induction n with
    | zero => intro _; simp [sumPrefixNat]
    | succ n ih =>
      intro hnk
      have hprev := ih (by omega)
      have hblk := blockShift_two_eq (v := v) (k := k) (i := n) (by omega)
      simp only [sumPrefixNat, Nat.mul_add, hblk]
      set s := v n + v ((n + 1) % k)
      have hqsplit : d₂₂ * stepW q v k n + q ^ 2 * stepW q v k n =
          2 ^ (v₀₂ + 1) * stepW q v k n := by
        dsimp only [d₂₂]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hhi)]
      by_cases hle : s ≤ v₀₂
      · have hnot : ¬ (v₀₂ + 1 < s) := by omega
        simp only [hle, hnot, ↓reduceIte, Nat.add_zero]
        have hpow : 2 ^ s ≤ 2 ^ (v₀₂ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hsub : 2 ^ s * stepW q v k n + (2 ^ (v₀₂ + 1) - 2 ^ s) * stepW q v k n =
            2 ^ (v₀₂ + 1) * stepW q v k n := by rw [← Nat.add_mul, Nat.add_sub_of_le hpow]
        omega
      · by_cases hgt : v₀₂ + 1 < s
        · simp only [hgt, hle, ↓reduceIte, Nat.add_zero]
          have hpow : 2 ^ (v₀₂ + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
          have hsub : 2 ^ (v₀₂ + 1) * stepW q v k n + (2 ^ s - 2 ^ (v₀₂ + 1)) * stepW q v k n =
              2 ^ s * stepW q v k n := by rw [← Nat.add_mul, Nat.add_sub_of_le hpow]
          omega
        · have heq : s = v₀₂ + 1 := by omega
          simp only [hgt, hle, ↓reduceIte, Nat.add_zero]
          rw [heq]
          omega
  have hp := hpoint k le_rfl
  rw [hWsum] at hp
  dsimp only [S]
  omega

private theorem two_step_prefix_bound_plus {q v₀₂ k M : ℕ} {v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hk2 : 2 ≤ k) (hWle : ∀ i ≤ k, stepW q v k i ≤ M) :
    ∀ n, n ≤ k - 1 →
      2 * sumPrefixNat (fun i => if v₀₂ < v i + v ((i + 1) % k) then
        (2 ^ (v i + v ((i + 1) % k)) - 2 ^ v₀₂) * stepW q v k i else 0) n ≤
      q ^ 2 * (countPrefix (fun i => decide (v i + v ((i + 1) % k) = v₀₂ + 1)) n +
        2 * countPrefix (fun i => decide (v₀₂ + 2 ≤ v i + v ((i + 1) % k))) n) * M ∧
      (1 ≤ countPrefix (fun i => decide (v₀₂ + 2 ≤ v i + v ((i + 1) % k))) n →
        2 * sumPrefixNat (fun i => if v₀₂ < v i + v ((i + 1) % k) then
          (2 ^ (v i + v ((i + 1) % k)) - 2 ^ v₀₂) * stepW q v k i else 0) n <
        q ^ 2 * (countPrefix (fun i => decide (v i + v ((i + 1) % k) = v₀₂ + 1)) n +
          2 * countPrefix (fun i => decide (v₀₂ + 2 ≤ v i + v ((i + 1) % k))) n) * M) := by
  intro n
  induction n with
  | zero => intro _; simp [sumPrefixNat, countPrefix]
  | succ n ih =>
    intro hnk
    obtain ⟨ihle, ihlt⟩ := ih (by omega)
    have hmod : (n + 1) % k = n + 1 := Nat.mod_eq_of_lt (by omega)
    have hstep1 := stepW_recurrence_52 (q := q) (v := v) (k := k) (i := n) (by omega)
    have hstep2 := stepW_recurrence_52 (q := q) (v := v) (k := k) (i := n + 1) (by omega)
    have hstep12 : 2 ^ (v n + v (n + 1)) * stepW q v k n = q ^ 2 * stepW q v k (n + 2) := by
      calc 2 ^ (v n + v (n + 1)) * stepW q v k n
          = 2 ^ v (n + 1) * (2 ^ v n * stepW q v k n) := by rw [pow_add]; ring
        _ = 2 ^ v (n + 1) * (q * stepW q v k (n + 1)) := by rw [hstep1]
        _ = q * (2 ^ v (n + 1) * stepW q v k (n + 1)) := by ring
        _ = q * (q * stepW q v k (n + 2)) := by rw [hstep2]
        _ = q ^ 2 * stepW q v k (n + 2) := by ring
    have hW2 : stepW q v k (n + 2) ≤ M := hWle (n + 2) (by omega)
    have hWn_pos : 0 < stepW q v k n :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
    simp only [sumPrefixNat, countPrefix, hmod]
    set s := v n + v (n + 1)
    by_cases hgt : v₀₂ < s
    · simp only [hgt, ↓reduceIte]
      by_cases heq : s = v₀₂ + 1
      · have hnotge : ¬ (v₀₂ + 2 ≤ s) := by omega
        simp only [show decide (s = v₀₂ + 1) = true from decide_eq_true heq,
          show decide (v₀₂ + 2 ≤ s) = false from decide_eq_false hnotge,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hterm : 2 * ((2 ^ s - 2 ^ v₀₂) * stepW q v k n) = q ^ 2 * stepW q v k (n + 2) := by
          have h2 : 2 * (2 ^ s - 2 ^ v₀₂) = 2 ^ s := by rw [heq, pow_succ]; omega
          calc 2 * ((2 ^ s - 2 ^ v₀₂) * stepW q v k n)
              = (2 * (2 ^ s - 2 ^ v₀₂)) * stepW q v k n := by ring
            _ = 2 ^ s * stepW q v k n := by rw [h2]
            _ = q ^ 2 * stepW q v k (n + 2) := hstep12
        have hqle : q ^ 2 * stepW q v k (n + 2) ≤ q ^ 2 * M := Nat.mul_le_mul_left _ hW2
        have hmul :
            q ^ 2 * (countPrefix (fun i => decide (v i + v ((i + 1) % k) = v₀₂ + 1)) n + 1 +
              2 * countPrefix (fun i => decide (v₀₂ + 2 ≤ v i + v ((i + 1) % k))) n) * M =
            q ^ 2 * (countPrefix (fun i => decide (v i + v ((i + 1) % k) = v₀₂ + 1)) n +
              2 * countPrefix (fun i => decide (v₀₂ + 2 ≤ v i + v ((i + 1) % k))) n) * M +
              q ^ 2 * M := by ring
        rw [Nat.mul_add, hmul]
        exact ⟨by omega, fun hpos => by have := ihlt hpos; omega⟩
      · have hge2 : v₀₂ + 2 ≤ s := by omega
        simp only [show decide (s = v₀₂ + 1) = false from decide_eq_false heq,
          show decide (v₀₂ + 2 ≤ s) = true from decide_eq_true hge2,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hpow : 2 ^ v₀₂ < 2 ^ s := Nat.pow_lt_pow_right (by decide) hgt
        have hterm_lt : 2 * ((2 ^ s - 2 ^ v₀₂) * stepW q v k n) <
            2 * (q ^ 2 * stepW q v k (n + 2)) := by
          have h2v : 0 < 2 ^ v₀₂ := Nat.pow_pos (by decide)
          have h1 : (2 ^ s - 2 ^ v₀₂) * stepW q v k n < 2 ^ s * stepW q v k n :=
            Nat.mul_lt_mul_of_pos_right (by omega) hWn_pos
          omega
        have hqle : 2 * (q ^ 2 * stepW q v k (n + 2)) ≤ 2 * (q ^ 2 * M) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hW2)
        have hmul :
            q ^ 2 * (countPrefix (fun i => decide (v i + v ((i + 1) % k) = v₀₂ + 1)) n +
              2 * (countPrefix (fun i => decide (v₀₂ + 2 ≤ v i + v ((i + 1) % k))) n + 1)) * M =
            q ^ 2 * (countPrefix (fun i => decide (v i + v ((i + 1) % k) = v₀₂ + 1)) n +
              2 * countPrefix (fun i => decide (v₀₂ + 2 ≤ v i + v ((i + 1) % k))) n) * M +
              2 * (q ^ 2 * M) := by ring
        rw [Nat.mul_add, hmul]
        exact ⟨by omega, fun _ => by omega⟩
    · have hneq : s ≠ v₀₂ + 1 := by omega
      have hnotge : ¬ (v₀₂ + 2 ≤ s) := by omega
      simp only [hgt,
        show decide (s = v₀₂ + 1) = false from decide_eq_false hneq,
        show decide (v₀₂ + 2 ≤ s) = false from decide_eq_false hnotge,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ⟨ihle, ihlt⟩

private theorem two_step_pair_plus_branch {q v₀₂ c k : ℕ} {x v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hlo : 2 ^ v₀₂ < q ^ 2)
    (hc : 1 ≤ c) (hk2 : 2 ≤ k) (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    let d₁₂ := q ^ 2 - 2 ^ v₀₂
    let P₁ := pairShiftEq v k (v₀₂ + 1)
    let P₂ := pairShiftGe v k (v₀₂ + 2)
    ∃ r < k,
      2 * (d₁₂ * x r + q * c) * (2 ^ S - q ^ k) ≤ q * c * (P₁ + 2 * P₂) * 2 ^ S ∧
      (1 ≤ P₂ → 2 * (d₁₂ * x r + q * c) * (2 ^ S - q ^ k) < q * c * (P₁ + 2 * P₂) * 2 ^ S) ∧
      1 ≤ P₁ + P₂ := by
  intro S d₁₂ P₁ P₂
  have hk : 1 ≤ k := by omega
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc
  have hltD : q ^ k < 2 ^ S := hfund0.1
  obtain ⟨r, hr, hWle⟩ := exists_argmax_rot_plus_52 hq3 hk hltD
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = S := qShiftSum_rot_full_52 hr
  have hfund' : (2 ^ S - q ^ k) * x r = c * cycNum q v' k := hfund0.2 r hr
  have hP1 : pairShiftEq v' k (v₀₂ + 1) = P₁ :=
    countPrefix_rot_next_pair (fun a b => decide (a + b = v₀₂ + 1)) hr
  have hP2 : pairShiftGe v' k (v₀₂ + 2) = P₂ :=
    countPrefix_rot_next_pair (fun a b => decide (v₀₂ + 2 ≤ a + b)) hr
  have hid := two_step_shifted_plus_identity (q := q) (v₀₂ := v₀₂) (v := v') hk2 hlo
  dsimp only at hid
  rw [hS'] at hid
  obtain ⟨hpre_le, hpre_lt⟩ := two_step_prefix_bound_plus (q := q) (v₀₂ := v₀₂) (v := v')
    (M := 2 ^ S) hq3 hk2 hWle (k - 1) le_rfl
  -- Split full sum (k) = prefix (k - 1) + boundary term (k - 1)
  have hk1 : k = (k - 1) + 1 := by omega
  have hmod_last : (k - 1 + 1) % k = 0 := by rw [← hk1, Nat.mod_self]
  set s_last := v' (k - 1) + v' 0
  have hsum_split :
      sumPrefixNat (fun i => if v₀₂ < v' i + v' ((i + 1) % k) then
        (2 ^ (v' i + v' ((i + 1) % k)) - 2 ^ v₀₂) * stepW q v' k i else 0) k =
      sumPrefixNat (fun i => if v₀₂ < v' i + v' ((i + 1) % k) then
        (2 ^ (v' i + v' ((i + 1) % k)) - 2 ^ v₀₂) * stepW q v' k i else 0) (k - 1) +
      (if v₀₂ < s_last then (2 ^ s_last - 2 ^ v₀₂) * stepW q v' k (k - 1) else 0) := by
    conv_lhs => arg 2; rw [hk1]
    simp only [sumPrefixNat, hmod_last]
    rfl
  have hP1_split :
      P₁ = countPrefix (fun i => decide (v' i + v' ((i + 1) % k) = v₀₂ + 1)) (k - 1) +
        (if decide (s_last = v₀₂ + 1) then 1 else 0) := by
    rw [← hP1]; unfold pairShiftEq
    conv_lhs => arg 2; rw [hk1]
    simp only [countPrefix, hmod_last]
    rfl
  have hP2_split :
      P₂ = countPrefix (fun i => decide (v₀₂ + 2 ≤ v' i + v' ((i + 1) % k))) (k - 1) +
        (if decide (v₀₂ + 2 ≤ s_last) then 1 else 0) := by
    rw [← hP2]; unfold pairShiftGe
    conv_lhs => arg 2; rw [hk1]
    simp only [countPrefix, hmod_last]
    rfl
  -- Two-line algebraic miracle at the boundary term i = k - 1!
  have hW1_le : 2 ^ v' 0 * q ^ k ≤ q * 2 ^ S := by
    have hstep0 := stepW_recurrence_52 (q := q) (v := v') (k := k) (i := 0) hk
    have hW0 : stepW q v' k 0 = q ^ k := by simp [stepW, qShiftSum]
    rw [hW0, Nat.zero_add] at hstep0
    have hle1 := hWle 1 hk
    have := Nat.mul_le_mul_left q hle1
    dsimp only [S]
    omega
  have hstep_last : 2 ^ s_last * stepW q v' k (k - 1) = q * 2 ^ v' 0 * 2 ^ S := by
    have hstep := stepW_recurrence_52 (q := q) (v := v') (k := k) (i := k - 1) (by omega)
    rw [← hk1] at hstep
    have hWk : stepW q v' k k = 2 ^ S := by simp [stepW, hS']
    rw [hWk] at hstep
    calc 2 ^ s_last * stepW q v' k (k - 1)
        = 2 ^ v' 0 * (2 ^ v' (k - 1) * stepW q v' k (k - 1)) := by rw [pow_add]; ring
      _ = 2 ^ v' 0 * (q * 2 ^ S) := by rw [hstep]
      _ = q * 2 ^ v' 0 * 2 ^ S := by ring
  -- Combine prefix + boundary to bound 2 * (d₁₂ * (q * cycNum) + q^2 * D)
  have hqD_split :
      q * (q + 2 ^ v' 0) * 2 ^ S =
      q * (q + 2 ^ v' 0) * q ^ k + q ^ 2 * (2 ^ S - q ^ k) + q * 2 ^ v' 0 * (2 ^ S - q ^ k) := by
    have h1 : (2 ^ S - q ^ k) + q ^ k = 2 ^ S := Nat.sub_add_cancel (le_of_lt hltD)
    calc q * (q + 2 ^ v' 0) * 2 ^ S
        = q * (q + 2 ^ v' 0) * ((2 ^ S - q ^ k) + q ^ k) := by rw [h1]
      _ = q * (q + 2 ^ v' 0) * q ^ k + q ^ 2 * (2 ^ S - q ^ k) + q * 2 ^ v' 0 * (2 ^ S - q ^ k) := by
          ring
  have hbound_q :
      2 * (d₁₂ * (q * cycNum q v' k) + q ^ 2 * (2 ^ S - q ^ k)) ≤ q ^ 2 * (P₁ + 2 * P₂) * 2 ^ S ∧
      (1 ≤ P₂ →
        2 * (d₁₂ * (q * cycNum q v' k) + q ^ 2 * (2 ^ S - q ^ k)) < q ^ 2 * (P₁ + 2 * P₂) * 2 ^ S) := by
    have hD_expand : q * 2 ^ v' 0 * (2 ^ S - q ^ k) + q * 2 ^ v' 0 * q ^ k = q * 2 ^ v' 0 * 2 ^ S := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
    have h2v_lt : 2 ^ v' 0 * q ^ k < 2 ^ v' 0 * 2 ^ S :=
      Nat.mul_lt_mul_of_pos_left hltD (Nat.pow_pos (by decide))
    by_cases hgt : v₀₂ < s_last
    · by_cases heq : s_last = v₀₂ + 1
      · have hnotge : ¬ (v₀₂ + 2 ≤ s_last) := by omega
        rw [hsum_split] at hid
        simp only [hgt, ↓reduceIte] at hid
        simp only [show decide (s_last = v₀₂ + 1) = true from decide_eq_true heq,
          show decide (v₀₂ + 2 ≤ s_last) = false from decide_eq_false hnotge,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hP1_split hP2_split
        have hlast_eq : 2 * ((2 ^ s_last - 2 ^ v₀₂) * stepW q v' k (k - 1)) =
            q * 2 ^ v' 0 * 2 ^ S := by
          have h2 : 2 * (2 ^ s_last - 2 ^ v₀₂) = 2 ^ s_last := by rw [heq, pow_succ]; omega
          calc 2 * ((2 ^ s_last - 2 ^ v₀₂) * stepW q v' k (k - 1))
              = (2 * (2 ^ s_last - 2 ^ v₀₂)) * stepW q v' k (k - 1) := by ring
            _ = 2 ^ s_last * stepW q v' k (k - 1) := by rw [h2]
            _ = q * 2 ^ v' 0 * 2 ^ S := hstep_last
        -- Miracle: 2 * 2^{v' 0} * q^k < (q + 2^{v' 0}) * 2^S => q * 2^{v' 0} * 2^S < q^2 * 2^S + 2 * q * 2^{v' 0} * D
        have hmir : q * 2 ^ v' 0 * 2 ^ S < q ^ 2 * 2 ^ S + 2 * (q * 2 ^ v' 0 * (2 ^ S - q ^ k)) := by
          have hqW1 : q * (2 ^ v' 0 * q ^ k) ≤ q * (q * 2 ^ S) := Nat.mul_le_mul_left q hW1_le
          have hq2v : q * (2 ^ v' 0 * q ^ k) < q * (2 ^ v' 0 * 2 ^ S) :=
            Nat.mul_lt_mul_of_pos_left h2v_lt (by omega)
          have h1 : q * (q * 2 ^ S) = q ^ 2 * 2 ^ S := by ring
          have h2 : q * (2 ^ v' 0 * q ^ k) = q * 2 ^ v' 0 * q ^ k := by ring
          have h3 : q * (2 ^ v' 0 * 2 ^ S) = q * 2 ^ v' 0 * 2 ^ S := by ring
          omega
        have hrhs :
            q ^ 2 * (P₁ + 2 * P₂) * 2 ^ S =
            q ^ 2 * (countPrefix (fun i => decide (v' i + v' ((i + 1) % k) = v₀₂ + 1)) (k - 1) +
              2 * countPrefix (fun i => decide (v₀₂ + 2 ≤ v' i + v' ((i + 1) % k))) (k - 1)) * 2 ^ S +
            q ^ 2 * 2 ^ S := by rw [hP1_split, hP2_split]; ring
        rw [hrhs]
        dsimp only [d₁₂]
        exact ⟨by omega, fun _ => by omega⟩
      · have hge2 : v₀₂ + 2 ≤ s_last := by omega
        rw [hsum_split] at hid
        simp only [hgt, ↓reduceIte] at hid
        simp only [show decide (s_last = v₀₂ + 1) = false from decide_eq_false heq,
          show decide (v₀₂ + 2 ≤ s_last) = true from decide_eq_true hge2,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hP1_split hP2_split
        have hWn_pos : 0 < stepW q v' k (k - 1) :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
        have hpow : 2 ^ v₀₂ < 2 ^ s_last := Nat.pow_lt_pow_right (by decide) hgt
        have hlast_lt : 2 * ((2 ^ s_last - 2 ^ v₀₂) * stepW q v' k (k - 1)) <
            2 * (q * 2 ^ v' 0 * 2 ^ S) := by
          have h2v : 0 < 2 ^ v₀₂ := Nat.pow_pos (by decide)
          have h1 : (2 ^ s_last - 2 ^ v₀₂) * stepW q v' k (k - 1) <
              2 ^ s_last * stepW q v' k (k - 1) := Nat.mul_lt_mul_of_pos_right (by omega) hWn_pos
          omega
        have hmir : 2 * (q * 2 ^ v' 0 * 2 ^ S) ≤
            2 * (q ^ 2 * 2 ^ S) + 2 * (q * 2 ^ v' 0 * (2 ^ S - q ^ k)) := by
          have hqW1 : q * (2 ^ v' 0 * q ^ k) ≤ q * (q * 2 ^ S) := Nat.mul_le_mul_left q hW1_le
          have h1 : q * (q * 2 ^ S) = q ^ 2 * 2 ^ S := by ring
          have h2 : q * (2 ^ v' 0 * q ^ k) = q * 2 ^ v' 0 * q ^ k := by ring
          omega
        have hrhs :
            q ^ 2 * (P₁ + 2 * P₂) * 2 ^ S =
            q ^ 2 * (countPrefix (fun i => decide (v' i + v' ((i + 1) % k) = v₀₂ + 1)) (k - 1) +
              2 * countPrefix (fun i => decide (v₀₂ + 2 ≤ v' i + v' ((i + 1) % k))) (k - 1)) * 2 ^ S +
            2 * (q ^ 2 * 2 ^ S) := by rw [hP1_split, hP2_split]; ring
        rw [hrhs]
        dsimp only [d₁₂]
        exact ⟨by omega, fun _ => by omega⟩
    · have hneq : s_last ≠ v₀₂ + 1 := by omega
      have hnotge : ¬ (v₀₂ + 2 ≤ s_last) := by omega
      rw [hsum_split] at hid
      simp only [hgt, ↓reduceIte, Nat.add_zero] at hid
      simp only [show decide (s_last = v₀₂ + 1) = false from decide_eq_false hneq,
        show decide (v₀₂ + 2 ≤ s_last) = false from decide_eq_false hnotge,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hP1_split hP2_split
      rw [hP1_split, hP2_split]
      dsimp only [d₁₂]
      exact ⟨by omega, fun hpos => by have := hpre_lt hpos; omega⟩
  have hcancel_le : 2 * (d₁₂ * cycNum q v' k + q * (2 ^ S - q ^ k)) ≤ q * (P₁ + 2 * P₂) * 2 ^ S := by
    have hqle : q * (2 * (d₁₂ * cycNum q v' k + q * (2 ^ S - q ^ k))) ≤
        q * (q * (P₁ + 2 * P₂) * 2 ^ S) := by
      have h1 : q * (2 * (d₁₂ * cycNum q v' k + q * (2 ^ S - q ^ k))) =
          2 * (d₁₂ * (q * cycNum q v' k) + q ^ 2 * (2 ^ S - q ^ k)) := by ring
      have h2 : q * (q * (P₁ + 2 * P₂) * 2 ^ S) = q ^ 2 * (P₁ + 2 * P₂) * 2 ^ S := by ring
      rw [h1, h2]; exact hbound_q.1
    exact Nat.le_of_mul_le_mul_left hqle (by omega)
  have hcancel_lt : 1 ≤ P₂ →
      2 * (d₁₂ * cycNum q v' k + q * (2 ^ S - q ^ k)) < q * (P₁ + 2 * P₂) * 2 ^ S := by
    intro hP2pos
    have hqlt : q * (2 * (d₁₂ * cycNum q v' k + q * (2 ^ S - q ^ k))) <
        q * (q * (P₁ + 2 * P₂) * 2 ^ S) := by
      have h1 : q * (2 * (d₁₂ * cycNum q v' k + q * (2 ^ S - q ^ k))) =
          2 * (d₁₂ * (q * cycNum q v' k) + q ^ 2 * (2 ^ S - q ^ k)) := by ring
      have h2 : q * (q * (P₁ + 2 * P₂) * 2 ^ S) = q ^ 2 * (P₁ + 2 * P₂) * 2 ^ S := by ring
      rw [h1, h2]; exact hbound_q.2 hP2pos
    exact Nat.lt_of_mul_lt_mul_left hqlt
  have hmain_le : 2 * (d₁₂ * x r + q * c) * (2 ^ S - q ^ k) ≤ q * c * (P₁ + 2 * P₂) * 2 ^ S := by
    calc 2 * (d₁₂ * x r + q * c) * (2 ^ S - q ^ k)
        = 2 * (d₁₂ * ((2 ^ S - q ^ k) * x r) + q * c * (2 ^ S - q ^ k)) := by ring
      _ = 2 * (d₁₂ * (c * cycNum q v' k) + q * c * (2 ^ S - q ^ k)) := by rw [hfund']
      _ = c * (2 * (d₁₂ * cycNum q v' k + q * (2 ^ S - q ^ k))) := by ring
      _ ≤ c * (q * (P₁ + 2 * P₂) * 2 ^ S) := Nat.mul_le_mul_left c hcancel_le
      _ = q * c * (P₁ + 2 * P₂) * 2 ^ S := by ring
  have hmain_lt : 1 ≤ P₂ →
      2 * (d₁₂ * x r + q * c) * (2 ^ S - q ^ k) < q * c * (P₁ + 2 * P₂) * 2 ^ S := by
    intro hP2pos
    calc 2 * (d₁₂ * x r + q * c) * (2 ^ S - q ^ k)
        = c * (2 * (d₁₂ * cycNum q v' k + q * (2 ^ S - q ^ k))) := by
            calc 2 * (d₁₂ * x r + q * c) * (2 ^ S - q ^ k)
                = 2 * (d₁₂ * ((2 ^ S - q ^ k) * x r) + q * c * (2 ^ S - q ^ k)) := by ring
              _ = 2 * (d₁₂ * (c * cycNum q v' k) + q * c * (2 ^ S - q ^ k)) := by rw [hfund']
              _ = c * (2 * (d₁₂ * cycNum q v' k + q * (2 ^ S - q ^ k))) := by ring
      _ < c * (q * (P₁ + 2 * P₂) * 2 ^ S) := Nat.mul_lt_mul_of_pos_left (hcancel_lt hP2pos) (by omega)
      _ = q * c * (P₁ + 2 * P₂) * 2 ^ S := by ring
  have hPpos : 1 ≤ P₁ + P₂ := by
    by_contra h0
    have hP10 : P₁ = 0 := by omega
    have hP20 : P₂ = 0 := by omega
    rw [hP10, hP20] at hmain_le
    simp only [mul_zero, Nat.add_zero, zero_mul] at hmain_le
    have hpos : 0 < 2 * (d₁₂ * x r + q * c) * (2 ^ S - q ^ k) :=
      Nat.mul_pos (Nat.mul_pos (by decide) (by have : 0 < q * c := Nat.mul_pos (by omega) (by omega); omega))
        (by omega)
    omega
  exact ⟨r, hr, hmain_le, hmain_lt, hPpos⟩

private theorem two_step_pair_minus_branch {q v₀₂ c k : ℕ} {x v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hhi : q ^ 2 < 2 ^ (v₀₂ + 1))
    (hc : 1 ≤ c) (hk2 : 2 ≤ k) (hch : CycleMinusChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    let d₂₂ := 2 ^ (v₀₂ + 1) - q ^ 2
    let E₂ := pairAscSpec v₀₂ v k
    ∃ r < k,
      q * (d₂₂ * x r + (q + 2) * c) * (q ^ k - 2 ^ S) ≤ c * E₂ * q ^ k ∧
      1 ≤ E₂ := by
  intro S d₂₂ E₂
  have hk : 1 ≤ k := by omega
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.2 hc hk hch hcyc
  have hltD : 2 ^ S < q ^ k := hfund0.1
  obtain ⟨r, hr, hWle⟩ := exists_argmax_rot_minus_52 hq3 hk hltD
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = S := qShiftSum_rot_full_52 hr
  have hfund' : (q ^ k - 2 ^ S) * x r = c * cycNum q v' k := hfund0.2 r hr
  have hE2 : pairAscSpec v₀₂ v' k = E₂ :=
    sumPrefixNat_rot_next_pair
      (fun a b => if a + b ≤ v₀₂ then 2 ^ (v₀₂ + 1) - 2 ^ (a + b) else 0) hr
  have hid := two_step_shifted_minus_identity (q := q) (v₀₂ := v₀₂) (v := v') hk2 hhi
  dsimp only at hid
  rw [hS'] at hid
  have hspec_le :
      sumPrefixNat (fun i => if v' i + v' ((i + 1) % k) ≤ v₀₂ then
        (2 ^ (v₀₂ + 1) - 2 ^ (v' i + v' ((i + 1) % k))) * stepW q v' k i else 0) k ≤
      E₂ * q ^ k := by
    rw [← hE2]; unfold pairAscSpec
    rw [sumPrefixNat_mul_right]
    apply sumPrefixNat_le
    intro i hi
    by_cases hle : v' i + v' ((i + 1) % k) ≤ v₀₂
    · simp only [hle, ↓reduceIte]
      exact Nat.mul_le_mul_left _ (hWle i (le_of_lt hi))
    · simp only [hle, ↓reduceIte, zero_mul, le_rfl]
  have hv'0_ge1 : 1 ≤ v' 0 := by
    have hvr := (hch.2 r hr).1
    simpa [v', rotSeq, Nat.add_zero, Nat.mod_eq_of_lt hr] using hvr
  have h2v0 : 2 ≤ 2 ^ v' 0 := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ v' 0 := Nat.pow_le_pow_right (by decide) hv'0_ge1
  have hD_split : q * (q + 2 ^ v' 0) * q ^ k =
      q * (q + 2 ^ v' 0) * 2 ^ S + q * (q + 2 ^ v' 0) * (q ^ k - 2 ^ S) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hltD)]
  have hcore : q * (d₂₂ * cycNum q v' k + (q + 2) * (q ^ k - 2 ^ S)) ≤ E₂ * q ^ k := by
    have hmono : q * (q + 2) * (q ^ k - 2 ^ S) ≤ q * (q + 2 ^ v' 0) * (q ^ k - 2 ^ S) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q (by omega))
    have hlhs : q * (d₂₂ * cycNum q v' k + (q + 2) * (q ^ k - 2 ^ S)) =
        d₂₂ * (q * cycNum q v' k) + q * (q + 2) * (q ^ k - 2 ^ S) := by ring
    rw [hlhs]
    dsimp only [d₂₂]
    omega
  have hmain : q * (d₂₂ * x r + (q + 2) * c) * (q ^ k - 2 ^ S) ≤ c * E₂ * q ^ k := by
    calc q * (d₂₂ * x r + (q + 2) * c) * (q ^ k - 2 ^ S)
        = q * (d₂₂ * ((q ^ k - 2 ^ S) * x r) + (q + 2) * c * (q ^ k - 2 ^ S)) := by ring
      _ = q * (d₂₂ * (c * cycNum q v' k) + (q + 2) * c * (q ^ k - 2 ^ S)) := by rw [hfund']
      _ = c * (q * (d₂₂ * cycNum q v' k + (q + 2) * (q ^ k - 2 ^ S))) := by ring
      _ ≤ c * (E₂ * q ^ k) := Nat.mul_le_mul_left c hcore
      _ = c * E₂ * q ^ k := by ring
  have hEpos : 1 ≤ E₂ := by
    by_contra h0
    have hE0 : E₂ = 0 := by omega
    rw [hE0] at hmain
    simp only [mul_zero, zero_mul] at hmain
    have hpos : 0 < q * (d₂₂ * x r + (q + 2) * c) * (q ^ k - 2 ^ S) :=
      Nat.mul_pos (Nat.mul_pos (by omega)
        (by have : 0 < (q + 2) * c := Nat.mul_pos (by omega) (by omega); omega)) (by omega)
    omega
  exact ⟨r, hr, hmain, hEpos⟩

/-- **Theorem 2 (Universal `2`-Step Pair-Spectrum Conservation Bounds, Consecutive-Pair Forcing,
& Zero-Sieve `3x + 1` Pair-Spectrum Exclusions across ALL `q x ± c`, `k ≥ 2`)**:
For ALL odd `q ≥ 3` (`2 ^ v₀₂ < q ^ 2 < 2 ^ (v₀₂ + 1)`, `d₁₂ := q ^ 2 - 2 ^ v₀₂`, `d₂₂ := 2 ^ (v₀₂ + 1) - q ^ 2`),
ALL `c ≥ 1`, and ALL `k ≥ 2`:
1. **`q x + c`**: `∃ r < k, 2 * (d₁₂ * x r + q * c) * (2 ^ S - q ^ k) ≤ q * c * (P₁ + 2 * P₂) * 2 ^ S`
   (strict `<` whenever `1 ≤ P₂`), forcing `1 ≤ P₁ + P₂`!
2. **`q x - c`**: `∃ r < k, q * (d₂₂ * x r + (q + 2) * c) * (q ^ k - 2 ^ S) ≤ c * pairAscSpec v₀₂ v k * q ^ k`,
   forcing `1 ≤ pairAscSpec v₀₂ v k`!
3. **Zero-Sieve `3x + 1` Corollary (`k ≥ 2`, `∀ i < k, 1 < x i`)**:
   `1 ≤ P_4 + P_{≥5}`, **`20 * (2 ^ S - 3 ^ k) ≤ 3 * (P_4 + 2 * P_{≥5}) * 2 ^ S`**, and whenever
   `P_4 = 1 ∧ P_{≥5} = 0`, **`17 * 2 ^ S ≤ 20 * 3 ^ k`** for ALL `k ≥ 2`! -/
theorem universal_two_step_pair_spectrum_conservation_bounds_and_pair_forcing
    {q v₀₂ c k : ℕ} {x v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hlo : 2 ^ v₀₂ < q ^ 2) (hhi : q ^ 2 < 2 ^ (v₀₂ + 1))
    (hc : 1 ≤ c) (hk2 : 2 ≤ k) :
    let S := qShiftSum v k
    let d₁₂ := q ^ 2 - 2 ^ v₀₂
    let d₂₂ := 2 ^ (v₀₂ + 1) - q ^ 2
    let P₁ := pairShiftEq v k (v₀₂ + 1)
    let P₂ := pairShiftGe v k (v₀₂ + 2)
    let E₂ := pairAscSpec v₀₂ v k
    (CyclePlusChain q c x v k → x k = x 0 →
      ∃ r < k,
        2 * (d₁₂ * x r + q * c) * (2 ^ S - q ^ k) ≤ q * c * (P₁ + 2 * P₂) * 2 ^ S ∧
        (1 ≤ P₂ → 2 * (d₁₂ * x r + q * c) * (2 ^ S - q ^ k) < q * c * (P₁ + 2 * P₂) * 2 ^ S) ∧
        1 ≤ P₁ + P₂) ∧
    (CycleMinusChain q c x v k → x k = x 0 →
      ∃ r < k,
        q * (d₂₂ * x r + (q + 2) * c) * (q ^ k - 2 ^ S) ≤ c * E₂ * q ^ k ∧
        1 ≤ E₂) ∧
    (q = 3 → v₀₂ = 3 → c = 1 → CyclePlusChain 3 1 x v k → x k = x 0 →
      (∀ i < k, 1 < x i) →
      1 ≤ pairShiftEq v k 4 + pairShiftGe v k 5 ∧
      20 * (2 ^ S - 3 ^ k) ≤ 3 * (pairShiftEq v k 4 + 2 * pairShiftGe v k 5) * 2 ^ S ∧
      (pairShiftEq v k 4 = 1 → pairShiftGe v k 5 = 0 → 17 * 2 ^ S ≤ 20 * 3 ^ k)) := by
  refine ⟨fun hch hcyc => two_step_pair_plus_branch hq3 hlo hc hk2 hch hcyc,
    fun hch hcyc => two_step_pair_minus_branch hq3 hhi hc hk2 hch hcyc, ?_⟩
  intro hqeq hv02 hceq hch hcyc hgt1
  subst hqeq hv02 hceq
  have hk : 1 ≤ k := by omega
  have hge7 : ∀ i < k, 7 ≤ x i :=
    collatz_zero_sieve_min_ge_seven_and_small_period_kills_1_2_3_4_6_7.1 hk hch hcyc hgt1
  obtain ⟨r, hr, hle, _, hPpos⟩ :=
    two_step_pair_plus_branch (q := 3) (v₀₂ := 3) (c := 1) (k := k) (x := x) (v := v)
      (by decide) (by decide) (by decide) hk2 hch hcyc
  have hd : 3 ^ 2 - 2 ^ 3 = 1 := by decide
  rw [hd] at hle
  have hxr7 : 7 ≤ x r := hge7 r hr
  have h20 : 20 * (2 ^ qShiftSum v k - 3 ^ k) ≤
      3 * (pairShiftEq v k 4 + 2 * pairShiftGe v k 5) * 2 ^ qShiftSum v k := by
    have h1 : 20 * (2 ^ qShiftSum v k - 3 ^ k) ≤ 2 * (1 * x r + 3 * 1) * (2 ^ qShiftSum v k - 3 ^ k) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 3 * 1 * (pairShiftEq v k (3 + 1) + 2 * pairShiftGe v k (3 + 2)) * 2 ^ qShiftSum v k =
        3 * (pairShiftEq v k 4 + 2 * pairShiftGe v k 5) * 2 ^ qShiftSum v k := by rfl
    rw [h2] at hle
    exact le_trans h1 hle
  refine ⟨hPpos, h20, ?_⟩
  intro hP4 hP5
  rw [hP4, hP5] at h20
  have hltD : 3 ^ k < 2 ^ qShiftSum v k :=
    (exact_fundamental_cycle_equation_plus_and_minus.1 (by decide) hk hch hcyc).1
  have hexp : 20 * (2 ^ qShiftSum v k - 3 ^ k) + 20 * 3 ^ k = 20 * 2 ^ qShiftSum v k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
  omega

/-! ## §3. Universal All-`t` Harmonic Descent-Spectrum, Exact Ascent-Spectrum, & Peak-Valley Coupling -/

private theorem one_step_shifted_plus_identity_52 {q v₀ k : ℕ} {v : ℕ → ℕ}
    (hlo : 2 ^ v₀ < q) :
    let d₁ := q - 2 ^ v₀
    let S := qShiftSum v k
    d₁ * (q * cycNum q v k) + q * 2 ^ S +
      sumPrefixNat (fun i => if v i < v₀ then (2 ^ v₀ - 2 ^ v i) * stepW q v k i else 0) k =
    sumPrefixNat (fun i => if v₀ < v i then (2 ^ v i - 2 ^ v₀) * stepW q v k i else 0) k +
      q * q ^ k := by
  intro d₁ S
  have hWsum : sumPrefixNat (stepW q v k) k = q * cycNum q v k := by
    have h := sum_stepW_eq_cycNum_52 (q := q) (v := v) (k := k) k le_rfl
    simpa [Nat.sub_self, pow_one] using h
  have hstep : ∀ n, n ≤ k →
      d₁ * sumPrefixNat (stepW q v k) n + q * stepW q v k n +
      sumPrefixNat (fun i => if v i < v₀ then (2 ^ v₀ - 2 ^ v i) * stepW q v k i else 0) n =
      sumPrefixNat (fun i => if v₀ < v i then (2 ^ v i - 2 ^ v₀) * stepW q v k i else 0) n +
      q * stepW q v k 0 := by
    intro n
    induction n with
    | zero => intro _; simp [sumPrefixNat]
    | succ n ih =>
      intro hnk
      have hprev := ih (by omega)
      have hrec := stepW_recurrence_52 (q := q) (v := v) (k := k) (i := n) (by omega)
      simp only [sumPrefixNat, Nat.mul_add]
      have hqsplit : d₁ * stepW q v k n + 2 ^ v₀ * stepW q v k n = q * stepW q v k n := by
        dsimp only [d₁]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlo)]
      by_cases hgt : v₀ < v n
      · have hnot : ¬ (v n < v₀) := by omega
        simp only [hgt, hnot, ↓reduceIte, Nat.add_zero]
        have hpow : 2 ^ v₀ ≤ 2 ^ v n := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
        have hsub : (2 ^ v n - 2 ^ v₀) * stepW q v k n + 2 ^ v₀ * stepW q v k n =
            2 ^ v n * stepW q v k n := by rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
        omega
      · by_cases hlt : v n < v₀
        · simp only [hlt, hgt, ↓reduceIte, Nat.add_zero]
          have hpow : 2 ^ v n ≤ 2 ^ v₀ := Nat.pow_le_pow_right (by decide) (le_of_lt hlt)
          have hsub : (2 ^ v₀ - 2 ^ v n) * stepW q v k n + 2 ^ v n * stepW q v k n =
              2 ^ v₀ * stepW q v k n := by rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
          omega
        · have heq : v n = v₀ := by omega
          simp only [hlt, hgt, ↓reduceIte, Nat.add_zero]
          rw [heq] at hrec; omega
  have hp := hstep k le_rfl
  have hW0 : stepW q v k 0 = q ^ k := by simp [stepW, qShiftSum]
  have hWk : stepW q v k k = 2 ^ S := by simp [stepW, S]
  rw [hWsum, hW0, hWk] at hp
  exact hp

private theorem one_step_shifted_minus_identity_52 {q v₀ k : ℕ} {v : ℕ → ℕ}
    (hhi : q < 2 ^ (v₀ + 1)) :
    let d₂ := 2 ^ (v₀ + 1) - q
    let S := qShiftSum v k
    d₂ * (q * cycNum q v k) + q * q ^ k +
      sumPrefixNat (fun i => if v₀ + 1 < v i then (2 ^ v i - 2 ^ (v₀ + 1)) * stepW q v k i else 0) k =
    sumPrefixNat (fun i => if v i ≤ v₀ then (2 ^ (v₀ + 1) - 2 ^ v i) * stepW q v k i else 0) k +
      q * 2 ^ S := by
  intro d₂ S
  have hWsum : sumPrefixNat (stepW q v k) k = q * cycNum q v k := by
    have h := sum_stepW_eq_cycNum_52 (q := q) (v := v) (k := k) k le_rfl
    simpa [Nat.sub_self, pow_one] using h
  have hstep : ∀ n, n ≤ k →
      d₂ * sumPrefixNat (stepW q v k) n + q * stepW q v k 0 +
      sumPrefixNat (fun i => if v₀ + 1 < v i then (2 ^ v i - 2 ^ (v₀ + 1)) * stepW q v k i else 0) n =
      sumPrefixNat (fun i => if v i ≤ v₀ then (2 ^ (v₀ + 1) - 2 ^ v i) * stepW q v k i else 0) n +
      q * stepW q v k n := by
    intro n
    induction n with
    | zero => intro _; simp [sumPrefixNat]
    | succ n ih =>
      intro hnk
      have hprev := ih (by omega)
      have hrec := stepW_recurrence_52 (q := q) (v := v) (k := k) (i := n) (by omega)
      simp only [sumPrefixNat, Nat.mul_add]
      have hqsplit : d₂ * stepW q v k n + q * stepW q v k n = 2 ^ (v₀ + 1) * stepW q v k n := by
        dsimp only [d₂]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hhi)]
      by_cases hle : v n ≤ v₀
      · have hnot : ¬ (v₀ + 1 < v n) := by omega
        simp only [hle, hnot, ↓reduceIte, Nat.add_zero]
        have hpow : 2 ^ v n ≤ 2 ^ (v₀ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hsub : (2 ^ (v₀ + 1) - 2 ^ v n) * stepW q v k n + 2 ^ v n * stepW q v k n =
            2 ^ (v₀ + 1) * stepW q v k n := by rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
        omega
      · by_cases hgt : v₀ + 1 < v n
        · simp only [hgt, hle, ↓reduceIte, Nat.add_zero]
          have hpow : 2 ^ (v₀ + 1) ≤ 2 ^ v n := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
          have hsub : (2 ^ v n - 2 ^ (v₀ + 1)) * stepW q v k n + 2 ^ (v₀ + 1) * stepW q v k n =
              2 ^ v n * stepW q v k n := by rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
          omega
        · have heq : v n = v₀ + 1 := by omega
          simp only [hgt, hle, ↓reduceIte, Nat.add_zero]
          rw [heq] at hrec; omega
  have hp := hstep k le_rfl
  have hW0 : stepW q v k 0 = q ^ k := by simp [stepW, qShiftSum]
  have hWk : stepW q v k k = 2 ^ S := by simp [stepW, S]
  rw [hWsum, hW0, hWk] at hp
  exact hp

private theorem harmSpecPlus_bound_prefix {q v₀ t k M : ℕ} {v : ℕ → ℕ}
    (hq : 1 ≤ q) (hWle : ∀ i ≤ k, stepW q v k i ≤ M) :
    ∀ n, n ≤ k →
      2 ^ t * sumPrefixNat (fun i => if v₀ < v i then (2 ^ v i - 2 ^ v₀) * stepW q v k i else 0) n ≤
      q * harmSpecPlus v₀ t v n * M ∧
      (1 ≤ countShiftGe v (v₀ + t + 1) n →
        2 ^ t * sumPrefixNat (fun i => if v₀ < v i then (2 ^ v i - 2 ^ v₀) * stepW q v k i else 0) n <
        q * harmSpecPlus v₀ t v n * M) := by
  intro n
  induction n with
  | zero => intro _; simp [sumPrefixNat, harmSpecPlus, countShiftGe, countPrefix]
  | succ n ih =>
    intro hnk
    obtain ⟨ihle, ihlt⟩ := ih (by omega)
    have hrec := stepW_recurrence_52 (q := q) (v := v) (k := k) (i := n) (by omega)
    have hW1 : stepW q v k (n + 1) ≤ M := hWle (n + 1) hnk
    have hWn_pos : 0 < stepW q v k n :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
    unfold harmSpecPlus at ihle ihlt ⊢
    unfold countShiftGe at ihlt ⊢
    simp only [sumPrefixNat, countPrefix]
    by_cases hgt : v₀ < v n
    · simp only [hgt, ↓reduceIte]
      by_cases hle : v n ≤ v₀ + t
      · have hnot : ¬ (v₀ + t + 1 ≤ v n) := by omega
        simp only [hle, show decide (v₀ + t + 1 ≤ v n) = false from decide_eq_false hnot,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hcoef : 2 ^ t * (2 ^ v n - 2 ^ v₀) = (2 ^ t - 2 ^ (t - (v n - v₀))) * 2 ^ v n := by
          have hexp1 : t + v₀ = (t - (v n - v₀)) + v n := by omega
          have hpow1 : 2 ^ v₀ ≤ 2 ^ v n := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
          have hpow2 : 2 ^ (t - (v n - v₀)) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
          have hL : 2 ^ t * (2 ^ v n - 2 ^ v₀) + 2 ^ t * 2 ^ v₀ = 2 ^ t * 2 ^ v n := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hpow1]
          have hR : (2 ^ t - 2 ^ (t - (v n - v₀))) * 2 ^ v n + 2 ^ (t - (v n - v₀)) * 2 ^ v n =
              2 ^ t * 2 ^ v n := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hpow2]
          have heqpow : 2 ^ t * 2 ^ v₀ = 2 ^ (t - (v n - v₀)) * 2 ^ v n := by
            rw [← pow_add, ← pow_add, hexp1]
          omega
        have hterm : 2 ^ t * ((2 ^ v n - 2 ^ v₀) * stepW q v k n) ≤
            q * (2 ^ t - 2 ^ (t - (v n - v₀))) * M := by
          calc 2 ^ t * ((2 ^ v n - 2 ^ v₀) * stepW q v k n)
              = (2 ^ t * (2 ^ v n - 2 ^ v₀)) * stepW q v k n := by ring
            _ = (2 ^ t - 2 ^ (t - (v n - v₀))) * (2 ^ v n * stepW q v k n) := by
                rw [hcoef, mul_assoc]
            _ = (2 ^ t - 2 ^ (t - (v n - v₀))) * (q * stepW q v k (n + 1)) := by rw [hrec]
            _ = q * (2 ^ t - 2 ^ (t - (v n - v₀))) * stepW q v k (n + 1) := by ring
            _ ≤ q * (2 ^ t - 2 ^ (t - (v n - v₀))) * M := Nat.mul_le_mul_left _ hW1
        have hmul :
            q * (sumPrefixNat (fun i => if v₀ < v i then
              if v i ≤ v₀ + t then 2 ^ t - 2 ^ (t - (v i - v₀)) else 2 ^ t else 0) n +
              (2 ^ t - 2 ^ (t - (v n - v₀)))) * M =
            q * sumPrefixNat (fun i => if v₀ < v i then
              if v i ≤ v₀ + t then 2 ^ t - 2 ^ (t - (v i - v₀)) else 2 ^ t else 0) n * M +
            q * (2 ^ t - 2 ^ (t - (v n - v₀))) * M := by ring
        rw [Nat.mul_add, hmul]
        exact ⟨by omega, fun hpos => by have := ihlt hpos; omega⟩
      · have hge : v₀ + t + 1 ≤ v n := by omega
        simp only [hle, show decide (v₀ + t + 1 ≤ v n) = true from decide_eq_true hge,
          ↓reduceIte]
        have hpow : 2 ^ v₀ < 2 ^ v n := Nat.pow_lt_pow_right (by decide) hgt
        have hterm_lt : 2 ^ t * ((2 ^ v n - 2 ^ v₀) * stepW q v k n) < q * 2 ^ t * M := by
          have h2v0 : 0 < 2 ^ v₀ := Nat.pow_pos (by decide)
          have h1 : (2 ^ v n - 2 ^ v₀) * stepW q v k n < 2 ^ v n * stepW q v k n :=
            Nat.mul_lt_mul_of_pos_right (by omega) hWn_pos
          have h2 : 2 ^ t * ((2 ^ v n - 2 ^ v₀) * stepW q v k n) <
              2 ^ t * (2 ^ v n * stepW q v k n) :=
            Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide))
          have h3 : 2 ^ t * (2 ^ v n * stepW q v k n) ≤ q * 2 ^ t * M := by
            rw [hrec]
            calc 2 ^ t * (q * stepW q v k (n + 1))
                = q * 2 ^ t * stepW q v k (n + 1) := by ring
              _ ≤ q * 2 ^ t * M := Nat.mul_le_mul_left _ hW1
          omega
        have hmul :
            q * (sumPrefixNat (fun i => if v₀ < v i then
              if v i ≤ v₀ + t then 2 ^ t - 2 ^ (t - (v i - v₀)) else 2 ^ t else 0) n +
              2 ^ t) * M =
            q * sumPrefixNat (fun i => if v₀ < v i then
              if v i ≤ v₀ + t then 2 ^ t - 2 ^ (t - (v i - v₀)) else 2 ^ t else 0) n * M +
            q * 2 ^ t * M := by ring
        rw [Nat.mul_add, hmul]
        exact ⟨by omega, fun _ => by omega⟩
    · have hnot : ¬ (v₀ + t + 1 ≤ v n) := by omega
      simp only [hgt, show decide (v₀ + t + 1 ≤ v n) = false from decide_eq_false hnot,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ⟨ihle, ihlt⟩

private theorem harmSpecPlus_t3_decomp (v₀ : ℕ) (v : ℕ → ℕ) :
    ∀ n,
      harmSpecPlus v₀ 3 v n =
      4 * countShiftEq v (v₀ + 1) n + 6 * countShiftEq v (v₀ + 2) n +
      7 * countShiftEq v (v₀ + 3) n + 8 * countShiftGe v (v₀ + 4) n := by
  intro n
  induction n with
  | zero => simp [harmSpecPlus, countShiftEq, countShiftGe, sumPrefixNat, countPrefix]
  | succ n ih =>
    unfold harmSpecPlus countShiftEq countShiftGe at ih ⊢
    simp only [sumPrefixNat, countPrefix]
    by_cases h1 : v n = v₀ + 1
    · have hlt : v₀ < v n := by omega
      have hle : v n ≤ v₀ + 3 := by omega
      have h2 : v n ≠ v₀ + 2 := by omega
      have h3 : v n ≠ v₀ + 3 := by omega
      have h4 : ¬ (v₀ + 4 ≤ v n) := by omega
      have hval : 2 ^ 3 - 2 ^ (3 - (v n - v₀)) = 4 := by rw [h1, show v₀ + 1 - v₀ = 1 by omega]; decide
      simp only [hlt, hle, ↓reduceIte, hval,
        show decide (v n = v₀ + 1) = true from decide_eq_true h1,
        show decide (v n = v₀ + 2) = false from decide_eq_false h2,
        show decide (v n = v₀ + 3) = false from decide_eq_false h3,
        show decide (v₀ + 4 ≤ v n) = false from decide_eq_false h4,
        Bool.false_eq_true, Nat.add_zero]
      omega
    · by_cases h2 : v n = v₀ + 2
      · have hlt : v₀ < v n := by omega
        have hle : v n ≤ v₀ + 3 := by omega
        have h3 : v n ≠ v₀ + 3 := by omega
        have h4 : ¬ (v₀ + 4 ≤ v n) := by omega
        have hval : 2 ^ 3 - 2 ^ (3 - (v n - v₀)) = 6 := by rw [h2, show v₀ + 2 - v₀ = 2 by omega]; decide
        simp only [hlt, hle, ↓reduceIte, hval,
          show decide (v n = v₀ + 1) = false from decide_eq_false h1,
          show decide (v n = v₀ + 2) = true from decide_eq_true h2,
          show decide (v n = v₀ + 3) = false from decide_eq_false h3,
          show decide (v₀ + 4 ≤ v n) = false from decide_eq_false h4,
          Bool.false_eq_true, Nat.add_zero]
        omega
      · by_cases h3 : v n = v₀ + 3
        · have hlt : v₀ < v n := by omega
          have hle : v n ≤ v₀ + 3 := by omega
          have h4 : ¬ (v₀ + 4 ≤ v n) := by omega
          have hval : 2 ^ 3 - 2 ^ (3 - (v n - v₀)) = 7 := by rw [h3, show v₀ + 3 - v₀ = 3 by omega]; decide
          simp only [hlt, hle, ↓reduceIte, hval,
            show decide (v n = v₀ + 1) = false from decide_eq_false h1,
            show decide (v n = v₀ + 2) = false from decide_eq_false h2,
            show decide (v n = v₀ + 3) = true from decide_eq_true h3,
            show decide (v₀ + 4 ≤ v n) = false from decide_eq_false h4,
            Bool.false_eq_true, Nat.add_zero]
          omega
        · by_cases h4 : v₀ + 4 ≤ v n
          · have hlt : v₀ < v n := by omega
            have hnotle : ¬ (v n ≤ v₀ + 3) := by omega
            simp only [hlt, hnotle, ↓reduceIte,
              show decide (v n = v₀ + 1) = false from decide_eq_false h1,
              show decide (v n = v₀ + 2) = false from decide_eq_false h2,
              show decide (v n = v₀ + 3) = false from decide_eq_false h3,
              show decide (v₀ + 4 ≤ v n) = true from decide_eq_true h4,
              Bool.false_eq_true, Nat.add_zero]
            omega
          · have hnotlt : ¬ (v₀ < v n) := by omega
            simp only [hnotlt, ↓reduceIte,
              show decide (v n = v₀ + 1) = false from decide_eq_false h1,
              show decide (v n = v₀ + 2) = false from decide_eq_false h2,
              show decide (v n = v₀ + 3) = false from decide_eq_false h3,
              show decide (v₀ + 4 ≤ v n) = false from decide_eq_false h4,
              Bool.false_eq_true, Nat.add_zero]
            exact ih

private theorem harmSpecPlus_t2_decomp (v₀ : ℕ) (v : ℕ → ℕ) :
    ∀ n,
      harmSpecPlus v₀ 2 v n =
      2 * countShiftEq v (v₀ + 1) n + 3 * countShiftEq v (v₀ + 2) n +
      4 * countShiftGe v (v₀ + 3) n := by
  intro n
  induction n with
  | zero => simp [harmSpecPlus, countShiftEq, countShiftGe, sumPrefixNat, countPrefix]
  | succ n ih =>
    unfold harmSpecPlus countShiftEq countShiftGe at ih ⊢
    simp only [sumPrefixNat, countPrefix]
    by_cases h1 : v n = v₀ + 1
    · have hlt : v₀ < v n := by omega
      have hle : v n ≤ v₀ + 2 := by omega
      have h2 : v n ≠ v₀ + 2 := by omega
      have h3 : ¬ (v₀ + 3 ≤ v n) := by omega
      have hval : 2 ^ 2 - 2 ^ (2 - (v n - v₀)) = 2 := by rw [h1, show v₀ + 1 - v₀ = 1 by omega]; decide
      simp only [hlt, hle, ↓reduceIte, hval,
        show decide (v n = v₀ + 1) = true from decide_eq_true h1,
        show decide (v n = v₀ + 2) = false from decide_eq_false h2,
        show decide (v₀ + 3 ≤ v n) = false from decide_eq_false h3,
        Bool.false_eq_true, Nat.add_zero]
      omega
    · by_cases h2 : v n = v₀ + 2
      · have hlt : v₀ < v n := by omega
        have hle : v n ≤ v₀ + 2 := by omega
        have h3 : ¬ (v₀ + 3 ≤ v n) := by omega
        have hval : 2 ^ 2 - 2 ^ (2 - (v n - v₀)) = 3 := by rw [h2, show v₀ + 2 - v₀ = 2 by omega]; decide
        simp only [hlt, hle, ↓reduceIte, hval,
          show decide (v n = v₀ + 1) = false from decide_eq_false h1,
          show decide (v n = v₀ + 2) = true from decide_eq_true h2,
          show decide (v₀ + 3 ≤ v n) = false from decide_eq_false h3,
          Bool.false_eq_true, Nat.add_zero]
        omega
      · by_cases h3 : v₀ + 3 ≤ v n
        · have hlt : v₀ < v n := by omega
          have hnotle : ¬ (v n ≤ v₀ + 2) := by omega
          simp only [hlt, hnotle, ↓reduceIte,
            show decide (v n = v₀ + 1) = false from decide_eq_false h1,
            show decide (v n = v₀ + 2) = false from decide_eq_false h2,
            show decide (v₀ + 3 ≤ v n) = true from decide_eq_true h3,
            Bool.false_eq_true, Nat.add_zero]
          omega
        · have hnotlt : ¬ (v₀ < v n) := by omega
          simp only [hnotlt, ↓reduceIte,
            show decide (v n = v₀ + 1) = false from decide_eq_false h1,
            show decide (v n = v₀ + 2) = false from decide_eq_false h2,
            show decide (v₀ + 3 ≤ v n) = false from decide_eq_false h3,
            Bool.false_eq_true, Nat.add_zero]
          exact ih

private theorem harm_plus_branch {q v₀ c k t : ℕ} {x v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hlo : 2 ^ v₀ < q) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    let d₁ := q - 2 ^ v₀
    let H := harmSpecPlus v₀ t v k
    ∃ r < k,
      2 ^ t * (d₁ * x r + c) * (2 ^ S - q ^ k) ≤ c * H * 2 ^ S ∧
      (1 ≤ countShiftGe v (v₀ + t + 1) k →
        2 ^ t * (d₁ * x r + c) * (2 ^ S - q ^ k) < c * H * 2 ^ S) := by
  intro S d₁ H
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc
  have hltD : q ^ k < 2 ^ S := hfund0.1
  obtain ⟨r, hr, hWle⟩ := exists_argmax_rot_plus_52 hq3 hk hltD
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = S := qShiftSum_rot_full_52 hr
  have hfund' : (2 ^ S - q ^ k) * x r = c * cycNum q v' k := hfund0.2 r hr
  have hid := one_step_shifted_plus_identity_52 (q := q) (v₀ := v₀) (v := v') (k := k) hlo
  dsimp only at hid
  rw [hS'] at hid
  obtain ⟨hspec_le, hspec_lt⟩ := harmSpecPlus_bound_prefix (q := q) (v₀ := v₀) (t := t)
    (v := v') (k := k) (M := 2 ^ S) (by omega) hWle k le_rfl
  have hHrot : harmSpecPlus v₀ t v' k = H :=
    sumPrefixNat_rot_pointwise
      (fun a => if v₀ < a then if a ≤ v₀ + t then 2 ^ t - 2 ^ (t - (a - v₀)) else 2 ^ t else 0) hr
  have hGrot : countShiftGe v' (v₀ + t + 1) k = countShiftGe v (v₀ + t + 1) k := by
    rw [countShiftGe, countShiftGe, countPrefix_eq_sumPrefixNat, countPrefix_eq_sumPrefixNat]
    exact sumPrefixNat_rot_pointwise (fun a => if decide (v₀ + t + 1 ≤ a) then 1 else 0) hr
  rw [hHrot] at hspec_le hspec_lt
  rw [hGrot] at hspec_lt
  have hmulD : q * 2 ^ S = q * q ^ k + q * (2 ^ S - q ^ k) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hltD)]
  have hcore_le : 2 ^ t * (d₁ * cycNum q v' k + (2 ^ S - q ^ k)) ≤ H * 2 ^ S := by
    have hqle : q * (2 ^ t * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) ≤ q * (H * 2 ^ S) := by
      have h1 : q * (2 ^ t * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) =
          2 ^ t * (d₁ * (q * cycNum q v' k) + q * (2 ^ S - q ^ k)) := by ring
      have h2 : q * (H * 2 ^ S) = q * H * 2 ^ S := by ring
      have h3 : d₁ * (q * cycNum q v' k) + q * (2 ^ S - q ^ k) ≤
          sumPrefixNat (fun i => if v₀ < v' i then (2 ^ v' i - 2 ^ v₀) * stepW q v' k i else 0) k := by
        dsimp only [d₁]; omega
      rw [h1, h2]
      exact le_trans (Nat.mul_le_mul_left _ h3) hspec_le
    exact Nat.le_of_mul_le_mul_left hqle (by omega)
  have hcore_lt : 1 ≤ countShiftGe v (v₀ + t + 1) k →
      2 ^ t * (d₁ * cycNum q v' k + (2 ^ S - q ^ k)) < H * 2 ^ S := by
    intro hGpos
    have hqlt : q * (2 ^ t * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) < q * (H * 2 ^ S) := by
      have h1 : q * (2 ^ t * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) =
          2 ^ t * (d₁ * (q * cycNum q v' k) + q * (2 ^ S - q ^ k)) := by ring
      have h2 : q * (H * 2 ^ S) = q * H * 2 ^ S := by ring
      have h3 : d₁ * (q * cycNum q v' k) + q * (2 ^ S - q ^ k) ≤
          sumPrefixNat (fun i => if v₀ < v' i then (2 ^ v' i - 2 ^ v₀) * stepW q v' k i else 0) k := by
        dsimp only [d₁]; omega
      rw [h1, h2]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h3) (hspec_lt hGpos)
    exact Nat.lt_of_mul_lt_mul_left hqlt
  refine ⟨r, hr, ?_, ?_⟩
  · calc 2 ^ t * (d₁ * x r + c) * (2 ^ S - q ^ k)
        = 2 ^ t * (d₁ * ((2 ^ S - q ^ k) * x r) + c * (2 ^ S - q ^ k)) := by ring
      _ = 2 ^ t * (d₁ * (c * cycNum q v' k) + c * (2 ^ S - q ^ k)) := by rw [hfund']
      _ = c * (2 ^ t * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) := by ring
      _ ≤ c * (H * 2 ^ S) := Nat.mul_le_mul_left c hcore_le
      _ = c * H * 2 ^ S := by ring
  · intro hGpos
    calc 2 ^ t * (d₁ * x r + c) * (2 ^ S - q ^ k)
        = c * (2 ^ t * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) := by
            calc 2 ^ t * (d₁ * x r + c) * (2 ^ S - q ^ k)
                = 2 ^ t * (d₁ * ((2 ^ S - q ^ k) * x r) + c * (2 ^ S - q ^ k)) := by ring
              _ = 2 ^ t * (d₁ * (c * cycNum q v' k) + c * (2 ^ S - q ^ k)) := by rw [hfund']
              _ = c * (2 ^ t * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) := by ring
      _ < c * (H * 2 ^ S) := Nat.mul_lt_mul_of_pos_left (hcore_lt hGpos) (by omega)
      _ = c * H * 2 ^ S := by ring

private theorem peak_shiftPowExcess_lower_branch {q v₀ c k : ℕ} {x v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hlo : 2 ^ v₀ < q) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0)
    (hvge : ∀ i < k, v₀ ≤ v i) :
    let S := qShiftSum v k
    let d₁ := q - 2 ^ v₀
    ∃ r < k, c * shiftPowExcess v₀ v k * q ^ k ≤ q * (d₁ * x r + c) * (2 ^ S - q ^ k) := by
  intro S d₁
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc
  have hltD : q ^ k < 2 ^ S := hfund0.1
  obtain ⟨r, hr, hWge⟩ := exists_argmin_rot_plus_52 hq3 hk hltD
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = S := qShiftSum_rot_full_52 hr
  have hfund' : (2 ^ S - q ^ k) * x r = c * cycNum q v' k := hfund0.2 r hr
  have hid := one_step_shifted_plus_identity_52 (q := q) (v₀ := v₀) (v := v') (k := k) hlo
  dsimp only at hid
  rw [hS'] at hid
  have hdeep0 :
      sumPrefixNat (fun i => if v' i < v₀ then (2 ^ v₀ - 2 ^ v' i) * stepW q v' k i else 0) k = 0 := by
    have hzero : ∀ n, sumPrefixNat (fun _ => 0) n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih => simp [sumPrefixNat, ih]
    conv_rhs => rw [← hzero k]
    apply sumPrefixNat_congr
    intro i hi
    have hv'i : v₀ ≤ v' i := hvge ((r + i) % k) (Nat.mod_lt _ (by omega))
    have hnot : ¬ (v' i < v₀) := by omega
    simp only [hnot, ↓reduceIte]
  rw [hdeep0, Nat.add_zero] at hid
  have hErot : shiftPowExcess v₀ v' k = shiftPowExcess v₀ v k :=
    sumPrefixNat_rot_pointwise (fun a => 2 ^ a - 2 ^ v₀) hr
  have hlow : shiftPowExcess v₀ v k * q ^ k ≤
      sumPrefixNat (fun i => if v₀ < v' i then (2 ^ v' i - 2 ^ v₀) * stepW q v' k i else 0) k := by
    rw [← hErot]; unfold shiftPowExcess
    rw [sumPrefixNat_mul_right]
    apply sumPrefixNat_le
    intro i hi
    have hv'i : v₀ ≤ v' i := hvge ((r + i) % k) (Nat.mod_lt _ (by omega))
    by_cases hgt : v₀ < v' i
    · simp only [hgt, ↓reduceIte]
      exact Nat.mul_le_mul_left _ (hWge i (le_of_lt hi))
    · have heq : v' i = v₀ := by omega
      simp only [hgt, ↓reduceIte]
      rw [heq, Nat.sub_self, zero_mul]
  have hmulD : q * 2 ^ S = q * q ^ k + q * (2 ^ S - q ^ k) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hltD)]
  have hcore : shiftPowExcess v₀ v k * q ^ k ≤ q * (d₁ * cycNum q v' k + (2 ^ S - q ^ k)) := by
    have hlhs : q * (d₁ * cycNum q v' k + (2 ^ S - q ^ k)) =
        d₁ * (q * cycNum q v' k) + q * (2 ^ S - q ^ k) := by ring
    rw [hlhs]
    dsimp only [d₁]
    omega
  refine ⟨r, hr, ?_⟩
  calc c * shiftPowExcess v₀ v k * q ^ k
      = c * (shiftPowExcess v₀ v k * q ^ k) := by ring
    _ ≤ c * (q * (d₁ * cycNum q v' k + (2 ^ S - q ^ k))) := Nat.mul_le_mul_left c hcore
    _ = q * (d₁ * (c * cycNum q v' k) + c * (2 ^ S - q ^ k)) := by ring
    _ = q * (d₁ * ((2 ^ S - q ^ k) * x r) + c * (2 ^ S - q ^ k)) := by rw [← hfund']
    _ = q * (d₁ * x r + c) * (2 ^ S - q ^ k) := by ring

/-- **Theorem 3 (Universal All-`t` Harmonic Descent-Spectrum Ceiling, Exact `q x - c` Ascent-Spectrum
Ceiling, & Simultaneous Peak-Valley Exponential-Shift Dual Coupling across ALL `q x ± c`)**:
For ALL odd `q ≥ 3` (`2 ^ v₀ < q < 2 ^ (v₀ + 1)`, `d₁ := q - 2 ^ v₀`, `d₂ := 2 ^ (v₀ + 1) - q`),
ALL `c ≥ 1`, ALL `k ≥ 1`, and ALL `t ≥ 1`:
1. **All-`t` Harmonic Descent-Spectrum (`q x + c`)**:
   `∃ r < k, 2 ^ t * (d₁ * x r + c) * (2 ^ S - q ^ k) ≤ c * harmSpecPlus v₀ t v k * 2 ^ S`
   (strict `<` whenever `1 ≤ countShiftGe v (v₀ + t + 1) k`), plus explicit `t = 3` (`4 B₁ + 6 B₂ + 7 B₃ + 8 B_{≥4}`)
   & `t = 2` (`2 B₁ + 3 B₂ + 4 B_{≥3}`) exact decompositions, and `1`-descent `v_desc = v₀ + 2` tightening
   `harmSpecPlus v₀ 2 v k ≤ 3 → (4 * d₁ * x r + c) * 2 ^ S ≤ 4 * (d₁ * x r + c) * q ^ k`!
2. **Exact `q x - c` Ascent-Spectrum (zero truncation loss!)**:
   `∃ r < k, q * (d₂ * x r + c) * (q ^ k - 2 ^ S) ≤ c * exactAscSpec v₀ v k * q ^ k`!
3. **Simultaneous Peak-Valley Exponential-Shift Dual Coupling (`q x + c`, `∀ i < k, v₀ ≤ v i ∧ M ≤ x i ∧ x i ≤ U`)**:
   - Exponential-shift peak lower bound `c * shiftPowExcess v₀ v k * q ^ k ≤ q * (d₁ * U + c) * (2 ^ S - q ^ k)`,
   - Direct `D`-eliminated `m`-valley Peak-to-Valley ratio coupling:
     `d₁ * (d₂ * M - c) * shiftPowExcess v₀ v k * q ^ k ≤ q * (d₁ * U + c) * 2 ^ v₀ * m * 2 ^ S`,
   - Direct `D`-eliminated `t`-harmonic Peak-to-Valley ratio coupling:
     `2 ^ t * (d₁ * M + c) * shiftPowExcess v₀ v k * q ^ k ≤ q * (d₁ * U + c) * harmSpecPlus v₀ t v k * 2 ^ S`! -/
theorem universal_all_t_harmonic_descent_spectrum_exact_ascent_spectrum_and_peak_valley_dual_coupling
    {q v₀ c k t : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hlo : 2 ^ v₀ < q) (hhi : q < 2 ^ (v₀ + 1))
    (hc : 1 ≤ c) (hk : 1 ≤ k) :
    let S := qShiftSum v k
    let m := cyclicValleyCount q v k
    let d₁ := q - 2 ^ v₀
    let d₂ := 2 ^ (v₀ + 1) - q
    (harmSpecPlus v₀ 3 v k =
      4 * countShiftEq v (v₀ + 1) k + 6 * countShiftEq v (v₀ + 2) k +
      7 * countShiftEq v (v₀ + 3) k + 8 * countShiftGe v (v₀ + 4) k) ∧
    (harmSpecPlus v₀ 2 v k =
      2 * countShiftEq v (v₀ + 1) k + 3 * countShiftEq v (v₀ + 2) k +
      4 * countShiftGe v (v₀ + 3) k) ∧
    (CyclePlusChain q c x v k → x k = x 0 →
      (∃ r < k,
        2 ^ t * (d₁ * x r + c) * (2 ^ S - q ^ k) ≤ c * harmSpecPlus v₀ t v k * 2 ^ S ∧
        (1 ≤ countShiftGe v (v₀ + t + 1) k →
          2 ^ t * (d₁ * x r + c) * (2 ^ S - q ^ k) < c * harmSpecPlus v₀ t v k * 2 ^ S)) ∧
      (harmSpecPlus v₀ 2 v k ≤ 3 →
        ∃ r < k, (4 * d₁ * x r + c) * 2 ^ S ≤ 4 * (d₁ * x r + c) * q ^ k)) ∧
    (CycleMinusChain q c x v k → x k = x 0 →
      ∃ r < k, q * (d₂ * x r + c) * (q ^ k - 2 ^ S) ≤ c * exactAscSpec v₀ v k * q ^ k) ∧
    (CyclePlusChain q c x v k → x k = x 0 → (∀ i < k, v₀ ≤ v i) →
      ∀ M U, (∀ i < k, M ≤ x i ∧ x i ≤ U) →
        c * shiftPowExcess v₀ v k * q ^ k ≤ q * (d₁ * U + c) * (2 ^ S - q ^ k) ∧
        d₁ * (d₂ * M - c) * shiftPowExcess v₀ v k * q ^ k ≤
          q * (d₁ * U + c) * 2 ^ v₀ * m * 2 ^ S ∧
        2 ^ t * (d₁ * M + c) * shiftPowExcess v₀ v k * q ^ k ≤
          q * (d₁ * U + c) * harmSpecPlus v₀ t v k * 2 ^ S) := by
  intro S m d₁ d₂
  refine ⟨harmSpecPlus_t3_decomp v₀ v k, harmSpecPlus_t2_decomp v₀ v k, ?_, ?_, ?_⟩
  · intro hch hcyc
    refine ⟨harm_plus_branch hq3 hlo hc hk hch hcyc, ?_⟩
    intro hH2le
    have hltD : q ^ k < 2 ^ S :=
      (exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc).1
    obtain ⟨r, hr, hle2, _⟩ := harm_plus_branch (t := 2) hq3 hlo hc hk hch hcyc
    refine ⟨r, hr, ?_⟩
    have h3 : c * harmSpecPlus v₀ 2 v k * 2 ^ S ≤ 3 * c * 2 ^ S := by
      calc c * harmSpecPlus v₀ 2 v k * 2 ^ S
          = harmSpecPlus v₀ 2 v k * (c * 2 ^ S) := by ring
        _ ≤ 3 * (c * 2 ^ S) := Nat.mul_le_mul_right _ hH2le
        _ = 3 * c * 2 ^ S := by ring
    have h4 : 4 * (d₁ * x r + c) * (2 ^ S - q ^ k) ≤ 3 * c * 2 ^ S := by
      have : 2 ^ 2 = 4 := by decide
      rw [this] at hle2; exact le_trans hle2 h3
    have hexpand : 4 * (d₁ * x r + c) * (2 ^ S - q ^ k) + 4 * (d₁ * x r + c) * q ^ k =
        (4 * d₁ * x r + c) * 2 ^ S + 3 * c * 2 ^ S := by
      calc 4 * (d₁ * x r + c) * (2 ^ S - q ^ k) + 4 * (d₁ * x r + c) * q ^ k
          = 4 * (d₁ * x r + c) * ((2 ^ S - q ^ k) + q ^ k) := by ring
        _ = 4 * (d₁ * x r + c) * 2 ^ S := by rw [Nat.sub_add_cancel (le_of_lt hltD)]
        _ = (4 * d₁ * x r + c) * 2 ^ S + 3 * c * 2 ^ S := by ring
    omega
  · intro hch hcyc
    have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.2 hc hk hch hcyc
    have hltD : 2 ^ S < q ^ k := hfund0.1
    obtain ⟨r, hr, hWle⟩ := exists_argmax_rot_minus_52 hq3 hk hltD
    set v' := rotSeq v k r
    have hS' : qShiftSum v' k = S := qShiftSum_rot_full_52 hr
    have hfund' : (q ^ k - 2 ^ S) * x r = c * cycNum q v' k := hfund0.2 r hr
    have hid := one_step_shifted_minus_identity_52 (q := q) (v₀ := v₀) (v := v') (k := k) hhi
    dsimp only at hid
    rw [hS'] at hid
    have hErot : exactAscSpec v₀ v' k = exactAscSpec v₀ v k :=
      sumPrefixNat_rot_pointwise (fun a => if a ≤ v₀ then 2 ^ (v₀ + 1) - 2 ^ a else 0) hr
    have hspec_le :
        sumPrefixNat (fun i => if v' i ≤ v₀ then (2 ^ (v₀ + 1) - 2 ^ v' i) * stepW q v' k i else 0) k ≤
        exactAscSpec v₀ v k * q ^ k := by
      rw [← hErot]; unfold exactAscSpec
      rw [sumPrefixNat_mul_right]
      apply sumPrefixNat_le
      intro i hi
      by_cases hle : v' i ≤ v₀
      · simp only [hle, ↓reduceIte]; exact Nat.mul_le_mul_left _ (hWle i (le_of_lt hi))
      · simp only [hle, ↓reduceIte, zero_mul, le_rfl]
    have hmulD : q * q ^ k = q * 2 ^ S + q * (q ^ k - 2 ^ S) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hltD)]
    have hcore : q * (d₂ * cycNum q v' k + (q ^ k - 2 ^ S)) ≤ exactAscSpec v₀ v k * q ^ k := by
      have hlhs : q * (d₂ * cycNum q v' k + (q ^ k - 2 ^ S)) =
          d₂ * (q * cycNum q v' k) + q * (q ^ k - 2 ^ S) := by ring
      rw [hlhs]; dsimp only [d₂]; omega
    refine ⟨r, hr, ?_⟩
    calc q * (d₂ * x r + c) * (q ^ k - 2 ^ S)
        = q * (d₂ * ((q ^ k - 2 ^ S) * x r) + c * (q ^ k - 2 ^ S)) := by ring
      _ = q * (d₂ * (c * cycNum q v' k) + c * (q ^ k - 2 ^ S)) := by rw [hfund']
      _ = c * (q * (d₂ * cycNum q v' k + (q ^ k - 2 ^ S))) := by ring
      _ ≤ c * (exactAscSpec v₀ v k * q ^ k) := Nat.mul_le_mul_left c hcore
      _ = c * exactAscSpec v₀ v k * q ^ k := by ring
  · intro hch hcyc hvge M U hMU
    have hltD : q ^ k < 2 ^ S :=
      (exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc).1
    have hDpos : 0 < 2 ^ S - q ^ k := by omega
    obtain ⟨r_min, hr_min, hpeak_r⟩ := peak_shiftPowExcess_lower_branch hq3 hlo hc hk hch hcyc hvge
    have hpeak : c * shiftPowExcess v₀ v k * q ^ k ≤ q * (d₁ * U + c) * (2 ^ S - q ^ k) := by
      have hU : x r_min ≤ U := (hMU r_min hr_min).2
      have hmono : q * (d₁ * x r_min + c) * (2 ^ S - q ^ k) ≤ q * (d₁ * U + c) * (2 ^ S - q ^ k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q (Nat.add_le_add_right (Nat.mul_le_mul_left d₁ hU) c))
      exact le_trans hpeak_r hmono
    have hm_prox : d₁ * (d₂ * M - c) * (2 ^ S - q ^ k) ≤ c * 2 ^ v₀ * m * 2 ^ S := by
      have hm := (universal_m_valley_ascent_independent_cycle_bound_proximity_and_zero_valley_collapse
        hqodd hq3 hlo hhi hc hk).1 hch hcyc
      exact (hm.2.2.1 M (fun i hi => (hMU i hi).1)).1
    obtain ⟨r_max, hr_max, hharm_r, _⟩ := harm_plus_branch (t := t) hq3 hlo hc hk hch hcyc
    have hharm_M : 2 ^ t * (d₁ * M + c) * (2 ^ S - q ^ k) ≤ c * harmSpecPlus v₀ t v k * 2 ^ S := by
      have hM : M ≤ x r_max := (hMU r_max hr_max).1
      have hmono : 2 ^ t * (d₁ * M + c) * (2 ^ S - q ^ k) ≤
          2 ^ t * (d₁ * x r_max + c) * (2 ^ S - q ^ k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left d₁ hM) c))
      exact le_trans hmono hharm_r
    have hcDpos : 0 < c * (2 ^ S - q ^ k) := Nat.mul_pos (by omega) hDpos
    refine ⟨hpeak, ?_, ?_⟩
    · have hmul : (c * (2 ^ S - q ^ k)) * (d₁ * (d₂ * M - c) * shiftPowExcess v₀ v k * q ^ k) ≤
          (c * (2 ^ S - q ^ k)) * (q * (d₁ * U + c) * 2 ^ v₀ * m * 2 ^ S) := by
        calc (c * (2 ^ S - q ^ k)) * (d₁ * (d₂ * M - c) * shiftPowExcess v₀ v k * q ^ k)
            = (d₁ * (d₂ * M - c) * (2 ^ S - q ^ k)) * (c * shiftPowExcess v₀ v k * q ^ k) := by ring
          _ ≤ (c * 2 ^ v₀ * m * 2 ^ S) * (q * (d₁ * U + c) * (2 ^ S - q ^ k)) :=
              Nat.mul_le_mul hm_prox hpeak
          _ = (c * (2 ^ S - q ^ k)) * (q * (d₁ * U + c) * 2 ^ v₀ * m * 2 ^ S) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hcDpos
    · have hmul : (c * (2 ^ S - q ^ k)) * (2 ^ t * (d₁ * M + c) * shiftPowExcess v₀ v k * q ^ k) ≤
          (c * (2 ^ S - q ^ k)) * (q * (d₁ * U + c) * harmSpecPlus v₀ t v k * 2 ^ S) := by
        calc (c * (2 ^ S - q ^ k)) * (2 ^ t * (d₁ * M + c) * shiftPowExcess v₀ v k * q ^ k)
            = (2 ^ t * (d₁ * M + c) * (2 ^ S - q ^ k)) * (c * shiftPowExcess v₀ v k * q ^ k) := by ring
          _ ≤ (c * harmSpecPlus v₀ t v k * 2 ^ S) * (q * (d₁ * U + c) * (2 ^ S - q ^ k)) :=
              Nat.mul_le_mul hharm_M hpeak
          _ = (c * (2 ^ S - q ^ k)) * (q * (d₁ * U + c) * harmSpecPlus v₀ t v k * 2 ^ S) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hcDpos

/-! ## §4. Generalized `1`-Valley (`m = 1`, All-`B`) Carry-Lift, `2^A`-Lock, & Zero-Sieve Exclusions -/

private theorem exists_of_countPrefix_pos (f : ℕ → Bool) :
    ∀ n, 1 ≤ countPrefix f n → ∃ i < n, f i = true := by
  intro n
  induction n with
  | zero => intro h; simp [countPrefix] at h
  | succ n ih =>
    intro h
    simp only [countPrefix] at h
    cases hfn : f n
    · simp only [hfn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨i, hi, hfi⟩ := ih h
      exact ⟨i, by omega, hfi⟩
    · exact ⟨n, Nat.lt_succ_self n, hfn⟩

private theorem countPrefix_other_false_of_eq_one (f : ℕ → Bool) {n : ℕ}
    (h1 : countPrefix f n = 1) (h0 : 1 ≤ n) (hf0 : f 0 = true) :
    ∀ i, 0 < i → i < n → f i = false := by
  have hsplit : countPrefix f n = 1 + sumPrefixNat (fun j => if f (1 + j) then 1 else 0) (n - 1) := by
    rw [countPrefix_eq_sumPrefixNat]
    have h := sumPrefixNat_add (fun i => if f i then 1 else 0) 1 (n - 1)
    rw [show 1 + (n - 1) = n by omega] at h
    simp only [sumPrefixNat, Nat.zero_add, hf0, ↓reduceIte] at h
    exact h
  have hzero : sumPrefixNat (fun j => if f (1 + j) then 1 else 0) (n - 1) = 0 := by omega
  have hterm0 : ∀ m, sumPrefixNat (fun j => if f (1 + j) then 1 else 0) m = 0 →
      ∀ j < m, f (1 + j) = false := by
    intro m
    induction m with
    | zero => intro _ j hj; omega
    | succ m ih =>
      intro hz j hj
      simp only [sumPrefixNat] at hz
      by_cases hjm : j = m
      · subst hjm
        cases hfm : f (1 + j)
        · rfl
        · simp only [hfm, ↓reduceIte] at hz; omega
      · exact ih (by omega) j (by omega)
  intro i hi0 hin
  have := hterm0 (n - 1) hzero (i - 1) (by omega)
  rwa [show 1 + (i - 1) = i by omega] at this

private theorem exists_min_pred (P : ℕ → Prop) [DecidablePred P] :
    ∀ n, (∃ i < n, P i) → ∃ A < n, P A ∧ ∀ i < A, ¬ P i := by
  intro n
  induction n with
  | zero => intro ⟨i, hi, _⟩; omega
  | succ n ih =>
    intro hex
    by_cases hprev : ∃ i < n, P i
    · obtain ⟨A, hA, hPA, hmin⟩ := ih hprev
      exact ⟨A, by omega, hPA, hmin⟩
    · obtain ⟨i, hi, hPi⟩ := hex
      have hin : i = n := by
        by_contra hne
        exact hprev ⟨i, by omega, hPi⟩
      subst hin
      exact ⟨i, Nat.lt_succ_self i, hPi, fun j hj hPj => hprev ⟨j, hj, hPj⟩⟩

private theorem one_valley_structure_q3 {k : ℕ} {v : ℕ → ℕ}
    (hk : 1 ≤ k) (hvge1 : ∀ i < k, 1 ≤ v i) (hm1 : cyclicValleyCount 3 v k = 1) :
    ∃ r < k, ∃ A B,
      1 ≤ A ∧ 1 ≤ B ∧ A + B = k ∧
      (∀ i < A, rotSeq v k r i = 1) ∧
      (∀ i, A ≤ i → i < k → 2 ≤ rotSeq v k r i) := by
  obtain ⟨r, hr, hval_r⟩ := exists_of_countPrefix_pos
    (fun i => decide (2 ^ v i < 3 ∧ 3 < 2 ^ v ((i + k - 1) % k))) k (by unfold cyclicValleyCount at hm1; omega)
  simp only [decide_eq_true_eq] at hval_r
  set v' := rotSeq v k r
  have hv'ge1 : ∀ i < k, 1 ≤ v' i := fun i _ => hvge1 ((r + i) % k) (Nat.mod_lt _ (by omega))
  have hv'0 : v' 0 = 1 := by
    have h1 : 2 ^ v' 0 < 3 := by simpa [v', rotSeq, Nat.add_zero, Nat.mod_eq_of_lt hr] using hval_r.1
    have hge := hv'ge1 0 hk
    by_contra hne
    have h2 : 2 ≤ v' 0 := by omega
    have hpow : 2 ^ 2 ≤ 2 ^ v' 0 := Nat.pow_le_pow_right (by decide) h2
    omega
  have hv'_last : 2 ≤ v' (k - 1) := by
    have hmod : (r + (k - 1)) % k = (r + k - 1) % k := by
      rw [show r + (k - 1) = r + k - 1 by omega]
    have h2 : 3 < 2 ^ v' (k - 1) := by simpa [v', rotSeq, hmod] using hval_r.2
    by_contra hlt
    have hle1 : v' (k - 1) ≤ 1 := by omega
    have hpow : 2 ^ v' (k - 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle1
    omega
  have hm1' : cyclicValleyCount 3 v' k = 1 := by
    have hrot := (universal_general_shift_exact_flux_conservation_and_cyclic_run_symmetry
      (q := 3) (v₀ := 1) (k := k) (r := r) (a := 0) (v := v)
      (by decide) (by decide) hk hr (by decide) (by decide)).2.1.1
    rw [hrot, hm1]
  have hf0 : decide (2 ^ v' 0 < 3 ∧ 3 < 2 ^ v' ((0 + k - 1) % k)) = true := by
    have hmod0 : (0 + k - 1) % k = k - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod0, hv'0, decide_eq_true_eq]
    refine ⟨by decide, ?_⟩
    have : 2 ^ 2 ≤ 2 ^ v' (k - 1) := Nat.pow_le_pow_right (by decide) hv'_last
    omega
  have hno_other := countPrefix_other_false_of_eq_one
    (fun i => decide (2 ^ v' i < 3 ∧ 3 < 2 ^ v' ((i + k - 1) % k))) hm1' hk hf0
  have hstep_des : ∀ i, i + 1 < k → 2 ≤ v' i → 2 ≤ v' (i + 1) := by
    intro i hi h2i
    have hfalse := hno_other (i + 1) (by omega) hi
    have hmod : (i + 1 + k - 1) % k = i := by
      rw [show i + 1 + k - 1 = i + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, decide_eq_false_iff_not] at hfalse
    have h3lt : 3 < 2 ^ v' i := by
      have : 2 ^ 2 ≤ 2 ^ v' i := Nat.pow_le_pow_right (by decide) h2i
      omega
    have hge1 := hv'ge1 (i + 1) hi
    by_contra hlt2
    have heq1 : v' (i + 1) = 1 := by omega
    exact hfalse ⟨by rw [heq1]; decide, h3lt⟩
  obtain ⟨A, hA_lt, hA_ge2, hA_min⟩ :=
    exists_min_pred (fun i => 2 ≤ v' i) k ⟨k - 1, by omega, hv'_last⟩
  have hA1 : 1 ≤ A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    rw [hA0, hv'0] at hA_ge2; omega
  have hall_des : ∀ d, A + d < k → 2 ≤ v' (A + d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hA_ge2
    | succ d ih =>
      intro hlt
      rw [show A + (d + 1) = (A + d) + 1 by omega]
      exact hstep_des (A + d) (by omega) (ih (by omega))
  refine ⟨r, hr, A, k - A, hA1, by omega, by omega, ?_, ?_⟩
  · intro i hiA
    have hnot2 := hA_min i hiA
    have hge1 := hv'ge1 i (by omega)
    change v' i = 1
    omega
  · intro i hiA hik
    have := hall_des (i - A) (by omega)
    rwa [show A + (i - A) = i by omega] at this

private theorem cyclePlus_rot_52 {q c k r : ℕ} {x v : ℕ → ℕ}
    (hr : r < k) (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0) :
    let x' : ℕ → ℕ := fun i => x ((r + i) % k)
    CyclePlusChain q c x' (rotSeq v k r) k ∧ x' k = x' 0 := by
  intro x'
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i _
    exact hch.1 ((r + i) % k) (le_of_lt (Nat.mod_lt _ (by omega)))
  · intro i hi
    set j := (r + i) % k
    have hj : j < k := Nat.mod_lt _ (by omega)
    have hstep := hch.2 j hj
    have hnext : (r + (i + 1)) % k = (j + 1) % k := by
      calc (r + (i + 1)) % k = (r + i + 1) % k := by rw [show r + (i + 1) = r + i + 1 by omega]
        _ = ((r + i) % k + 1 % k) % k := Nat.add_mod _ _ _
        _ = (j % k + 1 % k) % k := by rw [Nat.mod_eq_of_lt hj]
        _ = (j + 1) % k := (Nat.add_mod j 1 k).symm
    have hxnext : x ((j + 1) % k) = x (j + 1) := by
      by_cases hjl : j + 1 = k
      · rw [hjl, Nat.mod_self, hcyc]
      · rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨hstep.1, by simpa only [x', rotSeq, hnext, hxnext] using hstep.2⟩
  · simp only [x', Nat.add_zero, Nat.add_mod_right]

private theorem one_valley_carry_lift_q3 {c k A : ℕ} {x' v' : ℕ → ℕ}
    (hcodd : c % 2 = 1) (hAk : A ≤ k) (hch' : CyclePlusChain 3 c x' v' k)
    (hasc : ∀ i < A, v' i = 1) :
    2 ^ A * (x' A + c) = 3 ^ A * (x' 0 + c) ∧
    2 ^ (A + 1) ∣ (x' 0 + c) ∧
    2 ^ (A + 1) ≤ x' 0 + c := by
  have hind : ∀ n, n ≤ A → 2 ^ n * (x' n + c) = 3 ^ n * (x' 0 + c) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hnA
      have hprev := ih (by omega)
      have hstep := (hch'.2 n (by omega)).2
      rw [hasc n (by omega), pow_one] at hstep
      calc 2 ^ (n + 1) * (x' (n + 1) + c)
          = 2 ^ n * (2 * x' (n + 1) + 2 * c) := by rw [pow_succ]; ring
        _ = 2 ^ n * ((3 * x' n + c) + 2 * c) := by rw [hstep]
        _ = 3 * (2 ^ n * (x' n + c)) := by ring
        _ = 3 * (3 ^ n * (x' 0 + c)) := by rw [hprev]
        _ = 3 ^ (n + 1) * (x' 0 + c) := by rw [pow_succ]; ring
  have heqA := hind A le_rfl
  have hoddA : x' A % 2 = 1 := (hch'.1 A hAk).2
  have h2dvd : 2 ∣ x' A + c := ⟨(x' A + c) / 2, by omega⟩
  obtain ⟨t, ht⟩ := h2dvd
  have hdvd_prod : 2 ^ (A + 1) ∣ 3 ^ A * (x' 0 + c) := by
    refine ⟨t, ?_⟩
    calc 3 ^ A * (x' 0 + c)
        = 2 ^ A * (x' A + c) := heqA.symm
      _ = 2 ^ A * (2 * t) := by rw [ht]
      _ = 2 ^ (A + 1) * t := by rw [pow_succ]; ring
  have hcop : Nat.Coprime (2 ^ (A + 1)) (3 ^ A) := (by decide : Nat.Coprime 2 3).pow (A + 1) A
  have hdvd : 2 ^ (A + 1) ∣ x' 0 + c := hcop.dvd_of_dvd_mul_left hdvd_prod
  have hpos : 0 < x' 0 + c := by omega
  exact ⟨heqA, hdvd, Nat.le_of_dvd hpos hdvd⟩

private theorem one_valley_exact_ascFlux_q3 {A B : ℕ} {v' : ℕ → ℕ}
    (hasc : ∀ i < A, v' i = 1) (hdes : ∀ i, A ≤ i → i < A + B → 2 ≤ v' i) :
    ascFlux 3 v' (A + B) (A + B) + 3 * (2 ^ A * 3 ^ B) = 3 * 3 ^ (A + B) := by
  have hqS : ∀ n, n ≤ A → qShiftSum v' n = n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hnA; simp only [qShiftSum, ih (by omega), hasc n (by omega)]
  have hpre : ∀ n, n ≤ A → ascFlux 3 v' (A + B) n + 3 * stepW 3 v' (A + B) n = 3 * 3 ^ (A + B) := by
    intro n
    induction n with
    | zero => intro _; simp [ascFlux, stepW, qShiftSum]
    | succ n ih =>
      intro hnA
      have hprev := ih (by omega)
      have hvn := hasc n (by omega)
      have hrec := stepW_recurrence_52 (q := 3) (v := v') (k := A + B) (i := n) (by omega)
      simp only [ascFlux, hvn, pow_one, show (2 : ℕ) < 3 by decide, ↓reduceIte]
      rw [hvn, pow_one] at hrec
      omega
  have hpost : ∀ d, d ≤ B → ascFlux 3 v' (A + B) (A + d) = ascFlux 3 v' (A + B) A := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hdB
      rw [show A + (d + 1) = (A + d) + 1 by omega]
      simp only [ascFlux]
      have hge2 := hdes (A + d) (by omega) (by omega)
      have hpow : 2 ^ 2 ≤ 2 ^ v' (A + d) := Nat.pow_le_pow_right (by decide) hge2
      have hnot : ¬ (2 ^ v' (A + d) < 3) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_zero]
      exact ih (by omega)
  have hA := hpre A le_rfl
  rw [hpost B le_rfl]
  have hWA : stepW 3 v' (A + B) A = 2 ^ A * 3 ^ B := by
    simp [stepW, hqS A le_rfl, show A + B - A = B by omega]
  rw [hWA] at hA
  exact hA

private theorem one_valley_k5_elim {A B : ℕ} {v' : ℕ → ℕ}
    (hA1 : 1 ≤ A) (hB1 : 1 ≤ B) (hAB5 : A + B = 5) (hS8 : qShiftSum v' 5 = 8)
    (hasc : ∀ i < A, v' i = 1) (hdes : ∀ i, A ≤ i → i < 5 → 2 ≤ v' i) :
    cycNum 3 v' 5 % 13 ≠ 0 := by
  have hsum : v' 0 + v' 1 + v' 2 + v' 3 + v' 4 = 8 := by
    simpa [qShiftSum] using hS8
  have hcyc : cycNum 3 v' 5 =
      81 + 2 ^ v' 0 * 27 + 2 ^ (v' 0 + v' 1) * 9 +
      2 ^ (v' 0 + v' 1 + v' 2) * 3 + 2 ^ (v' 0 + v' 1 + v' 2 + v' 3) := by
    simp [cycNum, qShiftSum]; ring
  rw [hcyc]
  have hA_cases : A = 1 ∨ A = 2 ∨ A = 3 ∨ A = 4 := by omega
  rcases hA_cases with rfl | rfl | rfl | rfl
  · have h0 := hasc 0 (by decide)
    have h1 := hdes 1 (by decide) (by decide)
    have h2 := hdes 2 (by decide) (by decide)
    have h3 := hdes 3 (by decide) (by decide)
    have h4 := hdes 4 (by decide) (by decide)
    omega
  · have h0 := hasc 0 (by decide)
    have h1 := hasc 1 (by decide)
    have h2 := hdes 2 (by decide) (by decide)
    have h3 := hdes 3 (by decide) (by decide)
    have h4 := hdes 4 (by decide) (by decide)
    have h2e : v' 2 = 2 := by omega
    have h3e : v' 3 = 2 := by omega
    rw [h0, h1, h2e, h3e]; decide
  · have h0 := hasc 0 (by decide)
    have h1 := hasc 1 (by decide)
    have h2 := hasc 2 (by decide)
    have h3 := hdes 3 (by decide) (by decide)
    have h4 := hdes 4 (by decide) (by decide)
    have h3c : v' 3 = 2 ∨ v' 3 = 3 := by omega
    rcases h3c with h3e | h3e
    · rw [h0, h1, h2, h3e]; decide
    · rw [h0, h1, h2, h3e]; decide
  · have h0 := hasc 0 (by decide)
    have h1 := hasc 1 (by decide)
    have h2 := hasc 2 (by decide)
    have h3 := hasc 3 (by decide)
    rw [h0, h1, h2, h3]; decide

private theorem three_pow_ge_8_to_20_gap {k S : ℕ} (hk8 : 8 ≤ k) (hk20 : k ≤ 20)
    (hlt : 3 ^ k < 2 ^ S) : 32 * 3 ^ k < 31 * 2 ^ S := by
  have hSmin : ∀ m, 3 ^ k < 2 ^ S → 2 ^ m ≤ 3 ^ k → m + 1 ≤ S := by
    intro m h1 h2
    by_contra hltm
    have hle : S ≤ m := by omega
    have hpow : 2 ^ S ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hle
    omega
  have step_k : ∀ m, 2 ^ m ≤ 3 ^ k → 32 * 3 ^ k < 31 * 2 ^ (m + 1) → 32 * 3 ^ k < 31 * 2 ^ S := by
    intro m hm hgap
    have hS : m + 1 ≤ S := hSmin m hlt hm
    have hpow : 2 ^ (m + 1) ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
    have := Nat.mul_le_mul_left 31 hpow
    omega
  have hk_cases :
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
      k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact step_k 12 (by decide) (by decide)
  · exact step_k 14 (by decide) (by decide)
  · exact step_k 15 (by decide) (by decide)
  · exact step_k 17 (by decide) (by decide)
  · exact step_k 19 (by decide) (by decide)
  · exact step_k 20 (by decide) (by decide)
  · exact step_k 22 (by decide) (by decide)
  · exact step_k 23 (by decide) (by decide)
  · exact step_k 25 (by decide) (by decide)
  · exact step_k 26 (by decide) (by decide)
  · exact step_k 28 (by decide) (by decide)
  · exact step_k 30 (by decide) (by decide)
  · exact step_k 31 (by decide) (by decide)

private theorem cycNum_rot_zero_52 {q k : ℕ} {v : ℕ → ℕ} :
    ∀ n, n ≤ k → cycNum q (rotSeq v k 0) n = cycNum q v n := by
  have hqS : ∀ n, n ≤ k → qShiftSum (rotSeq v k 0) n = qShiftSum v n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hnk
      simp only [qShiftSum, rotSeq, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n < k), ih (by omega)]
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hnk
    simp only [cycNum, ih (by omega), hqS n (by omega)]

private theorem four_pow_beats_three_pow_mul {C₁ C₂ B₀ B : ℕ}
    (hbase : C₁ * 3 ^ B₀ < C₂ * 4 ^ B₀) (hB : B₀ ≤ B) : C₁ * 3 ^ B < C₂ * 4 ^ B := by
  induction B with
  | zero =>
    have hB0 : B₀ = 0 := by omega
    subst hB0
    exact hbase
  | succ B ih =>
    by_cases heq : B₀ = B + 1
    · subst heq; exact hbase
    · have hprev := ih (by omega)
      rw [pow_succ 3, pow_succ 4]
      have h1 : C₁ * (3 ^ B * 3) = 3 * (C₁ * 3 ^ B) := by ring
      have h2 : 3 * (C₁ * 3 ^ B) < 3 * (C₂ * 4 ^ B) := Nat.mul_lt_mul_of_pos_left hprev (by decide)
      have h3 : C₂ * (4 ^ B * 4) = 4 * (C₂ * 4 ^ B) := by ring
      omega

private theorem one_valley_collatz_ge9_and_k_ge21 {A B S : ℕ} {x' v' : ℕ → ℕ}
    (hA1 : 1 ≤ A) (hB1 : 1 ≤ B) (hS_eq : S = qShiftSum v' (A + B))
    (hch' : CyclePlusChain 3 1 x' v' (A + B)) (hcyc' : x' (A + B) = x' 0)
    (hgt1' : ∀ i < A + B, 1 < x' i)
    (hasc : ∀ i < A, v' i = 1) (hdes : ∀ i, A ≤ i → i < A + B → 2 ≤ v' i)
    (hlock : (2 ^ A - 1) * 2 ^ S + 2 ^ A * 3 ^ B ≤ 2 ^ A * 3 ^ (A + B))
    (hB_lock : (2 ^ A - 1) * 4 ^ B + 3 ^ B ≤ 3 ^ (A + B)) :
    9 ≤ A ∧ 21 ≤ A + B := by
  have hk : 1 ≤ A + B := by omega
  have hltD : 3 ^ (A + B) < 2 ^ S := by
    rw [hS_eq]
    exact (exact_fundamental_cycle_equation_plus_and_minus.1 (by decide) hk hch' hcyc').1
  have hkill_small := collatz_zero_sieve_min_ge_seven_and_small_period_kills_1_2_3_4_6_7.2.1
  have hlock_k5 : A + B = 5 → False := by
    intro hk5
    have hS8 : qShiftSum v' 5 = 8 := by
      have hch5 : CyclePlusChain 3 1 x' v' 5 := by rwa [hk5] at hch'
      have hcyc5 : x' 5 = x' 0 := by rwa [hk5] at hcyc'
      have hgt5 : ∀ i < 5, 1 < x' i := by rwa [hk5] at hgt1'
      exact collatz_zero_sieve_min_ge_seven_and_small_period_kills_1_2_3_4_6_7.2.2 hch5 hcyc5 hgt5
    have hfund := (exact_fundamental_cycle_equation_plus_and_minus.1 (by decide) hk hch' hcyc').2 0 hk
    rw [cycNum_rot_zero_52 (A + B) le_rfl, hk5, hS8] at hfund
    have h13 : 2 ^ 8 - 3 ^ 5 = 13 := by decide
    rw [h13, one_mul] at hfund
    have hdvd : cycNum 3 v' 5 % 13 = 0 := by rw [← hfund]; omega
    have hdes5 : ∀ i, A ≤ i → i < 5 → 2 ≤ v' i := by rwa [hk5] at hdes
    exact one_valley_k5_elim hA1 hB1 hk5 hS8 hasc hdes5 hdvd
  have hno_k_le7 : ∀ hle : A + B ≤ 7, False := by
    intro hle
    have hcases : A + B ∈ ([1, 2, 3, 4, 6, 7] : List ℕ) ∨ A + B = 5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    rcases hcases with hmem | hk5
    · exact hkill_small (A + B) hmem ⟨x', v', hch', hcyc', hgt1'⟩
    · exact hlock_k5 hk5
  have hk8 : 8 ≤ A + B := by by_contra h; exact hno_k_le7 (by omega)
  have hA9 : 9 ≤ A := by
    by_contra hlt9
    have hA_le8 : A ≤ 8 := by omega
    have hA5_kill : 5 ≤ A → A + B ≤ 20 → False := by
      intro hA5 hk20
      have hgap := three_pow_ge_8_to_20_gap hk8 hk20 hltD
      have hpowA : 32 ≤ 2 ^ A := by
        calc 32 = 2 ^ 5 := by decide
          _ ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hA5
      have h1 : 2 ^ A * (2 ^ S - 3 ^ (A + B)) ≤ 2 ^ S := by
        have ha : (2 ^ A - 1) * 2 ^ S + 2 ^ S = 2 ^ A * 2 ^ S := by
          calc (2 ^ A - 1) * 2 ^ S + 2 ^ S = ((2 ^ A - 1) + 1) * 2 ^ S := by ring
            _ = 2 ^ A * 2 ^ S := by rw [Nat.sub_add_cancel (by omega)]
        have hb : 2 ^ A * (2 ^ S - 3 ^ (A + B)) + 2 ^ A * 3 ^ (A + B) = 2 ^ A * 2 ^ S := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
        omega
      have h2 : 2 ^ S < 32 * (2 ^ S - 3 ^ (A + B)) := by
        have hc' : 32 * (2 ^ S - 3 ^ (A + B)) + 32 * 3 ^ (A + B) = 32 * 2 ^ S := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
        omega
      have h3 : 32 * (2 ^ S - 3 ^ (A + B)) ≤ 2 ^ A * (2 ^ S - 3 ^ (A + B)) :=
        Nat.mul_le_mul_right _ hpowA
      omega
    have hB_bound : ∀ B₀, 3 ^ A * 3 ^ B₀ < (2 ^ A - 1) * 4 ^ B₀ → B < B₀ := by
      intro B₀ hbase
      by_contra hge
      have hgt := four_pow_beats_three_pow_mul hbase (by omega : B₀ ≤ B)
      rw [pow_add 3 A B] at hB_lock
      exact Nat.not_lt.mpr (le_trans (Nat.le_add_right _ _) hB_lock) hgt
    have hA_cases : A = 1 ∨ A = 2 ∨ A = 3 ∨ A = 4 ∨ A = 5 ∨ A = 6 ∨ A = 7 ∨ A = 8 := by omega
    rcases hA_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hB4 := hB_bound 4 (by decide)
      omega
    · have hB4 := hB_bound 4 (by decide)
      omega
    · have hB5 := hB_bound 5 (by decide)
      omega
    · have hB6 := hB_bound 6 (by decide)
      have hk_cases : 4 + B = 8 ∨ 4 + B = 9 := by omega
      rcases hk_cases with hk8' | hk9'
      · rw [hk8'] at hltD hlock
        have hS13 : 13 ≤ S := by
          by_contra h12
          have : 2 ^ S ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) (by omega)
          have : 2 ^ 12 < 3 ^ 8 := by decide
          omega
        have hpow : 2 ^ 13 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS13
        have : 15 * 2 ^ 13 > 16 * 3 ^ 8 := by decide
        have h15 : (2 ^ 4 - 1) = 15 := by decide
        have h16 : 2 ^ 4 = 16 := by decide
        rw [h15, h16] at hlock; omega
      · rw [hk9'] at hltD hlock
        have hS15 : 15 ≤ S := by
          by_contra h14
          have : 2 ^ S ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
          have : 2 ^ 14 < 3 ^ 9 := by decide
          omega
        have hpow : 2 ^ 15 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS15
        have : 15 * 2 ^ 15 > 16 * 3 ^ 9 := by decide
        have h15 : (2 ^ 4 - 1) = 15 := by decide
        have h16 : 2 ^ 4 = 16 := by decide
        rw [h15, h16] at hlock; omega
    · have hB8 := hB_bound 8 (by decide)
      exact hA5_kill (by decide) (by omega)
    · have hB9 := hB_bound 9 (by decide)
      exact hA5_kill (by decide) (by omega)
    · have hB11 := hB_bound 11 (by decide)
      exact hA5_kill (by decide) (by omega)
    · have hB12 := hB_bound 12 (by decide)
      exact hA5_kill (by decide) (by omega)
  have hk21 : 21 ≤ A + B := by
    by_contra hlt21
    have hgap := three_pow_ge_8_to_20_gap hk8 (by omega) hltD
    have hpowA : 32 ≤ 2 ^ A := by
      calc 32 = 2 ^ 5 := by decide
        _ ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 2 ^ A * (2 ^ S - 3 ^ (A + B)) ≤ 2 ^ S := by
      have ha : (2 ^ A - 1) * 2 ^ S + 2 ^ S = 2 ^ A * 2 ^ S := by
        calc (2 ^ A - 1) * 2 ^ S + 2 ^ S = ((2 ^ A - 1) + 1) * 2 ^ S := by ring
          _ = 2 ^ A * 2 ^ S := by rw [Nat.sub_add_cancel (by omega)]
      have hb : 2 ^ A * (2 ^ S - 3 ^ (A + B)) + 2 ^ A * 3 ^ (A + B) = 2 ^ A * 2 ^ S := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
      omega
    have h2 : 2 ^ S < 32 * (2 ^ S - 3 ^ (A + B)) := by
      have hc' : 32 * (2 ^ S - 3 ^ (A + B)) + 32 * 3 ^ (A + B) = 32 * 2 ^ S := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
      omega
    have h3 : 32 * (2 ^ S - 3 ^ (A + B)) ≤ 2 ^ A * (2 ^ S - 3 ^ (A + B)) :=
      Nat.mul_le_mul_right _ hpowA
    omega
  exact ⟨hA9, hk21⟩

/-- **Theorem 4 (Universal Generalized `1`-Valley `2`-Adic Carry-Lift, Exact Unimodal Coupling,
Super-Exponential `2^A`-Lock, & Zero-Sieve Elimination of ALL `1 ≤ A ≤ 8` and ALL `k ≤ 20`)**:
For EVERY `k`-step `3x + c` cycle (`c` odd) with `cyclicValleyCount 3 v k = 1` (generalizing `1`-circuits
to ARBITRARY descent count `B ≥ 1` and ARBITRARY descent shifts `d_1, ..., d_B ≥ 2`!):
1. **Universal `3x + c` (`c` odd) Generalized `1`-Valley Rigidity**:
   Rotating to the unique valley `r < k` yields `A ≥ 1` consecutive ascents (`v' = 1`) followed by
   `B ≥ 1` arbitrary descents (`v' ≥ 2`, `A + B = k`), with:
   - Exact `2`-adic carry-lift **`2 ^ (A + 1) ∣ (x r + c)`** and **`2 ^ (A + 1) ≤ x r + c`**,
   - Exact unimodal cycle-numerator bound **`cycNum 3 v' k + 2 * 2 ^ A * 3 ^ B ≤ 2 ^ S + 3 ^ k`**,
   - Exact coupled valley bound **`(x r - c) * (2 ^ S - 3 ^ k) + 2 * c * 2 ^ A * 3 ^ B ≤ 2 * c * 3 ^ k`**!
2. **Zero-Sieve `3x + 1` Super-Exponential `2^A`-Lock & Total Elimination of ALL `1 ≤ A ≤ 8` and `k ≤ 20`**:
   Every nontrivial generalized `1`-valley `3x + 1` cycle (`∀ i < k, 1 < x i`, ARBITRARY `B ≥ 1`,
   ARBITRARY `d_j ≥ 2`!) MUST satisfy:
   - **`9 ≤ A`**, **`21 ≤ k`**, and **`1,023 ≤ x r`** (`2 ^ 10 - 1`, 100% zero-sieve!),
   - **`(2 ^ A - 1) * 2 ^ S + 2 ^ A * 3 ^ B ≤ 2 ^ A * 3 ^ k`** and **`(2 ^ A - 1) * 4 ^ B + 3 ^ B ≤ 3 ^ k`**,
   - **`511 * 2 ^ S < 512 * 3 ^ k`**! -/
theorem universal_generalized_one_valley_carry_lift_superexponential_lock_and_zero_sieve_exclusions
    {c k : ℕ} {x v : ℕ → ℕ}
    (hcodd : c % 2 = 1) (hk : 1 ≤ k) (hch : CyclePlusChain 3 c x v k) (hcyc : x k = x 0)
    (hm1 : cyclicValleyCount 3 v k = 1) :
    let S := qShiftSum v k
    (∃ r < k, ∃ A B,
      1 ≤ A ∧ 1 ≤ B ∧ A + B = k ∧
      (∀ i < A, rotSeq v k r i = 1) ∧
      (∀ i, A ≤ i → i < k → 2 ≤ rotSeq v k r i) ∧
      2 ^ (A + 1) ∣ (x r + c) ∧
      2 ^ (A + 1) ≤ x r + c ∧
      cycNum 3 (rotSeq v k r) k + 2 * 2 ^ A * 3 ^ B ≤ 2 ^ S + 3 ^ k ∧
      (x r - c) * (2 ^ S - 3 ^ k) + 2 * c * 2 ^ A * 3 ^ B ≤ 2 * c * 3 ^ k) ∧
    (c = 1 → (∀ i < k, 1 < x i) →
      ∃ r < k, ∃ A B,
        A + B = k ∧ 9 ≤ A ∧ 1 ≤ B ∧ 1023 ≤ x r ∧ 21 ≤ k ∧
        (2 ^ A - 1) * 2 ^ S + 2 ^ A * 3 ^ B ≤ 2 ^ A * 3 ^ k ∧
        (2 ^ A - 1) * 4 ^ B + 3 ^ B ≤ 3 ^ k ∧
        511 * 2 ^ S < 512 * 3 ^ k) := by
  intro S
  have hc : 1 ≤ c := by omega
  have hvge1 : ∀ i < k, 1 ≤ v i := fun i hi => (hch.2 i hi).1
  obtain ⟨r, hr, A, B, hA1, hB1, hAB, hasc, hdes⟩ := one_valley_structure_q3 hk hvge1 hm1
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = S := qShiftSum_rot_full_52 hr
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc
  have hltD : 3 ^ k < 2 ^ S := hfund0.1
  have hfund' : (2 ^ S - 3 ^ k) * x r = c * cycNum 3 v' k := hfund0.2 r hr
  obtain ⟨hch', hcyc'⟩ := cyclePlus_rot_52 hr hch hcyc
  have hlift := one_valley_carry_lift_q3 hcodd (by omega : A ≤ k) hch' hasc
  have hx'0 : x ((r + 0) % k) = x r := by rw [Nat.add_zero, Nat.mod_eq_of_lt hr]
  rw [hx'0] at hlift
  have hascFlux : ascFlux 3 v' k k + 3 * (2 ^ A * 3 ^ B) = 3 * 3 ^ k := by
    have hdes' : ∀ i, A ≤ i → i < A + B → 2 ≤ v' i := by rwa [hAB]
    have h := one_valley_exact_ascFlux_q3 (v' := v') hasc hdes'
    rwa [hAB] at h
  have hthm1 := universal_general_shift_exact_flux_conservation_and_cyclic_run_symmetry
    (q := 3) (v₀ := 1) (k := k) (r := 0) (a := 0) (v := v')
    (by decide) (by decide) hk (by omega) (by decide) (by decide)
  have hcouple := hthm1.2.2.1 (by rwa [hS'])
  rw [hS'] at hcouple
  have hcyc_le : cycNum 3 v' k + 2 * 2 ^ A * 3 ^ B ≤ 2 ^ S + 3 ^ k := by
    have hqle : 3 * (cycNum 3 v' k + 2 * 2 ^ A * 3 ^ B) ≤ 3 * (2 ^ S + 3 ^ k) := by
      have hd1 : 3 - 2 ^ 1 = 1 := by decide
      have hd2 : 2 ^ (1 + 1) - 3 = 1 := by decide
      have h21 : 2 ^ 1 = 2 := by decide
      rw [hd1, hd2, h21, one_mul, one_mul] at hcouple
      have h3S : 3 * (2 ^ S - 3 ^ k) + 3 * 3 ^ k = 3 * 2 ^ S := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
      have h2A : 3 * (2 * 2 ^ A * 3 ^ B) = 2 * (3 * (2 ^ A * 3 ^ B)) := by ring
      linarith
    exact Nat.le_of_mul_le_mul_left hqle (by decide)
  have hval_le : (x r - c) * (2 ^ S - 3 ^ k) + 2 * c * 2 ^ A * 3 ^ B ≤ 2 * c * 3 ^ k := by
    have hcmul : c * cycNum 3 v' k + 2 * c * 2 ^ A * 3 ^ B ≤ c * 2 ^ S + c * 3 ^ k := by
      calc c * cycNum 3 v' k + 2 * c * 2 ^ A * 3 ^ B
          = c * (cycNum 3 v' k + 2 * 2 ^ A * 3 ^ B) := by ring
        _ ≤ c * (2 ^ S + 3 ^ k) := Nat.mul_le_mul_left c hcyc_le
        _ = c * 2 ^ S + c * 3 ^ k := by ring
    rw [← hfund'] at hcmul
    by_cases hle_c : c ≤ x r
    · have h1 : (x r - c) * (2 ^ S - 3 ^ k) + c * (2 ^ S - 3 ^ k) = (2 ^ S - 3 ^ k) * x r := by
        calc (x r - c) * (2 ^ S - 3 ^ k) + c * (2 ^ S - 3 ^ k)
            = ((x r - c) + c) * (2 ^ S - 3 ^ k) := by ring
          _ = x r * (2 ^ S - 3 ^ k) := by rw [Nat.sub_add_cancel hle_c]
          _ = (2 ^ S - 3 ^ k) * x r := by ring
      have h2 : c * (2 ^ S - 3 ^ k) + c * 3 ^ k = c * 2 ^ S := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
      have h3 : c * 3 ^ k + c * 3 ^ k = 2 * c * 3 ^ k := by ring
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega), zero_mul, Nat.zero_add]
      have h23 : 2 ^ A ≤ 3 ^ A := Nat.pow_le_pow_left (by decide) A
      calc 2 * c * 2 ^ A * 3 ^ B
          = (2 * c * 3 ^ B) * 2 ^ A := by ring
        _ ≤ (2 * c * 3 ^ B) * 3 ^ A := Nat.mul_le_mul_left _ h23
        _ = 2 * c * 3 ^ (A + B) := by rw [pow_add]; ring
        _ = 2 * c * 3 ^ k := by rw [hAB]
  refine ⟨⟨r, hr, A, B, hA1, hB1, hAB, hasc, hdes, hlift.2.1, hlift.2.2, hcyc_le, hval_le⟩, ?_⟩
  intro hceq hgt1
  subst hceq
  have h2A_ge2 : 2 ≤ 2 ^ A := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hA1
  have hxr_sub : 2 * (2 ^ A - 1) ≤ x r - 1 := by
    have h2pow : 2 ^ (A + 1) = 2 * 2 ^ A := by rw [pow_succ]; ring
    have := hlift.2.2
    omega
  have hlock : (2 ^ A - 1) * 2 ^ S + 2 ^ A * 3 ^ B ≤ 2 ^ A * 3 ^ k := by
    have h1 : 2 * ((2 ^ A - 1) * (2 ^ S - 3 ^ k) + 2 ^ A * 3 ^ B) ≤ 2 * 3 ^ k := by
      have hmono : 2 * (2 ^ A - 1) * (2 ^ S - 3 ^ k) ≤ (x r - 1) * (2 ^ S - 3 ^ k) :=
        Nat.mul_le_mul_right _ hxr_sub
      have h2 : 2 * ((2 ^ A - 1) * (2 ^ S - 3 ^ k) + 2 ^ A * 3 ^ B) =
          2 * (2 ^ A - 1) * (2 ^ S - 3 ^ k) + 2 * 1 * 2 ^ A * 3 ^ B := by ring
      have h3 : 2 * 1 * 3 ^ k = 2 * 3 ^ k := by ring
      omega
    have h2 : (2 ^ A - 1) * (2 ^ S - 3 ^ k) + 2 ^ A * 3 ^ B ≤ 3 ^ k :=
      Nat.le_of_mul_le_mul_left h1 (by decide)
    have h3 : (2 ^ A - 1) * (2 ^ S - 3 ^ k) + (2 ^ A - 1) * 3 ^ k = (2 ^ A - 1) * 2 ^ S := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
    have h4 : (2 ^ A - 1) * 3 ^ k + 3 ^ k = 2 ^ A * 3 ^ k := by
      calc (2 ^ A - 1) * 3 ^ k + 3 ^ k = ((2 ^ A - 1) + 1) * 3 ^ k := by ring
        _ = 2 ^ A * 3 ^ k := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hS_ge_A2B : A + 2 * B ≤ S := by
    rw [← hS']
    have hprefix : ∀ n, n ≤ A → qShiftSum v' n = n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih => intro hn; simp only [qShiftSum, ih (by omega), hasc n (by omega)]
    have htail : ∀ d, d ≤ B → A + 2 * d ≤ qShiftSum v' (A + d) := by
      intro d
      induction d with
      | zero => intro _; simp [hprefix A le_rfl]
      | succ d ih =>
        intro hdB
        rw [show A + (d + 1) = (A + d) + 1 by omega]
        simp only [qShiftSum]
        have := ih (by omega)
        have := hdes (A + d) (by omega) (by omega)
        omega
    have := htail B le_rfl
    rwa [hAB] at this
  have hB_lock : (2 ^ A - 1) * 4 ^ B + 3 ^ B ≤ 3 ^ k := by
    have hpowS : 2 ^ A * 4 ^ B ≤ 2 ^ S := by
      calc 2 ^ A * 4 ^ B = 2 ^ A * 2 ^ (2 * B) := by
            rw [show 4 ^ B = (2 ^ 2) ^ B by rfl, ← pow_mul]
        _ = 2 ^ (A + 2 * B) := (pow_add 2 A (2 * B)).symm
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS_ge_A2B
    have hmul : 2 ^ A * ((2 ^ A - 1) * 4 ^ B + 3 ^ B) ≤ 2 ^ A * 3 ^ k := by
      calc 2 ^ A * ((2 ^ A - 1) * 4 ^ B + 3 ^ B)
          = (2 ^ A - 1) * (2 ^ A * 4 ^ B) + 2 ^ A * 3 ^ B := by ring
        _ ≤ (2 ^ A - 1) * 2 ^ S + 2 ^ A * 3 ^ B :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hpowS) _
        _ ≤ 2 ^ A * 3 ^ k := hlock
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
  have hgt1' : ∀ i < A + B, 1 < (fun j => x ((r + j) % k)) i := by
    intro i _; exact hgt1 ((r + i) % k) (Nat.mod_lt _ (by omega))
  have hchAB : CyclePlusChain 3 1 (fun j => x ((r + j) % k)) v' (A + B) := by rwa [hAB]
  have hcycAB : (fun j => x ((r + j) % k)) (A + B) = (fun j => x ((r + j) % k)) 0 := by rwa [hAB]
  have hdesAB : ∀ i, A ≤ i → i < A + B → 2 ≤ v' i := by rwa [hAB]
  have hlockAB : (2 ^ A - 1) * 2 ^ S + 2 ^ A * 3 ^ B ≤ 2 ^ A * 3 ^ (A + B) := by rwa [hAB]
  have hBlockAB : (2 ^ A - 1) * 4 ^ B + 3 ^ B ≤ 3 ^ (A + B) := by rwa [hAB]
  obtain ⟨hA9, hk21⟩ := one_valley_collatz_ge9_and_k_ge21 hA1 hB1 (by rw [hAB, hS']) hchAB hcycAB
    hgt1' hasc hdesAB hlockAB hBlockAB
  have hxr1023 : 1023 ≤ x r := by
    have hpow : 1024 ≤ 2 ^ (A + 1) := by
      calc 1024 = 2 ^ 10 := by decide
        _ ≤ 2 ^ (A + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have := hlift.2.2
    omega
  have h511 : 511 * 2 ^ S < 512 * 3 ^ k := by
    have h512 : 512 ≤ 2 ^ A := by
      calc 512 = 2 ^ 9 := by decide
        _ ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hA9
    have hpos3B : 0 < 2 ^ A * 3 ^ B := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have h1 : 2 ^ A * (2 ^ S - 3 ^ k) < 2 ^ S := by
      have ha : (2 ^ A - 1) * 2 ^ S + 2 ^ S = 2 ^ A * 2 ^ S := by
        calc (2 ^ A - 1) * 2 ^ S + 2 ^ S = ((2 ^ A - 1) + 1) * 2 ^ S := by ring
          _ = 2 ^ A * 2 ^ S := by rw [Nat.sub_add_cancel (by omega)]
      have hb : 2 ^ A * (2 ^ S - 3 ^ k) + 2 ^ A * 3 ^ k = 2 ^ A * 2 ^ S := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
      omega
    have h2 : 512 * (2 ^ S - 3 ^ k) ≤ 2 ^ A * (2 ^ S - 3 ^ k) := Nat.mul_le_mul_right _ h512
    have h3 : 512 * (2 ^ S - 3 ^ k) + 512 * 3 ^ k = 512 * 2 ^ S := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
    omega
  exact ⟨r, hr, A, B, hAB, hA9, hB1, hxr1023, by omega, hlock, hB_lock, h511⟩

/-! ## §5. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Theorem 5 (Mandatory Triple Falsification of All-`r` Conservation, `2`-Step Pair-Spectrum,
All-`t` Harmonic Spectrum, Peak-Valley Dual Coupling, and Generalized `1`-Valley Rigidity across
`3x + 1`, `3x - 1`, `5x - 1`, ALL THREE Genuine Positive `5x + 1` Cycles, and Affine `3x + 5` / `3x + 13`)**:
Certifies with `0` non-standard assumptions (`decide`) that:
1. **Literal-Equality Peak & Harmonic Witnesses**: `3x + 1 {1}` (`t = 3: 16 = 16`, peak `6 = 6`) and
   `3x + 5 {5}` (`t = 3: 80 = 80`, peak `30 = 30`).
2. **Literal-Equality Generalized `1`-Valley Affine Witness `3x + 5 {23, 37, 29}` (`A = 1, B = 2, k = 3, S = 5`)**:
   Attains LITERAL EQUALITY on BOTH `cycNum + 2 * 2^A * 3^B = 2^S + 3^k` (`23 + 36 = 59 = 32 + 27`) AND
   `(x_0 - c) * (2^S - 3^k) + 2 * c * 2^A * 3^B = 2 * c * 3^k` (`90 + 180 = 270 = 270`), plus `2`-step pair
   `380 ≤ 480`, `t = 3` harmonic `1,120 ≤ 1,280`, and peak lower bound `540 ≤ 630`!
3. **Razor-Sharp `2`-Step Pair-Spectrum Affine Witness `3x + 13 {319, 485, 367, 557, 421}` (`k = 5, S = 8, P_4 = 1, P_{≥5} = 0`)**:
   `2 * (319 + 39) * 13 = 9,308 ≤ 9,984 = 3 * 13 * 256`, `t = 3` harmonic `34,528 ≤ 39,936`, and peak `18,954 ≤ 22,230`!
4. **ALL THREE Genuine Positive `5x + 1` `1`-Valley Cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`)**:
   Satisfy `t = 3` harmonic, `t = 2` `v_desc = v₀ + 2` tightening (`160 ≤ 200` on `{1, 3}`!), AND `2`-step pair bounds
   (`196 ≤ 320`, `732 ≤ 2,560`, `948 ≤ 1,280`), falsifying `3x + 1`'s `1`-valley `A ≤ 8` kills!
5. **Negative-Sign `3x - 1` Witnesses**: `{5, 7}` (`k = 2, r = 2: 120 ≤ 144`, `1`-valley `A = 1, B = 1`) and
   `{17, 25, 37, 55, 41, 61, 91}` (`k = 7, r = 2: 51,708 ≤ 113,724`)! -/
theorem falsification_all_r_flux_pair_spectrum_harmonic_peak_valley_and_one_valley_triple_witnesses :
    -- (1) Exact equality witnesses 3x+1 {1} & 3x+5 {5}
    (((2 : ℕ) ^ 2 * 1 = 3 * 1 + 1 ∧
        (8 : ℕ) * (1 * 1 + 1) * (2 ^ 2 - 3 ^ 1) = 1 * 4 * 2 ^ 2 ∧
        (1 : ℕ) * 2 * 3 ^ 1 = 3 * (1 * 1 + 1) * (2 ^ 2 - 3 ^ 1)) ∧
     ((2 : ℕ) ^ 2 * 5 = 3 * 5 + 5 ∧
        (8 : ℕ) * (1 * 5 + 5) * (2 ^ 2 - 3 ^ 1) = 5 * 4 * 2 ^ 2 ∧
        (5 : ℕ) * 2 * 3 ^ 1 = 3 * (1 * 5 + 5) * (2 ^ 2 - 3 ^ 1))) ∧
    -- (2) Generalized 1-valley literal equality witness 3x+5 {23, 37, 29} (A=1, B=2, k=3, S=5)
    ((2 : ℕ) ^ 1 * 37 = 3 * 23 + 5 ∧ (2 : ℕ) ^ 2 * 29 = 3 * 37 + 5 ∧ (2 : ℕ) ^ 2 * 23 = 3 * 29 + 5 ∧
      (23 : ℕ) + 2 * 2 ^ 1 * 3 ^ 2 = 2 ^ 5 + 3 ^ 3 ∧
      (23 - 5 : ℕ) * (2 ^ 5 - 3 ^ 3) + 2 * 5 * 2 ^ 1 * 3 ^ 2 = 2 * 5 * 3 ^ 3 ∧
      (2 : ℕ) * (1 * 23 + 3 * 5) * (2 ^ 5 - 3 ^ 3) ≤ 3 * 5 * (1 + 2 * 0) * 2 ^ 5 ∧
      (8 : ℕ) * (1 * 23 + 5) * (2 ^ 5 - 3 ^ 3) ≤ 5 * 8 * 2 ^ 5 ∧
      (5 : ℕ) * 4 * 3 ^ 3 ≤ 3 * (1 * 37 + 5) * (2 ^ 5 - 3 ^ 3)) ∧
    -- (3) Razor-sharp r=2 witness 3x+13 {319..421} (k=5, S=8, P_4=1, P_{>=5}=0)
    ((2 : ℕ) ^ 1 * 485 = 3 * 319 + 13 ∧ (2 : ℕ) ^ 2 * 367 = 3 * 485 + 13 ∧
      (2 : ℕ) ^ 1 * 557 = 3 * 367 + 13 ∧ (2 : ℕ) ^ 2 * 421 = 3 * 557 + 13 ∧
      (2 : ℕ) ^ 2 * 319 = 3 * 421 + 13 ∧
      (2 : ℕ) * (1 * 319 + 3 * 13) * (2 ^ 8 - 3 ^ 5) ≤ 3 * 13 * (1 + 2 * 0) * 2 ^ 8 ∧
      (8 : ℕ) * (1 * 319 + 13) * (2 ^ 8 - 3 ^ 5) ≤ 13 * 12 * 2 ^ 8 ∧
      (13 : ℕ) * 6 * 3 ^ 5 ≤ 3 * (1 * 557 + 13) * (2 ^ 8 - 3 ^ 5)) ∧
    -- (4) ALL THREE genuine positive 5x+1 1-valley cycles: {1, 3}, {13, 33, 83}, {17, 43, 27}
    (((2 : ℕ) ^ 1 * 3 = 5 * 1 + 1 ∧ (2 : ℕ) ^ 4 * 1 = 5 * 3 + 1 ∧
        (8 : ℕ) * (1 * 1 + 1) * (2 ^ 5 - 5 ^ 2) ≤ 1 * 6 * 2 ^ 5 ∧
        (4 * 1 * 1 + 1 : ℕ) * 2 ^ 5 ≤ 4 * (1 * 1 + 1) * 5 ^ 2 ∧
        (2 : ℕ) * (9 * 1 + 5 * 1) * (2 ^ 5 - 5 ^ 2) ≤ 5 * 1 * (2 + 2 * 0) * 2 ^ 5) ∧
     ((2 : ℕ) ^ 1 * 33 = 5 * 13 + 1 ∧ (2 : ℕ) ^ 1 * 83 = 5 * 33 + 1 ∧
        (2 : ℕ) ^ 5 * 13 = 5 * 83 + 1 ∧
        (8 : ℕ) * (1 * 13 + 1) * (2 ^ 7 - 5 ^ 3) ≤ 1 * 7 * 2 ^ 7 ∧
        (2 : ℕ) * (9 * 13 + 5 * 1) * (2 ^ 7 - 5 ^ 3) ≤ 5 * 1 * (0 + 2 * 2) * 2 ^ 7) ∧
     ((2 : ℕ) ^ 1 * 43 = 5 * 17 + 1 ∧ (2 : ℕ) ^ 3 * 27 = 5 * 43 + 1 ∧
        (2 : ℕ) ^ 3 * 17 = 5 * 27 + 1 ∧
        (8 : ℕ) * (1 * 17 + 1) * (2 ^ 7 - 5 ^ 3) ≤ 1 * 8 * 2 ^ 7 ∧
        (2 : ℕ) * (9 * 17 + 5 * 1) * (2 ^ 7 - 5 ^ 3) ≤ 5 * 1 * (0 + 2 * 1) * 2 ^ 7)) ∧
    -- (5) Negative-sign 3x-1 witnesses {5, 7} (1-valley A=1, B=1) & {17..91}
    (((2 : ℕ) ^ 1 * 7 = 3 * 5 - 1 ∧ (2 : ℕ) ^ 2 * 5 = 3 * 7 - 1 ∧
        (3 : ℕ) * (7 * 5 + 5 * 1) * (3 ^ 2 - 2 ^ 3) ≤ 1 * 16 * 3 ^ 2) ∧
     ((2 : ℕ) ^ 1 * 25 = 3 * 17 - 1 ∧ (2 : ℕ) ^ 1 * 37 = 3 * 25 - 1 ∧
        (2 : ℕ) ^ 1 * 55 = 3 * 37 - 1 ∧ (2 : ℕ) ^ 2 * 41 = 3 * 55 - 1 ∧
        (2 : ℕ) ^ 1 * 61 = 3 * 41 - 1 ∧ (2 : ℕ) ^ 1 * 91 = 3 * 61 - 1 ∧
        (2 : ℕ) ^ 4 * 17 = 3 * 91 - 1 ∧
        (3 : ℕ) * (7 * 17 + 5 * 1) * (3 ^ 7 - 2 ^ 11) ≤ 1 * 52 * 3 ^ 7)) := by
  decide

end UniversalAllRMultiStepFluxConservationAndOneValleyRigidity

end
