module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Collatz.UniversalCycleNumeratorConjugacyExtremalSteinerRigidityAndTwoAdicQAdicDecodingZeroPNT
public import Collatz.UniversalGeneralShiftArgmaxArgminCycleSandwichHercherEliahouProximityAndZeroSieveSmallPeriodKillsZeroPNT
public import Collatz.UniversalGeneralShiftWeightConservationLocalValleyCollapseAndDescentSpectrumProximityZeroPNT
public import Collatz.UniversalAllRAllMHarmonicBlockSpectrumAllMValleyCarryLiftAndGeneralQOneValleyRigidityZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Exact All-`m` Peak-Valley Flux Telescoping, Valley-`argmax` & Peak-`argmin` Existence, `A_max` Exponential Dampening & Dual `A_min`–`A_max` Sandwich, Report `MH` `[MH2B]` `(a, D)` Valley-Depth Flux Conservation & Super-Exponential Deep-Descent Spectrum Ceilings, and Zero-Sieve `r = 5` Quintuple Rigidity (`∀ m ≥ 1`, `∀ a ≥ 1`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`, BOTH `q x + c` & `q x - c`, ZERO Baker/PNT/`Real.log`/Sieves)

This pure-theory module advances Pillar 2 across five unified fronts:

1. **§1. Exact All-`m` Peak-Valley Flux Telescoping Conservation & Universal Valley-`argmax` / Peak-`argmin` Rigidity (`∀ m ≥ 1`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`, BOTH `q x + c` & `q x - c`)**:
   - Define `valleyWeightSum q v k` and `peakWeightSum q v k` as the sums of `stepW q v k i` over all
     cyclic local valleys and cyclic local peaks.
   - **Exact All-`m` Peak-Valley Telescoping Identity (`∀ k ≥ 1`, `∀ v`, ZERO `m` restrictions!)**:
     * When `q < 2 ^ v (k - 1)`: `ascFlux q v k k + q * peakWeightSum q v k = q * valleyWeightSum q v k`.
     * When `2 ^ v (k - 1) < q`: `desFlux q v k k + q * peakWeightSum q v k = q * valleyWeightSum q v k`.
   - **Universal Valley-`argmax` & Dual Peak-`argmin` Existence (`∀ m ≥ 1`, BOTH `q^k < 2^S` & `2^S < q^k`)**:
     Rotating to any peak (resp. valley) and taking `argmax` (resp. `argmin`) of `stepW` guarantees a
     cyclic LOCAL VALLEY `r` with `∀ i < k, stepW q (rotSeq v k r) k i ≤ max (2^S, q^k)` AND a cyclic
     LOCAL PEAK `p` with `∀ i < k, min (q^k, 2^S) ≤ stepW q (rotSeq v k p) k i`!
   - **Universal All-`m` Sharp Peak-Valley Coupled Ceilings** (strictly sharpening Stage 636's `m`-valley
     bound AND unifying Stage 642's `m = 1` unimodal ceiling across ALL `m ≥ 1` simultaneously!):
     * `q x + c`: `∃ r < k, isValley r ∧ d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) + c * 2 ^ v₀ * peakWeightSum q (rotSeq v k r) k ≤ c * 2 ^ v₀ * (q ^ k + (m - 1) * 2 ^ S)`,
     * `q x - c`: `∃ r < k, isValley r ∧ d₂ * (d₁ * x r - c) * (q ^ k - 2 ^ S) + c * 2 ^ v₀ * peakWeightSum q (rotSeq v k r) k ≤ c * 2 ^ v₀ * ((m - 1) * q ^ k + 2 ^ S)`.

2. **§2. Universal All-`m` Maximum-Ascent-Run (`A_max`) Exponential Dampening Law & Dual `A_min`–`A_max` Sandwich (`∀ m ≥ 1`, `∀ A_max ≥ 1`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`)**:
   - Whenever every cyclic ascent run has length `≤ A_max` and every ascending step has `v_min ≤ v i`:
     **`2 ^ (v_min * A_max) * valleyWeightSum q v' k ≤ q ^ A_max * peakWeightSum q v' k`** at EVERY
     valley-starting rotation `v'`, dampening the `m`-valley ceiling by `1 - (2^{v_min} / q)^{A_max}`:
     `q ^ A_max * d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) ≤ c * 2 ^ v₀ * (q ^ A_max - 2 ^ (v_min * A_max)) * (q ^ k + (m - 1) * 2 ^ S)`.
   - Zero-sieve `3x + 1` corollaries (`∀ m ≥ 1`, `∀ i < k, 1 < x i`):
     * **`3 * 3 ^ A_max * (2 ^ S - 3 ^ k) ≤ (3 ^ A_max - 2 ^ A_max) * (3 ^ k + (m - 1) * 2 ^ S)`**,
     * `A_max = 1` (no consecutive `1`s): **`9 * (2 ^ S - 3 ^ k) ≤ 3 ^ k + (m - 1) * 2 ^ S`**
       (`m = 1 ⇒ 9 · 2^S ≤ 10 · 3^k`, `m = 2 ⇒ 8 · 2^S ≤ 10 · 3^k`, `m = 3 ⇒ 7 · 2^S ≤ 10 · 3^k`!),
     * **Dual `A_min`–`A_max` Super-Exponential Sandwich (`∀ m ≥ 1`)**:
       `3 ^ A_max * (2 ^ A_min - 1) * (2 ^ S - 3 ^ k) ≤ (3 ^ A_max - 2 ^ A_max) * (3 ^ k + (m - 1) * 2 ^ S)`,
       and depth-`1` strip kill `2 * 3 ^ k < 2 ^ S → 3 ^ A_max * (2 ^ A_min - 1) < (2 * m - 1) * (3 ^ A_max - 2 ^ A_max)`!

3. **§3. Report `MH` `[MH2B]` Universal Sliding-Window & `(a, D)` Valley-Depth Flux-Conservation Theorem + Super-Exponential Deep-Descent Harmonic Spectrum Ceiling (`∀ a ≥ 1`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`)**:
   - Universal all-`r` sliding-window forcing (`∃ i < k, q ^ r < 2 ^ blockSum v k r i`), instantiating
     `3x + 1` `r = 1..5` (`≥ [2, 4, 5, 7, 8]`) and `5x + 1` `r = 1..4` (`≥ [3, 5, 7, 10]`).
   - Under `SeparatedDescent v k v_a a` (every `a`-step cyclic window contains at most one index with
     `v ≠ v_a`, holding for every `m`-circuit with `∀ t, a_t ≥ a`):
     * **`[MH2B]` Exact `(a, D)` Valley-Depth Forcing**: `∃ j < k, q ^ a < 2 ^ ((a - 1) * v_a + v j)`,
     * **Exact `a`-Block-to-Deep-Descent Multiplicity**: `blockShiftEq v k a ((a - 1) * v_a + d) = a * countShiftEq v d k`
       (`d ≠ v_a`) and `blockShiftGe v k a ((a - 1) * v_a + d) = a * countShiftGe v d k` (`v_a < d`),
     * **Exact `3x + 1` `(a, D)` Table (`a = 1..8`)**: `D = [2, 3, 3, 4, 4, 5, 6, 6]`,
     * **Super-Exponential `(a, m_h = 1)` Deep-Descent Harmonic Ceiling (`3x + 1`, `2 ≤ a ≤ k`)**:
       `2 * (d₁a * (2 ^ a - 1) + 3 ^ (a - 1)) * (2 ^ S - 3 ^ k) ≤ a * 3 ^ (a - 1) * (countShiftEq v Da k + 2 * countShiftGe v (Da + 1) k) * 2 ^ S` (`Da := v₀a + 2 - a`)!

4. **§4. Zero-Sieve `r = 5` Quintuple-Spectrum `3x + 1` Rigidity (`v₀₅ = 7, d₁₅ = 115`, Convergent `8/5 > log₂ 3`) & Dual `3x - c` `r = 2, 4` Block-Ascent Ceilings**:
   - `1 ≤ Q_8 + Q_{≥9}`, **`1772 * (2 ^ S - 3 ^ k) ≤ 81 * (Q_8 + 2 * Q_{≥9}) * 2 ^ S`**,
     **`7088 * (2 ^ S - 3 ^ k) ≤ 81 * (4 * Q_8 + 6 * Q_9 + 7 * Q_{10} + 8 * Q_{≥11}) * 2 ^ S`**,
     and sparse-quintuple proximity `Q_8 = 1 ∧ Q_{≥9} = 0 ⇒ 1691 * 2 ^ S ≤ 1772 * 3 ^ k` &
     `Q_8 ≤ 2 ∧ Q_{≥9} = 0 ⇒ 805 * 2 ^ S ≤ 886 * 3 ^ k`;
   - Dual `3x - c` `r = 2` (`d₂₂ = 7`, `minCycNum 3 2 = 5`) & `r = 4` (`d₂₄ = 47`, `minCycNum 3 4 = 65`) ceilings!

5. **§5. Mandatory 4-Way Sharp Falsification (`0` Non-Standard Assumptions, `decide`)**:
   Verifies exact peak-valley telescoping, `A_max` dampening, `[MH2B]` `(a, D)` tightness, and `r = 5`
   / `r = 2, 4` ceilings across `3x - 1 {1}, {5, 7}, {17..91}`, ALL THREE genuine positive `5x + 1` cycles
   `{1, 3}, {13, 33, 83}, {17, 43, 27}`, affine `3x + 5 {23, 37, 29}` & `3x + 243 {243 = 3^5}`, and
   `ℤ_{(2)} {5/7, 11/7}` (`a = 2, d = 3, 2^4 = 16 > 9` tight)!
-/

@[expose] public section

namespace UniversalAllMExactPeakValleyFluxTelescopingAndValleyDepthSpectrum

open UniversalNineFourthsAndAllOddQEntropy
open UniversalNegativeRationalRepulsionAndDualQXTheory
open UniversalCycleNumeratorRigidityAndDecoding
open UniversalGeneralShiftArgmaxArgminCycleSandwich
open UniversalGeneralShiftWeightConservationAndLocalValleyCollapse
open UniversalAllRAllMHarmonicBlockSpectrumAndAllMValleyCarryLift

/-! ## §0. Public Pure-`ℕ` Valley/Peak Weight Sums & Separated-Descent Predicate -/

/-- Sum of `stepW q v k i` over all cyclic local valleys `i < k` (`2 ^ v i < q ∧ q < 2 ^ v ((i + k - 1) % k)`). -/
def valleyWeightSum (q : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℕ :=
  sumPrefix53
    (fun i => if 2 ^ v i < q ∧ q < 2 ^ v ((i + k - 1) % k) then stepW q v k i else 0) k

/-- Sum of `stepW q v k i` over all cyclic local peaks `i < k` (`q < 2 ^ v i ∧ 2 ^ v ((i + k - 1) % k) < q`). -/
def peakWeightSum (q : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℕ :=
  sumPrefix53
    (fun i => if q < 2 ^ v i ∧ 2 ^ v ((i + k - 1) % k) < q then stepW q v k i else 0) k

/-- Every `a`-step cyclic window `[i, i + a)` mod `k` contains at most one index with `v ≠ v_a`
(equivalent to every two distinct non-`v_a` steps being at cyclic distance `≥ a`, e.g. every
`m`-circuit with all ascent parameters `a_j ≥ a`). -/
def SeparatedDescent (v : ℕ → ℕ) (k v_a a : ℕ) : Prop :=
  ∀ i < k, ∀ t₁ < a, ∀ t₂ < a, v ((i + t₁) % k) ≠ v_a → v ((i + t₂) % k) ≠ v_a → t₁ = t₂

/-! ## §0b. Private Pure-`ℕ` Helpers: Prefix Sums, Rotations, `argmax`/`argmin`, & Exact Telescoping -/

private theorem two_pow_lt_or_gt_odd_54 {q e : ℕ} (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) :
    2 ^ e < q ∨ q < 2 ^ e := by
  have hne : 2 ^ e ≠ q := by
    cases e with
    | zero => simp; omega
    | succ e =>
      intro heq
      have heven : 2 ^ (e + 1) % 2 = 0 := by rw [pow_succ]; omega
      omega
  omega

private theorem sumPrefix54_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ i < n, f i = g i) → sumPrefix53 f n = sumPrefix53 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [sumPrefix53]
    rw [ih (fun i hi => hfg i (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem sumPrefix54_add (f : ℕ → ℕ) (a : ℕ) :
    ∀ b, sumPrefix53 f (a + b) = sumPrefix53 f a + sumPrefix53 (fun j => f (a + j)) b := by
  intro b
  induction b with
  | zero => simp [sumPrefix53]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [sumPrefix53, ih]; omega

private theorem sumPrefix54_add_fun (f g : ℕ → ℕ) :
    ∀ n, sumPrefix53 (fun i => f i + g i) n = sumPrefix53 f n + sumPrefix53 g n := by
  intro n
  induction n with
  | zero => simp [sumPrefix53]
  | succ n ih => simp only [sumPrefix53, ih]; omega

private theorem sumPrefix54_mul_left (c : ℕ) (f : ℕ → ℕ) :
    ∀ n, c * sumPrefix53 f n = sumPrefix53 (fun i => c * f i) n := by
  intro n
  induction n with
  | zero => simp [sumPrefix53]
  | succ n ih => simp only [sumPrefix53, Nat.mul_add, ih]

private theorem sumPrefix54_le {f g : ℕ → ℕ} :
    ∀ n, (∀ i < n, f i ≤ g i) → sumPrefix53 f n ≤ sumPrefix53 g n := by
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hle
    simp only [sumPrefix53]
    have h1 := ih (fun i hi => hle i (by omega))
    have h2 := hle n (Nat.lt_succ_self n)
    omega

private theorem sumPrefix54_const (c : ℕ) :
    ∀ n, sumPrefix53 (fun _ => c) n = n * c := by
  intro n
  induction n with
  | zero => simp [sumPrefix53]
  | succ n ih => simp only [sumPrefix53, ih, Nat.succ_mul]

private theorem sumPrefix54_swap (F : ℕ → ℕ → ℕ) (k : ℕ) :
    ∀ a, sumPrefix53 (fun i => sumPrefix53 (fun t => F i t) a) k =
      sumPrefix53 (fun t => sumPrefix53 (fun i => F i t) k) a := by
  intro a
  induction a with
  | zero =>
    simp only [sumPrefix53]
    have h0 : sumPrefix53 (fun _ => 0) k = 0 := by rw [sumPrefix54_const, mul_zero]
    exact h0
  | succ a ih =>
    simp only [sumPrefix53]
    rw [sumPrefix54_add_fun, ih]

private theorem sumPrefix54_rot_mod (F : ℕ → ℕ) {k rot : ℕ} (hrot : rot < k) :
    sumPrefix53 (fun i => F ((rot + i) % k)) k = sumPrefix53 F k := by
  have hsplit1 : sumPrefix53 (fun i => F ((rot + i) % k)) k =
      sumPrefix53 (fun i => F ((rot + i) % k)) (k - rot) +
      sumPrefix53 (fun j => F ((rot + (k - rot + j)) % k)) rot := by
    have h := sumPrefix54_add (fun i => F ((rot + i) % k)) (k - rot) rot
    rwa [show k - rot + rot = k by omega] at h
  have hsplit2 : sumPrefix53 F k =
      sumPrefix53 F rot + sumPrefix53 (fun j => F (rot + j)) (k - rot) := by
    have h := sumPrefix54_add F rot (k - rot)
    rwa [show rot + (k - rot) = k by omega] at h
  have hpart1 : sumPrefix53 (fun i => F ((rot + i) % k)) (k - rot) =
      sumPrefix53 (fun j => F (rot + j)) (k - rot) := by
    apply sumPrefix54_congr
    intro i hi; rw [Nat.mod_eq_of_lt (by omega)]
  have hpart2 : sumPrefix53 (fun j => F ((rot + (k - rot + j)) % k)) rot = sumPrefix53 F rot := by
    apply sumPrefix54_congr
    intro j hj
    rw [show rot + (k - rot + j) = j + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem countPrefix_eq_sumPrefix54 (f : ℕ → Bool) :
    ∀ n, countPrefix f n = sumPrefix53 (fun i => if f i then 1 else 0) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [countPrefix, sumPrefix53, ih]

private theorem exists_of_countPrefix_pos_54 (f : ℕ → Bool) :
    ∀ n, 1 ≤ countPrefix f n → ∃ i < n, f i = true := by
  intro n
  induction n with
  | zero => intro h; simp [countPrefix] at h
  | succ n ih =>
    intro h
    simp only [countPrefix] at h
    cases hfn : f n with
    | true => exact ⟨n, Nat.lt_succ_self n, hfn⟩
    | false =>
      rw [hfn] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨i, hi, hfi⟩ := ih h
      exact ⟨i, by omega, hfi⟩

private theorem exists_argmax_lt_54 (f : ℕ → ℕ) :
    ∀ n, 1 ≤ n → ∃ r < n, ∀ i < n, f i ≤ f r := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    cases n with
    | zero =>
      refine ⟨0, Nat.lt_succ_self 0, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this; exact le_rfl
    | succ m =>
      obtain ⟨r, hr, hmax⟩ := ih (by omega)
      by_cases hcmp : f r ≤ f (m + 1)
      · refine ⟨m + 1, Nat.lt_succ_self _, fun i hi => ?_⟩
        by_cases hil : i = m + 1
        · subst hil; exact le_rfl
        · exact le_trans (hmax i (by omega)) hcmp
      · refine ⟨r, by omega, fun i hi => ?_⟩
        by_cases hil : i = m + 1
        · subst hil; omega
        · exact hmax i (by omega)

private theorem exists_argmin_lt_54 (f : ℕ → ℕ) :
    ∀ n, 1 ≤ n → ∃ r < n, ∀ i < n, f r ≤ f i := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    cases n with
    | zero =>
      refine ⟨0, Nat.lt_succ_self 0, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this; exact le_rfl
    | succ m =>
      obtain ⟨r, hr, hmin⟩ := ih (by omega)
      by_cases hcmp : f (m + 1) ≤ f r
      · refine ⟨m + 1, Nat.lt_succ_self _, fun i hi => ?_⟩
        by_cases hil : i = m + 1
        · subst hil; exact le_rfl
        · exact le_trans hcmp (hmin i (by omega))
      · refine ⟨r, by omega, fun i hi => ?_⟩
        by_cases hil : i = m + 1
        · subst hil; omega
        · exact hmin i (by omega)

private theorem stepW_recurrence_54 {q k i : ℕ} {v : ℕ → ℕ} (hi : i < k) :
    2 ^ v i * stepW q v k i = q * stepW q v k (i + 1) := by
  unfold stepW
  have hexp : k - i = (k - (i + 1)) + 1 := by omega
  rw [hexp, pow_succ]
  simp only [qShiftSum, pow_add]
  ring

private theorem stepW_pos_54 {q k i : ℕ} {v : ℕ → ℕ} (hq : 1 ≤ q) : 0 < stepW q v k i := by
  unfold stepW
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))

private theorem qShiftSum_add_54 (v : ℕ → ℕ) (a : ℕ) :
    ∀ b, qShiftSum v (a + b) = qShiftSum v a + qShiftSum (fun j => v (a + j)) b := by
  intro b
  induction b with
  | zero => simp [qShiftSum]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [qShiftSum, ih]; omega

private theorem qShiftSum_congr_54 {f g : ℕ → ℕ} :
    ∀ n, (∀ i < n, f i = g i) → qShiftSum f n = qShiftSum g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [qShiftSum]
    rw [ih (fun i hi => hfg i (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem qShiftSum_rot_split_54 {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
    (∀ i ≤ k - r, qShiftSum (rotSeq v k r) i + qShiftSum v r = qShiftSum v (r + i)) ∧
    (∀ i, k - r ≤ i → i ≤ k →
      qShiftSum (rotSeq v k r) i + qShiftSum v r =
        qShiftSum v k + qShiftSum v (i - (k - r))) := by
  have hpart1 : ∀ i ≤ k - r, qShiftSum (rotSeq v k r) i + qShiftSum v r = qShiftSum v (r + i) := by
    intro i hi
    have h1 : qShiftSum (rotSeq v k r) i = qShiftSum (fun j => v (r + j)) i := by
      apply qShiftSum_congr_54
      intro j hj
      unfold rotSeq
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [h1, qShiftSum_add_54 v r i]; omega
  have hpart2 : ∀ i, k - r ≤ i → i ≤ k →
      qShiftSum (rotSeq v k r) i + qShiftSum v r =
        qShiftSum v k + qShiftSum v (i - (k - r)) := by
    intro i hge hle
    have hsplit : qShiftSum (rotSeq v k r) i =
        qShiftSum (rotSeq v k r) (k - r) +
        qShiftSum (fun j => rotSeq v k r ((k - r) + j)) (i - (k - r)) := by
      have h := qShiftSum_add_54 (rotSeq v k r) (k - r) (i - (k - r))
      rwa [show (k - r) + (i - (k - r)) = i by omega] at h
    have htail : qShiftSum (fun j => rotSeq v k r ((k - r) + j)) (i - (k - r)) =
        qShiftSum v (i - (k - r)) := by
      apply qShiftSum_congr_54
      intro j hj
      unfold rotSeq
      rw [show r + (k - r + j) = j + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hkr := hpart1 (k - r) le_rfl
    rw [show r + (k - r) = k by omega] at hkr
    omega
  exact ⟨hpart1, hpart2⟩

private theorem qShiftSum_rot_full_54 {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
    qShiftSum (rotSeq v k r) k = qShiftSum v k := by
  have h := (qShiftSum_rot_split_54 (v := v) hr).2 k (by omega) le_rfl
  rw [show k - (k - r) = r by omega] at h; omega

private theorem rot_rotSeq_54 {v : ℕ → ℕ} {k p r : ℕ} :
    rotSeq (rotSeq v k p) k r = rotSeq v k ((p + r) % k) := by
  funext i
  unfold rotSeq
  rw [Nat.add_mod p ((r + i) % k) k, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_mod ((p + r) % k) i k, Nat.mod_mod, ← Nat.add_mod,
    show p + (r + i) = p + r + i by omega]

private theorem rot_stepW_mul_54 {q k r i : ℕ} {v : ℕ → ℕ} (hr : r < k) (hi : i < k) :
    (i < k - r → stepW q (rotSeq v k r) k i * stepW q v k r = q ^ k * stepW q v k (r + i)) ∧
    (k - r ≤ i → stepW q (rotSeq v k r) k i * stepW q v k r =
      2 ^ qShiftSum v k * stepW q v k (i - (k - r))) := by
  obtain ⟨hs1, hs2⟩ := qShiftSum_rot_split_54 (v := v) hr
  constructor
  · intro hir
    unfold stepW
    have hpow2 : 2 ^ qShiftSum (rotSeq v k r) i * 2 ^ qShiftSum v r = 2 ^ qShiftSum v (r + i) := by
      rw [← pow_add, hs1 i (by omega)]
    have hpowq : q ^ (k - i) * q ^ (k - r) = q ^ k * q ^ (k - (r + i)) := by
      rw [← pow_add, ← pow_add, show k - i + (k - r) = k + (k - (r + i)) by omega]
    calc (2 ^ qShiftSum (rotSeq v k r) i * q ^ (k - i)) * (2 ^ qShiftSum v r * q ^ (k - r))
        = (2 ^ qShiftSum (rotSeq v k r) i * 2 ^ qShiftSum v r) * (q ^ (k - i) * q ^ (k - r)) := by ring
      _ = 2 ^ qShiftSum v (r + i) * (q ^ k * q ^ (k - (r + i))) := by rw [hpow2, hpowq]
      _ = q ^ k * (2 ^ qShiftSum v (r + i) * q ^ (k - (r + i))) := by ring
  · intro hir
    unfold stepW
    have hpow2 : 2 ^ qShiftSum (rotSeq v k r) i * 2 ^ qShiftSum v r =
        2 ^ qShiftSum v k * 2 ^ qShiftSum v (i - (k - r)) := by
      rw [← pow_add, ← pow_add, hs2 i hir (by omega)]
    have hpowq : q ^ (k - i) * q ^ (k - r) = q ^ (k - (i - (k - r))) := by
      rw [← pow_add, show k - i + (k - r) = k - (i - (k - r)) by omega]
    calc (2 ^ qShiftSum (rotSeq v k r) i * q ^ (k - i)) * (2 ^ qShiftSum v r * q ^ (k - r))
        = (2 ^ qShiftSum (rotSeq v k r) i * 2 ^ qShiftSum v r) * (q ^ (k - i) * q ^ (k - r)) := by ring
      _ = (2 ^ qShiftSum v k * 2 ^ qShiftSum v (i - (k - r))) * q ^ (k - (i - (k - r))) := by
          rw [hpow2, hpowq]
      _ = 2 ^ qShiftSum v k * (2 ^ qShiftSum v (i - (k - r)) * q ^ (k - (i - (k - r)))) := by ring

private theorem collatz_gt1_implies_ge7_54 {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hch : CyclePlusChain 3 1 x v k) (hcyc : x k = x 0)
    (hgt1 : ∀ i < k, 1 < x i) : ∀ i < k, 7 ≤ x i := by
  have hne3 : ∀ i < k, x i ≠ 3 := by
    intro i hi hx3
    have hstep1 := (hch.2 i hi).2
    rw [hx3] at hstep1
    have hodd1 : x (i + 1) % 2 = 1 := (hch.1 (i + 1) (by omega)).2
    have hv1 : v i = 1 := by
      have hv_ge : 1 ≤ v i := (hch.2 i hi).1
      by_contra hne
      have hge2 : 2 ≤ v i := by omega
      have h4 : 4 ∣ 2 ^ v i := by
        rw [show v i = (v i - 2) + 2 by omega, pow_add]; exact ⟨2 ^ (v i - 2), by ring⟩
      have : 4 ∣ 10 := by
        obtain ⟨t, ht⟩ := h4
        exact ⟨t * x (i + 1), by nlinarith⟩
      omega
    rw [hv1, pow_one] at hstep1
    have hx_next : x (i + 1) = 5 := by omega
    set j := (i + 1) % k
    have hj : j < k := Nat.mod_lt _ (by omega)
    have hxj : x j = 5 := by
      by_cases hil : i + 1 = k
      · dsimp only [j]; rw [hil, Nat.mod_self, ← hcyc, ← hil]; exact hx_next
      · dsimp only [j]; rw [Nat.mod_eq_of_lt (by omega)]; exact hx_next
    have hstep2 := (hch.2 j hj).2
    rw [hxj] at hstep2
    have hodd2 : x (j + 1) % 2 = 1 := (hch.1 (j + 1) (by omega)).2
    have hx_end : x (j + 1) = 1 := by
      have hv_le : v j ≤ 4 := by
        by_contra hgt4
        have hge5 : 5 ≤ v j := by omega
        have h32 : 32 ≤ 2 ^ v j :=
          le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) hge5)
        have hpos : 1 ≤ x (j + 1) := (hch.1 (j + 1) (by omega)).1
        nlinarith
      have hcases : v j = 0 ∨ v j = 1 ∨ v j = 2 ∨ v j = 3 ∨ v j = 4 := by omega
      rcases hcases with h | h | h | h | h <;> rw [h] at hstep2 <;> omega
    have hgt1_end : 1 < x (j + 1) := by
      by_cases hjl : j + 1 = k
      · rw [hjl, hcyc]; exact hgt1 0 hk
      · exact hgt1 (j + 1) (by omega)
    omega
  have hne5 : ∀ i < k, x i ≠ 5 := by
    intro i hi hx5
    have hstep := (hch.2 i hi).2
    rw [hx5] at hstep
    have hodd : x (i + 1) % 2 = 1 := (hch.1 (i + 1) (by omega)).2
    have hx_end : x (i + 1) = 1 := by
      have hv_le : v i ≤ 4 := by
        by_contra hgt4
        have hge5 : 5 ≤ v i := by omega
        have h32 : 32 ≤ 2 ^ v i :=
          le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) hge5)
        have hpos : 1 ≤ x (i + 1) := (hch.1 (i + 1) (by omega)).1
        nlinarith
      have hcases : v i = 0 ∨ v i = 1 ∨ v i = 2 ∨ v i = 3 ∨ v i = 4 := by omega
      rcases hcases with h | h | h | h | h <;> rw [h] at hstep <;> omega
    have hgt1_end : 1 < x (i + 1) := by
      by_cases hil : i + 1 = k
      · rw [hil, hcyc]; exact hgt1 0 hk
      · exact hgt1 (i + 1) (by omega)
    omega
  intro i hi
  have hgt := hgt1 i hi
  have hodd := (hch.1 i (by omega)).2
  have h3 := hne3 i hi
  have h5 := hne5 i hi
  omega

/-! ## §1. Exact All-`m` Peak-Valley Flux Telescoping Conservation & Valley-`argmax` / Peak-`argmin` Rigidity -/

/-- Exact prefix invariant proving all-`m` peak-valley flux telescoping for ALL `k ≥ 1`, ALL odd `q ≥ 3`,
and ALL shift sequences `v` (ZERO restrictions on `m`!). -/
private theorem exact_peak_valley_telescoping_prefix {q k : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hk : 1 ≤ k) :
    ∀ n, 1 ≤ n → n ≤ k →
      ascFlux q v k n +
        q * sumPrefix53 (fun i => if q < 2 ^ v i ∧ 2 ^ v ((i + k - 1) % k) < q then stepW q v k i else 0) n +
        (if 2 ^ v (n - 1) < q then q * stepW q v k n else 0) =
      q * sumPrefix53 (fun i => if 2 ^ v i < q ∧ q < 2 ^ v ((i + k - 1) % k) then stepW q v k i else 0) n +
        (if 2 ^ v (k - 1) < q then q * stepW q v k 0 else 0) := by
  intro n
  induction n with
  | zero => intro h1 _; omega
  | succ n ih =>
    intro _ hnk
    cases n with
    | zero =>
      simp only [ascFlux, sumPrefix53, Nat.zero_add, Nat.sub_self]
      have hmod0 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod0]
      have hrec0 := stepW_recurrence_54 (q := q) (v := v) (k := k) (i := 0) hk
      rw [Nat.zero_add] at hrec0
      rcases two_pow_lt_or_gt_odd_54 (e := v 0) hqodd hq3 with h0a | h0d <;>
        rcases two_pow_lt_or_gt_odd_54 (e := v (k - 1)) hqodd hq3 with hka | hkd
      · have hnot0 : ¬ (q < 2 ^ v 0) := by omega
        have hnotk : ¬ (q < 2 ^ v (k - 1)) := by omega
        simp only [h0a, hka, hnot0, hnotk, false_and, and_false, ↓reduceIte, mul_zero,
          Nat.add_zero, Nat.zero_add]
        have hsub : (q - 2 ^ v 0) * stepW q v k 0 + 2 ^ v 0 * stepW q v k 0 = q * stepW q v k 0 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt h0a)]
        omega
      · have hnot0 : ¬ (q < 2 ^ v 0) := by omega
        have hnotk : ¬ (2 ^ v (k - 1) < q) := by omega
        simp only [h0a, hkd, hnot0, hnotk, false_and, and_true, ↓reduceIte, mul_zero, Nat.add_zero]
        have hsub : (q - 2 ^ v 0) * stepW q v k 0 + 2 ^ v 0 * stepW q v k 0 = q * stepW q v k 0 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt h0a)]
        omega
      · have hnot0 : ¬ (2 ^ v 0 < q) := by omega
        simp only [h0d, hka, hnot0, false_and, and_true, ↓reduceIte, mul_zero, Nat.add_zero, Nat.zero_add]
      · have hnot0 : ¬ (2 ^ v 0 < q) := by omega
        have hnotk : ¬ (2 ^ v (k - 1) < q) := by omega
        simp only [h0d, hkd, hnot0, hnotk, false_and, and_false, ↓reduceIte, mul_zero, Nat.add_zero]
    | succ m =>
      have hprev := ih (by omega) (by omega)
      simp only [ascFlux, sumPrefix53, Nat.add_sub_cancel] at hprev ⊢
      have hmodm : (m + 1 + k - 1) % k = m := by
        rw [show m + 1 + k - 1 = m + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmodm]
      have hrecm := stepW_recurrence_54 (q := q) (v := v) (k := k) (i := m + 1) (by omega)
      rcases two_pow_lt_or_gt_odd_54 (e := v m) hqodd hq3 with hma | hmd <;>
        rcases two_pow_lt_or_gt_odd_54 (e := v (m + 1)) hqodd hq3 with hm1a | hm1d
      · have hnotm : ¬ (q < 2 ^ v m) := by omega
        have hnot1 : ¬ (q < 2 ^ v (m + 1)) := by omega
        simp only [hma, hm1a, hnotm, hnot1, false_and, and_false, ↓reduceIte, Nat.add_zero] at hprev ⊢
        have hsub : (q - 2 ^ v (m + 1)) * stepW q v k (m + 1) +
            2 ^ v (m + 1) * stepW q v k (m + 1) = q * stepW q v k (m + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hm1a)]
        omega
      · have hnot1 : ¬ (2 ^ v (m + 1) < q) := by omega
        simp only [hma, hm1d, hnot1, false_and, and_true, ↓reduceIte, Nat.add_zero, Nat.mul_add] at hprev ⊢
        omega
      · have hnotm : ¬ (2 ^ v m < q) := by omega
        have hnot1 : ¬ (q < 2 ^ v (m + 1)) := by omega
        simp only [hmd, hm1a, hnotm, hnot1, false_and, and_true, ↓reduceIte, Nat.add_zero, Nat.mul_add] at hprev ⊢
        have hsub : (q - 2 ^ v (m + 1)) * stepW q v k (m + 1) +
            2 ^ v (m + 1) * stepW q v k (m + 1) = q * stepW q v k (m + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hm1a)]
        omega
      · have hnotm : ¬ (2 ^ v m < q) := by omega
        have hnot1 : ¬ (2 ^ v (m + 1) < q) := by omega
        simp only [hmd, hm1d, hnotm, hnot1, false_and, and_false, ↓reduceIte, Nat.add_zero] at hprev ⊢
        exact hprev

private theorem exact_peak_valley_telescoping_both {q k : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hk : 1 ≤ k) :
    (q < 2 ^ v (k - 1) → ascFlux q v k k + q * peakWeightSum q v k = q * valleyWeightSum q v k) ∧
    (2 ^ v (k - 1) < q → desFlux q v k k + q * peakWeightSum q v k = q * valleyWeightSum q v k) := by
  have htel := exact_peak_valley_telescoping_prefix (v := v) hqodd hq3 hk k hk le_rfl
  unfold peakWeightSum valleyWeightSum
  constructor
  · intro hkd
    have hnot : ¬ (2 ^ v (k - 1) < q) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_zero] at htel
    exact htel
  · intro hka
    simp only [hka, ↓reduceIte] at htel
    have hW0 : stepW q v k 0 = q ^ k := by simp [stepW, qShiftSum]
    have hWk : stepW q v k k = 2 ^ qShiftSum v k := by simp [stepW]
    rw [hW0, hWk] at htel
    have hflux : desFlux q v k k + q * q ^ k = ascFlux q v k k + q * 2 ^ qShiftSum v k := by
      suffices h : ∀ n ≤ k, desFlux q v k n + q * stepW q v k 0 = ascFlux q v k n + q * stepW q v k n by
        have hk0 := h k le_rfl; rwa [hW0, hWk] at hk0
      intro n
      induction n with
      | zero => intro _; simp [desFlux, ascFlux]
      | succ n ih =>
        intro hnk
        have hp := ih (by omega)
        have hrec := stepW_recurrence_54 (q := q) (v := v) (k := k) (i := n) (by omega)
        simp only [desFlux, ascFlux]
        rcases two_pow_lt_or_gt_odd_54 (e := v n) hqodd hq3 with ha | hd
        · have hnot : ¬ (q < 2 ^ v n) := by omega
          simp only [ha, hnot, ↓reduceIte, Nat.add_zero]
          have hsub : (q - 2 ^ v n) * stepW q v k n + 2 ^ v n * stepW q v k n = q * stepW q v k n := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt ha)]
          omega
        · have hnot : ¬ (2 ^ v n < q) := by omega
          simp only [hd, hnot, ↓reduceIte, Nat.add_zero]
          have hsub : (2 ^ v n - q) * stepW q v k n + q * stepW q v k n = 2 ^ v n * stepW q v k n := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hd)]
          omega
    omega

/-- Universal Valley-`argmax` Existence (`∀ m ≥ 1`, BOTH `q^k < 2^S` and `2^S < q^k`):
Rotating first to any local peak `p` and then to `j* = argmax stepW` ALWAYS produces a cyclic
LOCAL VALLEY `r` where `stepW q (rotSeq v k r) k i ≤ max (2^S, q^k)` for ALL `i < k`! -/
private theorem exists_valley_argmax_54 {q k : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hm1 : 1 ≤ cyclicValleyCount q v k) :
    ∃ r < k,
      (2 ^ v r < q ∧ q < 2 ^ v ((r + k - 1) % k)) ∧
      (q ^ k < 2 ^ qShiftSum v k → ∀ i < k, stepW q (rotSeq v k r) k i ≤ 2 ^ qShiftSum v k) ∧
      (2 ^ qShiftSum v k < q ^ k → ∀ i < k, stepW q (rotSeq v k r) k i ≤ q ^ k) := by
  -- Step 1: Since cyclicValleyCount = cyclicDescentRunCount ≥ 1, find a cyclic local peak p!
  have hlog : ∃ v₀, 2 ^ v₀ < q ∧ q < 2 ^ (v₀ + 1) := by
    have hbr : ∀ n, 3 ≤ n → ∃ v₀, 2 ^ v₀ ≤ n ∧ n < 2 ^ (v₀ + 1) := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro hn
        by_cases hn3 : n + 1 = 3
        · exact ⟨1, by omega, by omega⟩
        · obtain ⟨v₀, h1, h2⟩ := ih (by omega)
          by_cases hlt : n + 1 < 2 ^ (v₀ + 1)
          · exact ⟨v₀, by omega, hlt⟩
          · refine ⟨v₀ + 1, by omega, ?_⟩
            rw [pow_succ]; omega
    obtain ⟨v₀, h1, h2⟩ := hbr q hq3
    have hne : 2 ^ v₀ ≠ q := by
      rcases two_pow_lt_or_gt_odd_54 (e := v₀) hqodd hq3 with hlt | hgt <;> omega
    exact ⟨v₀, by omega, h2⟩
  obtain ⟨v₀, hlo, hhi⟩ := hlog
  have hsym := (universal_general_shift_exact_flux_conservation_and_cyclic_run_symmetry
    (q := q) (v₀ := v₀) (k := k) (r := 0) (a := 0) (v := v) hqodd hq3 hk (by omega) hlo hhi).2.1.2.2.1
  have hpk_pos : 1 ≤ cyclicDescentRunCount q v k := by omega
  obtain ⟨p, hp, hpk⟩ := exists_of_countPrefix_pos_54 _ k hpk_pos
  rw [decide_eq_true_eq] at hpk
  -- Step 2: Rotate v to start at peak p: v₁ := rotSeq v k p, so q < 2^v₁ 0 and 2^v₁ (k-1) < q!
  set v₁ := rotSeq v k p
  have hv1_0 : q < 2 ^ v₁ 0 := by
    dsimp only [v₁, rotSeq]; rw [Nat.add_zero, Nat.mod_eq_of_lt hp]; exact hpk.1
  have hv1_last : 2 ^ v₁ (k - 1) < q := by
    dsimp only [v₁, rotSeq]
    rw [show p + (k - 1) = p + k - 1 by omega]
    exact hpk.2
  -- Step 3: Take j* = argmax stepW q v₁ k on [0, k). Prove j* is ALWAYS a local valley of v₁!
  obtain ⟨j, hj, hmax⟩ := exists_argmax_lt_54 (stepW q v₁ k) k hk
  have hj_ne0 : j ≠ 0 := by
    intro hj0
    subst hj0
    have hrec0 := stepW_recurrence_54 (q := q) (v := v₁) (k := k) (i := 0) hk
    rw [Nat.zero_add] at hrec0
    have hW0_pos : 0 < stepW q v₁ k 0 := stepW_pos_54 (by omega)
    have hltW : q * stepW q v₁ k 0 < q * stepW q v₁ k 1 := by
      rw [← hrec0]; exact Nat.mul_lt_mul_of_pos_right hv1_0 hW0_pos
    have h1lt : 1 < k := by
      by_contra hle1
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [Nat.sub_self] at hv1_last
      omega
    have hle0 := hmax 1 h1lt
    have hle0q : q * stepW q v₁ k 1 ≤ q * stepW q v₁ k 0 := Nat.mul_le_mul_left q hle0
    omega
  have hj_prev_des : q < 2 ^ v₁ (j - 1) := by
    have hrec := stepW_recurrence_54 (q := q) (v := v₁) (k := k) (i := j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at hrec
    have hle := hmax (j - 1) (by omega)
    have hWpos : 0 < stepW q v₁ k (j - 1) := stepW_pos_54 (by omega)
    rcases two_pow_lt_or_gt_odd_54 (e := v₁ (j - 1)) hqodd hq3 with ha | hd
    · exfalso
      have h1 : 2 ^ v₁ (j - 1) * stepW q v₁ k (j - 1) < q * stepW q v₁ k (j - 1) :=
        Nat.mul_lt_mul_of_pos_right ha hWpos
      have h2 : q * stepW q v₁ k (j - 1) ≤ q * stepW q v₁ k j := Nat.mul_le_mul_left q hle
      omega
    · exact hd
  have hj_asc : 2 ^ v₁ j < q := by
    by_cases hjl : j + 1 = k
    · rw [show j = k - 1 by omega]; exact hv1_last
    · have hrec := stepW_recurrence_54 (q := q) (v := v₁) (k := k) (i := j) hj
      have hle := hmax (j + 1) (by omega)
      have hWpos : 0 < stepW q v₁ k j := stepW_pos_54 (by omega)
      rcases two_pow_lt_or_gt_odd_54 (e := v₁ j) hqodd hq3 with ha | hd
      · exact ha
      · exfalso
        have h1 : q * stepW q v₁ k j < 2 ^ v₁ j * stepW q v₁ k j :=
          Nat.mul_lt_mul_of_pos_right hd hWpos
        have h2 : q * stepW q v₁ k (j + 1) ≤ q * stepW q v₁ k j := Nat.mul_le_mul_left q hle
        omega
  -- Step 4: Set r := (p + j) % k, so rotSeq v k r = rotSeq v₁ k j!
  set r := (p + j) % k
  have hr : r < k := Nat.mod_lt _ (by omega)
  have hrot_eq : rotSeq v k r = rotSeq v₁ k j := by
    dsimp only [v₁, r]; exact (rot_rotSeq_54 (v := v) (k := k) (p := p) (r := j)).symm
  have hval_r : 2 ^ v r < q ∧ q < 2 ^ v ((r + k - 1) % k) := by
    constructor
    · exact hj_asc
    · have hmod_prev : (r + k - 1) % k = (p + (j - 1)) % k := by
        dsimp only [r]
        have h1 : ((p + j) % k + (k - 1)) % k = (p + j + (k - 1)) % k := by
          rw [Nat.add_mod ((p + j) % k), Nat.mod_mod, ← Nat.add_mod]
        have h2 : (p + j) % k + k - 1 = (p + j) % k + (k - 1) := by omega
        rw [h2, h1, show p + j + (k - 1) = (p + (j - 1)) + k by omega, Nat.add_mod_right]
      rw [hmod_prev]; exact hj_prev_des
  have hS1 : qShiftSum v₁ k = qShiftSum v k := qShiftSum_rot_full_54 hp
  have hWpos : 0 < stepW q v₁ k j := stepW_pos_54 (by omega)
  refine ⟨r, hr, hval_r, ?_, ?_⟩
  · intro hltD i hi
    rw [hrot_eq]
    obtain ⟨h1, h2⟩ := rot_stepW_mul_54 (q := q) (v := v₁) hj hi
    by_cases hij : i < k - j
    · have hle := Nat.mul_le_mul (le_of_lt hltD) (hmax (j + i) (by omega))
      have hle' : stepW q (rotSeq v₁ k j) k i * stepW q v₁ k j ≤
          2 ^ qShiftSum v k * stepW q v₁ k j := by
        rw [h1 hij]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos
    · have hle := Nat.mul_le_mul_left (2 ^ qShiftSum v₁ k) (hmax (i - (k - j)) (by omega))
      have hle' : stepW q (rotSeq v₁ k j) k i * stepW q v₁ k j ≤
          2 ^ qShiftSum v k * stepW q v₁ k j := by
        rw [h2 (by omega), ← hS1]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos
  · intro hltD i hi
    rw [hrot_eq]
    obtain ⟨h1, h2⟩ := rot_stepW_mul_54 (q := q) (v := v₁) hj hi
    by_cases hij : i < k - j
    · have hle := Nat.mul_le_mul_left (q ^ k) (hmax (j + i) (by omega))
      have hle' : stepW q (rotSeq v₁ k j) k i * stepW q v₁ k j ≤ q ^ k * stepW q v₁ k j := by
        rw [h1 hij]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos
    · have hle := Nat.mul_le_mul (le_of_lt (by rwa [← hS1] at hltD)) (hmax (i - (k - j)) (by omega))
      have hle' : stepW q (rotSeq v₁ k j) k i * stepW q v₁ k j ≤ q ^ k * stepW q v₁ k j := by
        rw [h2 (by omega)]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos

/-- Dual Universal Peak-`argmin` Existence (`∀ m ≥ 1`, BOTH `q^k < 2^S` and `2^S < q^k`):
Rotating first to any local valley and then to `j_* = argmin stepW` ALWAYS produces a cyclic
LOCAL PEAK `p` where `min (q^k, 2^S) ≤ stepW q (rotSeq v k p) k i` for ALL `i < k`! -/
private theorem exists_peak_argmin_54 {q k : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hm1 : 1 ≤ cyclicValleyCount q v k) :
    ∃ p < k,
      (q < 2 ^ v p ∧ 2 ^ v ((p + k - 1) % k) < q) ∧
      (q ^ k < 2 ^ qShiftSum v k → ∀ i < k, q ^ k ≤ stepW q (rotSeq v k p) k i) ∧
      (2 ^ qShiftSum v k < q ^ k → ∀ i < k, 2 ^ qShiftSum v k ≤ stepW q (rotSeq v k p) k i) := by
  obtain ⟨r₀, hr₀, hval₀⟩ := exists_of_countPrefix_pos_54 _ k hm1
  rw [decide_eq_true_eq] at hval₀
  set v₁ := rotSeq v k r₀
  have hv1_0 : 2 ^ v₁ 0 < q := by
    dsimp only [v₁, rotSeq]; rw [Nat.add_zero, Nat.mod_eq_of_lt hr₀]; exact hval₀.1
  have hv1_last : q < 2 ^ v₁ (k - 1) := by
    dsimp only [v₁, rotSeq]; rw [show r₀ + (k - 1) = r₀ + k - 1 by omega]; exact hval₀.2
  obtain ⟨j, hj, hmin⟩ := exists_argmin_lt_54 (stepW q v₁ k) k hk
  have hj_ne0 : j ≠ 0 := by
    intro hj0
    subst hj0
    have hrec0 := stepW_recurrence_54 (q := q) (v := v₁) (k := k) (i := 0) hk
    rw [Nat.zero_add] at hrec0
    have hW0_pos : 0 < stepW q v₁ k 0 := stepW_pos_54 (by omega)
    have hltW : q * stepW q v₁ k 1 < q * stepW q v₁ k 0 := by
      rw [← hrec0]; exact Nat.mul_lt_mul_of_pos_right hv1_0 hW0_pos
    have h1lt : 1 < k := by
      by_contra hle1
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [Nat.sub_self] at hv1_last
      omega
    have hle0 := hmin 1 h1lt
    have hle0q : q * stepW q v₁ k 0 ≤ q * stepW q v₁ k 1 := Nat.mul_le_mul_left q hle0
    omega
  have hj_prev_asc : 2 ^ v₁ (j - 1) < q := by
    have hrec := stepW_recurrence_54 (q := q) (v := v₁) (k := k) (i := j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at hrec
    have hle := hmin (j - 1) (by omega)
    have hWpos : 0 < stepW q v₁ k (j - 1) := stepW_pos_54 (by omega)
    rcases two_pow_lt_or_gt_odd_54 (e := v₁ (j - 1)) hqodd hq3 with ha | hd
    · exact ha
    · exfalso
      have h1 : q * stepW q v₁ k (j - 1) < 2 ^ v₁ (j - 1) * stepW q v₁ k (j - 1) :=
        Nat.mul_lt_mul_of_pos_right hd hWpos
      have h2 : q * stepW q v₁ k j ≤ q * stepW q v₁ k (j - 1) := Nat.mul_le_mul_left q hle
      omega
  have hj_des : q < 2 ^ v₁ j := by
    by_cases hjl : j + 1 = k
    · rw [show j = k - 1 by omega]; exact hv1_last
    · have hrec := stepW_recurrence_54 (q := q) (v := v₁) (k := k) (i := j) hj
      have hle := hmin (j + 1) (by omega)
      have hWpos : 0 < stepW q v₁ k j := stepW_pos_54 (by omega)
      rcases two_pow_lt_or_gt_odd_54 (e := v₁ j) hqodd hq3 with ha | hd
      · exfalso
        have h1 : 2 ^ v₁ j * stepW q v₁ k j < q * stepW q v₁ k j :=
          Nat.mul_lt_mul_of_pos_right ha hWpos
        have h2 : q * stepW q v₁ k j ≤ q * stepW q v₁ k (j + 1) := Nat.mul_le_mul_left q hle
        omega
      · exact hd
  set p := (r₀ + j) % k
  have hp : p < k := Nat.mod_lt _ (by omega)
  have hrot_eq : rotSeq v k p = rotSeq v₁ k j := by
    dsimp only [v₁, p]; exact (rot_rotSeq_54 (v := v) (k := k) (p := r₀) (r := j)).symm
  have hpk_p : q < 2 ^ v p ∧ 2 ^ v ((p + k - 1) % k) < q := by
    constructor
    · exact hj_des
    · have hmod_prev : (p + k - 1) % k = (r₀ + (j - 1)) % k := by
        dsimp only [p]
        have h1 : ((r₀ + j) % k + (k - 1)) % k = (r₀ + j + (k - 1)) % k := by
          rw [Nat.add_mod ((r₀ + j) % k), Nat.mod_mod, ← Nat.add_mod]
        have h2 : (r₀ + j) % k + k - 1 = (r₀ + j) % k + (k - 1) := by omega
        rw [h2, h1, show r₀ + j + (k - 1) = (r₀ + (j - 1)) + k by omega, Nat.add_mod_right]
      rw [hmod_prev]; exact hj_prev_asc
  have hS1 : qShiftSum v₁ k = qShiftSum v k := qShiftSum_rot_full_54 hr₀
  have hWpos : 0 < stepW q v₁ k j := stepW_pos_54 (by omega)
  refine ⟨p, hp, hpk_p, ?_, ?_⟩
  · intro hltD i hi
    rw [hrot_eq]
    obtain ⟨h1, h2⟩ := rot_stepW_mul_54 (q := q) (v := v₁) hj hi
    by_cases hij : i < k - j
    · have hle := Nat.mul_le_mul_left (q ^ k) (hmin (j + i) (by omega))
      have hle' : q ^ k * stepW q v₁ k j ≤ stepW q (rotSeq v₁ k j) k i * stepW q v₁ k j := by
        rw [h1 hij]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos
    · have hle := Nat.mul_le_mul (le_of_lt (by rwa [← hS1] at hltD)) (hmin (i - (k - j)) (by omega))
      have hle' : q ^ k * stepW q v₁ k j ≤ stepW q (rotSeq v₁ k j) k i * stepW q v₁ k j := by
        rw [h2 (by omega)]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos
  · intro hltD i hi
    rw [hrot_eq]
    obtain ⟨h1, h2⟩ := rot_stepW_mul_54 (q := q) (v := v₁) hj hi
    by_cases hij : i < k - j
    · have hle := Nat.mul_le_mul (le_of_lt hltD) (hmin (j + i) (by omega))
      have hle' : 2 ^ qShiftSum v k * stepW q v₁ k j ≤
          stepW q (rotSeq v₁ k j) k i * stepW q v₁ k j := by
        rw [h1 hij]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos
    · have hle := Nat.mul_le_mul_left (2 ^ qShiftSum v₁ k) (hmin (i - (k - j)) (by omega))
      have hle' : 2 ^ qShiftSum v k * stepW q v₁ k j ≤
          stepW q (rotSeq v₁ k j) k i * stepW q v₁ k j := by
        rw [h2 (by omega), ← hS1]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos

/-- Valley weight sum upper bound when `0` is a local valley (`W'(0) = q^k`) and all `W'(i) ≤ B`:
`valleyWeightSum q v' k ≤ q ^ k + (cyclicValleyCount q v' k - 1) * B`! -/
private theorem valleyWeightSum_le_first_plus_rest {q k B : ℕ} {v' : ℕ → ℕ}
    (hk : 1 ≤ k) (hval0 : 2 ^ v' 0 < q ∧ q < 2 ^ v' (k - 1))
    (hWle : ∀ i < k, stepW q v' k i ≤ B) :
    valleyWeightSum q v' k ≤ q ^ k + (cyclicValleyCount q v' k - 1) * B := by
  unfold valleyWeightSum cyclicValleyCount
  rw [countPrefix_eq_sumPrefix54]
  have hsplit_W :
      sumPrefix53 (fun i => if 2 ^ v' i < q ∧ q < 2 ^ v' ((i + k - 1) % k) then stepW q v' k i else 0) k =
      (if 2 ^ v' 0 < q ∧ q < 2 ^ v' ((k - 1) % k) then stepW q v' k 0 else 0) +
      sumPrefix53 (fun j => if 2 ^ v' (1 + j) < q ∧ q < 2 ^ v' ((1 + j + k - 1) % k) then stepW q v' k (1 + j) else 0) (k - 1) := by
    have h := sumPrefix54_add
      (fun i => if 2 ^ v' i < q ∧ q < 2 ^ v' ((i + k - 1) % k) then stepW q v' k i else 0) 1 (k - 1)
    rw [show 1 + (k - 1) = k by omega] at h
    simp only [sumPrefix53, Nat.zero_add] at h
    exact h
  have hsplit_C :
      sumPrefix53 (fun i => if decide (2 ^ v' i < q ∧ q < 2 ^ v' ((i + k - 1) % k)) = true then 1 else 0) k =
      (if decide (2 ^ v' 0 < q ∧ q < 2 ^ v' ((k - 1) % k)) = true then 1 else 0) +
      sumPrefix53 (fun j => if decide (2 ^ v' (1 + j) < q ∧ q < 2 ^ v' ((1 + j + k - 1) % k)) = true then 1 else 0) (k - 1) := by
    have h := sumPrefix54_add
      (fun i => if decide (2 ^ v' i < q ∧ q < 2 ^ v' ((i + k - 1) % k)) = true then 1 else 0) 1 (k - 1)
    rw [show 1 + (k - 1) = k by omega] at h
    simp only [sumPrefix53, Nat.zero_add] at h
    exact h
  have hmod0 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
  have hterm0_W : (if 2 ^ v' 0 < q ∧ q < 2 ^ v' ((k - 1) % k) then stepW q v' k 0 else 0) = q ^ k := by
    rw [hmod0]; simp only [hval0.1, hval0.2, and_true, ↓reduceIte, stepW, qShiftSum, pow_zero, one_mul, Nat.sub_zero]
  have hterm0_C : (if decide (2 ^ v' 0 < q ∧ q < 2 ^ v' ((k - 1) % k)) = true then 1 else 0) = 1 := by
    rw [hmod0, show decide (2 ^ v' 0 < q ∧ q < 2 ^ v' (k - 1)) = true from decide_eq_true hval0]
    rfl
  rw [hsplit_W, hterm0_W, hsplit_C, hterm0_C, Nat.add_sub_cancel_left]
  have htail :
      sumPrefix53 (fun j => if 2 ^ v' (1 + j) < q ∧ q < 2 ^ v' ((1 + j + k - 1) % k) then stepW q v' k (1 + j) else 0) (k - 1) ≤
      sumPrefix53 (fun j => if decide (2 ^ v' (1 + j) < q ∧ q < 2 ^ v' ((1 + j + k - 1) % k)) = true then 1 else 0) (k - 1) * B := by
    rw [mul_comm, sumPrefix54_mul_left]
    apply sumPrefix54_le
    intro j hj
    by_cases hv : 2 ^ v' (1 + j) < q ∧ q < 2 ^ v' ((1 + j + k - 1) % k)
    · rw [show decide (2 ^ v' (1 + j) < q ∧ q < 2 ^ v' ((1 + j + k - 1) % k)) = true from decide_eq_true hv]
      simp only [hv, ↓reduceIte, mul_one]
      exact hWle (1 + j) (by omega)
    · rw [show decide (2 ^ v' (1 + j) < q ∧ q < 2 ^ v' ((1 + j + k - 1) % k)) = false from decide_eq_false hv]
      simp only [hv, Bool.false_eq_true, ↓reduceIte, mul_zero]; exact le_rfl
  omega

/-- **Theorem 1 (Exact All-`m` Peak-Valley Flux Telescoping, Universal Valley-`argmax` & Dual
Peak-`argmin` Existence, and Universal All-`m` Sharp Peak-Valley Coupled Ceilings across ALL `q x ± c`)**:
For ALL odd `q ≥ 3`, ALL `v₀` bracketing `2 ^ v₀ < q < 2 ^ (v₀ + 1)` (`d₁ := q - 2 ^ v₀`,
`d₂ := 2 ^ (v₀ + 1) - q`), ALL `c ≥ 1`, and ALL `k ≥ 1`:
1. **Exact All-`m` Peak-Valley Flux Telescoping (`∀ v`, ZERO `m` hypotheses!)**:
   - `q < 2 ^ v (k - 1) → ascFlux q v k k + q * peakWeightSum q v k = q * valleyWeightSum q v k`,
   - `2 ^ v (k - 1) < q → desFlux q v k k + q * peakWeightSum q v k = q * valleyWeightSum q v k`.
2. **Universal Valley-`argmax` & Dual Peak-`argmin` Existence (`∀ m ≥ 1`, BOTH `q^k < 2^S` & `2^S < q^k`)**:
   Whenever `1 ≤ cyclicValleyCount q v k`, there exists BOTH a cyclic local valley `r < k` achieving
   `stepW q (rotSeq v k r) k i ≤ max (2^S, q^k)` AND a cyclic local peak `p < k` achieving
   `min (q^k, 2^S) ≤ stepW q (rotSeq v k p) k i` for ALL `i < k`.
3. **Universal All-`m` Sharp Peak-Valley Coupled Ceiling (`q x + c`, `∀ m ≥ 1`)**:
   `∃ r < k, isValley r ∧ d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) + c * 2 ^ v₀ * peakWeightSum q (rotSeq v k r) k ≤ c * 2 ^ v₀ * (q ^ k + (m - 1) * 2 ^ S)`.
4. **Universal All-`m` Sharp Peak-Valley Coupled Ceiling (`q x - c`, `∀ m ≥ 1`)**:
   `∃ r < k, isValley r ∧ d₂ * (d₁ * x r - c) * (q ^ k - 2 ^ S) + c * 2 ^ v₀ * peakWeightSum q (rotSeq v k r) k ≤ c * 2 ^ v₀ * ((m - 1) * q ^ k + 2 ^ S)`! -/
theorem universal_all_m_exact_peak_valley_flux_telescoping_valley_argmax_and_sharp_coupled_ceilings
    {q v₀ c k : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hlo : 2 ^ v₀ < q) (hhi : q < 2 ^ (v₀ + 1))
    (hc : 1 ≤ c) (hk : 1 ≤ k) :
    let S := qShiftSum v k
    let m := cyclicValleyCount q v k
    let d₁ := q - 2 ^ v₀
    let d₂ := 2 ^ (v₀ + 1) - q
    ((q < 2 ^ v (k - 1) → ascFlux q v k k + q * peakWeightSum q v k = q * valleyWeightSum q v k) ∧
      (2 ^ v (k - 1) < q → desFlux q v k k + q * peakWeightSum q v k = q * valleyWeightSum q v k)) ∧
    (1 ≤ m →
      (∃ r < k,
        (2 ^ v r < q ∧ q < 2 ^ v ((r + k - 1) % k)) ∧
        (q ^ k < 2 ^ S → ∀ i < k, stepW q (rotSeq v k r) k i ≤ 2 ^ S) ∧
        (2 ^ S < q ^ k → ∀ i < k, stepW q (rotSeq v k r) k i ≤ q ^ k)) ∧
      (∃ p < k,
        (q < 2 ^ v p ∧ 2 ^ v ((p + k - 1) % k) < q) ∧
        (q ^ k < 2 ^ S → ∀ i < k, q ^ k ≤ stepW q (rotSeq v k p) k i) ∧
        (2 ^ S < q ^ k → ∀ i < k, 2 ^ S ≤ stepW q (rotSeq v k p) k i))) ∧
    (CyclePlusChain q c x v k → x k = x 0 → 1 ≤ m →
      ∃ r < k,
        (2 ^ v r < q ∧ q < 2 ^ v ((r + k - 1) % k)) ∧
        d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) + c * 2 ^ v₀ * peakWeightSum q (rotSeq v k r) k ≤
          c * 2 ^ v₀ * (q ^ k + (m - 1) * 2 ^ S)) ∧
    (CycleMinusChain q c x v k → x k = x 0 → 1 ≤ m →
      ∃ r < k,
        (2 ^ v r < q ∧ q < 2 ^ v ((r + k - 1) % k)) ∧
        d₂ * (d₁ * x r - c) * (q ^ k - 2 ^ S) + c * 2 ^ v₀ * peakWeightSum q (rotSeq v k r) k ≤
          c * 2 ^ v₀ * ((m - 1) * q ^ k + 2 ^ S)) := by
  dsimp only
  set S := qShiftSum v k
  set m := cyclicValleyCount q v k
  set d₁ := q - 2 ^ v₀
  set d₂ := 2 ^ (v₀ + 1) - q
  refine ⟨exact_peak_valley_telescoping_both hqodd hq3 hk,
    fun hm1 => ⟨exists_valley_argmax_54 hqodd hq3 hk hm1, exists_peak_argmin_54 hqodd hq3 hk hm1⟩,
    ?_, ?_⟩
  · -- q x + c branch
    intro hch hcyc hm1
    have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc
    have hltD : q ^ k < 2 ^ S := hfund0.1
    obtain ⟨r, hr, hval_r, hWle_plus, _⟩ := exists_valley_argmax_54 hqodd hq3 hk hm1
    set v' := rotSeq v k r
    have hS' : qShiftSum v' k = S := qShiftSum_rot_full_54 hr
    have hWle : ∀ i < k, stepW q v' k i ≤ 2 ^ S := hWle_plus hltD
    have hval0' : 2 ^ v' 0 < q ∧ q < 2 ^ v' (k - 1) := by
      dsimp only [v', rotSeq]
      rw [Nat.add_zero, Nat.mod_eq_of_lt hr, show r + (k - 1) = r + k - 1 by omega]
      exact hval_r
    have hm_rot : cyclicValleyCount q v' k = m :=
      (universal_general_shift_exact_flux_conservation_and_cyclic_run_symmetry
        (q := q) (v₀ := v₀) (k := k) (r := r) (a := 0) (v := v) hqodd hq3 hk hr hlo hhi).2.1.1
    have htel := (exact_peak_valley_telescoping_both (q := q) (k := k) (v := v') hqodd hq3 hk).1 hval0'.2
    have hval_le : valleyWeightSum q v' k ≤ q ^ k + (m - 1) * 2 ^ S := by
      rw [← hm_rot]; exact valleyWeightSum_le_first_plus_rest hk hval0' hWle
    have hthm1 := universal_general_shift_exact_flux_conservation_and_cyclic_run_symmetry
      (q := q) (v₀ := v₀) (k := k) (r := 0) (a := 0) (v := v') hqodd hq3 hk (by omega) hlo hhi
    have hcouple := hthm1.2.2.1 (by rwa [hS'])
    rw [hS'] at hcouple
    have hcyc_le : d₁ * d₂ * cycNum q v' k + 2 ^ v₀ * peakWeightSum q v' k ≤
        2 ^ v₀ * (q ^ k + (m - 1) * 2 ^ S) + d₁ * (2 ^ S - q ^ k) := by
      have hqle : q * (d₁ * d₂ * cycNum q v' k + 2 ^ v₀ * peakWeightSum q v' k) ≤
          q * (2 ^ v₀ * (q ^ k + (m - 1) * 2 ^ S) + d₁ * (2 ^ S - q ^ k)) := by
        have h1 : q * (d₁ * d₂ * cycNum q v' k + 2 ^ v₀ * peakWeightSum q v' k) =
            d₁ * d₂ * q * cycNum q v' k + 2 ^ v₀ * (q * peakWeightSum q v' k) := by ring
        have h2 : q * (2 ^ v₀ * (q ^ k + (m - 1) * 2 ^ S) + d₁ * (2 ^ S - q ^ k)) =
            2 ^ v₀ * (q * (q ^ k + (m - 1) * 2 ^ S)) + d₁ * q * (2 ^ S - q ^ k) := by ring
        have h3 : 2 ^ v₀ * (ascFlux q v' k k + q * peakWeightSum q v' k) ≤
            2 ^ v₀ * (q * (q ^ k + (m - 1) * 2 ^ S)) := by
          rw [htel]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hval_le)
        have h4 : 2 ^ v₀ * ascFlux q v' k k + 2 ^ v₀ * (q * peakWeightSum q v' k) =
            2 ^ v₀ * (ascFlux q v' k k + q * peakWeightSum q v' k) := by ring
        rw [h1, h2]; dsimp only [d₁, d₂] at hcouple ⊢; omega
      exact Nat.le_of_mul_le_mul_left hqle (by omega)
    have hfund' : (2 ^ S - q ^ k) * x r = c * cycNum q v' k := hfund0.2 r hr
    have hpk_le : peakWeightSum q v' k ≤ q ^ k + (m - 1) * 2 ^ S := by
      have : q * peakWeightSum q v' k ≤ q * (q ^ k + (m - 1) * 2 ^ S) := by
        have := Nat.mul_le_mul_left q hval_le; omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    refine ⟨r, hr, hval_r, ?_⟩
    by_cases hcmp : d₂ * x r ≤ c
    · rw [Nat.sub_eq_zero_of_le hcmp, mul_zero, zero_mul, Nat.zero_add]
      exact Nat.mul_le_mul_left _ hpk_le
    · have hmulc := Nat.mul_le_mul_left c hcyc_le
      have hsplit : d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) + c * d₁ * (2 ^ S - q ^ k) =
          c * (d₁ * d₂ * cycNum q v' k) := by
        calc d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) + c * d₁ * (2 ^ S - q ^ k)
            = d₁ * ((d₂ * x r - c) + c) * (2 ^ S - q ^ k) := by ring
          _ = d₁ * (d₂ * x r) * (2 ^ S - q ^ k) := by rw [Nat.sub_add_cancel (by omega)]
          _ = d₁ * d₂ * ((2 ^ S - q ^ k) * x r) := by ring
          _ = d₁ * d₂ * (c * cycNum q v' k) := by rw [hfund']
          _ = c * (d₁ * d₂ * cycNum q v' k) := by ring
      have h1 : c * (d₁ * d₂ * cycNum q v' k + 2 ^ v₀ * peakWeightSum q v' k) =
          c * (d₁ * d₂ * cycNum q v' k) + c * 2 ^ v₀ * peakWeightSum q v' k := by ring
      have h2 : c * (2 ^ v₀ * (q ^ k + (m - 1) * 2 ^ S) + d₁ * (2 ^ S - q ^ k)) =
          c * 2 ^ v₀ * (q ^ k + (m - 1) * 2 ^ S) + c * d₁ * (2 ^ S - q ^ k) := by ring
      dsimp only [v'] at h1 hmulc hsplit
      omega
  · -- q x - c branch
    intro hch hcyc hm1
    have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.2 hc hk hch hcyc
    have hltD : 2 ^ S < q ^ k := hfund0.1
    obtain ⟨r, hr, hval_r, _, hWle_minus⟩ := exists_valley_argmax_54 hqodd hq3 hk hm1
    set v' := rotSeq v k r
    have hS' : qShiftSum v' k = S := qShiftSum_rot_full_54 hr
    have hWle : ∀ i < k, stepW q v' k i ≤ q ^ k := hWle_minus hltD
    have hval0' : 2 ^ v' 0 < q ∧ q < 2 ^ v' (k - 1) := by
      dsimp only [v', rotSeq]
      rw [Nat.add_zero, Nat.mod_eq_of_lt hr, show r + (k - 1) = r + k - 1 by omega]
      exact hval_r
    have hm_rot : cyclicValleyCount q v' k = m :=
      (universal_general_shift_exact_flux_conservation_and_cyclic_run_symmetry
        (q := q) (v₀ := v₀) (k := k) (r := r) (a := 0) (v := v) hqodd hq3 hk hr hlo hhi).2.1.1
    have htel := (exact_peak_valley_telescoping_both (q := q) (k := k) (v := v') hqodd hq3 hk).1 hval0'.2
    have hval_le : valleyWeightSum q v' k ≤ m * q ^ k := by
      have h1 := valleyWeightSum_le_first_plus_rest hk hval0' hWle
      rw [hm_rot] at h1
      have h2 : q ^ k + (m - 1) * q ^ k = m * q ^ k := by
        calc q ^ k + (m - 1) * q ^ k = (1 + (m - 1)) * q ^ k := by ring
          _ = m * q ^ k := by rw [show 1 + (m - 1) = m by omega]
      omega
    have hthm1 := universal_general_shift_exact_flux_conservation_and_cyclic_run_symmetry
      (q := q) (v₀ := v₀) (k := k) (r := 0) (a := 0) (v := v') hqodd hq3 hk (by omega) hlo hhi
    have hcons := hthm1.1
    have hcouple := hthm1.2.2.2.1 (by rwa [hS'])
    rw [hS'] at hcons hcouple
    have hdes_pk : desFlux q v' k k + q * peakWeightSum q v' k ≤ q * ((m - 1) * q ^ k + 2 ^ S) := by
      have hqval : q * valleyWeightSum q v' k ≤ q * (m * q ^ k) := Nat.mul_le_mul_left q hval_le
      have hsplit : q * (m * q ^ k) = q * ((m - 1) * q ^ k) + q * q ^ k := by
        calc q * (m * q ^ k) = q * (((m - 1) + 1) * q ^ k) := by rw [show (m - 1) + 1 = m by omega]
          _ = q * ((m - 1) * q ^ k) + q * q ^ k := by ring
      have hrhs : q * ((m - 1) * q ^ k + 2 ^ S) = q * ((m - 1) * q ^ k) + q * 2 ^ S := by ring
      omega
    have hcyc_le : d₁ * d₂ * cycNum q v' k + 2 ^ v₀ * peakWeightSum q v' k ≤
        2 ^ v₀ * ((m - 1) * q ^ k + 2 ^ S) + d₂ * (q ^ k - 2 ^ S) := by
      have hqle : q * (d₁ * d₂ * cycNum q v' k + 2 ^ v₀ * peakWeightSum q v' k) ≤
          q * (2 ^ v₀ * ((m - 1) * q ^ k + 2 ^ S) + d₂ * (q ^ k - 2 ^ S)) := by
        have h1 : q * (d₁ * d₂ * cycNum q v' k + 2 ^ v₀ * peakWeightSum q v' k) =
            d₁ * d₂ * q * cycNum q v' k + 2 ^ v₀ * (q * peakWeightSum q v' k) := by ring
        have h2 : q * (2 ^ v₀ * ((m - 1) * q ^ k + 2 ^ S) + d₂ * (q ^ k - 2 ^ S)) =
            2 ^ v₀ * (q * ((m - 1) * q ^ k + 2 ^ S)) + d₂ * q * (q ^ k - 2 ^ S) := by ring
        have h3 := Nat.mul_le_mul_left (2 ^ v₀) hdes_pk
        have h4 : 2 ^ v₀ * (desFlux q v' k k + q * peakWeightSum q v' k) =
            2 ^ v₀ * desFlux q v' k k + 2 ^ v₀ * (q * peakWeightSum q v' k) := by ring
        rw [h1, h2]; dsimp only [d₁, d₂] at hcouple ⊢; omega
      exact Nat.le_of_mul_le_mul_left hqle (by omega)
    have hfund' : (q ^ k - 2 ^ S) * x r = c * cycNum q v' k := hfund0.2 r hr
    have hpk_le : peakWeightSum q v' k ≤ (m - 1) * q ^ k + 2 ^ S := by
      have : q * peakWeightSum q v' k ≤ q * ((m - 1) * q ^ k + 2 ^ S) := by omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    refine ⟨r, hr, hval_r, ?_⟩
    by_cases hcmp : d₁ * x r ≤ c
    · rw [Nat.sub_eq_zero_of_le hcmp, mul_zero, zero_mul, Nat.zero_add]
      exact Nat.mul_le_mul_left _ hpk_le
    · have hmulc := Nat.mul_le_mul_left c hcyc_le
      have hsplit : d₂ * (d₁ * x r - c) * (q ^ k - 2 ^ S) + c * d₂ * (q ^ k - 2 ^ S) =
          c * (d₁ * d₂ * cycNum q v' k) := by
        calc d₂ * (d₁ * x r - c) * (q ^ k - 2 ^ S) + c * d₂ * (q ^ k - 2 ^ S)
            = d₂ * ((d₁ * x r - c) + c) * (q ^ k - 2 ^ S) := by ring
          _ = d₂ * (d₁ * x r) * (q ^ k - 2 ^ S) := by rw [Nat.sub_add_cancel (by omega)]
          _ = d₁ * d₂ * ((q ^ k - 2 ^ S) * x r) := by ring
          _ = d₁ * d₂ * (c * cycNum q v' k) := by rw [hfund']
          _ = c * (d₁ * d₂ * cycNum q v' k) := by ring
      have h1 : c * (d₁ * d₂ * cycNum q v' k + 2 ^ v₀ * peakWeightSum q v' k) =
          c * (d₁ * d₂ * cycNum q v' k) + c * 2 ^ v₀ * peakWeightSum q v' k := by ring
      have h2 : c * (2 ^ v₀ * ((m - 1) * q ^ k + 2 ^ S) + d₂ * (q ^ k - 2 ^ S)) =
          c * 2 ^ v₀ * ((m - 1) * q ^ k + 2 ^ S) + c * d₂ * (q ^ k - 2 ^ S) := by ring
      dsimp only [v'] at h1 hmulc hsplit
      omega

/-! ## §2. Universal All-`m` `A_max` Exponential Dampening & Dual `A_min`–`A_max` Sandwich -/

private def ascRunLen (q : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if 2 ^ v n < q then ascRunLen q v n + 1 else 0

private theorem ascRunLen_all_asc {q : ℕ} {v : ℕ → ℕ} :
    ∀ n t, t < ascRunLen q v n → 2 ^ v (n - 1 - t) < q := by
  intro n
  induction n with
  | zero => intro t ht; simp [ascRunLen] at ht
  | succ n ih =>
    intro t ht
    simp only [ascRunLen] at ht
    by_cases ha : 2 ^ v n < q
    · simp only [ha, ↓reduceIte] at ht
      cases t with
      | zero => simpa using ha
      | succ t =>
        have hprev := ih t (by omega)
        rwa [show n + 1 - 1 - (t + 1) = n - 1 - t by omega]
    · simp only [ha, ↓reduceIte] at ht; omega

private theorem ascRunLen_le_Amax {q k Amax : ℕ} {v : ℕ → ℕ}
    (hAmax_bound : ∀ i < k, ∃ t ≤ Amax, q < 2 ^ v ((i + t) % k)) :
    ∀ n ≤ k, ascRunLen q v n ≤ Amax := by
  intro n hnk
  by_contra hgt
  have hge : Amax + 1 ≤ ascRunLen q v n := by omega
  have hlen_le : ascRunLen q v n ≤ n := by
    clear hgt hge hnk
    induction n with
    | zero => simp [ascRunLen]
    | succ n ih =>
      simp only [ascRunLen]
      by_cases ha : 2 ^ v n < q
      · simp only [ha, ↓reduceIte]; omega
      · simp only [ha, ↓reduceIte]; omega
  set i := n - (Amax + 1)
  have hi : i < k := by omega
  obtain ⟨t, ht, hdes⟩ := hAmax_bound i hi
  have hlt_k : i + t < k := by omega
  rw [Nat.mod_eq_of_lt hlt_k] at hdes
  have hasc := ascRunLen_all_asc (q := q) (v := v) n (Amax - t) (by omega)
  have hidx : n - 1 - (Amax - t) = i + t := by omega
  rw [hidx] at hasc
  omega

/-- Universal `A_max` Peak-to-Valley Exponential Ratio (`∀ m ≥ 1`, `∀ A_max ≥ 1`, `∀ v_min ≥ 1`,
`∀ odd q ≥ 3`): at ANY valley-starting rotation `v'`,
`2 ^ (v_min * A_max) * valleyWeightSum q v' k ≤ q ^ A_max * peakWeightSum q v' k`! -/
private theorem amax_peak_valley_weight_ratio {q k Amax vmin : ℕ} {v' : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hAmax1 : 1 ≤ Amax)
    (hvmin_lt : 2 ^ vmin < q)
    (hval0 : 2 ^ v' 0 < q ∧ q < 2 ^ v' (k - 1))
    (hvmin : ∀ i < k, 2 ^ v' i < q → vmin ≤ v' i)
    (hAmax_bound : ∀ i < k, ∃ t ≤ Amax, q < 2 ^ v' ((i + t) % k)) :
    2 ^ (vmin * Amax) * valleyWeightSum q v' k ≤ q ^ Amax * peakWeightSum q v' k := by
  have hrun_le := ascRunLen_le_Amax (q := q) (k := k) (Amax := Amax) (v := v') hAmax_bound
  have hinv : ∀ n ≤ k,
      2 ^ (vmin * Amax) *
        sumPrefix53 (fun i => if 2 ^ v' i < q ∧ q < 2 ^ v' ((i + k - 1) % k) then stepW q v' k i else 0) n ≤
      q ^ Amax *
        sumPrefix53 (fun i => if q < 2 ^ v' i ∧ 2 ^ v' ((i + k - 1) % k) < q then stepW q v' k i else 0) n +
      (if 0 < ascRunLen q v' n then
        2 ^ (vmin * (Amax - ascRunLen q v' n)) * q ^ ascRunLen q v' n * stepW q v' k n
      else 0) := by
    intro n
    induction n with
    | zero => intro _; simp [sumPrefix53, ascRunLen]
    | succ n ih =>
      intro hnk
      have hprev := ih (by omega)
      have hLn_le : ascRunLen q v' n ≤ Amax := hrun_le n (by omega)
      have hLn1_le : ascRunLen q v' (n + 1) ≤ Amax := hrun_le (n + 1) hnk
      have hrec := stepW_recurrence_54 (q := q) (v := v') (k := k) (i := n) (by omega)
      simp only [sumPrefix53, Nat.mul_add]
      set L := ascRunLen q v' n
      have hprev_dir : (0 < L → 2 ^ v' ((n + k - 1) % k) < q) ∧
          (L = 0 → q < 2 ^ v' ((n + k - 1) % k)) := by
        cases n with
        | zero =>
          have hL0 : L = 0 := rfl
          have hmod0 : (0 + k - 1) % k = k - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [hmod0]
          exact ⟨fun h => by omega, fun _ => hval0.2⟩
        | succ m =>
          have hmodm : (m + 1 + k - 1) % k = m := by
            rw [show m + 1 + k - 1 = m + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmodm]
          dsimp only [L, ascRunLen]
          rcases two_pow_lt_or_gt_odd_54 (e := v' m) hqodd hq3 with hma | hmd
          · have hite : (if 2 ^ v' m < q then ascRunLen q v' m + 1 else 0) = ascRunLen q v' m + 1 := by
              simp only [hma, ↓reduceIte]
            rw [hite]
            exact ⟨fun _ => hma, fun h => by omega⟩
          · have hnot : ¬ (2 ^ v' m < q) := by omega
            have hite : (if 2 ^ v' m < q then ascRunLen q v' m + 1 else 0) = 0 := by
              simp only [hnot, ↓reduceIte]
            rw [hite]
            exact ⟨fun h => by omega, fun _ => hmd⟩
      rcases two_pow_lt_or_gt_odd_54 (e := v' n) hqodd hq3 with ha | hd
      · have hL1 : ascRunLen q v' (n + 1) = L + 1 := by simp only [ascRunLen, ha, ↓reduceIte, L]
        have hL1_le : L + 1 ≤ Amax := by rwa [hL1] at hLn1_le
        have hvn_ge : vmin ≤ v' n := hvmin n (by omega) ha
        have hpow_vn : 2 ^ vmin ≤ 2 ^ v' n := Nat.pow_le_pow_right (by decide) hvn_ge
        have hnotd : ¬ (q < 2 ^ v' n) := by omega
        by_cases hL0 : L = 0
        · have hprev_d := hprev_dir.2 hL0
          have hprev0 : 2 ^ (vmin * Amax) *
              sumPrefix53 (fun i => if 2 ^ v' i < q ∧ q < 2 ^ v' ((i + k - 1) % k) then stepW q v' k i else 0) n ≤
              q ^ Amax *
                sumPrefix53 (fun i => if q < 2 ^ v' i ∧ 2 ^ v' ((i + k - 1) % k) < q then stepW q v' k i else 0) n := by
            rw [hL0] at hprev
            simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at hprev
            exact hprev
          simp only [ha, hprev_d, hnotd, false_and, and_true, hL1, hL0, Nat.zero_add,
            ↓reduceIte, Nat.zero_lt_succ, mul_zero, Nat.add_zero]
          have hstep_B : 2 ^ (vmin * Amax) * stepW q v' k n ≤
              2 ^ (vmin * (Amax - 1)) * q ^ 1 * stepW q v' k (n + 1) := by
            calc 2 ^ (vmin * Amax) * stepW q v' k n
                = 2 ^ (vmin * (Amax - 1) + vmin) * stepW q v' k n := by
                    rw [show vmin * Amax = vmin * (Amax - 1) + vmin by
                      calc vmin * Amax = vmin * ((Amax - 1) + 1) := by rw [show Amax - 1 + 1 = Amax by omega]
                        _ = vmin * (Amax - 1) + vmin := by ring]
              _ = 2 ^ (vmin * (Amax - 1)) * (2 ^ vmin * stepW q v' k n) := by rw [pow_add]; ring
              _ ≤ 2 ^ (vmin * (Amax - 1)) * (2 ^ v' n * stepW q v' k n) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_vn)
              _ = 2 ^ (vmin * (Amax - 1)) * (q * stepW q v' k (n + 1)) := by rw [hrec]
              _ = 2 ^ (vmin * (Amax - 1)) * q ^ 1 * stepW q v' k (n + 1) := by rw [pow_one]; ring
          omega
        · have hLpos : 0 < L := by omega
          have hprev_a := hprev_dir.1 hLpos
          have hnotprev_d : ¬ (q < 2 ^ v' ((n + k - 1) % k)) := by omega
          simp only [ha, hnotprev_d, hnotd, false_and, and_false, hLpos, hL1, ↓reduceIte,
            Nat.zero_lt_succ, mul_zero, Nat.add_zero] at hprev ⊢
          have hB_mono : 2 ^ (vmin * (Amax - L)) * q ^ L * stepW q v' k n ≤
              2 ^ (vmin * (Amax - (L + 1))) * q ^ (L + 1) * stepW q v' k (n + 1) := by
            have hexp : vmin * (Amax - L) = vmin * (Amax - (L + 1)) + vmin := by
              calc vmin * (Amax - L) = vmin * ((Amax - (L + 1)) + 1) := by
                    rw [show Amax - (L + 1) + 1 = Amax - L by omega]
                _ = vmin * (Amax - (L + 1)) + vmin := by ring
            calc 2 ^ (vmin * (Amax - L)) * q ^ L * stepW q v' k n
                = 2 ^ (vmin * (Amax - (L + 1))) * q ^ L * (2 ^ vmin * stepW q v' k n) := by
                    rw [hexp, pow_add]; ring
              _ ≤ 2 ^ (vmin * (Amax - (L + 1))) * q ^ L * (2 ^ v' n * stepW q v' k n) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_vn)
              _ = 2 ^ (vmin * (Amax - (L + 1))) * q ^ L * (q * stepW q v' k (n + 1)) := by rw [hrec]
              _ = 2 ^ (vmin * (Amax - (L + 1))) * q ^ (L + 1) * stepW q v' k (n + 1) := by
                  rw [pow_succ]; ring
          omega
      · have hnota : ¬ (2 ^ v' n < q) := by omega
        have hL1 : ascRunLen q v' (n + 1) = 0 := by simp only [ascRunLen, hnota, ↓reduceIte]
        by_cases hL0 : L = 0
        · have hprev_d := hprev_dir.2 hL0
          have hnotprev_a : ¬ (2 ^ v' ((n + k - 1) % k) < q) := by omega
          simp only [hnota, hnotprev_a, false_and, and_false, hL0, hL1, ↓reduceIte,
            Nat.lt_irrefl, mul_zero, Nat.add_zero] at hprev ⊢
          exact hprev
        · have hLpos : 0 < L := by omega
          have hprev_a := hprev_dir.1 hLpos
          simp only [hd, hprev_a, hnota, false_and, and_true, hLpos, hL1, ↓reduceIte,
            Nat.lt_irrefl, mul_zero, Nat.add_zero] at hprev ⊢
          have hB_le_pk : 2 ^ (vmin * (Amax - L)) * q ^ L * stepW q v' k n ≤
              q ^ Amax * stepW q v' k n := by
            have h2q : 2 ^ (vmin * (Amax - L)) ≤ q ^ (Amax - L) := by
              rw [pow_mul]; exact Nat.pow_le_pow_left (le_of_lt hvmin_lt) _
            calc 2 ^ (vmin * (Amax - L)) * q ^ L * stepW q v' k n
                ≤ q ^ (Amax - L) * q ^ L * stepW q v' k n :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2q)
              _ = q ^ Amax * stepW q v' k n := by
                  rw [← pow_add, show Amax - L + L = Amax by omega]
          omega
  have hk_res := hinv k le_rfl
  have hrun_k : ascRunLen q v' k = 0 := by
    rw [show k = (k - 1) + 1 by omega]
    simp only [ascRunLen]
    have hnot : ¬ (2 ^ v' (k - 1) < q) := by omega
    simp only [hnot, ↓reduceIte]
  rw [hrun_k] at hk_res
  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at hk_res
  exact hk_res

/-- **Theorem 2 (Universal All-`m` Maximum-Ascent-Run `A_max` Exponential Dampening Law & Dual
`A_min`–`A_max` Super-Exponential Sandwich across ALL `q x + c` & Zero-Sieve `3x + 1`)**:
1. **Universal All-`m` `A_max`-Dampened `q x + c` Ceiling (`∀ q ≥ 3` odd, `∀ c ≥ 1`, `∀ m ≥ 1`, `∀ A_max ≥ 1`, `∀ v_min ≥ 1`)**:
   Whenever every cyclic ascent run has length `≤ A_max` and every ascending step has `v_min ≤ v i`:
   `∃ r < k, isValley r ∧ q ^ A_max * d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) ≤ c * 2 ^ v₀ * (q ^ A_max - 2 ^ (v_min * A_max)) * (q ^ k + (m - 1) * 2 ^ S)`.
2. **Zero-Sieve `3x + 1` `A_max`-Dampened Proximity (`∀ m ≥ 1`, `∀ i < k, 1 < x i`)**:
   - General `A_max`: `3 * 3 ^ A_max * (2 ^ S - 3 ^ k) ≤ (3 ^ A_max - 2 ^ A_max) * (3 ^ k + (m - 1) * 2 ^ S)`,
   - `A_max = 1` (no consecutive `1`s): **`9 * (2 ^ S - 3 ^ k) ≤ 3 ^ k + (m - 1) * 2 ^ S`**, yielding
     `m = 1 ⇒ 9 * 2 ^ S ≤ 10 * 3 ^ k`, `m = 2 ⇒ 8 * 2 ^ S ≤ 10 * 3 ^ k`, `m = 3 ⇒ 7 * 2 ^ S ≤ 10 * 3 ^ k`!
3. **Dual `A_min`–`A_max` Super-Exponential Sandwich (`3x + 1`, `∀ m ≥ 1`, `1 ≤ A_min ≤ A_max`)**:
   If every valley starts an ascent run `≥ A_min` and every ascent run has length `≤ A_max`, then:
   - **`3 ^ A_max * (2 ^ A_min - 1) * (2 ^ S - 3 ^ k) ≤ (3 ^ A_max - 2 ^ A_max) * (3 ^ k + (m - 1) * 2 ^ S)`**,
   - Depth-`1` strip kill: **`2 * 3 ^ k < 2 ^ S → 3 ^ A_max * (2 ^ A_min - 1) < (2 * m - 1) * (3 ^ A_max - 2 ^ A_max)`**! -/
theorem universal_all_m_amax_exponential_dampening_and_amin_amax_dual_sandwich
    {q v₀ c k Amax vmin : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hlo : 2 ^ v₀ < q) (hhi : q < 2 ^ (v₀ + 1))
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hAmax1 : 1 ≤ Amax) (hvmin_lt : 2 ^ vmin < q)
    (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0)
    (hm1 : 1 ≤ cyclicValleyCount q v k)
    (hvmin : ∀ i < k, 2 ^ v i < q → vmin ≤ v i)
    (hAmax_bound : ∀ i < k, ∃ t ≤ Amax, q < 2 ^ v ((i + t) % k)) :
    let S := qShiftSum v k
    let m := cyclicValleyCount q v k
    let d₁ := q - 2 ^ v₀
    let d₂ := 2 ^ (v₀ + 1) - q
    (∃ r < k,
      (2 ^ v r < q ∧ q < 2 ^ v ((r + k - 1) % k)) ∧
      q ^ Amax * d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) ≤
        c * 2 ^ v₀ * (q ^ Amax - 2 ^ (vmin * Amax)) * (q ^ k + (m - 1) * 2 ^ S)) ∧
    (q = 3 → c = 1 → vmin = 1 → (∀ i < k, 1 < x i) →
      (3 * 3 ^ Amax * (2 ^ S - 3 ^ k) ≤ (3 ^ Amax - 2 ^ Amax) * (3 ^ k + (m - 1) * 2 ^ S)) ∧
      (Amax = 1 →
        9 * (2 ^ S - 3 ^ k) ≤ 3 ^ k + (m - 1) * 2 ^ S ∧
        (m = 1 → 9 * 2 ^ S ≤ 10 * 3 ^ k) ∧
        (m = 2 → 8 * 2 ^ S ≤ 10 * 3 ^ k) ∧
        (m = 3 → 7 * 2 ^ S ≤ 10 * 3 ^ k)) ∧
      (∀ Amin, 1 ≤ Amin →
        (∀ r < k, v r = 1 → 2 ≤ v ((r + k - 1) % k) → ∀ t < Amin, v ((r + t) % k) = 1) →
        3 ^ Amax * (2 ^ Amin - 1) * (2 ^ S - 3 ^ k) ≤
          (3 ^ Amax - 2 ^ Amax) * (3 ^ k + (m - 1) * 2 ^ S) ∧
        (2 * 3 ^ k < 2 ^ S →
          3 ^ Amax * (2 ^ Amin - 1) < (2 * m - 1) * (3 ^ Amax - 2 ^ Amax)))) := by
  dsimp only
  set S := qShiftSum v k
  set m := cyclicValleyCount q v k
  set d₁ := q - 2 ^ v₀
  set d₂ := 2 ^ (v₀ + 1) - q
  -- Obtain valley-argmax r and prove the universal A_max-dampened ceiling directly!
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc
  have hltD : q ^ k < 2 ^ S := hfund0.1
  obtain ⟨r, hr, hval_r, hWle_plus, _⟩ := exists_valley_argmax_54 hqodd hq3 hk hm1
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = S := qShiftSum_rot_full_54 hr
  have hWle : ∀ i < k, stepW q v' k i ≤ 2 ^ S := hWle_plus hltD
  have hval0' : 2 ^ v' 0 < q ∧ q < 2 ^ v' (k - 1) := by
    dsimp only [v', rotSeq]
    rw [Nat.add_zero, Nat.mod_eq_of_lt hr, show r + (k - 1) = r + k - 1 by omega]
    exact hval_r
  have hm_rot : cyclicValleyCount q v' k = m :=
    (universal_general_shift_exact_flux_conservation_and_cyclic_run_symmetry
      (q := q) (v₀ := v₀) (k := k) (r := r) (a := 0) (v := v) hqodd hq3 hk hr hlo hhi).2.1.1
  have htel := (exact_peak_valley_telescoping_both (q := q) (k := k) (v := v') hqodd hq3 hk).1 hval0'.2
  have hval_le : valleyWeightSum q v' k ≤ q ^ k + (m - 1) * 2 ^ S := by
    rw [← hm_rot]; exact valleyWeightSum_le_first_plus_rest hk hval0' hWle
  have hvmin' : ∀ i < k, 2 ^ v' i < q → vmin ≤ v' i := by
    intro i hi ha; exact hvmin ((r + i) % k) (Nat.mod_lt _ (by omega)) ha
  have hAmax' : ∀ i < k, ∃ t ≤ Amax, q < 2 ^ v' ((i + t) % k) := by
    intro i hi
    obtain ⟨t, ht, hdes⟩ := hAmax_bound ((r + i) % k) (Nat.mod_lt _ (by omega))
    refine ⟨t, ht, ?_⟩
    dsimp only [v', rotSeq]
    have hmod : (r + (i + t) % k) % k = ((r + i) % k + t) % k := by
      rw [Nat.add_mod r ((i + t) % k) k, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((r + i) % k) t k, Nat.mod_mod, ← Nat.add_mod,
        show r + (i + t) = r + i + t by omega]
    rwa [hmod]
  have hratio := amax_peak_valley_weight_ratio hqodd hq3 hk hAmax1 hvmin_lt hval0' hvmin' hAmax'
  have h2ltq : 2 ^ (vmin * Amax) < q ^ Amax := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left hvmin_lt (by omega)
  have hasc_le : q ^ Amax * ascFlux q v' k k ≤
      q * (q ^ Amax - 2 ^ (vmin * Amax)) * (q ^ k + (m - 1) * 2 ^ S) := by
    have h1 : q ^ Amax * ascFlux q v' k k + q * (q ^ Amax * peakWeightSum q v' k) =
        q * (q ^ Amax * valleyWeightSum q v' k) := by
      calc q ^ Amax * ascFlux q v' k k + q * (q ^ Amax * peakWeightSum q v' k)
          = q ^ Amax * (ascFlux q v' k k + q * peakWeightSum q v' k) := by ring
        _ = q ^ Amax * (q * valleyWeightSum q v' k) := by rw [htel]
        _ = q * (q ^ Amax * valleyWeightSum q v' k) := by ring
    have h2 : q * (2 ^ (vmin * Amax) * valleyWeightSum q v' k) ≤ q * (q ^ Amax * peakWeightSum q v' k) :=
      Nat.mul_le_mul_left q hratio
    have h3 : q * (q ^ Amax - 2 ^ (vmin * Amax)) * valleyWeightSum q v' k +
        q * (2 ^ (vmin * Amax) * valleyWeightSum q v' k) = q * (q ^ Amax * valleyWeightSum q v' k) := by
      calc q * (q ^ Amax - 2 ^ (vmin * Amax)) * valleyWeightSum q v' k +
          q * (2 ^ (vmin * Amax) * valleyWeightSum q v' k)
          = q * ((q ^ Amax - 2 ^ (vmin * Amax)) + 2 ^ (vmin * Amax)) * valleyWeightSum q v' k := by ring
        _ = q * q ^ Amax * valleyWeightSum q v' k := by rw [Nat.sub_add_cancel (le_of_lt h2ltq)]
        _ = q * (q ^ Amax * valleyWeightSum q v' k) := by ring
    have h4 : q ^ Amax * ascFlux q v' k k ≤
        q * (q ^ Amax - 2 ^ (vmin * Amax)) * valleyWeightSum q v' k := by omega
    exact le_trans h4 (Nat.mul_le_mul_left _ hval_le)
  have hthm1 := universal_general_shift_exact_flux_conservation_and_cyclic_run_symmetry
    (q := q) (v₀ := v₀) (k := k) (r := 0) (a := 0) (v := v') hqodd hq3 hk (by omega) hlo hhi
  have hcouple := hthm1.2.2.1 (by rwa [hS'])
  rw [hS'] at hcouple
  have hcyc_le : q ^ Amax * (d₁ * d₂ * cycNum q v' k) ≤
      2 ^ v₀ * (q ^ Amax - 2 ^ (vmin * Amax)) * (q ^ k + (m - 1) * 2 ^ S) +
      q ^ Amax * d₁ * (2 ^ S - q ^ k) := by
    have hqle : q * (q ^ Amax * (d₁ * d₂ * cycNum q v' k)) ≤
        q * (2 ^ v₀ * (q ^ Amax - 2 ^ (vmin * Amax)) * (q ^ k + (m - 1) * 2 ^ S) +
          q ^ Amax * d₁ * (2 ^ S - q ^ k)) := by
      have h1 : q * (q ^ Amax * (d₁ * d₂ * cycNum q v' k)) =
          q ^ Amax * (d₁ * d₂ * q * cycNum q v' k) := by ring
      have h2 : q ^ Amax * (d₁ * d₂ * q * cycNum q v' k) ≤
          q ^ Amax * (2 ^ v₀ * ascFlux q v' k k + d₁ * q * (2 ^ S - q ^ k)) :=
        Nat.mul_le_mul_left _ hcouple
      have h3 : q ^ Amax * (2 ^ v₀ * ascFlux q v' k k + d₁ * q * (2 ^ S - q ^ k)) =
          2 ^ v₀ * (q ^ Amax * ascFlux q v' k k) + q * (q ^ Amax * d₁ * (2 ^ S - q ^ k)) := by ring
      have h4 : 2 ^ v₀ * (q ^ Amax * ascFlux q v' k k) ≤
          2 ^ v₀ * (q * (q ^ Amax - 2 ^ (vmin * Amax)) * (q ^ k + (m - 1) * 2 ^ S)) :=
        Nat.mul_le_mul_left _ hasc_le
      have h5 : q * (2 ^ v₀ * (q ^ Amax - 2 ^ (vmin * Amax)) * (q ^ k + (m - 1) * 2 ^ S) +
          q ^ Amax * d₁ * (2 ^ S - q ^ k)) =
          2 ^ v₀ * (q * (q ^ Amax - 2 ^ (vmin * Amax)) * (q ^ k + (m - 1) * 2 ^ S)) +
          q * (q ^ Amax * d₁ * (2 ^ S - q ^ k)) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hqle (by omega)
  have hfund' : (2 ^ S - q ^ k) * x r = c * cycNum q v' k := hfund0.2 r hr
  have hmain : q ^ Amax * d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) ≤
      c * 2 ^ v₀ * (q ^ Amax - 2 ^ (vmin * Amax)) * (q ^ k + (m - 1) * 2 ^ S) := by
    by_cases hcmp : d₂ * x r ≤ c
    · rw [Nat.sub_eq_zero_of_le hcmp, mul_zero, zero_mul]; exact Nat.zero_le _
    · have hmulc := Nat.mul_le_mul_left c hcyc_le
      have hsplit : q ^ Amax * d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) +
          c * (q ^ Amax * d₁ * (2 ^ S - q ^ k)) =
          c * (q ^ Amax * (d₁ * d₂ * cycNum q v' k)) := by
        calc q ^ Amax * d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) +
            c * (q ^ Amax * d₁ * (2 ^ S - q ^ k))
            = q ^ Amax * d₁ * ((d₂ * x r - c) + c) * (2 ^ S - q ^ k) := by ring
          _ = q ^ Amax * d₁ * (d₂ * x r) * (2 ^ S - q ^ k) := by rw [Nat.sub_add_cancel (by omega)]
          _ = q ^ Amax * d₁ * d₂ * ((2 ^ S - q ^ k) * x r) := by ring
          _ = q ^ Amax * d₁ * d₂ * (c * cycNum q v' k) := by rw [hfund']
          _ = c * (q ^ Amax * (d₁ * d₂ * cycNum q v' k)) := by ring
      have hrhs : c * (2 ^ v₀ * (q ^ Amax - 2 ^ (vmin * Amax)) * (q ^ k + (m - 1) * 2 ^ S) +
          q ^ Amax * d₁ * (2 ^ S - q ^ k)) =
          c * 2 ^ v₀ * (q ^ Amax - 2 ^ (vmin * Amax)) * (q ^ k + (m - 1) * 2 ^ S) +
          c * (q ^ Amax * d₁ * (2 ^ S - q ^ k)) := by ring
      omega
  refine ⟨⟨r, hr, hval_r, hmain⟩, ?_⟩
  intro hq3eq hc1eq hvmin1 hgt1
  subst hq3eq hc1eq hvmin1
  have hv0eq : v₀ = 1 := by
    have : v₀ < 2 := by
      by_contra hge2
      have h4 : 4 ≤ 2 ^ v₀ := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have : 1 ≤ v₀ := by
      by_contra h0
      have hv00 : v₀ = 0 := by omega
      subst hv00; simp at hhi
    omega
  subst hv0eq
  have hd1 : d₁ = 1 := by dsimp only [d₁]; decide
  have hd2 : d₂ = 1 := by dsimp only [d₂]; decide
  have hmain3 : 3 ^ Amax * (x r - 1) * (2 ^ S - 3 ^ k) ≤
      2 * (3 ^ Amax - 2 ^ Amax) * (3 ^ k + (m - 1) * 2 ^ S) := by
    rw [hd1, hd2] at hmain
    simpa only [mul_one, one_mul, pow_one] using hmain
  have hge7 : 7 ≤ x r := collatz_gt1_implies_ge7_54 hk hch hcyc hgt1 r hr
  have hgen3 : 3 * 3 ^ Amax * (2 ^ S - 3 ^ k) ≤ (3 ^ Amax - 2 ^ Amax) * (3 ^ k + (m - 1) * 2 ^ S) := by
    have h6 : 6 ≤ x r - 1 := by omega
    have hmul : 2 * (3 * 3 ^ Amax * (2 ^ S - 3 ^ k)) ≤
        2 * ((3 ^ Amax - 2 ^ Amax) * (3 ^ k + (m - 1) * 2 ^ S)) := by
      calc 2 * (3 * 3 ^ Amax * (2 ^ S - 3 ^ k))
          = 3 ^ Amax * 6 * (2 ^ S - 3 ^ k) := by ring
        _ ≤ 3 ^ Amax * (x r - 1) * (2 ^ S - 3 ^ k) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6)
        _ ≤ 2 * (3 ^ Amax - 2 ^ Amax) * (3 ^ k + (m - 1) * 2 ^ S) := hmain3
        _ = 2 * ((3 ^ Amax - 2 ^ Amax) * (3 ^ k + (m - 1) * 2 ^ S)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  refine ⟨hgen3, ?_, ?_⟩
  · intro hA1
    subst hA1
    simp only [pow_one] at hgen3
    have h9 : 9 * (2 ^ S - 3 ^ k) ≤ 3 ^ k + (m - 1) * 2 ^ S := by
      have : 3 * 3 * (2 ^ S - 3 ^ k) ≤ (3 - 2) * (3 ^ k + (m - 1) * 2 ^ S) := hgen3
      omega
    refine ⟨h9, ?_, ?_, ?_⟩
    · intro hm1eq; rw [hm1eq] at h9; simp at h9; omega
    · intro hm2eq; rw [hm2eq] at h9; simp at h9; omega
    · intro hm3eq; rw [hm3eq] at h9; simp at h9; omega
  · intro Amin hAmin hval_run
    have hlock := ((universal_all_m_valley_carry_lift_global_minimum_valley_rigidity_and_min_ascent_lock
      (q := 3) (c := 1) (k := k) (x := x) (v := v) (by decide) (by decide) hk hch hcyc).2.2 rfl rfl hgt1).1
      Amin hAmin hval_run
    have hxr_ge : 2 ^ (Amin + 1) - 1 ≤ x r := hlock.1 r hr
    have h2A_ge2 : 2 ≤ 2 ^ Amin :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hAmin)
    have hsub_ge : 2 * (2 ^ Amin - 1) ≤ x r - 1 := by
      have hpow : 2 ^ (Amin + 1) = 2 * 2 ^ Amin := by rw [pow_succ]; ring
      omega
    have hsand : 3 ^ Amax * (2 ^ Amin - 1) * (2 ^ S - 3 ^ k) ≤
        (3 ^ Amax - 2 ^ Amax) * (3 ^ k + (m - 1) * 2 ^ S) := by
      have h2 : 2 * (3 ^ Amax * (2 ^ Amin - 1) * (2 ^ S - 3 ^ k)) ≤
          2 * ((3 ^ Amax - 2 ^ Amax) * (3 ^ k + (m - 1) * 2 ^ S)) := by
        calc 2 * (3 ^ Amax * (2 ^ Amin - 1) * (2 ^ S - 3 ^ k))
            = 3 ^ Amax * (2 * (2 ^ Amin - 1)) * (2 ^ S - 3 ^ k) := by ring
          _ ≤ 3 ^ Amax * (x r - 1) * (2 ^ S - 3 ^ k) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsub_ge)
          _ ≤ 2 * (3 ^ Amax - 2 ^ Amax) * (3 ^ k + (m - 1) * 2 ^ S) := hmain3
          _ = 2 * ((3 ^ Amax - 2 ^ Amax) * (3 ^ k + (m - 1) * 2 ^ S)) := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by decide)
    refine ⟨hsand, ?_⟩
    intro hstrip
    have h2S_lt : 2 ^ S < 2 * (2 ^ S - 3 ^ k) := by omega
    have h3m2_pos : 0 < 3 ^ Amax - 2 ^ Amax := by
      have : 2 ^ Amax < 3 ^ Amax := Nat.pow_lt_pow_left (by decide) (by omega)
      omega
    have hpos_lhs : 0 < 3 ^ Amax * (2 ^ Amin - 1) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have h1 : 3 ^ Amax * (2 ^ Amin - 1) * 2 ^ S <
        2 * (3 ^ Amax * (2 ^ Amin - 1) * (2 ^ S - 3 ^ k)) := by
      calc 3 ^ Amax * (2 ^ Amin - 1) * 2 ^ S
          < 3 ^ Amax * (2 ^ Amin - 1) * (2 * (2 ^ S - 3 ^ k)) :=
            Nat.mul_lt_mul_of_pos_left h2S_lt hpos_lhs
        _ = 2 * (3 ^ Amax * (2 ^ Amin - 1) * (2 ^ S - 3 ^ k)) := by ring
    have h2 : 2 * ((3 ^ Amax - 2 ^ Amax) * (3 ^ k + (m - 1) * 2 ^ S)) <
        (2 * m - 1) * (3 ^ Amax - 2 ^ Amax) * 2 ^ S := by
      have hm_eq : 2 ^ S + 2 * (m - 1) * 2 ^ S = (2 * m - 1) * 2 ^ S := by
        calc 2 ^ S + 2 * (m - 1) * 2 ^ S = (1 + 2 * (m - 1)) * 2 ^ S := by ring
          _ = (2 * m - 1) * 2 ^ S := by rw [show 1 + 2 * (m - 1) = 2 * m - 1 by omega]
      have hlt_rhs : 2 * (3 ^ k + (m - 1) * 2 ^ S) < (2 * m - 1) * 2 ^ S := by
        calc 2 * (3 ^ k + (m - 1) * 2 ^ S)
            = 2 * 3 ^ k + 2 * (m - 1) * 2 ^ S := by ring
          _ < 2 ^ S + 2 * (m - 1) * 2 ^ S := by omega
          _ = (2 * m - 1) * 2 ^ S := hm_eq
      calc 2 * ((3 ^ Amax - 2 ^ Amax) * (3 ^ k + (m - 1) * 2 ^ S))
          = (3 ^ Amax - 2 ^ Amax) * (2 * (3 ^ k + (m - 1) * 2 ^ S)) := by ring
        _ < (3 ^ Amax - 2 ^ Amax) * ((2 * m - 1) * 2 ^ S) :=
            Nat.mul_lt_mul_of_pos_left hlt_rhs h3m2_pos
        _ = (2 * m - 1) * (3 ^ Amax - 2 ^ Amax) * 2 ^ S := by ring
    have h3 : 2 * (3 ^ Amax * (2 ^ Amin - 1) * (2 ^ S - 3 ^ k)) ≤
        2 * ((3 ^ Amax - 2 ^ Amax) * (3 ^ k + (m - 1) * 2 ^ S)) :=
      Nat.mul_le_mul_left 2 hsand
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 (le_trans h3 (le_of_lt h2)))

/-! ## §3. Report `MH` `[MH2B]` Sliding-Window, `(a, D)` Valley-Depth Flux Conservation, & Super-Exponential Deep-Descent Spectrum Ceiling -/

private theorem qShiftSum_const_54 (c : ℕ) :
    ∀ n, qShiftSum (fun _ => c) n = n * c := by
  intro n
  induction n with
  | zero => simp [qShiftSum]
  | succ n ih => simp only [qShiftSum, ih, Nat.succ_mul]

private theorem qShiftSum_single_override_54 {f : ℕ → ℕ} {va n t0 : ℕ}
    (ht0 : t0 < n) (hother : ∀ t < n, t ≠ t0 → f t = va) :
    qShiftSum f n = (n - 1) * va + f t0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [qShiftSum]
    by_cases hlast : t0 = n
    · subst hlast
      have hconst : qShiftSum f t0 = t0 * va := by
        rw [qShiftSum_congr_54 t0 (fun t ht => hother t (by omega) (by omega)), qShiftSum_const_54]
      rw [hconst, Nat.add_sub_cancel]
    · have hfn : f n = va := hother n (Nat.lt_succ_self n) (by omega)
      have hprev := ih (by omega) (fun t ht hne => hother t (by omega) hne)
      rw [hprev, hfn]
      have : (n - 1) * va + f t0 + va = ((n - 1) + 1) * va + f t0 := by ring
      rw [this, show n - 1 + 1 = n by omega, Nat.add_sub_cancel]

private theorem sumPrefix54_single_override_zero {g : ℕ → ℕ} {n t0 : ℕ}
    (ht0 : t0 < n) (hother : ∀ t < n, t ≠ t0 → g t = 0) :
    sumPrefix53 g n = g t0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumPrefix53]
    by_cases hlast : t0 = n
    · subst hlast
      have hzero : sumPrefix53 g t0 = 0 := by
        rw [sumPrefix54_congr t0 (fun t ht => hother t (by omega) (by omega)),
          sumPrefix54_const, mul_zero]
      rw [hzero, Nat.zero_add]
    · have hgn : g n = 0 := hother n (Nat.lt_succ_self n) (by omega)
      rw [ih (by omega) (fun t ht hne => hother t (by omega) hne), hgn, Nat.add_zero]

private theorem exists_non_va_or_all_va (f : ℕ → ℕ) (va : ℕ) :
    ∀ n, (∀ t < n, f t = va) ∨ (∃ t < n, f t ≠ va) := by
  intro n
  induction n with
  | zero => left; intro t ht; omega
  | succ n ih =>
    rcases ih with hall | ⟨t, ht, hne⟩
    · by_cases hn : f n = va
      · left; intro t ht
        by_cases htn : t = n
        · rwa [htn]
        · exact hall t (by omega)
      · right; exact ⟨n, Nat.lt_succ_self n, hn⟩
    · right; exact ⟨t, by omega, hne⟩

/-- Universal sliding-window forcing (`∀ r ≥ 1`, `∀ k ≥ r`):
whenever `q ^ k < 2 ^ qShiftSum v k`, there exists `i < k` with `q ^ r < 2 ^ blockSum v k r i`! -/
private theorem sliding_window_block_forcing_54 {q k r : ℕ} {v : ℕ → ℕ}
    (_hq3 : 3 ≤ q) (hr1 : 1 ≤ r) (hrk : r ≤ k) (hltD : q ^ k < 2 ^ qShiftSum v k) :
    ∃ i < k, q ^ r < 2 ^ blockSum v k r i := by
  -- Sum of all k blocks of length r equals r * S!
  have hsum_blocks : sumPrefix53 (fun i => blockSum v k r i) k = r * qShiftSum v k := by
    have hq_to_sum : ∀ f n, qShiftSum f n = sumPrefix53 f n := by
      intro f n; induction n with | zero => rfl | succ n ih => simp [qShiftSum, sumPrefix53, ih]
    unfold blockSum
    have h1 : sumPrefix53 (fun i => qShiftSum (fun t => v ((i + t) % k)) r) k =
        sumPrefix53 (fun i => sumPrefix53 (fun t => v ((i + t) % k)) r) k :=
      sumPrefix54_congr k (fun i _ => hq_to_sum _ r)
    rw [h1, sumPrefix54_swap]
    have h2 : sumPrefix53 (fun t => sumPrefix53 (fun i => v ((i + t) % k)) k) r =
        sumPrefix53 (fun _ => sumPrefix53 v k) r := by
      apply sumPrefix54_congr
      intro t ht
      have hcomm : sumPrefix53 (fun i => v ((i + t) % k)) k =
          sumPrefix53 (fun i => v ((t + i) % k)) k :=
        sumPrefix54_congr k (fun i _ => by rw [Nat.add_comm])
      rw [hcomm]; exact sumPrefix54_rot_mod v (by omega)
    rw [h2, sumPrefix54_const, ← hq_to_sum]
  -- If every block had 2 ^ blockSum ≤ q ^ r, then 2 ^ (r * S) ≤ (q ^ r) ^ k = (q ^ k) ^ r < 2 ^ (r * S), contradiction!
  by_contra hno
  have hall : ∀ i < k, 2 ^ blockSum v k r i ≤ q ^ r := by
    intro i hi
    by_contra hgt
    exact hno ⟨i, hi, by omega⟩
  have hpow_le : ∀ n ≤ k, 2 ^ sumPrefix53 (fun i => blockSum v k r i) n ≤ (q ^ r) ^ n := by
    intro n
    induction n with
    | zero => intro _; simp [sumPrefix53]
    | succ n ih =>
      intro hnk
      simp only [sumPrefix53, pow_add, pow_succ]
      exact Nat.mul_le_mul (ih (by omega)) (hall n (by omega))
  have hbound := hpow_le k le_rfl
  rw [hsum_blocks] at hbound
  have hlt_r : (q ^ r) ^ k < 2 ^ (r * qShiftSum v k) := by
    calc (q ^ r) ^ k = (q ^ k) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ qShiftSum v k) ^ r := Nat.pow_lt_pow_left hltD (by omega)
      _ = 2 ^ (r * qShiftSum v k) := by rw [← pow_mul, mul_comm]
  omega

/-- Exact `a`-block-to-deep-descent multiplicity under `SeparatedDescent v k v_a a`! -/
private theorem separated_descent_block_multiplicity {v : ℕ → ℕ} {k va a : ℕ}
    (ha1 : 1 ≤ a) (hak : a ≤ k) (hsep : SeparatedDescent v k va a) :
    (∀ d, d ≠ va → blockShiftEq v k a ((a - 1) * va + d) = a * countShiftEq v d k) ∧
    (∀ d, va < d → blockShiftGe v k a ((a - 1) * va + d) = a * countShiftGe v d k) := by
  constructor
  · intro d hdne
    unfold blockShiftEq countShiftEq
    rw [countPrefix_eq_sumPrefix54, countPrefix_eq_sumPrefix54]
    have hpt : ∀ i < k,
        (if decide (blockSum v k a i = (a - 1) * va + d) = true then 1 else 0) =
        sumPrefix53 (fun t => if decide (v ((i + t) % k) = d) = true then 1 else 0) a := by
      intro i hi
      rcases exists_non_va_or_all_va (fun t => v ((i + t) % k)) va a with hall | ⟨t0, ht0, hne0⟩
      · have hbs : blockSum v k a i = a * va := by
          unfold blockSum
          rw [qShiftSum_congr_54 a hall, qShiftSum_const_54]
        have hnot : blockSum v k a i ≠ (a - 1) * va + d := by
          rw [hbs]
          have : a * va = (a - 1) * va + va := by
            calc a * va = ((a - 1) + 1) * va := by rw [show a - 1 + 1 = a by omega]
              _ = (a - 1) * va + va := by ring
          omega
        rw [show decide (blockSum v k a i = (a - 1) * va + d) = false from decide_eq_false hnot]
        simp only [Bool.false_eq_true, ↓reduceIte]
        symm
        have hzero_a : sumPrefix53 (fun t => if decide (v ((i + t) % k) = d) = true then 1 else 0) a =
            sumPrefix53 (fun _ => 0) a :=
          sumPrefix54_congr a (fun t ht => by
            have hv : v ((i + t) % k) ≠ d := by rw [hall t ht]; exact hdne.symm
            rw [show decide (v ((i + t) % k) = d) = false from decide_eq_false hv]; rfl)
        rw [hzero_a, sumPrefix54_const, mul_zero]
      · have hother : ∀ t < a, t ≠ t0 → v ((i + t) % k) = va := by
          intro t ht hnet
          by_contra hnev
          exact hnet (hsep i hi t ht t0 ht0 hnev hne0)
        have hbs : blockSum v k a i = (a - 1) * va + v ((i + t0) % k) :=
          qShiftSum_single_override_54 ht0 hother
        have hrhs : sumPrefix53 (fun t => if decide (v ((i + t) % k) = d) = true then 1 else 0) a =
            (if decide (v ((i + t0) % k) = d) = true then 1 else 0) :=
          sumPrefix54_single_override_zero ht0 (fun t ht hnet => by
            have hv : v ((i + t) % k) ≠ d := by rw [hother t ht hnet]; exact hdne.symm
            rw [show decide (v ((i + t) % k) = d) = false from decide_eq_false hv]; rfl)
        rw [hbs, hrhs]
        by_cases heq : v ((i + t0) % k) = d
        · rw [heq, decide_eq_true rfl, decide_eq_true rfl]
        · have hnot : (a - 1) * va + v ((i + t0) % k) ≠ (a - 1) * va + d := by omega
          rw [decide_eq_false hnot, decide_eq_false heq]
    rw [sumPrefix54_congr k hpt, sumPrefix54_swap]
    have hinner : sumPrefix53
        (fun t => sumPrefix53 (fun i => if decide (v ((i + t) % k) = d) = true then 1 else 0) k) a =
        sumPrefix53 (fun _ => sumPrefix53 (fun i => if decide (v i = d) = true then 1 else 0) k) a := by
      apply sumPrefix54_congr
      intro t ht
      have hcomm :
          sumPrefix53 (fun i => if decide (v ((i + t) % k) = d) = true then 1 else 0) k =
          sumPrefix53 (fun i => if decide (v ((t + i) % k) = d) = true then 1 else 0) k :=
        sumPrefix54_congr k (fun i _ => by rw [Nat.add_comm])
      rw [hcomm]
      exact sumPrefix54_rot_mod (fun i => if decide (v i = d) = true then 1 else 0) (by omega)
    rw [hinner, sumPrefix54_const]
  · intro d hdg
    unfold blockShiftGe countShiftGe
    rw [countPrefix_eq_sumPrefix54, countPrefix_eq_sumPrefix54]
    have hpt : ∀ i < k,
        (if decide ((a - 1) * va + d ≤ blockSum v k a i) = true then 1 else 0) =
        sumPrefix53 (fun t => if decide (d ≤ v ((i + t) % k)) = true then 1 else 0) a := by
      intro i hi
      rcases exists_non_va_or_all_va (fun t => v ((i + t) % k)) va a with hall | ⟨t0, ht0, hne0⟩
      · have hbs : blockSum v k a i = a * va := by
          unfold blockSum
          rw [qShiftSum_congr_54 a hall, qShiftSum_const_54]
        have hnot : ¬ ((a - 1) * va + d ≤ blockSum v k a i) := by
          rw [hbs]
          have : a * va = (a - 1) * va + va := by
            calc a * va = ((a - 1) + 1) * va := by rw [show a - 1 + 1 = a by omega]
              _ = (a - 1) * va + va := by ring
          omega
        rw [show decide ((a - 1) * va + d ≤ blockSum v k a i) = false from decide_eq_false hnot]
        simp only [Bool.false_eq_true, ↓reduceIte]
        symm
        have hzero_a : sumPrefix53 (fun t => if decide (d ≤ v ((i + t) % k)) = true then 1 else 0) a =
            sumPrefix53 (fun _ => 0) a :=
          sumPrefix54_congr a (fun t ht => by
            have hv : ¬ (d ≤ v ((i + t) % k)) := by rw [hall t ht]; omega
            rw [show decide (d ≤ v ((i + t) % k)) = false from decide_eq_false hv]; rfl)
        rw [hzero_a, sumPrefix54_const, mul_zero]
      · have hother : ∀ t < a, t ≠ t0 → v ((i + t) % k) = va := by
          intro t ht hnet
          by_contra hnev
          exact hnet (hsep i hi t ht t0 ht0 hnev hne0)
        have hbs : blockSum v k a i = (a - 1) * va + v ((i + t0) % k) :=
          qShiftSum_single_override_54 ht0 hother
        have hrhs : sumPrefix53 (fun t => if decide (d ≤ v ((i + t) % k)) = true then 1 else 0) a =
            (if decide (d ≤ v ((i + t0) % k)) = true then 1 else 0) :=
          sumPrefix54_single_override_zero ht0 (fun t ht hnet => by
            have hv : ¬ (d ≤ v ((i + t) % k)) := by rw [hother t ht hnet]; omega
            rw [show decide (d ≤ v ((i + t) % k)) = false from decide_eq_false hv]; rfl)
        rw [hbs, hrhs]
        by_cases hge : d ≤ v ((i + t0) % k)
        · have hge2 : (a - 1) * va + d ≤ (a - 1) * va + v ((i + t0) % k) := by omega
          rw [decide_eq_true hge2, decide_eq_true hge]
        · have hnot : ¬ ((a - 1) * va + d ≤ (a - 1) * va + v ((i + t0) % k)) := by omega
          rw [decide_eq_false hnot, decide_eq_false hge]
    rw [sumPrefix54_congr k hpt, sumPrefix54_swap]
    have hinner : sumPrefix53
        (fun t => sumPrefix53 (fun i => if decide (d ≤ v ((i + t) % k)) = true then 1 else 0) k) a =
        sumPrefix53 (fun _ => sumPrefix53 (fun i => if decide (d ≤ v i) = true then 1 else 0) k) a := by
      apply sumPrefix54_congr
      intro t ht
      have hcomm :
          sumPrefix53 (fun i => if decide (d ≤ v ((i + t) % k)) = true then 1 else 0) k =
          sumPrefix53 (fun i => if decide (d ≤ v ((t + i) % k)) = true then 1 else 0) k :=
        sumPrefix54_congr k (fun i _ => by rw [Nat.add_comm])
      rw [hcomm]
      exact sumPrefix54_rot_mod (fun i => if decide (d ≤ v i) = true then 1 else 0) (by omega)
    rw [hinner, sumPrefix54_const]

private theorem harmBlockSpecPlus_m1_eq_54 (v₀r k r : ℕ) (v : ℕ → ℕ) :
    harmBlockSpecPlus v₀r 1 v k r =
      blockShiftEq v k r (v₀r + 1) + 2 * blockShiftGe v k r (v₀r + 2) := by
  unfold harmBlockSpecPlus blockShiftEq blockShiftGe
  rw [countPrefix_eq_sumPrefix54, countPrefix_eq_sumPrefix54, sumPrefix54_mul_left, ← sumPrefix54_add_fun]
  apply sumPrefix54_congr
  intro i _
  set s := blockSum v k r i
  by_cases h1 : s = v₀r + 1
  · have hgt : v₀r < s := by omega
    have hle : s ≤ v₀r + 1 := by omega
    have hnot2 : ¬ (v₀r + 2 ≤ s) := by omega
    have hv : 2 ^ 1 - 2 ^ (1 - (s - v₀r)) = 1 := by rw [h1, show v₀r + 1 - v₀r = 1 by omega]; decide
    simp only [hgt, hle, ↓reduceIte, hv,
      show decide (s = v₀r + 1) = true from decide_eq_true h1,
      show decide (v₀r + 2 ≤ s) = false from decide_eq_false hnot2, Bool.false_eq_true]
  · by_cases h2 : v₀r + 2 ≤ s
    · have hgt : v₀r < s := by omega
      have hnotle : ¬ (s ≤ v₀r + 1) := by omega
      simp only [hgt, hnotle, ↓reduceIte,
        show decide (s = v₀r + 1) = false from decide_eq_false h1,
        show decide (v₀r + 2 ≤ s) = true from decide_eq_true h2, Bool.false_eq_true]
      decide
    · have hnotgt : ¬ (v₀r < s) := by omega
      simp only [hnotgt, ↓reduceIte,
        show decide (s = v₀r + 1) = false from decide_eq_false h1,
        show decide (v₀r + 2 ≤ s) = false from decide_eq_false h2, Bool.false_eq_true]

/-- **Theorem 3 (Report `MH` `[MH2B]` Universal Sliding-Window & `(a, D)` Valley-Depth Flux-Conservation
Theorem + Exact `a`-Block-to-Deep-Descent Multiplicity + Super-Exponential `(a, m_h = 1)` Deep-Descent
Harmonic Spectrum Ceiling)**:
For ALL odd `q ≥ 3`, ALL `c ≥ 1`, ALL `k ≥ 1`, and ALL `CyclePlusChain q c x v k` with `x k = x 0`:
1. **Universal All-`r` Sliding-Window Forcing (`1 ≤ r ≤ k`)**: `∃ i < k, q ^ r < 2 ^ blockSum v k r i`,
   instantiating `3x + 1` `r = 1..5` (`blockSum ≥ [2, 4, 5, 7, 8]`) and `5x + 1` `r = 1..4` (`blockSum ≥ [3, 5, 7, 10]`).
2. **Universal `[MH2B]` `(a, D)` Valley-Depth Flux-Conservation (`∀ a ≥ 1`, `a ≤ k`, `∀ v_a ≥ 1`, `2 ^ v_a < q`)**:
   Under `SeparatedDescent v k v_a a`:
   - **`∃ j < k, q ^ a < 2 ^ ((a - 1) * v_a + v j)`**,
   - **Exact `a`-Block-to-Deep-Descent Multiplicity**: `blockShiftEq v k a ((a - 1) * v_a + d) = a * countShiftEq v d k`
     (`d ≠ v_a`) and `blockShiftGe v k a ((a - 1) * v_a + d) = a * countShiftGe v d k` (`v_a < d`).
3. **Exact `3x + 1` `(a, D)` Valley-Depth Table (`a = 1..8`) & Super-Exponential `(a, m_h = 1)` Deep-Descent
   Harmonic Ceiling (`2 ≤ a ≤ k`, `2 ^ v₀a < 3 ^ a < 2 ^ (v₀a + 1)`, `d₁a := 3 ^ a - 2 ^ v₀a`, `Da := v₀a + 2 - a`)**:
   Under `SeparatedDescent v k 1 a` and `∀ i < k, 1 < x i`:
   - `a = 1..8 ⇒ ∃ j < k, v j ≥ [2, 3, 3, 4, 4, 5, 6, 6]`,
   - **`∀ i < k, 2 ^ a - 1 ≤ x i`** (via `A_min = a - 1` carry-lift), AND
   - **`2 * (d₁a * (2 ^ a - 1) + 3 ^ (a - 1)) * (2 ^ S - 3 ^ k) ≤ a * 3 ^ (a - 1) * (countShiftEq v Da k + 2 * countShiftGe v (Da + 1) k) * 2 ^ S`**! -/
theorem universal_mh2b_sliding_window_valley_depth_flux_conservation_and_super_exponential_deep_descent_ceiling
    {q c k : ℕ} {x v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    (∀ r, 1 ≤ r → r ≤ k → ∃ i < k, q ^ r < 2 ^ blockSum v k r i) ∧
    (q = 3 →
      (1 ≤ k → ∃ i < k, 2 ≤ blockSum v k 1 i) ∧
      (2 ≤ k → ∃ i < k, 4 ≤ blockSum v k 2 i) ∧
      (3 ≤ k → ∃ i < k, 5 ≤ blockSum v k 3 i) ∧
      (4 ≤ k → ∃ i < k, 7 ≤ blockSum v k 4 i) ∧
      (5 ≤ k → ∃ i < k, 8 ≤ blockSum v k 5 i)) ∧
    (q = 5 →
      (1 ≤ k → ∃ i < k, 3 ≤ blockSum v k 1 i) ∧
      (2 ≤ k → ∃ i < k, 5 ≤ blockSum v k 2 i) ∧
      (3 ≤ k → ∃ i < k, 7 ≤ blockSum v k 3 i) ∧
      (4 ≤ k → ∃ i < k, 10 ≤ blockSum v k 4 i)) ∧
    (∀ a va, 1 ≤ a → a ≤ k → 1 ≤ va → 2 ^ va < q → SeparatedDescent v k va a →
      (∃ j < k, q ^ a < 2 ^ ((a - 1) * va + v j)) ∧
      (∀ d, d ≠ va → blockShiftEq v k a ((a - 1) * va + d) = a * countShiftEq v d k) ∧
      (∀ d, va < d → blockShiftGe v k a ((a - 1) * va + d) = a * countShiftGe v d k)) ∧
    (q = 3 → c = 1 → (∀ i < k, 1 < x i) →
      ((1 ≤ k → SeparatedDescent v k 1 1 → ∃ j < k, 2 ≤ v j) ∧
        (2 ≤ k → SeparatedDescent v k 1 2 → ∃ j < k, 3 ≤ v j) ∧
        (3 ≤ k → SeparatedDescent v k 1 3 → ∃ j < k, 3 ≤ v j) ∧
        (4 ≤ k → SeparatedDescent v k 1 4 → ∃ j < k, 4 ≤ v j) ∧
        (5 ≤ k → SeparatedDescent v k 1 5 → ∃ j < k, 4 ≤ v j) ∧
        (6 ≤ k → SeparatedDescent v k 1 6 → ∃ j < k, 5 ≤ v j) ∧
        (7 ≤ k → SeparatedDescent v k 1 7 → ∃ j < k, 6 ≤ v j) ∧
        (8 ≤ k → SeparatedDescent v k 1 8 → ∃ j < k, 6 ≤ v j)) ∧
      (∀ a v₀a, 2 ≤ a → a ≤ k → 2 ^ v₀a < 3 ^ a → 3 ^ a < 2 ^ (v₀a + 1) →
        SeparatedDescent v k 1 a →
        let d₁a := 3 ^ a - 2 ^ v₀a
        let Da := v₀a + 2 - a
        (∀ i < k, 2 ^ a - 1 ≤ x i) ∧
        2 * (d₁a * (2 ^ a - 1) + 3 ^ (a - 1)) * (2 ^ S - 3 ^ k) ≤
          a * 3 ^ (a - 1) * (countShiftEq v Da k + 2 * countShiftGe v (Da + 1) k) * 2 ^ S)) := by
  dsimp only
  set S := qShiftSum v k
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc
  have hltD : q ^ k < 2 ^ S := hfund0.1
  have hsw : ∀ r, 1 ≤ r → r ≤ k → ∃ i < k, q ^ r < 2 ^ blockSum v k r i :=
    fun r hr1 hrk => sliding_window_block_forcing_54 hq3 hr1 hrk hltD
  have hsep_force : ∀ a va, 1 ≤ a → a ≤ k → 1 ≤ va → 2 ^ va < q → SeparatedDescent v k va a →
      ∃ j < k, q ^ a < 2 ^ ((a - 1) * va + v j) := by
    intro a va ha1 hak _ hva_lt hsep
    obtain ⟨i, hi, hgt⟩ := hsw a ha1 hak
    rcases exists_non_va_or_all_va (fun t => v ((i + t) % k)) va a with hall | ⟨t0, ht0, hne0⟩
    · exfalso
      have hbs : blockSum v k a i = a * va := by
        unfold blockSum; rw [qShiftSum_congr_54 a hall, qShiftSum_const_54]
      rw [hbs] at hgt
      have h2lt : 2 ^ (a * va) < q ^ a := by
        rw [mul_comm, pow_mul]; exact Nat.pow_lt_pow_left hva_lt (by omega)
      omega
    · have hother : ∀ t < a, t ≠ t0 → v ((i + t) % k) = va := by
        intro t ht hnet
        by_contra hnev
        exact hnet (hsep i hi t ht t0 ht0 hnev hne0)
      have hbs : blockSum v k a i = (a - 1) * va + v ((i + t0) % k) :=
        qShiftSum_single_override_54 ht0 hother
      rw [hbs] at hgt
      exact ⟨(i + t0) % k, Nat.mod_lt _ (by omega), hgt⟩
  have hpow_ge_of_gt : ∀ {a b m : ℕ}, 2 ^ (m - 1) < a → a < 2 ^ b → m ≤ b := by
    intro a b m h1 h2
    by_contra hlt
    have hle : b ≤ m - 1 := by omega
    have hpow : 2 ^ b ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) hle
    omega
  refine ⟨hsw, ?_, ?_,
    fun a va ha1 hak hva1 hva_lt hsep =>
      ⟨hsep_force a va ha1 hak hva1 hva_lt hsep, separated_descent_block_multiplicity ha1 hak hsep⟩,
    ?_⟩
  · intro hq3eq
    subst hq3eq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hk1; obtain ⟨i, hi, hgt⟩ := hsw 1 (by decide) hk1
      exact ⟨i, hi, hpow_ge_of_gt (m := 2) (by decide) hgt⟩
    · intro hk2; obtain ⟨i, hi, hgt⟩ := hsw 2 (by decide) hk2
      exact ⟨i, hi, hpow_ge_of_gt (m := 4) (by decide) hgt⟩
    · intro hk3; obtain ⟨i, hi, hgt⟩ := hsw 3 (by decide) hk3
      exact ⟨i, hi, hpow_ge_of_gt (m := 5) (by decide) hgt⟩
    · intro hk4; obtain ⟨i, hi, hgt⟩ := hsw 4 (by decide) hk4
      exact ⟨i, hi, hpow_ge_of_gt (m := 7) (by decide) hgt⟩
    · intro hk5; obtain ⟨i, hi, hgt⟩ := hsw 5 (by decide) hk5
      exact ⟨i, hi, hpow_ge_of_gt (m := 8) (by decide) hgt⟩
  · intro hq5eq
    subst hq5eq
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hk1; obtain ⟨i, hi, hgt⟩ := hsw 1 (by decide) hk1
      exact ⟨i, hi, hpow_ge_of_gt (m := 3) (by decide) hgt⟩
    · intro hk2; obtain ⟨i, hi, hgt⟩ := hsw 2 (by decide) hk2
      exact ⟨i, hi, hpow_ge_of_gt (m := 5) (by decide) hgt⟩
    · intro hk3; obtain ⟨i, hi, hgt⟩ := hsw 3 (by decide) hk3
      exact ⟨i, hi, hpow_ge_of_gt (m := 7) (by decide) hgt⟩
    · intro hk4; obtain ⟨i, hi, hgt⟩ := hsw 4 (by decide) hk4
      exact ⟨i, hi, hpow_ge_of_gt (m := 10) (by decide) hgt⟩
  · intro hq3eq hc1eq hgt1
    subst hq3eq hc1eq
    constructor
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h1 hsep; obtain ⟨j, hj, hgt⟩ := hsep_force 1 1 (by decide) h1 (by decide) (by decide) hsep
        have hle := hpow_ge_of_gt (m := 2) (by decide) hgt; exact ⟨j, hj, by omega⟩
      · intro h2 hsep; obtain ⟨j, hj, hgt⟩ := hsep_force 2 1 (by decide) h2 (by decide) (by decide) hsep
        have hle := hpow_ge_of_gt (m := 4) (by decide) hgt; exact ⟨j, hj, by omega⟩
      · intro h3 hsep; obtain ⟨j, hj, hgt⟩ := hsep_force 3 1 (by decide) h3 (by decide) (by decide) hsep
        have hle := hpow_ge_of_gt (m := 5) (by decide) hgt; exact ⟨j, hj, by omega⟩
      · intro h4 hsep; obtain ⟨j, hj, hgt⟩ := hsep_force 4 1 (by decide) h4 (by decide) (by decide) hsep
        have hle := hpow_ge_of_gt (m := 7) (by decide) hgt; exact ⟨j, hj, by omega⟩
      · intro h5 hsep; obtain ⟨j, hj, hgt⟩ := hsep_force 5 1 (by decide) h5 (by decide) (by decide) hsep
        have hle := hpow_ge_of_gt (m := 8) (by decide) hgt; exact ⟨j, hj, by omega⟩
      · intro h6 hsep; obtain ⟨j, hj, hgt⟩ := hsep_force 6 1 (by decide) h6 (by decide) (by decide) hsep
        have hle := hpow_ge_of_gt (m := 10) (by decide) hgt; exact ⟨j, hj, by omega⟩
      · intro h7 hsep; obtain ⟨j, hj, hgt⟩ := hsep_force 7 1 (by decide) h7 (by decide) (by decide) hsep
        have hle := hpow_ge_of_gt (m := 12) (by decide) hgt; exact ⟨j, hj, by omega⟩
      · intro h8 hsep; obtain ⟨j, hj, hgt⟩ := hsep_force 8 1 (by decide) h8 (by decide) (by decide) hsep
        have hle := hpow_ge_of_gt (m := 13) (by decide) hgt; exact ⟨j, hj, by omega⟩
    · intro a v₀a ha2 hak hlo hhi hsep
      set d₁a := 3 ^ a - 2 ^ v₀a
      set Da := v₀a + 2 - a
      -- Step 1: Every local valley starts an ascent run of length ≥ a - 1!
      have hval_run : ∀ r < k, v r = 1 → 2 ≤ v ((r + k - 1) % k) → ∀ t < a - 1, v ((r + t) % k) = 1 := by
        intro r hr _ hprev t ht
        set p := (r + k - 1) % k
        have hp : p < k := Nat.mod_lt _ (by omega)
        have hvp_ne1 : v ((p + 0) % k) ≠ 1 := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt hp]; omega
        have hidx : (p + (t + 1)) % k = (r + t) % k := by
          dsimp only [p]
          have h1 : ((r + k - 1) % k + (t + 1)) % k = (r + k - 1 + (t + 1)) % k := by
            rw [Nat.add_mod ((r + k - 1) % k), Nat.mod_mod, ← Nat.add_mod]
          rw [h1, show r + k - 1 + (t + 1) = (r + t) + k by omega, Nat.add_mod_right]
        by_contra hnet1
        have h0eq : t + 1 = 0 := hsep p hp (t + 1) (by omega) 0 (by omega) (by rwa [hidx]) hvp_ne1
        omega
      -- Step 2: Carry-lift floor x i ≥ 2 ^ a - 1 for ALL i < k!
      have hlock := ((universal_all_m_valley_carry_lift_global_minimum_valley_rigidity_and_min_ascent_lock
        (q := 3) (c := 1) (k := k) (x := x) (v := v) (by decide) (by decide) hk hch hcyc).2.2 rfl rfl hgt1).1
        (a - 1) (by omega) hval_run
      have hfloor : ∀ i < k, 2 ^ a - 1 ≤ x i := by
        intro i hi
        have h1 := hlock.1 i hi
        rwa [show a - 1 + 1 = a by omega] at h1
      -- Step 3: Instantiate Stage 642 Theorem 1 at (r = a, m = 1) and apply exact a-multiplicity!
      have hthm := (universal_all_r_all_m_harmonic_block_spectrum_conservation_bounds
        (q := 3) (v₀r := v₀a) (c := 1) (k := k) (r := a) (m := 1) (rot := 0) (a := 0) (x := x) (v := v)
        (by decide) hlo hhi (by decide) (by omega) hak (by omega)).2.2.1 hch hcyc
      obtain ⟨j, hj, hceil, _, _⟩ := hthm
      have ha_le_v0a : a ≤ v₀a := by
        by_contra hgt
        have hle : v₀a + 1 ≤ a := by omega
        have hpow : 2 ^ (v₀a + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hle
        have h2lt3 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
        omega
      have hDa_gt1 : 1 < Da := by dsimp only [Da]; omega
      have hDa_eq : (a - 1) * 1 + Da = v₀a + 1 := by dsimp only [Da]; omega
      have hDa1_eq : (a - 1) * 1 + (Da + 1) = v₀a + 2 := by dsimp only [Da]; omega
      obtain ⟨hmult_eq, hmult_ge⟩ := separated_descent_block_multiplicity (by omega) hak hsep
      have hH : harmBlockSpecPlus v₀a 1 v k a =
          a * (countShiftEq v Da k + 2 * countShiftGe v (Da + 1) k) := by
        rw [harmBlockSpecPlus_m1_eq_54, ← hDa_eq, ← hDa1_eq,
          hmult_eq Da (by omega), hmult_ge (Da + 1) (by omega)]
        ring
      have hxj : 2 ^ a - 1 ≤ x j := hfloor j hj
      have hfinal : 2 * (d₁a * (2 ^ a - 1) + 3 ^ (a - 1)) * (2 ^ S - 3 ^ k) ≤
          a * 3 ^ (a - 1) * (countShiftEq v Da k + 2 * countShiftGe v (Da + 1) k) * 2 ^ S := by
        calc 2 * (d₁a * (2 ^ a - 1) + 3 ^ (a - 1)) * (2 ^ S - 3 ^ k)
            ≤ 2 ^ 1 * (d₁a * x j + 3 ^ (a - 1) * 1) * (2 ^ S - 3 ^ k) := by
              rw [pow_one, mul_one]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
                (Nat.add_le_add_right (Nat.mul_le_mul_left _ hxj) _))
          _ ≤ 3 ^ (a - 1) * 1 * harmBlockSpecPlus v₀a 1 v k a * 2 ^ S := hceil
          _ = a * 3 ^ (a - 1) * (countShiftEq v Da k + 2 * countShiftGe v (Da + 1) k) * 2 ^ S := by
              rw [hH]; ring
      exact ⟨hfloor, hfinal⟩

/-! ## §4. Zero-Sieve `r = 5` Quintuple-Spectrum `3x + 1` Rigidity & Dual `3x - c` `r = 2, 4` Ceilings -/

private theorem harmBlockSpecPlus_m3_eq_54 (v₀r k r : ℕ) (v : ℕ → ℕ) :
    harmBlockSpecPlus v₀r 3 v k r =
      4 * blockShiftEq v k r (v₀r + 1) + 6 * blockShiftEq v k r (v₀r + 2) +
      7 * blockShiftEq v k r (v₀r + 3) + 8 * blockShiftGe v k r (v₀r + 4) := by
  unfold harmBlockSpecPlus blockShiftEq blockShiftGe
  rw [countPrefix_eq_sumPrefix54, countPrefix_eq_sumPrefix54, countPrefix_eq_sumPrefix54,
    countPrefix_eq_sumPrefix54, sumPrefix54_mul_left, sumPrefix54_mul_left, sumPrefix54_mul_left,
    sumPrefix54_mul_left, ← sumPrefix54_add_fun, ← sumPrefix54_add_fun, ← sumPrefix54_add_fun]
  apply sumPrefix54_congr
  intro i _
  set s := blockSum v k r i
  by_cases h1 : s = v₀r + 1
  · have hgt : v₀r < s := by omega
    have hle : s ≤ v₀r + 3 := by omega
    have h2 : s ≠ v₀r + 2 := by omega
    have h3 : s ≠ v₀r + 3 := by omega
    have h4 : ¬ (v₀r + 4 ≤ s) := by omega
    have hv : 2 ^ 3 - 2 ^ (3 - (s - v₀r)) = 4 := by rw [h1, show v₀r + 1 - v₀r = 1 by omega]; decide
    simp only [hgt, hle, ↓reduceIte, hv,
      show decide (s = v₀r + 1) = true from decide_eq_true h1,
      show decide (s = v₀r + 2) = false from decide_eq_false h2,
      show decide (s = v₀r + 3) = false from decide_eq_false h3,
      show decide (v₀r + 4 ≤ s) = false from decide_eq_false h4, Bool.false_eq_true]
  · by_cases h2 : s = v₀r + 2
    · have hgt : v₀r < s := by omega
      have hle : s ≤ v₀r + 3 := by omega
      have h3 : s ≠ v₀r + 3 := by omega
      have h4 : ¬ (v₀r + 4 ≤ s) := by omega
      have hv : 2 ^ 3 - 2 ^ (3 - (s - v₀r)) = 6 := by rw [h2, show v₀r + 2 - v₀r = 2 by omega]; decide
      simp only [hgt, hle, ↓reduceIte, hv,
        show decide (s = v₀r + 1) = false from decide_eq_false h1,
        show decide (s = v₀r + 2) = true from decide_eq_true h2,
        show decide (s = v₀r + 3) = false from decide_eq_false h3,
        show decide (v₀r + 4 ≤ s) = false from decide_eq_false h4, Bool.false_eq_true]
    · by_cases h3 : s = v₀r + 3
      · have hgt : v₀r < s := by omega
        have hle : s ≤ v₀r + 3 := by omega
        have h4 : ¬ (v₀r + 4 ≤ s) := by omega
        have hv : 2 ^ 3 - 2 ^ (3 - (s - v₀r)) = 7 := by rw [h3, show v₀r + 3 - v₀r = 3 by omega]; decide
        simp only [hgt, hle, ↓reduceIte, hv,
          show decide (s = v₀r + 1) = false from decide_eq_false h1,
          show decide (s = v₀r + 2) = false from decide_eq_false h2,
          show decide (s = v₀r + 3) = true from decide_eq_true h3,
          show decide (v₀r + 4 ≤ s) = false from decide_eq_false h4, Bool.false_eq_true]
      · by_cases h4 : v₀r + 4 ≤ s
        · have hgt : v₀r < s := by omega
          have hnotle : ¬ (s ≤ v₀r + 3) := by omega
          simp only [hgt, hnotle, ↓reduceIte,
            show decide (s = v₀r + 1) = false from decide_eq_false h1,
            show decide (s = v₀r + 2) = false from decide_eq_false h2,
            show decide (s = v₀r + 3) = false from decide_eq_false h3,
            show decide (v₀r + 4 ≤ s) = true from decide_eq_true h4, Bool.false_eq_true]
          decide
        · have hnotgt : ¬ (v₀r < s) := by omega
          simp only [hnotgt, ↓reduceIte,
            show decide (s = v₀r + 1) = false from decide_eq_false h1,
            show decide (s = v₀r + 2) = false from decide_eq_false h2,
            show decide (s = v₀r + 3) = false from decide_eq_false h3,
            show decide (v₀r + 4 ≤ s) = false from decide_eq_false h4, Bool.false_eq_true]

/-- **Theorem 4 (Zero-Sieve `r = 5` Quintuple-Spectrum `3x + 1` Rigidity & Dual `3x - c` `r = 2, 4`
Exact Block-Ascent Ceilings)**:
1. **Zero-Sieve `r = 5` `3x + 1` Quintuple-Spectrum Rigidity (`∀ k ≥ 5`, `∀ i < k, 1 < x i`)**:
   Exploiting the best upper convergent `8 / 5 > log₂ 3` (`2^7 = 128 < 243 = 3^5 < 256 = 2^8`, `d₁₅ = 115`):
   - `1 ≤ Q_8 + Q_{≥9}` (forcing a consecutive quintuple with sum `≥ 8`),
   - **`1772 * (2 ^ S - 3 ^ k) ≤ 81 * (Q_8 + 2 * Q_{≥9}) * 2 ^ S`** (`m = 1`, ratio `21.88`!),
   - **`7088 * (2 ^ S - 3 ^ k) ≤ 81 * (4 * Q_8 + 6 * Q_9 + 7 * Q_{10} + 8 * Q_{≥11}) * 2 ^ S`** (`m = 3`),
   - Sparse-quintuple proximity (`∀ k ≥ 5`):
     * `Q_8 = 1 ∧ Q_{≥9} = 0 → 1691 * 2 ^ S ≤ 1772 * 3 ^ k` (`2^S / 3^k ≤ 1.0479`!),
     * `Q_8 ≤ 2 ∧ Q_{≥9} = 0 → 805 * 2 ^ S ≤ 886 * 3 ^ k` (`2^S / 3^k ≤ 1.1006`!).
2. **Dual `3x - c` `r = 2` (`d₂₂ = 7, minCycNum 3 2 = 5`) & `r = 4` (`d₂₄ = 47, minCycNum 3 4 = 65`)
   Exact Block-Ascent Ceilings (`∀ c ≥ 1`)**:
   - `2 ≤ k → ∃ j < k, 3 * (7 * x j + 5 * c) * (3 ^ k - 2 ^ S) ≤ c * exactBlockAscSpec 3 v k 2 * 3 ^ k`,
   - `4 ≤ k → ∃ j < k, 3 * (47 * x j + 65 * c) * (3 ^ k - 2 ^ S) ≤ c * exactBlockAscSpec 6 v k 4 * 3 ^ k`! -/
theorem collatz_r5_quintuple_spectrum_rigidity_and_qx_minus_r2_r4_block_ascent_ceilings
    {c k : ℕ} {x v : ℕ → ℕ} (hc : 1 ≤ c) :
    let S := qShiftSum v k
    let Q8 := blockShiftEq v k 5 8
    let Qge9 := blockShiftGe v k 5 9
    let Q9 := blockShiftEq v k 5 9
    let Q10 := blockShiftEq v k 5 10
    let Qge11 := blockShiftGe v k 5 11
    (5 ≤ k → CyclePlusChain 3 1 x v k → x k = x 0 → (∀ i < k, 1 < x i) →
      1 ≤ Q8 + Qge9 ∧
      1772 * (2 ^ S - 3 ^ k) ≤ 81 * (Q8 + 2 * Qge9) * 2 ^ S ∧
      7088 * (2 ^ S - 3 ^ k) ≤ 81 * (4 * Q8 + 6 * Q9 + 7 * Q10 + 8 * Qge11) * 2 ^ S ∧
      (Q8 = 1 → Qge9 = 0 → 1691 * 2 ^ S ≤ 1772 * 3 ^ k) ∧
      (Q8 ≤ 2 → Qge9 = 0 → 805 * 2 ^ S ≤ 886 * 3 ^ k)) ∧
    (2 ≤ k → CycleMinusChain 3 c x v k → x k = x 0 →
      ∃ j < k, 3 * (7 * x j + 5 * c) * (3 ^ k - 2 ^ S) ≤
        c * exactBlockAscSpec 3 v k 2 * 3 ^ k ∧ 1 ≤ exactBlockAscSpec 3 v k 2) ∧
    (4 ≤ k → CycleMinusChain 3 c x v k → x k = x 0 →
      ∃ j < k, 3 * (47 * x j + 65 * c) * (3 ^ k - 2 ^ S) ≤
        c * exactBlockAscSpec 6 v k 4 * 3 ^ k ∧ 1 ≤ exactBlockAscSpec 6 v k 4) := by
  dsimp only
  set S := qShiftSum v k
  set Q8 := blockShiftEq v k 5 8
  set Qge9 := blockShiftGe v k 5 9
  set Q9 := blockShiftEq v k 5 9
  set Q10 := blockShiftEq v k 5 10
  set Qge11 := blockShiftGe v k 5 11
  refine ⟨?_, ?_, ?_⟩
  · intro hk5 hch hcyc hgt1
    have hge7 := collatz_gt1_implies_ge7_54 (by omega) hch hcyc hgt1
    have hm1 := (universal_all_r_all_m_harmonic_block_spectrum_conservation_bounds
      (q := 3) (v₀r := 7) (c := 1) (k := k) (r := 5) (m := 1) (rot := 0) (a := 0) (x := x) (v := v)
      (by decide) (by decide) (by decide) (by decide) (by decide) hk5 (by omega)).2.2.1 hch hcyc
    obtain ⟨j1, hj1, hceil1, _, hH1_pos⟩ := hm1
    have hH1_eq : harmBlockSpecPlus 7 1 v k 5 = Q8 + 2 * Qge9 := harmBlockSpecPlus_m1_eq_54 7 k 5 v
    rw [hH1_eq] at hceil1 hH1_pos
    have hxj1 : 7 ≤ x j1 := hge7 j1 hj1
    have h1772 : 1772 * (2 ^ S - 3 ^ k) ≤ 81 * (Q8 + 2 * Qge9) * 2 ^ S := by
      have hsub : (3 ^ 5 - 2 ^ 7 : ℕ) = 115 := by decide
      have hpow : (3 ^ (5 - 1) : ℕ) = 81 := by decide
      rw [hsub, hpow, pow_one, mul_one] at hceil1
      have hle : 1772 ≤ 2 * (115 * x j1 + 81) := by omega
      exact le_trans (Nat.mul_le_mul_right _ hle) hceil1
    have hm3 := (universal_all_r_all_m_harmonic_block_spectrum_conservation_bounds
      (q := 3) (v₀r := 7) (c := 1) (k := k) (r := 5) (m := 3) (rot := 0) (a := 0) (x := x) (v := v)
      (by decide) (by decide) (by decide) (by decide) (by decide) hk5 (by omega)).2.2.1 hch hcyc
    obtain ⟨j3, hj3, hceil3, _, _⟩ := hm3
    have hH3_eq : harmBlockSpecPlus 7 3 v k 5 = 4 * Q8 + 6 * Q9 + 7 * Q10 + 8 * Qge11 :=
      harmBlockSpecPlus_m3_eq_54 7 k 5 v
    rw [hH3_eq] at hceil3
    have hxj3 : 7 ≤ x j3 := hge7 j3 hj3
    have h7088 : 7088 * (2 ^ S - 3 ^ k) ≤ 81 * (4 * Q8 + 6 * Q9 + 7 * Q10 + 8 * Qge11) * 2 ^ S := by
      have hsub : (3 ^ 5 - 2 ^ 7 : ℕ) = 115 := by decide
      have hpow : (3 ^ (5 - 1) : ℕ) = 81 := by decide
      have h23 : (2 ^ 3 : ℕ) = 8 := by decide
      rw [hsub, hpow, h23, mul_one] at hceil3
      have hle : 7088 ≤ 8 * (115 * x j3 + 81) := by omega
      exact le_trans (Nat.mul_le_mul_right _ hle) hceil3
    refine ⟨by omega, h1772, h7088, ?_, ?_⟩
    · intro hQ8 hQ9; rw [hQ8, hQ9] at h1772; omega
    · intro hQ8 hQ9
      have hle2 : Q8 + 2 * Qge9 ≤ 2 := by omega
      have h162 : 1772 * (2 ^ S - 3 ^ k) ≤ 81 * 2 * 2 ^ S :=
        le_trans h1772 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle2))
      omega
  · intro hk2 hch hcyc
    have hm := (universal_all_r_all_m_harmonic_block_spectrum_conservation_bounds
      (q := 3) (v₀r := 3) (c := c) (k := k) (r := 2) (m := 1) (rot := 0) (a := 0) (x := x) (v := v)
      (by decide) (by decide) (by decide) hc (by decide) hk2 (by omega)).2.2.2 hch hcyc
    obtain ⟨j, hj, hceil, hpos⟩ := hm
    have hd2 : (2 ^ (3 + 1) - 3 ^ 2 : ℕ) = 7 := by decide
    have hmc : minCycNum 3 2 = 5 := by decide
    rw [hd2, hmc] at hceil
    exact ⟨j, hj, hceil, hpos⟩
  · intro hk4 hch hcyc
    have hm := (universal_all_r_all_m_harmonic_block_spectrum_conservation_bounds
      (q := 3) (v₀r := 6) (c := c) (k := k) (r := 4) (m := 1) (rot := 0) (a := 0) (x := x) (v := v)
      (by decide) (by decide) (by decide) hc (by decide) hk4 (by omega)).2.2.2 hch hcyc
    obtain ⟨j, hj, hceil, hpos⟩ := hm
    have hd2 : (2 ^ (6 + 1) - 3 ^ 4 : ℕ) = 47 := by decide
    have hmc : minCycNum 3 4 = 65 := by decide
    rw [hd2, hmc] at hceil
    exact ⟨j, hj, hceil, hpos⟩

/-! ## §5. Mandatory 4-Way Sharp Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Theorem 5 (Mandatory 4-Way Sharp Falsification of Exact Peak-Valley Telescoping, `A_max`
Exponential Dampening, Report `MH` `[MH2B]` `(a, D)` Valley-Depth Forcing, and `r = 5` / `r = 2, 4`
Block-Spectrum Ceilings across `3x - 1`, ALL THREE Genuine Positive `5x + 1` Cycles, Affine
`3x + 5` / `3x + 243`, and `ℤ_{(2)} {5/7, 11/7}`)**:
Certifies with `0` non-standard assumptions (`decide`) that:
1. **`3x - 1` Sharp Reversals & Exact `q x - c` Ceilings**:
   - `{5, 7}` (`v = [1, 2]`, `m = 1, A_max = 1, a = 2, d = 2`): `2^3 = 8 < 9 = 3^2` (sharp `[MH2B]` reverse!),
     exact `q x - c` peak-valley telescoping (`desFlux + 3*peakW = 3*valW - 3*(3^2 - 2^3) ⇒ 6 + 18 = 27 - 3`),
     and `r = 2` exact block-ascent ceiling (`3 * (7 * 5 + 5) * (9 - 8) = 120 ≤ 16 * 9 = 144`!),
   - `{17, 25, 37, 55, 41, 61, 91}` (`k = 7, S = 11, m = 2`): `r = 4` exact block-ascent ceiling!
2. **ALL THREE Genuine Positive `5x + 1` Cycles (ALL THREE TIGHT FOR `[MH2B]` & PEAK-VALLEY TELESCOPING!)**:
   - `{1, 3}` (`v = [1, 4]`, `a = 2, d = 4`): `2^(1+4) = 32 > 25 = 5^2` (`2^4 = 16 < 25` TIGHT!), exact telescoping
     `ascFlux + 5*peakW = 5*valW` (`15 + 10 = 25`), `A_max = 1` dampening (`5 * 1 * (3*1 - 1) * (32 - 25) = 70 ≤ 1 * 4 * (5 - 2) * 25 = 300`),
   - `{13, 33, 83}` (`v = [1, 1, 5]`, `a = 3, d = 5`): `2^(2+5) = 128 > 125 = 5^3` (`2^6 = 64 < 125` TIGHT!),
     exact telescoping (`105 + 20 = 125`), `A_max = 2` dampening (`25 * 1 * (3*13 - 1) * 3 = 2850 ≤ 4 * (25 - 4) * 125 = 10500`),
   - `{17, 43, 27}` (`v = [1, 3, 3]`, `r = 3` sum `7`, `2^7 = 128 > 125 = 5^3` TIGHT!), exact telescoping
     (`75 + 50 = 125`), `A_max = 1` dampening (`5 * 1 * (3*17 - 1) * 3 = 750 ≤ 4 * (5 - 2) * 125 = 1500`).
3. **Affine `3x + c` Sharp Witnesses**:
   - `3x + 5 {23, 37, 29}` (`v = [1, 2, 2]`, `m = 1, A_max = 1`): `3 * (23 - 5) * (32 - 27) = 270 = 270 = 5 * 2 * (3 - 2) * 27` (LITERAL EQUALITY in `A_max = 1` dampening!!),
   - `3x + 243 {243 = 3^5}` (`k = 1, v = [2]`, `a = 1, d = 2`): `2^2 * 243 = 3 * 243 + 243` (falsifies `1 < x_j` / `c = 1`!).
4. **`ℤ_{(2)} {5/7, 11/7}` (`v = [1, 3]`, `a = 2, d = 3`, pure-`ℕ` cross-multiplied)**:
   `2^1 * 11 = 3 * 5 + 7`, `2^3 * 5 = 3 * 11 + 7`, `2^(1+3) = 16 > 9 = 3^2` (`2^3 = 8 < 9` TIGHT for `[MH2B]`!)! -/
theorem falsification_all_m_peak_valley_telescoping_mh2b_valley_depth_and_r5_quintuple_four_way_witnesses :
    -- 1. 3x - 1 {5, 7} & {17..91}
    (((2 : ℕ) ^ 1 * 7 = 3 * 5 - 1 ∧ (2 : ℕ) ^ 2 * 5 = 3 * 7 - 1 ∧
        (2 : ℕ) ^ (1 + 2) < 3 ^ 2 ∧
        (4 - 3) * (2 ^ 1 * 3 ^ 1) + 3 * (2 ^ 1 * 3 ^ 1) + 3 * (3 ^ 2 - 2 ^ 3) = 3 * 3 ^ 2 ∧
        (3 : ℕ) * (7 * 5 + 5 * 1) * (3 ^ 2 - 2 ^ 3) ≤ 1 * (2 * (2 ^ 4 - 2 ^ 3)) * 3 ^ 2) ∧
     ((2 : ℕ) ^ 1 * 25 = 3 * 17 - 1 ∧ (2 : ℕ) ^ 1 * 37 = 3 * 25 - 1 ∧
        (2 : ℕ) ^ 1 * 55 = 3 * 37 - 1 ∧ (2 : ℕ) ^ 2 * 41 = 3 * 55 - 1 ∧
        (2 : ℕ) ^ 1 * 61 = 3 * 41 - 1 ∧ (2 : ℕ) ^ 1 * 91 = 3 * 61 - 1 ∧
        (2 : ℕ) ^ 4 * 17 = 3 * 91 - 1 ∧
        (3 : ℕ) * (47 * 17 + 65 * 1) * (3 ^ 7 - 2 ^ 11) ≤
          1 * (3 * (128 - 32)) * 3 ^ 7)) ∧
    -- 2. ALL THREE genuine positive 5x + 1 cycles (ALL 3 TIGHT for [MH2B] + exact telescoping + A_max!)
    (((2 : ℕ) ^ 1 * 3 = 5 * 1 + 1 ∧ (2 : ℕ) ^ 4 * 1 = 5 * 3 + 1 ∧
        (2 : ℕ) ^ 4 < 5 ^ 2 ∧ (5 : ℕ) ^ 2 < 2 ^ (1 + 4) ∧
        (5 - 2 ^ 1) * 5 ^ 2 + 5 * (2 ^ 1 * 5 ^ 1) = 5 * 5 ^ 2 ∧
        (5 : ℕ) ^ 1 * 1 * (3 * 1 - 1) * (2 ^ 5 - 5 ^ 2) ≤ 1 * 2 ^ 2 * (5 ^ 1 - 2 ^ 1) * 5 ^ 2) ∧
     ((2 : ℕ) ^ 1 * 33 = 5 * 13 + 1 ∧ (2 : ℕ) ^ 1 * 83 = 5 * 33 + 1 ∧
        (2 : ℕ) ^ 5 * 13 = 5 * 83 + 1 ∧
        (2 : ℕ) ^ 6 < 5 ^ 3 ∧ (5 : ℕ) ^ 3 < 2 ^ (2 + 5) ∧
        ((5 - 2 ^ 1) * 5 ^ 3 + (5 - 2 ^ 1) * (2 ^ 1 * 5 ^ 2)) + 5 * (2 ^ 2 * 5 ^ 1) = 5 * 5 ^ 3 ∧
        (5 : ℕ) ^ 2 * 1 * (3 * 13 - 1) * (2 ^ 7 - 5 ^ 3) ≤ 1 * 2 ^ 2 * (5 ^ 2 - 2 ^ 2) * 5 ^ 3) ∧
     ((2 : ℕ) ^ 1 * 43 = 5 * 17 + 1 ∧ (2 : ℕ) ^ 3 * 27 = 5 * 43 + 1 ∧
        (2 : ℕ) ^ 3 * 17 = 5 * 27 + 1 ∧
        (2 : ℕ) ^ 6 < 5 ^ 3 ∧ (5 : ℕ) ^ 3 < 2 ^ (1 + 3 + 3) ∧
        (5 - 2 ^ 1) * 5 ^ 3 + 5 * (2 ^ 1 * 5 ^ 2) = 5 * 5 ^ 3 ∧
        (5 : ℕ) ^ 1 * 1 * (3 * 17 - 1) * (2 ^ 7 - 5 ^ 3) ≤ 1 * 2 ^ 2 * (5 ^ 1 - 2 ^ 1) * 5 ^ 3)) ∧
    -- 3. Affine 3x + 5 {23, 37, 29} (LITERAL EQUALITY 270 = 270!) & 3x + 243 {243 = 3^5}
    (((2 : ℕ) ^ 1 * 37 = 3 * 23 + 5 ∧ (2 : ℕ) ^ 2 * 29 = 3 * 37 + 5 ∧
        (2 : ℕ) ^ 2 * 23 = 3 * 29 + 5 ∧
        (3 : ℕ) ^ 1 * 1 * (1 * 23 - 5) * (2 ^ 5 - 3 ^ 3) = 5 * 2 ^ 1 * (3 ^ 1 - 2 ^ 1) * 3 ^ 3) ∧
     ((2 : ℕ) ^ 2 * 243 = 3 * 243 + 243 ∧ (243 : ℕ) = 3 ^ 5)) ∧
    -- 4. Z_(2) {5/7, 11/7} (v = [1, 3], a = 2, d = 3, 2^4 = 16 > 9 TIGHT!)
    ((2 : ℕ) ^ 1 * 11 = 3 * 5 + 7 ∧ (2 : ℕ) ^ 3 * 5 = 3 * 11 + 7 ∧
      (2 : ℕ) ^ 3 < 3 ^ 2 ∧ (3 : ℕ) ^ 2 < 2 ^ (1 + 3)) := by
  decide

end UniversalAllMExactPeakValleyFluxTelescopingAndValleyDepthSpectrum

end
