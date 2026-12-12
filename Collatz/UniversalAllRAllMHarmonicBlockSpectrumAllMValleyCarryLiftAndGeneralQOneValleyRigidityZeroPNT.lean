module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Collatz.UniversalCycleNumeratorConjugacyExtremalSteinerRigidityAndTwoAdicQAdicDecodingZeroPNT
public import Collatz.UniversalGeneralShiftArgmaxArgminCycleSandwichHercherEliahouProximityAndZeroSieveSmallPeriodKillsZeroPNT
public import Collatz.UniversalGeneralShiftWeightConservationLocalValleyCollapseAndDescentSpectrumProximityZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Grand Unified All-`(r, m)` Harmonic Block-Spectrum Conservation Ceilings, Zero-Sieve `r = 3` Triple-Spectrum Exclusions, Universal All-`m` Valley `2`-Adic Carry-Lift & Minimum-Ascent Super-Exponential `2^{A_min}`-Lock, and All-Odd-`q` Generalized `1`-Valley Unimodal Rigidity (`∀ r ≥ 1`, `∀ m ≥ 1`, `∀ k ≥ r`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`, BOTH `q x + c` & `q x - c`, ZERO Baker/PNT/`Real.log`/Sieves)

This module unifies Stage 636's `1`-step flux conservation and all higher-order multi-step & harmonic
conservation ceilings into ONE single universal `(r, m)`-parametric theorem, lifts the `2`-adic valley
carry-lift from `1`-valley cycles to ARBITRARY `m`-valley cycles across ALL odd `q ≥ 3`, and proves
exact general-`q` unimodal `1`-valley coupling:

1. **§1. Grand Unified All-`(r, m)` Harmonic Block-Spectrum Conservation Theorem (`∀ r ≥ 1`, `∀ m ≥ 1`, `∀ k ≥ r`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`, BOTH `q x + c` & `q x - c`)**:
   - Let `S_r(i) := blockSum v k r i = ∑_{t < r} v ((i + t) % k)`, `2 ^ v₀r < q ^ r < 2 ^ (v₀r + 1)`,
     `d₁r := q ^ r - 2 ^ v₀r`, `d₂r := 2 ^ (v₀r + 1) - q ^ r`.
   - Define the rotation-invariant `(r, m)`-harmonic block-shift spectrum:
     `harmBlockSpecPlus v₀r m v k r := ∑_{i < k, v₀r < S_r(i)} (if S_r(i) ≤ v₀r + m then 2^m - 2^{m - (S_r(i) - v₀r)} else 2^m)`.
   - **Universal `q x + c` `(r, m)`-Harmonic Block-Spectrum Ceiling** (proved via a single convex-combination
     miracle `w * (X_u q^k ≤ q^r 2^S) + (2^m - w) * (X_u q^k < X_u 2^S)` cancelling ALL `r - 1` wrap-around
     boundary terms simultaneously!):
     `∃ j < k, 2 ^ m * (d₁r * x j + q ^ (r - 1) * c) * (2 ^ S - q ^ k) ≤ q ^ (r - 1) * c * harmBlockSpecPlus v₀r m v k r * 2 ^ S`
     (STRICT `<` whenever `1 ≤ blockShiftGe v k r (v₀r + m + 1)`!), forcing `1 ≤ harmBlockSpecPlus`!
   - **Universal `q x - c` All-`r` Exact Block-Ascent-Spectrum Ceiling**:
     `∃ j < k, q * (d₂r * x j + minCycNum q r * c) * (q ^ k - 2 ^ S) ≤ c * exactBlockAscSpec v₀r v k r * q ^ k`,
     with exact closed form `(q - 2) * minCycNum q r + 2 ^ r = q ^ r` (so `minCycNum 3 r = 3 ^ r - 2 ^ r`!).

2. **§2. Zero-Sieve `r = 3` Triple-Spectrum `3x + 1` Exclusions (`∀ k ≥ 3`)**:
   Composing Theorem 1 (`q = 3, r = 3, v₀₃ = 4, d₁₃ = 11`) with Stage 631's `7 ≤ x i` lift proves for EVERY
   nontrivial `k`-step `3x + 1` cycle (`3 ≤ k`, `∀ i < k, 1 < x i`):
   - `1 ≤ T_5 + T_{≥6}` (consecutive triple sum `≥ 5` forced!),
   - **`172 * (2 ^ S - 3 ^ k) ≤ 9 * (T_5 + 2 * T_{≥6}) * 2 ^ S`** (`m = 1`),
   - **`688 * (2 ^ S - 3 ^ k) ≤ 9 * (4 * T_5 + 6 * T_6 + 7 * T_7 + 8 * T_{≥8}) * 2 ^ S`** (`m = 3`),
   - Sparse-triple `k`-independent proximity: `T_5 = 1 ∧ T_{≥6} = 0 ⇒ 163 * 2 ^ S ≤ 172 * 3 ^ k` (`2^S / 3^k ≤ 1.0552`)
     and `T_5 ≤ 2 ∧ T_{≥6} = 0 ⇒ 77 * 2 ^ S ≤ 86 * 3 ^ k` (`2^S / 3^k ≤ 1.1169`)!

3. **§3. Universal All-`m` Constant-Ascent `2`-Adic Carry-Lift, Global Minimum Valley-Rigidity, All-`m` Minimum-Ascent Super-Exponential `2^{A_min}`-Lock, & Peak-Height Floor (`∀ m ≥ 1`, `∀ k ≥ 1`)**:
   - **All-Odd-`q` Constant-Ascent Carry-Lift**: On ANY `q x + c` cycle (`q, c` odd) with `A` consecutive
     shifts equal to `v_a ≥ 1` (`2 ^ v_a < q`, `d_a := q - 2 ^ v_a`),
     `2 ^ (v_a * A) * (d_a * x ((r + A) % k) + c) = q ^ A * (d_a * x r + c)` and **`2 ^ (v_a * A + 1) ∣ (d_a * x r + c)`**!
   - **Global Minimum Valley-Rigidity (`3x + c`, `∀ m ≥ 1`)**: Whenever `∀ i < k, c < x i`, the global minimum
     `r_min` is AUTOMATICALLY a local valley (`v r_min = 1 ∧ 2 ≤ v ((r_min + k - 1) % k)`)!
   - **All-`m` Minimum-Ascent Super-Exponential `2^{A_min}`-Lock (`3x + 1`, `∀ m ≥ 1`, ARBITRARY `k, B, d_j`)**:
     If every local valley starts an ascent run of length `≥ A_min`, then
     `∀ i < k, 2 ^ (A_min + 1) - 1 ≤ x i`, **`(2 ^ A_min - 1) * (2 ^ S - 3 ^ k) < m * 2 ^ S`**,
     and at depth `1` (`2 * 3 ^ k < 2 ^ S`): **`2 ^ A_min - 1 < 2 * m`**!
   - **Universal Peak-Height Floor (`3x + 1`, `∀ m ≥ 1`)**: Any single ascent run of length `A` forces
     **`2 * 3 ^ A - 1 ≤ x ((r + A) % k)`**!

4. **§4. Universal All-Odd-`q` Generalized `1`-Valley Unimodal Coupling (`∀ q ≥ 3` Odd, `∀ c ≥ 1`, `cyclicValleyCount q v k = 1`)**:
   Rotating any `1`-valley `q x + c` cycle to its unique valley `r` yields `A ≥ 1` arbitrary ascents (`2 ^ v' < q`,
   total shift `S_A`) followed by `B ≥ 1` arbitrary descents (`q < 2 ^ v'`), exact unimodal ascent flux
   `ascFlux q v' k k + q * (2 ^ S_A * q ^ B) = q * q ^ k`, exact general-`q` cycle-numerator ceiling
   `d₁ * d₂ * cycNum q v' k + 2 ^ v₀ * (2 ^ S_A * q ^ B) ≤ 2 ^ v₀ * q ^ k + d₁ * (2 ^ S - q ^ k)`,
   and coupled valley ceiling `d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) + c * 2 ^ v₀ * (2 ^ S_A * q ^ B) ≤ c * 2 ^ v₀ * q ^ k`!

5. **§5. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`)**:
   Verifies `r = 1, 2, 3` exact block-ascent ceilings on `3x - 1` (`{1}`, `{5, 7}`, `{17..91}`) & `5x - 1 {1}`,
   `r = 3` triple-spectrum ceilings on `3x + 5 {23..29}` & `3x + 13 {319..421}`, AND general-`q` carry-lifts
   (`2^2 ∣ 4`, `2^3 ∣ 40`, `2^2 ∣ 52`) + unimodal `1`-valley couplings (`270 = 270`, `54 ≤ 100`, `194 ≤ 500`,
   `350 ≤ 500`) across `3x + 5 {23, 37, 29}` and ALL THREE genuine positive `5x + 1` cycles!
-/

@[expose] public section

namespace UniversalAllRAllMHarmonicBlockSpectrumAndAllMValleyCarryLift

open UniversalNineFourthsAndAllOddQEntropy
open UniversalNegativeRationalRepulsionAndDualQXTheory
open UniversalCycleNumeratorRigidityAndDecoding
open UniversalGeneralShiftArgmaxArgminCycleSandwich
open UniversalGeneralShiftWeightConservationAndLocalValleyCollapse

/-! ## §0. Public Pure-`ℕ` Multi-Step Block-Sum, `(r, m)`-Harmonic Spectrum, & Minimal `cycNum` Definitions -/

/-- Periodic `r`-step consecutive shift sum `∑_{t < r} v ((i + t) % k)`. -/
def blockSum (v : ℕ → ℕ) (k r i : ℕ) : ℕ :=
  qShiftSum (fun t => v ((i + t) % k)) r

/-- Pure-`ℕ` weighted prefix sum `∑_{i < n} f i`. -/
def sumPrefix53 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumPrefix53 f n + f n

/-- Rotation-invariant `(r, m)`-harmonic block-shift descent spectrum (`∀ r ≥ 1, ∀ m ≥ 1`). -/
def harmBlockSpecPlus (v₀r m : ℕ) (v : ℕ → ℕ) (k r : ℕ) : ℕ :=
  sumPrefix53
    (fun i =>
      let s := blockSum v k r i
      if v₀r < s then
        if s ≤ v₀r + m then 2 ^ m - 2 ^ (m - (s - v₀r)) else 2 ^ m
      else 0) k

/-- Rotation-invariant `r`-step block-sum equality counter `#{i < k : blockSum v k r i = a}`. -/
def blockShiftEq (v : ℕ → ℕ) (k r a : ℕ) : ℕ :=
  countPrefix (fun i => decide (blockSum v k r i = a)) k

/-- Rotation-invariant `r`-step block-sum upper tail counter `#{i < k : a ≤ blockSum v k r i}`. -/
def blockShiftGe (v : ℕ → ℕ) (k r a : ℕ) : ℕ :=
  countPrefix (fun i => decide (a ≤ blockSum v k r i)) k

/-- Rotation-invariant `r`-step exact block-ascent spectrum for `q x - c`. -/
def exactBlockAscSpec (v₀r : ℕ) (v : ℕ → ℕ) (k r : ℕ) : ℕ :=
  sumPrefix53
    (fun i =>
      let s := blockSum v k r i
      if s ≤ v₀r then 2 ^ (v₀r + 1) - 2 ^ s else 0) k

/-- Minimal `r`-step cycle numerator `cycNum q (fun _ => 1) r = ∑_{u < r} 2^u q^{r - 1 - u}`. -/
def minCycNum (q r : ℕ) : ℕ :=
  cycNum q (fun _ => 1) r

/-! ## §0b. Private Pure-`ℕ` Helpers: Prefix Sums, Periodic Rotations, & All-`r` Conservation -/

private theorem sumPrefix53_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ i < n, f i = g i) → sumPrefix53 f n = sumPrefix53 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [sumPrefix53]
    rw [ih (fun i hi => hfg i (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem sumPrefix53_add (f : ℕ → ℕ) (a : ℕ) :
    ∀ b, sumPrefix53 f (a + b) = sumPrefix53 f a + sumPrefix53 (fun j => f (a + j)) b := by
  intro b
  induction b with
  | zero => simp [sumPrefix53]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [sumPrefix53, ih]; omega

private theorem sumPrefix53_mul_left (c : ℕ) (f : ℕ → ℕ) :
    ∀ n, c * sumPrefix53 f n = sumPrefix53 (fun i => c * f i) n := by
  intro n
  induction n with
  | zero => simp [sumPrefix53]
  | succ n ih => simp only [sumPrefix53, Nat.mul_add, ih]

private theorem sumPrefix53_mul_right (c : ℕ) (f : ℕ → ℕ) :
    ∀ n, sumPrefix53 f n * c = sumPrefix53 (fun i => f i * c) n := by
  intro n
  induction n with
  | zero => simp [sumPrefix53]
  | succ n ih => simp only [sumPrefix53, Nat.add_mul, ih]

private theorem sumPrefix53_le {f g : ℕ → ℕ} :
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

private theorem sumPrefix53_add_fun (f g : ℕ → ℕ) :
    ∀ n, sumPrefix53 (fun i => f i + g i) n = sumPrefix53 f n + sumPrefix53 g n := by
  intro n
  induction n with
  | zero => simp [sumPrefix53]
  | succ n ih => simp only [sumPrefix53, ih]; omega

private theorem sumPrefix53_lt_of_exists {f g : ℕ → ℕ} :
    ∀ n, (∀ i < n, f i ≤ g i) → (∃ i < n, f i < g i) → sumPrefix53 f n < sumPrefix53 g n := by
  intro n
  induction n with
  | zero => intro _ ⟨i, hi, _⟩; omega
  | succ n ih =>
    intro hle ⟨i, hi, hlt⟩
    simp only [sumPrefix53]
    by_cases hin : i = n
    · rw [hin] at hlt
      have h1 := sumPrefix53_le n (fun j hj => hle j (by omega))
      omega
    · have h1 := ih (fun j hj => hle j (by omega)) ⟨i, by omega, hlt⟩
      have h2 := hle n (Nat.lt_succ_self n)
      omega

private theorem countPrefix_eq_sumPrefix53 (f : ℕ → Bool) :
    ∀ n, countPrefix f n = sumPrefix53 (fun i => if f i then 1 else 0) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [countPrefix, sumPrefix53, ih]

private theorem sumPrefix53_rot_mod (F : ℕ → ℕ) {k rot : ℕ} (hrot : rot < k) :
    sumPrefix53 (fun i => F ((rot + i) % k)) k = sumPrefix53 F k := by
  have hsplit1 : sumPrefix53 (fun i => F ((rot + i) % k)) k =
      sumPrefix53 (fun i => F ((rot + i) % k)) (k - rot) +
      sumPrefix53 (fun j => F ((rot + (k - rot + j)) % k)) rot := by
    have h := sumPrefix53_add (fun i => F ((rot + i) % k)) (k - rot) rot
    rwa [show k - rot + rot = k by omega] at h
  have hsplit2 : sumPrefix53 F k =
      sumPrefix53 F rot + sumPrefix53 (fun j => F (rot + j)) (k - rot) := by
    have h := sumPrefix53_add F rot (k - rot)
    rwa [show rot + (k - rot) = k by omega] at h
  have hpart1 : sumPrefix53 (fun i => F ((rot + i) % k)) (k - rot) =
      sumPrefix53 (fun j => F (rot + j)) (k - rot) := by
    apply sumPrefix53_congr
    intro i hi; rw [Nat.mod_eq_of_lt (by omega)]
  have hpart2 : sumPrefix53 (fun j => F ((rot + (k - rot + j)) % k)) rot = sumPrefix53 F rot := by
    apply sumPrefix53_congr
    intro j hj
    rw [show rot + (k - rot + j) = j + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem blockSum_rot {v : ℕ → ℕ} {k r rot i : ℕ} :
    blockSum (rotSeq v k rot) k r i = blockSum v k r ((rot + i) % k) := by
  unfold blockSum
  suffices h : ∀ n, qShiftSum (fun t => rotSeq v k rot ((i + t) % k)) n =
      qShiftSum (fun t => v (((rot + i) % k + t) % k)) n by exact h r
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qShiftSum]
    rw [ih]
    simp only [rotSeq]
    have hmod : (rot + (i + n) % k) % k = ((rot + i) % k + n) % k := by
      rw [Nat.add_mod rot ((i + n) % k) k, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((rot + i) % k) n k, Nat.mod_mod, ← Nat.add_mod,
        show rot + (i + n) = rot + i + n by omega]
    rw [hmod]

private theorem stepW_recurrence_53 {q k i : ℕ} {v : ℕ → ℕ} (hi : i < k) :
    2 ^ v i * stepW q v k i = q * stepW q v k (i + 1) := by
  unfold stepW
  have hexp : k - i = (k - (i + 1)) + 1 := by omega
  rw [hexp, pow_succ, show qShiftSum v (i + 1) = qShiftSum v i + v i by rfl, pow_add]
  ring

private theorem sum_stepW_eq_cycNum_53 {q k : ℕ} {v : ℕ → ℕ} :
    ∀ n, n ≤ k → sumPrefix53 (stepW q v k) n = q ^ (k - n + 1) * cycNum q v n := by
  intro n
  induction n with
  | zero => intro _; simp [sumPrefix53, cycNum]
  | succ n ih =>
    intro hnk
    have hprev := ih (by omega)
    have hexp1 : k - (n + 1) + 1 + 1 = k - n + 1 := by omega
    have hexp2 : k - (n + 1) + 1 = k - n := by omega
    simp only [sumPrefix53, cycNum, stepW, Nat.mul_add]
    rw [hprev, ← mul_assoc, ← pow_succ, hexp1, hexp2, mul_comm (q ^ (k - n)) (2 ^ qShiftSum v n)]

private theorem blockSum_succ_left_53 {v : ℕ → ℕ} {k : ℕ} :
    ∀ r i, blockSum v k (r + 1) i = v (i % k) + blockSum v k r ((i + 1) % k) := by
  intro r
  induction r with
  | zero => intro i; simp [blockSum, qShiftSum]
  | succ r ih =>
    intro i
    have h1 := ih i
    unfold blockSum at h1 ⊢
    simp only [qShiftSum] at h1 ⊢
    have hmod : ((i + 1) % k + r) % k = (i + (r + 1)) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + 1 + r = i + (r + 1) by omega]
    rw [hmod]; omega

private theorem shiftedWeightSum_closed_53 {q k : ℕ} {v : ℕ → ℕ} (hk : 1 ≤ k) :
    ∀ r,
      let vper : ℕ → ℕ := fun t => v (t % k)
      sumPrefix53 (fun i => 2 ^ blockSum v k r i * stepW q v k i) k +
        q * cycNum q vper r * q ^ k =
      q ^ r * (q * cycNum q v k) + q * cycNum q vper r * 2 ^ qShiftSum v k := by
  intro r
  induction r with
  | zero =>
    dsimp only
    have h0 : sumPrefix53 (fun i => 2 ^ blockSum v k 0 i * stepW q v k i) k = q * cycNum q v k := by
      have hcongr : sumPrefix53 (fun i => 2 ^ blockSum v k 0 i * stepW q v k i) k =
          sumPrefix53 (stepW q v k) k := by
        apply sumPrefix53_congr; intro i _; simp [blockSum, qShiftSum]
      rw [hcongr]
      have h := sum_stepW_eq_cycNum_53 (q := q) (v := v) (k := k) k le_rfl
      simpa [Nat.sub_self, pow_one] using h
    rw [h0]; simp [cycNum]
  | succ r ih =>
    dsimp only at ih ⊢
    let vper : ℕ → ℕ := fun t => v (t % k)
    have h1 :
        sumPrefix53 (fun i => 2 ^ blockSum v k (r + 1) i * stepW q v k i) k =
        sumPrefix53 (fun i => 2 ^ blockSum v k (r + 1) i * stepW q v k i) (k - 1) +
        2 ^ blockSum v k (r + 1) (k - 1) * stepW q v k (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => arg 2; rw [hk1]
      simp only [sumPrefix53]
    have h2 :
        sumPrefix53 (fun i => 2 ^ blockSum v k r i * stepW q v k i) k =
        2 ^ blockSum v k r 0 * stepW q v k 0 +
        sumPrefix53 (fun j => 2 ^ blockSum v k r (1 + j) * stepW q v k (1 + j)) (k - 1) := by
      have h := sumPrefix53_add (fun i => 2 ^ blockSum v k r i * stepW q v k i) 1 (k - 1)
      rw [show 1 + (k - 1) = k by omega] at h
      simpa [sumPrefix53] using h
    have hmid :
        sumPrefix53 (fun i => 2 ^ blockSum v k (r + 1) i * stepW q v k i) (k - 1) =
        q * sumPrefix53 (fun j => 2 ^ blockSum v k r (1 + j) * stepW q v k (1 + j)) (k - 1) := by
      rw [sumPrefix53_mul_left]
      apply sumPrefix53_congr
      intro i hi
      rw [blockSum_succ_left_53 r i, Nat.mod_eq_of_lt (by omega),
        show (i + 1) % k = 1 + i by rw [Nat.mod_eq_of_lt (by omega)]; omega, pow_add]
      have hstep := stepW_recurrence_53 (q := q) (v := v) (k := k) (i := i) (by omega)
      rw [show i + 1 = 1 + i by omega] at hstep
      calc 2 ^ v i * 2 ^ blockSum v k r (1 + i) * stepW q v k i
          = 2 ^ blockSum v k r (1 + i) * (2 ^ v i * stepW q v k i) := by ring
        _ = 2 ^ blockSum v k r (1 + i) * (q * stepW q v k (1 + i)) := by rw [hstep]
        _ = q * (2 ^ blockSum v k r (1 + i) * stepW q v k (1 + i)) := by ring
    have hblk0 : blockSum v k r 0 = qShiftSum vper r := by unfold blockSum vper; simp
    have hlast :
        2 ^ blockSum v k (r + 1) (k - 1) * stepW q v k (k - 1) =
        q * 2 ^ qShiftSum vper r * 2 ^ qShiftSum v k := by
      rw [blockSum_succ_left_53 r (k - 1), Nat.mod_eq_of_lt (by omega),
        show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self],
        hblk0, pow_add]
      have hstep := stepW_recurrence_53 (q := q) (v := v) (k := k) (i := k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at hstep
      have hWk : stepW q v k k = 2 ^ qShiftSum v k := by simp [stepW]
      rw [hWk] at hstep
      calc 2 ^ v (k - 1) * 2 ^ qShiftSum vper r * stepW q v k (k - 1)
          = 2 ^ qShiftSum vper r * (2 ^ v (k - 1) * stepW q v k (k - 1)) := by ring
        _ = 2 ^ qShiftSum vper r * (q * 2 ^ qShiftSum v k) := by rw [hstep]
        _ = q * 2 ^ qShiftSum vper r * 2 ^ qShiftSum v k := by ring
    have hW0 : stepW q v k 0 = q ^ k := by simp [stepW, qShiftSum]
    have hrec :
        sumPrefix53 (fun i => 2 ^ blockSum v k (r + 1) i * stepW q v k i) k +
          q * 2 ^ qShiftSum vper r * q ^ k =
        q * sumPrefix53 (fun i => 2 ^ blockSum v k r i * stepW q v k i) k +
          q * 2 ^ qShiftSum vper r * 2 ^ qShiftSum v k := by
      rw [h1, h2, hmid, hlast, hblk0, hW0]; ring
    have hih_q := congrArg (fun x => q * x) ih
    simp only [cycNum]
    have hpow : q ^ (r + 1) = q * q ^ r := by rw [pow_succ]; ring
    rw [hpow]
    dsimp only [vper] at hrec
    linarith

private theorem r_step_shifted_plus_identity {q v₀r k r : ℕ} {v : ℕ → ℕ}
    (hk : 1 ≤ k) (hrk : r ≤ k) (hlo : 2 ^ v₀r < q ^ r) :
    let d₁r := q ^ r - 2 ^ v₀r
    let S := qShiftSum v k
    d₁r * (q * cycNum q v k) + q * cycNum q v r * 2 ^ S +
      sumPrefix53 (fun i => if blockSum v k r i < v₀r then
        (2 ^ v₀r - 2 ^ blockSum v k r i) * stepW q v k i else 0) k =
    sumPrefix53 (fun i => if v₀r < blockSum v k r i then
      (2 ^ blockSum v k r i - 2 ^ v₀r) * stepW q v k i else 0) k +
      q * cycNum q v r * q ^ k := by
  intro d₁r S
  have hclosed := shiftedWeightSum_closed_53 (q := q) (v := v) hk r
  dsimp only at hclosed
  have hcyc_eq : cycNum q (fun t => v (t % k)) r = cycNum q v r := by
    have hqS : ∀ n, n ≤ k → qShiftSum (fun t => v (t % k)) n = qShiftSum v n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hnk; simp only [qShiftSum, ih (by omega), Nat.mod_eq_of_lt (by omega : n < k)]
    have hcn : ∀ n, n ≤ k → cycNum q (fun t => v (t % k)) n = cycNum q v n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih => intro hnk; simp only [cycNum, ih (by omega), hqS n (by omega)]
    exact hcn r hrk
  rw [hcyc_eq] at hclosed
  have hWsum : sumPrefix53 (stepW q v k) k = q * cycNum q v k := by
    have h := sum_stepW_eq_cycNum_53 (q := q) (v := v) (k := k) k le_rfl
    simpa [Nat.sub_self, pow_one] using h
  have hpoint : ∀ n,
      d₁r * sumPrefix53 (stepW q v k) n +
      sumPrefix53 (fun i => 2 ^ blockSum v k r i * stepW q v k i) n +
      sumPrefix53 (fun i => if blockSum v k r i < v₀r then
        (2 ^ v₀r - 2 ^ blockSum v k r i) * stepW q v k i else 0) n =
      q ^ r * sumPrefix53 (stepW q v k) n +
      sumPrefix53 (fun i => if v₀r < blockSum v k r i then
        (2 ^ blockSum v k r i - 2 ^ v₀r) * stepW q v k i else 0) n := by
    intro n
    induction n with
    | zero => simp [sumPrefix53]
    | succ n ih =>
      simp only [sumPrefix53, Nat.mul_add]
      set s := blockSum v k r n
      have hqsplit : d₁r * stepW q v k n + 2 ^ v₀r * stepW q v k n = q ^ r * stepW q v k n := by
        dsimp only [d₁r]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlo)]
      by_cases hgt : v₀r < s
      · have hnot : ¬ (s < v₀r) := by omega
        simp only [hgt, hnot, ↓reduceIte, Nat.add_zero]
        have hpow : 2 ^ v₀r ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
        have hsub : (2 ^ s - 2 ^ v₀r) * stepW q v k n + 2 ^ v₀r * stepW q v k n =
            2 ^ s * stepW q v k n := by rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
        omega
      · by_cases hlt : s < v₀r
        · simp only [hlt, hgt, ↓reduceIte, Nat.add_zero]
          have hpow : 2 ^ s ≤ 2 ^ v₀r := Nat.pow_le_pow_right (by decide) (le_of_lt hlt)
          have hsub : (2 ^ v₀r - 2 ^ s) * stepW q v k n + 2 ^ s * stepW q v k n =
              2 ^ v₀r * stepW q v k n := by rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
          omega
        · have heq : s = v₀r := by omega
          simp only [hlt, hgt, ↓reduceIte, Nat.add_zero]
          rw [heq]; omega
  have hp := hpoint k
  rw [hWsum] at hp
  dsimp only [S]
  omega

private theorem r_step_shifted_minus_identity {q v₀r k r : ℕ} {v : ℕ → ℕ}
    (hk : 1 ≤ k) (hrk : r ≤ k) (hhi : q ^ r < 2 ^ (v₀r + 1)) :
    let d₂r := 2 ^ (v₀r + 1) - q ^ r
    let S := qShiftSum v k
    d₂r * (q * cycNum q v k) + q * cycNum q v r * q ^ k +
      sumPrefix53 (fun i => if v₀r + 1 < blockSum v k r i then
        (2 ^ blockSum v k r i - 2 ^ (v₀r + 1)) * stepW q v k i else 0) k =
    sumPrefix53 (fun i => if blockSum v k r i ≤ v₀r then
      (2 ^ (v₀r + 1) - 2 ^ blockSum v k r i) * stepW q v k i else 0) k +
      q * cycNum q v r * 2 ^ S := by
  intro d₂r S
  have hclosed := shiftedWeightSum_closed_53 (q := q) (v := v) hk r
  dsimp only at hclosed
  have hcyc_eq : cycNum q (fun t => v (t % k)) r = cycNum q v r := by
    have hqS : ∀ n, n ≤ k → qShiftSum (fun t => v (t % k)) n = qShiftSum v n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hnk; simp only [qShiftSum, ih (by omega), Nat.mod_eq_of_lt (by omega : n < k)]
    have hcn : ∀ n, n ≤ k → cycNum q (fun t => v (t % k)) n = cycNum q v n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih => intro hnk; simp only [cycNum, ih (by omega), hqS n (by omega)]
    exact hcn r hrk
  rw [hcyc_eq] at hclosed
  have hWsum : sumPrefix53 (stepW q v k) k = q * cycNum q v k := by
    have h := sum_stepW_eq_cycNum_53 (q := q) (v := v) (k := k) k le_rfl
    simpa [Nat.sub_self, pow_one] using h
  have hpoint : ∀ n,
      d₂r * sumPrefix53 (stepW q v k) n + q ^ r * sumPrefix53 (stepW q v k) n +
      sumPrefix53 (fun i => if v₀r + 1 < blockSum v k r i then
        (2 ^ blockSum v k r i - 2 ^ (v₀r + 1)) * stepW q v k i else 0) n =
      sumPrefix53 (fun i => 2 ^ blockSum v k r i * stepW q v k i) n +
      sumPrefix53 (fun i => if blockSum v k r i ≤ v₀r then
        (2 ^ (v₀r + 1) - 2 ^ blockSum v k r i) * stepW q v k i else 0) n := by
    intro n
    induction n with
    | zero => simp [sumPrefix53]
    | succ n ih =>
      simp only [sumPrefix53, Nat.mul_add]
      set s := blockSum v k r n
      have hqsplit : d₂r * stepW q v k n + q ^ r * stepW q v k n =
          2 ^ (v₀r + 1) * stepW q v k n := by
        dsimp only [d₂r]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hhi)]
      by_cases hle : s ≤ v₀r
      · have hnot : ¬ (v₀r + 1 < s) := by omega
        simp only [hle, hnot, ↓reduceIte, Nat.add_zero]
        have hpow : 2 ^ s ≤ 2 ^ (v₀r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hsub : 2 ^ s * stepW q v k n + (2 ^ (v₀r + 1) - 2 ^ s) * stepW q v k n =
            2 ^ (v₀r + 1) * stepW q v k n := by rw [← Nat.add_mul, Nat.add_sub_of_le hpow]
        omega
      · by_cases hgt : v₀r + 1 < s
        · simp only [hgt, hle, ↓reduceIte, Nat.add_zero]
          have hpow : 2 ^ (v₀r + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
          have hsub : 2 ^ (v₀r + 1) * stepW q v k n + (2 ^ s - 2 ^ (v₀r + 1)) * stepW q v k n =
              2 ^ s * stepW q v k n := by rw [← Nat.add_mul, Nat.add_sub_of_le hpow]
          omega
        · have heq : s = v₀r + 1 := by omega
          simp only [hgt, hle, ↓reduceIte, Nat.add_zero]
          rw [heq]; omega
  have hp := hpoint k
  rw [hWsum] at hp
  dsimp only [S]
  omega

/-! ### §0c. Compact `argmax` Rotation & Wrap-Around Decomposition Helpers -/

private theorem qShiftSum_rot_before_53 {v : ℕ → ℕ} {k rot : ℕ} (hrot : rot < k) :
    ∀ n, n ≤ k - rot → qShiftSum (rotSeq v k rot) n + qShiftSum v rot = qShiftSum v (rot + n) := by
  intro n
  induction n with
  | zero => intro _; simp [qShiftSum]
  | succ n ih =>
    intro hle
    have h1 := ih (by omega)
    have hmod : (rot + n) % k = rot + n := Nat.mod_eq_of_lt (by omega)
    rw [show rot + (n + 1) = (rot + n) + 1 by omega]
    simp only [qShiftSum, rotSeq, hmod]; omega

private theorem qShiftSum_rot_after_53 {v : ℕ → ℕ} {k rot : ℕ} (hrot : rot < k) :
    ∀ t, t ≤ rot →
      qShiftSum (rotSeq v k rot) (k - rot + t) + qShiftSum v rot = qShiftSum v k + qShiftSum v t := by
  intro t
  induction t with
  | zero =>
    intro _
    have h := qShiftSum_rot_before_53 (v := v) hrot (k - rot) le_rfl
    rw [show rot + (k - rot) = k by omega] at h
    simpa [qShiftSum] using h
  | succ t ih =>
    intro hle
    have h1 := ih (by omega)
    have hmod : (rot + (k - rot + t)) % k = t := by
      rw [show rot + (k - rot + t) = t + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [show k - rot + (t + 1) = (k - rot + t) + 1 by omega]
    simp only [qShiftSum, rotSeq, hmod]; omega

private theorem qShiftSum_rot_full_53 {v : ℕ → ℕ} {k rot : ℕ} (hrot : rot < k) :
    qShiftSum (rotSeq v k rot) k = qShiftSum v k := by
  have h := qShiftSum_rot_after_53 (v := v) hrot rot le_rfl
  rw [show k - rot + rot = k by omega] at h
  omega

private theorem exists_argmax_lt_53 (W : ℕ → ℕ) :
    ∀ k, 1 ≤ k → ∃ j < k, ∀ i < k, W i ≤ W j := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, by decide, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0; exact le_rfl
    · obtain ⟨j, hj, hmax⟩ := ih (by omega)
      by_cases hle : W k ≤ W j
      · refine ⟨j, by omega, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; exact hle
        · exact hmax i (by omega)
      · refine ⟨k, Nat.lt_succ_self k, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; exact le_rfl
        · have := hmax i (by omega); omega

private theorem exists_argmin_lt_53 (W : ℕ → ℕ) :
    ∀ k, 1 ≤ k → ∃ j < k, ∀ i < k, W j ≤ W i := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, by decide, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0; exact le_rfl
    · obtain ⟨j, hj, hmin⟩ := ih (by omega)
      by_cases hle : W j ≤ W k
      · refine ⟨j, by omega, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; exact hle
        · exact hmin i (by omega)
      · refine ⟨k, Nat.lt_succ_self k, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; exact le_rfl
        · have := hmin i (by omega); omega

private theorem rot_stepW_mul_53 {q k rot i : ℕ} {v : ℕ → ℕ} (hrot : rot < k) (hi : i < k) :
    (i < k - rot → stepW q (rotSeq v k rot) k i * stepW q v k rot = stepW q v k (rot + i) * q ^ k) ∧
    (k - rot ≤ i →
      stepW q (rotSeq v k rot) k i * stepW q v k rot = stepW q v k (i - (k - rot)) * 2 ^ qShiftSum v k) := by
  constructor
  · intro hir
    have hs := qShiftSum_rot_before_53 (v := v) hrot i (le_of_lt hir)
    unfold stepW
    have hqe : (k - i) + (k - rot) = (k - (rot + i)) + k := by omega
    calc (2 ^ qShiftSum (rotSeq v k rot) i * q ^ (k - i)) *
          (2 ^ qShiftSum v rot * q ^ (k - rot))
        = (2 ^ qShiftSum (rotSeq v k rot) i * 2 ^ qShiftSum v rot) *
          (q ^ (k - i) * q ^ (k - rot)) := by ring
      _ = 2 ^ qShiftSum v (rot + i) * (q ^ (k - (rot + i)) * q ^ k) := by
          rw [← pow_add, ← pow_add, hs, hqe, pow_add q]
      _ = 2 ^ qShiftSum v (rot + i) * q ^ (k - (rot + i)) * q ^ k := by ring
  · intro hir
    set t := i - (k - rot)
    have hit : i = k - rot + t := by omega
    have htr : t < rot := by omega
    have hs := qShiftSum_rot_after_53 (v := v) hrot t (le_of_lt htr)
    rw [← hit] at hs
    unfold stepW
    have hqe : (k - i) + (k - rot) = k - t := by omega
    calc (2 ^ qShiftSum (rotSeq v k rot) i * q ^ (k - i)) *
          (2 ^ qShiftSum v rot * q ^ (k - rot))
        = (2 ^ qShiftSum (rotSeq v k rot) i * 2 ^ qShiftSum v rot) *
          (q ^ (k - i) * q ^ (k - rot)) := by ring
      _ = (2 ^ qShiftSum v k * 2 ^ qShiftSum v t) * q ^ (k - t) := by
          rw [← pow_add, ← pow_add, hs, hqe, pow_add 2]
      _ = 2 ^ qShiftSum v t * q ^ (k - t) * 2 ^ qShiftSum v k := by ring

private theorem exists_argmax_rot_plus_53 {q k : ℕ} {v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hltD : q ^ k < 2 ^ qShiftSum v k) :
    ∃ j < k, ∀ i ≤ k, stepW q (rotSeq v k j) k i ≤ 2 ^ qShiftSum v k := by
  obtain ⟨j, hj, hmax⟩ := exists_argmax_lt_53 (stepW q v k) k hk
  set v' := rotSeq v k j
  have hS' : qShiftSum v' k = qShiftSum v k := qShiftSum_rot_full_53 hj
  have hWpos : 0 < stepW q v k j :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  refine ⟨j, hj, fun i hik => ?_⟩
  by_cases hik_eq : i = k
  · subst hik_eq; dsimp only [v'] at hS'; simp only [stepW, Nat.sub_self, pow_zero, mul_one, hS', le_rfl]
  · have hi : i < k := by omega
    obtain ⟨h1, h2⟩ := rot_stepW_mul_53 (q := q) (v := v) hj hi
    by_cases hir : i < k - j
    · have hle := Nat.mul_le_mul (hmax (j + i) (by omega)) (le_of_lt hltD)
      have hle' : stepW q v' k i * stepW q v k j ≤ 2 ^ qShiftSum v k * stepW q v k j := by
        rw [h1 hir, mul_comm (2 ^ qShiftSum v k)]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos
    · have hle := Nat.mul_le_mul_right (2 ^ qShiftSum v k) (hmax (i - (k - j)) (by omega))
      have hle' : stepW q v' k i * stepW q v k j ≤ 2 ^ qShiftSum v k * stepW q v k j := by
        rw [h2 (by omega), mul_comm (2 ^ qShiftSum v k)]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos

private theorem exists_argmax_rot_minus_53 {q k : ℕ} {v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hltD : 2 ^ qShiftSum v k < q ^ k) :
    ∃ j < k, ∀ i ≤ k, stepW q (rotSeq v k j) k i ≤ q ^ k := by
  obtain ⟨j, hj, hmax⟩ := exists_argmax_lt_53 (stepW q v k) k hk
  set v' := rotSeq v k j
  have hS' : qShiftSum v' k = qShiftSum v k := qShiftSum_rot_full_53 hj
  have hWpos : 0 < stepW q v k j :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  refine ⟨j, hj, fun i hik => ?_⟩
  by_cases hik_eq : i = k
  · subst hik_eq; dsimp only [v'] at hS'
    simp only [stepW, Nat.sub_self, pow_zero, mul_one, hS']; exact le_of_lt hltD
  · have hi : i < k := by omega
    obtain ⟨h1, h2⟩ := rot_stepW_mul_53 (q := q) (v := v) hj hi
    by_cases hir : i < k - j
    · have hle := Nat.mul_le_mul_right (q ^ k) (hmax (j + i) (by omega))
      have hle' : stepW q v' k i * stepW q v k j ≤ q ^ k * stepW q v k j := by
        rw [h1 hir, mul_comm (q ^ k)]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos
    · have hle := Nat.mul_le_mul (hmax (i - (k - j)) (by omega)) (le_of_lt hltD)
      have hle' : stepW q v' k i * stepW q v k j ≤ q ^ k * stepW q v k j := by
        rw [h2 (by omega), mul_comm (q ^ k)]; exact hle
      exact Nat.le_of_mul_le_mul_right hle' hWpos

/-- Exact non-wrapping `r`-step weight relation (`i + r ≤ k`). -/
private theorem blockSum_stepW_nonwrap {q k : ℕ} {v : ℕ → ℕ} :
    ∀ r i, i + r ≤ k → 2 ^ blockSum v k r i * stepW q v k i = q ^ r * stepW q v k (i + r) := by
  intro r
  induction r with
  | zero => intro i _; simp [blockSum, qShiftSum]
  | succ r ih =>
    intro i hir
    have hrec := stepW_recurrence_53 (q := q) (v := v) (k := k) (i := i) (by omega)
    have h1 := ih (i + 1) (by omega)
    have hblk : blockSum v k r ((i + 1) % k) = blockSum v k r (i + 1) := by
      cases r with
      | zero => rfl
      | succ r' => rw [Nat.mod_eq_of_lt (by omega)]
    rw [blockSum_succ_left_53 r i, Nat.mod_eq_of_lt (by omega), hblk, pow_add]
    calc 2 ^ v i * 2 ^ blockSum v k r (i + 1) * stepW q v k i
        = 2 ^ blockSum v k r (i + 1) * (2 ^ v i * stepW q v k i) := by ring
      _ = 2 ^ blockSum v k r (i + 1) * (q * stepW q v k (i + 1)) := by rw [hrec]
      _ = q * (2 ^ blockSum v k r (i + 1) * stepW q v k (i + 1)) := by ring
      _ = q * (q ^ r * stepW q v k (i + 1 + r)) := by rw [h1]
      _ = q ^ (r + 1) * stepW q v k (i + (r + 1)) := by
          rw [show i + 1 + r = i + (r + 1) by omega, pow_succ]; ring

/-- Exact wrapping `r`-step weight relation at index `i = k - r + u` (`1 ≤ u < r ≤ k`). -/
private theorem blockSum_stepW_wrap {q k r u : ℕ} {v : ℕ → ℕ}
    (hrk : r ≤ k) (_hu1 : 1 ≤ u) (hur : u < r) :
    2 ^ blockSum v k r (k - r + u) * stepW q v k (k - r + u) =
      q ^ (r - u) * 2 ^ qShiftSum v u * 2 ^ qShiftSum v k := by
  -- Split blockSum at (r - u) + u: first (r - u) steps reach k, remaining u steps start at 0
  have hsum_add : ∀ a b j,
      blockSum v k (a + b) j = blockSum v k a j + blockSum v k b ((j + a) % k) := by
    intro a b
    induction b with
    | zero => intro j; simp [blockSum, qShiftSum]
    | succ b ih =>
      intro j
      have hprev := ih j
      unfold blockSum at hprev ⊢
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      simp only [qShiftSum]
      have hmod : ((j + a) % k + b) % k = (j + (a + b)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + a + b = j + (a + b) by omega]
      rw [hmod]; omega
  have hsplit := hsum_add (r - u) u (k - r + u)
  rw [show (r - u) + u = r by omega,
    show (k - r + u + (r - u)) % k = 0 by rw [show k - r + u + (r - u) = k by omega, Nat.mod_self]] at hsplit
  have hblk0 : blockSum v k u 0 = qShiftSum v u := by
    unfold blockSum
    suffices h : ∀ n, n ≤ k → qShiftSum (fun t => v ((0 + t) % k)) n = qShiftSum v n by
      exact h u (by omega)
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hnk
      simp only [qShiftSum]
      rw [ih (by omega), Nat.zero_add, Nat.mod_eq_of_lt (by omega : n < k)]
  have hnw := blockSum_stepW_nonwrap (q := q) (k := k) (v := v) (r - u) (k - r + u) (by omega)
  rw [show k - r + u + (r - u) = k by omega] at hnw
  have hWk : stepW q v k k = 2 ^ qShiftSum v k := by simp [stepW]
  rw [hWk] at hnw
  rw [hsplit, hblk0, pow_add]
  calc 2 ^ blockSum v k (r - u) (k - r + u) * 2 ^ qShiftSum v u * stepW q v k (k - r + u)
      = 2 ^ qShiftSum v u * (2 ^ blockSum v k (r - u) (k - r + u) * stepW q v k (k - r + u)) := by ring
    _ = 2 ^ qShiftSum v u * (q ^ (r - u) * 2 ^ qShiftSum v k) := by rw [hnw]
    _ = q ^ (r - u) * 2 ^ qShiftSum v u * 2 ^ qShiftSum v k := by ring

/-- Exact forward decomposition `q * cycNum q v r = q^r + ∑_{t < r - 1} q^{r - (t + 1)} 2^{s_{t+1}}`. -/
private theorem q_mul_cycNum_tail_split {q r : ℕ} {v : ℕ → ℕ} (hr : 1 ≤ r) :
    q * cycNum q v r =
      q ^ r + sumPrefix53 (fun t => q ^ (r - (t + 1)) * 2 ^ qShiftSum v (t + 1)) (r - 1) := by
  have hsum : sumPrefix53 (stepW q v r) r = q * cycNum q v r := by
    have h := sum_stepW_eq_cycNum_53 (q := q) (v := v) (k := r) r le_rfl
    simpa [Nat.sub_self, pow_one] using h
  rw [← hsum]
  have h1 := sumPrefix53_add (stepW q v r) 1 (r - 1)
  rw [show 1 + (r - 1) = r by omega] at h1
  rw [h1]
  have hhead : sumPrefix53 (stepW q v r) 1 = q ^ r := by simp [sumPrefix53, stepW, qShiftSum]
  have htail :
      sumPrefix53 (fun j => stepW q v r (1 + j)) (r - 1) =
      sumPrefix53 (fun t => q ^ (r - (t + 1)) * 2 ^ qShiftSum v (t + 1)) (r - 1) := by
    apply sumPrefix53_congr
    intro t _
    unfold stepW
    rw [show 1 + t = t + 1 by omega, mul_comm]
  rw [hhead, htail]

/-- The 2-line convex-combination miracle for ANY weight `w ≤ 2^m`. -/
private theorem convex_wrap_miracle {q r m u k S w : ℕ} {v' : ℕ → ℕ}
    (hu : u < r) (hrk : r ≤ k) (hltD : q ^ k < 2 ^ S)
    (hWu : stepW q v' k u ≤ 2 ^ S) (hw : w ≤ 2 ^ m) :
    let Xu := q ^ (r - u) * 2 ^ qShiftSum v' u
    w * (Xu * 2 ^ S) ≤ q ^ r * w * 2 ^ S + 2 ^ m * Xu * (2 ^ S - q ^ k) := by
  intro Xu
  have hXu_qk : Xu * q ^ k ≤ q ^ r * 2 ^ S := by
    have heq : Xu * q ^ k = q ^ r * stepW q v' k u := by
      unfold Xu stepW
      have hexp : (r - u) + k = r + (k - u) := by omega
      calc q ^ (r - u) * 2 ^ qShiftSum v' u * q ^ k
          = 2 ^ qShiftSum v' u * (q ^ (r - u) * q ^ k) := by ring
        _ = 2 ^ qShiftSum v' u * (q ^ r * q ^ (k - u)) := by
            rw [← pow_add, ← pow_add, hexp]
        _ = q ^ r * (2 ^ qShiftSum v' u * q ^ (k - u)) := by ring
    rw [heq]; exact Nat.mul_le_mul_left _ hWu
  have h1 : w * (Xu * q ^ k) ≤ w * (q ^ r * 2 ^ S) := Nat.mul_le_mul_left w hXu_qk
  have h2 : (2 ^ m - w) * (Xu * q ^ k) ≤ (2 ^ m - w) * (Xu * 2 ^ S) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left Xu (le_of_lt hltD))
  have hL : w * (Xu * q ^ k) + (2 ^ m - w) * (Xu * q ^ k) = 2 ^ m * (Xu * q ^ k) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hw]
  have hR1 : w * (Xu * 2 ^ S) + (2 ^ m - w) * (Xu * 2 ^ S) = 2 ^ m * (Xu * 2 ^ S) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hw]
  have hD : 2 ^ m * Xu * (2 ^ S - q ^ k) + 2 ^ m * (Xu * q ^ k) = 2 ^ m * (Xu * 2 ^ S) := by
    calc 2 ^ m * Xu * (2 ^ S - q ^ k) + 2 ^ m * (Xu * q ^ k)
        = (2 ^ m * Xu) * ((2 ^ S - q ^ k) + q ^ k) := by ring
      _ = (2 ^ m * Xu) * 2 ^ S := by rw [Nat.sub_add_cancel (le_of_lt hltD)]
      _ = 2 ^ m * (Xu * 2 ^ S) := by ring
  have hcomm : w * (q ^ r * 2 ^ S) = q ^ r * w * 2 ^ S := by ring
  omega

private theorem harm_weight_factor {m v₀r s : ℕ} (hgt : v₀r < s) (hle : s ≤ v₀r + m) :
    2 ^ m * (2 ^ s - 2 ^ v₀r) = (2 ^ m - 2 ^ (m - (s - v₀r))) * 2 ^ s := by
  have hexp : m + v₀r = (m - (s - v₀r)) + s := by omega
  have hpow1 : 2 ^ v₀r ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
  have hpow2 : 2 ^ (m - (s - v₀r)) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hL : 2 ^ m * (2 ^ s - 2 ^ v₀r) + 2 ^ m * 2 ^ v₀r = 2 ^ m * 2 ^ s := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hpow1]
  have hR : (2 ^ m - 2 ^ (m - (s - v₀r))) * 2 ^ s + 2 ^ (m - (s - v₀r)) * 2 ^ s = 2 ^ m * 2 ^ s := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hpow2]
  have heqpow : 2 ^ m * 2 ^ v₀r = 2 ^ (m - (s - v₀r)) * 2 ^ s := by
    rw [← pow_add, ← pow_add, hexp]
  omega

private theorem exists_of_countPrefix_pos_53 (f : ℕ → Bool) :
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

/-! ## §1. Grand Unified All-`(r, m)` Harmonic Block-Spectrum Conservation Theorem -/

private theorem harm_block_plus_branch {q v₀r c k r m : ℕ} {x v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hlo : 2 ^ v₀r < q ^ r) (hc : 1 ≤ c) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    let d₁r := q ^ r - 2 ^ v₀r
    let H := harmBlockSpecPlus v₀r m v k r
    ∃ j < k,
      2 ^ m * (d₁r * x j + q ^ (r - 1) * c) * (2 ^ S - q ^ k) ≤ q ^ (r - 1) * c * H * 2 ^ S ∧
      (1 ≤ blockShiftGe v k r (v₀r + m + 1) →
        2 ^ m * (d₁r * x j + q ^ (r - 1) * c) * (2 ^ S - q ^ k) < q ^ (r - 1) * c * H * 2 ^ S) ∧
      1 ≤ H := by
  intro S d₁r H
  have hk : 1 ≤ k := by omega
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc
  have hltD : q ^ k < 2 ^ S := hfund0.1
  obtain ⟨j, hj, hWle⟩ := exists_argmax_rot_plus_53 hq3 hk hltD
  set v' := rotSeq v k j
  have hS' : qShiftSum v' k = S := qShiftSum_rot_full_53 hj
  have hfund' : (2 ^ S - q ^ k) * x j = c * cycNum q v' k := hfund0.2 j hj
  have hHrot : harmBlockSpecPlus v₀r m v' k r = H := by
    unfold H harmBlockSpecPlus
    have hcongr :
        sumPrefix53 (fun i => let s := blockSum v' k r i
          if v₀r < s then if s ≤ v₀r + m then 2 ^ m - 2 ^ (m - (s - v₀r)) else 2 ^ m else 0) k =
        sumPrefix53 (fun i => let s := blockSum v k r ((j + i) % k)
          if v₀r < s then if s ≤ v₀r + m then 2 ^ m - 2 ^ (m - (s - v₀r)) else 2 ^ m else 0) k := by
      apply sumPrefix53_congr; intro i _; dsimp only [v']; rw [blockSum_rot]
    rw [hcongr]
    exact sumPrefix53_rot_mod
      (fun idx => let s := blockSum v k r idx
        if v₀r < s then if s ≤ v₀r + m then 2 ^ m - 2 ^ (m - (s - v₀r)) else 2 ^ m else 0) hj
  have hGrot : blockShiftGe v' k r (v₀r + m + 1) = blockShiftGe v k r (v₀r + m + 1) := by
    unfold blockShiftGe
    rw [countPrefix_eq_sumPrefix53, countPrefix_eq_sumPrefix53]
    have hcongr :
        sumPrefix53 (fun i => if decide (v₀r + m + 1 ≤ blockSum v' k r i) then 1 else 0) k =
        sumPrefix53 (fun i => if decide (v₀r + m + 1 ≤ blockSum v k r ((j + i) % k)) then 1 else 0) k := by
      apply sumPrefix53_congr; intro i _; dsimp only [v']; rw [blockSum_rot]
    rw [hcongr]
    exact sumPrefix53_rot_mod
      (fun idx => if decide (v₀r + m + 1 ≤ blockSum v k r idx) then 1 else 0) hj
  have hid := r_step_shifted_plus_identity (q := q) (v₀r := v₀r) (v := v') (k := k) (r := r) hk hrk hlo
  dsimp only at hid
  rw [hS'] at hid
  -- Define termwise excess E(i) and harmonic weight W_h(i)
  let E : ℕ → ℕ := fun i =>
    if v₀r < blockSum v' k r i then (2 ^ blockSum v' k r i - 2 ^ v₀r) * stepW q v' k i else 0
  let Wh : ℕ → ℕ := fun i =>
    let s := blockSum v' k r i
    if v₀r < s then if s ≤ v₀r + m then 2 ^ m - 2 ^ (m - (s - v₀r)) else 2 ^ m else 0
  let Xtail : ℕ → ℕ := fun t => q ^ (r - (t + 1)) * 2 ^ qShiftSum v' (t + 1)
  -- Split [0, k) into non-wrap [0, k - r + 1) and wrap [k - r + 1, k) of length (r - 1)
  have hsplit_E :
      sumPrefix53 E k =
      sumPrefix53 E (k - r + 1) + sumPrefix53 (fun t => E ((k - r + 1) + t)) (r - 1) := by
    have h := sumPrefix53_add E (k - r + 1) (r - 1)
    rwa [show (k - r + 1) + (r - 1) = k by omega] at h
  have hsplit_Wh :
      harmBlockSpecPlus v₀r m v' k r =
      sumPrefix53 Wh (k - r + 1) + sumPrefix53 (fun t => Wh ((k - r + 1) + t)) (r - 1) := by
    unfold harmBlockSpecPlus
    have h := sumPrefix53_add Wh (k - r + 1) (r - 1)
    rwa [show (k - r + 1) + (r - 1) = k by omega] at h
  -- Termwise bound on non-wrap indices i < k - r + 1
  have hnw_term : ∀ i < k - r + 1,
      2 ^ m * E i ≤ q ^ r * Wh i * 2 ^ S ∧
      (v₀r + m + 1 ≤ blockSum v' k r i → 2 ^ m * E i < q ^ r * Wh i * 2 ^ S) := by
    intro i hi
    have hrec := blockSum_stepW_nonwrap (q := q) (k := k) (v := v') r i (by omega)
    have hWr : stepW q v' k (i + r) ≤ 2 ^ S := hWle (i + r) (by omega)
    have hWpos : 0 < stepW q v' k i :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
    dsimp only [E, Wh]
    set s := blockSum v' k r i
    by_cases hgt : v₀r < s
    · simp only [hgt, ↓reduceIte]
      by_cases hle : s ≤ v₀r + m
      · simp only [hle, ↓reduceIte]
        have hfac := harm_weight_factor (m := m) hgt hle
        have h1 : 2 ^ m * ((2 ^ s - 2 ^ v₀r) * stepW q v' k i) ≤
            q ^ r * (2 ^ m - 2 ^ (m - (s - v₀r))) * 2 ^ S := by
          calc 2 ^ m * ((2 ^ s - 2 ^ v₀r) * stepW q v' k i)
              = (2 ^ m * (2 ^ s - 2 ^ v₀r)) * stepW q v' k i := by ring
            _ = (2 ^ m - 2 ^ (m - (s - v₀r))) * (2 ^ s * stepW q v' k i) := by
                rw [hfac, mul_assoc]
            _ = (2 ^ m - 2 ^ (m - (s - v₀r))) * (q ^ r * stepW q v' k (i + r)) := by rw [hrec]
            _ = q ^ r * (2 ^ m - 2 ^ (m - (s - v₀r))) * stepW q v' k (i + r) := by ring
            _ ≤ q ^ r * (2 ^ m - 2 ^ (m - (s - v₀r))) * 2 ^ S := Nat.mul_le_mul_left _ hWr
        exact ⟨h1, fun hge => by omega⟩
      · simp only [hle, ↓reduceIte]
        have hpow : 2 ^ v₀r < 2 ^ s := Nat.pow_lt_pow_right (by decide) hgt
        have h2v0 : 0 < 2 ^ v₀r := Nat.pow_pos (by decide)
        have hlt1 : (2 ^ s - 2 ^ v₀r) * stepW q v' k i < 2 ^ s * stepW q v' k i :=
          Nat.mul_lt_mul_of_pos_right (by omega) hWpos
        have hlt2 : 2 ^ m * ((2 ^ s - 2 ^ v₀r) * stepW q v' k i) <
            2 ^ m * (2 ^ s * stepW q v' k i) :=
          Nat.mul_lt_mul_of_pos_left hlt1 (Nat.pow_pos (by decide))
        have hle3 : 2 ^ m * (2 ^ s * stepW q v' k i) ≤ q ^ r * 2 ^ m * 2 ^ S := by
          rw [hrec]
          calc 2 ^ m * (q ^ r * stepW q v' k (i + r))
              = q ^ r * 2 ^ m * stepW q v' k (i + r) := by ring
            _ ≤ q ^ r * 2 ^ m * 2 ^ S := Nat.mul_le_mul_left _ hWr
        exact ⟨by omega, fun _ => by omega⟩
    · simp only [hgt, ↓reduceIte, mul_zero, zero_mul]
      exact ⟨le_rfl, fun hge => by omega⟩
  -- Termwise bound on wrap indices t < r - 1 (u = t + 1, idx = k - r + u = (k - r + 1) + t)
  have hw_term : ∀ t < r - 1,
      2 ^ m * E ((k - r + 1) + t) ≤
        q ^ r * Wh ((k - r + 1) + t) * 2 ^ S + 2 ^ m * Xtail t * (2 ^ S - q ^ k) ∧
      (v₀r + m + 1 ≤ blockSum v' k r ((k - r + 1) + t) →
        2 ^ m * E ((k - r + 1) + t) <
          q ^ r * Wh ((k - r + 1) + t) * 2 ^ S + 2 ^ m * Xtail t * (2 ^ S - q ^ k)) := by
    intro t ht
    set u := t + 1
    have hidx : (k - r + 1) + t = k - r + u := by omega
    rw [hidx]
    have hwrap := blockSum_stepW_wrap (q := q) (k := k) (r := r) (u := u) (v := v')
      hrk (by omega) (by omega)
    rw [hS'] at hwrap
    have hWu : stepW q v' k u ≤ 2 ^ S := hWle u (by omega)
    have hWpos : 0 < stepW q v' k (k - r + u) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
    dsimp only [E, Wh, Xtail]
    set s := blockSum v' k r (k - r + u)
    by_cases hgt : v₀r < s
    · simp only [hgt, ↓reduceIte]
      by_cases hle : s ≤ v₀r + m
      · simp only [hle, ↓reduceIte]
        have hfac := harm_weight_factor (m := m) hgt hle
        have hmir := convex_wrap_miracle (q := q) (r := r) (m := m) (u := u) (k := k) (S := S)
          (w := 2 ^ m - 2 ^ (m - (s - v₀r))) (v' := v') (by omega) hrk hltD hWu (Nat.sub_le _ _)
        dsimp only at hmir
        have heq : 2 ^ m * ((2 ^ s - 2 ^ v₀r) * stepW q v' k (k - r + u)) =
            (2 ^ m - 2 ^ (m - (s - v₀r))) * (q ^ (r - u) * 2 ^ qShiftSum v' u * 2 ^ S) := by
          calc 2 ^ m * ((2 ^ s - 2 ^ v₀r) * stepW q v' k (k - r + u))
              = (2 ^ m * (2 ^ s - 2 ^ v₀r)) * stepW q v' k (k - r + u) := by ring
            _ = (2 ^ m - 2 ^ (m - (s - v₀r))) * (2 ^ s * stepW q v' k (k - r + u)) := by
                rw [hfac, mul_assoc]
            _ = (2 ^ m - 2 ^ (m - (s - v₀r))) * (q ^ (r - u) * 2 ^ qShiftSum v' u * 2 ^ S) := by
                rw [hwrap]
        rw [heq]
        exact ⟨hmir, fun hge => by omega⟩
      · simp only [hle, ↓reduceIte]
        have hmir := convex_wrap_miracle (q := q) (r := r) (m := m) (u := u) (k := k) (S := S)
          (w := 2 ^ m) (v' := v') (by omega) hrk hltD hWu le_rfl
        dsimp only at hmir
        have hpow : 2 ^ v₀r < 2 ^ s := Nat.pow_lt_pow_right (by decide) hgt
        have h2v0 : 0 < 2 ^ v₀r := Nat.pow_pos (by decide)
        have hlt1 : (2 ^ s - 2 ^ v₀r) * stepW q v' k (k - r + u) < 2 ^ s * stepW q v' k (k - r + u) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hWpos
        have hlt2 : 2 ^ m * ((2 ^ s - 2 ^ v₀r) * stepW q v' k (k - r + u)) <
            2 ^ m * (q ^ (r - u) * 2 ^ qShiftSum v' u * 2 ^ S) := by
          rw [← hwrap]; exact Nat.mul_lt_mul_of_pos_left hlt1 (Nat.pow_pos (by decide))
        exact ⟨le_trans (le_of_lt hlt2) hmir, fun _ => lt_of_lt_of_le hlt2 hmir⟩
    · simp only [hgt, ↓reduceIte, mul_zero, zero_mul, Nat.zero_add]
      exact ⟨Nat.zero_le _, fun hge => by omega⟩
  -- Sum Part 1 + Part 2!
  have hpart1_le : 2 ^ m * sumPrefix53 E (k - r + 1) ≤
      q ^ r * sumPrefix53 Wh (k - r + 1) * 2 ^ S := by
    rw [sumPrefix53_mul_left, sumPrefix53_mul_left, sumPrefix53_mul_right]
    exact sumPrefix53_le (k - r + 1) (fun i hi => (hnw_term i hi).1)
  have hpart2_le : 2 ^ m * sumPrefix53 (fun t => E ((k - r + 1) + t)) (r - 1) ≤
      q ^ r * sumPrefix53 (fun t => Wh ((k - r + 1) + t)) (r - 1) * 2 ^ S +
      2 ^ m * sumPrefix53 Xtail (r - 1) * (2 ^ S - q ^ k) := by
    rw [sumPrefix53_mul_left, sumPrefix53_mul_left, sumPrefix53_mul_right,
      sumPrefix53_mul_left, sumPrefix53_mul_right, ← sumPrefix53_add_fun]
    exact sumPrefix53_le (r - 1) (fun t ht => (hw_term t ht).1)
  have htail_eq := q_mul_cycNum_tail_split (q := q) (r := r) (v := v') hr1
  have hsum_le : 2 ^ m * sumPrefix53 E k ≤
      q ^ r * H * 2 ^ S + 2 ^ m * sumPrefix53 Xtail (r - 1) * (2 ^ S - q ^ k) := by
    rw [hsplit_E, Nat.mul_add, ← hHrot, hsplit_Wh]
    have hmul : q ^ r * (sumPrefix53 Wh (k - r + 1) + sumPrefix53 (fun t => Wh ((k - r + 1) + t)) (r - 1)) * 2 ^ S =
        q ^ r * sumPrefix53 Wh (k - r + 1) * 2 ^ S +
        q ^ r * sumPrefix53 (fun t => Wh ((k - r + 1) + t)) (r - 1) * 2 ^ S := by ring
    rw [hmul]; omega
  have hsum_lt : 1 ≤ blockShiftGe v k r (v₀r + m + 1) →
      2 ^ m * sumPrefix53 E k <
        q ^ r * H * 2 ^ S + 2 ^ m * sumPrefix53 Xtail (r - 1) * (2 ^ S - q ^ k) := by
    intro hGpos
    rw [← hGrot] at hGpos
    obtain ⟨idx, hidx, hge⟩ := exists_of_countPrefix_pos_53 _ k hGpos
    rw [decide_eq_true_eq] at hge
    rw [hsplit_E, Nat.mul_add, ← hHrot, hsplit_Wh]
    have hmul : q ^ r * (sumPrefix53 Wh (k - r + 1) + sumPrefix53 (fun t => Wh ((k - r + 1) + t)) (r - 1)) * 2 ^ S =
        q ^ r * sumPrefix53 Wh (k - r + 1) * 2 ^ S +
        q ^ r * sumPrefix53 (fun t => Wh ((k - r + 1) + t)) (r - 1) * 2 ^ S := by ring
    rw [hmul]
    by_cases hnw : idx < k - r + 1
    · have hpart1_lt : 2 ^ m * sumPrefix53 E (k - r + 1) <
          q ^ r * sumPrefix53 Wh (k - r + 1) * 2 ^ S := by
        rw [sumPrefix53_mul_left, sumPrefix53_mul_left, sumPrefix53_mul_right]
        exact sumPrefix53_lt_of_exists (k - r + 1)
          (fun i hi => (hnw_term i hi).1) ⟨idx, hnw, (hnw_term idx hnw).2 hge⟩
      omega
    · set t := idx - (k - r + 1)
      have ht : t < r - 1 := by omega
      have hidx_eq : (k - r + 1) + t = idx := by omega
      have hpart2_lt : 2 ^ m * sumPrefix53 (fun t => E ((k - r + 1) + t)) (r - 1) <
          q ^ r * sumPrefix53 (fun t => Wh ((k - r + 1) + t)) (r - 1) * 2 ^ S +
          2 ^ m * sumPrefix53 Xtail (r - 1) * (2 ^ S - q ^ k) := by
        rw [sumPrefix53_mul_left, sumPrefix53_mul_left, sumPrefix53_mul_right,
          sumPrefix53_mul_left, sumPrefix53_mul_right, ← sumPrefix53_add_fun]
        exact sumPrefix53_lt_of_exists (r - 1)
          (fun t' ht' => (hw_term t' ht').1) ⟨t, ht, (hw_term t ht).2 (by rwa [hidx_eq])⟩
      omega
  -- Cancel Xtail and q > 0!
  have hmulD : q * cycNum q v' r * 2 ^ S =
      q * cycNum q v' r * q ^ k + q * cycNum q v' r * (2 ^ S - q ^ k) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hltD)]
  have hqr_split : q * cycNum q v' r * (2 ^ S - q ^ k) =
      q ^ r * (2 ^ S - q ^ k) + sumPrefix53 Xtail (r - 1) * (2 ^ S - q ^ k) := by
    dsimp only [Xtail]; rw [htail_eq, Nat.add_mul]
  have hid_le : d₁r * (q * cycNum q v' k) + q ^ r * (2 ^ S - q ^ k) +
      sumPrefix53 Xtail (r - 1) * (2 ^ S - q ^ k) ≤ sumPrefix53 E k := by
    dsimp only [E, d₁r]; omega
  have hqr_pow : q ^ r = q * q ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  have hcore_le : 2 ^ m * (d₁r * cycNum q v' k + q ^ (r - 1) * (2 ^ S - q ^ k)) ≤
      q ^ (r - 1) * H * 2 ^ S := by
    have hqle : q * (2 ^ m * (d₁r * cycNum q v' k + q ^ (r - 1) * (2 ^ S - q ^ k))) ≤
        q * (q ^ (r - 1) * H * 2 ^ S) := by
      have h1 : q * (2 ^ m * (d₁r * cycNum q v' k + q ^ (r - 1) * (2 ^ S - q ^ k))) =
          2 ^ m * (d₁r * (q * cycNum q v' k) + q ^ r * (2 ^ S - q ^ k)) := by
        rw [hqr_pow]; ring
      have h2 : q * (q ^ (r - 1) * H * 2 ^ S) = q ^ r * H * 2 ^ S := by rw [hqr_pow]; ring
      have h3 := Nat.mul_le_mul_left (2 ^ m) hid_le
      have h4 : 2 ^ m * (d₁r * (q * cycNum q v' k) + q ^ r * (2 ^ S - q ^ k) +
          sumPrefix53 Xtail (r - 1) * (2 ^ S - q ^ k)) =
          2 ^ m * (d₁r * (q * cycNum q v' k) + q ^ r * (2 ^ S - q ^ k)) +
          2 ^ m * sumPrefix53 Xtail (r - 1) * (2 ^ S - q ^ k) := by ring
      rw [h1, h2]; omega
    exact Nat.le_of_mul_le_mul_left hqle (by omega)
  have hcore_lt : 1 ≤ blockShiftGe v k r (v₀r + m + 1) →
      2 ^ m * (d₁r * cycNum q v' k + q ^ (r - 1) * (2 ^ S - q ^ k)) <
        q ^ (r - 1) * H * 2 ^ S := by
    intro hGpos
    have hqlt : q * (2 ^ m * (d₁r * cycNum q v' k + q ^ (r - 1) * (2 ^ S - q ^ k))) <
        q * (q ^ (r - 1) * H * 2 ^ S) := by
      have h1 : q * (2 ^ m * (d₁r * cycNum q v' k + q ^ (r - 1) * (2 ^ S - q ^ k))) =
          2 ^ m * (d₁r * (q * cycNum q v' k) + q ^ r * (2 ^ S - q ^ k)) := by
        rw [hqr_pow]; ring
      have h2 : q * (q ^ (r - 1) * H * 2 ^ S) = q ^ r * H * 2 ^ S := by rw [hqr_pow]; ring
      have h3 := Nat.mul_le_mul_left (2 ^ m) hid_le
      have h4 : 2 ^ m * (d₁r * (q * cycNum q v' k) + q ^ r * (2 ^ S - q ^ k) +
          sumPrefix53 Xtail (r - 1) * (2 ^ S - q ^ k)) =
          2 ^ m * (d₁r * (q * cycNum q v' k) + q ^ r * (2 ^ S - q ^ k)) +
          2 ^ m * sumPrefix53 Xtail (r - 1) * (2 ^ S - q ^ k) := by ring
      have h5 := hsum_lt hGpos
      rw [h1, h2]; omega
    exact Nat.lt_of_mul_lt_mul_left hqlt
  have hmain_le : 2 ^ m * (d₁r * x j + q ^ (r - 1) * c) * (2 ^ S - q ^ k) ≤
      q ^ (r - 1) * c * H * 2 ^ S := by
    calc 2 ^ m * (d₁r * x j + q ^ (r - 1) * c) * (2 ^ S - q ^ k)
        = 2 ^ m * (d₁r * ((2 ^ S - q ^ k) * x j) + q ^ (r - 1) * c * (2 ^ S - q ^ k)) := by ring
      _ = 2 ^ m * (d₁r * (c * cycNum q v' k) + q ^ (r - 1) * c * (2 ^ S - q ^ k)) := by rw [hfund']
      _ = c * (2 ^ m * (d₁r * cycNum q v' k + q ^ (r - 1) * (2 ^ S - q ^ k))) := by ring
      _ ≤ c * (q ^ (r - 1) * H * 2 ^ S) := Nat.mul_le_mul_left c hcore_le
      _ = q ^ (r - 1) * c * H * 2 ^ S := by ring
  have hmain_lt : 1 ≤ blockShiftGe v k r (v₀r + m + 1) →
      2 ^ m * (d₁r * x j + q ^ (r - 1) * c) * (2 ^ S - q ^ k) < q ^ (r - 1) * c * H * 2 ^ S := by
    intro hGpos
    calc 2 ^ m * (d₁r * x j + q ^ (r - 1) * c) * (2 ^ S - q ^ k)
        = c * (2 ^ m * (d₁r * cycNum q v' k + q ^ (r - 1) * (2 ^ S - q ^ k))) := by
            calc 2 ^ m * (d₁r * x j + q ^ (r - 1) * c) * (2 ^ S - q ^ k)
                = 2 ^ m * (d₁r * ((2 ^ S - q ^ k) * x j) + q ^ (r - 1) * c * (2 ^ S - q ^ k)) := by ring
              _ = 2 ^ m * (d₁r * (c * cycNum q v' k) + q ^ (r - 1) * c * (2 ^ S - q ^ k)) := by rw [hfund']
              _ = c * (2 ^ m * (d₁r * cycNum q v' k + q ^ (r - 1) * (2 ^ S - q ^ k))) := by ring
      _ < c * (q ^ (r - 1) * H * 2 ^ S) := Nat.mul_lt_mul_of_pos_left (hcore_lt hGpos) (by omega)
      _ = q ^ (r - 1) * c * H * 2 ^ S := by ring
  have hHpos : 1 ≤ H := by
    by_contra h0
    have hH0 : H = 0 := by omega
    rw [hH0] at hmain_le
    simp only [mul_zero, zero_mul] at hmain_le
    have hpos : 0 < 2 ^ m * (d₁r * x j + q ^ (r - 1) * c) * (2 ^ S - q ^ k) :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide))
        (by have : 0 < q ^ (r - 1) * c := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega); omega))
        (by omega)
    omega
  exact ⟨j, hj, hmain_le, hmain_lt, hHpos⟩

private theorem minCycNum_le_cycNum {q : ℕ} {v : ℕ → ℕ} :
    ∀ n, (∀ i < n, 1 ≤ v i) → minCycNum q n ≤ cycNum q v n := by
  have hqS : ∀ n, (∀ i < n, 1 ≤ v i) → qShiftSum (fun _ => 1) n ≤ qShiftSum v n := by
    intro n
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro hge1
      have h1 := ih (fun i hi => hge1 i (by omega))
      have h2 := hge1 n (Nat.lt_succ_self n)
      simp only [qShiftSum]; omega
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hge1
    unfold minCycNum at ih ⊢
    simp only [cycNum]
    have h1 := Nat.mul_le_mul_left q (ih (fun i hi => hge1 i (by omega)))
    have h2 : 2 ^ qShiftSum (fun _ => 1) n ≤ 2 ^ qShiftSum v n :=
      Nat.pow_le_pow_right (by decide) (hqS n (fun i hi => hge1 i (by omega)))
    omega

private theorem minCycNum_closed {q : ℕ} (hq3 : 3 ≤ q) :
    ∀ r, (q - 2) * minCycNum q r + 2 ^ r = q ^ r := by
  have hqS1 : ∀ n, qShiftSum (fun _ => 1) n = n := by
    intro n; induction n with | zero => rfl | succ n ih => simp [qShiftSum, ih]
  intro r
  induction r with
  | zero => simp [minCycNum, cycNum]
  | succ r ih =>
    unfold minCycNum at ih ⊢
    simp only [cycNum, hqS1]
    have hq2 : (q - 2) * 2 ^ r + 2 * 2 ^ r = q * 2 ^ r := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hpow2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
    have hpowq : q ^ (r + 1) = q * q ^ r := by rw [pow_succ]; ring
    have hmul : (q - 2) * (q * cycNum q (fun _ => 1) r + 2 ^ r) + 2 ^ (r + 1) =
        q * ((q - 2) * cycNum q (fun _ => 1) r) + ((q - 2) * 2 ^ r + 2 * 2 ^ r) := by
      rw [hpow2]; ring
    rw [hmul, hq2, hpowq, ← Nat.mul_add, ih]

private theorem exact_block_minus_branch {q v₀r c k r : ℕ} {x v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hhi : q ^ r < 2 ^ (v₀r + 1)) (hc : 1 ≤ c) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hch : CycleMinusChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    let d₂r := 2 ^ (v₀r + 1) - q ^ r
    let Er := exactBlockAscSpec v₀r v k r
    ∃ j < k,
      q * (d₂r * x j + minCycNum q r * c) * (q ^ k - 2 ^ S) ≤ c * Er * q ^ k ∧
      1 ≤ Er := by
  intro S d₂r Er
  have hk : 1 ≤ k := by omega
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.2 hc hk hch hcyc
  have hltD : 2 ^ S < q ^ k := hfund0.1
  obtain ⟨j, hj, hWle⟩ := exists_argmax_rot_minus_53 hq3 hk hltD
  set v' := rotSeq v k j
  have hS' : qShiftSum v' k = S := qShiftSum_rot_full_53 hj
  have hfund' : (q ^ k - 2 ^ S) * x j = c * cycNum q v' k := hfund0.2 j hj
  have hErot : exactBlockAscSpec v₀r v' k r = Er := by
    unfold Er exactBlockAscSpec
    have hcongr :
        sumPrefix53 (fun i => let s := blockSum v' k r i; if s ≤ v₀r then 2 ^ (v₀r + 1) - 2 ^ s else 0) k =
        sumPrefix53 (fun i => let s := blockSum v k r ((j + i) % k); if s ≤ v₀r then 2 ^ (v₀r + 1) - 2 ^ s else 0) k := by
      apply sumPrefix53_congr; intro i _; dsimp only [v']; rw [blockSum_rot]
    rw [hcongr]
    exact sumPrefix53_rot_mod
      (fun idx => let s := blockSum v k r idx; if s ≤ v₀r then 2 ^ (v₀r + 1) - 2 ^ s else 0) hj
  have hid := r_step_shifted_minus_identity (q := q) (v₀r := v₀r) (v := v') (k := k) (r := r) hk hrk hhi
  dsimp only at hid
  rw [hS'] at hid
  have hspec_le :
      sumPrefix53 (fun i => if blockSum v' k r i ≤ v₀r then
        (2 ^ (v₀r + 1) - 2 ^ blockSum v' k r i) * stepW q v' k i else 0) k ≤ Er * q ^ k := by
    rw [← hErot]; unfold exactBlockAscSpec
    rw [sumPrefix53_mul_right]
    apply sumPrefix53_le
    intro i hi
    by_cases hle : blockSum v' k r i ≤ v₀r
    · simp only [hle, ↓reduceIte]; exact Nat.mul_le_mul_left _ (hWle i (le_of_lt hi))
    · simp only [hle, ↓reduceIte, zero_mul, le_rfl]
  have hv'ge1 : ∀ i < r, 1 ≤ v' i := fun i _ => (hch.2 ((j + i) % k) (Nat.mod_lt _ (by omega))).1
  have hmc_le : minCycNum q r ≤ cycNum q v' r := minCycNum_le_cycNum r hv'ge1
  have hD_split : q * cycNum q v' r * q ^ k =
      q * cycNum q v' r * 2 ^ S + q * cycNum q v' r * (q ^ k - 2 ^ S) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hltD)]
  have hcore : q * (d₂r * cycNum q v' k + minCycNum q r * (q ^ k - 2 ^ S)) ≤ Er * q ^ k := by
    have hmono : q * minCycNum q r * (q ^ k - 2 ^ S) ≤ q * cycNum q v' r * (q ^ k - 2 ^ S) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q hmc_le)
    have hlhs : q * (d₂r * cycNum q v' k + minCycNum q r * (q ^ k - 2 ^ S)) =
        d₂r * (q * cycNum q v' k) + q * minCycNum q r * (q ^ k - 2 ^ S) := by ring
    rw [hlhs]; dsimp only [d₂r]; omega
  have hmain : q * (d₂r * x j + minCycNum q r * c) * (q ^ k - 2 ^ S) ≤ c * Er * q ^ k := by
    calc q * (d₂r * x j + minCycNum q r * c) * (q ^ k - 2 ^ S)
        = q * (d₂r * ((q ^ k - 2 ^ S) * x j) + minCycNum q r * c * (q ^ k - 2 ^ S)) := by ring
      _ = q * (d₂r * (c * cycNum q v' k) + minCycNum q r * c * (q ^ k - 2 ^ S)) := by rw [hfund']
      _ = c * (q * (d₂r * cycNum q v' k + minCycNum q r * (q ^ k - 2 ^ S))) := by ring
      _ ≤ c * (Er * q ^ k) := Nat.mul_le_mul_left c hcore
      _ = c * Er * q ^ k := by ring
  have hmc_pos : 0 < minCycNum q r := by
    cases r with
    | zero => omega
    | succ r' =>
      unfold minCycNum; simp only [cycNum]
      have : 0 < 2 ^ qShiftSum (fun _ => 1) r' := Nat.pow_pos (by decide)
      omega
  have hEpos : 1 ≤ Er := by
    by_contra h0
    have hE0 : Er = 0 := by omega
    rw [hE0] at hmain
    simp only [mul_zero, zero_mul] at hmain
    have hpos : 0 < q * (d₂r * x j + minCycNum q r * c) * (q ^ k - 2 ^ S) :=
      Nat.mul_pos (Nat.mul_pos (by omega)
        (by have : 0 < minCycNum q r * c := Nat.mul_pos hmc_pos (by omega); omega)) (by omega)
    omega
  exact ⟨j, hj, hmain, hEpos⟩

/-- **Theorem 1 (Grand Unified All-`(r, m)` Harmonic Block-Spectrum Conservation Ceilings across ALL `q x ± c`)**:
For ALL odd `q ≥ 3`, ALL `c ≥ 1`, ALL `r ≥ 1`, ALL `k ≥ r`, ALL `m ≥ 1`, ALL `v₀r` with
`2 ^ v₀r < q ^ r < 2 ^ (v₀r + 1)` (`d₁r := q ^ r - 2 ^ v₀r`, `d₂r := 2 ^ (v₀r + 1) - q ^ r`),
and ALL rotations `rot < k`:
1. **Universal Rotation Invariance**: `harmBlockSpecPlus`, `blockShiftEq`, `blockShiftGe`, and
   `exactBlockAscSpec` are ALL strictly invariant under `rotSeq v k rot`.
2. **Closed-Form Minimal `cycNum`**: `(q - 2) * minCycNum q r + 2 ^ r = q ^ r` (so `minCycNum 3 r = 3 ^ r - 2 ^ r`).
3. **Grand Unified `(r, m)` `q x + c` Ceiling**:
   `∃ j < k, 2 ^ m * (d₁r * x j + q ^ (r - 1) * c) * (2 ^ S - q ^ k) ≤ q ^ (r - 1) * c * harmBlockSpecPlus v₀r m v k r * 2 ^ S`
   (strict `<` whenever `1 ≤ blockShiftGe v k r (v₀r + m + 1)`), forcing `1 ≤ harmBlockSpecPlus`.
4. **Grand Unified All-`r` `q x - c` Ceiling**:
   `∃ j < k, q * (d₂r * x j + minCycNum q r * c) * (q ^ k - 2 ^ S) ≤ c * exactBlockAscSpec v₀r v k r * q ^ k`,
   forcing `1 ≤ exactBlockAscSpec`! -/
theorem universal_all_r_all_m_harmonic_block_spectrum_conservation_bounds
    {q v₀r c k r m rot a : ℕ} {x v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hlo : 2 ^ v₀r < q ^ r) (hhi : q ^ r < 2 ^ (v₀r + 1))
    (hc : 1 ≤ c) (hr1 : 1 ≤ r) (hrk : r ≤ k) (hrot : rot < k) :
    let S := qShiftSum v k
    let d₁r := q ^ r - 2 ^ v₀r
    let d₂r := 2 ^ (v₀r + 1) - q ^ r
    (harmBlockSpecPlus v₀r m (rotSeq v k rot) k r = harmBlockSpecPlus v₀r m v k r ∧
      blockShiftEq (rotSeq v k rot) k r a = blockShiftEq v k r a ∧
      blockShiftGe (rotSeq v k rot) k r a = blockShiftGe v k r a ∧
      exactBlockAscSpec v₀r (rotSeq v k rot) k r = exactBlockAscSpec v₀r v k r) ∧
    ((q - 2) * minCycNum q r + 2 ^ r = q ^ r) ∧
    (CyclePlusChain q c x v k → x k = x 0 →
      ∃ j < k,
        2 ^ m * (d₁r * x j + q ^ (r - 1) * c) * (2 ^ S - q ^ k) ≤
          q ^ (r - 1) * c * harmBlockSpecPlus v₀r m v k r * 2 ^ S ∧
        (1 ≤ blockShiftGe v k r (v₀r + m + 1) →
          2 ^ m * (d₁r * x j + q ^ (r - 1) * c) * (2 ^ S - q ^ k) <
            q ^ (r - 1) * c * harmBlockSpecPlus v₀r m v k r * 2 ^ S) ∧
        1 ≤ harmBlockSpecPlus v₀r m v k r) ∧
    (CycleMinusChain q c x v k → x k = x 0 →
      ∃ j < k,
        q * (d₂r * x j + minCycNum q r * c) * (q ^ k - 2 ^ S) ≤
          c * exactBlockAscSpec v₀r v k r * q ^ k ∧
        1 ≤ exactBlockAscSpec v₀r v k r) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, minCycNum_closed hq3 r,
    fun hch hcyc => harm_block_plus_branch hq3 hlo hc hr1 hrk hch hcyc,
    fun hch hcyc => exact_block_minus_branch hq3 hhi hc hr1 hrk hch hcyc⟩
  · unfold harmBlockSpecPlus
    have hc1 :
        sumPrefix53 (fun i => let s := blockSum (rotSeq v k rot) k r i
          if v₀r < s then if s ≤ v₀r + m then 2 ^ m - 2 ^ (m - (s - v₀r)) else 2 ^ m else 0) k =
        sumPrefix53 (fun i => let s := blockSum v k r ((rot + i) % k)
          if v₀r < s then if s ≤ v₀r + m then 2 ^ m - 2 ^ (m - (s - v₀r)) else 2 ^ m else 0) k := by
      apply sumPrefix53_congr; intro i _; rw [blockSum_rot]
    rw [hc1]
    exact sumPrefix53_rot_mod
      (fun idx => let s := blockSum v k r idx
        if v₀r < s then if s ≤ v₀r + m then 2 ^ m - 2 ^ (m - (s - v₀r)) else 2 ^ m else 0) hrot
  · unfold blockShiftEq
    rw [countPrefix_eq_sumPrefix53, countPrefix_eq_sumPrefix53]
    have hc1 :
        sumPrefix53 (fun i => if decide (blockSum (rotSeq v k rot) k r i = a) then 1 else 0) k =
        sumPrefix53 (fun i => if decide (blockSum v k r ((rot + i) % k) = a) then 1 else 0) k := by
      apply sumPrefix53_congr; intro i _; rw [blockSum_rot]
    rw [hc1]
    exact sumPrefix53_rot_mod (fun idx => if decide (blockSum v k r idx = a) then 1 else 0) hrot
  · unfold blockShiftGe
    rw [countPrefix_eq_sumPrefix53, countPrefix_eq_sumPrefix53]
    have hc1 :
        sumPrefix53 (fun i => if decide (a ≤ blockSum (rotSeq v k rot) k r i) then 1 else 0) k =
        sumPrefix53 (fun i => if decide (a ≤ blockSum v k r ((rot + i) % k)) then 1 else 0) k := by
      apply sumPrefix53_congr; intro i _; rw [blockSum_rot]
    rw [hc1]
    exact sumPrefix53_rot_mod (fun idx => if decide (a ≤ blockSum v k r idx) then 1 else 0) hrot
  · unfold exactBlockAscSpec
    have hc1 :
        sumPrefix53 (fun i => let s := blockSum (rotSeq v k rot) k r i
          if s ≤ v₀r then 2 ^ (v₀r + 1) - 2 ^ s else 0) k =
        sumPrefix53 (fun i => let s := blockSum v k r ((rot + i) % k)
          if s ≤ v₀r then 2 ^ (v₀r + 1) - 2 ^ s else 0) k := by
      apply sumPrefix53_congr; intro i _; rw [blockSum_rot]
    rw [hc1]
    exact sumPrefix53_rot_mod
      (fun idx => let s := blockSum v k r idx; if s ≤ v₀r then 2 ^ (v₀r + 1) - 2 ^ s else 0) hrot

/-! ## §2. Zero-Sieve `r = 3` Triple-Spectrum `3x + 1` Exclusions (`∀ k ≥ 3`) -/

private theorem harmBlockSpecPlus_m1_eq (v₀r k r : ℕ) (v : ℕ → ℕ) :
    harmBlockSpecPlus v₀r 1 v k r = blockShiftEq v k r (v₀r + 1) + 2 * blockShiftGe v k r (v₀r + 2) := by
  unfold harmBlockSpecPlus blockShiftEq blockShiftGe
  rw [countPrefix_eq_sumPrefix53, countPrefix_eq_sumPrefix53, sumPrefix53_mul_left, ← sumPrefix53_add_fun]
  apply sumPrefix53_congr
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

private theorem harmBlockSpecPlus_m3_eq (v₀r k r : ℕ) (v : ℕ → ℕ) :
    harmBlockSpecPlus v₀r 3 v k r =
      4 * blockShiftEq v k r (v₀r + 1) + 6 * blockShiftEq v k r (v₀r + 2) +
      7 * blockShiftEq v k r (v₀r + 3) + 8 * blockShiftGe v k r (v₀r + 4) := by
  unfold harmBlockSpecPlus blockShiftEq blockShiftGe
  rw [countPrefix_eq_sumPrefix53, countPrefix_eq_sumPrefix53, countPrefix_eq_sumPrefix53,
    countPrefix_eq_sumPrefix53, sumPrefix53_mul_left, sumPrefix53_mul_left, sumPrefix53_mul_left,
    sumPrefix53_mul_left, ← sumPrefix53_add_fun, ← sumPrefix53_add_fun, ← sumPrefix53_add_fun]
  apply sumPrefix53_congr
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

/-- **Theorem 2 (Zero-Sieve `r = 3` Triple-Spectrum `3x + 1` Exclusions & Sparse-Triple Proximity, `∀ k ≥ 3`)**:
For EVERY nontrivial `k`-step `3x + 1` cycle (`3 ≤ k`, `∀ i < k, 1 < x i`, with `S := qShiftSum v k`,
`T_5 := blockShiftEq v k 3 5`, `T_{≥6} := blockShiftGe v k 3 6`, `T_6 := blockShiftEq v k 3 6`,
`T_7 := blockShiftEq v k 3 7`, `T_{≥8} := blockShiftGe v k 3 8`):
1. `1 ≤ T_5 + T_{≥6}` (consecutive triple sum `≥ 5` forced!),
2. **`172 * (2 ^ S - 3 ^ k) ≤ 9 * (T_5 + 2 * T_{≥6}) * 2 ^ S`** (`m = 1`),
3. **`688 * (2 ^ S - 3 ^ k) ≤ 9 * (4 * T_5 + 6 * T_6 + 7 * T_7 + 8 * T_{≥8}) * 2 ^ S`** (`m = 3`),
4. Sparse-triple `k`-independent proximity:
   - `T_5 = 1 ∧ T_{≥6} = 0 → 163 * 2 ^ S ≤ 172 * 3 ^ k` (`2^S / 3^k ≤ 1.0552` for ALL `k ≥ 3`!),
   - `T_5 ≤ 2 ∧ T_{≥6} = 0 → 77 * 2 ^ S ≤ 86 * 3 ^ k` (`2^S / 3^k ≤ 1.1169` for ALL `k ≥ 3`!)! -/
theorem collatz_r3_triple_spectrum_bounds_and_sparse_triple_proximity
    {k : ℕ} {x v : ℕ → ℕ}
    (hk3 : 3 ≤ k) (hch : CyclePlusChain 3 1 x v k) (hcyc : x k = x 0)
    (hgt1 : ∀ i < k, 1 < x i) :
    let S := qShiftSum v k
    let T5 := blockShiftEq v k 3 5
    let T6p := blockShiftGe v k 3 6
    let T6 := blockShiftEq v k 3 6
    let T7 := blockShiftEq v k 3 7
    let T8p := blockShiftGe v k 3 8
    1 ≤ T5 + T6p ∧
    172 * (2 ^ S - 3 ^ k) ≤ 9 * (T5 + 2 * T6p) * 2 ^ S ∧
    688 * (2 ^ S - 3 ^ k) ≤ 9 * (4 * T5 + 6 * T6 + 7 * T7 + 8 * T8p) * 2 ^ S ∧
    (T5 = 1 → T6p = 0 → 163 * 2 ^ S ≤ 172 * 3 ^ k) ∧
    (T5 ≤ 2 → T6p = 0 → 77 * 2 ^ S ≤ 86 * 3 ^ k) := by
  intro S T5 T6p T6 T7 T8p
  have hk : 1 ≤ k := by omega
  have hge7 : ∀ i < k, 7 ≤ x i :=
    collatz_zero_sieve_min_ge_seven_and_small_period_kills_1_2_3_4_6_7.1 hk hch hcyc hgt1
  have hltD : 3 ^ k < 2 ^ S :=
    (exact_fundamental_cycle_equation_plus_and_minus.1 (by decide) hk hch hcyc).1
  obtain ⟨j1, hj1, hle1, _, hH1pos⟩ :=
    harm_block_plus_branch (q := 3) (v₀r := 4) (c := 1) (k := k) (r := 3) (m := 1) (x := x) (v := v)
      (by decide) (by decide) (by decide) (by decide) hk3 hch hcyc
  obtain ⟨j3, hj3, hle3, _, _⟩ :=
    harm_block_plus_branch (q := 3) (v₀r := 4) (c := 1) (k := k) (r := 3) (m := 3) (x := x) (v := v)
      (by decide) (by decide) (by decide) (by decide) hk3 hch hcyc
  rw [harmBlockSpecPlus_m1_eq] at hle1 hH1pos
  rw [harmBlockSpecPlus_m3_eq] at hle3
  have hd13 : 3 ^ 3 - 2 ^ 4 = 11 := by decide
  have hq2 : 3 ^ (3 - 1) = 9 := by decide
  rw [hd13, hq2] at hle1 hle3
  have hxj1 : 7 ≤ x j1 := hge7 j1 hj1
  have hxj3 : 7 ≤ x j3 := hge7 j3 hj3
  have h172 : 172 * (2 ^ S - 3 ^ k) ≤ 9 * (T5 + 2 * T6p) * 2 ^ S := by
    have h1 : 172 * (2 ^ S - 3 ^ k) ≤ 2 ^ 1 * (11 * x j1 + 9 * 1) * (2 ^ S - 3 ^ k) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 9 * 1 * (blockShiftEq v k 3 (4 + 1) + 2 * blockShiftGe v k 3 (4 + 2)) * 2 ^ qShiftSum v k =
        9 * (T5 + 2 * T6p) * 2 ^ S := by rfl
    rw [h2] at hle1
    exact le_trans h1 hle1
  have h688 : 688 * (2 ^ S - 3 ^ k) ≤ 9 * (4 * T5 + 6 * T6 + 7 * T7 + 8 * T8p) * 2 ^ S := by
    have h1 : 688 * (2 ^ S - 3 ^ k) ≤ 2 ^ 3 * (11 * x j3 + 9 * 1) * (2 ^ S - 3 ^ k) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 9 * 1 * (4 * blockShiftEq v k 3 (4 + 1) + 6 * blockShiftEq v k 3 (4 + 2) +
          7 * blockShiftEq v k 3 (4 + 3) + 8 * blockShiftGe v k 3 (4 + 4)) * 2 ^ qShiftSum v k =
        9 * (4 * T5 + 6 * T6 + 7 * T7 + 8 * T8p) * 2 ^ S := by rfl
    rw [h2] at hle3
    exact le_trans h1 hle3
  have hTpos : 1 ≤ T5 + T6p := by
    change 1 ≤ blockShiftEq v k 3 (4 + 1) + 2 * blockShiftGe v k 3 (4 + 2) at hH1pos
    change 1 ≤ blockShiftEq v k 3 (4 + 1) + blockShiftGe v k 3 (4 + 2)
    omega
  refine ⟨hTpos, h172, h688, ?_, ?_⟩
  · intro h5 h6
    rw [h5, h6] at h172
    have hexp : 172 * (2 ^ S - 3 ^ k) + 172 * 3 ^ k = 172 * 2 ^ S := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
    omega
  · intro h5 h6
    rw [h6] at h172
    have hle18 : 9 * (T5 + 2 * 0) * 2 ^ S ≤ 18 * 2 ^ S :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : 172 * (2 ^ S - 3 ^ k) + 172 * 3 ^ k = 172 * 2 ^ S := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
    omega

/-! ## §3. Universal All-`m` Valley Carry-Lift, Minimum-Ascent Lock, & Peak-Height Floor -/

private theorem odd_coprime_two_53 {q : ℕ} (hqodd : q % 2 = 1) : Nat.Coprime 2 q := by
  rw [Nat.Coprime]
  have hd2 : Nat.gcd 2 q ∣ 2 := Nat.gcd_dvd_left 2 q
  have hle : Nat.gcd 2 q ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hpos : 0 < Nat.gcd 2 q := Nat.gcd_pos_of_pos_left q (by decide)
  by_contra hne
  have hg2 : Nat.gcd 2 q = 2 := by omega
  have h2q : 2 ∣ q := by rw [← hg2]; exact Nat.gcd_dvd_right 2 q
  omega

private theorem general_q_constant_ascent_carry_lift {q c k r A va : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hcodd : c % 2 = 1) (hk : 1 ≤ k) (hr : r < k)
    (hva1 : 1 ≤ va) (hva_lt : 2 ^ va < q)
    (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0)
    (hrun : ∀ t < A, v ((r + t) % k) = va) :
    let da := q - 2 ^ va
    2 ^ (va * A) * (da * x ((r + A) % k) + c) = q ^ A * (da * x r + c) ∧
    2 ^ (va * A + 1) ∣ (da * x r + c) ∧
    2 ^ (va * A + 1) ≤ da * x r + c := by
  intro da
  have hind : ∀ n, n ≤ A →
      2 ^ (va * n) * (da * x ((r + n) % k) + c) = q ^ n * (da * x r + c) := by
    intro n
    induction n with
    | zero => intro _; simp [Nat.mod_eq_of_lt hr]
    | succ n ih =>
      intro hnA
      have hprev := ih (by omega)
      set j := (r + n) % k
      have hj : j < k := Nat.mod_lt _ (by omega)
      have hstep := (hch.2 j hj).2
      rw [hrun n (by omega)] at hstep
      have hnext : (r + (n + 1)) % k = (j + 1) % k := by
        calc (r + (n + 1)) % k = (r + n + 1) % k := by rw [show r + (n + 1) = r + n + 1 by omega]
          _ = ((r + n) % k + 1 % k) % k := Nat.add_mod _ _ _
          _ = (j % k + 1 % k) % k := by rw [Nat.mod_eq_of_lt hj]
          _ = (j + 1) % k := (Nat.add_mod j 1 k).symm
      have hxnext : x ((j + 1) % k) = x (j + 1) := by
        by_cases hjl : j + 1 = k
        · rw [hjl, Nat.mod_self, hcyc]
        · rw [Nat.mod_eq_of_lt (by omega)]
      have h1step : 2 ^ va * (da * x ((r + (n + 1)) % k) + c) = q * (da * x j + c) := by
        rw [hnext, hxnext]
        have hda_add : da + 2 ^ va = q := Nat.sub_add_cancel (le_of_lt hva_lt)
        calc 2 ^ va * (da * x (j + 1) + c)
            = da * (2 ^ va * x (j + 1)) + 2 ^ va * c := by ring
          _ = da * (q * x j + c) + 2 ^ va * c := by rw [hstep]
          _ = q * (da * x j) + (da + 2 ^ va) * c := by ring
          _ = q * (da * x j + c) := by rw [hda_add]; ring
      calc 2 ^ (va * (n + 1)) * (da * x ((r + (n + 1)) % k) + c)
          = 2 ^ (va * n) * (2 ^ va * (da * x ((r + (n + 1)) % k) + c)) := by
              rw [show va * (n + 1) = va * n + va by ring, pow_add]; ring
        _ = 2 ^ (va * n) * (q * (da * x j + c)) := by rw [h1step]
        _ = q * (2 ^ (va * n) * (da * x j + c)) := by ring
        _ = q * (q ^ n * (da * x r + c)) := by rw [hprev]
        _ = q ^ (n + 1) * (da * x r + c) := by rw [pow_succ]; ring
  have heqA := hind A le_rfl
  have hoddA : x ((r + A) % k) % 2 = 1 :=
    (hch.1 ((r + A) % k) (le_of_lt (Nat.mod_lt _ (by omega)))).2
  have h2va_even : 2 ^ va % 2 = 0 := by
    rw [show va = (va - 1) + 1 by omega, pow_succ]; omega
  have hda_odd : da % 2 = 1 := by dsimp only [da]; omega
  have hevenA : (da * x ((r + A) % k) + c) % 2 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, hda_odd, hoddA, hcodd]
  obtain ⟨t, ht⟩ : 2 ∣ (da * x ((r + A) % k) + c) := ⟨(da * x ((r + A) % k) + c) / 2, by omega⟩
  have hdvd_prod : 2 ^ (va * A + 1) ∣ q ^ A * (da * x r + c) := by
    refine ⟨t, ?_⟩
    calc q ^ A * (da * x r + c)
        = 2 ^ (va * A) * (da * x ((r + A) % k) + c) := heqA.symm
      _ = 2 ^ (va * A) * (2 * t) := by rw [ht]
      _ = 2 ^ (va * A + 1) * t := by rw [pow_succ]; ring
  have hcop : Nat.Coprime (2 ^ (va * A + 1)) (q ^ A) := (odd_coprime_two_53 hqodd).pow _ _
  have hdvd : 2 ^ (va * A + 1) ∣ (da * x r + c) := hcop.dvd_of_dvd_mul_left hdvd_prod
  have hpos : 0 < da * x r + c := by omega
  exact ⟨heqA, hdvd, Nat.le_of_dvd hpos hdvd⟩

/-- **Theorem 3 (Universal All-`m` Constant-Ascent Carry-Lift, Global Minimum Valley-Rigidity,
All-`m` Minimum-Ascent Super-Exponential `2^{A_min}`-Lock, & Universal Peak-Height Floor)**:
1. **All-Odd-`q` Constant-Ascent `2`-Adic Carry-Lift (`∀ q, c` odd, `∀ v_a ≥ 1` with `2 ^ v_a < q`)**:
   Any `A` consecutive shifts equal to `v_a` starting at `r < k` satisfy
   `2 ^ (v_a * A) * (d_a * x ((r + A) % k) + c) = q ^ A * (d_a * x r + c)` and
   `2 ^ (v_a * A + 1) ∣ (d_a * x r + c)` (`2 ^ (v_a * A + 1) ≤ d_a * x r + c`).
2. **Global Minimum Valley-Rigidity (`3x + c`, `∀ m ≥ 1`, `∀ i < k, c < x i`)**:
   Every global minimum `r_min < k` of `x` is AUTOMATICALLY a local valley (`v r_min = 1 ∧ 2 ≤ v ((r_min + k - 1) % k)`).
3. **All-`m` Minimum-Ascent Super-Exponential `2^{A_min}`-Lock (`3x + 1`, `∀ m ≥ 1`, ARBITRARY `k, B, d_j`)**:
   If every local valley starts an ascent run of length `≥ A_min` (`1 ≤ A_min`), then:
   - `∀ i < k, 2 ^ (A_min + 1) - 1 ≤ x i`,
   - **`(2 ^ A_min - 1) * (2 ^ S - 3 ^ k) < m * 2 ^ S`** (completely independent of `k` and `B`!),
   - Depth-`1` upper-strip kill: `2 * 3 ^ k < 2 ^ S → 2 ^ A_min - 1 < 2 * m`!
4. **Universal Peak-Height Floor (`3x + 1`, `∀ m ≥ 1`)**:
   Any single ascent run of length `A` forces **`2 * 3 ^ A - 1 ≤ x ((r + A) % k)`**! -/
theorem universal_all_m_valley_carry_lift_global_minimum_valley_rigidity_and_min_ascent_lock
    {q c k : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hcodd : c % 2 = 1) (hk : 1 ≤ k)
    (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0) :
    (∀ r A va, r < k → 1 ≤ va → 2 ^ va < q → (∀ t < A, v ((r + t) % k) = va) →
      let da := q - 2 ^ va
      2 ^ (va * A) * (da * x ((r + A) % k) + c) = q ^ A * (da * x r + c) ∧
      2 ^ (va * A + 1) ∣ (da * x r + c) ∧
      2 ^ (va * A + 1) ≤ da * x r + c) ∧
    (q = 3 → (∀ i < k, c < x i) →
      ∃ r < k, (∀ i < k, x r ≤ x i) ∧ v r = 1 ∧ 2 ≤ v ((r + k - 1) % k)) ∧
    (q = 3 → c = 1 → (∀ i < k, 1 < x i) →
      (∀ A_min, 1 ≤ A_min →
        (∀ r < k, v r = 1 → 2 ≤ v ((r + k - 1) % k) → ∀ t < A_min, v ((r + t) % k) = 1) →
        let S := qShiftSum v k
        let m := cyclicValleyCount 3 v k
        (∀ i < k, 2 ^ (A_min + 1) - 1 ≤ x i) ∧
        (2 ^ A_min - 1) * (2 ^ S - 3 ^ k) < m * 2 ^ S ∧
        (2 * 3 ^ k < 2 ^ S → 2 ^ A_min - 1 < 2 * m)) ∧
      (∀ r A, r < k → (∀ t < A, v ((r + t) % k) = 1) → 2 * 3 ^ A - 1 ≤ x ((r + A) % k))) := by
  refine ⟨fun r A va hr hva1 hva_lt hrun =>
    general_q_constant_ascent_carry_lift hqodd hcodd hk hr hva1 hva_lt hch hcyc hrun, ?_, ?_⟩
  · intro hqeq hgtc
    subst hqeq
    obtain ⟨r, hr, hmin⟩ := exists_argmin_lt_53 x k hk
    have hvr_ge1 : 1 ≤ v r := (hch.2 r hr).1
    have hvr1 : v r = 1 := by
      by_contra hne
      have hge2 : 2 ≤ v r := by omega
      have hpow : 4 ≤ 2 ^ v r := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ v r := Nat.pow_le_pow_right (by decide) hge2
      have hstep := (hch.2 r hr).2
      have hxr_next : x r ≤ x (r + 1) := by
        by_cases hrl : r + 1 = k
        · rw [hrl, hcyc]; exact hmin 0 hk
        · exact hmin (r + 1) (by omega)
      have h4 : 4 * x (r + 1) ≤ 2 ^ v r * x (r + 1) := Nat.mul_le_mul_right _ hpow
      have hcr := hgtc r hr
      omega
    have hprev_ge2 : 2 ≤ v ((r + k - 1) % k) := by
      set p := (r + k - 1) % k
      have hp : p < k := Nat.mod_lt _ (by omega)
      have hvp_ge1 : 1 ≤ v p := (hch.2 p hp).1
      by_contra hlt2
      have hvp1 : v p = 1 := by omega
      have hstep := (hch.2 p hp).2
      rw [hvp1, pow_one] at hstep
      have hnext_eq : x (p + 1) = x r := by
        by_cases hr0 : r = 0
        · subst hr0
          have hp_eq : p = k - 1 := by dsimp only [p]; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [hp_eq, show k - 1 + 1 = k by omega, hcyc]
        · have hp_eq : p = r - 1 := by
            dsimp only [p]
            rw [show r + k - 1 = (r - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hp_eq, show r - 1 + 1 = r by omega]
      rw [hnext_eq] at hstep
      have hminp := hmin p hp
      have hcp := hgtc p hp
      omega
    exact ⟨r, hr, hmin, hvr1, hprev_ge2⟩
  · intro hqeq hceq hgt1
    subst hqeq hceq
    constructor
    · intro Amin hAmin hval_run S m
      -- Find global minimum r_min, which is automatically a local valley!
      obtain ⟨r_min, hr_min, hmin⟩ := exists_argmin_lt_53 x k hk
      have hvr_ge1 : 1 ≤ v r_min := (hch.2 r_min hr_min).1
      have hvr1 : v r_min = 1 := by
        by_contra hne
        have hge2 : 2 ≤ v r_min := by omega
        have hpow : 4 ≤ 2 ^ v r_min := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ v r_min := Nat.pow_le_pow_right (by decide) hge2
        have hstep := (hch.2 r_min hr_min).2
        have hxr_next : x r_min ≤ x (r_min + 1) := by
          by_cases hrl : r_min + 1 = k
          · rw [hrl, hcyc]; exact hmin 0 hk
          · exact hmin (r_min + 1) (by omega)
        have h4 : 4 * x (r_min + 1) ≤ 2 ^ v r_min * x (r_min + 1) := Nat.mul_le_mul_right _ hpow
        have h1r := hgt1 r_min hr_min
        omega
      have hprev_ge2 : 2 ≤ v ((r_min + k - 1) % k) := by
        set p := (r_min + k - 1) % k
        have hp : p < k := Nat.mod_lt _ (by omega)
        have hvp_ge1 : 1 ≤ v p := (hch.2 p hp).1
        by_contra hlt2
        have hvp1 : v p = 1 := by omega
        have hstep := (hch.2 p hp).2
        rw [hvp1, pow_one] at hstep
        have hnext_eq : x (p + 1) = x r_min := by
          by_cases hr0 : r_min = 0
          · subst hr0
            have hp_eq : p = k - 1 := by dsimp only [p]; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            rw [hp_eq, show k - 1 + 1 = k by omega, hcyc]
          · have hp_eq : p = r_min - 1 := by
              dsimp only [p]
              rw [show r_min + k - 1 = (r_min - 1) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hp_eq, show r_min - 1 + 1 = r_min by omega]
        rw [hnext_eq] at hstep
        have hminp := hmin p hp
        have h1p := hgt1 p hp
        omega
      have hrun := hval_run r_min hr_min hvr1 hprev_ge2
      have hlift := general_q_constant_ascent_carry_lift (q := 3) (c := 1) (k := k) (r := r_min)
        (A := Amin) (va := 1) (by decide) (by decide) hk hr_min (by decide) (by decide) hch hcyc hrun
      have hfloor_r : 2 ^ (Amin + 1) - 1 ≤ x r_min := by
        have h1 := hlift.2.2
        have hd1 : 3 - 2 ^ 1 = 1 := by decide
        rw [hd1, one_mul, one_mul] at h1
        omega
      have hfloor_all : ∀ i < k, 2 ^ (Amin + 1) - 1 ≤ x i :=
        fun i hi => le_trans hfloor_r (hmin i hi)
      have hm_ge1 : 1 ≤ m :=
        (collatz_all_k_m_valley_one_valley_one_descent_and_all_descent_exclusions hk hch hcyc hgt1).1
      have hm_thm := (universal_m_valley_ascent_independent_cycle_bound_proximity_and_zero_valley_collapse
        (q := 3) (v₀ := 1) (c := 1) (k := k) (x := x) (v := v)
        (by decide) (by decide) (by decide) (by decide) (by decide) hk).1 hch hcyc
      have hltD : 3 ^ k < 2 ^ S := hm_thm.1
      have hprox := (hm_thm.2.2.1 (2 ^ (Amin + 1) - 1) hfloor_all).2.1 hm_ge1
      have hlock : (2 ^ Amin - 1) * (2 ^ S - 3 ^ k) < m * 2 ^ S := by
        have hd1 : 3 - 2 ^ 1 = 1 := by decide
        have hd2 : 2 ^ (1 + 1) - 3 = 1 := by decide
        have h21 : 2 ^ 1 = 2 := by decide
        have h2A : 2 ^ (Amin + 1) = 2 * 2 ^ Amin := by rw [pow_succ]; ring
        have h2A_ge2 : 2 ≤ 2 ^ Amin := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ Amin := Nat.pow_le_pow_right (by decide) hAmin
        have hcoef : 2 ^ (Amin + 1) - 1 - 1 = 2 * (2 ^ Amin - 1) := by omega
        rw [hd1, hd2, h21, one_mul, one_mul, one_mul, hcoef] at hprox
        have hL : 2 * (2 ^ Amin - 1) * (2 ^ qShiftSum v k - 3 ^ k) =
            2 * ((2 ^ Amin - 1) * (2 ^ S - 3 ^ k)) := by dsimp only [S]; ring
        have hR : 2 * cyclicValleyCount 3 v k * 2 ^ qShiftSum v k = 2 * (m * 2 ^ S) := by
          dsimp only [S, m]; ring
        rw [hL, hR] at hprox
        omega
      refine ⟨hfloor_all, hlock, ?_⟩
      intro hstrip
      have hhalf : 2 ^ S < 2 * (2 ^ S - 3 ^ k) := by
        have h1 : 2 * (2 ^ S - 3 ^ k) + 2 * 3 ^ k = 2 * 2 ^ S := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
        omega
      have h2A_pos : 0 < 2 ^ Amin - 1 := by
        have : 2 ≤ 2 ^ Amin := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ Amin := Nat.pow_le_pow_right (by decide) hAmin
        omega
      have h1 : (2 ^ Amin - 1) * 2 ^ S < 2 * ((2 ^ Amin - 1) * (2 ^ S - 3 ^ k)) := by
        calc (2 ^ Amin - 1) * 2 ^ S
            < (2 ^ Amin - 1) * (2 * (2 ^ S - 3 ^ k)) := Nat.mul_lt_mul_of_pos_left hhalf h2A_pos
          _ = 2 * ((2 ^ Amin - 1) * (2 ^ S - 3 ^ k)) := by ring
      have h2 : 2 * ((2 ^ Amin - 1) * (2 ^ S - 3 ^ k)) < (2 * m) * 2 ^ S := by
        calc 2 * ((2 ^ Amin - 1) * (2 ^ S - 3 ^ k))
            < 2 * (m * 2 ^ S) := Nat.mul_lt_mul_of_pos_left hlock (by decide)
          _ = (2 * m) * 2 ^ S := by ring
      exact Nat.lt_of_mul_lt_mul_right (lt_trans h1 h2)
    · intro r A hr hrun
      have hlift := general_q_constant_ascent_carry_lift (q := 3) (c := 1) (k := k) (r := r)
        (A := A) (va := 1) (by decide) (by decide) hk hr (by decide) (by decide) hch hcyc hrun
      have hd1 : 3 - 2 ^ 1 = 1 := by decide
      have heq := hlift.1
      have hle := hlift.2.2
      rw [hd1, one_mul, one_mul, one_mul] at heq
      rw [hd1, one_mul, one_mul] at hle
      have hmul : 2 ^ A * (2 * 3 ^ A) ≤ 2 ^ A * (x ((r + A) % k) + 1) := by
        rw [heq]
        calc 2 ^ A * (2 * 3 ^ A) = 3 ^ A * 2 ^ (A + 1) := by rw [pow_succ]; ring
          _ ≤ 3 ^ A * (x r + 1) := Nat.mul_le_mul_left _ hle
      have h23 : 2 * 3 ^ A ≤ x ((r + A) % k) + 1 := Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
      omega

/-! ## §4. Universal All-Odd-`q` Generalized `1`-Valley Unimodal Coupling & Carry-Lift -/

private theorem two_pow_lt_or_gt_odd_53 {q e : ℕ} (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) :
    2 ^ e < q ∨ q < 2 ^ e := by
  have hne : 2 ^ e ≠ q := by
    cases e with
    | zero => simp; omega
    | succ e =>
      intro h
      have heven : 2 ^ (e + 1) % 2 = 0 := by rw [pow_succ]; omega
      omega
  omega

private theorem countPrefix_other_false_53 (f : ℕ → Bool) {n : ℕ}
    (h1 : countPrefix f n = 1) (h0 : 1 ≤ n) (hf0 : f 0 = true) :
    ∀ i, 0 < i → i < n → f i = false := by
  have hsplit : countPrefix f n = 1 + sumPrefix53 (fun j => if f (1 + j) then 1 else 0) (n - 1) := by
    rw [countPrefix_eq_sumPrefix53]
    have h := sumPrefix53_add (fun i => if f i then 1 else 0) 1 (n - 1)
    rw [show 1 + (n - 1) = n by omega] at h
    simp only [sumPrefix53, Nat.zero_add, hf0, ↓reduceIte] at h
    exact h
  have hzero : sumPrefix53 (fun j => if f (1 + j) then 1 else 0) (n - 1) = 0 := by omega
  have hterm0 : ∀ m, sumPrefix53 (fun j => if f (1 + j) then 1 else 0) m = 0 →
      ∀ j < m, f (1 + j) = false := by
    intro m
    induction m with
    | zero => intro _ j hj; omega
    | succ m ih =>
      intro hz j hj
      simp only [sumPrefix53] at hz
      by_cases hjm : j = m
      · subst hjm
        cases hfm : f (1 + j)
        · rfl
        · simp only [hfm, ↓reduceIte] at hz; omega
      · exact ih (by omega) j (by omega)
  intro i hi0 hin
  have := hterm0 (n - 1) hzero (i - 1) (by omega)
  rwa [show 1 + (i - 1) = i by omega] at this

private theorem exists_min_pred_53 (P : ℕ → Prop) [DecidablePred P] :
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
      have hin : i = n := by by_contra hne; exact hprev ⟨i, by omega, hPi⟩
      subst hin
      exact ⟨i, Nat.lt_succ_self i, hPi, fun j hj hPj => hprev ⟨j, hj, hPj⟩⟩

private theorem one_valley_structure_general_q {q v₀ k : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hlo : 2 ^ v₀ < q) (hhi : q < 2 ^ (v₀ + 1))
    (hk : 1 ≤ k) (hm1 : cyclicValleyCount q v k = 1) :
    ∃ r < k, ∃ A B,
      1 ≤ A ∧ 1 ≤ B ∧ A + B = k ∧
      (∀ i < A, 2 ^ rotSeq v k r i < q) ∧
      (∀ i, A ≤ i → i < k → q < 2 ^ rotSeq v k r i) := by
  obtain ⟨r, hr, hval_r⟩ := exists_of_countPrefix_pos_53
    (fun i => decide (2 ^ v i < q ∧ q < 2 ^ v ((i + k - 1) % k))) k
    (by unfold cyclicValleyCount at hm1; omega)
  simp only [decide_eq_true_eq] at hval_r
  set v' := rotSeq v k r
  have hv'0 : 2 ^ v' 0 < q := by
    simpa [v', rotSeq, Nat.add_zero, Nat.mod_eq_of_lt hr] using hval_r.1
  have hv'_last : q < 2 ^ v' (k - 1) := by
    have hmod : (r + (k - 1)) % k = (r + k - 1) % k := by rw [show r + (k - 1) = r + k - 1 by omega]
    simpa [v', rotSeq, hmod] using hval_r.2
  have hm1' : cyclicValleyCount q v' k = 1 := by
    have hrot := (universal_general_shift_exact_flux_conservation_and_cyclic_run_symmetry
      (q := q) (v₀ := v₀) (k := k) (r := r) (a := 0) (v := v)
      hqodd hq3 hk hr hlo hhi).2.1.1
    rw [hrot, hm1]
  have hf0 : decide (2 ^ v' 0 < q ∧ q < 2 ^ v' ((0 + k - 1) % k)) = true := by
    have hmod0 : (0 + k - 1) % k = k - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod0, decide_eq_true_eq]; exact ⟨hv'0, hv'_last⟩
  have hno_other := countPrefix_other_false_53
    (fun i => decide (2 ^ v' i < q ∧ q < 2 ^ v' ((i + k - 1) % k))) hm1' hk hf0
  have hstep_des : ∀ i, i + 1 < k → q < 2 ^ v' i → q < 2 ^ v' (i + 1) := by
    intro i hi hgi
    have hfalse := hno_other (i + 1) (by omega) hi
    have hmod : (i + 1 + k - 1) % k = i := by
      rw [show i + 1 + k - 1 = i + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, decide_eq_false_iff_not] at hfalse
    rcases two_pow_lt_or_gt_odd_53 (e := v' (i + 1)) hqodd hq3 with hlt | hgt
    · exact False.elim (hfalse ⟨hlt, hgi⟩)
    · exact hgt
  obtain ⟨A, hA_lt, hA_des, hA_min⟩ :=
    exists_min_pred_53 (fun i => q < 2 ^ v' i) k ⟨k - 1, by omega, hv'_last⟩
  have hA1 : 1 ≤ A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    rw [hA0] at hA_des; omega
  have hall_des : ∀ d, A + d < k → q < 2 ^ v' (A + d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hA_des
    | succ d ih =>
      intro hlt
      rw [show A + (d + 1) = (A + d) + 1 by omega]
      exact hstep_des (A + d) (by omega) (ih (by omega))
  refine ⟨r, hr, A, k - A, hA1, by omega, by omega, ?_, ?_⟩
  · intro i hiA
    have hnot := hA_min i hiA
    rcases two_pow_lt_or_gt_odd_53 (e := v' i) hqodd hq3 with hlt | hgt
    · exact hlt
    · exact False.elim (hnot hgt)
  · intro i hiA hik
    have := hall_des (i - A) (by omega)
    rwa [show A + (i - A) = i by omega] at this

private theorem one_valley_exact_ascFlux_general_q {q A B : ℕ} {v' : ℕ → ℕ}
    (hasc : ∀ i < A, 2 ^ v' i < q) (hdes : ∀ i, A ≤ i → i < A + B → q < 2 ^ v' i) :
    ascFlux q v' (A + B) (A + B) + q * (2 ^ qShiftSum v' A * q ^ B) = q * q ^ (A + B) := by
  have hpre : ∀ n, n ≤ A → ascFlux q v' (A + B) n + q * stepW q v' (A + B) n = q * q ^ (A + B) := by
    intro n
    induction n with
    | zero => intro _; simp [ascFlux, stepW, qShiftSum]
    | succ n ih =>
      intro hnA
      have hprev := ih (by omega)
      have hlt := hasc n (by omega)
      have hrec := stepW_recurrence_53 (q := q) (v := v') (k := A + B) (i := n) (by omega)
      simp only [ascFlux, hlt, ↓reduceIte]
      have hsub : (q - 2 ^ v' n) * stepW q v' (A + B) n + 2 ^ v' n * stepW q v' (A + B) n =
          q * stepW q v' (A + B) n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlt)]
      omega
  have hpost : ∀ d, d ≤ B → ascFlux q v' (A + B) (A + d) = ascFlux q v' (A + B) A := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hdB
      rw [show A + (d + 1) = (A + d) + 1 by omega]
      simp only [ascFlux]
      have hgt := hdes (A + d) (by omega) (by omega)
      have hnot : ¬ (2 ^ v' (A + d) < q) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_zero]
      exact ih (by omega)
  have hA := hpre A le_rfl
  rw [hpost B le_rfl]
  have hWA : stepW q v' (A + B) A = 2 ^ qShiftSum v' A * q ^ B := by
    simp [stepW, show A + B - A = B by omega]
  rw [hWA] at hA
  exact hA

/-- **Theorem 4 (Universal All-Odd-`q` Generalized `1`-Valley Unimodal Coupling & Constant-Ascent Carry-Lift)**:
For ALL odd `q ≥ 3` (`2 ^ v₀ < q < 2 ^ (v₀ + 1)`, `d₁ := q - 2 ^ v₀`, `d₂ := 2 ^ (v₀ + 1) - q`),
ALL `c ≥ 1`, ALL `k ≥ 1`, `CyclePlusChain q c x v k`, `x k = x 0`, and `cyclicValleyCount q v k = 1`:
Rotating to the unique valley `r < k` yields `A ≥ 1` arbitrary ascents (`2 ^ v' i < q`, total shift `S_A`)
followed by `B ≥ 1` arbitrary descents (`q < 2 ^ v' i`, `A + B = k`), with:
1. Exact unimodal ascent flux **`ascFlux q v' k k + q * (2 ^ S_A * q ^ B) = q * q ^ k`**,
2. Exact general-`q` cycle-numerator ceiling
   **`d₁ * d₂ * cycNum q v' k + 2 ^ v₀ * (2 ^ S_A * q ^ B) ≤ 2 ^ v₀ * q ^ k + d₁ * (2 ^ S - q ^ k)`**,
3. Exact general-`q` coupled valley ceiling
   **`d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) + c * 2 ^ v₀ * (2 ^ S_A * q ^ B) ≤ c * 2 ^ v₀ * q ^ k`**,
4. Whenever `c` is odd and all `A` ascents equal a constant `v_a ≥ 1` (`d_a := q - 2 ^ v_a`):
   **`2 ^ (v_a * A + 1) ∣ (d_a * x r + c)`**! -/
theorem universal_all_odd_q_generalized_one_valley_unimodal_coupling_and_carry_lift
    {q v₀ c k : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hlo : 2 ^ v₀ < q) (hhi : q < 2 ^ (v₀ + 1))
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0)
    (hm1 : cyclicValleyCount q v k = 1) :
    let S := qShiftSum v k
    let d₁ := q - 2 ^ v₀
    let d₂ := 2 ^ (v₀ + 1) - q
    ∃ r < k, ∃ A B,
      1 ≤ A ∧ 1 ≤ B ∧ A + B = k ∧
      (∀ i < A, 2 ^ rotSeq v k r i < q) ∧
      (∀ i, A ≤ i → i < k → q < 2 ^ rotSeq v k r i) ∧
      (let S_A := qShiftSum (rotSeq v k r) A
       ascFlux q (rotSeq v k r) k k + q * (2 ^ S_A * q ^ B) = q * q ^ k ∧
       d₁ * d₂ * cycNum q (rotSeq v k r) k + 2 ^ v₀ * (2 ^ S_A * q ^ B) ≤
         2 ^ v₀ * q ^ k + d₁ * (2 ^ S - q ^ k) ∧
       d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) + c * 2 ^ v₀ * (2 ^ S_A * q ^ B) ≤
         c * 2 ^ v₀ * q ^ k) ∧
      (c % 2 = 1 → ∀ va, 1 ≤ va → (∀ i < A, rotSeq v k r i = va) →
        2 ^ (va * A + 1) ∣ ((q - 2 ^ va) * x r + c)) := by
  intro S d₁ d₂
  obtain ⟨r, hr, A, B, hA1, hB1, hAB, hasc, hdes⟩ :=
    one_valley_structure_general_q hqodd hq3 hlo hhi hk hm1
  set v' := rotSeq v k r
  have hS' : qShiftSum v' k = S := qShiftSum_rot_full_53 hr
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc
  have hltD : q ^ k < 2 ^ S := hfund0.1
  have hfund' : (2 ^ S - q ^ k) * x r = c * cycNum q v' k := hfund0.2 r hr
  have hascFlux : ascFlux q v' k k + q * (2 ^ qShiftSum v' A * q ^ B) = q * q ^ k := by
    have hdes' : ∀ i, A ≤ i → i < A + B → q < 2 ^ v' i := by rwa [hAB]
    have h := one_valley_exact_ascFlux_general_q (v' := v') hasc hdes'
    rwa [hAB] at h
  have hthm1 := universal_general_shift_exact_flux_conservation_and_cyclic_run_symmetry
    (q := q) (v₀ := v₀) (k := k) (r := 0) (a := 0) (v := v') hqodd hq3 hk (by omega) hlo hhi
  have hcouple := hthm1.2.2.1 (by rwa [hS'])
  rw [hS'] at hcouple
  have hcyc_le :
      d₁ * d₂ * cycNum q v' k + 2 ^ v₀ * (2 ^ qShiftSum v' A * q ^ B) ≤
        2 ^ v₀ * q ^ k + d₁ * (2 ^ S - q ^ k) := by
    have hqle : q * (d₁ * d₂ * cycNum q v' k + 2 ^ v₀ * (2 ^ qShiftSum v' A * q ^ B)) ≤
        q * (2 ^ v₀ * q ^ k + d₁ * (2 ^ S - q ^ k)) := by
      have h1 : q * (d₁ * d₂ * cycNum q v' k + 2 ^ v₀ * (2 ^ qShiftSum v' A * q ^ B)) =
          d₁ * d₂ * q * cycNum q v' k + 2 ^ v₀ * (q * (2 ^ qShiftSum v' A * q ^ B)) := by ring
      have h2 : q * (2 ^ v₀ * q ^ k + d₁ * (2 ^ S - q ^ k)) =
          2 ^ v₀ * (q * q ^ k) + d₁ * q * (2 ^ S - q ^ k) := by ring
      have h3 := congrArg (fun z => 2 ^ v₀ * z) hascFlux
      rw [Nat.mul_add] at h3
      rw [h1, h2]
      dsimp only [d₁, d₂] at hcouple ⊢
      linarith
    exact Nat.le_of_mul_le_mul_left hqle (by omega)
  have hval_le :
      d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) + c * 2 ^ v₀ * (2 ^ qShiftSum v' A * q ^ B) ≤
        c * 2 ^ v₀ * q ^ k := by
    have hcmul :
        d₁ * d₂ * ((2 ^ S - q ^ k) * x r) + c * 2 ^ v₀ * (2 ^ qShiftSum v' A * q ^ B) ≤
          c * 2 ^ v₀ * q ^ k + c * d₁ * (2 ^ S - q ^ k) := by
      calc d₁ * d₂ * ((2 ^ S - q ^ k) * x r) + c * 2 ^ v₀ * (2 ^ qShiftSum v' A * q ^ B)
          = d₁ * d₂ * (c * cycNum q v' k) + c * 2 ^ v₀ * (2 ^ qShiftSum v' A * q ^ B) := by
              rw [hfund']
        _ = c * (d₁ * d₂ * cycNum q v' k + 2 ^ v₀ * (2 ^ qShiftSum v' A * q ^ B)) := by ring
        _ ≤ c * (2 ^ v₀ * q ^ k + d₁ * (2 ^ S - q ^ k)) := Nat.mul_le_mul_left c hcyc_le
        _ = c * 2 ^ v₀ * q ^ k + c * d₁ * (2 ^ S - q ^ k) := by ring
    by_cases hcle : c ≤ d₂ * x r
    · have h1 : d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) + c * d₁ * (2 ^ S - q ^ k) =
          d₁ * d₂ * ((2 ^ S - q ^ k) * x r) := by
        calc d₁ * (d₂ * x r - c) * (2 ^ S - q ^ k) + c * d₁ * (2 ^ S - q ^ k)
            = d₁ * ((d₂ * x r - c) + c) * (2 ^ S - q ^ k) := by ring
          _ = d₁ * (d₂ * x r) * (2 ^ S - q ^ k) := by rw [Nat.sub_add_cancel hcle]
          _ = d₁ * d₂ * ((2 ^ S - q ^ k) * x r) := by ring
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega), mul_zero, zero_mul, Nat.zero_add]
      have h2q : 2 ^ qShiftSum v' A ≤ q ^ A := by
        suffices h : ∀ n, n ≤ A → 2 ^ qShiftSum v' n ≤ q ^ n by exact h A le_rfl
        intro n
        induction n with
        | zero => intro _; simp [qShiftSum]
        | succ n ih =>
          intro hnA
          have h1 := ih (by omega)
          have h2 : 2 ^ v' n ≤ q := le_of_lt (hasc n (by omega))
          simp only [qShiftSum, pow_add, pow_succ]
          exact Nat.mul_le_mul h1 h2
      calc c * 2 ^ v₀ * (2 ^ qShiftSum v' A * q ^ B)
          = (c * 2 ^ v₀ * q ^ B) * 2 ^ qShiftSum v' A := by ring
        _ ≤ (c * 2 ^ v₀ * q ^ B) * q ^ A := Nat.mul_le_mul_left _ h2q
        _ = c * 2 ^ v₀ * q ^ (A + B) := by rw [pow_add]; ring
        _ = c * 2 ^ v₀ * q ^ k := by rw [hAB]
  refine ⟨r, hr, A, B, hA1, hB1, hAB, hasc, hdes, ⟨hascFlux, hcyc_le, hval_le⟩, ?_⟩
  intro hcodd va hva1 hconst
  have hva_lt : 2 ^ va < q := by
    have h0 := hasc 0 (by omega)
    dsimp only [v'] at h0
    rwa [hconst 0 (by omega)] at h0
  have hrun : ∀ t < A, v ((r + t) % k) = va := fun t ht => hconst t ht
  exact (general_q_constant_ascent_carry_lift hqodd hcodd hk hr hva1 hva_lt hch hcyc hrun).2.1

/-! ## §5. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Theorem 5 (Mandatory Triple Falsification of All-`(r, m)` Block-Spectrum Ceilings, `r = 3`
Triple-Spectrum Ceilings, General-`q` Constant-Ascent Carry-Lifts, and General-`q` `1`-Valley
Unimodal Coupling across `3x + 1`, `3x - 1`, `5x - 1`, ALL THREE Genuine Positive `5x + 1` Cycles,
and Affine `3x + 5` / `3x + 13`)**:
Certifies with `0` non-standard assumptions (`decide`) that:
1. **`q x - c` `r = 1, 2, 3` Exact Block-Ascent Ceilings**: `3x - 1 {1}` (`r = 1: 6 = 6`),
   `5x - 1 {1}` (`r = 1: 20 = 20`), `3x - 1 {5, 7}` (`r = 2: 120 ≤ 144`), and
   `3x - 1 {17..91}` (`r = 3: 43,368 ≤ 157,464`, `minCycNum 3 3 = 19`)!
2. **`r = 3` Triple-Spectrum Ceilings**: `3x + 5 {23, 37, 29}` (`T_5 = 3: 2,980 ≤ 4,320`) and
   `3x + 13 {319, 485, 367, 557, 421}` (`T_5 = 4: 94,276 ≤ 119,808`)!
3. **General-`q` Constant-Ascent Carry-Lifts & Unimodal `1`-Valley Couplings (`4` Cycles)**:
   - `3x + 5 {23, 37, 29}` (`2^2 ∣ 28`, LITERAL EQUALITY `270 = 270`!),
   - ALL THREE genuine positive `5x + 1` `1`-valley cycles:
     * `{1, 3}` (`2^2 = 4 ∣ 4`, unimodal `54 ≤ 100`),
     * `{13, 33, 83}` (`2^3 = 8 ∣ 40`, unimodal `194 ≤ 500`),
     * `{17, 43, 27}` (`2^2 = 4 ∣ 52`, unimodal `350 ≤ 500`)! -/
theorem falsification_all_r_m_block_spectrum_all_m_carry_lift_and_general_q_one_valley_triple_witnesses :
    -- (1) q x - c r = 1, 2, 3 exact block-ascent ceilings
    (((2 : ℕ) ^ 1 * 1 = 3 * 1 - 1 ∧ (3 : ℕ) * (1 * 1 + 1 * 1) * (3 ^ 1 - 2 ^ 1) = 1 * 2 * 3 ^ 1) ∧
     ((2 : ℕ) ^ 2 * 1 = 5 * 1 - 1 ∧ (5 : ℕ) * (3 * 1 + 1 * 1) * (5 ^ 1 - 2 ^ 2) = 1 * 4 * 5 ^ 1) ∧
     ((2 : ℕ) ^ 1 * 7 = 3 * 5 - 1 ∧ (2 : ℕ) ^ 2 * 5 = 3 * 7 - 1 ∧
        (3 : ℕ) * (7 * 5 + 5 * 1) * (3 ^ 2 - 2 ^ 3) ≤ 1 * 16 * 3 ^ 2) ∧
     ((2 : ℕ) ^ 1 * 25 = 3 * 17 - 1 ∧ (2 : ℕ) ^ 1 * 37 = 3 * 25 - 1 ∧
        (2 : ℕ) ^ 1 * 55 = 3 * 37 - 1 ∧ (2 : ℕ) ^ 2 * 41 = 3 * 55 - 1 ∧
        (2 : ℕ) ^ 1 * 61 = 3 * 41 - 1 ∧ (2 : ℕ) ^ 1 * 91 = 3 * 61 - 1 ∧
        (2 : ℕ) ^ 4 * 17 = 3 * 91 - 1 ∧
        (3 : ℕ) * (5 * 17 + 19 * 1) * (3 ^ 7 - 2 ^ 11) ≤ 1 * 72 * 3 ^ 7)) ∧
    -- (2) r = 3 triple-spectrum ceilings on 3x + 5 {23..29} & 3x + 13 {319..421}
    (((2 : ℕ) ^ 1 * 37 = 3 * 23 + 5 ∧ (2 : ℕ) ^ 2 * 29 = 3 * 37 + 5 ∧ (2 : ℕ) ^ 2 * 23 = 3 * 29 + 5 ∧
        (2 : ℕ) * (11 * 23 + 9 * 5) * (2 ^ 5 - 3 ^ 3) ≤ 9 * 5 * (3 + 2 * 0) * 2 ^ 5) ∧
     ((2 : ℕ) ^ 1 * 485 = 3 * 319 + 13 ∧ (2 : ℕ) ^ 2 * 367 = 3 * 485 + 13 ∧
        (2 : ℕ) ^ 1 * 557 = 3 * 367 + 13 ∧ (2 : ℕ) ^ 2 * 421 = 3 * 557 + 13 ∧
        (2 : ℕ) ^ 2 * 319 = 3 * 421 + 13 ∧
        (2 : ℕ) * (11 * 319 + 9 * 13) * (2 ^ 8 - 3 ^ 5) ≤ 9 * 13 * (4 + 2 * 0) * 2 ^ 8)) ∧
    -- (3) General-q carry-lifts & unimodal 1-valley couplings (3x+5 + ALL THREE 5x+1 cycles!)
    (((2 : ℕ) ^ 2 ∣ ((3 - 2 ^ 1) * 23 + 5) ∧
        (1 : ℕ) * (1 * 23 - 5) * (2 ^ 5 - 3 ^ 3) + 5 * 2 ^ 1 * (2 ^ 1 * 3 ^ 2) = 5 * 2 ^ 1 * 3 ^ 3) ∧
     ((2 : ℕ) ^ 1 * 3 = 5 * 1 + 1 ∧ (2 : ℕ) ^ 4 * 1 = 5 * 3 + 1 ∧
        (2 : ℕ) ^ 2 ∣ ((5 - 2 ^ 1) * 1 + 1) ∧
        (1 : ℕ) * (3 * 1 - 1) * (2 ^ 5 - 5 ^ 2) + 1 * 2 ^ 2 * (2 ^ 1 * 5 ^ 1) ≤ 1 * 2 ^ 2 * 5 ^ 2) ∧
     ((2 : ℕ) ^ 1 * 33 = 5 * 13 + 1 ∧ (2 : ℕ) ^ 1 * 83 = 5 * 33 + 1 ∧
        (2 : ℕ) ^ 5 * 13 = 5 * 83 + 1 ∧
        (2 : ℕ) ^ 3 ∣ ((5 - 2 ^ 1) * 13 + 1) ∧
        (1 : ℕ) * (3 * 13 - 1) * (2 ^ 7 - 5 ^ 3) + 1 * 2 ^ 2 * (2 ^ 2 * 5 ^ 1) ≤ 1 * 2 ^ 2 * 5 ^ 3) ∧
     ((2 : ℕ) ^ 1 * 43 = 5 * 17 + 1 ∧ (2 : ℕ) ^ 3 * 27 = 5 * 43 + 1 ∧
        (2 : ℕ) ^ 3 * 17 = 5 * 27 + 1 ∧
        (2 : ℕ) ^ 2 ∣ ((5 - 2 ^ 1) * 17 + 1) ∧
        (1 : ℕ) * (3 * 17 - 1) * (2 ^ 7 - 5 ^ 3) + 1 * 2 ^ 2 * (2 ^ 1 * 5 ^ 2) ≤ 1 * 2 ^ 2 * 5 ^ 3)) := by
  decide

end UniversalAllRAllMHarmonicBlockSpectrumAndAllMValleyCarryLift

end
