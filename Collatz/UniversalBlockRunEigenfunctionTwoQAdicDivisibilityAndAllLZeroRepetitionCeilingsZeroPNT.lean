module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalSignedWNAFGapCollapseAndRationalTwoAdicCycleRepulsionZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Collatz.UniversalSimultaneousTwoAdicQAdicRepulsionAndAllWidthQNAFTheoryZeroPNT
public import Collatz.UniversalAffineQXPlusCCarryIsolationTwoAdicJumpConservationAndTriangularSumLawsZeroPNT
public import Collatz.UniversalCycleNumeratorConjugacyExtremalSteinerRigidityAndTwoAdicQAdicDecodingZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal `L₀`-Periodic Block-Run `(2, q)`-Adic Eigenfunction Identity, Exact Valuation Drift, and Four-Quadrant Repetition Ceilings (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ L₀ ≥ 1`, `∀ k ≥ 1`, ZERO Baker/PNT/Sieves)

This module proves the general `L₀`-periodic block-run `(2, q)`-adic eigenfunction theory across
ALL odd multipliers `q ≥ 3`, ALL odd affine shifts `c ≥ 1` (simultaneously covering integral
`q x ± 1` cycles and every `ℤ_{(2)}` rational cycle `r_j / c`), ALL block lengths `L₀ ≥ 1`, and
ALL cycle lengths `k ≥ 1`, with ZERO `Real.log`, ZERO Baker/PNT, and ZERO valley sieves:

1. **§1. Exact `L₀`-Periodic Block-Run `(2, q)`-Adic Eigenfunction Identity, Exact `2`-Adic Drift,
   & Free `+ 1` Parity Boost (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ L₀ ≥ 1`, `∀ r ≥ 0`)**:
   - For ANY contiguous `r`-fold repetition of ANY `L₀`-step positive shift block `w`
     (`S₀ := qShiftSum w L₀`, `N₀ := cycNum q w L₀`, `Δ := 2 ^ S₀ - q ^ L₀`) along a `q x ± c`
     chain (open segment OR cyclic wrap-around at any starting index `s < k` of a `k`-cycle):
     * **`(q : ℤ) ^ (L₀ * r) * (Δ * y_start ∓ c * N₀) = (2 : ℤ) ^ (S₀ * r) * (Δ * y_end ∓ c * N₀)`**!
     * **Simultaneous Boosted `(2, q)`-Adic Endpoint Divisibility**:
       **`2 * 2 ^ (S₀ * r) ∣ |Δ * y_start ∓ c * N₀|`** AND **`2 * q ^ (L₀ * r) ∣ |Δ * y_end ∓ c * N₀|`**!
       (The extra factor of `2` is unimprovably sharp: attained with LITERAL EXACT EQUALITY at BOTH
       endpoints on `3x - 1` `{5, 7}` & `{17..91}`, `5x + 1` `{1, 3}` & `{17, 43, 27}`, and `3x + 269`
       `v = (2, 2, 2, 2, 1)`!)
     * **Fixed-Point Equivalence & Exact `2`-Adic Valuation Drift**:
       `A_start = 0 ↔ A_end = 0`, and whenever `A_start ≠ 0`,
       **`twoVal A_start = S₀ * r + twoVal A_end`** with **`1 ≤ twoVal A_end`** and **`S₀ * r + 1 ≤ twoVal A_start`**!
   - Specializes cleanly at `L₀ = 1` (`N₀ = 1`, `S₀ = v₀`) to the universal constant-shift-run
     eigenfunction law `q ^ r * ((2 ^ v₀ - q) * y_start ∓ c) = 2 ^ (v₀ * r) * ((2 ^ v₀ - q) * y_end ∓ c)`.

2. **§2. Universal Canonical `ℤ_{(2)}` Rational Cycle Bridge (`∀ q ≥ 3` Odd, `∀ L₀ ≥ 1`, `∀ w`)**:
   - Via `exact_cycNum_one_step_conjugacy`, EVERY positive `L₀`-step shift block `w` automatically
     generates its own canonical `ℤ_{(2)}` rational `L₀`-cycle `r_i = cycNum q (rotSeq w L₀ (i % L₀)) L₀`
     with denominator `|2 ^ S₀ - q ^ L₀|` (`RationalQCycle`/`RationalQPlusCycle` when `q ^ L₀ < 2 ^ S₀`,
     and `RationalQMinusCycle` when `2 ^ S₀ < q ^ L₀`).

3. **§3. Complete Four-Quadrant Universal Block-Run Repetition Ceilings (`∀ q ≥ 3` Odd, `∀ L₀ ≥ 1`, `∀ k ≥ 1`)**:
   - **Quadrant 1 (`q x + 1`, expanding `q ^ L₀ < 2 ^ S₀`)**:
     `2 ^ (S₀ * (k + (S₀ - L₀) * r)) < R ^ (S₀ - L₀) * 2 ^ ((S₀ - 1) * (S₀ - L₀)) * (N₀ + d + 1) ^ S₀ * q ^ (S₀ * k)`
     and `S₀`-th root **`2 ^ (k + (S₀ - L₀) * r) < R * 2 ^ (S₀ - L₀) * (N₀ + d + 1) * q ^ k`**,
     strictly beating `L₀ * r < k` for EVERY expanding block `w` of EVERY length `L₀ ≥ 1`!
   - **Quadrant 2 (`q x + c` / `q x + 1`, contracting `2 ^ S₀ < q ^ L₀`)**:
     ZERO-CONSTANT `r + 1 ≤ k` for ALL odd `q, c` & `2 ^ v₀ < q` (`L₀ = 1`), and
     `L₀ ∣ k → L₀ * (S₀ * r + 1) ≤ S₀ * k ∧ L₀ * r < k` (plus all-`k` bound) for ALL `L₀ ≥ 1`!
   - **Quadrants 3 & 4 (`q x - 1`, BOTH expanding & contracting `w`)**:
     Exact constant-free `(N₀ + d + 1)`-less expanding ceiling `2 ^ (k + (S₀ - L₀) * r) < R * 2 ^ (S₀ - L₀) * q ^ k`
     and dual contracting ceilings!
   - **Sharp `3x ± 1`, Affine `3x + c`, Mersenne `(2 ^ s - 1) x + 1`, and Explicit `L₀ = 1..3` Block Ceilings**:
     * Nontrivial `3x + 1`, `v₀ = 2`: **`4 ^ (k + r) < 2 * 9 ^ k`** (sharpening `4 * 9 ^ k` by `2×` via the
       `+ 1` parity boost, and **`2 ^ (k + r) < 3 ^ k`** whenever `2 ≤ twoVal (x_end - 1)`!),
     * Affine `3x + c`, `v₀ = 2`: **`4 ^ (k + r) < 2 * (2 * c + 1) ^ 2 * 9 ^ k`**,
     * `3x - 1`, `v₀ = 2`: **ZERO-CONSTANT `2 ^ (k + r) < 3 ^ k`** (razor-sharp `8 < 9` on `{5, 7}`!),
     * Mersenne `(2 ^ s - 1) x + 1`, `v₀ = s`: **ZERO-CONSTANT `s * r + twoVal (x_end - 1) ≤ s * k ∧ r + 1 ≤ k`**,
     * Explicit `3x + 1` higher-order blocks: `w = (3)` (`2 ^ (k + 2 * r) < 28 * 3 ^ k`),
       `w = (1, 3)` (`< 572 * 3 ^ k`), `w = (1, 1, 3)` (`< 4900 * 3 ^ k`), `w = (1, 2, 2)` (`< 4292 * 3 ^ k`),
       `w = (1, 2)` (`2 ∣ k → 2 * r + 1 ≤ k`), and `w = (1, 1, 2)` (`3 ∣ k → 3 * r + 1 ≤ k`)!

4. **§4. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`)**:
   - `3x - 1` `{5, 7}` & `{17..91}` (exact equality at BOTH endpoints + razor-edge `8 < 9`),
   - ALL 3 genuine positive `5x + 1` cycles `{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}` (exact equality `128 = 2 * 8^2`, `50 = 2 * 5^2`),
   - `ℤ_{(2)}` rational / affine cycles `3x + 269` `v = (2, 2, 2, 2, 1)` (breaking `4 ^ (k + r) < 2 * 9 ^ k`
     and `4 * 9 ^ k`) and `3x + 7949` `v = (3, 3, 3, 3, 1)` (breaking `2 ^ (k + 2 * r) < 28 * 3 ^ k`),
     plus `L₀ = 2` expanding `(1, 3, 1, 3, 1)` and contracting `(1, 2, 1, 2, 3)` `3x + 269` cycles!
-/

@[expose] public section

namespace UniversalBlockRunEigenfunctionAndRepetitionCeilings

open UniversalNineFourthsAndAllOddQEntropy
open UniversalSignedWNAFGapCollapseAndRationalRepulsion
open UniversalNegativeRationalRepulsionAndDualQXTheory
open UniversalSimultaneousTwoAdicQAdicAndQNAFTheory
open UniversalAffineQXPlusCAndJumpConservation
open UniversalCycleNumeratorRigidityAndDecoding

/-! ## §0. Block-Run Predicates & Private Structural Helpers -/

/-- Open-segment `r`-fold contiguous repetition of an `L₀`-step shift block `w` along `u`. -/
def IsSegBlockRun (u w : ℕ → ℕ) (L₀ r : ℕ) : Prop :=
  ∀ t < r, ∀ i < L₀, u (t * L₀ + i) = w i

/-- Cyclic `r`-fold contiguous repetition of an `L₀`-step shift block `w` starting at index `s`
along a `k`-periodic shift sequence `v` (wrapping seamlessly modulo `k`). -/
def IsCyclicBlockRun (v w : ℕ → ℕ) (k s L₀ r : ℕ) : Prop :=
  ∀ t < r, ∀ i < L₀, v ((s + t * L₀ + i) % k) = w i

private theorem coprime_two_of_odd {n : ℕ} (hodd : n % 2 = 1) : Nat.Coprime 2 n := by
  rw [Nat.Coprime]
  have hd2 : Nat.gcd 2 n ∣ 2 := Nat.gcd_dvd_left 2 n
  have hdn : Nat.gcd 2 n ∣ n := Nat.gcd_dvd_right 2 n
  have hle2 : Nat.gcd 2 n ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hpos : 0 < Nat.gcd 2 n := Nat.gcd_pos_of_pos_left n (by decide)
  by_contra hne
  have hg2 : Nat.gcd 2 n = 2 := by omega
  rw [hg2] at hdn; omega

private theorem odd_pow_of_odd {q : ℕ} (hqodd : q % 2 = 1) : ∀ n, q ^ n % 2 = 1
  | 0 => rfl
  | n + 1 => by rw [pow_succ, Nat.mul_mod, odd_pow_of_odd hqodd n, hqodd]

private theorem two_pow_even_of_pos {e : ℕ} (he : 1 ≤ e) : 2 ^ e % 2 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [pow_succ']; omega

private theorem qShiftSum_congr_loc {v w : ℕ → ℕ} :
    ∀ n, (∀ i < n, v i = w i) → qShiftSum v n = qShiftSum w n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [qShiftSum]
    rw [qShiftSum_congr_loc n (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]

private theorem cycNum_congr_loc {q : ℕ} {v w : ℕ → ℕ} :
    ∀ n, (∀ i < n, v i = w i) → cycNum q v n = cycNum q w n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [cycNum]
    rw [cycNum_congr_loc n (fun i hi => h i (by omega)), qShiftSum_congr_loc n (fun i hi => h i (by omega))]

private theorem qShiftSum_pos_of_pos {w : ℕ → ℕ} {L₀ : ℕ} (hw : ∀ i < L₀, 1 ≤ w i) :
    L₀ ≤ qShiftSum w L₀ := by
  have hgen : ∀ n ≤ L₀, n ≤ qShiftSum w n := by
    intro n; induction n with
    | zero => intro _; simp [qShiftSum]
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hw n (by omega)
      simp only [qShiftSum]; omega
  exact hgen L₀ le_rfl

private theorem seg_plus_chain_eval {q c : ℕ} {y u : ℕ → ℕ} :
    ∀ n, CyclePlusChain q c y u n →
      2 ^ qShiftSum u n * y n = q ^ n * y 0 + c * cycNum q u n
  | 0, _ => by simp [qShiftSum, cycNum]
  | n + 1, hch => by
    have hprev := seg_plus_chain_eval n ⟨fun i hi => hch.1 i (by omega), fun i hi => hch.2 i (by omega)⟩
    have hst := (hch.2 n (Nat.lt_succ_self n)).2
    simp only [qShiftSum, cycNum, pow_add, pow_succ']
    calc 2 ^ qShiftSum u n * 2 ^ u n * y (n + 1)
        = 2 ^ qShiftSum u n * (2 ^ u n * y (n + 1)) := by ring
      _ = 2 ^ qShiftSum u n * (q * y n + c) := by rw [hst]
      _ = q * (2 ^ qShiftSum u n * y n) + c * 2 ^ qShiftSum u n := by ring
      _ = q * (q ^ n * y 0 + c * cycNum q u n) + c * 2 ^ qShiftSum u n := by rw [hprev]
      _ = q * q ^ n * y 0 + c * (q * cycNum q u n + 2 ^ qShiftSum u n) := by ring

private theorem seg_minus_chain_eval {q c : ℕ} {y u : ℕ → ℕ} :
    ∀ n, CycleMinusChain q c y u n →
      2 ^ qShiftSum u n * y n + c * cycNum q u n = q ^ n * y 0
  | 0, _ => by simp [qShiftSum, cycNum]
  | n + 1, hch => by
    have hprev := seg_minus_chain_eval n ⟨fun i hi => hch.1 i (by omega), fun i hi => hch.2 i (by omega)⟩
    have hst := (hch.2 n (Nat.lt_succ_self n)).2.2
    have hlt := (hch.2 n (Nat.lt_succ_self n)).2.1
    simp only [qShiftSum, cycNum, pow_add, pow_succ']
    have hmul_sub : 2 ^ qShiftSum u n * (q * y n - c) + c * 2 ^ qShiftSum u n =
        q * (2 ^ qShiftSum u n * y n) := by
      have h1 : 2 ^ qShiftSum u n * (q * y n - c) = 2 ^ qShiftSum u n * (q * y n) - 2 ^ qShiftSum u n * c :=
        Nat.mul_sub_left_distrib _ _ _
      have h2 : 2 ^ qShiftSum u n * c ≤ 2 ^ qShiftSum u n * (q * y n) :=
        Nat.mul_le_mul_left _ (le_of_lt hlt)
      rw [h1]
      have h3 : 2 ^ qShiftSum u n * (q * y n) - 2 ^ qShiftSum u n * c + c * 2 ^ qShiftSum u n =
          2 ^ qShiftSum u n * (q * y n) := by
        rw [Nat.mul_comm c (2 ^ qShiftSum u n)]; exact Nat.sub_add_cancel h2
      rw [h3]; ring
    calc 2 ^ qShiftSum u n * 2 ^ u n * y (n + 1) + c * (q * cycNum q u n + 2 ^ qShiftSum u n)
        = (2 ^ qShiftSum u n * (2 ^ u n * y (n + 1)) + c * 2 ^ qShiftSum u n) + q * (c * cycNum q u n) := by ring
      _ = (2 ^ qShiftSum u n * (q * y n - c) + c * 2 ^ qShiftSum u n) + q * (c * cycNum q u n) := by rw [hst]
      _ = q * (2 ^ qShiftSum u n * y n) + q * (c * cycNum q u n) := by rw [hmul_sub]
      _ = q * (2 ^ qShiftSum u n * y n + c * cycNum q u n) := by ring
      _ = q * (q ^ n * y 0) := by rw [hprev]
      _ = q * q ^ n * y 0 := by ring

private theorem shift_seg_plus_chain {q c off len N : ℕ} {y u : ℕ → ℕ}
    (hoff : off + len ≤ N) (hch : CyclePlusChain q c y u N) :
    CyclePlusChain q c (fun i => y (off + i)) (fun i => u (off + i)) len := by
  refine ⟨fun i hi => hch.1 (off + i) (by omega), fun i hi => ?_⟩
  have hst := hch.2 (off + i) (by omega)
  simpa [Nat.add_assoc] using hst

private theorem shift_seg_minus_chain {q c off len N : ℕ} {y u : ℕ → ℕ}
    (hoff : off + len ≤ N) (hch : CycleMinusChain q c y u N) :
    CycleMinusChain q c (fun i => y (off + i)) (fun i => u (off + i)) len := by
  refine ⟨fun i hi => hch.1 (off + i) (by omega), fun i hi => ?_⟩
  have hst := hch.2 (off + i) (by omega)
  simpa [Nat.add_assoc] using hst

private theorem unwrap_cyclic_plus_chain {q c k s M : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0) :
    CyclePlusChain q c (fun i => x ((s + i) % k)) (fun i => v ((s + i) % k)) M := by
  refine ⟨fun i _ => hch.1 ((s + i) % k) (le_of_lt (Nat.mod_lt _ (by omega))), fun i _ => ?_⟩
  have hidx : (s + i) % k < k := Nat.mod_lt _ (by omega)
  have hst := hch.2 ((s + i) % k) hidx
  refine ⟨hst.1, ?_⟩
  have hmod_step : (s + (i + 1)) % k = ((s + i) % k + 1) % k := by
    rw [show s + (i + 1) = (s + i) + 1 by omega, Nat.add_mod (s + i) 1 k,
      ← Nat.mod_mod (s + i) k, ← Nat.add_mod, Nat.mod_mod]
  dsimp only
  rw [hmod_step]
  by_cases hlt : (s + i) % k + 1 < k
  · rw [Nat.mod_eq_of_lt hlt]; exact hst.2
  · have heq : (s + i) % k + 1 = k := by omega
    have hx0 : x 0 = x ((s + i) % k + 1) := hcyc.symm.trans (congrArg x heq.symm)
    rw [heq, Nat.mod_self, hx0]; exact hst.2

private theorem unwrap_cyclic_minus_chain {q c k s M : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hch : CycleMinusChain q c x v k) (hcyc : x k = x 0) :
    CycleMinusChain q c (fun i => x ((s + i) % k)) (fun i => v ((s + i) % k)) M := by
  refine ⟨fun i _ => hch.1 ((s + i) % k) (le_of_lt (Nat.mod_lt _ (by omega))), fun i _ => ?_⟩
  have hidx : (s + i) % k < k := Nat.mod_lt _ (by omega)
  have hst := hch.2 ((s + i) % k) hidx
  refine ⟨hst.1, hst.2.1, ?_⟩
  have hmod_step : (s + (i + 1)) % k = ((s + i) % k + 1) % k := by
    rw [show s + (i + 1) = (s + i) + 1 by omega, Nat.add_mod (s + i) 1 k,
      ← Nat.mod_mod (s + i) k, ← Nat.add_mod, Nat.mod_mod]
  dsimp only
  rw [hmod_step]
  by_cases hlt : (s + i) % k + 1 < k
  · rw [Nat.mod_eq_of_lt hlt]; exact hst.2.2
  · have heq : (s + i) % k + 1 = k := by omega
    have hx0 : x 0 = x ((s + i) % k + 1) := hcyc.symm.trans (congrArg x heq.symm)
    rw [heq, Nat.mod_self, hx0]; exact hst.2.2

private theorem eigenfunction_div_and_drift {q e2 eq A B : ℕ}
    (hq : 1 ≤ q) (hqodd : q % 2 = 1) (hB_even : B % 2 = 0)
    (heq_mul : q ^ eq * A = 2 ^ e2 * B) :
    2 * 2 ^ e2 ∣ A ∧ 2 * q ^ eq ∣ B ∧ (A = 0 ↔ B = 0) ∧
    (A ≠ 0 → twoVal A = e2 + twoVal B ∧ 1 ≤ twoVal B ∧ e2 + 1 ≤ twoVal A) := by
  have hqpow_odd : q ^ eq % 2 = 1 := odd_pow_of_odd hqodd eq
  have hqpow_pos : 0 < q ^ eq := Nat.pow_pos hq
  have h2pow_pos : 0 < 2 ^ e2 := Nat.pow_pos (by decide)
  have hcop_2_qpow : Nat.Coprime 2 (q ^ eq) := coprime_two_of_odd hqpow_odd
  have hcop_2pow_qpow : Nat.Coprime (2 ^ e2) (q ^ eq) := hcop_2_qpow.pow_left e2
  have hcop_2_2pow_qpow : Nat.Coprime (2 * 2 ^ e2) (q ^ eq) := hcop_2_qpow.mul_left hcop_2pow_qpow
  obtain ⟨b', hb'⟩ : 2 ∣ B := Nat.dvd_of_mod_eq_zero hB_even
  have hdvdA : 2 * 2 ^ e2 ∣ A := by
    have hmul_dvd : 2 * 2 ^ e2 ∣ q ^ eq * A := by
      refine ⟨b', ?_⟩
      calc q ^ eq * A = 2 ^ e2 * B := heq_mul
        _ = 2 ^ e2 * (2 * b') := by rw [hb']
        _ = 2 * 2 ^ e2 * b' := by ring
    exact hcop_2_2pow_qpow.dvd_of_dvd_mul_left hmul_dvd
  have hdvdB : 2 * q ^ eq ∣ B := by
    have hq_dvd_B : q ^ eq ∣ B := by
      have hmul_dvd : q ^ eq ∣ 2 ^ e2 * B := ⟨A, heq_mul.symm⟩
      exact hcop_2pow_qpow.symm.dvd_of_dvd_mul_left hmul_dvd
    exact hcop_2_qpow.mul_dvd_of_dvd_of_dvd ⟨b', hb'⟩ hq_dvd_B
  have hzero_iff : A = 0 ↔ B = 0 := by
    constructor
    · intro hA; rw [hA, mul_zero] at heq_mul
      rcases Nat.mul_eq_zero.mp heq_mul.symm with h2 | hB
      · omega
      · exact hB
    · intro hB; rw [hB, mul_zero] at heq_mul
      rcases Nat.mul_eq_zero.mp heq_mul with hq0 | hA
      · omega
      · exact hA
  refine ⟨hdvdA, hdvdB, hzero_iff, fun hAne => ?_⟩
  have hBpos : 0 < B := Nat.pos_of_ne_zero (fun hB => hAne (hzero_iff.mpr hB))
  have hApos : 0 < A := Nat.pos_of_ne_zero hAne
  obtain ⟨hBfac, hBstrip_odd⟩ := twoVal_mul_stripTwos hBpos
  obtain ⟨hAfac, hAstrip_odd⟩ := twoVal_mul_stripTwos hApos
  have hBval_ge1 : 1 ≤ twoVal B := by
    by_contra h0
    have htv0 : twoVal B = 0 := by omega
    rw [htv0, pow_zero, one_mul] at hBfac
    rw [← hBfac] at hB_even; omega
  have hLHS : 2 ^ twoVal A * (q ^ eq * stripTwos A) = q ^ eq * A := by
    calc 2 ^ twoVal A * (q ^ eq * stripTwos A) = q ^ eq * (2 ^ twoVal A * stripTwos A) := by ring
      _ = q ^ eq * A := by rw [hAfac]
  have hRHS : 2 ^ (e2 + twoVal B) * stripTwos B = q ^ eq * A := by
    calc 2 ^ (e2 + twoVal B) * stripTwos B = 2 ^ e2 * (2 ^ twoVal B * stripTwos B) := by rw [pow_add, mul_assoc]
      _ = 2 ^ e2 * B := by rw [hBfac]
      _ = q ^ eq * A := heq_mul.symm
  have hodd_qA : (q ^ eq * stripTwos A) % 2 = 1 := by
    rw [Nat.mul_mod, hqpow_odd, hAstrip_odd]
  have hu1 := twoVal_unique hodd_qA hLHS
  have hu2 := twoVal_unique hBstrip_odd hRHS
  have hdrift : twoVal A = e2 + twoVal B := hu1.1.symm.trans hu2.1
  exact ⟨hdrift, hBval_ge1, by omega⟩

private theorem abs_sub_even_of_odd_params {q c S₀ L₀ N₀ y : ℕ}
    (hqodd : q % 2 = 1) (hcodd : c % 2 = 1) (hS₀ : 1 ≤ S₀) (hN₀odd : N₀ % 2 = 1) (hyodd : y % 2 = 1) :
    (((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (y : ℤ) - ((c * N₀ : ℕ) : ℤ)).natAbs % 2 = 0 ∧
    (((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (y : ℤ) + ((c * N₀ : ℕ) : ℤ)).natAbs % 2 = 0 := by
  have h2ev : ((2 : ℤ) ^ S₀) % 2 = 0 := by
    have hnat : 2 ^ S₀ % 2 = 0 := two_pow_even_of_pos hS₀
    exact_mod_cast hnat
  have hqodd_z : ((q : ℤ) ^ L₀) % 2 = 1 := by
    have hnat : q ^ L₀ % 2 = 1 := odd_pow_of_odd hqodd L₀
    exact_mod_cast hnat
  have hyodd_z : (y : ℤ) % 2 = 1 := by exact_mod_cast hyodd
  have hcN_odd_z : (((c * N₀ : ℕ) : ℤ)) % 2 = 1 := by
    have hnat : (c * N₀) % 2 = 1 := by rw [Nat.mul_mod, hcodd, hN₀odd]
    exact_mod_cast hnat
  have hmod_int_even : ∀ z : ℤ, z % 2 = 0 → z.natAbs % 2 = 0 := by
    intro z hz
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, z = 2 * m := ⟨z / 2, by omega⟩
    rw [Int.natAbs_mul]; norm_num
  have h1 : ((((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (y : ℤ) - ((c * N₀ : ℕ) : ℤ))) % 2 = 0 := by
    have hmul : (((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (y : ℤ)) % 2 = 1 := by
      rw [Int.mul_emod, Int.sub_emod, h2ev, hqodd_z, hyodd_z]; decide
    omega
  have h2 : ((((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (y : ℤ) + ((c * N₀ : ℕ) : ℤ))) % 2 = 0 := by
    have hmul : (((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (y : ℤ)) % 2 = 1 := by
      rw [Int.mul_emod, Int.sub_emod, h2ev, hqodd_z, hyodd_z]; decide
    omega
  exact ⟨hmod_int_even _ h1, hmod_int_even _ h2⟩

private theorem nat_lt_of_pow_lt_pow {a b n : ℕ} (h : a ^ n < b ^ n) : a < b := by
  by_contra hnot
  have hle : b ≤ a := Nat.le_of_not_lt hnot
  have hpow := Nat.pow_le_pow_left hle n
  omega

/-! ## §1. Universal `L₀`-Periodic Block-Run `(2, q)`-Adic Eigenfunction Identity & Exact Valuation Drift -/

section UniversalBlockRunEigenfunction

/-- **UNIVERSAL `L₀`-PERIODIC BLOCK-RUN `(2, q)`-ADIC EIGENFUNCTION IDENTITY (`q x + c`, OPEN SEGMENT)**:
For EVERY odd `q ≥ 3`, EVERY odd `c ≥ 1`, EVERY `L₀ ≥ 1`, EVERY `r : ℕ`, EVERY `L₀`-step positive
shift block `w` (`S₀ := qShiftSum w L₀`, `N₀ := cycNum q w L₀`), and EVERY `(L₀ * r)`-step `q x + c`
chain repeating `w` `r` consecutive times (`IsSegBlockRun u w L₀ r`):
1. **Exact `ℤ` Eigenfunction Identity**:
   `(q : ℤ) ^ (L₀ * r) * ((2 ^ S₀ - q ^ L₀) * y 0 - c * N₀) = (2 : ℤ) ^ (S₀ * r) * ((2 ^ S₀ - q ^ L₀) * y (L₀ * r) - c * N₀)`.
2. **Simultaneous Boosted `(2, q)`-Adic Endpoint Divisibility**:
   `2 * 2 ^ (S₀ * r) ∣ A_start` AND `2 * q ^ (L₀ * r) ∣ A_end`.
3. **Fixed-Point Equivalence & Exact `2`-Adic Valuation Drift**:
   `(A_start = 0 ↔ A_end = 0)` and whenever `A_start ≠ 0`:
   `twoVal A_start = S₀ * r + twoVal A_end ∧ 1 ≤ twoVal A_end ∧ S₀ * r + 1 ≤ twoVal A_start`! -/
theorem universal_block_run_eigenfunction_and_two_q_adic_drift_plus
    {q c L₀ r : ℕ} {y u w : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hcodd : c % 2 = 1) (hL₀ : 1 ≤ L₀)
    (hw : ∀ i < L₀, 1 ≤ w i) (hch : CyclePlusChain q c y u (L₀ * r)) (hrun : IsSegBlockRun u w L₀ r) :
    let S₀ := qShiftSum w L₀
    let N₀ := cycNum q w L₀
    let Δ : ℤ := (2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀
    let E_start : ℤ := Δ * (y 0 : ℤ) - ((c * N₀ : ℕ) : ℤ)
    let E_end : ℤ := Δ * (y (L₀ * r) : ℤ) - ((c * N₀ : ℕ) : ℤ)
    (q : ℤ) ^ (L₀ * r) * E_start = (2 : ℤ) ^ (S₀ * r) * E_end ∧
    2 * 2 ^ (S₀ * r) ∣ E_start.natAbs ∧
    2 * q ^ (L₀ * r) ∣ E_end.natAbs ∧
    (E_start.natAbs = 0 ↔ E_end.natAbs = 0) ∧
    (E_start.natAbs ≠ 0 →
      twoVal E_start.natAbs = S₀ * r + twoVal E_end.natAbs ∧
      1 ≤ twoVal E_end.natAbs ∧
      S₀ * r + 1 ≤ twoVal E_start.natAbs) := by
  intro S₀ N₀ Δ
  have hS₀_pos : 1 ≤ S₀ := le_trans hL₀ (qShiftSum_pos_of_pos hw)
  have hN₀_odd : N₀ % 2 = 1 := (cycNum_odd_and_coprime_q hqodd hL₀ hw).2.1
  have heig : ∀ m ≤ r,
      (q : ℤ) ^ (L₀ * m) * (Δ * (y 0 : ℤ) - ((c * N₀ : ℕ) : ℤ)) =
      (2 : ℤ) ^ (S₀ * m) * (Δ * (y (L₀ * m) : ℤ) - ((c * N₀ : ℕ) : ℤ)) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hmr
      have hprev := ih (by omega)
      have hseg := shift_seg_plus_chain (off := L₀ * m) (len := L₀) (N := L₀ * r)
        (by rw [show L₀ * m + L₀ = L₀ * (m + 1) by ring]; exact Nat.mul_le_mul_left L₀ hmr) hch
      have heval := seg_plus_chain_eval L₀ hseg
      have hu_eq : ∀ i < L₀, u (L₀ * m + i) = w i := by
        intro i hi; rw [Nat.mul_comm L₀ m]; exact hrun m (by omega) i hi
      have hS_eq : qShiftSum (fun i => u (L₀ * m + i)) L₀ = S₀ := qShiftSum_congr_loc L₀ hu_eq
      have hN_eq : cycNum q (fun i => u (L₀ * m + i)) L₀ = N₀ := cycNum_congr_loc L₀ hu_eq
      rw [hS_eq, hN_eq, show L₀ * m + L₀ = L₀ * (m + 1) by ring] at heval
      have heval_z : (2 : ℤ) ^ S₀ * (y (L₀ * (m + 1)) : ℤ) =
          (q : ℤ) ^ L₀ * (y (L₀ * m) : ℤ) + ((c * N₀ : ℕ) : ℤ) := by
        exact_mod_cast heval
      have h1step : (q : ℤ) ^ L₀ * (Δ * (y (L₀ * m) : ℤ) - ((c * N₀ : ℕ) : ℤ)) =
          (2 : ℤ) ^ S₀ * (Δ * (y (L₀ * (m + 1)) : ℤ) - ((c * N₀ : ℕ) : ℤ)) := by
        calc (q : ℤ) ^ L₀ * (Δ * (y (L₀ * m) : ℤ) - ((c * N₀ : ℕ) : ℤ))
            = Δ * ((q : ℤ) ^ L₀ * (y (L₀ * m) : ℤ) + ((c * N₀ : ℕ) : ℤ)) -
                (2 : ℤ) ^ S₀ * ((c * N₀ : ℕ) : ℤ) := by dsimp only [Δ]; ring
          _ = Δ * ((2 : ℤ) ^ S₀ * (y (L₀ * (m + 1)) : ℤ)) - (2 : ℤ) ^ S₀ * ((c * N₀ : ℕ) : ℤ) := by
                rw [← heval_z]
          _ = (2 : ℤ) ^ S₀ * (Δ * (y (L₀ * (m + 1)) : ℤ) - ((c * N₀ : ℕ) : ℤ)) := by ring
      calc (q : ℤ) ^ (L₀ * (m + 1)) * (Δ * (y 0 : ℤ) - ((c * N₀ : ℕ) : ℤ))
          = (q : ℤ) ^ L₀ * ((q : ℤ) ^ (L₀ * m) * (Δ * (y 0 : ℤ) - ((c * N₀ : ℕ) : ℤ))) := by
              rw [show L₀ * (m + 1) = L₀ + L₀ * m by ring, pow_add, mul_assoc]
        _ = (q : ℤ) ^ L₀ * ((2 : ℤ) ^ (S₀ * m) * (Δ * (y (L₀ * m) : ℤ) - ((c * N₀ : ℕ) : ℤ))) := by
              rw [hprev]
        _ = (2 : ℤ) ^ (S₀ * m) * ((q : ℤ) ^ L₀ * (Δ * (y (L₀ * m) : ℤ) - ((c * N₀ : ℕ) : ℤ))) := by ring
        _ = (2 : ℤ) ^ (S₀ * m) * ((2 : ℤ) ^ S₀ * (Δ * (y (L₀ * (m + 1)) : ℤ) - ((c * N₀ : ℕ) : ℤ))) := by
              rw [h1step]
        _ = (2 : ℤ) ^ (S₀ * (m + 1)) * (Δ * (y (L₀ * (m + 1)) : ℤ) - ((c * N₀ : ℕ) : ℤ)) := by
              rw [show S₀ * (m + 1) = S₀ * m + S₀ by ring, pow_add, mul_assoc]
  have hid := heig r le_rfl
  have habs : q ^ (L₀ * r) * (Δ * (y 0 : ℤ) - ((c * N₀ : ℕ) : ℤ)).natAbs =
      2 ^ (S₀ * r) * (Δ * (y (L₀ * r) : ℤ) - ((c * N₀ : ℕ) : ℤ)).natAbs := by
    have h := congrArg Int.natAbs hid
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at h
    simpa using h
  have hy_end_odd : y (L₀ * r) % 2 = 1 := (hch.1 (L₀ * r) le_rfl).2
  have hB_even : (Δ * (y (L₀ * r) : ℤ) - ((c * N₀ : ℕ) : ℤ)).natAbs % 2 = 0 :=
    (abs_sub_even_of_odd_params hqodd hcodd hS₀_pos hN₀_odd hy_end_odd).1
  obtain ⟨hd1, hd2, h0, hdrift⟩ := eigenfunction_div_and_drift (by omega) hqodd hB_even habs
  exact ⟨hid, hd1, hd2, h0, hdrift⟩

/-- **UNIVERSAL `L₀`-PERIODIC BLOCK-RUN `(2, q)`-ADIC EIGENFUNCTION IDENTITY (`q x - c`, OPEN SEGMENT)**:
Exact dual of `universal_block_run_eigenfunction_and_two_q_adic_drift_plus` for `CycleMinusChain q c`,
with sign `+ (c * N₀ : ℤ)`! -/
theorem universal_block_run_eigenfunction_and_two_q_adic_drift_minus
    {q c L₀ r : ℕ} {y u w : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hcodd : c % 2 = 1) (hL₀ : 1 ≤ L₀)
    (hw : ∀ i < L₀, 1 ≤ w i) (hch : CycleMinusChain q c y u (L₀ * r)) (hrun : IsSegBlockRun u w L₀ r) :
    let S₀ := qShiftSum w L₀
    let N₀ := cycNum q w L₀
    let Δ : ℤ := (2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀
    let E_start : ℤ := Δ * (y 0 : ℤ) + ((c * N₀ : ℕ) : ℤ)
    let E_end : ℤ := Δ * (y (L₀ * r) : ℤ) + ((c * N₀ : ℕ) : ℤ)
    (q : ℤ) ^ (L₀ * r) * E_start = (2 : ℤ) ^ (S₀ * r) * E_end ∧
    2 * 2 ^ (S₀ * r) ∣ E_start.natAbs ∧
    2 * q ^ (L₀ * r) ∣ E_end.natAbs ∧
    (E_start.natAbs = 0 ↔ E_end.natAbs = 0) ∧
    (E_start.natAbs ≠ 0 →
      twoVal E_start.natAbs = S₀ * r + twoVal E_end.natAbs ∧
      1 ≤ twoVal E_end.natAbs ∧
      S₀ * r + 1 ≤ twoVal E_start.natAbs) := by
  intro S₀ N₀ Δ
  have hS₀_pos : 1 ≤ S₀ := le_trans hL₀ (qShiftSum_pos_of_pos hw)
  have hN₀_odd : N₀ % 2 = 1 := (cycNum_odd_and_coprime_q hqodd hL₀ hw).2.1
  have heig : ∀ m ≤ r,
      (q : ℤ) ^ (L₀ * m) * (Δ * (y 0 : ℤ) + ((c * N₀ : ℕ) : ℤ)) =
      (2 : ℤ) ^ (S₀ * m) * (Δ * (y (L₀ * m) : ℤ) + ((c * N₀ : ℕ) : ℤ)) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hmr
      have hprev := ih (by omega)
      have hseg := shift_seg_minus_chain (off := L₀ * m) (len := L₀) (N := L₀ * r)
        (by rw [show L₀ * m + L₀ = L₀ * (m + 1) by ring]; exact Nat.mul_le_mul_left L₀ hmr) hch
      have heval := seg_minus_chain_eval L₀ hseg
      have hu_eq : ∀ i < L₀, u (L₀ * m + i) = w i := by
        intro i hi; rw [Nat.mul_comm L₀ m]; exact hrun m (by omega) i hi
      have hS_eq : qShiftSum (fun i => u (L₀ * m + i)) L₀ = S₀ := qShiftSum_congr_loc L₀ hu_eq
      have hN_eq : cycNum q (fun i => u (L₀ * m + i)) L₀ = N₀ := cycNum_congr_loc L₀ hu_eq
      rw [hS_eq, hN_eq, show L₀ * m + L₀ = L₀ * (m + 1) by ring] at heval
      have heval_z : (2 : ℤ) ^ S₀ * (y (L₀ * (m + 1)) : ℤ) + ((c * N₀ : ℕ) : ℤ) =
          (q : ℤ) ^ L₀ * (y (L₀ * m) : ℤ) := by
        exact_mod_cast heval
      have h1step : (q : ℤ) ^ L₀ * (Δ * (y (L₀ * m) : ℤ) + ((c * N₀ : ℕ) : ℤ)) =
          (2 : ℤ) ^ S₀ * (Δ * (y (L₀ * (m + 1)) : ℤ) + ((c * N₀ : ℕ) : ℤ)) := by
        calc (q : ℤ) ^ L₀ * (Δ * (y (L₀ * m) : ℤ) + ((c * N₀ : ℕ) : ℤ))
            = Δ * ((q : ℤ) ^ L₀ * (y (L₀ * m) : ℤ) - ((c * N₀ : ℕ) : ℤ)) +
                (2 : ℤ) ^ S₀ * ((c * N₀ : ℕ) : ℤ) := by dsimp only [Δ]; ring
          _ = Δ * ((2 : ℤ) ^ S₀ * (y (L₀ * (m + 1)) : ℤ)) + (2 : ℤ) ^ S₀ * ((c * N₀ : ℕ) : ℤ) := by
                have : (q : ℤ) ^ L₀ * (y (L₀ * m) : ℤ) - ((c * N₀ : ℕ) : ℤ) =
                    (2 : ℤ) ^ S₀ * (y (L₀ * (m + 1)) : ℤ) := by linarith
                rw [this]
          _ = (2 : ℤ) ^ S₀ * (Δ * (y (L₀ * (m + 1)) : ℤ) + ((c * N₀ : ℕ) : ℤ)) := by ring
      calc (q : ℤ) ^ (L₀ * (m + 1)) * (Δ * (y 0 : ℤ) + ((c * N₀ : ℕ) : ℤ))
          = (q : ℤ) ^ L₀ * ((q : ℤ) ^ (L₀ * m) * (Δ * (y 0 : ℤ) + ((c * N₀ : ℕ) : ℤ))) := by
              rw [show L₀ * (m + 1) = L₀ + L₀ * m by ring, pow_add, mul_assoc]
        _ = (q : ℤ) ^ L₀ * ((2 : ℤ) ^ (S₀ * m) * (Δ * (y (L₀ * m) : ℤ) + ((c * N₀ : ℕ) : ℤ))) := by
              rw [hprev]
        _ = (2 : ℤ) ^ (S₀ * m) * ((q : ℤ) ^ L₀ * (Δ * (y (L₀ * m) : ℤ) + ((c * N₀ : ℕ) : ℤ))) := by ring
        _ = (2 : ℤ) ^ (S₀ * m) * ((2 : ℤ) ^ S₀ * (Δ * (y (L₀ * (m + 1)) : ℤ) + ((c * N₀ : ℕ) : ℤ))) := by
              rw [h1step]
        _ = (2 : ℤ) ^ (S₀ * (m + 1)) * (Δ * (y (L₀ * (m + 1)) : ℤ) + ((c * N₀ : ℕ) : ℤ)) := by
              rw [show S₀ * (m + 1) = S₀ * m + S₀ by ring, pow_add, mul_assoc]
  have hid := heig r le_rfl
  have habs : q ^ (L₀ * r) * (Δ * (y 0 : ℤ) + ((c * N₀ : ℕ) : ℤ)).natAbs =
      2 ^ (S₀ * r) * (Δ * (y (L₀ * r) : ℤ) + ((c * N₀ : ℕ) : ℤ)).natAbs := by
    have h := congrArg Int.natAbs hid
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at h
    simpa using h
  have hy_end_odd : y (L₀ * r) % 2 = 1 := (hch.1 (L₀ * r) le_rfl).2
  have hB_even : (Δ * (y (L₀ * r) : ℤ) + ((c * N₀ : ℕ) : ℤ)).natAbs % 2 = 0 :=
    (abs_sub_even_of_odd_params hqodd hcodd hS₀_pos hN₀_odd hy_end_odd).2
  obtain ⟨hd1, hd2, h0, hdrift⟩ := eigenfunction_div_and_drift (by omega) hqodd hB_even habs
  exact ⟨hid, hd1, hd2, h0, hdrift⟩

/-- **UNIVERSAL CYCLIC `L₀`-PERIODIC BLOCK-RUN EIGENFUNCTION THEOREM (BOTH `q x + c` & `q x - c`)**:
Transfers BOTH eigenfunction identities, simultaneous boosted `(2, q)`-adic endpoint divisibilities,
and exact `2`-adic valuation drift to ANY starting index `s < k` on ANY `k`-step cycle (`x k = x 0`),
handling arbitrary cyclic wrap-around modulo `k` seamlessly! -/
theorem universal_cyclic_block_run_eigenfunction_plus_and_minus :
    (∀ {q c k s L₀ r : ℕ} {x v w : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ k → s < k → 1 ≤ L₀ →
      (∀ i < L₀, 1 ≤ w i) → CyclePlusChain q c x v k → x k = x 0 → IsCyclicBlockRun v w k s L₀ r →
      let S₀ := qShiftSum w L₀
      let N₀ := cycNum q w L₀
      let Δ : ℤ := (2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀
      let E_start : ℤ := Δ * (x s : ℤ) - ((c * N₀ : ℕ) : ℤ)
      let E_end : ℤ := Δ * (x ((s + L₀ * r) % k) : ℤ) - ((c * N₀ : ℕ) : ℤ)
      (q : ℤ) ^ (L₀ * r) * E_start = (2 : ℤ) ^ (S₀ * r) * E_end ∧
      2 * 2 ^ (S₀ * r) ∣ E_start.natAbs ∧
      2 * q ^ (L₀ * r) ∣ E_end.natAbs ∧
      (E_start.natAbs = 0 ↔ E_end.natAbs = 0) ∧
      (E_start.natAbs ≠ 0 →
        twoVal E_start.natAbs = S₀ * r + twoVal E_end.natAbs ∧
        1 ≤ twoVal E_end.natAbs ∧
        S₀ * r + 1 ≤ twoVal E_start.natAbs)) ∧
    (∀ {q c k s L₀ r : ℕ} {x v w : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ k → s < k → 1 ≤ L₀ →
      (∀ i < L₀, 1 ≤ w i) → CycleMinusChain q c x v k → x k = x 0 → IsCyclicBlockRun v w k s L₀ r →
      let S₀ := qShiftSum w L₀
      let N₀ := cycNum q w L₀
      let Δ : ℤ := (2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀
      let E_start : ℤ := Δ * (x s : ℤ) + ((c * N₀ : ℕ) : ℤ)
      let E_end : ℤ := Δ * (x ((s + L₀ * r) % k) : ℤ) + ((c * N₀ : ℕ) : ℤ)
      (q : ℤ) ^ (L₀ * r) * E_start = (2 : ℤ) ^ (S₀ * r) * E_end ∧
      2 * 2 ^ (S₀ * r) ∣ E_start.natAbs ∧
      2 * q ^ (L₀ * r) ∣ E_end.natAbs ∧
      (E_start.natAbs = 0 ↔ E_end.natAbs = 0) ∧
      (E_start.natAbs ≠ 0 →
        twoVal E_start.natAbs = S₀ * r + twoVal E_end.natAbs ∧
        1 ≤ twoVal E_end.natAbs ∧
        S₀ * r + 1 ≤ twoVal E_start.natAbs)) := by
  refine ⟨?_, ?_⟩
  · intro q c k s L₀ r x v w hq hqodd hcodd hk hs hL₀ hw hch hcyc hrun
    have hunw := unwrap_cyclic_plus_chain (s := s) (M := L₀ * r) hk hch hcyc
    have hseg_run : IsSegBlockRun (fun i => v ((s + i) % k)) w L₀ r := by
      intro t ht i hi
      dsimp only
      rw [show s + (t * L₀ + i) = s + t * L₀ + i by omega]
      exact hrun t ht i hi
    have hres := universal_block_run_eigenfunction_and_two_q_adic_drift_plus
      hq hqodd hcodd hL₀ hw hunw hseg_run
    simpa [Nat.add_zero, Nat.mod_eq_of_lt hs] using hres
  · intro q c k s L₀ r x v w hq hqodd hcodd hk hs hL₀ hw hch hcyc hrun
    have hunw := unwrap_cyclic_minus_chain (s := s) (M := L₀ * r) hk hch hcyc
    have hseg_run : IsSegBlockRun (fun i => v ((s + i) % k)) w L₀ r := by
      intro t ht i hi
      dsimp only
      rw [show s + (t * L₀ + i) = s + t * L₀ + i by omega]
      exact hrun t ht i hi
    have hres := universal_block_run_eigenfunction_and_two_q_adic_drift_minus
      hq hqodd hcodd hL₀ hw hunw hseg_run
    simpa [Nat.add_zero, Nat.mod_eq_of_lt hs] using hres

/-- **UNIVERSAL CONSTANT-SHIFT-RUN (`L₀ = 1`) EIGENFUNCTION LAW (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ v₀ ≥ 1`)**:
Clean `L₀ = 1` specialization (`S₀ = v₀`, `N₀ = 1`): for ANY contiguous run of `r` equal shifts
`v ((s + t) % k) = v₀` (`t < r`) on ANY `q x ± c` cycle (`s < k`):
- **`(q : ℤ) ^ r * ((2 ^ v₀ - q) * x s ∓ c) = (2 : ℤ) ^ (v₀ * r) * ((2 ^ v₀ - q) * x ((s + r) % k) ∓ c)`**,
- **`2 * 2 ^ (v₀ * r) ∣ |(2 ^ v₀ - q) * x s ∓ c|`** AND **`2 * q ^ r ∣ |(2 ^ v₀ - q) * x ((s + r) % k) ∓ c|`**! -/
theorem universal_constant_shift_run_eigenfunction_plus_and_minus :
    (∀ {q c k s v₀ r : ℕ} {x v : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ k → s < k → 1 ≤ v₀ →
      CyclePlusChain q c x v k → x k = x 0 → (∀ t < r, v ((s + t) % k) = v₀) →
      let E_start : ℤ := ((2 : ℤ) ^ v₀ - (q : ℤ)) * (x s : ℤ) - (c : ℤ)
      let E_end : ℤ := ((2 : ℤ) ^ v₀ - (q : ℤ)) * (x ((s + r) % k) : ℤ) - (c : ℤ)
      (q : ℤ) ^ r * E_start = (2 : ℤ) ^ (v₀ * r) * E_end ∧
      2 * 2 ^ (v₀ * r) ∣ E_start.natAbs ∧
      2 * q ^ r ∣ E_end.natAbs ∧
      (E_start.natAbs ≠ 0 →
        twoVal E_start.natAbs = v₀ * r + twoVal E_end.natAbs ∧
        v₀ * r + 1 ≤ twoVal E_start.natAbs)) ∧
    (∀ {q c k s v₀ r : ℕ} {x v : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ k → s < k → 1 ≤ v₀ →
      CycleMinusChain q c x v k → x k = x 0 → (∀ t < r, v ((s + t) % k) = v₀) →
      let E_start : ℤ := ((2 : ℤ) ^ v₀ - (q : ℤ)) * (x s : ℤ) + (c : ℤ)
      let E_end : ℤ := ((2 : ℤ) ^ v₀ - (q : ℤ)) * (x ((s + r) % k) : ℤ) + (c : ℤ)
      (q : ℤ) ^ r * E_start = (2 : ℤ) ^ (v₀ * r) * E_end ∧
      2 * 2 ^ (v₀ * r) ∣ E_start.natAbs ∧
      2 * q ^ r ∣ E_end.natAbs ∧
      (E_start.natAbs ≠ 0 →
        twoVal E_start.natAbs = v₀ * r + twoVal E_end.natAbs ∧
        v₀ * r + 1 ≤ twoVal E_start.natAbs)) := by
  refine ⟨?_, ?_⟩
  · intro q c k s v₀ r x v hq hqodd hcodd hk hs hv₀ hch hcyc hrun
    have hbr : IsCyclicBlockRun v (fun _ => v₀) k s 1 r := by
      intro t ht i hi
      have hi0 : i = 0 := by omega
      subst hi0; simpa [mul_one, add_zero] using hrun t ht
    have h := universal_cyclic_block_run_eigenfunction_plus_and_minus.1
      hq hqodd hcodd hk hs le_rfl (fun _ _ => hv₀) hch hcyc hbr
    have hS : qShiftSum (fun _ => v₀) 1 = v₀ := by simp [qShiftSum]
    have hN : cycNum q (fun _ => v₀) 1 = 1 := by simp [cycNum, qShiftSum]
    dsimp only at h
    rw [hS, hN, one_mul, mul_one, pow_one] at h
    exact ⟨h.1, h.2.1, h.2.2.1, fun hne => ⟨(h.2.2.2.2 hne).1, (h.2.2.2.2 hne).2.2⟩⟩
  · intro q c k s v₀ r x v hq hqodd hcodd hk hs hv₀ hch hcyc hrun
    have hbr : IsCyclicBlockRun v (fun _ => v₀) k s 1 r := by
      intro t ht i hi
      have hi0 : i = 0 := by omega
      subst hi0; simpa [mul_one, add_zero] using hrun t ht
    have h := universal_cyclic_block_run_eigenfunction_plus_and_minus.2
      hq hqodd hcodd hk hs le_rfl (fun _ _ => hv₀) hch hcyc hbr
    have hS : qShiftSum (fun _ => v₀) 1 = v₀ := by simp [qShiftSum]
    have hN : cycNum q (fun _ => v₀) 1 = 1 := by simp [cycNum, qShiftSum]
    dsimp only at h
    rw [hS, hN, one_mul, mul_one, pow_one] at h
    exact ⟨h.1, h.2.1, h.2.2.1, fun hne => ⟨(h.2.2.2.2 hne).1, (h.2.2.2.2 hne).2.2⟩⟩

end UniversalBlockRunEigenfunction

/-! ## §2. Universal Canonical `ℤ_{(2)}` Rational Cycle Bridge (`∀ q ≥ 3` Odd, `∀ L₀ ≥ 1`, `∀ w`) -/

section CanonicalBlockRationalCycleBridge

/-- **UNIVERSAL CANONICAL `ℤ_{(2)}` RATIONAL CYCLE GENERATED BY ANY SHIFT BLOCK `w`**:
For EVERY odd `q ≥ 3`, EVERY `L₀ ≥ 1`, and EVERY positive `L₀`-step shift block `w`
(`∀ i < L₀, 1 ≤ w i`, `S₀ := qShiftSum w L₀`), setting `r i := cycNum q (rotSeq w L₀ (i % L₀)) L₀`:
1. `r 0 = cycNum q w L₀` (and `r L₀ = r 0`),
2. If `q ^ L₀ < 2 ^ S₀`, then `r` forms BOTH a `RationalQCycle` AND a `RationalQPlusCycle` of
   length `L₀` and odd denominator `d = 2 ^ S₀ - q ^ L₀`,
3. If `2 ^ S₀ < q ^ L₀`, then `r` forms a `RationalQMinusCycle` of length `L₀` and odd
   denominator `d = q ^ L₀ - 2 ^ S₀`,
4. Every rotated numerator obeys `(q - 2) * 2 ^ L₀ * r i ≤ 2 ^ S₀ * (q ^ L₀ - 2 ^ L₀)`! -/
theorem block_generates_canonical_rational_cycle {q L₀ : ℕ} {w : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hL₀ : 1 ≤ L₀) (hw : ∀ i < L₀, 1 ≤ w i) :
    let S₀ := qShiftSum w L₀
    let r : ℕ → ℕ := fun i => cycNum q (rotSeq w L₀ (i % L₀)) L₀
    r 0 = cycNum q w L₀ ∧
    (q ^ L₀ < 2 ^ S₀ →
      RationalQCycle q L₀ (2 ^ S₀ - q ^ L₀) r w ∧
      RationalQPlusCycle q L₀ (2 ^ S₀ - q ^ L₀) r w) ∧
    (2 ^ S₀ < q ^ L₀ →
      RationalQMinusCycle q L₀ (q ^ L₀ - 2 ^ S₀) r w) ∧
    (∀ i < L₀, (q - 2) * 2 ^ L₀ * r i ≤ 2 ^ S₀ * (q ^ L₀ - 2 ^ L₀)) := by
  intro S₀ r
  have hr0 : r 0 = cycNum q w L₀ := by
    dsimp only [r]
    apply cycNum_congr_loc L₀
    intro i hi
    simp only [rotSeq, Nat.zero_mod, zero_add, Nat.mod_eq_of_lt hi]
  have hrot_pos : ∀ j i, i < L₀ → 1 ≤ rotSeq w L₀ j i := fun j i _ =>
    hw ((j + i) % L₀) (Nat.mod_lt _ (by omega))
  have hr_odd : ∀ i ≤ L₀, 0 < r i ∧ r i % 2 = 1 := by
    intro i _
    have h := cycNum_odd_and_coprime_q (q := q) (k := L₀) (v := rotSeq w L₀ (i % L₀)) hqodd hL₀
      (hrot_pos (i % L₀))
    exact ⟨h.1, h.2.1⟩
  have hr_cyc : r L₀ = r 0 := by dsimp only [r]; rw [Nat.mod_self, Nat.zero_mod]
  have hconj : ∀ i < L₀, 2 ^ w i * r (i + 1) + q ^ L₀ = q * r i + 2 ^ S₀ := by
    intro i hi
    have h := exact_cycNum_one_step_conjugacy (q := q) (k := L₀) (j := i) (v := w) hL₀ hi
    dsimp only [r]
    rw [Nat.mod_eq_of_lt hi]
    exact h
  have hS_rot : ∀ j < L₀, qShiftSum (rotSeq w L₀ j) L₀ = S₀ := by
    intro j hj
    have hsplit : ∀ (f : ℕ → ℕ) a b, qShiftSum f (a + b) = qShiftSum f a + qShiftSum (fun i => f (a + i)) b := by
      intro f a b; induction b with
      | zero => simp [qShiftSum]
      | succ b ihb => rw [← Nat.add_assoc, qShiftSum, ihb, qShiftSum]; omega
    have h1 : qShiftSum (rotSeq w L₀ j) L₀ =
        qShiftSum (rotSeq w L₀ j) (L₀ - j) + qShiftSum (fun i => rotSeq w L₀ j ((L₀ - j) + i)) j := by
      rw [← hsplit (rotSeq w L₀ j) (L₀ - j) j, show L₀ - j + j = L₀ by omega]
    have h2 : qShiftSum w L₀ = qShiftSum w j + qShiftSum (fun i => w (j + i)) (L₀ - j) := by
      rw [← hsplit w j (L₀ - j), show j + (L₀ - j) = L₀ by omega]
    have hp1 : qShiftSum (rotSeq w L₀ j) (L₀ - j) = qShiftSum (fun i => w (j + i)) (L₀ - j) :=
      qShiftSum_congr_loc (L₀ - j) (fun i hi => by
        dsimp only [rotSeq]; rw [Nat.mod_eq_of_lt (by omega)])
    have hp2 : qShiftSum (fun i => rotSeq w L₀ j ((L₀ - j) + i)) j = qShiftSum w j :=
      qShiftSum_congr_loc j (fun i hi => by
        dsimp only [rotSeq]
        rw [show j + (L₀ - j + i) = L₀ + i by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])
    dsimp only [S₀]; omega
  refine ⟨hr0, ?_, ?_, ?_⟩
  · intro hlt
    have hstep : ∀ i < L₀, 1 ≤ w i ∧ 2 ^ w i * r (i + 1) = q * r i + (2 ^ S₀ - q ^ L₀) := by
      intro i hi
      have hc := hconj i hi
      exact ⟨hw i hi, by omega⟩
    exact ⟨⟨hr_odd, hr_cyc, hstep⟩, ⟨hr_odd, hr_cyc, hstep⟩⟩
  · intro hlt
    have hstep : ∀ i < L₀, 1 ≤ w i ∧ q ^ L₀ - 2 ^ S₀ < q * r i ∧
        2 ^ w i * r (i + 1) = q * r i - (q ^ L₀ - 2 ^ S₀) := by
      intro i hi
      have hc := hconj i hi
      have hpos_lhs : 0 < 2 ^ w i * r (i + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (hr_odd (i + 1) (by omega)).1
      exact ⟨hw i hi, by omega, by omega⟩
    exact ⟨hr_odd, hr_cyc, hstep⟩
  · intro i hi
    have hup := (cycNum_exact_upper_bound_and_peak_rigidity hq hL₀ (hrot_pos i)).1
    rw [hS_rot i hi] at hup
    dsimp only [r]; rw [Nat.mod_eq_of_lt hi]; exact hup

end CanonicalBlockRationalCycleBridge

/-! ## §3. Complete Four-Quadrant Universal Block-Run Repetition Ceilings (`∀ q ≥ 3` Odd, `∀ L₀ ≥ 1`, `∀ k ≥ 1`) -/

section FourQuadrantBlockRunCeilings

/-- **QUADRANT 1 — UNIVERSAL EXPANDING BLOCK-RUN CEILING ON `q x + 1` (`∀ q ≥ 3` Odd, `∀ L₀ ≥ 1`, `∀ q ^ L₀ < 2 ^ S₀`, `∀ k ≥ 1`)**:
For EVERY odd `q ≥ 3`, EVERY expanding positive `L₀`-step shift block `w` (`q ^ L₀ < 2 ^ S₀`,
`d := 2 ^ S₀ - q ^ L₀`, `N₀ := cycNum q w L₀`, `∀ i < L₀, cycNum q (rotSeq w L₀ i) L₀ ≤ R`, `1 ≤ R`),
EVERY `k`-step `q x + 1` cycle (`x k = x 0`), and EVERY contiguous `r`-fold cyclic repetition of `w`
starting at `s < k` with `d * x s ≠ N₀`:
1. **Exact Sharp Boosted Form**:
   **`2 ^ (S₀ * (k + (S₀ - L₀) * r)) < R ^ (S₀ - L₀) * 2 ^ ((S₀ - 1) * (S₀ - L₀)) * (N₀ + d + 1) ^ S₀ * q ^ (S₀ * k)`**,
2. **Clean `S₀`-th Root Form** (strictly beating `L₀ * r < k` for EVERY expanding block `w`!):
   **`2 ^ (k + (S₀ - L₀) * r) < R * 2 ^ (S₀ - L₀) * (N₀ + d + 1) * q ^ k`**! -/
theorem universal_expanding_block_run_ceiling_qx_plus_one
    {q k s L₀ r R : ℕ} {x v w : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hk : 1 ≤ k) (hs : s < k) (hL₀ : 1 ≤ L₀)
    (hw : ∀ i < L₀, 1 ≤ w i) (hexp : q ^ L₀ < 2 ^ qShiftSum w L₀)
    (hR1 : 1 ≤ R) (hR : ∀ i < L₀, cycNum q (rotSeq w L₀ i) L₀ ≤ R)
    (hch : PosQSyrChain q x v k) (hcyc : x k = x 0) (hrun : IsCyclicBlockRun v w k s L₀ r)
    (hne : (2 ^ qShiftSum w L₀ - q ^ L₀) * x s ≠ cycNum q w L₀) :
    let S₀ := qShiftSum w L₀
    let N₀ := cycNum q w L₀
    let d := 2 ^ S₀ - q ^ L₀
    2 ^ (S₀ * (k + (S₀ - L₀) * r)) <
      R ^ (S₀ - L₀) * 2 ^ ((S₀ - 1) * (S₀ - L₀)) * (N₀ + d + 1) ^ S₀ * q ^ (S₀ * k) ∧
    2 ^ (k + (S₀ - L₀) * r) < R * 2 ^ (S₀ - L₀) * (N₀ + d + 1) * q ^ k := by
  intro S₀ N₀ d
  have hS₀_gt : L₀ < S₀ := by
    have h2L_lt : 2 ^ L₀ < 2 ^ S₀ := lt_trans (Nat.pow_lt_pow_left (by omega) (by omega)) hexp
    by_contra hle; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show S₀ ≤ L₀ by omega); omega
  have hS₀_pos : 1 ≤ S₀ := by omega
  have hd_odd : d % 2 = 1 := by
    have h2ev := two_pow_even_of_pos hS₀_pos
    have hqod := odd_pow_of_odd hqodd L₀
    dsimp only [d, S₀] at h2ev ⊢; omega
  obtain ⟨hr0, hrc_imp, _, _⟩ := block_generates_canonical_rational_cycle hq hqodd hL₀ hw
  dsimp only at hr0
  have hrc : RationalQCycle q L₀ d (fun i => cycNum q (rotSeq w L₀ (i % L₀)) L₀) w := (hrc_imp hexp).1
  have hR_mod : ∀ i < L₀, cycNum q (rotSeq w L₀ (i % L₀)) L₀ ≤ R := by
    intro i hi; rw [Nat.mod_eq_of_lt hi]; exact hR i hi
  have hrep := universal_rational_cycle_two_adic_repulsion hq hqodd hL₀ hd_odd hrc hS₀_gt hR1 hR_mod
    hk hch hcyc (le_of_lt hs) (by rw [hr0]; exact hne)
  dsimp only at hrep; rw [hr0] at hrep
  have hch_cyc : CyclePlusChain q 1 x v k := hch
  have heig := universal_cyclic_block_run_eigenfunction_plus_and_minus.1
    hq hqodd (by decide : 1 % 2 = 1) hk hs hL₀ hw hch_cyc hcyc hrun
  dsimp only at heig
  have hΔ_eq : (2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀ = (d : ℤ) := by
    dsimp only [d]; exact_mod_cast (Nat.cast_sub (le_of_lt hexp)).symm
  have hE_eq : (((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (x s : ℤ) - ((1 * N₀ : ℕ) : ℤ)).natAbs =
      ((d * x s : ℤ) - (N₀ : ℤ)).natAbs := by
    rw [hΔ_eq, one_mul]
  have hE_ne : (((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (x s : ℤ) - ((1 * N₀ : ℕ) : ℤ)).natAbs ≠ 0 := by
    rw [hE_eq]; exact Int.natAbs_ne_zero.mpr (by intro hz; apply hne; exact_mod_cast sub_eq_zero.mp hz)
  have hval_ge : S₀ * r + 1 ≤ twoVal ((d * x s : ℤ) - (N₀ : ℤ)).natAbs := by
    rw [← hE_eq]; exact (heig.2.2.2.2 hE_ne).2.2
  have hpow_le : 2 ^ (S₀ * (k + (S₀ - L₀) * r)) * 2 ^ (S₀ - L₀) ≤
      2 ^ (S₀ * k) * (2 ^ twoVal ((d * x s : ℤ) - (N₀ : ℤ)).natAbs) ^ (S₀ - L₀) := by
    have h1 : 2 ^ (S₀ * r + 1) ≤ 2 ^ twoVal ((d * x s : ℤ) - (N₀ : ℤ)).natAbs :=
      Nat.pow_le_pow_right (by decide) hval_ge
    have h2 := Nat.pow_le_pow_left h1 (S₀ - L₀)
    have h3 := Nat.mul_le_mul_left (2 ^ (S₀ * k)) h2
    have hlhs : 2 ^ (S₀ * (k + (S₀ - L₀) * r)) * 2 ^ (S₀ - L₀) =
        2 ^ (S₀ * k) * (2 ^ (S₀ * r + 1)) ^ (S₀ - L₀) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1; ring
    rw [hlhs]; exact h3
  have hrhs_split : R ^ (S₀ - L₀) * 2 ^ (S₀ * (S₀ - L₀)) * (N₀ + d + 1) ^ S₀ * q ^ (S₀ * k) =
      (R ^ (S₀ - L₀) * 2 ^ ((S₀ - 1) * (S₀ - L₀)) * (N₀ + d + 1) ^ S₀ * q ^ (S₀ * k)) * 2 ^ (S₀ - L₀) := by
    have hexp2 : 2 ^ (S₀ * (S₀ - L₀)) = 2 ^ ((S₀ - 1) * (S₀ - L₀)) * 2 ^ (S₀ - L₀) := by
      rw [← pow_add]; congr 1
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hS₀_pos
      calc S₀ * (S₀ - L₀) = (m + 1) * (S₀ - L₀) := by rw [hm]
        _ = m * (S₀ - L₀) + (S₀ - L₀) := by ring
        _ = (S₀ - 1) * (S₀ - L₀) + (S₀ - L₀) := by rw [hm, Nat.add_sub_cancel]
    rw [hexp2]; ring
  have hlt_mul : 2 ^ (S₀ * (k + (S₀ - L₀) * r)) * 2 ^ (S₀ - L₀) <
      (R ^ (S₀ - L₀) * 2 ^ ((S₀ - 1) * (S₀ - L₀)) * (N₀ + d + 1) ^ S₀ * q ^ (S₀ * k)) * 2 ^ (S₀ - L₀) := by
    rw [← hrhs_split]; exact lt_of_le_of_lt hpow_le hrep
  have hsharp : 2 ^ (S₀ * (k + (S₀ - L₀) * r)) <
      R ^ (S₀ - L₀) * 2 ^ ((S₀ - 1) * (S₀ - L₀)) * (N₀ + d + 1) ^ S₀ * q ^ (S₀ * k) :=
    Nat.lt_of_mul_lt_mul_right hlt_mul
  refine ⟨hsharp, ?_⟩
  have hR_le : R ^ (S₀ - L₀) ≤ R ^ S₀ := Nat.pow_le_pow_right hR1 (by omega)
  have h2_le : 2 ^ ((S₀ - 1) * (S₀ - L₀)) ≤ 2 ^ (S₀ * (S₀ - L₀)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right (S₀ - L₀) (by omega))
  have hpow_lt : (2 ^ (k + (S₀ - L₀) * r)) ^ S₀ < (R * 2 ^ (S₀ - L₀) * (N₀ + d + 1) * q ^ k) ^ S₀ := by
    have hl : (2 ^ (k + (S₀ - L₀) * r)) ^ S₀ = 2 ^ (S₀ * (k + (S₀ - L₀) * r)) := by
      rw [← pow_mul, Nat.mul_comm]
    have hr : (R * 2 ^ (S₀ - L₀) * (N₀ + d + 1) * q ^ k) ^ S₀ =
        R ^ S₀ * 2 ^ (S₀ * (S₀ - L₀)) * (N₀ + d + 1) ^ S₀ * q ^ (S₀ * k) := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (S₀ - L₀) S₀, Nat.mul_comm k S₀]
    rw [hl, hr]
    calc 2 ^ (S₀ * (k + (S₀ - L₀) * r))
        < R ^ (S₀ - L₀) * 2 ^ ((S₀ - 1) * (S₀ - L₀)) * (N₀ + d + 1) ^ S₀ * q ^ (S₀ * k) := hsharp
      _ ≤ R ^ S₀ * 2 ^ (S₀ * (S₀ - L₀)) * (N₀ + d + 1) ^ S₀ * q ^ (S₀ * k) := by
            have h12 : R ^ (S₀ - L₀) * 2 ^ ((S₀ - 1) * (S₀ - L₀)) ≤ R ^ S₀ * 2 ^ (S₀ * (S₀ - L₀)) :=
              Nat.mul_le_mul hR_le h2_le
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h12)
  exact nat_lt_of_pow_lt_pow hpow_lt

/-- **QUADRANT 2 — UNIVERSAL CONTRACTING BLOCK-RUN CEILINGS ON `q x + c` & `q x + 1` (`∀ q ≥ 3` Odd, `∀ L₀ ≥ 1`, `∀ 2 ^ S₀ < q ^ L₀`)**:
1. **ALL odd `c ≥ 1`, `L₀ = 1`, `2 ^ v₀ < q` (ZERO CONSTANT!)**:
   On EVERY `k`-step `q x + c` cycle, EVERY contiguous `r`-step run of `v₀` obeys:
   **`v₀ * r + 1 ≤ twoVal ((q - 2 ^ v₀) * x s + c) ≤ v₀ * k ∧ r + 1 ≤ k`**!
   (Attained with LITERAL EXACT EQUALITY `r + 1 = k` on `5x + 1` `{1, 3}`, `{13, 33, 83}`, and
   `3x + 7 {5, 11}`, `3x + 5 {19, 31, 49}`, `3x + 13 {211..1121}`!)
2. **ALL `L₀ ≥ 1`, `2 ^ S₀ < q ^ L₀` on `q x + 1`**:
   **`(L₀ ∣ k → L₀ * (S₀ * r + 1) ≤ S₀ * k ∧ L₀ * r < k) ∧ 2 ^ (L₀ * (S₀ * r + 1)) ≤ R ^ L₀ * 2 ^ (L₀ * S₀) * 2 ^ (S₀ * k)`**! -/
theorem universal_contracting_block_run_ceiling_qx_plus_and_affine :
    (∀ {q c k s v₀ r : ℕ} {x v : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ k → s < k → 1 ≤ v₀ → 2 ^ v₀ < q →
      CyclePlusChain q c x v k → x k = x 0 → (∀ t < r, v ((s + t) % k) = v₀) →
      v₀ * r + 1 ≤ twoVal ((q - 2 ^ v₀) * x s + c) ∧
      twoVal ((q - 2 ^ v₀) * x s + c) ≤ v₀ * k ∧
      r + 1 ≤ k) ∧
    (∀ {q k s L₀ r R : ℕ} {x v w : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → 1 ≤ k → s < k → 1 ≤ L₀ →
      (∀ i < L₀, 1 ≤ w i) → 2 ^ qShiftSum w L₀ < q ^ L₀ →
      1 ≤ R → (∀ i < L₀, cycNum q (rotSeq w L₀ i) L₀ ≤ R) →
      PosQSyrChain q x v k → x k = x 0 → IsCyclicBlockRun v w k s L₀ r →
      let S₀ := qShiftSum w L₀
      (L₀ ∣ k → L₀ * (S₀ * r + 1) ≤ S₀ * k ∧ L₀ * r < k) ∧
      2 ^ (L₀ * (S₀ * r + 1)) ≤ R ^ L₀ * 2 ^ (L₀ * S₀) * 2 ^ (S₀ * k)) := by
  refine ⟨?_, ?_⟩
  · intro q c k s v₀ r x v hq hqodd hcodd hk hs hv₀ h2v hch hcyc hrun
    have haff_ch : PosQSyrAffineChain q c x v k := hch
    have hrep := universal_affine_q_minus_two_pow_v_zero_constant_repulsion
      hqodd hcodd hv₀ h2v hk haff_ch hcyc (le_of_lt hs)
    have heig := universal_constant_shift_run_eigenfunction_plus_and_minus.1
      hq hqodd hcodd hk hs hv₀ hch hcyc hrun
    dsimp only at heig
    have hE_eq : (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x s : ℤ) - (c : ℤ)).natAbs = (q - 2 ^ v₀) * x s + c := by
      have hz : ((2 : ℤ) ^ v₀ - (q : ℤ)) * (x s : ℤ) - (c : ℤ) =
          -((((q - 2 ^ v₀) * x s + c : ℕ) : ℤ)) := by
        push_cast [Nat.cast_sub (le_of_lt h2v)]; ring
      rw [hz, Int.natAbs_neg, Int.natAbs_natCast]
    have hE_ne : (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x s : ℤ) - (c : ℤ)).natAbs ≠ 0 := by
      rw [hE_eq]; omega
    have hval_ge : v₀ * r + 1 ≤ twoVal ((q - 2 ^ v₀) * x s + c) := by
      rw [← hE_eq]; exact (heig.2.2.2 hE_ne).2
    have hr1_le : r + 1 ≤ k := by
      by_contra hgt
      have hkr : k ≤ r := by omega
      have h1 : v₀ * k ≤ v₀ * r := Nat.mul_le_mul_left v₀ hkr
      omega
    exact ⟨hval_ge, hrep, hr1_le⟩
  · intro q k s L₀ r R x v w hq hqodd hk hs hL₀ hw hcon hR1 hR hch hcyc hrun
    set S₀ := qShiftSum w L₀
    set N₀ := cycNum q w L₀
    set d := q ^ L₀ - 2 ^ S₀
    have hS₀_pos : 1 ≤ S₀ := le_trans hL₀ (qShiftSum_pos_of_pos hw)
    have hd_pos : 0 < d := by dsimp only [d]; omega
    have hd_odd : d % 2 = 1 := by
      have h2ev := two_pow_even_of_pos hS₀_pos
      have hqod := odd_pow_of_odd hqodd L₀
      dsimp only [d]; omega
    obtain ⟨hr0, _, hrc_imp, _⟩ := block_generates_canonical_rational_cycle hq hqodd hL₀ hw
    dsimp only at hr0
    have hrc : RationalQMinusCycle q L₀ d (fun i => cycNum q (rotSeq w L₀ (i % L₀)) L₀) w := hrc_imp hcon
    have hR_mod : ∀ i < L₀, cycNum q (rotSeq w L₀ (i % L₀)) L₀ ≤ R := by
      intro i hi; rw [Nat.mod_eq_of_lt hi]; exact hR i hi
    have hrep := universal_negative_rational_cycle_two_adic_repulsion hqodd hL₀ hd_pos hd_odd hrc hR1 hR_mod
      hk hch hcyc (le_of_lt hs)
    dsimp only at hrep; rw [hr0] at hrep
    have hch_cyc : CyclePlusChain q 1 x v k := hch
    have heig := universal_cyclic_block_run_eigenfunction_plus_and_minus.1
      hq hqodd (by decide : 1 % 2 = 1) hk hs hL₀ hw hch_cyc hcyc hrun
    dsimp only at heig
    have hE_eq : (((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (x s : ℤ) - ((1 * N₀ : ℕ) : ℤ)).natAbs = d * x s + N₀ := by
      have hz : ((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (x s : ℤ) - ((1 * N₀ : ℕ) : ℤ) =
          -(((d * x s + N₀ : ℕ) : ℤ)) := by
        dsimp only [d]; push_cast [Nat.cast_sub (le_of_lt hcon)]; ring
      rw [hz, Int.natAbs_neg, Int.natAbs_natCast]
    have hN₀_pos : 0 < N₀ := (cycNum_odd_and_coprime_q hqodd hL₀ hw).1
    have hE_ne : (((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (x s : ℤ) - ((1 * N₀ : ℕ) : ℤ)).natAbs ≠ 0 := by
      rw [hE_eq]; omega
    have hval_ge : S₀ * r + 1 ≤ twoVal (d * x s + N₀) := by
      rw [← hE_eq]; exact (heig.2.2.2.2 hE_ne).2.2
    refine ⟨fun hdvd => ?_, ?_⟩
    · have h1 := hrep.1 hdvd
      have h2 : L₀ * (S₀ * r + 1) ≤ S₀ * k := le_trans (Nat.mul_le_mul_left L₀ hval_ge) h1
      have hlt : L₀ * r < k := by
        have hmul : S₀ * (L₀ * r) < S₀ * k := by
          have : S₀ * (L₀ * r) + L₀ = L₀ * (S₀ * r + 1) := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact ⟨h2, hlt⟩
    · exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L₀ hval_ge)) hrep.2

/-- **QUADRANTS 3 & 4 — UNIVERSAL DUAL `q x - 1` BLOCK-RUN REPETITION CEILINGS (`∀ q ≥ 3` Odd, `∀ L₀ ≥ 1`, `∀ k ≥ 1`)**:
1. **Expanding blocks `q ^ L₀ < 2 ^ S₀` (ZERO `(N₀ + d + 1)` FACTOR!)**:
   `2 ^ (S₀ * (k + (S₀ - L₀) * r)) < R ^ (S₀ - L₀) * 2 ^ ((S₀ - 1) * (S₀ - L₀)) * q ^ (S₀ * k)` AND
   **`2 ^ (k + (S₀ - L₀) * r) < R * 2 ^ (S₀ - L₀) * q ^ k`**!
2. **Contracting blocks `2 ^ S₀ < q ^ L₀` (`d * x s ≠ N₀`)**:
   `(L₀ ∣ k → N₀ < d * x s → L₀ * (S₀ * r + 1) ≤ S₀ * k ∧ L₀ * r < k) ∧ 2 ^ (L₀ * (S₀ * r + 1)) ≤ R ^ L₀ * 2 ^ (L₀ * S₀) * 2 ^ (S₀ * k)`!
3. **Contracting `L₀ = 1` (`2 ^ v₀ < q`, `1 < (q - 2 ^ v₀) * x s`, ZERO CONSTANT!)**:
   **`v₀ * r + 1 ≤ twoVal ((q - 2 ^ v₀) * x s - 1) ≤ v₀ * k ∧ r + 1 ≤ k`**! -/
theorem universal_dual_qx_minus_one_block_run_ceilings :
    (∀ {q k s L₀ r R : ℕ} {x v w : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → 1 ≤ k → s < k → 1 ≤ L₀ →
      (∀ i < L₀, 1 ≤ w i) → q ^ L₀ < 2 ^ qShiftSum w L₀ →
      1 ≤ R → (∀ i < L₀, cycNum q (rotSeq w L₀ i) L₀ ≤ R) →
      PosQSyrMinusChain q x v k → x k = x 0 → IsCyclicBlockRun v w k s L₀ r →
      let S₀ := qShiftSum w L₀
      2 ^ (S₀ * (k + (S₀ - L₀) * r)) <
        R ^ (S₀ - L₀) * 2 ^ ((S₀ - 1) * (S₀ - L₀)) * q ^ (S₀ * k) ∧
      2 ^ (k + (S₀ - L₀) * r) < R * 2 ^ (S₀ - L₀) * q ^ k) ∧
    (∀ {q k s L₀ r R : ℕ} {x v w : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → 1 ≤ k → s < k → 1 ≤ L₀ →
      (∀ i < L₀, 1 ≤ w i) → 2 ^ qShiftSum w L₀ < q ^ L₀ →
      1 ≤ R → (∀ i < L₀, cycNum q (rotSeq w L₀ i) L₀ ≤ R) →
      PosQSyrMinusChain q x v k → x k = x 0 → IsCyclicBlockRun v w k s L₀ r →
      (q ^ L₀ - 2 ^ qShiftSum w L₀) * x s ≠ cycNum q w L₀ →
      let S₀ := qShiftSum w L₀
      let N₀ := cycNum q w L₀
      let d := q ^ L₀ - 2 ^ S₀
      (L₀ ∣ k → N₀ < d * x s → L₀ * (S₀ * r + 1) ≤ S₀ * k ∧ L₀ * r < k) ∧
      2 ^ (L₀ * (S₀ * r + 1)) ≤ R ^ L₀ * 2 ^ (L₀ * S₀) * 2 ^ (S₀ * k)) ∧
    (∀ {q k s v₀ r : ℕ} {x v : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → 1 ≤ k → s < k → 1 ≤ v₀ → 2 ^ v₀ < q →
      PosQSyrMinusChain q x v k → x k = x 0 → (∀ t < r, v ((s + t) % k) = v₀) →
      1 < (q - 2 ^ v₀) * x s →
      v₀ * r + 1 ≤ twoVal ((q - 2 ^ v₀) * x s - 1) ∧
      twoVal ((q - 2 ^ v₀) * x s - 1) ≤ v₀ * k ∧
      r + 1 ≤ k) := by
  have toCycMinus : ∀ {q k : ℕ} {x v : ℕ → ℕ}, 3 ≤ q → PosQSyrMinusChain q x v k → CycleMinusChain q 1 x v k := by
    intro q k x v hq hch
    refine ⟨hch.1, fun i hi => ?_⟩
    have hxi := (hch.1 i (by omega)).1
    have hst := hch.2 i hi
    exact ⟨hst.1, by nlinarith, hst.2⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Quadrant 3: expanding block on `q x - 1`
    intro q k s L₀ r R x v w hq hqodd hk hs hL₀ hw hexp hR1 hR hch hcyc hrun
    set S₀ := qShiftSum w L₀
    set N₀ := cycNum q w L₀
    set d := 2 ^ S₀ - q ^ L₀
    have hS₀_gt : L₀ < S₀ := by
      have h2L_lt : 2 ^ L₀ < 2 ^ S₀ := lt_trans (Nat.pow_lt_pow_left (by omega) (by omega)) hexp
      by_contra hle; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show S₀ ≤ L₀ by omega); omega
    have hS₀_pos : 1 ≤ S₀ := by omega
    have hd_pos : 0 < d := by dsimp only [d]; omega
    have hd_odd : d % 2 = 1 := by
      have h2ev := two_pow_even_of_pos hS₀_pos
      have hqod := odd_pow_of_odd hqodd L₀
      dsimp only [d]; omega
    obtain ⟨hr0, hrc_imp, _, _⟩ := block_generates_canonical_rational_cycle hq hqodd hL₀ hw
    dsimp only at hr0
    have hrc : RationalQPlusCycle q L₀ d (fun i => cycNum q (rotSeq w L₀ (i % L₀)) L₀) w := (hrc_imp hexp).2
    have hR_mod : ∀ i < L₀, cycNum q (rotSeq w L₀ (i % L₀)) L₀ ≤ R := by
      intro i hi; rw [Nat.mod_eq_of_lt hi]; exact hR i hi
    have hrep := universal_qx_minus_negative_rational_repulsion hq hqodd hL₀ hd_pos hd_odd hrc hS₀_gt hR1 hR_mod
      hk hch hcyc (le_of_lt hs)
    dsimp only at hrep; rw [hr0] at hrep
    have heig := universal_cyclic_block_run_eigenfunction_plus_and_minus.2
      hq hqodd (by decide : 1 % 2 = 1) hk hs hL₀ hw (toCycMinus hq hch) hcyc hrun
    dsimp only at heig
    have hE_eq : (((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (x s : ℤ) + ((1 * N₀ : ℕ) : ℤ)).natAbs = d * x s + N₀ := by
      have hz : ((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (x s : ℤ) + ((1 * N₀ : ℕ) : ℤ) =
          ((d * x s + N₀ : ℕ) : ℤ) := by
        dsimp only [d]; push_cast [Nat.cast_sub (le_of_lt hexp)]; ring
      rw [hz, Int.natAbs_natCast]
    have hN₀_pos : 0 < N₀ := (cycNum_odd_and_coprime_q hqodd hL₀ hw).1
    have hE_ne : (((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (x s : ℤ) + ((1 * N₀ : ℕ) : ℤ)).natAbs ≠ 0 := by
      rw [hE_eq]; omega
    have hval_ge : S₀ * r + 1 ≤ twoVal (d * x s + N₀) := by
      rw [← hE_eq]; exact (heig.2.2.2.2 hE_ne).2.2
    have hpow_le : 2 ^ (S₀ * (k + (S₀ - L₀) * r)) * 2 ^ (S₀ - L₀) ≤
        2 ^ (S₀ * k) * (2 ^ twoVal (d * x s + N₀)) ^ (S₀ - L₀) := by
      have h1 : 2 ^ (S₀ * r + 1) ≤ 2 ^ twoVal (d * x s + N₀) :=
        Nat.pow_le_pow_right (by decide) hval_ge
      have h2 := Nat.mul_le_mul_left (2 ^ (S₀ * k)) (Nat.pow_le_pow_left h1 (S₀ - L₀))
      have hlhs : 2 ^ (S₀ * (k + (S₀ - L₀) * r)) * 2 ^ (S₀ - L₀) =
          2 ^ (S₀ * k) * (2 ^ (S₀ * r + 1)) ^ (S₀ - L₀) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      rw [hlhs]; exact h2
    have hrhs_split : R ^ (S₀ - L₀) * 2 ^ (S₀ * (S₀ - L₀)) * q ^ (S₀ * k) =
        (R ^ (S₀ - L₀) * 2 ^ ((S₀ - 1) * (S₀ - L₀)) * q ^ (S₀ * k)) * 2 ^ (S₀ - L₀) := by
      have hexp2 : 2 ^ (S₀ * (S₀ - L₀)) = 2 ^ ((S₀ - 1) * (S₀ - L₀)) * 2 ^ (S₀ - L₀) := by
        rw [← pow_add]; congr 1
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hS₀_pos
        calc S₀ * (S₀ - L₀) = (m + 1) * (S₀ - L₀) := by rw [hm]
          _ = m * (S₀ - L₀) + (S₀ - L₀) := by ring
          _ = (S₀ - 1) * (S₀ - L₀) + (S₀ - L₀) := by rw [hm, Nat.add_sub_cancel]
      rw [hexp2]; ring
    have hsharp : 2 ^ (S₀ * (k + (S₀ - L₀) * r)) <
        R ^ (S₀ - L₀) * 2 ^ ((S₀ - 1) * (S₀ - L₀)) * q ^ (S₀ * k) := by
      apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ (S₀ - L₀))
      rw [← hrhs_split]; exact lt_of_le_of_lt hpow_le hrep
    refine ⟨hsharp, ?_⟩
    have hR_le : R ^ (S₀ - L₀) ≤ R ^ S₀ := Nat.pow_le_pow_right hR1 (by omega)
    have h2_le : 2 ^ ((S₀ - 1) * (S₀ - L₀)) ≤ 2 ^ (S₀ * (S₀ - L₀)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right (S₀ - L₀) (by omega))
    have hpow_lt : (2 ^ (k + (S₀ - L₀) * r)) ^ S₀ < (R * 2 ^ (S₀ - L₀) * q ^ k) ^ S₀ := by
      have hl : (2 ^ (k + (S₀ - L₀) * r)) ^ S₀ = 2 ^ (S₀ * (k + (S₀ - L₀) * r)) := by
        rw [← pow_mul, Nat.mul_comm]
      have hr : (R * 2 ^ (S₀ - L₀) * q ^ k) ^ S₀ = R ^ S₀ * 2 ^ (S₀ * (S₀ - L₀)) * q ^ (S₀ * k) := by
        rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (S₀ - L₀) S₀, Nat.mul_comm k S₀]
      rw [hl, hr]
      exact lt_of_lt_of_le hsharp (Nat.mul_le_mul_right _ (Nat.mul_le_mul hR_le h2_le))
    exact nat_lt_of_pow_lt_pow hpow_lt
  · -- Quadrant 4: contracting block on `q x - 1`
    intro q k s L₀ r R x v w hq hqodd hk hs hL₀ hw hcon hR1 hR hch hcyc hrun hne
    set S₀ := qShiftSum w L₀
    set N₀ := cycNum q w L₀
    set d := q ^ L₀ - 2 ^ S₀
    have hS₀_pos : 1 ≤ S₀ := le_trans hL₀ (qShiftSum_pos_of_pos hw)
    have hd_odd : d % 2 = 1 := by
      have h2ev := two_pow_even_of_pos hS₀_pos
      have hqod := odd_pow_of_odd hqodd L₀
      dsimp only [d]; omega
    obtain ⟨hr0, _, hrc_imp, _⟩ := block_generates_canonical_rational_cycle hq hqodd hL₀ hw
    dsimp only at hr0
    have hrc : RationalQMinusCycle q L₀ d (fun i => cycNum q (rotSeq w L₀ (i % L₀)) L₀) w := hrc_imp hcon
    have hR_mod : ∀ i < L₀, cycNum q (rotSeq w L₀ (i % L₀)) L₀ ≤ R := by
      intro i hi; rw [Nat.mod_eq_of_lt hi]; exact hR i hi
    have hrep := universal_qx_minus_positive_rational_repulsion hqodd hL₀ hd_odd hrc hR1 hR_mod
      hk hch hcyc (le_of_lt hs) (by rw [hr0]; exact hne)
    dsimp only at hrep; rw [hr0] at hrep
    have heig := universal_cyclic_block_run_eigenfunction_plus_and_minus.2
      hq hqodd (by decide : 1 % 2 = 1) hk hs hL₀ hw (toCycMinus hq hch) hcyc hrun
    dsimp only at heig
    have hE_eq : (((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (x s : ℤ) + ((1 * N₀ : ℕ) : ℤ)).natAbs =
        ((d * x s : ℤ) - (N₀ : ℤ)).natAbs := by
      have hz : ((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (x s : ℤ) + ((1 * N₀ : ℕ) : ℤ) =
          -(((d : ℤ) * (x s : ℤ) - (N₀ : ℤ))) := by
        dsimp only [d]; push_cast [Nat.cast_sub (le_of_lt hcon)]; ring
      rw [hz, Int.natAbs_neg]
    have hE_ne : (((2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀) * (x s : ℤ) + ((1 * N₀ : ℕ) : ℤ)).natAbs ≠ 0 := by
      rw [hE_eq]; exact Int.natAbs_ne_zero.mpr (by intro hz; apply hne; exact_mod_cast sub_eq_zero.mp hz)
    have hval_ge : S₀ * r + 1 ≤ twoVal ((d * x s : ℤ) - (N₀ : ℤ)).natAbs := by
      rw [← hE_eq]; exact (heig.2.2.2.2 hE_ne).2.2
    refine ⟨fun hdvd hgt => ?_, ?_⟩
    · have hsub_eq : ((d * x s : ℤ) - (N₀ : ℤ)).natAbs = d * x s - N₀ := by
        have hz : ((d * x s : ℕ) : ℤ) - (N₀ : ℤ) = ((d * x s - N₀ : ℕ) : ℤ) := by
          rw [Nat.cast_sub (le_of_lt hgt)]
        rw [show (d : ℤ) * (x s : ℤ) = ((d * x s : ℕ) : ℤ) by push_cast; rfl, hz, Int.natAbs_natCast]
      have h1 := hrep.1 hdvd hgt
      rw [hsub_eq] at hval_ge
      have h2 : L₀ * (S₀ * r + 1) ≤ S₀ * k := le_trans (Nat.mul_le_mul_left L₀ hval_ge) h1
      have hlt : L₀ * r < k := by
        have hmul : S₀ * (L₀ * r) < S₀ * k := by
          have : S₀ * (L₀ * r) + L₀ = L₀ * (S₀ * r + 1) := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact ⟨h2, hlt⟩
    · exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L₀ hval_ge)) hrep.2
  · -- Contracting `L₀ = 1` on `q x - 1` (zero constant!)
    intro q k s v₀ r x v hq hqodd hk hs hv₀ h2v hch hcyc hrun hgt
    have hrep := universal_qx_minus_q_minus_two_pow_v_repulsion hqodd hv₀ h2v hk hch hcyc (le_of_lt hs) hgt
    have heig := universal_constant_shift_run_eigenfunction_plus_and_minus.2
      hq hqodd (by decide : 1 % 2 = 1) hk hs hv₀ (toCycMinus hq hch) hcyc hrun
    dsimp only at heig
    have hE_eq : (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x s : ℤ) + (1 : ℤ)).natAbs = (q - 2 ^ v₀) * x s - 1 := by
      have hz : ((2 : ℤ) ^ v₀ - (q : ℤ)) * (x s : ℤ) + (1 : ℤ) =
          -((((q - 2 ^ v₀) * x s - 1 : ℕ) : ℤ)) := by
        have hsub1 : ((((q - 2 ^ v₀) * x s - 1 : ℕ) : ℤ)) =
            (((q - 2 ^ v₀) * x s : ℕ) : ℤ) - 1 := by
          rw [Nat.cast_sub (le_of_lt hgt)]; norm_num
        rw [hsub1]; push_cast [Nat.cast_sub (le_of_lt h2v)]; ring
      rw [hz, Int.natAbs_neg, Int.natAbs_natCast]
    have hE_ne : (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x s : ℤ) + (1 : ℤ)).natAbs ≠ 0 := by
      rw [hE_eq]; omega
    have hval_ge : v₀ * r + 1 ≤ twoVal ((q - 2 ^ v₀) * x s - 1) := by
      rw [← hE_eq]; exact (heig.2.2.2 hE_ne).2
    have hr1_le : r + 1 ≤ k := by
      by_contra hgt_r
      have h1 : v₀ * k ≤ v₀ * r := Nat.mul_le_mul_left v₀ (by omega)
      omega
    exact ⟨hval_ge, hrep, hr1_le⟩

/-- **SHARP `3x ± 1`, AFFINE `3x + c` (`v₀ = 2`), AND MERSENNE `(2 ^ s - 1) x + 1` (`v₀ = s`) RUN CEILINGS**:
1. **Nontrivial `3x + 1` (`∀ i ≤ k, 1 < x i`), `v₀ = 2` run of length `r`**:
   - **`4 ^ (k + r) * 2 ^ twoVal (x ((s + r) % k) - 1) < 4 * 9 ^ k`** (exact endpoint-coupled ceiling!),
   - **`4 ^ (k + r) < 2 * 9 ^ k`** (twice sharper than `4 * 9 ^ k` via the `+ 1` parity boost!),
   - **`2 ≤ twoVal (x ((s + r) % k) - 1) → 2 ^ (k + r) < 3 ^ k`** (ZERO-CONSTANT whenever `x_end ≡ 1 (mod 4)`!).
2. **Universal Affine `3x + c` (`c` odd, `x s ≠ c`), `v₀ = 2` run of length `r`**:
   - **`4 ^ (k + r) < 2 * (2 * c + 1) ^ 2 * 9 ^ k`**!
3. **Dual `3x - 1` (`∀ k ≥ 1`), `v₀ = 2` run of length `r` (ZERO-CONSTANT!)**:
   - **`2 ^ (k + r) < 3 ^ k`** (equivalently `4 ^ (k + r) < 9 ^ k`, attained at razor-edge `8 < 9` on `{5, 7}`!).
4. **Mersenne `(2 ^ m - 1) x + 1` (`∀ m ≥ 2`, `1 < x ((s + r) % k)`), `v₀ = m` run of length `r` (ZERO-CONSTANT!)**:
   - **`m * r + twoVal (x ((s + r) % k) - 1) ≤ m * k ∧ r + 1 ≤ k`** (combining simultaneous `2^a * (2^m - 1)^r ∣ (x_end - 1)`!). -/
theorem collatz_sharp_v2_and_mersenne_run_ceilings :
    (∀ {k s r : ℕ} {x v : ℕ → ℕ},
      1 ≤ k → s < k → PosQSyrChain 3 x v k → x k = x 0 → (∀ i ≤ k, 1 < x i) →
      (∀ t < r, v ((s + t) % k) = 2) →
      4 ^ (k + r) * 2 ^ twoVal (x ((s + r) % k) - 1) < 4 * 9 ^ k ∧
      4 ^ (k + r) < 2 * 9 ^ k ∧
      (2 ≤ twoVal (x ((s + r) % k) - 1) → 2 ^ (k + r) < 3 ^ k)) ∧
    (∀ {c k s r : ℕ} {x v : ℕ → ℕ},
      c % 2 = 1 → 1 ≤ k → s < k → CyclePlusChain 3 c x v k → x k = x 0 → x s ≠ c →
      (∀ t < r, v ((s + t) % k) = 2) →
      4 ^ (k + r) < 2 * (2 * c + 1) ^ 2 * 9 ^ k) ∧
    (∀ {k s r : ℕ} {x v : ℕ → ℕ},
      1 ≤ k → s < k → PosQSyrMinusChain 3 x v k → x k = x 0 →
      (∀ t < r, v ((s + t) % k) = 2) →
      2 ^ (k + r) < 3 ^ k) ∧
    (∀ {m k s r : ℕ} {x v : ℕ → ℕ},
      2 ≤ m → 1 ≤ k → s < k → PosQSyrChain (2 ^ m - 1) x v k → x k = x 0 →
      1 < x ((s + r) % k) → (∀ t < r, v ((s + t) % k) = m) →
      m * r + twoVal (x ((s + r) % k) - 1) ≤ m * k ∧ r + 1 ≤ k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Nontrivial `3x + 1`, `v₀ = 2`
    intro k s r x v hk hs hch hcyc hnontriv hrun
    have hch_cyc : CyclePlusChain 3 1 x v k := hch
    have heig := universal_constant_shift_run_eigenfunction_plus_and_minus.1
      (q := 3) (c := 1) (v₀ := 2) (by decide) (by decide) (by decide) hk hs (by decide) hch_cyc hcyc hrun
    dsimp only at heig
    have hxs_gt1 : 1 < x s := hnontriv s (le_of_lt hs)
    have hxe_gt1 : 1 < x ((s + r) % k) := hnontriv ((s + r) % k) (le_of_lt (Nat.mod_lt _ (by omega)))
    have hEs : (((2 : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) * (x s : ℤ) - ((1 : ℕ) : ℤ)).natAbs = x s - 1 := by
      have hz : ((2 : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) * (x s : ℤ) - ((1 : ℕ) : ℤ) = ((x s - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hxs_gt1)]; norm_num
      rw [hz, Int.natAbs_natCast]
    have hEe : (((2 : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) * (x ((s + r) % k) : ℤ) - ((1 : ℕ) : ℤ)).natAbs = x ((s + r) % k) - 1 := by
      have hz : ((2 : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) * (x ((s + r) % k) : ℤ) - ((1 : ℕ) : ℤ) =
          ((x ((s + r) % k) - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hxe_gt1)]; norm_num
      rw [hz, Int.natAbs_natCast]
    have hEs_ne : (((2 : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) * (x s : ℤ) - ((1 : ℕ) : ℤ)).natAbs ≠ 0 := by rw [hEs]; omega
    have hdrift : twoVal (x s - 1) = 2 * r + twoVal (x ((s + r) % k) - 1) := by
      rw [← hEs, ← hEe]; exact (heig.2.2.2 hEs_ne).1
    have hge1 : 1 ≤ twoVal (x ((s + r) % k) - 1) := by
      have hge := (heig.2.2.2 hEs_ne).2
      rw [hEs, hdrift] at hge; omega
    have h94 := (collatz_cycle_trailing_zeros_nine_fourths_entropy hk hch hcyc hnontriv s (le_of_lt hs)).2.2
    rw [hdrift, pow_add, show 2 ^ (2 * r) = 4 ^ r by rw [pow_mul]; norm_num, ← mul_assoc, ← pow_add] at h94
    refine ⟨h94, ?_, fun hge2 => ?_⟩
    · have h2le : 2 ≤ 2 ^ twoVal (x ((s + r) % k) - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ twoVal (x ((s + r) % k) - 1) := Nat.pow_le_pow_right (by decide) hge1
      have hmul : 4 ^ (k + r) * 2 < 4 * 9 ^ k := lt_of_le_of_lt (Nat.mul_le_mul_left _ h2le) h94
      omega
    · have h4le : 4 ≤ 2 ^ twoVal (x ((s + r) % k) - 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ twoVal (x ((s + r) % k) - 1) := Nat.pow_le_pow_right (by decide) hge2
      have h4lt : 4 ^ (k + r) < 9 ^ k := by
        have hmul : 4 ^ (k + r) * 4 < 4 * 9 ^ k := lt_of_le_of_lt (Nat.mul_le_mul_left _ h4le) h94
        omega
      have hsq : (2 ^ (k + r)) ^ 2 < (3 ^ k) ^ 2 := by
        have h1 : (2 ^ (k + r)) ^ 2 = 4 ^ (k + r) := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
        have h2 : (3 ^ k) ^ 2 = 9 ^ k := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
        rw [h1, h2]; exact h4lt
      exact nat_lt_of_pow_lt_pow hsq
  · -- Part 2: Universal affine `3x + c`, `v₀ = 2`
    intro c k s r x v hcodd hk hs hch hcyc hne hrun
    have haff : PosQSyrAffineChain 3 c x v k := hch
    have hrep := universal_affine_three_x_plus_c_nine_fourths_repulsion hcodd hk haff hcyc (le_of_lt hs) hne
    have heig := universal_constant_shift_run_eigenfunction_plus_and_minus.1
      (q := 3) (c := c) (v₀ := 2) (by decide) (by decide) hcodd hk hs (by decide) hch hcyc hrun
    dsimp only at heig
    have hEs : (((2 : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) * (x s : ℤ) - (c : ℤ)).natAbs = ((x s : ℤ) - (c : ℤ)).natAbs := by
      congr 1; norm_num
    have hEs_ne : (((2 : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) * (x s : ℤ) - (c : ℤ)).natAbs ≠ 0 := by
      rw [hEs]; exact Int.natAbs_ne_zero.mpr (by omega)
    have hval_ge : 2 * r + 1 ≤ twoVal ((x s : ℤ) - (c : ℤ)).natAbs := by
      rw [← hEs]; exact (heig.2.2.2 hEs_ne).2
    have h2le : 2 * 4 ^ r ≤ 2 ^ twoVal ((x s : ℤ) - (c : ℤ)).natAbs := by
      have h1 : 2 * 4 ^ r = 2 ^ (2 * r + 1) := by rw [pow_succ', pow_mul]; norm_num
      rw [h1]; exact Nat.pow_le_pow_right (by decide) hval_ge
    have hmul : 2 * 4 ^ (k + r) < 4 * (2 * c + 1) ^ 2 * 9 ^ k := by
      have h1 : 2 * 4 ^ (k + r) = 4 ^ k * (2 * 4 ^ r) := by rw [pow_add]; ring
      rw [h1]; exact lt_of_le_of_lt (Nat.mul_le_mul_left (4 ^ k) h2le) hrep
    linarith [hmul]
  · -- Part 3: Dual `3x - 1`, `v₀ = 2` (ZERO-CONSTANT `2 ^ (k + r) < 3 ^ k`!)
    intro k s r x v hk hs hch hcyc hrun
    have hch_m : CycleMinusChain 3 1 x v k :=
      ⟨hch.1, fun i hi => ⟨(hch.2 i hi).1, by have := (hch.1 i (by omega)).1; omega, (hch.2 i hi).2⟩⟩
    have heig := universal_constant_shift_run_eigenfunction_plus_and_minus.2
      (q := 3) (c := 1) (v₀ := 2) (by decide) (by decide) (by decide) hk hs (by decide) hch_m hcyc hrun
    dsimp only at heig
    have hEs : (((2 : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) * (x s : ℤ) + ((1 : ℕ) : ℤ)).natAbs = x s + 1 := by
      have hz : ((2 : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) * (x s : ℤ) + ((1 : ℕ) : ℤ) = ((x s + 1 : ℕ) : ℤ) := by
        push_cast; norm_num
      rw [hz, Int.natAbs_natCast]
    have hEs_ne : (((2 : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) * (x s : ℤ) + ((1 : ℕ) : ℤ)).natAbs ≠ 0 := by rw [hEs]; omega
    have hval_ge : 2 * r + 1 ≤ twoVal (x s + 1) := by
      rw [← hEs]; exact (heig.2.2.2 hEs_ne).2
    have h94 := (collatz_minus_cycle_trailing_ones_nine_fourths_entropy hk hch hcyc s (le_of_lt hs)).2.2
    have h2le : 2 * 4 ^ r ≤ 2 ^ twoVal (x s + 1) := by
      have h1 : 2 * 4 ^ r = 2 ^ (2 * r + 1) := by rw [pow_succ', pow_mul]; norm_num
      rw [h1]; exact Nat.pow_le_pow_right (by decide) hval_ge
    have h4lt : 4 ^ (k + r) < 9 ^ k := by
      have h1 : 2 * 4 ^ (k + r) = 4 ^ k * (2 * 4 ^ r) := by rw [pow_add]; ring
      have hmul : 2 * 4 ^ (k + r) < 2 * 9 ^ k := by
        rw [h1]; exact lt_of_le_of_lt (Nat.mul_le_mul_left (4 ^ k) h2le) h94
      omega
    have hsq : (2 ^ (k + r)) ^ 2 < (3 ^ k) ^ 2 := by
      have h1 : (2 ^ (k + r)) ^ 2 = 4 ^ (k + r) := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      have h2 : (3 ^ k) ^ 2 = 9 ^ k := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      rw [h1, h2]; exact h4lt
    exact nat_lt_of_pow_lt_pow hsq
  · -- Part 4: Mersenne `(2 ^ m - 1) x + 1`, `v₀ = m` (ZERO-CONSTANT!)
    intro m k s r x v hm hk hs hch hcyc hxe_gt1 hrun
    have h2m_ge4 : 4 ≤ 2 ^ m := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    have hq_ge3 : 3 ≤ 2 ^ m - 1 := by omega
    have hq_odd : (2 ^ m - 1) % 2 = 1 := by
      have h2ev := two_pow_even_of_pos (show 1 ≤ m by omega); omega
    have hch_cyc : CyclePlusChain (2 ^ m - 1) 1 x v k := hch
    have heig := universal_constant_shift_run_eigenfunction_plus_and_minus.1
      (q := 2 ^ m - 1) (c := 1) (v₀ := m) hq_ge3 hq_odd (by decide) hk hs (by omega) hch_cyc hcyc hrun
    dsimp only at heig
    have hEe : (((2 : ℤ) ^ m - ((2 ^ m - 1 : ℕ) : ℤ)) * (x ((s + r) % k) : ℤ) - ((1 : ℕ) : ℤ)).natAbs =
        x ((s + r) % k) - 1 := by
      have hz : ((2 : ℤ) ^ m - ((2 ^ m - 1 : ℕ) : ℤ)) * (x ((s + r) % k) : ℤ) - ((1 : ℕ) : ℤ) =
          ((x ((s + r) % k) - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hxe_gt1), Nat.cast_sub (by omega : 1 ≤ 2 ^ m)]; push_cast; ring
      rw [hz, Int.natAbs_natCast]
    have hq_dvd : (2 ^ m - 1) ^ r ∣ (x ((s + r) % k) - 1) := by
      have h2q := heig.2.2.1; rw [hEe] at h2q
      exact dvd_trans (dvd_mul_left _ 2) h2q
    have hpos_end : 0 < x ((s + r) % k) - 1 := by omega
    obtain ⟨hfac, hstrip_odd⟩ := twoVal_mul_stripTwos hpos_end
    have h2_dvd : 2 ^ twoVal (x ((s + r) % k) - 1) ∣ (x ((s + r) % k) - 1) :=
      ⟨stripTwos (x ((s + r) % k) - 1), hfac.symm⟩
    have hcop : Nat.Coprime (2 ^ twoVal (x ((s + r) % k) - 1)) ((2 ^ m - 1) ^ r) :=
      ((coprime_two_of_odd hq_odd).pow_left _).pow_right _
    have hjoint_dvd : 2 ^ twoVal (x ((s + r) % k) - 1) * (2 ^ m - 1) ^ r ∣ (x ((s + r) % k) - 1) :=
      hcop.mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd
    have hsim := (mersenne_q_plus_simultaneous_two_adic_q_adic_repulsion hm hk hch hcyc
      (le_of_lt (Nat.mod_lt _ (by omega))) hxe_gt1 hjoint_dvd).1
    have ha_ge1 : 1 ≤ twoVal (x ((s + r) % k) - 1) := by
      have hxe_odd : x ((s + r) % k) % 2 = 1 := (hch.1 ((s + r) % k) (le_of_lt (Nat.mod_lt _ (by omega)))).2
      by_contra h0
      have htv0 : twoVal (x ((s + r) % k) - 1) = 0 := by omega
      rw [htv0, pow_zero, one_mul] at hfac; omega
    have hr1_le : r + 1 ≤ k := by
      by_contra hgt
      have h1 : m * k ≤ m * r := Nat.mul_le_mul_left m (by omega)
      omega
    exact ⟨hsim, hr1_le⟩

/-- **EXPLICIT `3x + 1` HIGHER-ORDER BLOCK-RUN CEILINGS (`w = (3), (1, 3), (2, 3), (1, 1, 3), (1, 2, 2), (1, 2), (1, 1, 2)`)**:
Every single expanding block strictly beats BOTH the length bound `r < k / L₀` AND the naive
`x_min ≥ 3` shift-sum bound `(log₂(10/3) - 1) / (S₀ - L₀) · k` simultaneously! -/
theorem collatz_explicit_higher_order_block_run_ceilings {k s r : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hs : s < k) (hch : PosQSyrChain 3 x v k) (hcyc : x k = x 0) :
    ((∀ t < r, v ((s + t) % k) = 3) →
      2 ^ (3 * (k + 2 * r)) < 5488 * 27 ^ k ∧ 2 ^ (k + 2 * r) < 28 * 3 ^ k) ∧
    (IsCyclicBlockRun v (fun i => if i % 2 = 0 then 1 else 3) k s 2 r →
      2 ^ (k + 2 * r) < 572 * 3 ^ k) ∧
    (IsCyclicBlockRun v (fun i => if i % 2 = 0 then 2 else 3) k s 2 r →
      2 ^ (k + 3 * r) < 2728 * 3 ^ k) ∧
    (IsCyclicBlockRun v (fun i => if i % 3 = 2 then 3 else 1) k s 3 r →
      2 ^ (k + 2 * r) < 4900 * 3 ^ k) ∧
    (IsCyclicBlockRun v (fun i => if i % 3 = 0 then 1 else 2) k s 3 r →
      2 ^ (k + 2 * r) < 4292 * 3 ^ k) ∧
    (IsCyclicBlockRun v (fun i => if i % 2 = 0 then 1 else 2) k s 2 r →
      (2 ∣ k → 2 * r + 1 ≤ k) ∧ 2 ^ (6 * r + 2) ≤ 3136 * 2 ^ (3 * k)) ∧
    (IsCyclicBlockRun v (fun i => if i % 3 = 2 then 2 else 1) k s 3 r →
      (3 ∣ k → 3 * r + 1 ≤ k) ∧ 2 ^ (12 * r + 3) ≤ 29 ^ 3 * 2 ^ 12 * 2 ^ (4 * k)) := by
  have hxs_pos : 0 < x s := (hch.1 s (le_of_lt hs)).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `w = (3)`: `L₀ = 1, S₀ = 3, d = 5, N₀ = 1, R = 1`
    intro hrun
    have hbr : IsCyclicBlockRun v (fun _ => 3) k s 1 r := by
      intro t ht i hi; have hi0 : i = 0 := by omega
      subst hi0; simpa [mul_one, add_zero] using hrun t ht
    have hR : ∀ i < 1, cycNum 3 (rotSeq (fun _ => 3) 1 i) 1 ≤ 1 := by
      intro i hi; have hi0 : i = 0 := by omega
      subst hi0; decide
    have hne : (2 ^ qShiftSum (fun _ => 3) 1 - 3 ^ 1) * x s ≠ cycNum 3 (fun _ => 3) 1 := by
      have hS : qShiftSum (fun _ => 3) 1 = 3 := by decide
      have hN : cycNum 3 (fun _ => 3) 1 = 1 := by decide
      rw [hS, hN]; omega
    have h := universal_expanding_block_run_ceiling_qx_plus_one
      (q := 3) (L₀ := 1) (R := 1) (w := fun _ => 3)
      (by decide) (by decide) hk hs le_rfl (fun _ _ => by decide) (by decide)
      le_rfl hR hch hcyc hbr hne
    have hS : qShiftSum (fun _ => 3) 1 = 3 := by decide
    have hN : cycNum 3 (fun _ => 3) 1 = 1 := by decide
    dsimp only at h; rw [hS, hN] at h
    have h27 : 3 ^ (3 * k) = 27 ^ k := by rw [pow_mul]; norm_num
    rw [h27] at h
    simpa only [show (3 : ℕ) - 1 = 2 by rfl, show 2 ^ 3 - 3 ^ 1 = 5 by rfl,
      show 1 ^ 2 * 2 ^ (2 * 2) * (1 + 5 + 1) ^ 3 = 5488 by decide,
      show 1 * 2 ^ 2 * (1 + 5 + 1) = 28 by decide] using h
  · -- `w = (1, 3)`: `L₀ = 2, S₀ = 4, d = 7, N₀ = 5, R = 11`
    intro hrun
    let w : ℕ → ℕ := fun i => if i % 2 = 0 then 1 else 3
    have hw : ∀ i < 2, 1 ≤ w i := by
      intro i hi; have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
    have hR : ∀ i < 2, cycNum 3 (rotSeq w 2 i) 2 ≤ 11 := by
      intro i hi; have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
    have hS : qShiftSum w 2 = 4 := by decide
    have hN : cycNum 3 w 2 = 5 := by decide
    have h := (universal_expanding_block_run_ceiling_qx_plus_one
      (q := 3) (L₀ := 2) (R := 11) (w := w)
      (by decide) (by decide) hk hs (by decide) hw (by decide) (by decide) hR
      hch hcyc hrun (by rw [hS, hN]; omega)).2
    rw [hS, hN] at h
    simpa only [show (4 : ℕ) - 2 = 2 by rfl, show 2 ^ 4 - 3 ^ 2 = 7 by rfl,
      show 11 * 2 ^ 2 * (5 + 7 + 1) = 572 by decide] using h
  · -- `w = (2, 3)`: `L₀ = 2, S₀ = 5, d = 23, N₀ = 7, R = 11`
    intro hrun
    let w : ℕ → ℕ := fun i => if i % 2 = 0 then 2 else 3
    have hw : ∀ i < 2, 1 ≤ w i := by
      intro i hi; have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
    have hR : ∀ i < 2, cycNum 3 (rotSeq w 2 i) 2 ≤ 11 := by
      intro i hi; have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
    have hS : qShiftSum w 2 = 5 := by decide
    have hN : cycNum 3 w 2 = 7 := by decide
    have h := (universal_expanding_block_run_ceiling_qx_plus_one
      (q := 3) (L₀ := 2) (R := 11) (w := w)
      (by decide) (by decide) hk hs (by decide) hw (by decide) (by decide) hR
      hch hcyc hrun (by rw [hS, hN]; omega)).2
    rw [hS, hN] at h
    simpa only [show (5 : ℕ) - 2 = 3 by rfl, show 2 ^ 5 - 3 ^ 2 = 23 by rfl,
      show 11 * 2 ^ 3 * (7 + 23 + 1) = 2728 by decide] using h
  · -- `w = (1, 1, 3)`: `L₀ = 3, S₀ = 5, d = 5, N₀ = 19, R = 49`
    intro hrun
    let w : ℕ → ℕ := fun i => if i % 3 = 2 then 3 else 1
    have hw : ∀ i < 3, 1 ≤ w i := by
      intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hR : ∀ i < 3, cycNum 3 (rotSeq w 3 i) 3 ≤ 49 := by
      intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hS : qShiftSum w 3 = 5 := by decide
    have hN : cycNum 3 w 3 = 19 := by decide
    have h := (universal_expanding_block_run_ceiling_qx_plus_one
      (q := 3) (L₀ := 3) (R := 49) (w := w)
      (by decide) (by decide) hk hs (by decide) hw (by decide) (by decide) hR
      hch hcyc hrun (by rw [hS, hN]; omega)).2
    rw [hS, hN] at h
    simpa only [show (5 : ℕ) - 3 = 2 by rfl, show 2 ^ 5 - 3 ^ 3 = 5 by rfl,
      show 49 * 2 ^ 2 * (19 + 5 + 1) = 4900 by decide] using h
  · -- `w = (1, 2, 2)`: `L₀ = 3, S₀ = 5, d = 5, N₀ = 23, R = 37`
    intro hrun
    let w : ℕ → ℕ := fun i => if i % 3 = 0 then 1 else 2
    have hw : ∀ i < 3, 1 ≤ w i := by
      intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hR : ∀ i < 3, cycNum 3 (rotSeq w 3 i) 3 ≤ 37 := by
      intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hS : qShiftSum w 3 = 5 := by decide
    have hN : cycNum 3 w 3 = 23 := by decide
    have h := (universal_expanding_block_run_ceiling_qx_plus_one
      (q := 3) (L₀ := 3) (R := 37) (w := w)
      (by decide) (by decide) hk hs (by decide) hw (by decide) (by decide) hR
      hch hcyc hrun (by rw [hS, hN]; omega)).2
    rw [hS, hN] at h
    simpa only [show (5 : ℕ) - 3 = 2 by rfl, show 2 ^ 5 - 3 ^ 3 = 5 by rfl,
      show 37 * 2 ^ 2 * (23 + 5 + 1) = 4292 by decide] using h
  · -- `w = (1, 2)`: `L₀ = 2, S₀ = 3, d = 1, N₀ = 5, R = 7`
    intro hrun
    let w : ℕ → ℕ := fun i => if i % 2 = 0 then 1 else 2
    have hw : ∀ i < 2, 1 ≤ w i := by
      intro i hi; have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
    have hR : ∀ i < 2, cycNum 3 (rotSeq w 2 i) 2 ≤ 7 := by
      intro i hi; have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
    have hS : qShiftSum w 2 = 3 := by decide
    have h := universal_contracting_block_run_ceiling_qx_plus_and_affine.2
      (q := 3) (L₀ := 2) (R := 7) (w := w)
      (by decide) (by decide) hk hs (by decide) hw (by decide) (by decide) hR
      hch hcyc hrun
    dsimp only at h; rw [hS] at h
    refine ⟨fun h2k => by have := (h.1 h2k).2; omega, ?_⟩
    simpa only [show 2 * (3 * r + 1) = 6 * r + 2 by ring,
      show 7 ^ 2 * 2 ^ (2 * 3) = 3136 by decide] using h.2
  · -- `w = (1, 1, 2)`: `L₀ = 3, S₀ = 4, d = 11, N₀ = 19, R = 29`
    intro hrun
    let w : ℕ → ℕ := fun i => if i % 3 = 2 then 2 else 1
    have hw : ∀ i < 3, 1 ≤ w i := by
      intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hR : ∀ i < 3, cycNum 3 (rotSeq w 3 i) 3 ≤ 29 := by
      intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hS : qShiftSum w 3 = 4 := by decide
    have h := universal_contracting_block_run_ceiling_qx_plus_and_affine.2
      (q := 3) (L₀ := 3) (R := 29) (w := w)
      (by decide) (by decide) hk hs (by decide) hw (by decide) (by decide) hR
      hch hcyc hrun
    dsimp only at h; rw [hS] at h
    refine ⟨fun h3k => by have := (h.1 h3k).2; omega, ?_⟩
    simpa only [show 3 * (4 * r + 1) = 12 * r + 3 by ring, show 3 * 4 = 12 by rfl] using h.2

end FourQuadrantBlockRunCeilings

/-! ## §4. Mandatory Triple Falsification (`3x - 1`, ALL 3 Genuine `5x + 1` Cycles, & `ℤ_{(2)}` Rational / Affine Cycles) -/

section TripleFalsification

/-- **TRIPLE FALSIFICATION 1 — `3x - 1` (`{5, 7}` & `{17..91}`): TRIPLE LITERAL EXACT EQUALITY + RAZOR-EDGE `8 < 9`**:
- On `{5, 7}` (`v = (1, 2)`, `k = 2`):
  * `v₀ = 1, r = 1` (`5 → 7`): LITERAL EXACT EQUALITY `5 - 1 = 4 = 2 * 2 ^ 1`, `7 - 1 = 6 = 2 * 3 ^ 1`,
    `twoVal 4 = 2 = 1 + twoVal 6`, AND `r + 1 = 2 = k`!
  * `v₀ = 2, r = 1` (`7 → 5`): LITERAL EXACT EQUALITY `7 + 1 = 8 = 2 * 4 ^ 1`, `5 + 1 = 6 = 2 * 3 ^ 1`,
    `twoVal 8 = 3 = 2 + twoVal 6`, AND razor-edge ZERO-CONSTANT `2 ^ (2 + 1) = 8 < 9 = 3 ^ 2`!
- On `{17, 25, 37, 55, 41, 61, 91}` (`v = (1, 1, 1, 2, 1, 1, 4)`, `k = 7`):
  * `v₀ = 1, r = 3` (`17 → 25 → 37 → 55`): LITERAL EXACT EQUALITY `17 - 1 = 16 = 2 * 2 ^ 3`,
    `55 - 1 = 54 = 2 * 3 ^ 3`, `3 ^ 3 * 16 = 2 ^ 3 * 54`, `twoVal 16 = 4 = 3 + twoVal 54`! -/
theorem falsification_three_x_minus_one_triple_exact_run_sharpness :
    syracuseMinusIter 2 5 = 5 ∧
    (5 - 1 = 2 * 2 ^ 1 ∧ 7 - 1 = 2 * 3 ^ 1 ∧ 3 ^ 1 * (5 - 1) = 2 ^ 1 * (7 - 1) ∧
      twoVal (5 - 1) = 1 + twoVal (7 - 1) ∧ 1 + 1 = 2) ∧
    (7 + 1 = 2 * 4 ^ 1 ∧ 5 + 1 = 2 * 3 ^ 1 ∧ 3 ^ 1 * (7 + 1) = 4 ^ 1 * (5 + 1) ∧
      twoVal (7 + 1) = 2 + twoVal (5 + 1) ∧ 2 ^ (2 + 1) < 3 ^ 2) ∧
    syracuseMinusIter 7 17 = 17 ∧
    (17 - 1 = 2 * 2 ^ 3 ∧ 55 - 1 = 2 * 3 ^ 3 ∧ 3 ^ 3 * (17 - 1) = 2 ^ 3 * (55 - 1) ∧
      twoVal (17 - 1) = 3 + twoVal (55 - 1)) ∧
    -- Exact fixed-point self-annihilation (`0 == 0`, infinite `r`) on BOTH `3x - 1` cycles:
    (((2 : ℤ) ^ 3 - 3 ^ 2) * 5 + 5 = 0 ∧ ((2 : ℤ) ^ 11 - 3 ^ 7) * 17 + 2363 = 0) := by
  decide

/-- **TRIPLE FALSIFICATION 2 — ALL 3 GENUINE POSITIVE `5x + 1` CYCLES (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`)**:
- `{1, 3}` (`v = (1, 4)`, `k = 2`, `v₀ = 1, r = 1`): LITERAL EXACT EQUALITY `3 * 1 + 1 = 4 = 2 * 2 ^ 1`,
  `3 * 3 + 1 = 10 = 2 * 5 ^ 1`, `5 ^ 1 * 4 = 2 ^ 1 * 10`, AND `r + 1 = 2 = k`!
- `{13, 33, 83}` (`v = (1, 1, 5)`, `k = 3`, `v₀ = 1, r = 2`): `5 ^ 2 * (3 * 13 + 1) = 2 ^ 2 * (3 * 83 + 1)`,
  `2 * 2 ^ 2 ∣ 40`, `2 * 5 ^ 2 ∣ 250`, `twoVal 40 = 2 + twoVal 250`, AND `r + 1 = 3 = k`!
- `{17, 43, 27}` (`v = (1, 3, 3)`, `k = 3`, `v₀ = 3, r = 2`, `43 → 27 → 17`):
  LITERAL EXACT EQUALITY `3 * 43 - 1 = 128 = 2 * 8 ^ 2` AND `3 * 17 - 1 = 50 = 2 * 5 ^ 2`,
  `5 ^ 2 * 128 = 8 ^ 2 * 50`, `twoVal 128 = 6 + twoVal 50`! -/
theorem falsification_five_x_plus_one_all_three_cycles_exact_eigenfunction :
    syracuseFiveIter 2 1 = 1 ∧
    (3 * 1 + 1 = 2 * 2 ^ 1 ∧ 3 * 3 + 1 = 2 * 5 ^ 1 ∧ 5 ^ 1 * (3 * 1 + 1) = 2 ^ 1 * (3 * 3 + 1) ∧
      twoVal (3 * 1 + 1) = 1 + twoVal (3 * 3 + 1) ∧ 1 + 1 = 2) ∧
    syracuseFiveIter 3 13 = 13 ∧
    (5 ^ 2 * (3 * 13 + 1) = 2 ^ 2 * (3 * 83 + 1) ∧
      2 * 2 ^ 2 ∣ (3 * 13 + 1) ∧ 2 * 5 ^ 2 ∣ (3 * 83 + 1) ∧
      twoVal (3 * 13 + 1) = 2 + twoVal (3 * 83 + 1) ∧ 2 + 1 = 3) ∧
    syracuseFiveIter 3 17 = 17 ∧
    (3 * 43 - 1 = 2 * 8 ^ 2 ∧ 3 * 17 - 1 = 2 * 5 ^ 2 ∧
      5 ^ 2 * (3 * 43 - 1) = 8 ^ 2 * (3 * 17 - 1) ∧
      twoVal (3 * 43 - 1) = 6 + twoVal (3 * 17 - 1)) ∧
    -- Exact fixed-point self-annihilation (`0 == 0`, infinite `r`) on ALL 3 `5x + 1` cycles:
    (((2 : ℤ) ^ 5 - 5 ^ 2) * 1 - 7 = 0 ∧ ((2 : ℤ) ^ 7 - 5 ^ 3) * 13 - 39 = 0 ∧
      ((2 : ℤ) ^ 7 - 5 ^ 3) * 17 - 51 = 0) := by
  decide

/-- **TRIPLE FALSIFICATION 3 — `ℤ_{(2)}` RATIONAL / AFFINE CYCLES BREAKING INTEGRAL `c = 1` RUN CEILINGS & VERIFYING `L₀ = 2` BLOCKS**:
1. **`3x + 269` `v = (2, 2, 2, 2, 1)` `{781, 653, 557, 485, 431}` (`k = 5, r = 4` of `v₀ = 2`)**:
   - LITERAL EXACT EQUALITY `781 - 269 = 512 = 2 * 4 ^ 4` & `431 - 269 = 162 = 2 * 3 ^ 4`,
   - **STRICTLY BREAKS** BOTH integral `c = 1` bounds `4 ^ (k + r) < 2 * 9 ^ k` (`262144 > 118098`)
     AND `4 ^ (k + r) < 4 * 9 ^ k` (`262144 > 236196`),
   - **YET OBEYS** our universal affine ceiling `4 ^ (k + r) < 2 * (2 * 269 + 1) ^ 2 * 9 ^ 5`!
2. **`3x + 7949` `v = (3, 3, 3, 3, 1)` `{6505, 3433, 2281, 1849, 1687}` (`k = 5, r = 4` of `v₀ = 3`)**:
   - Exact eigenfunction `3 ^ 4 * (5 * 6505 - 7949) = 8 ^ 4 * (5 * 1687 - 7949)`,
     `2 * 8 ^ 4 ∣ 24576`, `2 * 3 ^ 4 ∣ 486`, `twoVal 24576 = 12 + twoVal 486`,
   - **STRICTLY BREAKS** BOTH integral `w = (3)` ceilings `2 ^ (k + 2 * r) < 28 * 3 ^ k` (`8192 > 6804`)
     AND `2 ^ (3 * (k + 2 * r)) < 5488 * 27 ^ k`!
3. **`3x + 269` `L₀ = 2` EXPANDING block `v = (1, 3, 1, 3, 1)` `{631, 1081, 439, 793, 331}` (`r = 2` of `(1, 3)`)**:
   - Exact eigenfunction `9 ^ 2 * (7 * 631 - 5 * 269) = 16 ^ 2 * (7 * 331 - 5 * 269)`,
     `2 * 16 ^ 2 ∣ 3072`, `2 * 9 ^ 2 ∣ 972`, `twoVal 3072 = 8 + twoVal 972`!
4. **`3x + 269` `L₀ = 2` CONTRACTING block `v = (1, 2, 1, 2, 3)` `{319, 613, 527, 925, 761}` (`r = 2` of `(1, 2)`)**:
   - Exact eigenfunction `9 ^ 2 * (319 + 5 * 269) = 8 ^ 2 * (761 + 5 * 269)`,
     `2 * 8 ^ 2 ∣ 1664`, `2 * 9 ^ 2 ∣ 2106`, `twoVal 1664 = 6 + twoVal 2106`! -/
theorem falsification_z2_rational_cycles_break_integral_run_ceilings_and_verify_L2_blocks :
    (2 ^ 2 * 653 = 3 * 781 + 269 ∧ 2 ^ 2 * 557 = 3 * 653 + 269 ∧
      2 ^ 2 * 485 = 3 * 557 + 269 ∧ 2 ^ 2 * 431 = 3 * 485 + 269 ∧ 2 ^ 1 * 781 = 3 * 431 + 269 ∧
      781 - 269 = 2 * 4 ^ 4 ∧ 431 - 269 = 2 * 3 ^ 4 ∧
      3 ^ 4 * (781 - 269) = 4 ^ 4 * (431 - 269) ∧
      2 * 9 ^ 5 < 4 ^ (5 + 4) ∧ 4 * 9 ^ 5 < 4 ^ (5 + 4) ∧
      4 ^ (5 + 4) < 2 * (2 * 269 + 1) ^ 2 * 9 ^ 5) ∧
    (2 ^ 3 * 3433 = 3 * 6505 + 7949 ∧ 2 ^ 3 * 2281 = 3 * 3433 + 7949 ∧
      2 ^ 3 * 1849 = 3 * 2281 + 7949 ∧ 2 ^ 3 * 1687 = 3 * 1849 + 7949 ∧ 2 ^ 1 * 6505 = 3 * 1687 + 7949 ∧
      3 ^ 4 * (5 * 6505 - 7949) = 8 ^ 4 * (5 * 1687 - 7949) ∧
      2 * 8 ^ 4 ∣ (5 * 6505 - 7949) ∧ 2 * 3 ^ 4 ∣ (5 * 1687 - 7949) ∧
      twoVal (5 * 6505 - 7949) = 12 + twoVal (5 * 1687 - 7949) ∧
      28 * 3 ^ 5 < 2 ^ (5 + 2 * 4) ∧ 5488 * 27 ^ 5 < 2 ^ (3 * (5 + 2 * 4))) ∧
    (2 ^ 1 * 1081 = 3 * 631 + 269 ∧ 2 ^ 3 * 439 = 3 * 1081 + 269 ∧
      2 ^ 1 * 793 = 3 * 439 + 269 ∧ 2 ^ 3 * 331 = 3 * 793 + 269 ∧ 2 ^ 1 * 631 = 3 * 331 + 269 ∧
      9 ^ 2 * (7 * 631 - 5 * 269) = 16 ^ 2 * (7 * 331 - 5 * 269) ∧
      2 * 16 ^ 2 ∣ (7 * 631 - 5 * 269) ∧ 2 * 9 ^ 2 ∣ (7 * 331 - 5 * 269) ∧
      twoVal (7 * 631 - 5 * 269) = 8 + twoVal (7 * 331 - 5 * 269)) ∧
    (2 ^ 1 * 613 = 3 * 319 + 269 ∧ 2 ^ 2 * 527 = 3 * 613 + 269 ∧
      2 ^ 1 * 925 = 3 * 527 + 269 ∧ 2 ^ 2 * 761 = 3 * 925 + 269 ∧ 2 ^ 3 * 319 = 3 * 761 + 269 ∧
      9 ^ 2 * (319 + 5 * 269) = 8 ^ 2 * (761 + 5 * 269) ∧
      2 * 8 ^ 2 ∣ (319 + 5 * 269) ∧ 2 * 9 ^ 2 ∣ (761 + 5 * 269) ∧
      twoVal (319 + 5 * 269) = 6 + twoVal (761 + 5 * 269)) := by
  decide

end TripleFalsification

end UniversalBlockRunEigenfunctionAndRepetitionCeilings

end
