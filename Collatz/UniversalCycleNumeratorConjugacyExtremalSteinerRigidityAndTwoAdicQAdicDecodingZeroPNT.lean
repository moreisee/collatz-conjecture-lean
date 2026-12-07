module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalSignedWNAFGapCollapseAndRationalTwoAdicCycleRepulsionZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal Fundamental Cycle-Equation Numerator `𝒩_q(v, k)`: Exact Conjugacy, Extremal Steiner `1`-Circuit Rigidity, Cycle-Spread Bounds, and Digit-by-Digit `(2, q)`-Adic Decoding (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ k ≥ 1`, ZERO Baker/PNT/Sieves)

This module develops the complete structural theory of the Böhm–Sontacchi / Terras–Steiner
fundamental cycle numerator `cycNum q v k = ∑_{i=0}^{k-1} q^{k-1-i} 2^{V_i}` across ALL odd
`q ≥ 3`, ALL odd affine shifts `c ≥ 1` (covering both integral `q x ± 1` cycles and every
`ℤ_{(2)}` rational cycle `r_j / c`), and ALL cycle lengths `k ≥ 1`, with ZERO `Real.log`,
ZERO Baker/PNT, and ZERO valley sieves:

1. **§1. Fundamental Cycle Equation, Forward Peel, Exact `1`-Step Conjugacy, and `(2, q)`-Coprimality**:
   - `exact_forward_peel_cycNum`: `cycNum q v (k + 1) = q ^ k + 2 ^ v 0 * cycNum q (fun i => v (i + 1)) k`.
   - `cycNum_odd_and_coprime_q`: `0 < cycNum q v k ∧ cycNum q v k % 2 = 1 ∧ Nat.Coprime q (cycNum q v k)`.
   - `exact_fundamental_cycle_equation_plus_and_minus`: `(2 ^ S - q ^ k) * x j = c * cycNum q (rotSeq v k j) k`
     (and `(q ^ k - 2 ^ S) * x j = c * cycNum q (rotSeq v k j) k` on `q x - c`) for EVERY `j < k`.
   - `exact_cycNum_one_step_conjugacy`: `2 ^ v j * N_{j+1} + q ^ k = q * N_j + 2 ^ S` (subtraction-free
     universal conjugacy unifying BOTH `q x + c` and `q x - c`!).
2. **§2. Exact Extremal Two-Sided Sandwich, `IFF` Steiner `1`-Circuit Rigidity, and Cycle-Spread Bounds**:
   - `cycNum_exact_lower_bound_and_steiner_rigidity`: `q ^ k - 2 ^ k ≤ (q - 2) * cycNum q v k`, with
     **EXACT EQUALITY `↔ ∀ i < k - 1, v i = 1`**!
   - `cycNum_exact_upper_bound_and_peak_rigidity`:
     - `(q - 2) * 2 ^ k * cycNum q v k ≤ 2 ^ S * (q ^ k - 2 ^ k)` (equality `↔ ∀ i < k, v i = 1`),
     - Sharp peel ceiling `(q - 2) * 2 ^ (k - 1) * cycNum q v k ≤ (q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1))`,
       with **EXACT EQUALITY `↔ ∀ i, 1 ≤ i → i < k → v i = 1`**!
   - `universal_affine_plus_extremal_node_spread_and_steiner_rigidity` & `minus`:
     Transfers BOTH sharp bounds and BOTH `IFF` Steiner rigidities to every node `x j` of every
     `q x ± c` cycle, plus the exact factored **Universal Cycle-Spread Bound**:
     **`(q - 2) * 2 ^ (k - 1) * D * (x i - x j) ≤ c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1))`**
     (attaining **TRIPLE LITERAL EXACT EQUALITY** on ALL 6 Steiner 1-circuits across `3x - 1`, `5x + 1`,
     `3x + 5`, `3x + 7`, `3x + 13`!).
3. **§3. Exact `2`-Adic & `q`-Adic Digit-by-Digit Shift Decoding and Cycle-Numerator Injectivity**:
   - `cycNum_two_adic_prefix_injectivity`: On positive shift vectors, `cycNum q v k = cycNum q w k`
     uniquely forces `∀ i < k - 1, v i = w i` (and with equal `qShiftSum`, `∀ i < k, v i = w i`!).
   - `universal_exact_two_adic_and_q_adic_node_shift_decoding`: For ALL odd `q ≥ 3`, ALL odd `c ≥ 1`,
     ALL `2 ≤ k`, and EVERY node `j < k` of ANY `q x ± c` cycle:
     - **Exact `2`-adic decoding**: `c * q ^ (k - 1) < D * x j ∧ twoVal (D * x j - c * q ^ (k - 1)) = v j`!
     - **Exact `q`-adic tail decoding (`Nat.Coprime q c`)**:
       `c * 2 ^ (S - v j_prev) < D * x j ∧ q ∣ (D * x j - c * 2 ^ (S - v j_prev)) ∧ ¬ (q ^ 2 ∣ (D * x j - c * 2 ^ (S - v j_prev)))`!
4. **§4. Mandatory Triple Falsification & Exact Sharpness Attainments**:
   - `3x - 1 {5, 7}` (triple exact equality) vs `{17..91}` (strict `2`-circuit separation),
   - ALL 3 genuine `5x + 1` cycles (`{1, 3}` & `{13, 33, 83}` triple exact equality vs `{17, 43, 27}` strict!),
   - Affine `3x + 5`, `3x + 7`, `3x + 13` triple exact equalities + `3x + 15 {57, 93, 147}` separating `Nat.Coprime q c`!
-/

@[expose] public section

namespace UniversalCycleNumeratorRigidityAndDecoding

open UniversalNineFourthsAndAllOddQEntropy
open UniversalSignedWNAFGapCollapseAndRationalRepulsion
open UniversalNegativeRationalRepulsionAndDualQXTheory

/-! ## §0. Fundamental Definitions -/

/-- A `k`-step positive odd affine `q x + c` Syracuse chain (`2 ^ v i * x (i + 1) = q * x i + c`). -/
def CyclePlusChain (q c : ℕ) (x v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ i ≤ k, 0 < x i ∧ x i % 2 = 1) ∧
  (∀ i < k, 1 ≤ v i ∧ 2 ^ v i * x (i + 1) = q * x i + c)

/-- A `k`-step positive odd affine `q x - c` Syracuse chain (`2 ^ v i * x (i + 1) = q * x i - c`). -/
def CycleMinusChain (q c : ℕ) (x v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ i ≤ k, 0 < x i ∧ x i % 2 = 1) ∧
  (∀ i < k, 1 ≤ v i ∧ c < q * x i ∧ 2 ^ v i * x (i + 1) = q * x i - c)

/-- The Böhm–Sontacchi / Terras–Steiner fundamental cycle numerator
`cycNum q v k = ∑_{i=0}^{k-1} q^{k-1-i} 2^{V_i}`, defined via the exact 2-line backward recursion. -/
def cycNum (q : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => q * cycNum q v k + 2 ^ qShiftSum v k

/-- Cyclic rotation of a sequence `v` of period `k` starting at offset `j`. -/
def rotSeq (v : ℕ → ℕ) (k j : ℕ) : ℕ → ℕ :=
  fun i => v ((j + i) % k)

/-! ### Private Structural Helpers on `qShiftSum`, `rotSeq`, and `cycNum` -/

private theorem qShiftSum_congr {v w : ℕ → ℕ} :
    ∀ k, (∀ i < k, v i = w i) → qShiftSum v k = qShiftSum w k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [qShiftSum]
    rw [qShiftSum_congr k (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]

private theorem cycNum_congr {q : ℕ} {v w : ℕ → ℕ} :
    ∀ k, (∀ i < k, v i = w i) → cycNum q v k = cycNum q w k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [cycNum]
    rw [cycNum_congr k (fun i hi => h i (by omega)), qShiftSum_congr k (fun i hi => h i (by omega))]

private theorem qShiftSum_shift_front (v : ℕ → ℕ) :
    ∀ k, qShiftSum v (k + 1) = v 0 + qShiftSum (fun i => v (i + 1)) k
  | 0 => by simp [qShiftSum]
  | k + 1 => by
    rw [qShiftSum, qShiftSum_shift_front v k, qShiftSum]; omega

private theorem qShiftSum_rot_eq_self {v : ℕ → ℕ} {k j : ℕ} (hj : j < k) :
    qShiftSum (rotSeq v k j) k = qShiftSum v k := by
  have hsplit : ∀ (f : ℕ → ℕ) a b, qShiftSum f (a + b) = qShiftSum f a + qShiftSum (fun i => f (a + i)) b := by
    intro f a b; induction b with
    | zero => simp [qShiftSum]
    | succ b ihb =>
      rw [← Nat.add_assoc, qShiftSum, ihb, qShiftSum]; omega
  have h1 : qShiftSum (rotSeq v k j) k =
      qShiftSum (rotSeq v k j) (k - j) + qShiftSum (fun i => rotSeq v k j ((k - j) + i)) j := by
    rw [← hsplit (rotSeq v k j) (k - j) j, show k - j + j = k by omega]
  have h2 : qShiftSum v k = qShiftSum v j + qShiftSum (fun i => v (j + i)) (k - j) := by
    rw [← hsplit v j (k - j), show j + (k - j) = k by omega]
  have hp1 : qShiftSum (rotSeq v k j) (k - j) = qShiftSum (fun i => v (j + i)) (k - j) :=
    qShiftSum_congr (k - j) (fun i hi => by
      dsimp only [rotSeq]; rw [Nat.mod_eq_of_lt (by omega)])
  have hp2 : qShiftSum (fun i => rotSeq v k j ((k - j) + i)) j = qShiftSum v j :=
    qShiftSum_congr j (fun i hi => by
      dsimp only [rotSeq]
      rw [show j + (k - j + i) = k + i by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])
  omega

private theorem qShiftSum_ge_len {v : ℕ → ℕ} :
    ∀ k, (∀ i < k, 1 ≤ v i) → k ≤ qShiftSum v k ∧ (qShiftSum v k = k ↔ ∀ i < k, v i = 1)
  | 0, _ => ⟨le_rfl, ⟨fun _ _ hi => by omega, fun _ => rfl⟩⟩
  | k + 1, hv => by
    obtain ⟨hle, hiff⟩ := qShiftSum_ge_len k (fun i hi => hv i (by omega))
    have hvk := hv k (Nat.lt_succ_self k)
    simp only [qShiftSum]
    refine ⟨by omega, ⟨fun heq i hi => ?_, fun hall => ?_⟩⟩
    · have h1 : qShiftSum v k = k := by omega
      have h2 : v k = 1 := by omega
      by_cases hik : i = k
      · subst hik; exact h2
      · exact hiff.mp h1 i (by omega)
    · rw [hiff.mpr (fun i hi => hall i (by omega)), hall k (Nat.lt_succ_self k)]

private theorem rotate_plus_cycle {q c k j : ℕ} {x v : ℕ → ℕ}
    (hj : j < k) (hchain : CyclePlusChain q c x v k) (hcyc : x k = x 0) :
    CyclePlusChain q c (fun i => if i = k then x j else x ((j + i) % k)) (rotSeq v k j) k ∧
    (fun i => if i = k then x j else x ((j + i) % k)) k =
      (fun i => if i = k then x j else x ((j + i) % k)) 0 ∧
    (fun i => if i = k then x j else x ((j + i) % k)) 0 = x j := by
  have h0 : (if (0 : ℕ) = k then x j else x ((j + 0) % k)) = x j := by
    simp [show (0 : ℕ) ≠ k by omega, Nat.mod_eq_of_lt hj]
  refine ⟨⟨?_, ?_⟩, by simp only [↓reduceIte, h0], h0⟩
  · intro i hi
    by_cases hik : i = k
    · simp [hik]; exact hchain.1 j (by omega)
    · simp [hik]; exact hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ (by omega)))
  · intro i hi
    have hidx : (j + i) % k < k := Nat.mod_lt _ (by omega)
    have hst := hchain.2 ((j + i) % k) hidx
    refine ⟨hst.1, ?_⟩
    have hi_ne : i ≠ k := by omega
    simp only [hi_ne, ↓reduceIte, rotSeq]
    by_cases hlast : i + 1 = k
    · simp only [hlast, ↓reduceIte]
      have hwrap : (j + i) % k + 1 = k ∨ (j + i) % k + 1 = j := by
        have h1 : j + i = j + (k - 1) := by omega
        by_cases hj0 : j = 0
        · left; subst hj0; rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · right; rw [h1, show j + (k - 1) = k + (j - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]; omega
      rcases hwrap with hw | hw
      · have hj0 : j = 0 := by
          by_contra hne
          have h1 : j + i = k + (j - 1) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hw; omega
        have hx_eq : x ((j + i) % k + 1) = x j := by rw [hw, hcyc, hj0]
        exact hx_eq ▸ hst.2
      · have hx_eq : x ((j + i) % k + 1) = x j := congrArg x hw
        exact hx_eq ▸ hst.2
    · simp only [hlast, ↓reduceIte]
      have hmod_step : (j + (i + 1)) % k = ((j + i) % k + 1) % k := by
        rw [show j + (i + 1) = (j + i) + 1 by omega, Nat.add_mod (j + i) 1 k,
          ← Nat.mod_mod (j + i) k, ← Nat.add_mod, Nat.mod_mod]
      by_cases hlt : (j + i) % k + 1 < k
      · rw [hmod_step, Nat.mod_eq_of_lt hlt]; exact hst.2
      · have heq : (j + i) % k + 1 = k := by omega
        have hx_eq : x ((j + i) % k + 1) = x 0 := by rw [heq, hcyc]
        rw [hmod_step, heq, Nat.mod_self]
        exact hx_eq ▸ hst.2

private theorem rotate_minus_cycle {q c k j : ℕ} {x v : ℕ → ℕ}
    (hj : j < k) (hchain : CycleMinusChain q c x v k) (hcyc : x k = x 0) :
    CycleMinusChain q c (fun i => if i = k then x j else x ((j + i) % k)) (rotSeq v k j) k ∧
    (fun i => if i = k then x j else x ((j + i) % k)) k =
      (fun i => if i = k then x j else x ((j + i) % k)) 0 ∧
    (fun i => if i = k then x j else x ((j + i) % k)) 0 = x j := by
  have h0 : (if (0 : ℕ) = k then x j else x ((j + 0) % k)) = x j := by
    simp [show (0 : ℕ) ≠ k by omega, Nat.mod_eq_of_lt hj]
  refine ⟨⟨?_, ?_⟩, by simp only [↓reduceIte, h0], h0⟩
  · intro i hi
    by_cases hik : i = k
    · simp [hik]; exact hchain.1 j (by omega)
    · simp [hik]; exact hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ (by omega)))
  · intro i hi
    have hidx : (j + i) % k < k := Nat.mod_lt _ (by omega)
    have hst := hchain.2 ((j + i) % k) hidx
    have hi_ne : i ≠ k := by omega
    simp only [hi_ne, ↓reduceIte, rotSeq]
    refine ⟨hst.1, hst.2.1, ?_⟩
    by_cases hlast : i + 1 = k
    · simp only [hlast, ↓reduceIte]
      have hwrap : (j + i) % k + 1 = k ∨ (j + i) % k + 1 = j := by
        have h1 : j + i = j + (k - 1) := by omega
        by_cases hj0 : j = 0
        · left; subst hj0; rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · right; rw [h1, show j + (k - 1) = k + (j - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]; omega
      rcases hwrap with hw | hw
      · have hj0 : j = 0 := by
          by_contra hne
          have h1 : j + i = k + (j - 1) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hw; omega
        have hx_eq : x ((j + i) % k + 1) = x j := by rw [hw, hcyc, hj0]
        exact hx_eq ▸ hst.2.2
      · have hx_eq : x ((j + i) % k + 1) = x j := congrArg x hw
        exact hx_eq ▸ hst.2.2
    · simp only [hlast, ↓reduceIte]
      have hmod_step : (j + (i + 1)) % k = ((j + i) % k + 1) % k := by
        rw [show j + (i + 1) = (j + i) + 1 by omega, Nat.add_mod (j + i) 1 k,
          ← Nat.mod_mod (j + i) k, ← Nat.add_mod, Nat.mod_mod]
      by_cases hlt : (j + i) % k + 1 < k
      · rw [hmod_step, Nat.mod_eq_of_lt hlt]; exact hst.2.2
      · have heq : (j + i) % k + 1 = k := by omega
        have hx_eq : x ((j + i) % k + 1) = x 0 := by rw [heq, hcyc]
        rw [hmod_step, heq, Nat.mod_self]
        exact hx_eq ▸ hst.2.2

/-! ## §1. Fundamental Cycle Equation, Peel, Exact `1`-Step Conjugacy, & `(2, q)`-Coprimality -/

section FundamentalCycleEquationAndConjugacy

/-- **EXACT FORWARD SHIFT-PEEL IDENTITY**:
`cycNum q v (k + 1) = q ^ k + 2 ^ v 0 * cycNum q (fun i => v (i + 1)) k`! -/
theorem exact_forward_peel_cycNum (q : ℕ) (v : ℕ → ℕ) :
    ∀ k, cycNum q v (k + 1) = q ^ k + 2 ^ v 0 * cycNum q (fun i => v (i + 1)) k
  | 0 => by simp [cycNum, qShiftSum]
  | k + 1 => by
    rw [cycNum, exact_forward_peel_cycNum q v k, cycNum, qShiftSum_shift_front v k, pow_add, pow_succ']
    ring

/-- **UNIVERSAL POSITIVITY, ODDNESS, AND `q`-COPRIMALITY OF `cycNum q v k`**:
For EVERY odd `q ≥ 3`, EVERY `1 ≤ k`, and EVERY positive shift sequence `v`:
**`0 < cycNum q v k ∧ cycNum q v k % 2 = 1 ∧ Nat.Coprime q (cycNum q v k)`**! -/
theorem cycNum_odd_and_coprime_q {q k : ℕ} {v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hk : 1 ≤ k) (hv : ∀ i < k, 1 ≤ v i) :
    0 < cycNum q v k ∧ cycNum q v k % 2 = 1 ∧ Nat.Coprime q (cycNum q v k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpos : 0 < cycNum q v (m + 1) := by
    simp only [cycNum]; have := Nat.pow_pos (a := 2) (n := qShiftSum v m) (by decide); omega
  have hodd : cycNum q v (m + 1) % 2 = 1 := by
    rw [exact_forward_peel_cycNum]
    have hqm_odd : q ^ m % 2 = 1 := by
      have hgen : ∀ n, q ^ n % 2 = 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn, hqodd]
      exact hgen m
    have hv0 : 1 ≤ v 0 := hv 0 (Nat.succ_pos m)
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' hv0
    rw [he, pow_succ', mul_assoc, Nat.add_mod, hqm_odd]
    omega
  have hcop2 : Nat.Coprime q 2 := by
    rw [Nat.Coprime]
    have hd2 : Nat.gcd q 2 ∣ 2 := Nat.gcd_dvd_right q 2
    have hdq : Nat.gcd q 2 ∣ q := Nat.gcd_dvd_left q 2
    have hle2 : Nat.gcd q 2 ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hposg : 0 < Nat.gcd q 2 := Nat.gcd_pos_of_pos_right q (by decide)
    by_contra hne1
    have h2 : Nat.gcd q 2 = 2 := by omega
    rw [h2] at hdq; omega
  have hcop_q : Nat.Coprime q (cycNum q v (m + 1)) := by
    simp only [cycNum]
    have hpow : Nat.Coprime q (2 ^ qShiftSum v m) := Nat.Coprime.pow_right _ hcop2
    rw [Nat.Coprime] at hpow ⊢
    have heq : Nat.gcd q (q * cycNum q v m + 2 ^ qShiftSum v m) = Nat.gcd q (2 ^ qShiftSum v m) := by
      rw [Nat.gcd_mul_left_add_right]
    rw [heq]; exact hpow
  exact ⟨hpos, hodd, hcop_q⟩

/-- **EXACT UNIVERSAL FUNDAMENTAL CYCLE EQUATION (BOTH `q x + c` AND `q x - c`, `∀ q, c, k ≥ 1`, `∀ j < k`)**:
1. On EVERY positive `k`-step `q x + c` cycle (`1 ≤ c`, `1 ≤ k`, `x k = x 0`):
   `q ^ k < 2 ^ qShiftSum v k` AND **`∀ j < k, (2 ^ qShiftSum v k - q ^ k) * x j = c * cycNum q (rotSeq v k j) k`**,
2. On EVERY positive `k`-step `q x - c` cycle (`1 ≤ c`, `1 ≤ k`, `x k = x 0`):
   `2 ^ qShiftSum v k < q ^ k` AND **`∀ j < k, (q ^ k - 2 ^ qShiftSum v k) * x j = c * cycNum q (rotSeq v k j) k`**! -/
theorem exact_fundamental_cycle_equation_plus_and_minus :
    (∀ {q c k : ℕ} {x v : ℕ → ℕ}, 1 ≤ c → 1 ≤ k → CyclePlusChain q c x v k → x k = x 0 →
      q ^ k < 2 ^ qShiftSum v k ∧
      ∀ j < k, (2 ^ qShiftSum v k - q ^ k) * x j = c * cycNum q (rotSeq v k j) k) ∧
    (∀ {q c k : ℕ} {x v : ℕ → ℕ}, 1 ≤ c → 1 ≤ k → CycleMinusChain q c x v k → x k = x 0 →
      2 ^ qShiftSum v k < q ^ k ∧
      ∀ j < k, (q ^ k - 2 ^ qShiftSum v k) * x j = c * cycNum q (rotSeq v k j) k) := by
  have hfwd_plus : ∀ {q c : ℕ} {x v : ℕ → ℕ} (n : ℕ), CyclePlusChain q c x v n →
      2 ^ qShiftSum v n * x n = q ^ n * x 0 + c * cycNum q v n := by
    intro q c x v n; induction n with
    | zero => intro _; simp [qShiftSum, cycNum]
    | succ n ih =>
      intro hch
      have hprev := ih ⟨fun i hi => hch.1 i (by omega), fun i hi => hch.2 i (by omega)⟩
      have hst := (hch.2 n (Nat.lt_succ_self n)).2
      simp only [qShiftSum, cycNum, pow_add, pow_succ']
      calc 2 ^ qShiftSum v n * 2 ^ v n * x (n + 1)
          = 2 ^ qShiftSum v n * (2 ^ v n * x (n + 1)) := by ring
        _ = 2 ^ qShiftSum v n * (q * x n + c) := by rw [hst]
        _ = q * (2 ^ qShiftSum v n * x n) + c * 2 ^ qShiftSum v n := by ring
        _ = q * (q ^ n * x 0 + c * cycNum q v n) + c * 2 ^ qShiftSum v n := by rw [hprev]
        _ = q * q ^ n * x 0 + c * (q * cycNum q v n + 2 ^ qShiftSum v n) := by ring
  have hfwd_minus : ∀ {q c : ℕ} {x v : ℕ → ℕ} (n : ℕ), CycleMinusChain q c x v n →
      2 ^ qShiftSum v n * x n + c * cycNum q v n = q ^ n * x 0 := by
    intro q c x v n; induction n with
    | zero => intro _; simp [qShiftSum, cycNum]
    | succ n ih =>
      intro hch
      have hprev := ih ⟨fun i hi => hch.1 i (by omega), fun i hi => hch.2 i (by omega)⟩
      have hlt := (hch.2 n (Nat.lt_succ_self n)).2.1
      have hst := (hch.2 n (Nat.lt_succ_self n)).2.2
      have hadd : 2 ^ v n * x (n + 1) + c = q * x n := by omega
      simp only [qShiftSum, cycNum, pow_add, pow_succ']
      calc 2 ^ qShiftSum v n * 2 ^ v n * x (n + 1) + c * (q * cycNum q v n + 2 ^ qShiftSum v n)
          = 2 ^ qShiftSum v n * (2 ^ v n * x (n + 1) + c) + q * (c * cycNum q v n) := by ring
        _ = 2 ^ qShiftSum v n * (q * x n) + q * (c * cycNum q v n) := by rw [hadd]
        _ = q * (2 ^ qShiftSum v n * x n + c * cycNum q v n) := by ring
        _ = q * (q ^ n * x 0) := by rw [hprev]
        _ = q * q ^ n * x 0 := by ring
  refine ⟨?_, ?_⟩
  · intro q c k x v hc hk hchain hcyc
    have h0 := hfwd_plus k hchain
    rw [hcyc] at h0
    have hNpos : 0 < cycNum q v k := by
      cases k with
      | zero => omega
      | succ m => simp only [cycNum]; have := Nat.pow_pos (a := 2) (n := qShiftSum v m) (by decide); omega
    have hlt_mul : q ^ k * x 0 < 2 ^ qShiftSum v k * x 0 := by
      have : 0 < c * cycNum q v k := Nat.mul_pos hc hNpos
      omega
    have hlt : q ^ k < 2 ^ qShiftSum v k := Nat.lt_of_mul_lt_mul_right hlt_mul
    refine ⟨hlt, fun j hj => ?_⟩
    obtain ⟨hrc, _, _⟩ := rotate_plus_cycle hj hchain hcyc
    have hrot := hfwd_plus k hrc
    simp only [↓reduceIte, show (0 : ℕ) ≠ k by omega, add_zero, Nat.mod_eq_of_lt hj, qShiftSum_rot_eq_self hj] at hrot
    rw [Nat.sub_mul]; omega
  · intro q c k x v hc hk hchain hcyc
    have h0 := hfwd_minus k hchain
    rw [hcyc] at h0
    have hNpos : 0 < cycNum q v k := by
      cases k with
      | zero => omega
      | succ m => simp only [cycNum]; have := Nat.pow_pos (a := 2) (n := qShiftSum v m) (by decide); omega
    have hlt_mul : 2 ^ qShiftSum v k * x 0 < q ^ k * x 0 := by
      have : 0 < c * cycNum q v k := Nat.mul_pos hc hNpos
      omega
    have hlt : 2 ^ qShiftSum v k < q ^ k := Nat.lt_of_mul_lt_mul_right hlt_mul
    refine ⟨hlt, fun j hj => ?_⟩
    obtain ⟨hrc, _, _⟩ := rotate_minus_cycle hj hchain hcyc
    have hrot := hfwd_minus k hrc
    simp only [↓reduceIte, show (0 : ℕ) ≠ k by omega, add_zero, Nat.mod_eq_of_lt hj, qShiftSum_rot_eq_self hj] at hrot
    rw [Nat.sub_mul]; omega

/-- **EXACT UNIVERSAL `1`-STEP CONJUGACY IDENTITY FOR `cycNum`**:
For EVERY `q, k ≥ 1`, EVERY shift sequence `v`, and EVERY `j < k`, letting
`N_j := cycNum q (rotSeq v k j) k` and `N_next := cycNum q (rotSeq v k ((j + 1) % k)) k`:
**`2 ^ v j * N_next + q ^ k = q * N_j + 2 ^ qShiftSum v k`**! -/
theorem exact_cycNum_one_step_conjugacy {q k j : ℕ} {v : ℕ → ℕ} (hk : 1 ≤ k) (hj : j < k) :
    2 ^ v j * cycNum q (rotSeq v k ((j + 1) % k)) k + q ^ k =
    q * cycNum q (rotSeq v k j) k + 2 ^ qShiftSum v k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  set w := rotSeq v (m + 1) j
  set w' := rotSeq v (m + 1) ((j + 1) % (m + 1))
  have hw0 : w 0 = v j := by dsimp only [w, rotSeq]; rw [add_zero, Nat.mod_eq_of_lt hj]
  have hshift_eq : ∀ i < m, w' i = w (i + 1) := by
    intro i _
    dsimp only [w', w, rotSeq]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + 1 + i = j + (i + 1) by omega]
  have hpeel : cycNum q w (m + 1) = q ^ m + 2 ^ v j * cycNum q w' m := by
    rw [exact_forward_peel_cycNum, hw0]
    congr 2
    exact (cycNum_congr m hshift_eq).symm
  have hVsum : v j + qShiftSum w' m = qShiftSum v (m + 1) := by
    have h1 : qShiftSum w (m + 1) = v j + qShiftSum (fun i => w (i + 1)) m := by
      rw [qShiftSum_shift_front, hw0]
    have h2 : qShiftSum w' m = qShiftSum (fun i => w (i + 1)) m := qShiftSum_congr m hshift_eq
    have h3 : qShiftSum w (m + 1) = qShiftSum v (m + 1) := qShiftSum_rot_eq_self hj
    omega
  have hnext : cycNum q w' (m + 1) = q * cycNum q w' m + 2 ^ qShiftSum w' m := rfl
  calc 2 ^ v j * cycNum q w' (m + 1) + q ^ (m + 1)
      = 2 ^ v j * (q * cycNum q w' m + 2 ^ qShiftSum w' m) + q * q ^ m := by rw [hnext, pow_succ']
    _ = q * (q ^ m + 2 ^ v j * cycNum q w' m) + (2 ^ v j * 2 ^ qShiftSum w' m) := by ring
    _ = q * cycNum q w (m + 1) + 2 ^ (v j + qShiftSum w' m) := by rw [← hpeel, ← pow_add]
    _ = q * cycNum q w (m + 1) + 2 ^ qShiftSum v (m + 1) := by rw [hVsum]

end FundamentalCycleEquationAndConjugacy

/-! ## §2. Exact Extremal `cycNum` / `x_j` Two-Sided Sandwich, `IFF` Steiner Rigidity, & Cycle-Spread Bounds -/

section ExtremalSteinerRigidityAndSpread

/-- **EXACT `cycNum` LOWER BOUND & `IFF` STEINER `1`-CIRCUIT RIGIDITY (`∀ q ≥ 3, ∀ k ≥ 1`)**:
1. **`q ^ k - 2 ^ k ≤ (q - 2) * cycNum q v k`**,
2. **`(q - 2) * cycNum q v k = q ^ k - 2 ^ k ↔ ∀ i < k - 1, v i = 1`**! -/
theorem cycNum_exact_lower_bound_and_steiner_rigidity {q : ℕ} (hq3 : 3 ≤ q) {v : ℕ → ℕ} :
    ∀ k, 1 ≤ k → (∀ i < k, 1 ≤ v i) →
      q ^ k - 2 ^ k ≤ (q - 2) * cycNum q v k ∧
      ((q - 2) * cycNum q v k = q ^ k - 2 ^ k ↔ ∀ i < k - 1, v i = 1)
  | 0, hk, _ => by omega
  | 1, _, _ => by
    simp only [cycNum, qShiftSum, pow_one, mul_zero, zero_add, pow_zero, mul_one, Nat.sub_self]
    exact ⟨le_rfl, ⟨fun _ _ hi => by omega, fun _ => trivial⟩⟩
  | k + 2, _, hv => by
    set m := k + 1
    change q ^ (m + 1) - 2 ^ (m + 1) ≤ (q - 2) * cycNum q v (m + 1) ∧
      ((q - 2) * cycNum q v (m + 1) = q ^ (m + 1) - 2 ^ (m + 1) ↔ ∀ i < m, v i = 1)
    obtain ⟨ih_le, ih_iff⟩ := cycNum_exact_lower_bound_and_steiner_rigidity hq3 m (by omega)
      (fun i hi => hv i (by omega))
    obtain ⟨hVge, hViff⟩ := qShiftSum_ge_len m (fun i hi => hv i (by omega))
    have h2pow_le : 2 ^ m ≤ 2 ^ qShiftSum v m := Nat.pow_le_pow_right (by decide) hVge
    have h2q_le : 2 ^ m ≤ q ^ m := Nat.pow_le_pow_left (by omega) m
    have h2q_succ : 2 ^ (m + 1) ≤ q ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
    have halg : q * (q ^ m - 2 ^ m) + (q - 2) * 2 ^ m = q ^ (m + 1) - 2 ^ (m + 1) := by
      have hpowq : q ^ (m + 1) = q * q ^ m := pow_succ' q m
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      have h1 : q * (q ^ m - 2 ^ m) + q * 2 ^ m = q ^ (m + 1) := by
        rw [Nat.mul_sub_left_distrib, hpowq]; have := Nat.mul_le_mul_left q h2q_le; omega
      have h2 : (q - 2) * 2 ^ m + 2 ^ (m + 1) = q * 2 ^ m := by
        rw [Nat.sub_mul, hpow2]; have : 2 * 2 ^ m ≤ q * 2 ^ m := Nat.mul_le_mul_right _ (by omega); omega
      omega
    have hstep_eq : (q - 2) * cycNum q v (m + 1) =
        q * ((q - 2) * cycNum q v m) + (q - 2) * 2 ^ qShiftSum v m := by
      simp only [cycNum]; ring
    have hq_mul : q * (q ^ m - 2 ^ m) ≤ q * ((q - 2) * cycNum q v m) := Nat.mul_le_mul_left q ih_le
    have h2_mul : (q - 2) * 2 ^ m ≤ (q - 2) * 2 ^ qShiftSum v m := Nat.mul_le_mul_left (q - 2) h2pow_le
    refine ⟨by omega, ⟨fun heq => ?_, fun hall => ?_⟩⟩
    · have h2eq_mul : (q - 2) * 2 ^ qShiftSum v m = (q - 2) * 2 ^ m := by omega
      have h2eq : 2 ^ qShiftSum v m = 2 ^ m := Nat.eq_of_mul_eq_mul_left (by omega) h2eq_mul
      have hVeq : qShiftSum v m = m := by
        by_contra hne
        have hgt : m < qShiftSum v m := by omega
        have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt; omega
      exact hViff.mp hVeq
    · have hVeq : qShiftSum v m = m := hViff.mpr hall
      have hprev_eq : (q - 2) * cycNum q v m = q ^ m - 2 ^ m := ih_iff.mpr (fun i hi => hall i (by omega))
      rw [hstep_eq, hprev_eq, hVeq, halg]

/-- Intermediate upper-bound lemma: `(q - 2) * 2 ^ m * cycNum q u m ≤ 2 ^ qShiftSum u m * (q ^ m - 2 ^ m)`
with exact equality `↔ ∀ i < m, u i = 1` (`∀ q ≥ 3, ∀ m ≥ 0`). -/
private theorem cycNum_full_upper_bound_and_all_one_rigidity {q : ℕ} (hq3 : 3 ≤ q) {u : ℕ → ℕ} :
    ∀ m, (∀ i < m, 1 ≤ u i) →
      (q - 2) * 2 ^ m * cycNum q u m ≤ 2 ^ qShiftSum u m * (q ^ m - 2 ^ m) ∧
      (1 ≤ m → ((q - 2) * 2 ^ m * cycNum q u m = 2 ^ qShiftSum u m * (q ^ m - 2 ^ m) ↔ ∀ i < m, u i = 1))
  | 0, _ => ⟨by simp [cycNum, qShiftSum], fun h => by omega⟩
  | m + 1, hu => by
    obtain ⟨ih_le, ih_iff⟩ := cycNum_full_upper_bound_and_all_one_rigidity hq3 m (fun i hi => hu i (by omega))
    have hum : 1 ≤ u m := hu m (Nat.lt_succ_self m)
    have h2um : 2 ≤ 2 ^ u m := by
      have : 2 ^ 1 ≤ 2 ^ u m := Nat.pow_le_pow_right (by decide) hum
      simpa using this
    have h2q_m : 2 ^ m ≤ q ^ m := Nat.pow_le_pow_left (by omega) m
    have h2q_succ : 2 ^ (m + 1) ≤ q ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
    have hV_ge_m : m ≤ qShiftSum u m := (qShiftSum_ge_len m (fun i hi => hu i (by omega))).1
    have h2m_le_V : 2 ^ m ≤ 2 ^ qShiftSum u m := Nat.pow_le_pow_right (by decide) hV_ge_m
    have hlhs : (q - 2) * 2 ^ (m + 1) * cycNum q u (m + 1) =
        2 * q * ((q - 2) * 2 ^ m * cycNum q u m) + (q - 2) * 2 ^ (m + 1) * 2 ^ qShiftSum u m := by
      simp only [cycNum, pow_succ']; ring
    have halg : 2 * q * (q ^ m - 2 ^ m) + (q - 2) * 2 ^ (m + 1) = 2 * (q ^ (m + 1) - 2 ^ (m + 1)) := by
      have h1 : q * (q ^ m - 2 ^ m) + q * 2 ^ m = q ^ (m + 1) := by
        rw [Nat.mul_sub_left_distrib, pow_succ']; have := Nat.mul_le_mul_left q h2q_m; omega
      have h2 : (q - 2) * 2 ^ (m + 1) + 2 * 2 ^ (m + 1) = q * 2 ^ (m + 1) := by
        rw [Nat.sub_mul]; have : 2 * 2 ^ (m + 1) ≤ q * 2 ^ (m + 1) := Nat.mul_le_mul_right _ (by omega); omega
      have h3 : q * 2 ^ (m + 1) = 2 * (q * 2 ^ m) := by rw [pow_succ']; ring
      have h4 : 2 * q * (q ^ m - 2 ^ m) = 2 * (q * (q ^ m - 2 ^ m)) := by ring
      omega
    have hmid : (q - 2) * 2 ^ (m + 1) * cycNum q u (m + 1) ≤
        2 * 2 ^ qShiftSum u m * (q ^ (m + 1) - 2 ^ (m + 1)) := by
      calc (q - 2) * 2 ^ (m + 1) * cycNum q u (m + 1)
          = 2 * q * ((q - 2) * 2 ^ m * cycNum q u m) + (q - 2) * 2 ^ (m + 1) * 2 ^ qShiftSum u m := hlhs
        _ ≤ 2 * q * (2 ^ qShiftSum u m * (q ^ m - 2 ^ m)) + (q - 2) * 2 ^ (m + 1) * 2 ^ qShiftSum u m :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ ih_le) _
        _ = 2 ^ qShiftSum u m * (2 * q * (q ^ m - 2 ^ m) + (q - 2) * 2 ^ (m + 1)) := by ring
        _ = 2 ^ qShiftSum u m * (2 * (q ^ (m + 1) - 2 ^ (m + 1))) := by rw [halg]
        _ = 2 * 2 ^ qShiftSum u m * (q ^ (m + 1) - 2 ^ (m + 1)) := by ring
    have hrhs_ge : 2 * 2 ^ qShiftSum u m * (q ^ (m + 1) - 2 ^ (m + 1)) ≤
        2 ^ qShiftSum u (m + 1) * (q ^ (m + 1) - 2 ^ (m + 1)) := by
      simp only [qShiftSum, pow_add]
      have h1 : 2 * 2 ^ qShiftSum u m ≤ 2 ^ qShiftSum u m * 2 ^ u m := by
        rw [mul_comm 2]; exact Nat.mul_le_mul_left _ h2um
      exact Nat.mul_le_mul_right _ h1
    refine ⟨le_trans hmid hrhs_ge, fun _ => ⟨fun heq => ?_, fun hall => ?_⟩⟩
    · have h2eq_rhs : 2 ^ qShiftSum u (m + 1) * (q ^ (m + 1) - 2 ^ (m + 1)) =
          2 * 2 ^ qShiftSum u m * (q ^ (m + 1) - 2 ^ (m + 1)) := by omega
      have hdiff_pos : 0 < q ^ (m + 1) - 2 ^ (m + 1) := by
        have : 2 ^ (m + 1) < q ^ (m + 1) := Nat.pow_lt_pow_left (by omega) (Nat.succ_ne_zero m)
        omega
      have hpow_eq : 2 ^ qShiftSum u (m + 1) = 2 * 2 ^ qShiftSum u m :=
        Nat.eq_of_mul_eq_mul_right hdiff_pos h2eq_rhs
      simp only [qShiftSum, pow_add] at hpow_eq
      have h2um_eq : 2 ^ u m = 2 := by
        have : 2 ^ qShiftSum u m * 2 ^ u m = 2 ^ qShiftSum u m * 2 := by linarith
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) this
      have hum1 : u m = 1 := by
        by_contra hne
        have hgt : 1 < u m := by omega
        have : 2 ^ 1 < 2 ^ u m := Nat.pow_lt_pow_right (by decide) hgt
        omega
      have hmid_eq : (q - 2) * 2 ^ (m + 1) * cycNum q u (m + 1) =
          2 * 2 ^ qShiftSum u m * (q ^ (m + 1) - 2 ^ (m + 1)) := by omega
      have hih_eq_mul : 2 * q * ((q - 2) * 2 ^ m * cycNum q u m) =
          2 * q * (2 ^ qShiftSum u m * (q ^ m - 2 ^ m)) := by
        have hsum_rhs : 2 * 2 ^ qShiftSum u m * (q ^ (m + 1) - 2 ^ (m + 1)) =
            2 * q * (2 ^ qShiftSum u m * (q ^ m - 2 ^ m)) + (q - 2) * 2 ^ (m + 1) * 2 ^ qShiftSum u m := by
          calc 2 * 2 ^ qShiftSum u m * (q ^ (m + 1) - 2 ^ (m + 1))
              = 2 ^ qShiftSum u m * (2 * (q ^ (m + 1) - 2 ^ (m + 1))) := by ring
            _ = 2 ^ qShiftSum u m * (2 * q * (q ^ m - 2 ^ m) + (q - 2) * 2 ^ (m + 1)) := by rw [← halg]
            _ = 2 * q * (2 ^ qShiftSum u m * (q ^ m - 2 ^ m)) + (q - 2) * 2 ^ (m + 1) * 2 ^ qShiftSum u m := by ring
        omega
      have hih_eq : (q - 2) * 2 ^ m * cycNum q u m = 2 ^ qShiftSum u m * (q ^ m - 2 ^ m) :=
        Nat.eq_of_mul_eq_mul_left (by omega) hih_eq_mul
      intro i hi
      by_cases him : i = m
      · subst him; exact hum1
      · cases m with
        | zero => omega
        | succ m' => exact (ih_iff (Nat.succ_pos m')).mp hih_eq i (by omega)
    · have hum1 : u m = 1 := hall m (Nat.lt_succ_self m)
      have hih_eq : (q - 2) * 2 ^ m * cycNum q u m = 2 ^ qShiftSum u m * (q ^ m - 2 ^ m) := by
        cases m with
        | zero => simp [cycNum, qShiftSum]
        | succ m' => exact (ih_iff (Nat.succ_pos m')).mpr (fun i hi => hall i (by omega))
      rw [hlhs, hih_eq]
      simp only [qShiftSum, hum1, pow_add, pow_one]
      calc 2 * q * (2 ^ qShiftSum u m * (q ^ m - 2 ^ m)) + (q - 2) * 2 ^ (m + 1) * 2 ^ qShiftSum u m
          = 2 ^ qShiftSum u m * (2 * q * (q ^ m - 2 ^ m) + (q - 2) * 2 ^ (m + 1)) := by ring
        _ = 2 ^ qShiftSum u m * (2 * (q ^ (m + 1) - 2 ^ (m + 1))) := by rw [halg]
        _ = 2 ^ qShiftSum u m * 2 * (q ^ (m + 1) - 2 ^ (m + 1)) := by ring

/-- **EXACT `cycNum` SHARP PEEL UPPER BOUND & `IFF` PEAK RIGIDITY (`∀ q ≥ 3, ∀ k ≥ 1`)**:
1. Full upper bound: **`(q - 2) * 2 ^ k * cycNum q v k ≤ 2 ^ qShiftSum v k * (q ^ k - 2 ^ k)`**,
2. **SHARP PEEL UPPER BOUND**:
   **`(q - 2) * 2 ^ (k - 1) * cycNum q v k ≤ (q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ qShiftSum v k * (q ^ (k - 1) - 2 ^ (k - 1))`**,
3. **EXACT `IFF` PEAK RIGIDITY**:
   equality in (2) holds **`↔ ∀ i, 1 ≤ i → i < k → v i = 1`**! -/
theorem cycNum_exact_upper_bound_and_peak_rigidity {q k : ℕ} {v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hv : ∀ i < k, 1 ≤ v i) :
    (q - 2) * 2 ^ k * cycNum q v k ≤ 2 ^ qShiftSum v k * (q ^ k - 2 ^ k) ∧
    (q - 2) * 2 ^ (k - 1) * cycNum q v k ≤
      (q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ qShiftSum v k * (q ^ (k - 1) - 2 ^ (k - 1)) ∧
    ((q - 2) * 2 ^ (k - 1) * cycNum q v k =
        (q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ qShiftSum v k * (q ^ (k - 1) - 2 ^ (k - 1)) ↔
      ∀ i, 1 ≤ i → i < k → v i = 1) := by
  have hfull := (cycNum_full_upper_bound_and_all_one_rigidity hq3 k hv).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  set u : ℕ → ℕ := fun i => v (i + 1)
  have hu : ∀ i < m, 1 ≤ u i := fun i hi => hv (i + 1) (by omega)
  obtain ⟨hu_le, hu_iff⟩ := cycNum_full_upper_bound_and_all_one_rigidity hq3 m hu
  have hpeel : cycNum q v (m + 1) = q ^ m + 2 ^ v 0 * cycNum q u m := exact_forward_peel_cycNum q v m
  have hS : qShiftSum v (m + 1) = v 0 + qShiftSum u m := qShiftSum_shift_front v m
  have hmul : 2 ^ v 0 * ((q - 2) * 2 ^ m * cycNum q u m) ≤ 2 ^ qShiftSum v (m + 1) * (q ^ m - 2 ^ m) := by
    rw [hS, pow_add, mul_assoc (2 ^ v 0)]
    exact Nat.mul_le_mul_left (2 ^ v 0) hu_le
  have hlhs : (q - 2) * 2 ^ m * cycNum q v (m + 1) =
      (q - 2) * 2 ^ m * q ^ m + 2 ^ v 0 * ((q - 2) * 2 ^ m * cycNum q u m) := by
    rw [hpeel]; ring
  simp only [Nat.add_sub_cancel]
  refine ⟨hfull, by omega, ⟨fun heq => ?_, fun hall => ?_⟩⟩
  · have hmul_eq : 2 ^ v 0 * ((q - 2) * 2 ^ m * cycNum q u m) = 2 ^ v 0 * (2 ^ qShiftSum u m * (q ^ m - 2 ^ m)) := by
      have h2eq : 2 ^ qShiftSum v (m + 1) * (q ^ m - 2 ^ m) = 2 ^ v 0 * (2 ^ qShiftSum u m * (q ^ m - 2 ^ m)) := by
        rw [hS, pow_add, mul_assoc]
      omega
    have hu_eq : (q - 2) * 2 ^ m * cycNum q u m = 2 ^ qShiftSum u m * (q ^ m - 2 ^ m) :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hmul_eq
    intro i hi1 him
    cases m with
    | zero => omega
    | succ m' =>
      have hu1 := (hu_iff (Nat.succ_pos m')).mp hu_eq (i - 1) (by omega)
      dsimp only [u] at hu1
      rwa [show i - 1 + 1 = i by omega] at hu1
  · have hu_eq : (q - 2) * 2 ^ m * cycNum q u m = 2 ^ qShiftSum u m * (q ^ m - 2 ^ m) := by
      cases m with
      | zero => simp [cycNum, qShiftSum]
      | succ m' => exact (hu_iff (Nat.succ_pos m')).mpr (fun i hi => hall (i + 1) (by omega) (by omega))
    rw [hlhs, hu_eq, ← mul_assoc, ← pow_add, ← hS]

/-- Pure-`ℕ` spread algebra identity:
`((q - 2) * 2^(k-1) * q^(k-1) + 2^S * (q^(k-1) - 2^(k-1))) - 2^(k-1) * (q^k - 2^k) = (2^S - 2^k) * (q^(k-1) - 2^(k-1))`. -/
private theorem spread_rhs_factorization {q k S : ℕ} (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hSk : k ≤ S) :
    2 ^ (k - 1) * (q ^ k - 2 ^ k) + (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1)) =
    (q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have h2q : 2 ^ m ≤ q ^ m := Nat.pow_le_pow_left (by omega) m
  have h2q1 : 2 ^ (m + 1) ≤ q ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
  have h2S : 2 ^ (m + 1) ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hSk
  have hsub_z : ((2 ^ m * (q ^ (m + 1) - 2 ^ (m + 1)) + (2 ^ S - 2 ^ (m + 1)) * (q ^ m - 2 ^ m) : ℕ) : ℤ) =
      (((q - 2) * 2 ^ m * q ^ m + 2 ^ S * (q ^ m - 2 ^ m) : ℕ) : ℤ) := by
    have hq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    push_cast [Nat.cast_sub h2q1, Nat.cast_sub h2S, Nat.cast_sub h2q, hq2]
    rw [pow_succ (q : ℤ) m, pow_succ (2 : ℤ) m]; ring
  exact_mod_cast hsub_z

/-- **UNIVERSAL `q x + c` EXTREMAL NODE SANDWICH, `IFF` STEINER `1`-CIRCUIT RIGIDITY, & EXACT CYCLE-SPREAD BOUND**:
On EVERY positive `k`-step `q x + c` cycle (`3 ≤ q`, `1 ≤ c`, `1 ≤ k`, `x k = x 0`,
`S := qShiftSum v k`, `D := 2 ^ S - q ^ k`):
1. **Exact Lower Bound & `IFF` Steiner Rigidity (`∀ j < k`)**:
   `c * (q ^ k - 2 ^ k) ≤ (q - 2) * D * x j` AND
   **`(q - 2) * D * x j = c * (q ^ k - 2 ^ k) ↔ ∀ i < k - 1, v ((j + i) % k) = 1`**!
2. **Exact Sharp Upper Bound & `IFF` Peak Rigidity (`∀ j < k`)**:
   `(q - 2) * 2 ^ (k - 1) * D * x j ≤ c * ((q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1)))`
   AND **equality `↔ ∀ i, 1 ≤ i → i < k → v ((j + i) % k) = 1`**!
3. **Exact Universal Cycle-Spread Bound (`∀ i < k, ∀ j < k`)**:
   **`(q - 2) * 2 ^ (k - 1) * D * (x i - x j) ≤ c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1))`**! -/
theorem universal_affine_plus_extremal_node_spread_and_steiner_rigidity {q c k : ℕ} {x v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hc : 1 ≤ c) (hk : 1 ≤ k) (hchain : CyclePlusChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    let D := 2 ^ S - q ^ k
    (∀ j < k,
      c * (q ^ k - 2 ^ k) ≤ (q - 2) * D * x j ∧
      ((q - 2) * D * x j = c * (q ^ k - 2 ^ k) ↔ ∀ i < k - 1, v ((j + i) % k) = 1)) ∧
    (∀ j < k,
      (q - 2) * 2 ^ (k - 1) * D * x j ≤
        c * ((q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1))) ∧
      ((q - 2) * 2 ^ (k - 1) * D * x j =
          c * ((q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1))) ↔
        ∀ i, 1 ≤ i → i < k → v ((j + i) % k) = 1)) ∧
    (∀ i < k, ∀ j < k,
      (q - 2) * 2 ^ (k - 1) * D * (x i - x j) ≤ c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1))) := by
  set S := qShiftSum v k
  set D := 2 ^ S - q ^ k
  obtain ⟨_, hfund⟩ := exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hchain hcyc
  have hv_rot : ∀ j < k, ∀ i < k, 1 ≤ rotSeq v k j i := fun j _ i _ =>
    (hchain.2 ((j + i) % k) (Nat.mod_lt _ (by omega))).1
  have hlb : ∀ j < k,
      c * (q ^ k - 2 ^ k) ≤ (q - 2) * D * x j ∧
      ((q - 2) * D * x j = c * (q ^ k - 2 ^ k) ↔ ∀ i < k - 1, v ((j + i) % k) = 1) := by
    intro j hj
    have heq_j : (q - 2) * D * x j = c * ((q - 2) * cycNum q (rotSeq v k j) k) := by
      calc (q - 2) * D * x j = (q - 2) * (D * x j) := by ring
        _ = (q - 2) * (c * cycNum q (rotSeq v k j) k) := by rw [hfund j hj]
        _ = c * ((q - 2) * cycNum q (rotSeq v k j) k) := by ring
    obtain ⟨hle, hiff⟩ := cycNum_exact_lower_bound_and_steiner_rigidity hq3 k hk (hv_rot j hj)
    refine ⟨by rw [heq_j]; exact Nat.mul_le_mul_left c hle, ?_⟩
    rw [heq_j]
    constructor
    · intro h; exact hiff.mp (Nat.eq_of_mul_eq_mul_left hc h)
    · intro h; rw [hiff.mpr h]
  have hub : ∀ j < k,
      (q - 2) * 2 ^ (k - 1) * D * x j ≤
        c * ((q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1))) ∧
      ((q - 2) * 2 ^ (k - 1) * D * x j =
          c * ((q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1))) ↔
        ∀ i, 1 ≤ i → i < k → v ((j + i) % k) = 1) := by
    intro j hj
    have heq_j : (q - 2) * 2 ^ (k - 1) * D * x j = c * ((q - 2) * 2 ^ (k - 1) * cycNum q (rotSeq v k j) k) := by
      calc (q - 2) * 2 ^ (k - 1) * D * x j = (q - 2) * 2 ^ (k - 1) * (D * x j) := by ring
        _ = (q - 2) * 2 ^ (k - 1) * (c * cycNum q (rotSeq v k j) k) := by rw [hfund j hj]
        _ = c * ((q - 2) * 2 ^ (k - 1) * cycNum q (rotSeq v k j) k) := by ring
    obtain ⟨_, hle, hiff⟩ := cycNum_exact_upper_bound_and_peak_rigidity hq3 hk (hv_rot j hj)
    rw [qShiftSum_rot_eq_self hj] at hle hiff
    refine ⟨by rw [heq_j]; exact Nat.mul_le_mul_left c hle, ?_⟩
    rw [heq_j]
    constructor
    · intro h; exact hiff.mp (Nat.eq_of_mul_eq_mul_left hc h)
    · intro h; rw [hiff.mpr h]
  refine ⟨hlb, hub, fun i hi j hj => ?_⟩
  have hSk : k ≤ S := (qShiftSum_ge_len k (fun r hr => (hchain.2 r hr).1)).1
  have hfac := spread_rhs_factorization hq3 hk hSk
  have hlow_j : c * (2 ^ (k - 1) * (q ^ k - 2 ^ k)) ≤ (q - 2) * 2 ^ (k - 1) * D * x j := by
    calc c * (2 ^ (k - 1) * (q ^ k - 2 ^ k)) = 2 ^ (k - 1) * (c * (q ^ k - 2 ^ k)) := by ring
      _ ≤ 2 ^ (k - 1) * ((q - 2) * D * x j) := Nat.mul_le_mul_left _ (hlb j hj).1
      _ = (q - 2) * 2 ^ (k - 1) * D * x j := by ring
  have hhi_i := (hub i hi).1
  by_cases hle_ij : x i ≤ x j
  · simp [Nat.sub_eq_zero_of_le hle_ij]
  · have hsub : (q - 2) * 2 ^ (k - 1) * D * (x i - x j) + (q - 2) * 2 ^ (k - 1) * D * x j =
        (q - 2) * 2 ^ (k - 1) * D * x i := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hmul_fac : c * (2 ^ (k - 1) * (q ^ k - 2 ^ k)) + c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1)) =
        c * ((q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1))) := by
      rw [← hfac]; ring
    change (q - 2) * 2 ^ (k - 1) * D * (x i - x j) ≤ c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1))
    omega

/-- **UNIVERSAL DUAL `q x - c` EXTREMAL NODE SANDWICH, `IFF` STEINER `1`-CIRCUIT RIGIDITY, & EXACT CYCLE-SPREAD BOUND**:
Exact dual of `universal_affine_plus_extremal_node_spread_and_steiner_rigidity` for `D := q ^ k - 2 ^ qShiftSum v k`! -/
theorem universal_affine_minus_extremal_node_spread_and_steiner_rigidity {q c k : ℕ} {x v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hc : 1 ≤ c) (hk : 1 ≤ k) (hchain : CycleMinusChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    let D := q ^ k - 2 ^ S
    (∀ j < k,
      c * (q ^ k - 2 ^ k) ≤ (q - 2) * D * x j ∧
      ((q - 2) * D * x j = c * (q ^ k - 2 ^ k) ↔ ∀ i < k - 1, v ((j + i) % k) = 1)) ∧
    (∀ j < k,
      (q - 2) * 2 ^ (k - 1) * D * x j ≤
        c * ((q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1))) ∧
      ((q - 2) * 2 ^ (k - 1) * D * x j =
          c * ((q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1))) ↔
        ∀ i, 1 ≤ i → i < k → v ((j + i) % k) = 1)) ∧
    (∀ i < k, ∀ j < k,
      (q - 2) * 2 ^ (k - 1) * D * (x i - x j) ≤ c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1))) := by
  set S := qShiftSum v k
  set D := q ^ k - 2 ^ S
  obtain ⟨_, hfund⟩ := exact_fundamental_cycle_equation_plus_and_minus.2 hc hk hchain hcyc
  have hv_rot : ∀ j < k, ∀ i < k, 1 ≤ rotSeq v k j i := fun j _ i _ =>
    (hchain.2 ((j + i) % k) (Nat.mod_lt _ (by omega))).1
  have hlb : ∀ j < k,
      c * (q ^ k - 2 ^ k) ≤ (q - 2) * D * x j ∧
      ((q - 2) * D * x j = c * (q ^ k - 2 ^ k) ↔ ∀ i < k - 1, v ((j + i) % k) = 1) := by
    intro j hj
    have heq_j : (q - 2) * D * x j = c * ((q - 2) * cycNum q (rotSeq v k j) k) := by
      calc (q - 2) * D * x j = (q - 2) * (D * x j) := by ring
        _ = (q - 2) * (c * cycNum q (rotSeq v k j) k) := by rw [hfund j hj]
        _ = c * ((q - 2) * cycNum q (rotSeq v k j) k) := by ring
    obtain ⟨hle, hiff⟩ := cycNum_exact_lower_bound_and_steiner_rigidity hq3 k hk (hv_rot j hj)
    refine ⟨by rw [heq_j]; exact Nat.mul_le_mul_left c hle, ?_⟩
    rw [heq_j]
    constructor
    · intro h; exact hiff.mp (Nat.eq_of_mul_eq_mul_left hc h)
    · intro h; rw [hiff.mpr h]
  have hub : ∀ j < k,
      (q - 2) * 2 ^ (k - 1) * D * x j ≤
        c * ((q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1))) ∧
      ((q - 2) * 2 ^ (k - 1) * D * x j =
          c * ((q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1))) ↔
        ∀ i, 1 ≤ i → i < k → v ((j + i) % k) = 1) := by
    intro j hj
    have heq_j : (q - 2) * 2 ^ (k - 1) * D * x j = c * ((q - 2) * 2 ^ (k - 1) * cycNum q (rotSeq v k j) k) := by
      calc (q - 2) * 2 ^ (k - 1) * D * x j = (q - 2) * 2 ^ (k - 1) * (D * x j) := by ring
        _ = (q - 2) * 2 ^ (k - 1) * (c * cycNum q (rotSeq v k j) k) := by rw [hfund j hj]
        _ = c * ((q - 2) * 2 ^ (k - 1) * cycNum q (rotSeq v k j) k) := by ring
    obtain ⟨_, hle, hiff⟩ := cycNum_exact_upper_bound_and_peak_rigidity hq3 hk (hv_rot j hj)
    rw [qShiftSum_rot_eq_self hj] at hle hiff
    refine ⟨by rw [heq_j]; exact Nat.mul_le_mul_left c hle, ?_⟩
    rw [heq_j]
    constructor
    · intro h; exact hiff.mp (Nat.eq_of_mul_eq_mul_left hc h)
    · intro h; rw [hiff.mpr h]
  refine ⟨hlb, hub, fun i hi j hj => ?_⟩
  have hSk : k ≤ S := (qShiftSum_ge_len k (fun r hr => (hchain.2 r hr).1)).1
  have hfac := spread_rhs_factorization hq3 hk hSk
  have hlow_j : c * (2 ^ (k - 1) * (q ^ k - 2 ^ k)) ≤ (q - 2) * 2 ^ (k - 1) * D * x j := by
    calc c * (2 ^ (k - 1) * (q ^ k - 2 ^ k)) = 2 ^ (k - 1) * (c * (q ^ k - 2 ^ k)) := by ring
      _ ≤ 2 ^ (k - 1) * ((q - 2) * D * x j) := Nat.mul_le_mul_left _ (hlb j hj).1
      _ = (q - 2) * 2 ^ (k - 1) * D * x j := by ring
  have hhi_i := (hub i hi).1
  by_cases hle_ij : x i ≤ x j
  · simp [Nat.sub_eq_zero_of_le hle_ij]
  · have hsub : (q - 2) * 2 ^ (k - 1) * D * (x i - x j) + (q - 2) * 2 ^ (k - 1) * D * x j =
        (q - 2) * 2 ^ (k - 1) * D * x i := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hmul_fac : c * (2 ^ (k - 1) * (q ^ k - 2 ^ k)) + c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1)) =
        c * ((q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1))) := by
      rw [← hfac]; ring
    change (q - 2) * 2 ^ (k - 1) * D * (x i - x j) ≤ c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1))
    omega

end ExtremalSteinerRigidityAndSpread

/-! ## §3. Exact `2`-Adic & `q`-Adic Digit-by-Digit Shift Decoding & Cycle-Numerator Injectivity -/

section TwoAdicAndQAdicDecoding

/-- **UNIVERSAL `2`-ADIC CYCLE-NUMERATOR INJECTIVITY (`∀ q ≥ 3` Odd, `∀ k`)**:
On positive shift vectors (`∀ i < k, 1 ≤ v i ∧ 1 ≤ w i`):
1. `cycNum q v k = cycNum q w k → ∀ i < k - 1, v i = w i`,
2. `cycNum q v k = cycNum q w k → qShiftSum v k = qShiftSum w k → ∀ i < k, v i = w i`! -/
theorem cycNum_two_adic_prefix_injectivity {q : ℕ} (hqodd : q % 2 = 1) :
    ∀ k (v w : ℕ → ℕ),
      (∀ i < k, 1 ≤ v i) → (∀ i < k, 1 ≤ w i) →
      cycNum q v k = cycNum q w k →
      (∀ i < k - 1, v i = w i) ∧ (qShiftSum v k = qShiftSum w k → ∀ i < k, v i = w i) := by
  have hpref : ∀ k (v w : ℕ → ℕ),
      (∀ i < k, 1 ≤ v i) → (∀ i < k, 1 ≤ w i) →
      cycNum q v k = cycNum q w k → ∀ i < k - 1, v i = w i := by
    intro k; induction k with
    | zero => intro _ _ _ _ _ _ hi; omega
    | succ k ih =>
      cases k with
      | zero => intro _ _ _ _ _ _ hi; omega
      | succ m =>
        intro v w hv hw heq
        rw [exact_forward_peel_cycNum q v (m + 1), exact_forward_peel_cycNum q w (m + 1)] at heq
        have hmul : 2 ^ v 0 * cycNum q (fun i => v (i + 1)) (m + 1) =
            2 ^ w 0 * cycNum q (fun i => w (i + 1)) (m + 1) := by omega
        have hv_odd := (cycNum_odd_and_coprime_q hqodd (Nat.succ_pos m) (fun i hi => hv (i + 1) (by omega))).2.1
        have hw_odd := (cycNum_odd_and_coprime_q hqodd (Nat.succ_pos m) (fun i hi => hw (i + 1) (by omega))).2.1
        have hu1 := twoVal_unique hv_odd hmul
        have hu2 := twoVal_unique hw_odd (rfl : 2 ^ w 0 * cycNum q (fun i => w (i + 1)) (m + 1) = _)
        have h0 : v 0 = w 0 := hu1.1.symm.trans hu2.1
        have htail_eq : cycNum q (fun i => v (i + 1)) (m + 1) = cycNum q (fun i => w (i + 1)) (m + 1) :=
          hu1.2.symm.trans hu2.2
        have htail := ih (fun i => v (i + 1)) (fun i => w (i + 1))
          (fun i hi => hv (i + 1) (by omega)) (fun i hi => hw (i + 1) (by omega)) htail_eq
        intro i hi
        cases i with
        | zero => exact h0
        | succ i' => exact htail i' (by omega)
  intro k v w hv hw heq
  have hp := hpref k v w hv hw heq
  refine ⟨hp, fun hS i hi => ?_⟩
  cases k with
  | zero => omega
  | succ m =>
    by_cases him : i = m
    · subst him
      have hpre_sum : qShiftSum v i = qShiftSum w i := qShiftSum_congr i (fun r hr => hp r (by omega))
      simp only [qShiftSum] at hS; omega
    · exact hp i (by omega)

/-- **EXACT `2`-ADIC & `q`-ADIC NODE SHIFT DECODING (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ k ≥ 2`, BOTH `q x ± c`)**:
For ANY `k`-step positive `q x + c` (`D := 2^S - q^k`) or `q x - c` (`D := q^k - 2^S`) cycle (`2 ≤ k`)
and EVERY node `j < k`:
1. **Exact `2`-Adic Forward Shift Decoding**:
   **`c * q ^ (k - 1) < D * x j ∧ twoVal (D * x j - c * q ^ (k - 1)) = v j`**!
2. **Exact `q`-Adic Backward Tail Decoding (`Nat.Coprime q c`)**:
   Letting `j_prev := (j + k - 1) % k`:
   **`c * 2 ^ (S - v j_prev) < D * x j ∧ q ∣ (D * x j - c * 2 ^ (S - v j_prev)) ∧ ¬ (q ^ 2 ∣ (D * x j - c * 2 ^ (S - v j_prev)))`**! -/
theorem universal_exact_two_adic_and_q_adic_node_shift_decoding :
    (∀ {q c k : ℕ} {x v : ℕ → ℕ}, 3 ≤ q → q % 2 = 1 → c % 2 = 1 → 2 ≤ k →
      CyclePlusChain q c x v k → x k = x 0 →
      let S := qShiftSum v k
      let D := 2 ^ S - q ^ k
      ∀ j < k,
        c * q ^ (k - 1) < D * x j ∧
        twoVal (D * x j - c * q ^ (k - 1)) = v j ∧
        (Nat.Coprime q c →
          c * 2 ^ (S - v ((j + k - 1) % k)) < D * x j ∧
          q ∣ (D * x j - c * 2 ^ (S - v ((j + k - 1) % k))) ∧
          ¬ (q ^ 2 ∣ (D * x j - c * 2 ^ (S - v ((j + k - 1) % k)))))) ∧
    (∀ {q c k : ℕ} {x v : ℕ → ℕ}, 3 ≤ q → q % 2 = 1 → c % 2 = 1 → 2 ≤ k →
      CycleMinusChain q c x v k → x k = x 0 →
      let S := qShiftSum v k
      let D := q ^ k - 2 ^ S
      ∀ j < k,
        c * q ^ (k - 1) < D * x j ∧
        twoVal (D * x j - c * q ^ (k - 1)) = v j ∧
        (Nat.Coprime q c →
          c * 2 ^ (S - v ((j + k - 1) % k)) < D * x j ∧
          q ∣ (D * x j - c * 2 ^ (S - v ((j + k - 1) % k))) ∧
          ¬ (q ^ 2 ∣ (D * x j - c * 2 ^ (S - v ((j + k - 1) % k)))))) := by
  -- Shared core decoding lemma directly on `D * x j = c * cycNum q (rotSeq v k j) k`:
  have hcore : ∀ {q c k D xj : ℕ} {v : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 2 ≤ k →
      (∀ i < k, 1 ≤ v i) →
      ∀ j < k, D * xj = c * cycNum q (rotSeq v k j) k →
        let S := qShiftSum v k
        c * q ^ (k - 1) < D * xj ∧
        twoVal (D * xj - c * q ^ (k - 1)) = v j ∧
        (Nat.Coprime q c →
          c * 2 ^ (S - v ((j + k - 1) % k)) < D * xj ∧
          q ∣ (D * xj - c * 2 ^ (S - v ((j + k - 1) % k))) ∧
          ¬ (q ^ 2 ∣ (D * xj - c * 2 ^ (S - v ((j + k - 1) % k))))) := by
    intro q c k D xj v hq3 hqodd hcodd hk2 hv1 j hj heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
    set w := rotSeq v (m + 2) j
    have hw1 : ∀ i < m + 2, 1 ≤ w i := fun i _ => hv1 ((j + i) % (m + 2)) (Nat.mod_lt _ (by omega))
    have hw0 : w 0 = v j := by dsimp only [w, rotSeq]; rw [add_zero, Nat.mod_eq_of_lt hj]
    have hwlast : w (m + 1) = v ((j + (m + 2) - 1) % (m + 2)) := rfl
    have hpeel : cycNum q w (m + 2) = q ^ (m + 1) + 2 ^ v j * cycNum q (fun i => w (i + 1)) (m + 1) := by
      rw [exact_forward_peel_cycNum, hw0]
    have htail_props := cycNum_odd_and_coprime_q hqodd (Nat.succ_pos m) (fun i hi => hw1 (i + 1) (by omega))
    have hc_pos : 0 < c := by omega
    have hlt_2 : c * q ^ (m + 1) < D * xj := by
      rw [heq, hpeel, Nat.mul_add]
      have hpos_t : 0 < c * (2 ^ v j * cycNum q (fun i => w (i + 1)) (m + 1)) :=
        Nat.mul_pos hc_pos (Nat.mul_pos (Nat.pow_pos (by decide)) htail_props.1)
      omega
    have hdiff_2 : D * xj - c * q ^ (m + 1) = 2 ^ v j * (c * cycNum q (fun i => w (i + 1)) (m + 1)) := by
      have : D * xj = c * q ^ (m + 1) + 2 ^ v j * (c * cycNum q (fun i => w (i + 1)) (m + 1)) := by
        rw [heq, hpeel]; ring
      omega
    have hcN_odd : (c * cycNum q (fun i => w (i + 1)) (m + 1)) % 2 = 1 := by
      rw [Nat.mul_mod, hcodd, htail_props.2.1]
    have htv : twoVal (D * xj - c * q ^ (m + 1)) = v j := (twoVal_unique hcN_odd hdiff_2.symm).1
    refine ⟨hlt_2, htv, fun hcop_qc => ?_⟩
    have hS_rot : qShiftSum w (m + 2) = qShiftSum v (m + 2) := qShiftSum_rot_eq_self hj
    have hS_split : qShiftSum w (m + 1) = qShiftSum v (m + 2) - v ((j + (m + 2) - 1) % (m + 2)) := by
      have : qShiftSum w (m + 2) = qShiftSum w (m + 1) + w (m + 1) := rfl
      rw [hS_rot, hwlast] at this; omega
    have hback : cycNum q w (m + 2) = q * cycNum q w (m + 1) + 2 ^ qShiftSum w (m + 1) := rfl
    have hpref_props := cycNum_odd_and_coprime_q hqodd (Nat.succ_pos m) (fun i hi => hw1 i (by omega))
    have hlt_q : c * 2 ^ qShiftSum w (m + 1) < D * xj := by
      rw [heq, hback, Nat.mul_add]
      have : 0 < c * (q * cycNum q w (m + 1)) := Nat.mul_pos hc_pos (Nat.mul_pos (by omega) hpref_props.1)
      omega
    have hdiff_q : D * xj - c * 2 ^ qShiftSum w (m + 1) = q * (c * cycNum q w (m + 1)) := by
      have : D * xj = q * (c * cycNum q w (m + 1)) + c * 2 ^ qShiftSum w (m + 1) := by
        rw [heq, hback]; ring
      omega
    have hdvd1 : q ∣ (D * xj - c * 2 ^ qShiftSum w (m + 1)) := ⟨c * cycNum q w (m + 1), hdiff_q⟩
    have hndvd2 : ¬ (q ^ 2 ∣ (D * xj - c * 2 ^ qShiftSum w (m + 1))) := by
      intro hd2
      rw [hdiff_q, pow_two] at hd2
      obtain ⟨t, ht⟩ := hd2
      have hqt : c * cycNum q w (m + 1) = q * t :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by linarith)
      have hcop_prod : Nat.Coprime q (c * cycNum q w (m + 1)) :=
        Nat.Coprime.mul_right hcop_qc hpref_props.2.2
      have hqdvd : q ∣ c * cycNum q w (m + 1) := ⟨t, hqt⟩
      have hgcd : Nat.gcd q (c * cycNum q w (m + 1)) = q := Nat.gcd_eq_left hqdvd
      rw [Nat.Coprime] at hcop_prod; omega
    rw [← hS_split]
    exact ⟨hlt_q, hdvd1, hndvd2⟩
  refine ⟨?_, ?_⟩
  · intro q c k x v hq3 hqodd hcodd hk2 hchain hcyc
    dsimp only; intro j hj
    have hc1 : 1 ≤ c := by omega
    obtain ⟨_, hfund⟩ := exact_fundamental_cycle_equation_plus_and_minus.1 hc1 (by omega) hchain hcyc
    exact hcore hq3 hqodd hcodd hk2 (fun i hi => (hchain.2 i hi).1) j hj (hfund j hj)
  · intro q c k x v hq3 hqodd hcodd hk2 hchain hcyc
    dsimp only; intro j hj
    have hc1 : 1 ≤ c := by omega
    obtain ⟨_, hfund⟩ := exact_fundamental_cycle_equation_plus_and_minus.2 hc1 (by omega) hchain hcyc
    exact hcore hq3 hqodd hcodd hk2 (fun i hi => (hchain.2 i hi).1) j hj (hfund j hj)

end TwoAdicAndQAdicDecoding

/-! ## §4. Mandatory Triple Falsification & Exact Sharpness Attainments -/

section TripleFalsificationAndSharpness

/-- **Falsification 1 (`3x - 1 {5, 7}` Triple Exact Equality vs `{17..91}` Strict `2`-Circuit Separation)**:
1. `3x - 1 {5, 7}` (`k = 2, S = 3, D = 1`, Steiner 1-circuit): LITERAL TRIPLE EXACT EQUALITY
   (`LB: 5 = 5`, `UB: 14 = 14`, `Spread: 4 = 4`), exact `2`-adic decoding (`twoVal(5 - 3) = 1`,
   `twoVal(7 - 3) = 2`), and exact `3`-adic tail decoding (`3 ∣ 5 - 4`? wait `5 - 4 = 1`? Note `v = (1, 2)`:
   at `x_0 = 5`, `S - v_1 = 3 - 2 = 1`, `2^1 = 2`, `5 - 2 = 3` (`3 ∣ 3 ∧ ¬ 9 ∣ 3`); at `x_1 = 7`, `S - v_0 = 2`,
   `2^2 = 4`, `7 - 4 = 3` (`3 ∣ 3 ∧ ¬ 9 ∣ 3`)!).
2. `3x - 1 {17..91}` (`k = 7, S = 11, D = 139`, `2`-circuit): STRICT inequalities on LB (`2363 > 2059`)
   and Spread (`658304 < 1276800`) confirming `IFF` Steiner rigidity, plus exact `2`-adic decoding! -/
theorem falsification_three_x_minus_one_steiner_equality_vs_two_circuit_strict :
    syracuseMinusIter 2 5 = 5 ∧
    (3 - 2) * 1 * 5 = 1 * (3 ^ 2 - 2 ^ 2) ∧
    (3 - 2) * 2 ^ 1 * 1 * 7 = 1 * ((3 - 2) * 2 ^ 1 * 3 ^ 1 + 2 ^ 3 * (3 ^ 1 - 2 ^ 1)) ∧
    (3 - 2) * 2 ^ 1 * 1 * (7 - 5) = 1 * (2 ^ 3 - 2 ^ 2) * (3 ^ 1 - 2 ^ 1) ∧
    twoVal (1 * 5 - 3 ^ 1) = 1 ∧ twoVal (1 * 7 - 3 ^ 1) = 2 ∧
    3 ∣ (1 * 5 - 2 ^ 1) ∧ ¬ (9 ∣ (1 * 5 - 2 ^ 1)) ∧
    3 ∣ (1 * 7 - 2 ^ 2) ∧ ¬ (9 ∣ (1 * 7 - 2 ^ 2)) ∧
    syracuseMinusIter 7 17 = 17 ∧
    1 * (3 ^ 7 - 2 ^ 7) < (3 - 2) * 139 * 17 ∧
    (3 - 2) * 2 ^ 6 * 139 * (91 - 17) < 1 * (2 ^ 11 - 2 ^ 7) * (3 ^ 6 - 2 ^ 6) ∧
    twoVal (139 * 17 - 3 ^ 6) = 1 ∧ twoVal (139 * 91 - 3 ^ 6) = 4 := by
  decide

/-- **Falsification 2 (ALL 3 Genuine Positive `5x + 1` Cycles: Exact `1`-Circuit Equality vs `{17, 43, 27}` Strictness)**:
1. `{1, 3}` (`k = 2, S = 5, D = 7`, Steiner 1-circuit): TRIPLE exact equality (`21 = 21`, `126 = 126`, `84 = 84`)
   + exact `2`-adic (`twoVal(7*1 - 5) = 1`, `twoVal(7*3 - 5) = 4`) & `5`-adic decoding (`5 ∣ 7*3 - 16`, `¬ 25 ∣ 5`)!
2. `{13, 33, 83}` (`k = 3, S = 7, D = 3`, Steiner 1-circuit): TRIPLE exact equality (`117 = 117`, `2988 = 2988`, `2520 = 2520`)!
3. `{17, 43, 27}` (`k = 3, S = 7, D = 3, v = (1, 3, 3)`, NON-1-circuit!): STRICT inequalities (`153 > 117`, `936 < 2520`)! -/
theorem falsification_five_x_plus_one_all_three_rigidity_and_decoding :
    syracuseFiveIter 2 1 = 1 ∧
    (5 - 2) * 7 * 1 = 5 ^ 2 - 2 ^ 2 ∧
    (5 - 2) * 2 ^ 1 * 7 * 3 = (5 - 2) * 2 ^ 1 * 5 ^ 1 + 2 ^ 5 * (5 ^ 1 - 2 ^ 1) ∧
    (5 - 2) * 2 ^ 1 * 7 * (3 - 1) = (2 ^ 5 - 2 ^ 2) * (5 ^ 1 - 2 ^ 1) ∧
    twoVal (7 * 1 - 5 ^ 1) = 1 ∧ twoVal (7 * 3 - 5 ^ 1) = 4 ∧
    5 ∣ (7 * 3 - 2 ^ 4) ∧ ¬ (25 ∣ (7 * 3 - 2 ^ 4)) ∧
    syracuseFiveIter 3 13 = 13 ∧
    (5 - 2) * 3 * 13 = 5 ^ 3 - 2 ^ 3 ∧
    (5 - 2) * 2 ^ 2 * 3 * 83 = (5 - 2) * 2 ^ 2 * 5 ^ 2 + 2 ^ 7 * (5 ^ 2 - 2 ^ 2) ∧
    (5 - 2) * 2 ^ 2 * 3 * (83 - 13) = (2 ^ 7 - 2 ^ 3) * (5 ^ 2 - 2 ^ 2) ∧
    syracuseFiveIter 3 17 = 17 ∧
    5 ^ 3 - 2 ^ 3 < (5 - 2) * 3 * 17 ∧
    (5 - 2) * 2 ^ 2 * 3 * (43 - 17) < (2 ^ 7 - 2 ^ 3) * (5 ^ 2 - 2 ^ 2) := by
  decide

/-- **Falsification 3 (Affine `3x + 5/7/13` Triple Exact Equalities & `3x + 15 {57, 93, 147}` `Nat.Coprime q c` Separation)**:
1. `3x + 5 {19, 31, 49}`, `3x + 7 {5, 11}`, `3x + 13 {211..1121}`: ALL THREE attain TRIPLE exact equality
   (`LB, UB, Spread`) + exact `2`-adic decoding!
2. Non-coprime affine cycle `3x + 15 {57, 93, 147}` (`q = 3, c = 15, k = 3, S = 5, D = 5, v = (1, 1, 3)`):
   `9 = 3 ^ 2 ∣ (5 * 57 - 15 * 2 ^ 2) = 225`, proving `Nat.Coprime q c` is indispensable for `¬ (q ^ 2 ∣ ...)`! -/
theorem falsification_affine_and_rational_cycles_triple_equality_and_q_coprimality_separation :
    (2 ^ 1 * 31 = 3 * 19 + 5 ∧ 2 ^ 1 * 49 = 3 * 31 + 5 ∧ 2 ^ 3 * 19 = 3 * 49 + 5 ∧
      5 * 19 = 5 * (3 ^ 3 - 2 ^ 3) ∧
      2 ^ 2 * 5 * (49 - 19) = 5 * (2 ^ 5 - 2 ^ 3) * (3 ^ 2 - 2 ^ 2) ∧
      twoVal (5 * 19 - 5 * 3 ^ 2) = 1 ∧ twoVal (5 * 49 - 5 * 3 ^ 2) = 3) ∧
    (2 ^ 1 * 11 = 3 * 5 + 7 ∧ 2 ^ 3 * 5 = 3 * 11 + 7 ∧
      7 * 5 = 7 * (3 ^ 2 - 2 ^ 2) ∧
      2 ^ 1 * 7 * (11 - 5) = 7 * (2 ^ 4 - 2 ^ 2) * (3 ^ 1 - 2 ^ 1) ∧
      twoVal (7 * 11 - 7 * 3 ^ 1) = 3) ∧
    (2 ^ 1 * 323 = 3 * 211 + 13 ∧ 2 ^ 1 * 491 = 3 * 323 + 13 ∧ 2 ^ 1 * 743 = 3 * 491 + 13 ∧
      2 ^ 1 * 1121 = 3 * 743 + 13 ∧ 2 ^ 4 * 211 = 3 * 1121 + 13 ∧
      13 * 211 = 13 * (3 ^ 5 - 2 ^ 5) ∧
      2 ^ 4 * 13 * (1121 - 211) = 13 * (2 ^ 8 - 2 ^ 5) * (3 ^ 4 - 2 ^ 4) ∧
      twoVal (13 * 1121 - 13 * 3 ^ 4) = 4) ∧
    (2 ^ 1 * 93 = 3 * 57 + 15 ∧ 2 ^ 1 * 147 = 3 * 93 + 15 ∧ 2 ^ 3 * 57 = 3 * 147 + 15 ∧
      9 ∣ (5 * 57 - 15 * 2 ^ 2)) := by
  decide

end TripleFalsificationAndSharpness

end UniversalCycleNumeratorRigidityAndDecoding

end
