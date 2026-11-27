module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.PolynomialCollatz
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Carry Mealy Transducer for `3n + 1`, Popcount Conservation, Carry Markov Chain, Zeckendorf Carry-Free Theorem, & `𝔽₂[X]` Bridge

This standalone module develops the complete exact binary-carry theory of Collatz multiplication
`3n + c` (`c ∈ {0, 1, 2}`), completely unconditionally with strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`):

1. **§1 Exact 3-State Mealy Carry Transducer & True Addition-Carry Decomposition**:
   - `carryNext`, `outBit`, `carryAt`, `outBitAt`, bit-for-bit reconstruction `transducer_reconstruct`,
     exact bit identity `transducer_bit_eq : (3 * n + c.val).testBit j = outBitAt c n j`.
   - True binary addition carry `addCarryAt` for `n + 2 * n + c` (`c : Fin 2`) and the exact
     decomposition `carryAt_eq_two_mul_bit_add_addCarryAt`:
     `(carryAt c3 n j).val = ((2 * n).testBit j).toNat + (addCarryAt c n j).val`.
2. **§2 Universal Popcount–Carry Conservation Laws & Extremal Families**:
   - `popcount`, `totalCarries`, `totalCarriesFull`, `addCarries`, `addCarriesFull`.
   - **`popcount_add_totalCarriesFull`**: `popcount (3 * n + c.val) + totalCarriesFull c n = 3 * popcount n + c.val`
     (and for true addition carries: **`popcount_add_addCarriesFull`**:
     `popcount (3 * n + c.val) + addCarriesFull c n = 2 * popcount n + c.val`).
   - Exact extremal families: Mersenne `2^k - 1` (`popcount = k → k`, `totalCarriesFull 1 = 2k + 1`,
     `addCarriesFull 1 = k + 1`) and alternating `(4^r - 1) / 3` (`popcount = r → 1`,
     `totalCarriesFull 1 = 3r`, `addCarriesFull 1 = 2r`).
3. **§3 Exact Doubly-Stochastic Carry Markov Chain (`{1, 1/2, -1/2}` Spectrum) & Exact Average Carries**:
   - `carryMarkov : Matrix (Fin 3) (Fin 3) ℝ`, exact pushforward `carryAt_card_eq_carryMarkov_pow`,
     closed-form spectral decomposition `carryMarkov_pow_apply`, exact `2^{-k}` mixing
     `carryMarkov_pow_sub_third_le` (`≤ (2/3) * (1/2)^k`), and exact average-carry identities on
     `Fin (2^k)` (`sum_totalCarries_one_eq : ∑ n : Fin (2^k), totalCarries 1 k n.val = k * 2^k`).
4. **§4 Zeckendorf / Fibonacci Carry-Free Multiplication Theorem & Trailing-Bit Collatz Runs**:
   - **`addCarriesFull_zero_eq_zero_iff`**: 5-way equivalence for carry-free `3 * n = n + 2 * n`
     (`addCarriesFull 0 n = 0 ↔ totalCarriesFull 0 n = popcount n ↔ popcount (3 * n) = 2 * popcount n
     ↔ (∀ j, ¬(n.testBit j = true ∧ n.testBit (j + 1) = true)) ↔ n &&& (n / 2) = 0`).
   - **`card_carryFree_mul3_eq_fib`**: exact count on `Fin (2^k)` is `Nat.fib (k + 2)`, with
     exponential density decay `≤ 2 * (5 / 6)^k`.
   - Exact trailing-bit compressed-Collatz runs `compIter_mersenne_tail` and `compIter_pow2_tail`.
5. **§5 Exact Carry-Suppression Bridge to `𝔽₂[X]` (`PolynomialCollatz`)**:
   - `natToF2Poly`, `carryFreeCollatzStep`, `carryFreeCollatzIter`, `xor_two_mul_eq_three_mul_iff`.
   - **`natToF2Poly_carryFreeCollatzStep`** & **`natToF2Poly_carryFreeCollatzIter`**: exact
     conjugacy to `PolynomialCollatz.polyCollatzStepF2` / `polyCollatzIterF2`, yielding
     **`carryFreeCollatz_reaches_one_bound`** (`k ≤ (Nat.log 2 n)^2 + 2 * Nat.log 2 n`),
     **`carryFreeCollatz_reaches_one`**, and **`carryFreeCollatz_no_nontrivial_cycles`**.
-/

@[expose] public section

open scoped BigOperators

/-!
## §1. Exact 3-State Mealy Carry Transducer & Binary Addition-Carry Decomposition
-/

section CarryTransducer

/-- Next carry state of the 3-state binary multiplier transducer for `3 * n + c`:
`3 * b + c = 2 * carryNext c b + outBit c b`. -/
def carryNext (c : Fin 3) (b : Bool) : Fin 3 :=
  ⟨(3 * b.toNat + c.val) / 2, by have := c.isLt; cases b <;> dsimp [Bool.toNat] <;> omega⟩

/-- Output bit of the 3-state binary multiplier transducer for `3 * n + c`. -/
def outBit (c : Fin 3) (b : Bool) : Bool :=
  decide ((3 * b.toNat + c.val) % 2 = 1)

theorem carryNext_outBit_eq (c : Fin 3) (b : Bool) :
    2 * (carryNext c b).val + (outBit c b).toNat = 3 * b.toNat + c.val := by
  unfold carryNext outBit
  cases b <;> fin_cases c <;> decide

/-- Carry state entering bit position `j` when computing `3 * n + c.val` LSB-first. -/
def carryAt (c : Fin 3) (n : ℕ) : ℕ → Fin 3
  | 0 => c
  | j + 1 => carryNext (carryAt c n j) (n.testBit j)

/-- Output bit produced at position `j` when computing `3 * n + c.val` LSB-first. -/
def outBitAt (c : Fin 3) (n j : ℕ) : Bool :=
  outBit (carryAt c n j) (n.testBit j)

theorem carryAt_zero (c : Fin 3) (n : ℕ) : carryAt c n 0 = c := rfl

theorem carryAt_succ (c : Fin 3) (n j : ℕ) :
    carryAt c n (j + 1) = carryNext (carryAt c n j) (n.testBit j) := rfl

/-- Elementary bit-splitting identity: `n % 2^(k + 1) = n % 2^k + (n.testBit k).toNat * 2^k`. -/
private theorem mod_two_pow_succ_eq (n k : ℕ) :
    n % 2 ^ (k + 1) = n % 2 ^ k + (n.testBit k).toNat * 2 ^ k := by
  have hbit : (n.testBit k).toNat = (n / 2 ^ k) % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h2 : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by omega
    rcases h2 with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hbit, pow_succ, Nat.mod_mul]
  ring

/-- `carryAt c n k` depends only on `n % 2^k`. -/
theorem carryAt_mod_two_pow (c : Fin 3) (n k : ℕ) :
    carryAt c (n % 2 ^ k) k = carryAt c n k := by
  suffices h : ∀ j ≤ k, carryAt c (n % 2 ^ k) j = carryAt c n j from h k le_rfl
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [carryAt_succ, carryAt_succ, ih (by omega), Nat.testBit_mod_two_pow]
    have hlt : j < k := by omega
    simp [hlt]

/-- **Theorem 1.1 (Bit-for-Bit Mealy Transducer Reconstruction)**:
for ALL `c : Fin 3`, `n : ℕ`, and `k : ℕ`,
`(∑ j ∈ Finset.range k, (outBitAt c n j).toNat * 2 ^ j) + (carryAt c n k).val * 2 ^ k = 3 * (n % 2 ^ k) + c.val`. -/
theorem transducer_reconstruct (c : Fin 3) (n k : ℕ) :
    (∑ j ∈ Finset.range k, (outBitAt c n j).toNat * 2 ^ j) + (carryAt c n k).val * 2 ^ k =
      3 * (n % 2 ^ k) + c.val := by
  induction k with
  | zero => simp [carryAt_zero, Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, carryAt_succ, mod_two_pow_succ_eq]
    have hstep := carryNext_outBit_eq (carryAt c n k) (n.testBit k)
    have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    change (∑ j ∈ Finset.range k, (outBitAt c n j).toNat * 2 ^ j) +
        (outBit (carryAt c n k) (n.testBit k)).toNat * 2 ^ k +
        (carryNext (carryAt c n k) (n.testBit k)).val * 2 ^ (k + 1) =
      3 * (n % 2 ^ k + (n.testBit k).toNat * 2 ^ k) + c.val
    rw [h2pow]
    have hmul :
        ((outBit (carryAt c n k) (n.testBit k)).toNat +
          2 * (carryNext (carryAt c n k) (n.testBit k)).val) * 2 ^ k =
        (3 * (n.testBit k).toNat + (carryAt c n k).val) * 2 ^ k := by
      rw [add_comm, hstep]
    linarith

/-- Sum of `k` bits is strictly less than `2 ^ k`. -/
private theorem sum_bits_lt_two_pow (f : ℕ → Bool) (k : ℕ) :
    ∑ j ∈ Finset.range k, (f j).toNat * 2 ^ j < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hle : (f k).toNat * 2 ^ k ≤ 2 ^ k := by cases f k <;> simp
    omega

/-- **Theorem 1.2 (Exact Bitwise Correctness)**:
for EVERY `c : Fin 3`, `n : ℕ`, and `j : ℕ`, bit `j` of `3 * n + c.val` equals `outBitAt c n j`! -/
theorem transducer_bit_eq (c : Fin 3) (n j : ℕ) :
    (3 * n + c.val).testBit j = outBitAt c n j := by
  have hrec := transducer_reconstruct c n (j + 1)
  have hdiv : n = n % 2 ^ (j + 1) + 2 ^ (j + 1) * (n / 2 ^ (j + 1)) := by
    have := Nat.div_add_mod n (2 ^ (j + 1))
    linarith
  have hfull : 3 * n + c.val =
      (∑ i ∈ Finset.range (j + 1), (outBitAt c n i).toNat * 2 ^ i) +
        ((carryAt c n (j + 1)).val + 3 * (n / 2 ^ (j + 1))) * 2 ^ (j + 1) := by
    calc
      3 * n + c.val = 3 * (n % 2 ^ (j + 1)) + c.val + 3 * (n / 2 ^ (j + 1)) * 2 ^ (j + 1) := by
        conv_lhs => rw [hdiv]
        ring
      _ = _ := by rw [← hrec]; ring
  have hmod : (3 * n + c.val) % 2 ^ (j + 1) =
      ∑ i ∈ Finset.range (j + 1), (outBitAt c n i).toNat * 2 ^ i := by
    rw [hfull, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (sum_bits_lt_two_pow (outBitAt c n) (j + 1))]
  rw [Finset.sum_range_succ] at hmod
  have hlt_j : ∑ i ∈ Finset.range j, (outBitAt c n i).toNat * 2 ^ i < 2 ^ j :=
    sum_bits_lt_two_pow (outBitAt c n) j
  have hbit_mod : (3 * n + c.val).testBit j = ((3 * n + c.val) % 2 ^ (j + 1)).testBit j := by
    rw [Nat.testBit_mod_two_pow]
    simp
  rw [hbit_mod, hmod, Nat.testBit_eq_decide_div_mod_eq,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt hlt_j, zero_add]
  cases outBitAt c n j <;> decide

/-- Once `2 ^ k > 3 * n + c.val`, the carry state vanishes identically for all `j ≥ k`. -/
theorem carryAt_eq_zero_of_lt_two_pow {c : Fin 3} {n k : ℕ} (hlt : 3 * n + c.val < 2 ^ k) :
    carryAt c n k = 0 := by
  have hrec := transducer_reconstruct c n k
  have hmod_le : n % 2 ^ k ≤ n := Nat.mod_le n (2 ^ k)
  have hle : (carryAt c n k).val * 2 ^ k < 2 ^ k := by omega
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hv0 : (carryAt c n k).val = 0 := by nlinarith
  exact Fin.ext hv0

theorem carryAt_eq_zero_of_ge {c : Fin 3} {n k j : ℕ} (hlt : 3 * n + c.val < 2 ^ k) (hjk : k ≤ j) :
    carryAt c n j = 0 := by
  have hlt_j : 3 * n + c.val < 2 ^ j :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hjk)
  exact carryAt_eq_zero_of_lt_two_pow hlt_j

/-- True binary addition carry `∈ {0, 1}` when adding `n + 2 * n + c.val` (`c : Fin 2`). -/
def addCarryAt (c : Fin 2) (n : ℕ) : ℕ → Fin 2
  | 0 => c
  | j + 1 =>
      ⟨((n.testBit j).toNat + ((2 * n).testBit j).toNat + (addCarryAt c n j).val) / 2, by
        have := (addCarryAt c n j).isLt
        cases n.testBit j <;> cases (2 * n).testBit j <;> dsimp [Bool.toNat] <;> omega⟩

/-- **Theorem 1.3 (Exact Carry Decomposition)**:
the 3-state multiplier state `carryAt` decomposes identically into the shifted input bit plus the
true binary addition carry of `n + 2 * n + c`:
`(carryAt ⟨c, _⟩ n j).val = ((2 * n).testBit j).toNat + (addCarryAt c n j).val`. -/
theorem carryAt_eq_two_mul_bit_add_addCarryAt (c : Fin 2) (n j : ℕ) :
    (carryAt ⟨c.val, by have := c.isLt; omega⟩ n j).val =
      ((2 * n).testBit j).toNat + (addCarryAt c n j).val := by
  induction j with
  | zero =>
    have h0 : (2 * n).testBit 0 = false := by
      rw [Nat.testBit_zero]; simp
    simp [carryAt, addCarryAt, h0]
  | succ j ih =>
    have h2bit : (2 * n).testBit (j + 1) = n.testBit j := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
    rw [carryAt_succ, h2bit]
    unfold carryNext addCarryAt
    dsimp only
    rw [ih]
    have ha := (addCarryAt c n j).isLt
    cases n.testBit j <;> cases (2 * n).testBit j <;> dsimp [Bool.toNat] <;> omega

end CarryTransducer

/-!
## §2. Universal Popcount–Carry Conservation Laws & Extremal Families
-/

section PopcountConservation

/-- Binary popcount (Hamming weight, number of `1`-bits in base `2`) of `n : ℕ`. -/
def popcount (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (Nat.log 2 n + 1), (n.testBit j).toNat

/-- `popcount n` equals the sum of `testBit` over ANY prefix `Finset.range K` with `n < 2 ^ K`. -/
theorem popcount_eq_sum_range {n K : ℕ} (hK : n < 2 ^ K) :
    popcount n = ∑ j ∈ Finset.range K, (n.testBit j).toNat := by
  have hzero : ∀ j : ℕ, 2 ^ j > n → (n.testBit j).toNat = 0 := by
    intro j hj
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hj]; decide
  have hsum_eq : ∀ A B : ℕ, n < 2 ^ A → n < 2 ^ B →
      ∑ j ∈ Finset.range A, (n.testBit j).toNat = ∑ j ∈ Finset.range B, (n.testBit j).toNat := by
    intro A B hA hB
    have hgrow : ∀ M N : ℕ, M ≤ N → n < 2 ^ M →
        ∑ j ∈ Finset.range M, (n.testBit j).toNat = ∑ j ∈ Finset.range N, (n.testBit j).toNat := by
      intro M N hMN hM
      induction N, hMN using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hlt : n < 2 ^ k := lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) hk)
        rw [hzero k hlt, add_zero]
    rcases le_total A B with hAB | hBA
    · exact hgrow A B hAB hA
    · exact (hgrow B A hBA hB).symm
  unfold popcount
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact hsum_eq (Nat.log 2 n + 1) K (Nat.lt_pow_succ_log_self (by decide) n) hK

theorem popcount_zero : popcount 0 = 0 := by simp [popcount]

theorem popcount_one : popcount 1 = 1 := by decide

theorem popcount_two_pow (k : ℕ) : popcount (2 ^ k) = 1 := by
  rw [popcount_eq_sum_range (K := k + 1) (Nat.pow_lt_pow_right (by decide) (by omega))]
  have hterm : ∀ j ∈ Finset.range (k + 1), ((2 ^ k).testBit j).toNat = if j = k then 1 else 0 := by
    intro j _
    rw [Nat.testBit_two_pow]
    by_cases h : k = j
    · subst h; simp
    · have h' : j ≠ k := Ne.symm h
      simp [h, h']
  rw [Finset.sum_congr rfl hterm]
  simp

theorem popcount_two_mul (n : ℕ) : popcount (2 * n) = popcount n := by
  set K := Nat.log 2 n + 2
  have hn : n < 2 ^ (K - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Nat.pow_pos (by decide)
    · exact Nat.lt_pow_succ_log_self (by decide) n
  have h2n : 2 * n < 2 ^ K := by
    have : 2 ^ K = 2 * 2 ^ (K - 1) := pow_succ' 2 (K - 1)
    omega
  rw [popcount_eq_sum_range h2n, popcount_eq_sum_range hn]
  have hK : K = (K - 1) + 1 := by omega
  rw [hK, Finset.sum_range_succ']
  have h0 : (2 * n).testBit 0 = false := by rw [Nat.testBit_zero]; simp
  rw [h0]; simp only [Bool.toNat_false, add_zero]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hbit : (2 * n).testBit (j + 1) = n.testBit j := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
  rw [hbit]

theorem popcount_two_mul_add_one (n : ℕ) : popcount (2 * n + 1) = popcount n + 1 := by
  set K := Nat.log 2 n + 2
  have hn : n < 2 ^ (K - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Nat.pow_pos (by decide)
    · exact Nat.lt_pow_succ_log_self (by decide) n
  have h2n : 2 * n + 1 < 2 ^ K := by
    have : 2 ^ K = 2 * 2 ^ (K - 1) := pow_succ' 2 (K - 1)
    omega
  rw [popcount_eq_sum_range h2n, popcount_eq_sum_range hn]
  have hK : K = (K - 1) + 1 := by omega
  rw [hK, Finset.sum_range_succ']
  have h0 : (2 * n + 1).testBit 0 = true := by rw [Nat.testBit_zero]; simp
  rw [h0]; simp only [Bool.toNat_true]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hbit : (2 * n + 1).testBit (j + 1) = n.testBit j := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_succ']
    have hdiv : (2 * n + 1) / (2 * 2 ^ j) = n / 2 ^ j := by
      rw [← Nat.div_div_eq_div_mul]
      have : (2 * n + 1) / 2 = n := by omega
      rw [this]
    rw [hdiv]
  rw [hbit]

/-- Cumulative 3-state multiplier carries over the first `k` bit positions. -/
def totalCarries (c : Fin 3) (k n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (carryAt c n (j + 1)).val

/-- Total 3-state multiplier carries across all active bit positions of `3 * n + c.val`. -/
def totalCarriesFull (c : Fin 3) (n : ℕ) : ℕ :=
  totalCarries c (Nat.log 2 (3 * n + c.val) + 1) n

/-- Cumulative true binary addition carries (`n + 2 * n + c`) over the first `k` bit positions. -/
def addCarries (c : Fin 2) (k n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (addCarryAt c n (j + 1)).val

/-- Total true binary addition carries (`n + 2 * n + c`) across all active bit positions. -/
def addCarriesFull (c : Fin 2) (n : ℕ) : ℕ :=
  addCarries c (Nat.log 2 (3 * n + c.val) + 1) n

theorem totalCarriesFull_eq_of_lt {c : Fin 3} {n K : ℕ} (hK : 3 * n + c.val < 2 ^ K) :
    totalCarriesFull c n = totalCarries c K n := by
  have hgrow : ∀ M N : ℕ, M ≤ N → 3 * n + c.val < 2 ^ M →
      totalCarries c M n = totalCarries c N n := by
    intro M N hMN hM
    induction N, hMN using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      unfold totalCarries at ih ⊢
      rw [Finset.sum_range_succ, ← ih, carryAt_eq_zero_of_ge hM (by omega : M ≤ k + 1)]
      simp
  unfold totalCarriesFull
  set M := Nat.log 2 (3 * n + c.val) + 1
  have hM : 3 * n + c.val < 2 ^ M := by
    rcases Nat.eq_zero_or_pos (3 * n + c.val) with h0 | hpos
    · rw [h0]; exact Nat.pow_pos (by decide)
    · exact Nat.lt_pow_succ_log_self (by decide) (3 * n + c.val)
  rcases le_total M K with hMK | hKM
  · exact hgrow M K hMK hM
  · exact (hgrow K M hKM hK).symm

theorem addCarriesFull_eq_of_lt {c : Fin 2} {n K : ℕ} (hK : 3 * n + c.val < 2 ^ K) :
    addCarriesFull c n = addCarries c K n := by
  have hzero : ∀ j : ℕ, 3 * n + c.val < 2 ^ j → (addCarryAt c n j).val = 0 := by
    intro j hj
    have hc0 := carryAt_eq_zero_of_lt_two_pow (c := ⟨c.val, by have := c.isLt; omega⟩) hj
    have hdec := carryAt_eq_two_mul_bit_add_addCarryAt c n j
    rw [hc0] at hdec
    dsimp only [Fin.val_zero] at hdec
    omega
  have hgrow : ∀ M N : ℕ, M ≤ N → 3 * n + c.val < 2 ^ M →
      addCarries c M n = addCarries c N n := by
    intro M N hMN hM
    induction N, hMN using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      unfold addCarries at ih ⊢
      rw [Finset.sum_range_succ, ← ih,
          hzero (k + 1) (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  unfold addCarriesFull
  set M := Nat.log 2 (3 * n + c.val) + 1
  have hM : 3 * n + c.val < 2 ^ M := by
    rcases Nat.eq_zero_or_pos (3 * n + c.val) with h0 | hpos
    · rw [h0]; exact Nat.pow_pos (by decide)
    · exact Nat.lt_pow_succ_log_self (by decide) (3 * n + c.val)
  rcases le_total M K with hMK | hKM
  · exact hgrow M K hMK hM
  · exact (hgrow K M hKM hK).symm

/-- **Theorem 2.1 (Universal 3-State Popcount–Carry Conservation Law)**:
for EVERY `n : ℕ` and EVERY `c : Fin 3`,
`popcount (3 * n + c.val) + totalCarriesFull c n = 3 * popcount n + c.val`. -/
theorem popcount_add_totalCarriesFull (c : Fin 3) (n : ℕ) :
    popcount (3 * n + c.val) + totalCarriesFull c n = 3 * popcount n + c.val := by
  set K := Nat.log 2 (3 * n + c.val) + 1
  have h3n_lt : 3 * n + c.val < 2 ^ K := by
    rcases Nat.eq_zero_or_pos (3 * n + c.val) with h0 | hpos
    · rw [h0]; exact Nat.pow_pos (by decide)
    · exact Nat.lt_pow_succ_log_self (by decide) (3 * n + c.val)
  have hn_lt : n < 2 ^ K := by omega
  have hpop3 : popcount (3 * n + c.val) = ∑ j ∈ Finset.range K, (outBitAt c n j).toNat := by
    rw [popcount_eq_sum_range h3n_lt]
    exact Finset.sum_congr rfl (fun j _ => by rw [transducer_bit_eq])
  have hpopn : popcount n = ∑ j ∈ Finset.range K, (n.testBit j).toNat :=
    popcount_eq_sum_range hn_lt
  have htot : totalCarriesFull c n = ∑ j ∈ Finset.range K, (carryAt c n (j + 1)).val := rfl
  have hsum_step :
      2 * (∑ j ∈ Finset.range K, (carryAt c n (j + 1)).val) +
          (∑ j ∈ Finset.range K, (outBitAt c n j).toNat) =
        3 * (∑ j ∈ Finset.range K, (n.testBit j).toNat) +
          (∑ j ∈ Finset.range K, (carryAt c n j).val) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => carryNext_outBit_eq (carryAt c n j) (n.testBit j))
  have hshift :
      (∑ j ∈ Finset.range K, (carryAt c n j).val) + (carryAt c n K).val =
        c.val + ∑ j ∈ Finset.range K, (carryAt c n (j + 1)).val := by
    have h1 := Finset.sum_range_succ (fun j => (carryAt c n j).val) K
    have h2 := Finset.sum_range_succ' (fun j => (carryAt c n j).val) K
    rw [carryAt_zero] at h2
    linarith
  have hcK : (carryAt c n K).val = 0 := by rw [carryAt_eq_zero_of_lt_two_pow h3n_lt]; rfl
  rw [hpop3, hpopn, htot]
  omega

/-- Exact Collatz `3n + 1` popcount–carry conservation:
`popcount (3 * n + 1) + totalCarriesFull 1 n = 3 * popcount n + 1`. -/
theorem collatz_popcount_conservation (n : ℕ) :
    popcount (3 * n + 1) + totalCarriesFull 1 n = 3 * popcount n + 1 :=
  popcount_add_totalCarriesFull 1 n

/-- Exact relation between 3-state multiplier carries and true binary addition carries:
`totalCarriesFull ⟨c, _⟩ n = popcount n + addCarriesFull c n`. -/
theorem totalCarriesFull_eq_popcount_add_addCarriesFull (c : Fin 2) (n : ℕ) :
    totalCarriesFull ⟨c.val, by have := c.isLt; omega⟩ n = popcount n + addCarriesFull c n := by
  set K := Nat.log 2 (3 * n + c.val) + 1
  have h3n_lt : 3 * n + c.val < 2 ^ K := by
    rcases Nat.eq_zero_or_pos (3 * n + c.val) with h0 | hpos
    · rw [h0]; exact Nat.pow_pos (by decide)
    · exact Nat.lt_pow_succ_log_self (by decide) (3 * n + c.val)
  have htot : totalCarriesFull ⟨c.val, by have := c.isLt; omega⟩ n =
      ∑ j ∈ Finset.range K, (carryAt ⟨c.val, by have := c.isLt; omega⟩ n (j + 1)).val := rfl
  have hadd : addCarriesFull c n = ∑ j ∈ Finset.range K, (addCarryAt c n (j + 1)).val := rfl
  have hpop : popcount n = ∑ j ∈ Finset.range K, (n.testBit j).toNat :=
    popcount_eq_sum_range (by omega : n < 2 ^ K)
  rw [htot, hadd, hpop, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [carryAt_eq_two_mul_bit_add_addCarryAt c n (j + 1)]
  have h2bit : (2 * n).testBit (j + 1) = n.testBit j := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
  rw [h2bit]

/-- **Theorem 2.2 (Universal True Addition-Carry Conservation Law for `n + 2n + c`)**:
for EVERY `n : ℕ` and `c : Fin 2`,
`popcount (3 * n + c.val) + addCarriesFull c n = 2 * popcount n + c.val`. -/
theorem popcount_add_addCarriesFull (c : Fin 2) (n : ℕ) :
    popcount (3 * n + c.val) + addCarriesFull c n = 2 * popcount n + c.val := by
  have h1 := popcount_add_totalCarriesFull ⟨c.val, by have := c.isLt; omega⟩ n
  have h2 := totalCarriesFull_eq_popcount_add_addCarriesFull c n
  dsimp only at h1
  omega

/-- Mersenne numbers `2^k - 1` have exact `popcount = k`. -/
theorem popcount_mersenne (k : ℕ) : popcount (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [popcount_zero]
  | succ k ih =>
    have hge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hstep : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      omega
    rw [hstep, popcount_two_mul_add_one, ih]

/-- **Extremal Family 1 (Mersenne `2^k - 1`)**:
for every `k ≥ 1`, `3 * (2^k - 1) + 1` preserves `popcount = k`, with exact carry counts
`totalCarriesFull 1 (2^k - 1) = 2 * k + 1` and `addCarriesFull 1 (2^k - 1) = k + 1`. -/
theorem mersenne_popcount_and_carries {k : ℕ} (hk : 1 ≤ k) :
    popcount (2 ^ k - 1) = k ∧
    popcount (3 * (2 ^ k - 1) + 1) = k ∧
    totalCarriesFull 1 (2 ^ k - 1) = 2 * k + 1 ∧
    addCarriesFull 1 (2 ^ k - 1) = k + 1 := by
  have hge : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h3m_pop : popcount (3 * (2 ^ k - 1) + 1) = k := by
    have hdiv : 3 * (2 ^ k - 1) + 1 = 2 * (2 ^ k + (2 ^ (k - 1) - 1)) := by
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        calc 2 ^ k = 2 ^ ((k - 1) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (k - 1) := pow_succ' 2 (k - 1)
      have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by decide)
      omega
    rw [hdiv, popcount_two_mul]
    have hsum_pop : ∀ m : ℕ, popcount (2 ^ (m + 1) + (2 ^ m - 1)) = m + 1 := by
      intro m
      induction m with
      | zero => decide
      | succ m ihm =>
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        have hstep : 2 ^ (m + 1 + 1) + (2 ^ (m + 1) - 1) =
            2 * (2 ^ (m + 1) + (2 ^ m - 1)) + 1 := by
          have ha : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
          have hb : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
          omega
        rw [hstep, popcount_two_mul_add_one, ihm]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact hsum_pop m
  have hpop := popcount_mersenne k
  have hcons1 := collatz_popcount_conservation (2 ^ k - 1)
  have hcons2 := popcount_add_addCarriesFull 1 (2 ^ k - 1)
  simp only [Fin.val_one] at hcons2
  exact ⟨hpop, h3m_pop, by omega, by omega⟩

/-- Alternating-bit integer `altNum r = (4^r - 1) / 3 = ∑_{j < r} 4^j` (`1, 5, 21, 85, ...`). -/
def altNum : ℕ → ℕ
  | 0 => 0
  | r + 1 => 4 * altNum r + 1

theorem three_mul_altNum_add_one (r : ℕ) : 3 * altNum r + 1 = 4 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold altNum
    rw [pow_succ']
    omega

theorem altNum_eq_div_three (r : ℕ) : altNum r = (4 ^ r - 1) / 3 := by
  have h := three_mul_altNum_add_one r
  omega

/-- **Extremal Family 2 (Maximum Popcount Collapse `altNum r = (4^r - 1) / 3`)**:
for every `r ≥ 1`, `popcount (altNum r) = r` collapses all the way down to `popcount (3 * altNum r + 1) = 1`,
with exact carry counts `totalCarriesFull 1 (altNum r) = 3 * r` and `addCarriesFull 1 (altNum r) = 2 * r`. -/
theorem altNum_popcount_collapse (r : ℕ) :
    popcount (altNum r) = r ∧
    popcount (3 * altNum r + 1) = 1 ∧
    totalCarriesFull 1 (altNum r) = 3 * r ∧
    addCarriesFull 1 (altNum r) = 2 * r := by
  have hpop : popcount (altNum r) = r := by
    induction r with
    | zero => exact popcount_zero
    | succ r ih =>
      unfold altNum
      rw [show 4 * altNum r + 1 = 2 * (2 * altNum r) + 1 by ring,
          popcount_two_mul_add_one, popcount_two_mul, ih]
  have h3pop : popcount (3 * altNum r + 1) = 1 := by
    rw [three_mul_altNum_add_one, show 4 ^ r = 2 ^ (2 * r) by rw [pow_mul]; norm_num,
        popcount_two_pow]
  have hcons1 := collatz_popcount_conservation (altNum r)
  have hcons2 := popcount_add_addCarriesFull 1 (altNum r)
  simp only [Fin.val_one] at hcons2
  exact ⟨hpop, h3pop, by omega, by omega⟩

end PopcountConservation


/-!
## §3. Exact Doubly-Stochastic Carry Markov Chain (`{1, 1/2, -1/2}` Spectrum) & Exact Average Carries
-/

section CarryMarkovChain

/-- Exact `3 × 3` doubly-stochastic transition matrix of the binary carry transducer for `3n + c`:
`[[1/2, 1/2, 0], [1/2, 0, 1/2], [0, 1/2, 1/2]]`. -/
noncomputable def carryMarkov : Matrix (Fin 3) (Fin 3) ℝ :=
  fun c s =>
    ((if carryNext c false = s then (1 : ℝ) else 0) +
     (if carryNext c true = s then (1 : ℝ) else 0)) / 2

/-- Rank-1 spectral projector `P₁` onto eigenvalue `1 / 2` (`v₁ = (1, 0, -1)`). -/
noncomputable def carryProjHalf : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 2, 0, -1 / 2], ![0, 0, 0], ![-1 / 2, 0, 1 / 2]]

/-- Rank-1 spectral projector `P₂` onto eigenvalue `-1 / 2` (`v₂ = (1, -2, 1)`). -/
noncomputable def carryProjNegHalf : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 6, -1 / 3, 1 / 6], ![-1 / 3, 2 / 3, -1 / 3], ![1 / 6, -1 / 3, 1 / 6]]

theorem carryMarkov_explicit :
    carryMarkov = Matrix.of ![![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2]] := by
  ext c s
  fin_cases c <;> fin_cases s <;> simp [carryMarkov, carryNext]

theorem carryMarkov_row_sum (c : Fin 3) : ∑ s : Fin 3, carryMarkov c s = 1 := by
  rw [carryMarkov_explicit, Fin.sum_univ_three]
  fin_cases c <;> norm_num

theorem carryMarkov_col_sum (s : Fin 3) : ∑ c : Fin 3, carryMarkov c s = 1 := by
  rw [carryMarkov_explicit, Fin.sum_univ_three]
  fin_cases s <;> norm_num

theorem carryMarkov_symmetric : carryMarkov.transpose = carryMarkov := by
  ext c s
  rw [carryMarkov_explicit]
  fin_cases c <;> fin_cases s <;> norm_num

/-- **Theorem 3.1 (Exact Spectral Decomposition of `carryMarkov ^ k`)**:
`carryMarkov` has exact eigenvalues `{1, 1/2, -1/2}`, and for ALL `k : ℕ`, `c, s : Fin 3`,
`(carryMarkov ^ k) c s = 1 / 3 + (1 / 2) ^ k * P₁ c s + (-1 / 2) ^ k * P₂ c s`. -/
theorem carryMarkov_pow_apply (k : ℕ) (c s : Fin 3) :
    (carryMarkov ^ k) c s =
      1 / 3 + (1 / 2 : ℝ) ^ k * carryProjHalf c s + (-1 / 2 : ℝ) ^ k * carryProjNegHalf c s := by
  induction k generalizing c s with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    fin_cases c <;> fin_cases s <;>
      simp [carryProjHalf, carryProjNegHalf] <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, ih c 0, ih c 1, ih c 2, carryMarkov_explicit]
    fin_cases c <;> fin_cases s <;>
      simp [carryProjHalf, carryProjNegHalf] <;> ring

/-- **Theorem 3.2 (Exact `2^{-k}` Geometric Mixing to the Unique Uniform Stationary Distribution)**:
for ALL `k : ℕ` and ALL `c, s : Fin 3`,
`|(carryMarkov ^ k) c s - 1 / 3| ≤ (2 / 3) * (1 / 2) ^ k`. -/
theorem carryMarkov_pow_sub_third_le (k : ℕ) (c s : Fin 3) :
    |(carryMarkov ^ k) c s - 1 / 3| ≤ (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ k := by
  rw [carryMarkov_pow_apply]
  have hdiff :
      (1 / 3 + (1 / 2 : ℝ) ^ k * carryProjHalf c s + (-1 / 2 : ℝ) ^ k * carryProjNegHalf c s) - 1 / 3 =
        (1 / 2 : ℝ) ^ k * carryProjHalf c s + (-1 / 2 : ℝ) ^ k * carryProjNegHalf c s := by ring
  rw [hdiff]
  have htri := abs_add_le ((1 / 2 : ℝ) ^ k * carryProjHalf c s) ((-1 / 2 : ℝ) ^ k * carryProjNegHalf c s)
  rw [abs_mul, abs_mul, abs_pow, abs_pow] at htri
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have hm12 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [h12, hm12] at htri
  have hsum_le : |carryProjHalf c s| + |carryProjNegHalf c s| ≤ 2 / 3 := by
    fin_cases c <;> fin_cases s <;> simp [carryProjHalf, carryProjNegHalf] <;> norm_num
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  calc
    |(1 / 2 : ℝ) ^ k * carryProjHalf c s + (-1 / 2 : ℝ) ^ k * carryProjNegHalf c s|
        ≤ (1 / 2 : ℝ) ^ k * |carryProjHalf c s| + (1 / 2 : ℝ) ^ k * |carryProjNegHalf c s| := htri
    _ = (1 / 2 : ℝ) ^ k * (|carryProjHalf c s| + |carryProjNegHalf c s|) := by ring
    _ ≤ (1 / 2 : ℝ) ^ k * (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left hsum_le hpow_nn
    _ = (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ k := mul_comm _ _

/-- **Theorem 3.3 (Exact Finite-Word Pushforward Law of `carryAt` on `Fin (2^k)`)**:
for EVERY `c, s : Fin 3` and EVERY `k : ℕ`, the fraction of `k`-bit integers `n ∈ Fin (2^k)`
whose carry state after `k` bits equals `s` is **identically** `(carryMarkov ^ k) c s`! -/
theorem carryAt_card_eq_carryMarkov_pow (c s : Fin 3) (k : ℕ) :
    ((Finset.univ.filter (fun n : Fin (2 ^ k) => carryAt c n.val k = s)).card : ℝ) /
        ((2 : ℝ) ^ k) =
      (carryMarkov ^ k) c s := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero, pow_zero, div_one]
    have hcard :
        (Finset.univ.filter (fun n : Fin 1 => carryAt c n.val 0 = s)).card =
          if c = s then 1 else 0 := by
      have h0 : ∀ n : Fin 1, carryAt c n.val 0 = c := fun _ => rfl
      simp_rw [h0]
      by_cases hcs : c = s
      · subst hcs; simp
      · simp [hcs]
    rw [hcard]
    by_cases hcs : c = s
    · subst hcs; simp
    · simp [hcs]
  | succ k ih =>
    let e : Fin (2 ^ k) × Bool ≃ Fin (2 ^ (k + 1)) :=
      { toFun := fun p => ⟨p.1.val + p.2.toNat * 2 ^ k, by
          have h1 := p.1.isLt
          have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
          cases p.2 <;> dsimp [Bool.toNat] <;> omega⟩
        invFun := fun n => (⟨n.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩, n.val.testBit k)
        left_inv := fun p => by
          rcases p with ⟨r, b⟩
          ext
          · dsimp only
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
          · dsimp only
            rw [Nat.testBit_eq_decide_div_mod_eq,
                Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
                Nat.div_eq_of_lt r.isLt, zero_add]
            cases b <;> decide
        right_inv := fun n => by
          ext; dsimp only
          have hmod := mod_two_pow_succ_eq n.val k
          rw [Nat.mod_eq_of_lt n.isLt] at hmod
          exact hmod.symm }
    have hcard_sum :
        ((Finset.univ.filter (fun n : Fin (2 ^ (k + 1)) => carryAt c n.val (k + 1) = s)).card : ℝ) =
          ∑ n : Fin (2 ^ (k + 1)), if carryAt c n.val (k + 1) = s then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
    rw [hcard_sum, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ r : Fin (2 ^ k),
        (∑ b : Bool, if carryAt c (e (r, b)).val (k + 1) = s then (1 : ℝ) else 0) =
          2 * carryMarkov (carryAt c r.val k) s := by
      intro r
      rw [Fintype.sum_bool]
      have hcarry_b : ∀ b : Bool, carryAt c (e (r, b)).val (k + 1) = carryNext (carryAt c r.val k) b := by
        intro b
        rw [carryAt_succ]
        have hmod : (e (r, b)).val % 2 ^ k = r.val := by
          change (r.val + b.toNat * 2 ^ k) % 2 ^ k = r.val
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        have hbit : (e (r, b)).val.testBit k = b := by
          change (r.val + b.toNat * 2 ^ k).testBit k = b
          rw [Nat.testBit_eq_decide_div_mod_eq,
              Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
              Nat.div_eq_of_lt r.isLt, zero_add]
          cases b <;> decide
        rw [← carryAt_mod_two_pow c (e (r, b)).val k, hmod, hbit]
      rw [hcarry_b true, hcarry_b false]
      unfold carryMarkov
      ring
    simp_rw [hinner]
    have hgroup :
        (∑ r : Fin (2 ^ k), 2 * carryMarkov (carryAt c r.val k) s) =
          2 * ∑ t : Fin 3,
            ((Finset.univ.filter (fun r : Fin (2 ^ k) => carryAt c r.val k = t)).card : ℝ) *
              carryMarkov t s := by
      rw [← Finset.mul_sum]
      congr 1
      have hpart : ∀ r : Fin (2 ^ k),
          carryMarkov (carryAt c r.val k) s =
            ∑ t : Fin 3, if carryAt c r.val k = t then carryMarkov t s else 0 := by
        intro r; simp
      simp_rw [hpart]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hgroup, pow_succ', mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
        div_eq_mul_inv, Finset.sum_mul, pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← div_eq_mul_inv, mul_div_right_comm, ih t]

/-- Exact expected carry at step `j` over `Fin (2^j)`:
`∑ s : Fin 3, s.val * (carryMarkov ^ j) c s = 1 + (c.val - 1) * (1 / 2)^j`.
In particular, for Collatz `c = 1`, the expected carry is **identically `1`** for ALL `j`! -/
theorem carryMarkov_pow_expected_val (c : Fin 3) (j : ℕ) :
    ∑ s : Fin 3, (s.val : ℝ) * (carryMarkov ^ j) c s =
      1 + ((c.val : ℝ) - 1) * (1 / 2 : ℝ) ^ j := by
  rw [Fin.sum_univ_three, carryMarkov_pow_apply, carryMarkov_pow_apply, carryMarkov_pow_apply]
  fin_cases c <;> simp [carryProjHalf, carryProjNegHalf] <;> ring

/-- Exact finite-word sum of `carryAt c n.val j` over `n ∈ Fin (2^k)` whenever `j ≤ k`. -/
theorem sum_carryAt_fin_two_pow (c : Fin 3) {j k : ℕ} (hjk : j ≤ k) :
    ((∑ n : Fin (2 ^ k), (carryAt c n.val j).val : ℕ) : ℝ) =
      (2 : ℝ) ^ k * (1 + ((c.val : ℝ) - 1) * (1 / 2 : ℝ) ^ j) := by
  have hpow : 2 ^ j * 2 ^ (k - j) = 2 ^ k := by
    rw [← pow_add, Nat.add_sub_cancel' hjk]
  let e : Fin (2 ^ j) × Fin (2 ^ (k - j)) ≃ Fin (2 ^ k) :=
    { toFun := fun p => ⟨p.1.val + p.2.val * 2 ^ j, by
        have h1 := p.1.isLt
        have h2 := p.2.isLt
        have hmul : p.2.val * 2 ^ j + 2 ^ j ≤ 2 ^ (k - j) * 2 ^ j := by
          have : p.2.val + 1 ≤ 2 ^ (k - j) := h2
          nlinarith
        have hpow' : 2 ^ (k - j) * 2 ^ j = 2 ^ k := by rw [mul_comm, hpow]
        omega⟩
      invFun := fun n =>
        (⟨n.val % 2 ^ j, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
         ⟨n.val / 2 ^ j, Nat.div_lt_of_lt_mul (hpow.symm ▸ n.isLt)⟩)
      left_inv := fun p => by
        ext
        · dsimp only
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
        · dsimp only
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
              Nat.div_eq_of_lt p.1.isLt, zero_add]
      right_inv := fun n => by
        ext; dsimp only
        have := Nat.mod_add_div n.val (2 ^ j)
        linarith }
  rw [Nat.cast_sum, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ r : Fin (2 ^ j),
      (∑ q : Fin (2 ^ (k - j)), ((carryAt c (e (r, q)).val j).val : ℝ)) =
        (2 : ℝ) ^ (k - j) * ((carryAt c r.val j).val : ℝ) := by
    intro r
    have hconst : ∀ q : Fin (2 ^ (k - j)), carryAt c (e (r, q)).val j = carryAt c r.val j := by
      intro q
      rw [← carryAt_mod_two_pow c (e (r, q)).val j]
      have hmod : (e (r, q)).val % 2 ^ j = r.val := by
        change (r.val + q.val * 2 ^ j) % 2 ^ j = r.val
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      rw [hmod]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  simp_rw [hinner, ← Finset.mul_sum]
  have hgroup :
      (∑ r : Fin (2 ^ j), ((carryAt c r.val j).val : ℝ)) =
        (2 : ℝ) ^ j * ∑ s : Fin 3, (s.val : ℝ) * (carryMarkov ^ j) c s := by
    have hpart : ∀ r : Fin (2 ^ j),
        ((carryAt c r.val j).val : ℝ) =
          ∑ s : Fin 3, if carryAt c r.val j = s then (s.val : ℝ) else 0 := by
      intro r; simp
    simp_rw [hpart]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← carryAt_card_eq_carryMarkov_pow c s j]
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp [h2j]
  rw [hgroup, carryMarkov_pow_expected_val]
  have hpowR : (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j = (2 : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  calc
    (2 : ℝ) ^ (k - j) * ((2 : ℝ) ^ j * (1 + ((c.val : ℝ) - 1) * (1 / 2 : ℝ) ^ j))
        = ((2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j) * (1 + ((c.val : ℝ) - 1) * (1 / 2 : ℝ) ^ j) := by ring
    _ = (2 : ℝ) ^ k * (1 + ((c.val : ℝ) - 1) * (1 / 2 : ℝ) ^ j) := by rw [hpowR]

/-- **Theorem 3.4 (Exact Closed-Form Average Carries on `Fin (2^k)`)**:
for Collatz `3n + 1` (`c = 1`), the exact sum of cumulative carries over ALL `k`-bit integers is
**identically** `k * 2^k` (average carry per bit `= 1` for EVERY `k ≥ 1`, zero error term!). -/
theorem sum_totalCarries_one_eq (k : ℕ) :
    ∑ n : Fin (2 ^ k), totalCarries 1 k n.val = k * 2 ^ k := by
  have hR : ((∑ n : Fin (2 ^ k), totalCarries 1 k n.val : ℕ) : ℝ) = ((k * 2 ^ k : ℕ) : ℝ) := by
    unfold totalCarries
    rw [Finset.sum_comm, Nat.cast_sum]
    have hterm : ∀ j ∈ Finset.range k,
        ((∑ n : Fin (2 ^ k), (carryAt 1 n.val (j + 1)).val : ℕ) : ℝ) = (2 : ℝ) ^ k := by
      intro j hj
      have hj1 : j + 1 ≤ k := by have := Finset.mem_range.mp hj; omega
      rw [sum_carryAt_fin_two_pow 1 hj1]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; rfl
  exact_mod_cast hR

/-- Exact closed-form carry sum for `3n` (`c = 0`):
`(∑ n : Fin (2^k), totalCarries 0 k n.val) + (2^k - 1) = k * 2^k`. -/
theorem sum_totalCarries_zero_eq (k : ℕ) :
    (∑ n : Fin (2 ^ k), totalCarries 0 k n.val) + (2 ^ k - 1) = k * 2 ^ k := by
  have hge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hR : (((∑ n : Fin (2 ^ k), totalCarries 0 k n.val) + (2 ^ k - 1) : ℕ) : ℝ) =
      ((k * 2 ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hge1]
    unfold totalCarries
    rw [Finset.sum_comm, Nat.cast_sum]
    have hterm : ∀ j ∈ Finset.range k,
        ((∑ n : Fin (2 ^ k), (carryAt 0 n.val (j + 1)).val : ℕ) : ℝ) =
          (2 : ℝ) ^ k - (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (j + 1) := by
      intro j hj
      have hj1 : j + 1 ≤ k := by have := Finset.mem_range.mp hj; omega
      rw [sum_carryAt_fin_two_pow 0 hj1]
      simp; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum]
    have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ, ihr, pow_succ]
        ring
    rw [hgeom k]
    have hmul : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    push_cast
    linarith
  exact_mod_cast hR

end CarryMarkovChain

/-!
## §4. Zeckendorf / Fibonacci Carry-Free Multiplication Theorem & Trailing-Bit Collatz Runs
-/

section ZeckendorfAndTrailingBits

private theorem testBit_div_two_eq (x j : ℕ) : (x / 2).testBit j = x.testBit (j + 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_div_eq_div_mul, pow_succ']

private theorem testBit_two_mul_succ_eq (x j : ℕ) : (2 * x).testBit (j + 1) = x.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

/-- **Theorem 4.1 (Zeckendorf / Fibonacci-Sparse Characterization of Carry-Free `3 * n`)**:
for EVERY `n : ℕ`, the following five properties are equivalent:
1. `addCarriesFull 0 n = 0` (zero binary addition carries in `n + 2 * n`),
2. `totalCarriesFull 0 n = popcount n` (minimum possible 3-state multiplier carries),
3. `popcount (3 * n) = 2 * popcount n` (exact popcount doubling),
4. `∀ j : ℕ, ¬(n.testBit j = true ∧ n.testBit (j + 1) = true)` (no adjacent `1`-bits / Zeckendorf),
5. `n &&& (n / 2) = 0`. -/
theorem addCarriesFull_zero_eq_zero_iff (n : ℕ) :
    (addCarriesFull 0 n = 0 ↔ totalCarriesFull 0 n = popcount n) ∧
    (addCarriesFull 0 n = 0 ↔ popcount (3 * n) = 2 * popcount n) ∧
    (addCarriesFull 0 n = 0 ↔ ∀ j : ℕ, ¬(n.testBit j = true ∧ n.testBit (j + 1) = true)) ∧
    ((∀ j : ℕ, ¬(n.testBit j = true ∧ n.testBit (j + 1) = true)) ↔ n &&& (n / 2) = 0) := by
  have htot := totalCarriesFull_eq_popcount_add_addCarriesFull 0 n
  have hcons := popcount_add_addCarriesFull 0 n
  change totalCarriesFull 0 n = popcount n + addCarriesFull 0 n at htot
  simp only [Fin.val_zero, add_zero] at hcons
  refine ⟨by omega, by omega, ?_, ?_⟩
  · constructor
    · intro h0 j ⟨hb0, hb1⟩
      set K := max (Nat.log 2 (3 * n) + 1) (j + 2)
      have h3n_lt : 3 * n + (0 : Fin 2).val < 2 ^ K := by
        simp only [Fin.val_zero, add_zero]
        have hM : 3 * n < 2 ^ (Nat.log 2 (3 * n) + 1) := by
          rcases Nat.eq_zero_or_pos (3 * n) with hz | hpos
          · rw [hz]; exact Nat.pow_pos (by decide)
          · exact Nat.lt_pow_succ_log_self (by decide) (3 * n)
        exact lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      rw [addCarriesFull_eq_of_lt h3n_lt] at h0
      unfold addCarries at h0
      rw [Finset.sum_eq_zero_iff] at h0
      have hmem : j + 1 ∈ Finset.range K := Finset.mem_range.mpr (lt_of_lt_of_le (by omega) (le_max_right _ _))
      have hzero := h0 (j + 1) hmem
      unfold addCarryAt at hzero
      dsimp only at hzero
      have h2bit : (2 * n).testBit (j + 1) = n.testBit j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
      rw [hb1, h2bit, hb0] at hzero
      simp only [Bool.toNat_true] at hzero
      omega
    · intro hno
      have hall : ∀ j : ℕ, (addCarryAt 0 n j).val = 0 := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          unfold addCarryAt
          dsimp only
          rw [ih]
          rcases j with _ | j
          · have h20 : (2 * n).testBit 0 = false := by rw [Nat.testBit_zero]; simp
            rw [h20]; cases n.testBit 0 <;> decide
          · have h2bit : (2 * n).testBit (j + 1) = n.testBit j := by
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                  pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
            rw [h2bit]
            cases hb1 : n.testBit (j + 1)
            · cases n.testBit j <;> decide
            · cases hb0 : n.testBit j
              · decide
              · exact absurd ⟨hb0, hb1⟩ (hno j)
      unfold addCarriesFull addCarries
      exact Finset.sum_eq_zero (fun j _ => hall (j + 1))
  · constructor
    · intro hno
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.zero_testBit]
      have hdiv : (n / 2).testBit j = n.testBit (j + 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            Nat.div_div_eq_div_mul, pow_succ']
      rw [hdiv]
      cases h0 : n.testBit j
      · simp
      · cases h1 : n.testBit (j + 1)
        · simp
        · exact absurd ⟨h0, h1⟩ (hno j)
    · intro hand j ⟨h0, h1⟩
      have h := congrArg (fun m => m.testBit j) hand
      rw [Nat.testBit_and, Nat.zero_testBit] at h
      have hdiv : (n / 2).testBit j = n.testBit (j + 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            Nat.div_div_eq_div_mul, pow_succ']
      rw [hdiv, h0, h1] at h
      simp at h

/-- **Theorem 4.2 (Exact Fibonacci Count of Carry-Free `k`-Bit Integers)**:
the exact number of `n ∈ Fin (2^k)` whose `3 * n` multiplication is carry-free (`addCarriesFull 0 n = 0`)
is **`Nat.fib (k + 2)`** for ALL `k : ℕ`! -/
theorem card_carryFree_mul3_eq_fib (k : ℕ) :
    (Finset.univ.filter (fun n : Fin (2 ^ k) => addCarriesFull 0 n.val = 0)).card =
      Nat.fib (k + 2) := by
  have heq_pred : ∀ m : ℕ,
      (Finset.univ.filter (fun n : Fin (2 ^ m) => addCarriesFull 0 n.val = 0)) =
        (Finset.univ.filter (fun n : Fin (2 ^ m) => n.val &&& (n.val / 2) = 0)) := by
    intro m
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hiff := addCarriesFull_zero_eq_zero_iff n.val
    exact hiff.2.2.1.trans hiff.2.2.2
  rw [heq_pred k]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      let S : Finset (Fin (2 ^ (m + 2))) :=
        Finset.univ.filter (fun n : Fin (2 ^ (m + 2)) => n.val &&& (n.val / 2) = 0)
      let S0 : Finset (Fin (2 ^ (m + 2))) := S.filter (fun n => n.val % 2 = 0)
      let S1 : Finset (Fin (2 ^ (m + 2))) := S.filter (fun n => n.val % 2 = 1)
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro n h0 h1
        have a := (Finset.mem_filter.mp h0).2
        have b := (Finset.mem_filter.mp h1).2
        omega
      have hunion : S = S0 ∪ S1 := by
        ext n
        simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hn
          have h2 : n.val % 2 = 0 ∨ n.val % 2 = 1 := by omega
          rcases h2 with h0 | h1
          · exact Or.inl ⟨hn, h0⟩
          · exact Or.inr ⟨hn, h1⟩
        · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
      have hno_iff : ∀ x : ℕ, (x &&& (x / 2) = 0) ↔
          ∀ j : ℕ, ¬(x.testBit j = true ∧ x.testBit (j + 1) = true) :=
        fun x => (addCarriesFull_zero_eq_zero_iff x).2.2.2.symm
      -- Bijection `S0` ↔ carry-free `Fin (2^(m + 1))` via `a ↦ 2 * a`.
      have hcard0 : S0.card = Nat.fib (m + 3) := by
        let A := Finset.univ.filter (fun a : Fin (2 ^ (m + 1)) => a.val &&& (a.val / 2) = 0)
        have hS0_img : S0 = A.image (fun a : Fin (2 ^ (m + 1)) =>
            ⟨2 * a.val, by
              have hlt := a.isLt
              have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
              omega⟩) := by
          ext n
          simp only [S0, S, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨hand, hev⟩
            refine ⟨⟨n.val / 2, by
              have hlt := n.isLt
              have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
              omega⟩, ?_, ?_⟩
            · rw [hno_iff] at hand ⊢
              intro j ⟨h0, h1⟩
              rw [testBit_div_two_eq] at h0 h1
              exact hand (j + 1) ⟨h0, h1⟩
            · ext; dsimp; omega
          · rintro ⟨a, ha, rfl⟩
            refine ⟨?_, by dsimp; omega⟩
            rw [hno_iff] at ha ⊢
            intro j ⟨h0, h1⟩
            rcases j with _ | j
            · have hz : (2 * a.val).testBit 0 = false := by rw [Nat.testBit_zero]; simp
              rw [hz] at h0; simp at h0
            · rw [testBit_two_mul_succ_eq] at h0 h1
              exact ha j ⟨h0, h1⟩
        rw [hS0_img, Finset.card_image_of_injective _ (fun a b h => by
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))]
        exact ih (m + 1) (by omega)
      -- Bijection `S1` ↔ carry-free `Fin (2^m)` via `a ↦ 4 * a + 1`.
      have hcard1 : S1.card = Nat.fib (m + 2) := by
        let B := Finset.univ.filter (fun a : Fin (2 ^ m) => a.val &&& (a.val / 2) = 0)
        have hS1_img : S1 = B.image (fun a : Fin (2 ^ m) =>
            ⟨4 * a.val + 1, by
              have := a.isLt
              have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_succ', pow_succ']; ring
              omega⟩) := by
          ext n
          simp only [S1, S, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨hand, hodd⟩
            have hbit0 : n.val.testBit 0 = true := by rw [Nat.testBit_zero]; simp [hodd]
            have hbit1 : n.val.testBit 1 = false := by
              cases h1 : n.val.testBit 1
              · rfl
              · exact absurd ⟨hbit0, h1⟩ ((hno_iff n.val).mp hand 0)
            have hmod4 : n.val % 4 = 1 := by
              rw [Nat.testBit_eq_decide_div_mod_eq] at hbit1
              simp only [pow_one, decide_eq_false_iff_not] at hbit1
              omega
            refine ⟨⟨n.val / 4, by
              have := n.isLt
              have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_succ', pow_succ']; ring
              omega⟩, ?_, ?_⟩
            · rw [hno_iff] at hand ⊢
              intro j ⟨h0, h1⟩
              have hd : ∀ t : ℕ, (n.val / 4).testBit t = n.val.testBit (t + 2) := by
                intro t
                rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                    Nat.div_div_eq_div_mul]
                have h4 : 2 ^ (t + 2) = 4 * 2 ^ t := by rw [pow_succ', pow_succ']; ring
                rw [h4]
              rw [hd j] at h0; rw [hd (j + 1)] at h1
              exact hand (j + 2) ⟨h0, h1⟩
            · ext; dsimp; omega
          · rintro ⟨a, ha, rfl⟩
            refine ⟨?_, by dsimp; omega⟩
            rw [hno_iff] at ha ⊢
            intro j ⟨h0, h1⟩
            have hbit4 : ∀ t : ℕ, (4 * a.val + 1).testBit (t + 2) = a.val.testBit t := by
              intro t
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have hdiv : (4 * a.val + 1) / 2 ^ (t + 2) = a.val / 2 ^ t := by
                rw [show 2 ^ (t + 2) = 4 * 2 ^ t by rw [pow_succ', pow_succ']; ring,
                    ← Nat.div_div_eq_div_mul]
                have : (4 * a.val + 1) / 4 = a.val := by omega
                rw [this]
              rw [hdiv]
            have hbit1 : (4 * a.val + 1).testBit 1 = false := by
              rw [Nat.testBit_eq_decide_div_mod_eq, pow_one]
              have : (4 * a.val + 1) / 2 % 2 = 0 := by omega
              simp [this]
            rcases j with _ | j
            · rw [hbit1] at h1; simp at h1
            · rcases j with _ | j
              · rw [hbit1] at h0; simp at h0
              · rw [hbit4 j] at h0; rw [hbit4 (j + 1)] at h1
                exact ha j ⟨h0, h1⟩
        rw [hS1_img, Finset.card_image_of_injective _ (fun a b h => by
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))]
        exact ih m (by omega)
      change S.card = Nat.fib (m + 2 + 2)
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard0, hcard1]
      have hfib_step : Nat.fib (m + 2 + 2) = Nat.fib (m + 2) + Nat.fib (m + 3) :=
        Nat.fib_add_two (n := m + 2)
      omega

/-- Exponential decay of the carry-free density:
`card_carryFree / 2^k = Fib(k + 2) / 2^k ≤ 2 * (5 / 6)^k → 0`. -/
theorem carryFree_mul3_density_le (k : ℕ) :
    ((Finset.univ.filter (fun n : Fin (2 ^ k) => addCarriesFull 0 n.val = 0)).card : ℝ) /
        (2 : ℝ) ^ k ≤
      2 * (5 / 6 : ℝ) ^ k := by
  rw [card_carryFree_mul3_eq_fib]
  have hfib : ∀ m : ℕ, (Nat.fib (m + 2) : ℝ) ≤ 2 * (5 / 3 : ℝ) ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 => norm_num [Nat.fib]
      | 1 => norm_num [Nat.fib]
      | r + 2 =>
        have h1 := ih r (by omega)
        have h2 := ih (r + 1) (by omega)
        rw [show r + 2 + 2 = (r + 2) + 2 by omega, Nat.fib_add_two, Nat.cast_add]
        have hstep : 2 * (5 / 3 : ℝ) ^ r + 2 * (5 / 3 : ℝ) ^ (r + 1) ≤
            2 * (5 / 3 : ℝ) ^ (r + 2) := by
          have hpos : (0 : ℝ) ≤ (5 / 3 : ℝ) ^ r := by positivity
          have hsq : (5 / 3 : ℝ) ^ (r + 2) = (25 / 9 : ℝ) * (5 / 3 : ℝ) ^ r := by
            rw [pow_succ, pow_succ]; ring
          have h1p : (5 / 3 : ℝ) ^ (r + 1) = (5 / 3 : ℝ) * (5 / 3 : ℝ) ^ r := by
            rw [pow_succ]; ring
          rw [hsq, h1p]; nlinarith
        linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_le_iff₀ h2pos]
  calc
    (Nat.fib (k + 2) : ℝ) ≤ 2 * (5 / 3 : ℝ) ^ k := hfib k
    _ = 2 * (5 / 6 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num

/-- **Exact Trailing-`1`s Run Theorem**:
if `n % 2^k = 2^k - 1` (`k` trailing `1`-bits), then `compOddCount k n = k` and
`compIter k n = 3^k * (n / 2^k + 1) - 1`. -/
theorem compIter_mersenne_tail (k n : ℕ) (h : n % 2 ^ k = 2 ^ k - 1) :
    compOddCount k n = k ∧ compIter k n = 3 ^ k * (n / 2 ^ k + 1) - 1 := by
  induction k generalizing n with
  | zero =>
    simp [compOddCount, compIter_zero]
  | succ k ih =>
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    set q := n / 2 ^ (k + 1)
    have hn_eq : n = 2 * (2 ^ k * q) + (2 * 2 ^ k - 1) := by
      have hdm := Nat.div_add_mod n (2 ^ (k + 1))
      have hq_def : q = n / (2 * 2 ^ k) := by dsimp only [q]; rw [h2k1]
      rw [h2k1] at hdm h
      have hmul : 2 * 2 ^ k * q = 2 * (2 ^ k * q) := by ring
      rw [← hq_def, h, hmul] at hdm
      omega
    have hn_odd : n % 2 = 1 := by omega
    have hstep_eq : compStep n = 3 * 2 ^ k * (q + 1) - 1 := by
      unfold compStep
      simp only [show ¬ n % 2 = 0 by omega, ↓reduceIte]
      have h3n1 : 3 * n + 1 = 2 * (3 * 2 ^ k * (q + 1) - 1) := by
        have h1 : 3 * n + 1 = 6 * (2 ^ k * q) + 6 * 2 ^ k - 2 := by omega
        have h2 : 3 * 2 ^ k * (q + 1) = 3 * (2 ^ k * q) + 3 * 2 ^ k := by ring
        rw [h1, h2]; omega
      omega
    have hstep_rew : compStep n = (2 ^ k - 1) + 2 ^ k * (3 * (q + 1) - 1) := by
      rw [hstep_eq]
      have hsub : 2 ^ k * (3 * (q + 1) - 1) + 2 ^ k = 3 * 2 ^ k * (q + 1) := by
        rw [Nat.mul_sub, mul_one]
        have hle : 2 ^ k ≤ 2 ^ k * (3 * (q + 1)) := by nlinarith
        have hmul : 2 ^ k * (3 * (q + 1)) = 3 * 2 ^ k * (q + 1) := by ring
        omega
      omega
    have hstep_mod : compStep n % 2 ^ k = 2 ^ k - 1 := by
      rw [hstep_rew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hstep_div : compStep n / 2 ^ k = 3 * (q + 1) - 1 := by
      rw [hstep_rew, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
          Nat.div_eq_of_lt (by omega), zero_add]
    have hih := ih (compStep n) hstep_mod
    rw [hstep_div] at hih
    constructor
    · unfold compOddCount
      simp only [show ¬ n % 2 = 0 by omega, ↓reduceIte]
      rw [hih.1]; omega
    · rw [compIter_succ, hih.2]
      have h3q1 : 1 ≤ 3 * (q + 1) := Nat.succ_le_of_lt (Nat.mul_pos (by decide) (Nat.succ_pos q))
      have hq1 : 3 * (q + 1) - 1 + 1 = 3 * (q + 1) := Nat.sub_add_cancel h3q1
      congr 1
      rw [hq1, pow_succ']; ring

/-- **Exact Trailing-`0`s Run Theorem**:
if `n % 2^k = 0` (`k` trailing `0`-bits), then `compOddCount k n = 0` and `compIter k n = n / 2^k`. -/
theorem compIter_pow2_tail (k n : ℕ) (h : n % 2 ^ k = 0) :
    compOddCount k n = 0 ∧ compIter k n = n / 2 ^ k := by
  induction k generalizing n with
  | zero => simp [compOddCount, compIter_zero]
  | succ k ih =>
    have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hdvd : 2 * 2 ^ k ∣ n := Nat.dvd_of_mod_eq_zero (h2k1 ▸ h)
    rcases hdvd with ⟨q, rfl⟩
    have hn2 : 2 * 2 ^ k * q = 2 * (2 ^ k * q) := by ring
    have hn_even : (2 * 2 ^ k * q) % 2 = 0 := by rw [hn2]; omega
    have hdiv2 : 2 * 2 ^ k * q / 2 = 2 ^ k * q := by
      rw [hn2, Nat.mul_div_right _ (by decide)]
    have hstep : compStep (2 * 2 ^ k * q) = 2 ^ k * q := by
      unfold compStep; simp [hn_even, hdiv2]
    have hmod : (2 ^ k * q) % 2 ^ k = 0 := Nat.mul_mod_right _ _
    have hih := ih (2 ^ k * q) hmod
    constructor
    · unfold compOddCount
      simp only [hn_even, ↓reduceIte, zero_add]
      rw [hstep]; exact hih.1
    · rw [compIter_succ, hstep, hih.2, Nat.mul_div_right _ (Nat.pow_pos (by decide : 0 < 2)),
          h2k1, Nat.mul_div_right _ (by positivity)]

end ZeckendorfAndTrailingBits

/-!
## §5. Exact Carry-Suppression Bridge to `𝔽₂[X]` (`PolynomialCollatz`)
-/

section CarrySuppressionF2Bridge

/-- Canonical bijection `ℕ ↪ 𝔽₂[X]` sending `n = ∑ b_j 2^j` to `∑ b_j X^j ∈ (ZMod 2)[X]`. -/
noncomputable def natToF2Poly (n : ℕ) : Polynomial (ZMod 2) :=
  ∑ j ∈ Finset.range (Nat.log 2 n + 1), if n.testBit j then Polynomial.X ^ j else 0

theorem natToF2Poly_coeff (n j : ℕ) :
    (natToF2Poly n).coeff j = if n.testBit j then 1 else 0 := by
  unfold natToF2Poly
  change (Polynomial.lcoeff (ZMod 2) j)
    (∑ i ∈ Finset.range (Nat.log 2 n + 1), if n.testBit i then Polynomial.X ^ i else 0) = _
  rw [map_sum]
  dsimp only [Polynomial.lcoeff_apply]
  have hterm : ∀ i ∈ Finset.range (Nat.log 2 n + 1),
      (if n.testBit i then (Polynomial.X : Polynomial (ZMod 2)) ^ i else 0).coeff j =
        if i = j then (if n.testBit j then (1 : ZMod 2) else 0) else 0 := by
    intro i _
    by_cases h : i = j
    · subst h
      cases n.testBit i <;> simp [Polynomial.coeff_X_pow]
    · cases n.testBit i <;> simp [Polynomial.coeff_X_pow, h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hj : j ∈ Finset.range (Nat.log 2 n + 1)
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    have hlt : n < 2 ^ j := by
      have hj_ge : Nat.log 2 n + 1 ≤ j := by
        have := Finset.mem_range.not.mp hj; omega
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact Nat.pow_pos (by decide)
      · exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) n)
          (Nat.pow_le_pow_right (by decide) hj_ge)
    have hbit : n.testBit j = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; decide
    simp [hbit]

theorem natToF2Poly_injective : Function.Injective natToF2Poly := by
  intro a b hab
  apply Nat.eq_of_testBit_eq
  intro j
  have hc := congrArg (fun f => f.coeff j) hab
  rw [natToF2Poly_coeff, natToF2Poly_coeff] at hc
  cases ha : a.testBit j <;> cases hb : b.testBit j <;> simp [ha, hb] at hc ⊢

theorem natToF2Poly_zero : natToF2Poly 0 = 0 := by
  ext j; rw [natToF2Poly_coeff]; simp

theorem natToF2Poly_one : natToF2Poly 1 = 1 := by
  ext j
  rw [natToF2Poly_coeff, Polynomial.coeff_one]
  rcases j with _ | j
  · simp
  · have h : (1 : ℕ).testBit (j + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : 1 < 2 ^ (j + 1) := Nat.one_lt_pow (by omega) (by decide)
      rw [Nat.div_eq_of_lt this]; decide
    simp [h]

theorem natToF2Poly_eq_zero_iff (n : ℕ) : natToF2Poly n = 0 ↔ n = 0 := by
  constructor
  · intro h; exact natToF2Poly_injective (h.trans natToF2Poly_zero.symm)
  · rintro rfl; exact natToF2Poly_zero

theorem natToF2Poly_xor (a b : ℕ) :
    natToF2Poly (a ^^^ b) = natToF2Poly a + natToF2Poly b := by
  ext j
  rw [Polynomial.coeff_add, natToF2Poly_coeff, natToF2Poly_coeff, natToF2Poly_coeff,
      Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> decide

theorem natToF2Poly_two_mul (n : ℕ) :
    natToF2Poly (2 * n) = Polynomial.X * natToF2Poly n := by
  ext j
  rcases j with _ | j
  · rw [natToF2Poly_coeff, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
    have h0 : (2 * n).testBit 0 = false := by rw [Nat.testBit_zero]; simp
    simp [h0]
  · rw [natToF2Poly_coeff, Polynomial.coeff_X_mul, natToF2Poly_coeff]
    have hbit : (2 * n).testBit (j + 1) = n.testBit j := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
    rw [hbit]

theorem natToF2Poly_div_two (n : ℕ) :
    natToF2Poly (n / 2) = (natToF2Poly n).divX := by
  ext j
  rw [natToF2Poly_coeff, Polynomial.coeff_divX, natToF2Poly_coeff]
  have hdiv : (n / 2).testBit j = n.testBit (j + 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_div_eq_div_mul, pow_succ']
  rw [hdiv]

theorem natToF2Poly_natDegree {n : ℕ} (hn : 1 ≤ n) :
    (natToF2Poly n).natDegree = Nat.log 2 n := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [natToF2Poly_coeff]
    have hlt : n < 2 ^ j :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) n)
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hbit : n.testBit j = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; decide
    simp [hbit]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [natToF2Poly_coeff]
    have htop : n.testBit (Nat.log 2 n) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
      have h2' : 2 ^ (Nat.log 2 n + 1) = 2 * 2 ^ Nat.log 2 n := pow_succ' 2 _
      have hdiv : n / 2 ^ Nat.log 2 n = 1 := by
        have hpos : 0 < 2 ^ Nat.log 2 n := Nat.pow_pos (by decide)
        apply le_antisymm
        · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
        · exact Nat.le_div_iff_mul_le hpos |>.mpr (by omega)
      simp [hdiv]
    simp [htop]

/-- Elementary binary addition identity: `(a ^^^ b) + 2 * (a &&& b) = a + b`. -/
private theorem xor_add_two_and (a b : ℕ) : (a ^^^ b) + 2 * (a &&& b) = a + b := by
  suffices h : ∀ s a b : ℕ, a + b = s → (a ^^^ b) + 2 * (a &&& b) = a + b from h (a + b) a b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hab
    by_cases h0 : a = 0 ∧ b = 0
    · simp [h0.1, h0.2]
    · have hlt : a / 2 + b / 2 < s := by omega
      have hih := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
      have hxor_div : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro j
        have hdiv : ∀ x : ℕ, (x / 2).testBit j = x.testBit (j + 1) := fun x => by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_div_eq_div_mul, pow_succ']
        rw [hdiv, Nat.testBit_xor, Nat.testBit_xor, hdiv, hdiv]
      have hand_div : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro j
        have hdiv : ∀ x : ℕ, (x / 2).testBit j = x.testBit (j + 1) := fun x => by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_div_eq_div_mul, pow_succ']
        rw [hdiv, Nat.testBit_and, Nat.testBit_and, hdiv, hdiv]
      have hxor_mod : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
        have h0 := Nat.testBit_xor a b 0
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, Nat.div_one, Nat.div_one] at h0
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        have hc2 : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := by omega
        rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> rcases hc2 with hc | hc <;>
          rw [ha, hb, hc] at h0 ⊢ <;> first | rfl | exact absurd h0 (by decide)
      have hand_mod : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
        have h0 := Nat.testBit_and a b 0
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, Nat.div_one, Nat.div_one] at h0
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        have hc2 : (a &&& b) % 2 = 0 ∨ (a &&& b) % 2 = 1 := by omega
        rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> rcases hc2 with hc | hc <;>
          rw [ha, hb, hc] at h0 ⊢ <;> first | rfl | exact absurd h0 (by decide)
      have hbits : (a % 2 ^^^ b % 2) + 2 * (a % 2 &&& b % 2) = a % 2 + b % 2 := by
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> simp [ha, hb]
      omega

/-- **Carry-Free `3 * n` Equals Bitwise XOR `n ^^^ (2 * n)`**:
`n ^^^ (2 * n) = 3 * n ↔ addCarriesFull 0 n = 0` (exact bridge between §4 Zeckendorf integers
and §5 carry-free `𝔽₂[X]` multiplication!). -/
theorem xor_two_mul_eq_three_mul_iff (n : ℕ) :
    n ^^^ (2 * n) = 3 * n ↔ addCarriesFull 0 n = 0 := by
  have hiff := addCarriesFull_zero_eq_zero_iff n
  rw [hiff.2.2.1, hiff.2.2.2]
  constructor
  · intro hxor
    have hadd := xor_add_two_and n (2 * n)
    have hand2 : n &&& (2 * n) = 0 := by omega
    apply Nat.eq_of_testBit_eq
    intro j
    have h := congrArg (fun m => m.testBit (j + 1)) hand2
    rw [Nat.testBit_and, Nat.zero_testBit] at h
    have h2bit : (2 * n).testBit (j + 1) = n.testBit j := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
    have hdiv : (n / 2).testBit j = n.testBit (j + 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_div_eq_div_mul, pow_succ']
    rw [Nat.testBit_and, Nat.zero_testBit, hdiv]
    rw [h2bit, Bool.and_comm] at h
    exact h
  · intro hand
    have hand2 : n &&& (2 * n) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.zero_testBit]
      rcases j with _ | j
      · have h0 : (2 * n).testBit 0 = false := by rw [Nat.testBit_zero]; simp
        simp [h0]
      · have h2bit : (2 * n).testBit (j + 1) = n.testBit j := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
        have h := congrArg (fun m => m.testBit j) hand
        rw [Nat.testBit_and, Nat.zero_testBit] at h
        have hdiv : (n / 2).testBit j = n.testBit (j + 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_div_eq_div_mul, pow_succ']
        rw [hdiv] at h
        rw [h2bit, Bool.and_comm]
        exact h
    have hadd := xor_add_two_and n (2 * n)
    omega

/-- **Carry-Suppressed Collatz Map on `ℕ`**:
divides by `2` when even, and applies carry-free `3n + 1` (`n ^^^ (2 * n) ^^^ 1`, identical to
`n + 2 * n + 1` with all binary addition carries suppressed) when odd! -/
def carryFreeCollatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else n ^^^ (2 * n) ^^^ 1

/-- `k`-th iterate of `carryFreeCollatzStep` on `ℕ`. -/
def carryFreeCollatzIter (k n : ℕ) : ℕ :=
  (carryFreeCollatzStep^[k]) n

/-- **Theorem 5.1 (Exact Conjugacy of Carry-Suppressed `ℕ`-Collatz to `𝔽₂[X]` `polyCollatzStepF2`)**:
for EVERY `n : ℕ`, `natToF2Poly (carryFreeCollatzStep n) = polyCollatzStepF2 (natToF2Poly n)`. -/
theorem natToF2Poly_carryFreeCollatzStep (n : ℕ) :
    natToF2Poly (carryFreeCollatzStep n) = polyCollatzStepF2 (natToF2Poly n) := by
  unfold carryFreeCollatzStep polyCollatzStepF2
  have hc0 : (natToF2Poly n).coeff 0 = 0 ↔ n % 2 = 0 := by
    rw [natToF2Poly_coeff, Nat.testBit_zero]
    have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h2 with h0 | h1
    · simp [h0]
    · simp [h1]
  by_cases hev : n % 2 = 0
  · simp only [hev, hc0.mpr hev, ↓reduceIte]
    exact natToF2Poly_div_two n
  · have hne0 : (natToF2Poly n).coeff 0 ≠ 0 := mt hc0.mp hev
    simp only [hev, hne0, ↓reduceIte]
    rw [natToF2Poly_xor, natToF2Poly_xor, natToF2Poly_two_mul, natToF2Poly_one]
    ring

theorem natToF2Poly_carryFreeCollatzIter (k n : ℕ) :
    natToF2Poly (carryFreeCollatzIter k n) = polyCollatzIterF2 k (natToF2Poly n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    unfold carryFreeCollatzIter polyCollatzIterF2 at ih ⊢
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, natToF2Poly_carryFreeCollatzStep]

/-- **Theorem 5.2 (Carry-Suppressed Collatz Conjecture Is TRUE with Sharp Quadratic Bound)**:
when binary addition carries are suppressed (`carryFreeCollatzStep`), **EVERY** positive integer
`n ≥ 1` reaches `1` in at most `(Nat.log 2 n)^2 + 2 * Nat.log 2 n` steps! -/
theorem carryFreeCollatz_reaches_one_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ k ≤ (Nat.log 2 n) ^ 2 + 2 * Nat.log 2 n, carryFreeCollatzIter k n = 1 := by
  have hne : natToF2Poly n ≠ 0 := mt (natToF2Poly_eq_zero_iff n).mp (by omega)
  obtain ⟨k, hk, h1⟩ := polyCollatz_conjecture_F2_bound (natToF2Poly n) hne
  rw [natToF2Poly_natDegree hn] at hk
  rw [← natToF2Poly_carryFreeCollatzIter, ← natToF2Poly_one] at h1
  exact ⟨k, hk, natToF2Poly_injective h1⟩

theorem carryFreeCollatz_reaches_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, carryFreeCollatzIter k n = 1 := by
  obtain ⟨k, _, hk⟩ := carryFreeCollatz_reaches_one_bound hn
  exact ⟨k, hk⟩

/-- Carry-suppressed Collatz has NO nontrivial cycles: every positive periodic point is `1` or `2`. -/
theorem carryFreeCollatz_no_nontrivial_cycles {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hper : carryFreeCollatzIter p n = n) :
    n = 1 ∨ n = 2 := by
  have hne : natToF2Poly n ≠ 0 := mt (natToF2Poly_eq_zero_iff n).mp (by omega)
  have hperF : polyCollatzIterF2 p (natToF2Poly n) = natToF2Poly n := by
    rw [← natToF2Poly_carryFreeCollatzIter, hper]
  rcases no_nontrivial_cycles_F2 hne hp hperF with h1 | hX
  · left
    exact natToF2Poly_injective (h1.trans natToF2Poly_one.symm)
  · right
    have h2 : natToF2Poly 2 = Polynomial.X := by
      simpa [natToF2Poly_one] using natToF2Poly_two_mul 1
    exact natToF2Poly_injective (hX.trans h2.symm)

/-- Universal bit-length invariance under carry-suppressed Collatz:
`Nat.log 2 (carryFreeCollatzIter k n) ≤ Nat.log 2 n + 1` for all `k` and `n ≥ 1`. -/
theorem carryFreeCollatz_bitLength_le (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 (carryFreeCollatzIter k n) ≤ Nat.log 2 n + 1 := by
  by_cases h0 : carryFreeCollatzIter k n = 0
  · rw [h0]; simp
  · have hpos : 1 ≤ carryFreeCollatzIter k n := Nat.pos_of_ne_zero h0
    have hdeg := polyCollatzIterF2_natDegree_le k (natToF2Poly n)
    rw [← natToF2Poly_carryFreeCollatzIter, natToF2Poly_natDegree hpos,
        natToF2Poly_natDegree hn] at hdeg
    exact hdeg

end CarrySuppressionF2Bridge
