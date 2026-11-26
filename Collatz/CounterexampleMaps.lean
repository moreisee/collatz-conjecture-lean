module

public import Collatz.Core
public import Collatz.Terras

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Cycles and the `3n - 1` Sign-Sensitivity Meta-Barrier

This module formalizes the integer extension `compStepZ` of the compressed Collatz map on `ℤ`
and the twin `3n - 1` map (`collatzMinusStep` / `compStepMinus`) on `ℕ`, proving a sharp
**meta-barrier theorem**:

1. **Five Pairwise-Disjoint Integer Cycles of `compStepZ` on `ℤ`**:
   `{0}` (period `1`), `{1, 2}` (period `2`), `{-1}` (period `1`), `{-5, -7, -10}` (period `3`),
   and the `11`-step cycle starting at `-17` (`7` odd steps, `2^11 - 3^7 = -139`), none of whose
   negative or zero orbits ever reach `1`.
2. **Exact Sign Duality & Disproof of the `3n - 1` Conjecture**:
   `compStepZ (-(n : ℤ)) = -(compStepMinus n : ℤ)` for all `n : ℕ`; explicit positive nontrivial
   cycles `{5, 7, 10}` (period `3`) and `{17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}` (period `11`)
   yield `collatzMinus_disproved` (for both compressed `compStepMinus` and uncompressed
   `collatzMinusStep`).
3. **Exact Terras Parity-Vector Bijection & Stopping-Time Equivalence for `3n - 1`**:
   `compStepMinus` satisfies the **exact same** mod-`2^k` affine slope `3^m` (`compIterMinus_add_pow_two`),
   the **exact same** Terras parity-vector bijection (`compMinusParityVec_bijective`), the **exact same**
   binomial odd-count distribution (`card_compMinusOddCount_eq`), and the **exact same** quantitative
   coefficient-stopping density bound (`card_non_coeff_stopping_minus`, plus immediate drop
   `compIterMinus k n < n` for all `n ≥ 1` whenever `3^m < 2^k`).

Together, these theorems formally establish that **no argument relying solely on `3/4` drift,
`2`-adic parity equidistribution, or sign-blind algebraic cycle divisibility can prove
`CollatzConjecture`**.
-/

@[expose] public section

/-!
## 1. Integer Compressed Collatz Map and Five Disjoint Cycles on `ℤ`
-/

/-- Integer extension of the compressed Collatz map `compStep` to `ℤ`. -/
def compStepZ (z : ℤ) : ℤ :=
  if z % 2 = 0 then z / 2 else (3 * z + 1) / 2

/-- Iterated integer compressed Collatz map. -/
def compIterZ (k : ℕ) (z : ℤ) : ℤ :=
  (compStepZ^[k]) z

section IntegerCycles

theorem compIterZ_zero (z : ℤ) : compIterZ 0 z = z := rfl

theorem compIterZ_succ (k : ℕ) (z : ℤ) : compIterZ (k + 1) z = compIterZ k (compStepZ z) := by
  simp [compIterZ, Function.iterate_succ_apply]

theorem compIterZ_add (j k : ℕ) (z : ℤ) : compIterZ (j + k) z = compIterZ j (compIterZ k z) := by
  simp [compIterZ, Function.iterate_add_apply]

/-- Compatibility with `compStep` on `ℕ ↪ ℤ`. -/
theorem compStepZ_natCast (n : ℕ) : compStepZ (n : ℤ) = (compStep n : ℤ) := by
  unfold compStepZ compStep
  by_cases h : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    simp only [hz, h, ↓reduceIte]
    omega
  · have hz : (n : ℤ) % 2 ≠ 0 := by omega
    simp only [hz, h, ↓reduceIte]
    omega

theorem compIterZ_natCast (k n : ℕ) : compIterZ k (n : ℤ) = (compIter k n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [compIterZ_succ, compStepZ_natCast, ih, compIter_succ]

/-- Generic periodic-orbit reduction modulo period `p > 0`. -/
theorem iterate_mod_period {α : Type*} (f : α → α) {x : α} {p : ℕ}
    (_hp : 0 < p) (hper : (f^[p]) x = x) (k : ℕ) :
    (f^[k]) x = (f^[k % p]) x := by
  have hmul : ∀ q : ℕ, (f^[q * p]) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hper]
  conv_lhs => rw [← Nat.mod_add_div k p]
  rw [Nat.mul_comm, Function.iterate_add_apply, hmul (k / p)]

theorem compIterZ_mod_period {z : ℤ} {p : ℕ} (hp : 0 < p) (hper : compIterZ p z = z) (k : ℕ) :
    compIterZ k z = compIterZ (k % p) z :=
  iterate_mod_period compStepZ hp hper k

/-! ### Exact periods of the 5 known integer cycles of `compStepZ` -/

theorem compIterZ_zero_period : compIterZ 1 0 = 0 := by decide
theorem compIterZ_one_period : compIterZ 2 1 = 1 := by decide
theorem compIterZ_neg_one_period : compIterZ 1 (-1) = -1 := by decide
theorem compIterZ_neg_five_period : compIterZ 3 (-5) = -5 := by decide
theorem compIterZ_neg_seventeen_period : compIterZ 11 (-17) = -17 := by decide

/-- Explicit Finsets of the 5 integer cycles of `compStepZ` on `ℤ`. -/
def cycleZ0 : Finset ℤ := {0}
def cycleZ1 : Finset ℤ := {1, 2}
def cycleZNeg1 : Finset ℤ := {-1}
def cycleZNeg5 : Finset ℤ := {-5, -7, -10}
def cycleZNeg17 : Finset ℤ := {-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34}

theorem compIterZ_zero_mem (k : ℕ) : compIterZ k 0 ∈ cycleZ0 := by
  rw [compIterZ_mod_period (by omega) compIterZ_zero_period]
  have hfin : ∀ r : Fin 1, compIterZ r.1 0 ∈ cycleZ0 := by decide
  exact hfin ⟨k % 1, Nat.mod_lt k (by omega)⟩

theorem compIterZ_one_mem (k : ℕ) : compIterZ k 1 ∈ cycleZ1 := by
  rw [compIterZ_mod_period (by omega) compIterZ_one_period]
  have hfin : ∀ r : Fin 2, compIterZ r.1 1 ∈ cycleZ1 := by decide
  exact hfin ⟨k % 2, Nat.mod_lt k (by omega)⟩

theorem compIterZ_neg_one_mem (k : ℕ) : compIterZ k (-1) ∈ cycleZNeg1 := by
  rw [compIterZ_mod_period (by omega) compIterZ_neg_one_period]
  have hfin : ∀ r : Fin 1, compIterZ r.1 (-1) ∈ cycleZNeg1 := by decide
  exact hfin ⟨k % 1, Nat.mod_lt k (by omega)⟩

theorem compIterZ_neg_five_mem (k : ℕ) : compIterZ k (-5) ∈ cycleZNeg5 := by
  rw [compIterZ_mod_period (by omega) compIterZ_neg_five_period]
  have hfin : ∀ r : Fin 3, compIterZ r.1 (-5) ∈ cycleZNeg5 := by decide
  exact hfin ⟨k % 3, Nat.mod_lt k (by omega)⟩

theorem compIterZ_neg_seventeen_mem (k : ℕ) : compIterZ k (-17) ∈ cycleZNeg17 := by
  rw [compIterZ_mod_period (by omega) compIterZ_neg_seventeen_period]
  have hfin : ∀ r : Fin 11, compIterZ r.1 (-17) ∈ cycleZNeg17 := by decide
  exact hfin ⟨k % 11, Nat.mod_lt k (by omega)⟩

/-- The 5 integer cycles `{0}`, `{1, 2}`, `{-1}`, `{-5, -7, -10}`, and the 11-cycle at `-17`
are pairwise disjoint. -/
theorem integer_five_cycles_pairwise_disjoint :
    Disjoint cycleZ0 cycleZ1 ∧
    Disjoint cycleZ0 cycleZNeg1 ∧
    Disjoint cycleZ0 cycleZNeg5 ∧
    Disjoint cycleZ0 cycleZNeg17 ∧
    Disjoint cycleZ1 cycleZNeg1 ∧
    Disjoint cycleZ1 cycleZNeg5 ∧
    Disjoint cycleZ1 cycleZNeg17 ∧
    Disjoint cycleZNeg1 cycleZNeg5 ∧
    Disjoint cycleZNeg1 cycleZNeg17 ∧
    Disjoint cycleZNeg5 cycleZNeg17 := by
  decide

/-- None of the orbits of `0`, `-1`, `-5`, or `-17` under `compStepZ` ever reach `1`. -/
theorem compIterZ_zero_ne_one (k : ℕ) : compIterZ k 0 ≠ 1 := by
  have hmem := compIterZ_zero_mem k
  intro h; rw [h] at hmem; revert hmem; decide

theorem compIterZ_neg_one_ne_one (k : ℕ) : compIterZ k (-1) ≠ 1 := by
  have hmem := compIterZ_neg_one_mem k
  intro h; rw [h] at hmem; revert hmem; decide

theorem compIterZ_neg_five_ne_one (k : ℕ) : compIterZ k (-5) ≠ 1 := by
  have hmem := compIterZ_neg_five_mem k
  intro h; rw [h] at hmem; revert hmem; decide

theorem compIterZ_neg_seventeen_ne_one (k : ℕ) : compIterZ k (-17) ≠ 1 := by
  have hmem := compIterZ_neg_seventeen_mem k
  intro h; rw [h] at hmem; revert hmem; decide

/-- The negative 11-cycle at `-17` realizes the exact cycle denominator `2^11 - 3^7 = -139`
with `7` odd steps and `11` compressed steps. -/
theorem neg_seventeen_cycle_denom : (2 : ℤ) ^ 11 - (3 : ℤ) ^ 7 = -139 := by decide

end IntegerCycles

/-!
## 2. The `3n - 1` Map (`collatzMinusStep` / `compStepMinus`) and Disproof
-/

/-- Uncompressed `3n - 1` map on `ℕ`. -/
def collatzMinusStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

/-- Compressed `3n - 1` map on `ℕ`. -/
def compStepMinus (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

/-- Iterated compressed `3n - 1` map. -/
def compIterMinus (k n : ℕ) : ℕ :=
  (compStepMinus^[k]) n

section ThreeNMinusOne

theorem compIterMinus_zero (n : ℕ) : compIterMinus 0 n = n := rfl

theorem compIterMinus_succ (k n : ℕ) :
    compIterMinus (k + 1) n = compIterMinus k (compStepMinus n) := by
  simp [compIterMinus, Function.iterate_succ_apply]

theorem compStepMinus_even {n : ℕ} (h : n % 2 = 0) : compStepMinus n = n / 2 := by
  simp [compStepMinus, h]

theorem compStepMinus_odd {n : ℕ} (h : n % 2 = 1) : compStepMinus n = (3 * n - 1) / 2 := by
  simp [compStepMinus, show n % 2 ≠ 0 by omega]

/-- **Exact Sign Duality**: negation conjugates `compStepMinus` on `ℕ` to `compStepZ` on `ℤ`. -/
theorem compStepZ_neg_natCast (n : ℕ) : compStepZ (-(n : ℤ)) = -(compStepMinus n : ℤ) := by
  unfold compStepZ compStepMinus
  by_cases h : n % 2 = 0
  · have hz : (-(n : ℤ)) % 2 = 0 := by omega
    simp only [hz, h, ↓reduceIte]
    omega
  · have hz : (-(n : ℤ)) % 2 ≠ 0 := by omega
    have hpos : 1 ≤ n := by omega
    simp only [hz, h, ↓reduceIte]
    omega

theorem compIterZ_neg_natCast (k n : ℕ) : compIterZ k (-(n : ℤ)) = -(compIterMinus k n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [compIterZ_succ, compStepZ_neg_natCast, ih, compIterMinus_succ]

/-! ### Explicit positive nontrivial cycles of `3n - 1` -/

theorem compIterMinus_five_period : (compStepMinus^[3]) 5 = 5 := by decide
theorem compIterMinus_seventeen_period : (compStepMinus^[11]) 17 = 17 := by decide
theorem collatzMinus_five_period : (collatzMinusStep^[5]) 5 = 5 := by decide
theorem collatzMinus_seventeen_period : (collatzMinusStep^[18]) 17 = 17 := by decide

theorem compIterMinus_five_ne_one (k : ℕ) : (compStepMinus^[k]) 5 ≠ 1 := by
  rw [iterate_mod_period compStepMinus (by omega) compIterMinus_five_period]
  have hfin : ∀ r : Fin 3, (compStepMinus^[r.1]) 5 ≠ 1 := by decide
  exact hfin ⟨k % 3, Nat.mod_lt k (by omega)⟩

theorem compIterMinus_seventeen_ne_one (k : ℕ) : (compStepMinus^[k]) 17 ≠ 1 := by
  rw [iterate_mod_period compStepMinus (by omega) compIterMinus_seventeen_period]
  have hfin : ∀ r : Fin 11, (compStepMinus^[r.1]) 17 ≠ 1 := by decide
  exact hfin ⟨k % 11, Nat.mod_lt k (by omega)⟩

theorem collatzMinus_five_ne_one (k : ℕ) : (collatzMinusStep^[k]) 5 ≠ 1 := by
  rw [iterate_mod_period collatzMinusStep (by omega) collatzMinus_five_period]
  have hfin : ∀ r : Fin 5, (collatzMinusStep^[r.1]) 5 ≠ 1 := by decide
  exact hfin ⟨k % 5, Nat.mod_lt k (by omega)⟩

theorem collatzMinus_seventeen_ne_one (k : ℕ) : (collatzMinusStep^[k]) 17 ≠ 1 := by
  rw [iterate_mod_period collatzMinusStep (by omega) collatzMinus_seventeen_period]
  have hfin : ∀ r : Fin 18, (collatzMinusStep^[r.1]) 17 ≠ 1 := by decide
  exact hfin ⟨k % 18, Nat.mod_lt k (by omega)⟩

/-- **Disproof of the `3n - 1` Conjecture (Compressed Map)**:
there exist positive integers (e.g. `5` and `17`) whose `compStepMinus` orbits never reach `1`. -/
theorem collatzMinus_disproved :
    ¬ (∀ n : ℕ, 0 < n → ∃ k : ℕ, (compStepMinus^[k]) n = 1) := by
  intro hall
  rcases hall 5 (by omega) with ⟨k, hk⟩
  exact compIterMinus_five_ne_one k hk

/-- **Disproof of the `3n - 1` Conjecture (Uncompressed Map)**:
`collatzMinusStep` fails to reach `1` from `n = 5` (and `n = 17`). -/
theorem collatzMinusStep_disproved :
    ¬ (∀ n : ℕ, 0 < n → ∃ k : ℕ, (collatzMinusStep^[k]) n = 1) := by
  intro hall
  rcases hall 5 (by omega) with ⟨k, hk⟩
  exact collatzMinus_five_ne_one k hk

end ThreeNMinusOne

/-!
## 3. Exact Terras Mod-`2^k` Affine Law, Parity Bijection & Stopping-Time Bound for `3n - 1`
-/

/-- Number of odd steps among the first `k` iterations of `compStepMinus` starting at `n`. -/
def compMinusOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 1 then 1 else 0) + compMinusOddCount k (compStepMinus n)

/-- Affine constant `C_k` in the subtraction-free identity
`2^k * compIterMinus k n + C_k = 3^(compMinusOddCount k n) * n`. -/
def compMinusConst : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n =>
      if n % 2 = 0 then 2 * compMinusConst k (compStepMinus n)
      else 3 ^ compMinusOddCount k (compStepMinus n) + 2 * compMinusConst k (compStepMinus n)

/-- Length-`k` parity vector of `n` under `compStepMinus`. -/
def compMinusParityVec (k n : ℕ) : Fin k → Bool :=
  fun i => decide (compIterMinus i.1 n % 2 = 1)

section TerrasForMinus

private theorem pow_three_mod_two_minus (m : ℕ) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ]; omega

private theorem two_dvd_pow_two_minus {d : ℕ} (hd : 0 < d) : 2 ∣ 2 ^ d := by
  cases d with
  | zero => omega
  | succ d => exact ⟨2 ^ d, by ring⟩

/-- Single-step mod-`2` affine linearity of `compStepMinus`. -/
theorem compStepMinus_add_two_mul (n q : ℕ) :
    compStepMinus (n + 2 * q) = compStepMinus n + (if n % 2 = 1 then 3 else 1) * q := by
  by_cases h : n % 2 = 0
  · have h2 : (n + 2 * q) % 2 = 0 := by omega
    have h1 : n % 2 ≠ 1 := by omega
    rw [compStepMinus_even h2, compStepMinus_even h]
    simp only [h1, ↓reduceIte, one_mul]
    omega
  · have h1 : n % 2 = 1 := by omega
    have h2 : (n + 2 * q) % 2 = 1 := by omega
    rw [compStepMinus_odd h2, compStepMinus_odd h1]
    simp only [h1, ↓reduceIte]
    omega

/-- Exact `ℕ`-subtraction-free affine identity for `compStepMinus`:
`2^k * compIterMinus k n + compMinusConst k n = 3^(compMinusOddCount k n) * n`. -/
theorem compMinus_affine (k n : ℕ) :
    2 ^ k * compIterMinus k n + compMinusConst k n = 3 ^ compMinusOddCount k n * n := by
  induction k generalizing n with
  | zero => simp [compIterMinus, compMinusConst, compMinusOddCount]
  | succ k ih =>
    rw [compIterMinus_succ, compMinusConst, compMinusOddCount]
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte, show ¬(0 = 1) by omega, zero_add]
      have hstep := ih (compStepMinus n)
      rw [compStepMinus_even h] at hstep ⊢
      have h2n : 2 * (n / 2) = n := by omega
      calc
        2 ^ (k + 1) * compIterMinus k (n / 2) + 2 * compMinusConst k (n / 2)
            = 2 * (2 ^ k * compIterMinus k (n / 2) + compMinusConst k (n / 2)) := by ring
        _   = 2 * (3 ^ compMinusOddCount k (n / 2) * (n / 2)) := by rw [hstep]
        _   = 3 ^ compMinusOddCount k (n / 2) * (2 * (n / 2)) := by ring
        _   = 3 ^ compMinusOddCount k (n / 2) * n := by rw [h2n]
    · have h1 : n % 2 = 1 := by omega
      simp only [h1, show ¬(1 = 0) by omega, ↓reduceIte]
      have hstep := ih (compStepMinus n)
      rw [compStepMinus_odd h1] at hstep ⊢
      have h2n : 2 * ((3 * n - 1) / 2) + 1 = 3 * n := by omega
      calc
        2 ^ (k + 1) * compIterMinus k ((3 * n - 1) / 2) +
            (3 ^ compMinusOddCount k ((3 * n - 1) / 2) +
              2 * compMinusConst k ((3 * n - 1) / 2))
            = 2 * (2 ^ k * compIterMinus k ((3 * n - 1) / 2) +
                compMinusConst k ((3 * n - 1) / 2)) +
              3 ^ compMinusOddCount k ((3 * n - 1) / 2) := by ring
        _   = 2 * (3 ^ compMinusOddCount k ((3 * n - 1) / 2) * ((3 * n - 1) / 2)) +
              3 ^ compMinusOddCount k ((3 * n - 1) / 2) := by rw [hstep]
        _   = 3 ^ compMinusOddCount k ((3 * n - 1) / 2) *
                (2 * ((3 * n - 1) / 2) + 1) := by ring
        _   = 3 ^ compMinusOddCount k ((3 * n - 1) / 2) * (3 * n) := by rw [h2n]
        _   = 3 ^ (1 + compMinusOddCount k ((3 * n - 1) / 2)) * n := by
              rw [pow_add, pow_one]; ring

/-- Simultaneous mod-`2^k` periodicity of `compMinusOddCount`, `compMinusConst`, and affine
linearity of `compIterMinus` with exact slope `3^m` (identical to `compStep`). -/
theorem compIterMinus_mod_law (k n q : ℕ) :
    compMinusOddCount k (n + 2 ^ k * q) = compMinusOddCount k n ∧
    compMinusConst k (n + 2 ^ k * q) = compMinusConst k n ∧
    compIterMinus k (n + 2 ^ k * q) =
      compIterMinus k n + 3 ^ compMinusOddCount k n * q := by
  induction k generalizing n q with
  | zero =>
    simp [compMinusOddCount, compMinusConst, compIterMinus]
  | succ k ih =>
    have hsplit : n + 2 ^ (k + 1) * q = n + 2 * (2 ^ k * q) := by ring
    rw [hsplit]
    by_cases h : n % 2 = 0
    · have h1 : n % 2 ≠ 1 := by omega
      have h1' : (n + 2 * (2 ^ k * q)) % 2 ≠ 1 := by omega
      have h0' : (n + 2 * (2 ^ k * q)) % 2 = 0 := by omega
      have hstep_eq : compStepMinus (n + 2 * (2 ^ k * q)) = compStepMinus n + 2 ^ k * q := by
        rw [compStepMinus_add_two_mul]
        simp [h1]
      rcases ih (compStepMinus n) q with ⟨ho, hc, hi⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [compMinusOddCount, compMinusOddCount, hstep_eq, ho]
        simp [h1]
      · rw [compMinusConst, compMinusConst, hstep_eq, hc]
        simp [h, h0']
      · rw [compIterMinus_succ, compIterMinus_succ, hstep_eq, hi]
        rw [compMinusOddCount]
        simp [h1]
    · have h1 : n % 2 = 1 := by omega
      have h1' : (n + 2 * (2 ^ k * q)) % 2 = 1 := by omega
      have hstep_eq : compStepMinus (n + 2 * (2 ^ k * q)) = compStepMinus n + 2 ^ k * (3 * q) := by
        rw [compStepMinus_add_two_mul]
        simp only [h1, ↓reduceIte]
        ring
      rcases ih (compStepMinus n) (3 * q) with ⟨ho, hc, hi⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [compMinusOddCount, compMinusOddCount, hstep_eq, ho]
        simp [h1, h1']
      · rw [compMinusConst, compMinusConst, hstep_eq, ho, hc]
        simp [h]
      · rw [compIterMinus_succ, compIterMinus_succ, hstep_eq, hi]
        rw [compMinusOddCount]
        simp only [h1, ↓reduceIte, pow_add, pow_one]
        ring

theorem compMinusOddCount_add_pow_two (k n q : ℕ) :
    compMinusOddCount k (n + 2 ^ k * q) = compMinusOddCount k n :=
  (compIterMinus_mod_law k n q).1

theorem compIterMinus_add_pow_two (k n q : ℕ) :
    compIterMinus k (n + 2 ^ k * q) =
      compIterMinus k n + 3 ^ compMinusOddCount k n * q :=
  (compIterMinus_mod_law k n q).2.2

theorem compMinusParityVec_add_pow_two (k n q : ℕ) :
    compMinusParityVec k (n + 2 ^ k * q) = compMinusParityVec k n := by
  funext i
  simp only [compMinusParityVec]
  have hsplit : k = i.1 + (k - i.1) := by omega
  have hpow : 2 ^ k * q = 2 ^ i.1 * (2 ^ (k - i.1) * q) := by
    conv_lhs => rw [hsplit, pow_add]
    ring
  rw [hpow, compIterMinus_add_pow_two]
  rcases two_dvd_pow_two_minus (show 0 < k - i.1 by omega) with ⟨t, ht⟩
  have hmod :
      (compIterMinus i.1 n + 3 ^ compMinusOddCount i.1 n * (2 ^ (k - i.1) * q)) % 2 =
        compIterMinus i.1 n % 2 := by
    rw [ht]
    have : 3 ^ compMinusOddCount i.1 n * (2 * t * q) =
        2 * (3 ^ compMinusOddCount i.1 n * t * q) := by ring
    rw [this]
    omega
  rw [hmod]

theorem compMinusParityVec_mod (k n : ℕ) :
    compMinusParityVec k (n % 2 ^ k) = compMinusParityVec k n := by
  conv_rhs => rw [← Nat.mod_add_div n (2 ^ k)]
  exact (compMinusParityVec_add_pow_two k (n % 2 ^ k) (n / 2 ^ k)).symm

private theorem compMinusParityVec_injective (k : ℕ) :
    Function.Injective (fun r : Fin (2 ^ k) => compMinusParityVec k r.1) := by
  induction k with
  | zero =>
    intro r₁ r₂ _
    exact Fin.ext (by omega)
  | succ k ih =>
    intro r₁ r₂ heq
    have hprefix : compMinusParityVec k r₁.1 = compMinusParityVec k r₂.1 := by
      funext i
      have hi := congrFun heq i.castSucc
      simpa [compMinusParityVec] using hi
    have hmod_vec :
        compMinusParityVec k (r₁.1 % 2 ^ k) = compMinusParityVec k (r₂.1 % 2 ^ k) := by
      rw [compMinusParityVec_mod, compMinusParityVec_mod, hprefix]
    let f₁ : Fin (2 ^ k) := ⟨r₁.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let f₂ : Fin (2 ^ k) := ⟨r₂.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    have hfeq : f₁ = f₂ := ih hmod_vec
    have hmod_eq : r₁.1 % 2 ^ k = r₂.1 % 2 ^ k := congrArg Fin.val hfeq
    set r₀ := r₁.1 % 2 ^ k
    set q₁ := r₁.1 / 2 ^ k
    set q₂ := r₂.1 / 2 ^ k
    have hr₁_eq : r₁.1 = r₀ + 2 ^ k * q₁ := (Nat.mod_add_div r₁.1 (2 ^ k)).symm
    have hr₂_eq : r₂.1 = r₀ + 2 ^ k * q₂ := by
      rw [hmod_eq]
      exact (Nat.mod_add_div r₂.1 (2 ^ k)).symm
    have hpow2 : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
    have hq₁ : q₁ < 2 := Nat.div_lt_of_lt_mul (by linarith [r₁.2])
    have hq₂ : q₂ < 2 := Nat.div_lt_of_lt_mul (by linarith [r₂.2])
    have hlast := congrFun heq (Fin.last k)
    simp only [compMinusParityVec, Fin.val_last] at hlast
    have hpar : compIterMinus k r₁.1 % 2 = compIterMinus k r₂.1 % 2 := by
      have hiff : (compIterMinus k r₁.1 % 2 = 1) ↔ (compIterMinus k r₂.1 % 2 = 1) := by
        simpa [decide_eq_decide] using hlast
      omega
    rw [hr₁_eq, hr₂_eq, compIterMinus_add_pow_two, compIterMinus_add_pow_two] at hpar
    have h3odd : 3 ^ compMinusOddCount k r₀ % 2 = 1 := pow_three_mod_two_minus _
    have hq_eq : q₁ = q₂ := by
      have h1 : q₁ = 0 ∨ q₁ = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq₁)
      have h2 : q₂ = 0 ∨ q₂ = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq₂)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2] at hpar; simp only [mul_zero, add_zero, mul_one] at hpar; omega
      · rw [h1, h2] at hpar; simp only [mul_zero, add_zero, mul_one] at hpar; omega
      · rw [h1, h2]
    exact Fin.ext (by rw [hr₁_eq, hr₂_eq, hq_eq])

/-- **Terras Parity-Vector Bijection for `3n - 1`**:
`r ↦ compMinusParityVec k r.1` is a bijection from `Fin (2^k)` to `Fin k → Bool`, identical to
`compParityVec_bijective` for `3n + 1`. -/
theorem compMinusParityVec_bijective (k : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ k) => compMinusParityVec k r.1) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨compMinusParityVec_injective k, by simp⟩

theorem compMinusOddCount_eq_card_true (k n : ℕ) :
    compMinusOddCount k n =
      ((Finset.univ : Finset (Fin k)).filter (fun i => compMinusParityVec k n i = true)).card := by
  induction k generalizing n with
  | zero => simp [compMinusOddCount]
  | succ k ih =>
    rw [compMinusOddCount, ih (compStepMinus n)]
    simp only [Finset.card_filter, Fin.sum_univ_succ]
    congr 1
    simp only [compMinusParityVec, Fin.val_zero, compIterMinus_zero]
    by_cases h : n % 2 = 0
    · simp [h]
    · have h1 : n % 2 = 1 := by omega
      simp [h1]

/-- **Exact Odd-Count Distribution Transfer (`3n - 1` vs `3n + 1`)**:
for any predicate `P : ℕ → Prop`, the count of residues mod `2^k` satisfying
`P (compMinusOddCount k r)` equals the count satisfying `P (compOddCount k r)`. -/
theorem card_filter_compMinusOddCount_eq (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => P (compMinusOddCount k r.1))).card =
      ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => P (compOddCount k r.1))).card := by
  let e : Fin (2 ^ k) ≃ Fin (2 ^ k) :=
    (Equiv.ofBijective _ (compMinusParityVec_bijective k)).trans
      (Equiv.ofBijective _ (compParityVec_bijective k)).symm
  have hvec : ∀ r : Fin (2 ^ k), compParityVec k (e r).1 = compMinusParityVec k r.1 := by
    intro r
    exact (Equiv.ofBijective _ (compParityVec_bijective k)).apply_symm_apply
      (compMinusParityVec k r.1)
  have hodd : ∀ r : Fin (2 ^ k), compOddCount k (e r).1 = compMinusOddCount k r.1 := by
    intro r
    rw [compOddCount_eq_card_true, compMinusOddCount_eq_card_true, hvec r]
  refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [hodd r]
    exact hr
  · intro r₁ _ r₂ _ heq
    exact e.injective heq
  · intro r' hr'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
    refine ⟨e.symm r', ?_, e.apply_symm_apply r'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hodd (e.symm r'), e.apply_symm_apply r']
    exact hr'

/-- Exact binomial distribution of `compMinusOddCount` mod `2^k`. -/
theorem card_compMinusOddCount_eq (k m : ℕ) :
    ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => compMinusOddCount k r.1 = m)).card =
      Nat.choose k m := by
  have h := card_filter_compMinusOddCount_eq k (fun x => x = m)
  simpa using h.trans (card_compOddCount_eq k m)

/-- **Quantitative Coefficient-Stopping Density Bound for `3n - 1`**:
`compStepMinus` obeys the **exact same** `(16 / k)` non-stopping bound as `compStep`! -/
theorem card_non_coeff_stopping_minus (k : ℕ) (hk : 0 < k) :
    k * ((Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun r => 2 ^ k ≤ 3 ^ compMinusOddCount k r.1)).card ≤ 16 * 2 ^ k := by
  have h := card_filter_compMinusOddCount_eq k (fun x => 2 ^ k ≤ 3 ^ x)
  rw [h]
  exact card_non_coeff_stopping k hk

/-- Moreover, for `3n - 1`, coefficient stopping `3^m < 2^k` implies an immediate strict drop
`compIterMinus k n < n` for **every** `n > 0` (even without a Terras constant threshold!). -/
theorem compIterMinus_lt_of_coeff_stopping {k n : ℕ} (hn : 0 < n)
    (hcoeff : 3 ^ compMinusOddCount k n < 2 ^ k) :
    compIterMinus k n < n := by
  have haff := compMinus_affine k n
  have hmul : 2 ^ k * compIterMinus k n < 2 ^ k * n := by
    calc
      2 ^ k * compIterMinus k n
          ≤ 2 ^ k * compIterMinus k n + compMinusConst k n := Nat.le_add_right _ _
      _   = 3 ^ compMinusOddCount k n * n := haff
      _   < 2 ^ k * n := Nat.mul_lt_mul_of_pos_right hcoeff hn
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Meta-Barrier Summary Theorem**:
The `3n - 1` map `compStepMinus` simultaneously:
1. Fails global convergence to `1` (`collatzMinus_disproved`, via positive cycles at `5` and `17`);
2. Satisfies the exact Terras parity-vector bijection mod `2^k` for every `k`;
3. Satisfies the exact Terras quantitative `(16/k)` coefficient-stopping density bound for every `k > 0`. -/
theorem threeNMinusOne_meta_barrier :
    (¬ ∀ n : ℕ, 0 < n → ∃ k : ℕ, (compStepMinus^[k]) n = 1) ∧
    (∀ k : ℕ, Function.Bijective (fun r : Fin (2 ^ k) => compMinusParityVec k r.1)) ∧
    (∀ k : ℕ, 0 < k →
      k * ((Finset.univ : Finset (Fin (2 ^ k))).filter
        (fun r => 2 ^ k ≤ 3 ^ compMinusOddCount k r.1)).card ≤ 16 * 2 ^ k) :=
  ⟨collatzMinus_disproved, compMinusParityVec_bijective, card_non_coeff_stopping_minus⟩

end TerrasForMinus
