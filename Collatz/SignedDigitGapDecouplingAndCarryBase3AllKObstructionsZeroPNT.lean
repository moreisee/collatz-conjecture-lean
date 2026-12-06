module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.BinaryCarryTransducer
public import Collatz.CollatzCarryMarkovAndPopcount
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Signed-Digit NAF / `1`-Runs Universal `ℤ`-Gap-Decoupling, Exact `+K` vs `-K` Carry & `101`-Free Rigidity, and Base-`3` Digit-Sum All-`K` Cycle Obstructions

This standalone pure-theory module establishes three orthogonal, **100% unconditional, non-sieve,
all-period (`∀ K ≥ 1`, `∀ m ≥ 1`)** obstruction frameworks for `3x + 1` cycles and divergent orbits,
using **ZERO valley sieves**, **ZERO Baker / Rhin linear-forms bounds**, **ZERO PNT**, **ZERO option
overrides**, and strictly standard Lean foundations (`{propext, Classical.choice, Quot.sound}`):

1. **§1. Exact `+K` vs `-K` Cycle Binary-Carry Conservation, 4-Line Pointwise `101`-Free Carry
   Domination, & Zero-Enumeration All-`K` `101`-Free Cycle Elimination**:
   - Exact `+K` cycle binary-carry conservation (`syracuse_cycle_addCarries_conservation_plus`):
     `∑_{j < K} addCarriesFull 1 n_j = ∑_{j < K} popcount n_j + K` for EVERY odd `3x + 1` `K`-cycle.
   - Exact `-K` sign-flipped conservation for `3x - 1` (`syracuseMinus_cycle_binCarries_conservation`):
     `∑_{j < K} binCarries (2 * n_j) (n_j - 1) = ∑_{j < K} popcount n_j - K` for EVERY odd `3x - 1`
     `K`-cycle, explicitly witnessed on `{5, 7}` (`K = 2`) and `{17, 25, 37, 55, 41, 61, 91}` (`K = 7`).
   - Exact Kummer ascent-run cycle conservation (`syracuse_cycle_kummer_ascent_conservation`):
     `∑_{j < K} (multiplicity 2 (n_j + 1) + binCarries (2 * n_j) (n_j + 1)) = ∑_{j < K} popcount n_j + K`.
   - **Pointwise `101`-Free Carry Domination (`addCarryAt_le_prev_bit_of_no101`,
     `popcount_syracuseStep_ge_of_no101`)**: for EVERY `101`-free `n : ℕ`,
     `addCarryAt 1 n (j + 1) ≤ (n.testBit (j - 1)).toNat` (`∀ j ≥ 1`), hence
     `addCarriesFull 1 n ≤ popcount n + 1` and `popcount (syracuseStep n) ≥ popcount n` ALWAYS
     — sharply separated from `3x - 1`, where `7 = 111₂` IS `101`-free yet `syrMinusStep 7 = 5 = 101₂`
     strictly drops popcount `3 → 2` (`three_x_minus_one_no101_popcount_drop_witness`).
   - **Zero-Enumeration All-`K` `101`-Free Cycle Obstruction (`no_nontrivial_101_free_cycle`)**:
     every `101`-free `n ≡ 3 (mod 4)` creates `(1, 0, 1)` at bits `(k - 2, k - 1, k)` of `syracuseStep n`
     in one step, hence NO nontrivial `3x + 1` cycle (`∀ K ≥ 1`) can be `101`-free (sharply
     contrasted with the `2`-adic fixed point `-1 = ...111₂ ∈ ℤ₂` whose trailing `1`-run is infinite).

2. **§2. Signed-Digit NAF (`nafWeight`) & `1`-Runs (`runs1`) Universal `ℤ`-Gap-Decoupling Engine,
   All-`W`/`R`/`P` Effective Cycle Finiteness & Divergent-Orbit Unboundedness, and Unconditional
   All-`K` `nafWeight ≤ 4` & `runs1 ≤ 2` Cycle Elimination**:
   - Operates on **unbounded-popcount** integers (e.g. Mersenne `2^a - 1` where `popcount = a → ∞`
     and stopping time `S(2^a - 1) ≥ a → ∞`, beyond positive-Hamming-weight stopping-time compactness).
   - **Exact Signed NAF Additivity (`nafWeight_signed_add`)**: for ALL `X : ℤ`, `Y : ℕ`, `s : ℕ`
     with `3 * X.natAbs ≤ 2 ^ s`, `nafWeight (X + 2^s * Y).natAbs = nafWeight X.natAbs + nafWeight Y`.
   - **Zero-Loss NAF Gap-Splitting (`naf_split_or_nafGen`)** & **Signed `ℤ`-Gap-Decoupling Lemma
     (`syracuseIter_signed_gap_decouple`)**: uses `3 * A + 1 ≠ 0` and `|3 * A + 1| ≤ 4 * |A|` over `ℤ`
     (valid for BOTH positive and negative odd `A`!) to decouple `syracuseIter t (A + 2^s * B)` into
     `A_t + 2^{s_t} * (3^t * B)` for `0 ≤ t ≤ T`.
   - **Universal Elementary `×3` Signed-Digit Growth (`exists_mul_three_pow_nafWeight_gt`)**: for
     EVERY `M ≥ 1`, an explicit elementary `T_NAF(M)` satisfies `∀ B ≥ 1, ∃ t ≤ T_NAF(M),
     nafWeight (3^t * B) ≥ M + 1` (immediately implying `runs1` & `popcount` `×3` growth too).
   - **Universal All-`W` / All-`R` / All-`P` Effective Orbit Escape, Cycle Finiteness, and
     Divergent-Orbit Unboundedness**: EVERY unbounded Syracuse orbit satisfies
     `∀ M, ∃ t, nafWeight (syracuseIter t n) > M`, `runs1 (syracuseIter t n) > M`, and
     `popcount (syracuseIter t n) > M` (ZERO Baker, ZERO S-unit theorem!).
   - **Unconditional Zero-Sieve All-`K` Elimination of `nafWeight ≤ 4` and `runs1 ≤ 2`
     (`no_nontrivial_cycle_nafWeight_le_four`, `no_nontrivial_cycle_runs1_le_two`)**:
     using exact sharp `T_NAF*(1) = 1`, `T_NAF*(2) = 3`, `T_NAF*(3) = 5` and a `8,421`-node bounded-gap
     certificate, proves EVERY nontrivial `3x + 1` cycle (`∀ K ≥ 1`) MUST reach `nafWeight ≥ 5` AND
     `runs1 ≥ 3` — strictly separating `3x + 1` from **BOTH** nontrivial `3x - 1` cycles
     `{5, 7}` (`nafWeight ≤ 2, runs1 ≤ 2`) AND `{17, 25, 37, 55, 41, 61, 91}` (`nafWeight ≤ 4`)!

3. **§3. Exact Base-`3` Digit-Sum (`base3Sum`) Cycle Conservation Law, Universal Elementary `×2`
   Base-`3` Growth, & All-`Q` Bounded-Valuation Base-`3` Effective Cycle Finiteness**:
   - Exact zero-carry step `base3Sum (3 * n + 1) = base3Sum n + 1`, odd-parity law
     `base3Sum n % 2 = n % 2` (`base3Sum n ≠ 2` for all odd `n`), and base-`3` Kummer carry law
     `base3Sum (a + b) + 2 * base3Carries a b = base3Sum a + base3Sum b`.
   - **Exact Base-`3` Cycle Conservation (`syracuse_cycle_base3_kummer_conservation`)**:
     `∑_{j < K} ∑_{t < a_j} base3Sum (2^t * n_{j+1}) = 2 * ∑_{j < K} ∑_{t < a_j} base3Carries (2^t * n_{j+1}) (2^t * n_{j+1}) + K`.
   - **Universal Elementary `×2` Base-`3` Growth (`exists_step_two_pow_base3Sum_gt`)** (ZERO Baker /
     Stewart!) & **All-`(Q, A, K)` Backward Base-`3` Effective Cycle Finiteness
     (`cycle_lt_bound_of_base3Sum_le_and_val_le`)** (works for arbitrary binary popcount & NAF weight!).

4. **§4. Master Capstone**: `signed_digit_carry_base3_all_k_obstructions_master`.
-/

@[expose] public section

open scoped BigOperators

namespace SignedDigitGapDecouplingAndCarryBase3AllKObstructionsZeroPNT

/-!
## §1. Exact `+K` vs `-K` Cycle Binary-Carry Conservation & Zero-Enumeration All-`K` `101`-Free Obstruction
-/

section BinaryCarryAndNo101

/-- Telescoping sum identity for periodic functions `f : ℕ → ℕ` with `f K = f 0`. -/
private theorem sum_range_shift_eq_of_periodic {f : ℕ → ℕ} {K : ℕ} (hper : f K = f 0) :
    ∑ j ∈ Finset.range K, f (j + 1) = ∑ j ∈ Finset.range K, f j := by
  have h1 := Finset.sum_range_succ f K
  have h2 := Finset.sum_range_succ' f K
  omega

/-- **Theorem 1.1 (Exact `+K` Cycle Binary-Carry Conservation Law for `3x + 1`)**:
for EVERY `K ≥ 1` and EVERY `3x + 1` Syracuse `K`-cycle (`syracuseIter K n₀ = n₀`),
`∑_{j < K} addCarriesFull 1 (syracuseIter j n₀) = ∑_{j < K} popcount (syracuseIter j n₀) + K`. -/
theorem syracuse_cycle_addCarries_conservation_plus {n₀ K : ℕ}
    (hcyc : syracuseIter K n₀ = n₀) :
    ∑ j ∈ Finset.range K, addCarriesFull 1 (syracuseIter j n₀) =
      (∑ j ∈ Finset.range K, popcount (syracuseIter j n₀)) + K := by
  have hstep : ∀ j : ℕ,
      popcount (syracuseIter (j + 1) n₀) + addCarriesFull 1 (syracuseIter j n₀) =
        2 * popcount (syracuseIter j n₀) + 1 := by
    intro j
    rw [syracuseIter_succ', popcount_syracuseStep]
    exact popcount_add_addCarriesFull 1 (syracuseIter j n₀)
  have hsum :
      (∑ j ∈ Finset.range K, popcount (syracuseIter (j + 1) n₀)) +
        (∑ j ∈ Finset.range K, addCarriesFull 1 (syracuseIter j n₀)) =
      2 * (∑ j ∈ Finset.range K, popcount (syracuseIter j n₀)) + K := by
    have h := Finset.sum_congr (s₁ := Finset.range K) rfl fun j _ => hstep j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one, ← Finset.mul_sum] at h
    exact h
  have hper : popcount (syracuseIter K n₀) = popcount (syracuseIter 0 n₀) := by
    rw [syracuseIter_zero, hcyc]
  have htel := sum_range_shift_eq_of_periodic (f := fun j => popcount (syracuseIter j n₀)) hper
  omega

/-- **Theorem 1.2 (Exact Kummer Ascent-Run Cycle Conservation for `3x + 1`)**:
for EVERY `3x + 1` Syracuse `K`-cycle (`syracuseIter K n₀ = n₀`),
`∑_{j < K} (multiplicity 2 (n_j + 1) + binCarries (2 * n_j) (n_j + 1)) = ∑_{j < K} popcount n_j + K`. -/
theorem syracuse_cycle_kummer_ascent_conservation {n₀ K : ℕ}
    (hcyc : syracuseIter K n₀ = n₀) :
    (∑ j ∈ Finset.range K, multiplicity 2 (syracuseIter j n₀ + 1)) +
      (∑ j ∈ Finset.range K, binCarries (2 * syracuseIter j n₀) (syracuseIter j n₀ + 1)) =
    (∑ j ∈ Finset.range K, popcount (syracuseIter j n₀)) + K := by
  have hstep : ∀ j : ℕ,
      popcount (syracuseIter (j + 1) n₀) +
        (multiplicity 2 (syracuseIter j n₀ + 1) +
          binCarries (2 * syracuseIter j n₀) (syracuseIter j n₀ + 1)) =
      2 * popcount (syracuseIter j n₀) + 1 := by
    intro j
    rw [syracuseIter_succ', popcount_syracuseStep]
    have hk := collatz_kummer_popcount_identity (syracuseIter j n₀)
    omega
  have hsum :
      (∑ j ∈ Finset.range K, popcount (syracuseIter (j + 1) n₀)) +
        ((∑ j ∈ Finset.range K, multiplicity 2 (syracuseIter j n₀ + 1)) +
          (∑ j ∈ Finset.range K, binCarries (2 * syracuseIter j n₀) (syracuseIter j n₀ + 1))) =
      2 * (∑ j ∈ Finset.range K, popcount (syracuseIter j n₀)) + K := by
    have h := Finset.sum_congr (s₁ := Finset.range K) rfl fun j _ => hstep j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one, ← Finset.mul_sum] at h
    exact h
  have hper : popcount (syracuseIter K n₀) = popcount (syracuseIter 0 n₀) := by
    rw [syracuseIter_zero, hcyc]
  have htel := sum_range_shift_eq_of_periodic (f := fun j => popcount (syracuseIter j n₀)) hper
  omega

/-- Accelerated `3x - 1` Syracuse step on positive integers: `stripTwos (3 * n - 1)`. -/
def syrMinusStep (n : ℕ) : ℕ :=
  stripTwos (3 * n - 1)

/-- `k`-th iterate of `syrMinusStep`. -/
def syrMinusIter (k n : ℕ) : ℕ :=
  (syrMinusStep^[k]) n

theorem syrMinusIter_zero (n : ℕ) : syrMinusIter 0 n = n := rfl

theorem syrMinusIter_succ' (k n : ℕ) :
    syrMinusIter (k + 1) n = syrMinusStep (syrMinusIter k n) :=
  Function.iterate_succ_apply' syrMinusStep k n

theorem syrMinusStep_odd {n : ℕ} (hn : 1 ≤ n) : Odd (syrMinusStep n) := by
  have hpos : 0 < 3 * n - 1 := by omega
  have hmod : stripTwos (3 * n - 1) % 2 = 1 := stripTwos_mod_two hpos
  exact Nat.odd_iff.mpr hmod

theorem syrMinusIter_odd {n : ℕ} (hodd : Odd n) (k : ℕ) : Odd (syrMinusIter k n) := by
  induction k with
  | zero => exact hodd
  | succ k ih =>
    rw [syrMinusIter_succ']
    rcases ih with ⟨m, hm⟩
    exact syrMinusStep_odd (by omega)

/-- Exact single-step popcount–carry identity for `3x - 1` on EVERY odd `n`:
`popcount (3 * n - 1) + binCarries (2 * n) (n - 1) + 1 = 2 * popcount n`. -/
theorem popcount_three_mul_sub_one_conservation {n : ℕ} (hodd : Odd n) :
    popcount (3 * n - 1) + binCarries (2 * n) (n - 1) + 1 = 2 * popcount n := by
  rcases hodd with ⟨m, rfl⟩
  have hk := kummer_binCarries (2 * (2 * m + 1)) (2 * m)
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  have hadd : 2 * (2 * m + 1) + 2 * m = 3 * (2 * m + 1) - 1 := by omega
  rw [hadd, popcount_two_mul, popcount_two_mul, popcount_two_mul_add_one] at hk
  rw [hsub, popcount_two_mul_add_one]
  omega

/-- **Theorem 1.3 (Exact `-K` Sign-Flipped Binary-Carry Conservation Law for `3x - 1`)**:
for EVERY odd `3x - 1` `K`-cycle (`syrMinusIter K n₀ = n₀`),
`∑_{j < K} binCarries (2 * n_j) (n_j - 1) + K = ∑_{j < K} popcount n_j` —
the exact opposite `-K` sign flip of Theorem 1.1's `+K`! -/
theorem syrMinus_cycle_binCarries_conservation {n₀ K : ℕ} (hodd : Odd n₀)
    (hcyc : syrMinusIter K n₀ = n₀) :
    (∑ j ∈ Finset.range K, binCarries (2 * syrMinusIter j n₀) (syrMinusIter j n₀ - 1)) + K =
      ∑ j ∈ Finset.range K, popcount (syrMinusIter j n₀) := by
  have hstep : ∀ j : ℕ,
      popcount (syrMinusIter (j + 1) n₀) +
        binCarries (2 * syrMinusIter j n₀) (syrMinusIter j n₀ - 1) + 1 =
      2 * popcount (syrMinusIter j n₀) := by
    intro j
    rw [syrMinusIter_succ', syrMinusStep, popcount_stripTwos]
    exact popcount_three_mul_sub_one_conservation (syrMinusIter_odd hodd j)
  have hsum :
      (∑ j ∈ Finset.range K, popcount (syrMinusIter (j + 1) n₀)) +
        ((∑ j ∈ Finset.range K, binCarries (2 * syrMinusIter j n₀) (syrMinusIter j n₀ - 1)) + K) =
      2 * (∑ j ∈ Finset.range K, popcount (syrMinusIter j n₀)) := by
    have h := Finset.sum_congr (s₁ := Finset.range K) rfl fun j _ => hstep j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one, ← Finset.mul_sum] at h
    omega
  have hper : popcount (syrMinusIter K n₀) = popcount (syrMinusIter 0 n₀) := by
    rw [syrMinusIter_zero, hcyc]
  have htel := sum_range_shift_eq_of_periodic (f := fun j => popcount (syrMinusIter j n₀)) hper
  omega

/-- Explicit `3x - 1` nontrivial cycle witnesses: `{5, 7}` (`K = 2`, `pop = [2, 3]`, carries `= 3 = 5 - 2`)
and `{17, 25, 37, 55, 41, 61, 91}` (`K = 7`, `pop ≤ 5`, carries `= 19 = 26 - 7`). -/
theorem three_x_minus_one_cycle_witnesses :
    syrMinusIter 2 5 = 5 ∧ syrMinusStep 5 = 7 ∧ syrMinusStep 7 = 5 ∧
    syrMinusIter 7 17 = 17 ∧
    syrMinusStep 17 = 25 ∧ syrMinusStep 25 = 37 ∧ syrMinusStep 37 = 55 ∧
    syrMinusStep 55 = 41 ∧ syrMinusStep 41 = 61 ∧ syrMinusStep 61 = 91 ∧ syrMinusStep 91 = 17 := by
  decide

/-- A natural number `n` is `101`-free if its binary expansion contains no `101` substring. -/
def No101 (n : ℕ) : Prop :=
  ∀ j : ℕ, ¬(n.testBit j = true ∧ n.testBit (j + 1) = false ∧ n.testBit (j + 2) = true)

private theorem testBit_two_mul_succ (n j : ℕ) : (2 * n).testBit (j + 1) = n.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

/-- **Theorem 1.4 (4-Line Pointwise `101`-Free Carry Domination)**:
for EVERY `101`-free `n : ℕ` and EVERY bit position `j ≥ 1`,
`(addCarryAt 1 n (j + 1)).val ≤ (n.testBit (j - 1)).toNat`. -/
theorem addCarryAt_le_prev_bit_of_no101 {n : ℕ} (hno : No101 n) :
    ∀ j : ℕ, 1 ≤ j → (addCarryAt 1 n (j + 1)).val ≤ (n.testBit (j - 1)).toNat := by
  intro j hj
  cases hprev : n.testBit (j - 1)
  · -- `n.testBit (j - 1) = false`: show `addCarryAt 1 n (j + 1) = 0`.
    simp only [Bool.toNat_false]
    have h2j : (2 * n).testBit j = false := by
      have hj_eq : j = (j - 1) + 1 := by omega
      rw [hj_eq, testBit_two_mul_succ, hprev]
    have hrec : (addCarryAt 1 n (j + 1)).val =
        ((n.testBit j).toNat + ((2 * n).testBit j).toNat + (addCarryAt 1 n j).val) / 2 := rfl
    rw [hrec, h2j, Bool.toNat_false, add_zero]
    cases hc : (addCarryAt 1 n j).val with
    | zero =>
      cases n.testBit j <;> simp
    | succ c' =>
      have hc_lt := (addCarryAt 1 n j).isLt
      have hc1 : (addCarryAt 1 n j).val = 1 := by omega
      cases hbit : n.testBit j
      · simp only [Bool.toNat_false, zero_add]; omega
      · -- `n.testBit j = true` and `addCarryAt 1 n j = 1` with `n.testBit (j - 1) = false`:
        -- forces `j ≥ 2` and `n.testBit (j - 2) = true`, producing `101`!
        exfalso
        have hj2 : 2 ≤ j := by
          by_contra hlt
          have hj1 : j = 1 := by omega
          subst hj1
          have h0 : (2 * n).testBit 0 = false := by rw [Nat.testBit_zero]; simp
          have hc1_def : (addCarryAt 1 n 1).val =
              ((n.testBit 0).toNat + ((2 * n).testBit 0).toNat + (addCarryAt 1 n 0).val) / 2 := rfl
          have h0f : n.testBit 0 = false := hprev
          rw [hc1_def, h0f, h0] at hc1
          simp [addCarryAt] at hc1
        have hprev_rec : (addCarryAt 1 n j).val =
            ((n.testBit (j - 1)).toNat + ((2 * n).testBit (j - 1)).toNat +
              (addCarryAt 1 n (j - 1)).val) / 2 := by
          have hj_eq : j = (j - 1) + 1 := by omega
          conv_lhs => rw [hj_eq]
          rfl
        have h2prev : (2 * n).testBit (j - 1) = n.testBit (j - 2) := by
          have hj_eq : j - 1 = (j - 2) + 1 := by omega
          rw [hj_eq, testBit_two_mul_succ]
        rw [hprev_rec, hprev, h2prev, Bool.toNat_false, zero_add] at hc1
        have hcprev_lt := (addCarryAt 1 n (j - 1)).isLt
        have hjm2 : n.testBit (j - 2) = true := by
          cases h : n.testBit (j - 2)
          · rw [h] at hc1; simp only [Bool.toNat_false, zero_add] at hc1; omega
          · rfl
        have hj1_eq : (j - 2) + 1 = j - 1 := by omega
        have hj2_eq : (j - 2) + 2 = j := by omega
        exact hno (j - 2) ⟨hjm2, by rw [hj1_eq]; exact hprev, by rw [hj2_eq]; exact hbit⟩
  · -- `n.testBit (j - 1) = true`: RHS = 1 ≥ val.
    have := (addCarryAt 1 n (j + 1)).isLt
    simp only [Bool.toNat_true]
    omega

/-- **Theorem 1.5 (Universal `101`-Free Non-Decreasing Popcount Law for `3x + 1`)**:
for EVERY `101`-free `n : ℕ`, `addCarriesFull 1 n ≤ popcount n + 1`, hence
`popcount n ≤ popcount (3 * n + 1)` and `popcount n ≤ popcount (syracuseStep n)` ALWAYS! -/
theorem popcount_syracuseStep_ge_of_no101 {n : ℕ} (hno : No101 n) :
    addCarriesFull 1 n ≤ popcount n + 1 ∧
    popcount n ≤ popcount (3 * n + 1) ∧
    popcount n ≤ popcount (syracuseStep n) := by
  set K := Nat.log 2 (3 * n + 1) + 1
  have hK_pos : 1 ≤ K := by omega
  have h3n_lt : 3 * n + 1 < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) (3 * n + 1)
  have hn_lt : n < 2 ^ K := by omega
  have hadd_eq : addCarriesFull 1 n = ∑ j ∈ Finset.range K, (addCarryAt 1 n (j + 1)).val := rfl
  have hadd_le : addCarriesFull 1 n ≤ popcount n + 1 := by
    rw [hadd_eq]
    have hK_split : K = (K - 1) + 1 := by omega
    rw [hK_split, Finset.sum_range_succ']
    have h0_le : (addCarryAt 1 n 1).val ≤ 1 := by have := (addCarryAt 1 n 1).isLt; omega
    have hrest_le :
        ∑ j ∈ Finset.range (K - 1), (addCarryAt 1 n (j + 1 + 1)).val ≤
          ∑ j ∈ Finset.range (K - 1), (n.testBit j).toNat := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hdom := addCarryAt_le_prev_bit_of_no101 hno (j + 1) (by omega)
      simpa using hdom
    have hsub_le : ∑ j ∈ Finset.range (K - 1), (n.testBit j).toNat ≤ popcount n := by
      rw [popcount_eq_sum_range hn_lt]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    omega
  have hcons := popcount_add_addCarriesFull 1 n
  dsimp only [Fin.val_one] at hcons
  have hsyr := popcount_syracuseStep n
  exact ⟨hadd_le, by omega, by omega⟩

/-- **Sharp `+1` vs `-1` Separation Witness**: `7 = 111₂` IS `101`-free, yet under `3x - 1`,
`syrMinusStep 7 = 5 = 101₂` strictly drops popcount (`popcount 5 = 2 < 3 = popcount 7`),
directly contrasting with Theorem 1.5! -/
theorem three_x_minus_one_no101_popcount_drop_witness :
    No101 7 ∧ syrMinusStep 7 = 5 ∧ popcount (syrMinusStep 7) < popcount 7 := by
  refine ⟨?_, by decide, by decide⟩
  intro j ⟨h0, h1, h2⟩
  have hlt : j + 2 < 3 := by
    by_contra hge
    have hfalse : (7 : ℕ).testBit (j + 2) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 8 ≤ 2 ^ (j + 2) := by
        calc (8 : ℕ) = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hdiv : 7 / 2 ^ (j + 2) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv]; decide
    rw [hfalse] at h2; cases h2
  have hj0 : j = 0 := by omega
  subst hj0
  exact absurd h1 (by decide)

private theorem testBit_add_two_pow_mul {a b k j : ℕ} (ha : a < 2 ^ k) (hj : j < k) :
    (a + 2 ^ k * b).testBit j = a.testBit j := by
  have h1 : (a + 2 ^ k * b) % 2 ^ k = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 := Nat.testBit_mod_two_pow (a + 2 ^ k * b) k j
  simp only [hj, decide_true, Bool.true_and, h1] at h2
  exact h2.symm

/-- Every `101`-free `n ≡ 3 (mod 4)` produces a `101` substring in `syracuseStep n` in ONE step! -/
theorem not_no101_syracuseStep_of_no101_mod4_eq3 {n : ℕ} (hno : No101 n) (hmod4 : n % 4 = 3) :
    ¬ No101 (syracuseStep n) := by
  -- Let `k` be the smallest bit position where `n.testBit k = false`.
  have hex : ∃ k : ℕ, n.testBit k = false := by
    refine ⟨Nat.log 2 n + 1, ?_⟩
    rw [Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide) n)]
    decide
  classical
  let k := Nat.find hex
  have hk_false : n.testBit k = false := Nat.find_spec hex
  have hk_lt : ∀ i < k, n.testBit i = true := by
    intro i hi
    have hnf := Nat.find_min hex hi
    cases h : n.testBit i
    · exact absurd h hnf
    · rfl
  have hk0 : n.testBit 0 = true := by
    rw [Nat.testBit_zero]; simp [show n % 2 = 1 by omega]
  have hk1 : n.testBit 1 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]; simp [show (n / 2) % 2 = 1 by omega]
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have : k = 0 ∨ k = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, hk0] at hk_false; cases hk_false
    · rw [h1, hk1] at hk_false; cases hk_false
  -- Since `n.testBit (k - 1) = true`, `n.testBit k = false`, and `No101 n`, `n.testBit (k + 1) = false`!
  have hk1_false : n.testBit (k + 1) = false := by
    cases h : n.testBit (k + 1)
    · rfl
    · exfalso
      have hkm1 : n.testBit (k - 1) = true := hk_lt (k - 1) (by omega)
      have heq1 : (k - 1) + 1 = k := by omega
      have heq2 : (k - 1) + 2 = k + 1 := by omega
      exact hno (k - 1) ⟨hkm1, by rw [heq1]; exact hk_false, by rw [heq2]; exact h⟩
  -- Hence `n % 2^(k + 2) = 2^k - 1`.
  have hmod_k : n % 2 ^ k = 2 ^ k - 1 := by
    have hrec : ∀ m ≤ k, n % 2 ^ m = 2 ^ m - 1 := by
      intro m hm
      induction m with
      | zero => simp [Nat.mod_one]
      | succ m ih =>
        have hbit : (n / 2 ^ m) % 2 = 1 := by
          have ht := hk_lt m (by omega)
          rw [Nat.testBit_eq_decide_div_mod_eq] at ht
          simpa using ht
        have hstep : n % 2 ^ (m + 1) = n % 2 ^ m + ((n / 2 ^ m) % 2) * 2 ^ m := by
          rw [pow_succ, Nat.mod_mul]; ring
        rw [hstep, ih (by omega), hbit, one_mul, pow_succ']
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        omega
    exact hrec k le_rfl
  have hmod_k1 : n % 2 ^ (k + 1) = 2 ^ k - 1 := by
    have hbit : (n / 2 ^ k) % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hk_false
      have : (n / 2 ^ k) % 2 ≠ 1 := by simpa using hk_false
      omega
    have hstep : n % 2 ^ (k + 1) = n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k := by
      rw [pow_succ, Nat.mod_mul]; ring
    rw [hstep, hmod_k, hbit]; simp
  have hmod_k2 : n % 2 ^ (k + 2) = 2 ^ k - 1 := by
    have hbit : (n / 2 ^ (k + 1)) % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hk1_false
      have : (n / 2 ^ (k + 1)) % 2 ≠ 1 := by simpa using hk1_false
      omega
    have hstep : n % 2 ^ (k + 2) = n % 2 ^ (k + 1) + ((n / 2 ^ (k + 1)) % 2) * 2 ^ (k + 1) := by
      rw [pow_succ, Nat.mod_mul]; ring
    rw [hstep, hmod_k1, hbit]; simp
  set q := n / 2 ^ (k + 2)
  have hn_eq : n = (2 ^ k - 1) + 2 ^ (k + 2) * q := by
    have hd : 2 ^ (k + 2) * q + n % 2 ^ (k + 2) = n := Nat.div_add_mod n (2 ^ (k + 2))
    rw [hmod_k2] at hd
    omega
  -- Compute `syracuseStep n = (3 * n + 1) / 2 = (2^k + 2^(k-1) - 1) + 2^(k+1) * (3*q)`.
  have hsyr_eq : syracuseStep n = (2 ^ k + 2 ^ (k - 1) - 1) + 2 ^ (k + 1) * (3 * q) := by
    have hpowk : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hpowk1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hpowk2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
    have h3n : 3 * n + 1 = 2 * ((2 ^ k + 2 ^ (k - 1) - 1) + 2 ^ (k + 1) * (3 * q)) := by
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
      have hq3 : 3 * (2 ^ (k + 2) * q) = 2 * (2 ^ (k + 1) * (3 * q)) := by rw [hpowk2]; ring
      rw [hn_eq, mul_add, hq3, hpowk]; omega
    have hodd_rhs : ((2 ^ k + 2 ^ (k - 1) - 1) + 2 ^ (k + 1) * (3 * q)) % 2 = 1 := by
      have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      have h2km1 : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
      have h2k1 : 2 ∣ 2 ^ (k + 1) * (3 * q) := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      rcases h2k with ⟨u, hu⟩; rcases h2km1 with ⟨v, hv⟩; rcases h2k1 with ⟨w, hw⟩
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
      omega
    unfold syracuseStep
    rw [h3n, stripTwos_even (by omega) (by omega), Nat.mul_div_cancel_left _ (by decide),
        stripTwos_odd_self hodd_rhs]
  -- Now bits `(k - 2, k - 1, k)` of `syracuseStep n` are `(true, false, true)`!
  intro hno_syr
  set A := 2 ^ k + 2 ^ (k - 1) - 1
  have hA_lt : A < 2 ^ (k + 1) := by
    have hpowk : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hpowk1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
    omega
  have hb0 : (syracuseStep n).testBit (k - 2) = true := by
    rw [hsyr_eq, testBit_add_two_pow_mul hA_lt (by omega), Nat.testBit_eq_decide_div_mod_eq]
    have h1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    have h2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
      have hk_eq : (k - 1) + 1 = k := by omega
      calc 2 ^ k = 2 ^ ((k - 1) + 1) := by rw [hk_eq]
        _ = 2 * 2 ^ (k - 1) := pow_succ' 2 (k - 1)
        _ = 2 * (2 * 2 ^ (k - 2)) := by rw [h1]
        _ = 4 * 2 ^ (k - 2) := by ring
    have hpos : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow (k - 2) 2 (by decide)
    have hA_div : A / 2 ^ (k - 2) = 5 := by
      have hA_val : A = 2 ^ (k - 2) * 5 + (2 ^ (k - 2) - 1) := by omega
      rw [hA_val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [hA_div]; decide
  have hb1 : (syracuseStep n).testBit (k - 1) = false := by
    rw [hsyr_eq, testBit_add_two_pow_mul hA_lt (by omega), Nat.testBit_eq_decide_div_mod_eq]
    have hpowk : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
    have hA_div : A / 2 ^ (k - 1) = 2 := by
      have hA_val : A = 2 ^ (k - 1) * 2 + (2 ^ (k - 1) - 1) := by omega
      rw [hA_val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [hA_div]; decide
  have hb2 : (syracuseStep n).testBit k = true := by
    rw [hsyr_eq, testBit_add_two_pow_mul hA_lt (by omega), Nat.testBit_eq_decide_div_mod_eq]
    have hpowk : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
    have hA_div : A / 2 ^ k = 1 := by
      have hA_val : A = 2 ^ k * 1 + (2 ^ (k - 1) - 1) := by omega
      rw [hA_val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [hA_div]; decide
  have heq1 : (k - 2) + 1 = k - 1 := by omega
  have heq2 : (k - 2) + 2 = k := by omega
  exact hno_syr (k - 2) ⟨hb0, by rw [heq1]; exact hb1, by rw [heq2]; exact hb2⟩

/-- Every nontrivial odd `3x + 1` cycle (`n₀ > 1, K ≥ 1`) contains an element `≡ 3 (mod 4)`. -/
theorem exists_mod4_eq3_on_nontrivial_cycle {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, syracuseIter j n₀ % 4 = 3 := by
  by_contra hall
  push Not at hall
  have hlt_step : ∀ j < K, syracuseIter (j + 1) n₀ < syracuseIter j n₀ := by
    intro j hj
    have hodd_j : syracuseIter j n₀ % 2 = 1 := syracuseIter_mod_two (Nat.odd_iff.mp hodd) j
    have hne3 : syracuseIter j n₀ % 4 ≠ 3 := hall j hj
    have hmod4 : syracuseIter j n₀ % 4 = 1 := by omega
    have hgt1 : 1 < syracuseIter j n₀ := by
      by_contra hle
      have heq1 : syracuseIter j n₀ = 1 := by omega
      have h1fix : ∀ t, syracuseIter t 1 = 1 := by
        intro t; induction t with
        | zero => rfl
        | succ t ih => rw [syracuseIter_succ', ih]; decide
      have hback : syracuseIter (K - j) (syracuseIter j n₀) = n₀ := by
        rw [← syracuseIter_add, Nat.sub_add_cancel (le_of_lt hj), hcyc]
      rw [heq1, h1fix] at hback; omega
    rw [syracuseIter_succ']
    have h4dvd : 4 ∣ 3 * syracuseIter j n₀ + 1 := by omega
    have hmul := twoVal_mul_stripTwos (3 * syracuseIter j n₀ + 1)
    have hv_ge2 : 2 ≤ twoVal (3 * syracuseIter j n₀ + 1) := by
      have hne0 : 3 * syracuseIter j n₀ + 1 ≠ 0 := by omega
      have h1 : (3 * syracuseIter j n₀ + 1) % 2 = 0 := by omega
      have h2 : ((3 * syracuseIter j n₀ + 1) / 2) % 2 = 0 := by omega
      rw [twoVal_even hne0 h1, twoVal_even (by omega) h2]; omega
    have h4le : 4 ≤ 2 ^ twoVal (3 * syracuseIter j n₀ + 1) := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ twoVal (3 * syracuseIter j n₀ + 1) := Nat.pow_le_pow_right (by decide) hv_ge2
    unfold syracuseStep
    nlinarith
  have hdec : ∀ t ≤ K, t = 0 ∨ syracuseIter t n₀ < n₀ := by
    intro t ht
    induction t with
    | zero => left; rfl
    | succ t ih =>
      right
      have hstep := hlt_step t (by omega)
      rcases ih (by omega) with rfl | hlt
      · simpa [syracuseIter_zero] using hstep
      · omega
  rcases hdec K le_rfl with h0 | hlt
  · omega
  · rw [hcyc] at hlt; omega

/-- **Theorem 1.6 (Zero-Enumeration All-`K` `101`-Free Cycle Obstruction)**:
NO nontrivial positive odd `3x + 1` cycle (`n₀ > 1`, arbitrary odd period `K ≥ 1`) can consist
solely of `101`-free integers (`∀ j, No101 (syracuseIter j n₀)` is IMPOSSIBLE!). -/
theorem no_nontrivial_101_free_cycle {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀)
    (hno : ∀ j : ℕ, No101 (syracuseIter j n₀)) : False := by
  rcases exists_mod4_eq3_on_nontrivial_cycle hn hodd hK hcyc with ⟨j, _, hj3⟩
  have hnext := hno (j + 1)
  rw [syracuseIter_succ'] at hnext
  exact not_no101_syracuseStep_of_no101_mod4_eq3 (hno j) hj3 hnext

end BinaryCarryAndNo101

/-!
## §2. Signed-Digit NAF (`nafWeight`) & `1`-Runs (`runs1`) Universal `ℤ`-Gap-Decoupling Engine
-/

section SignedDigitNAF

/-- Fuel-bounded canonical Non-Adjacent Form (signed-digit `{-1, 0, +1}`) weight. -/
def nafWeightAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0
    else if n % 2 = 0 then nafWeightAux fuel (n / 2)
    else if n % 4 = 3 then 1 + nafWeightAux fuel ((n + 1) / 4)
    else 1 + nafWeightAux fuel (n / 4)

/-- Canonical NAF (Non-Adjacent Form, minimal signed-digit `{-1, 0, +1}` Hamming weight) of `n : ℕ`. -/
def nafWeight (n : ℕ) : ℕ :=
  nafWeightAux (n + 1) n

/-- Exact count of maximal `1`-bit runs in the binary expansion of `n` (number of `1 → 0`
transitions scanning LSB to MSB, i.e., `n.testBit j = true` and `n.testBit (j + 1) = false`). -/
def bitRuns1 (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (Nat.log 2 n + 1),
    if n.testBit j = true ∧ n.testBit (j + 1) = false then 1 else 0

private theorem nafWeightAux_eq_of_lt_two_pow :
    ∀ {f₁ f₂ n : ℕ}, n < 2 ^ f₁ → n < 2 ^ f₂ →
      nafWeightAux f₁ n = nafWeightAux f₂ n := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ n h1 h2
    have hn0 : n = 0 := by simp at h1; omega
    subst hn0; cases f₂ <;> simp [nafWeightAux]
  | succ f₁ ih =>
    intro f₂ n h1 h2
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by simp at h2; omega
      subst hn0; simp [nafWeightAux]
    | succ f₂ =>
      simp only [nafWeightAux]
      split_ifs with h0 hev h3
      · rfl
      · exact ih (by rw [pow_succ'] at h1; omega) (by rw [pow_succ'] at h2; omega)
      · congr 1
        have hlt1 : (n + 1) / 4 < 2 ^ f₁ := by
          rw [pow_succ'] at h1
          have : 1 ≤ 2 ^ f₁ := Nat.one_le_pow f₁ 2 (by decide)
          omega
        have hlt2 : (n + 1) / 4 < 2 ^ f₂ := by
          rw [pow_succ'] at h2
          have : 1 ≤ 2 ^ f₂ := Nat.one_le_pow f₂ 2 (by decide)
          omega
        exact ih hlt1 hlt2
      · congr 1
        exact ih (by rw [pow_succ'] at h1; omega) (by rw [pow_succ'] at h2; omega)

theorem nafWeight_eq_aux_of_lt_two_pow {f n : ℕ} (h : n < 2 ^ f) :
    nafWeight n = nafWeightAux f n := by
  unfold nafWeight
  have hn : n < 2 ^ (n + 1) := lt_trans (Nat.lt_two_pow_self (n := n))
    (Nat.pow_lt_pow_right (by decide) (by omega))
  exact nafWeightAux_eq_of_lt_two_pow hn h

theorem nafWeight_zero : nafWeight 0 = 0 := rfl

theorem nafWeight_one : nafWeight 1 = 1 := rfl

theorem nafWeight_pos_iff {n : ℕ} : 0 < nafWeight n ↔ 0 < n := by
  have hpos : ∀ m : ℕ, 0 < m → 0 < nafWeight m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hlt : m < 2 ^ (m + 1) := lt_trans (Nat.lt_two_pow_self (n := m))
        (Nat.pow_lt_pow_right (by decide) (by omega))
      rw [nafWeight_eq_aux_of_lt_two_pow hlt]
      simp only [nafWeightAux, show m ≠ 0 by omega, ↓reduceIte]
      split_ifs with hev h3
      · have hd_lt : m / 2 < 2 ^ m := by rw [pow_succ'] at hlt; omega
        rw [← nafWeight_eq_aux_of_lt_two_pow hd_lt]
        exact ih (m / 2) (by omega) (by omega)
      · omega
      · omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [nafWeight_zero]
  · exact ⟨fun _ => hn, fun _ => hpos n hn⟩

theorem nafWeight_two_mul (n : ℕ) : nafWeight (2 * n) = nafWeight n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · have hlt : 2 * n < 2 ^ (2 * n + 1) := lt_trans (Nat.lt_two_pow_self (n := 2 * n))
      (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [nafWeight_eq_aux_of_lt_two_pow hlt]
    simp only [nafWeightAux, show 2 * n ≠ 0 by omega, show (2 * n) % 2 = 0 by omega, ↓reduceIte,
        Nat.mul_div_cancel_left n (by decide : 0 < 2)]
    exact (nafWeight_eq_aux_of_lt_two_pow (by rw [pow_succ'] at hlt; omega)).symm

theorem nafWeight_two_pow_mul (k n : ℕ) : nafWeight (2 ^ k * n) = nafWeight n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, nafWeight_two_mul, ih]

theorem nafWeight_mod4_eq1 {n : ℕ} (h : n % 4 = 1) :
    nafWeight n = 1 + nafWeight (n / 4) := by
  have hlt : n < 2 ^ (n + 1) := lt_trans (Nat.lt_two_pow_self (n := n))
    (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [nafWeight_eq_aux_of_lt_two_pow hlt]
  simp only [nafWeightAux, show n ≠ 0 by omega, show n % 2 ≠ 0 by omega, show n % 4 ≠ 3 by omega,
      ↓reduceIte]
  rw [← nafWeight_eq_aux_of_lt_two_pow (by rw [pow_succ'] at hlt; omega)]

theorem nafWeight_mod4_eq3 {n : ℕ} (h : n % 4 = 3) :
    nafWeight n = 1 + nafWeight ((n + 1) / 4) := by
  have hlt : n < 2 ^ (n + 1) := lt_trans (Nat.lt_two_pow_self (n := n))
    (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [nafWeight_eq_aux_of_lt_two_pow hlt]
  simp only [nafWeightAux, show n ≠ 0 by omega, show n % 2 ≠ 0 by omega, h, ↓reduceIte]
  have hlt' : (n + 1) / 4 < 2 ^ n := by
    rw [pow_succ'] at hlt
    have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega
  rw [nafWeight_eq_aux_of_lt_two_pow hlt']

/-- `nafWeight n ≤ popcount n` for EVERY `n : ℕ` (signed digits never exceed binary Hamming weight!). -/
theorem nafWeight_le_popcount (n : ℕ) : nafWeight n ≤ popcount n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [nafWeight_zero, popcount_zero]
    · by_cases hev : n % 2 = 0
      · have h2 : n = 2 * (n / 2) := by omega
        conv_lhs => rw [h2, nafWeight_two_mul]
        conv_rhs => rw [h2, popcount_two_mul]
        exact ih (n / 2) (by omega)
      · have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
        rcases hmod4 with h1 | h3
        · rw [nafWeight_mod4_eq1 h1]
          have h4 : n = 2 * (2 * (n / 4)) + 1 := by omega
          conv_rhs => rw [h4, popcount_two_mul_add_one, popcount_two_mul]
          have := ih (n / 4) (by omega)
          omega
        · rw [nafWeight_mod4_eq3 h3]
          have hsucc := popcount_succ_add_multiplicity n
          have h4dvd : 2 ^ 2 ∣ (n + 1) := by omega
          have hm2 : 2 ≤ multiplicity 2 (n + 1) := by
            let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
            exact (multiplicity_dvd_iff_le (Nat.succ_ne_zero n)).mp h4dvd
          have hpop_div4 : popcount ((n + 1) / 4) = popcount (n + 1) := by
            have h4 : n + 1 = 2 ^ 2 * ((n + 1) / 4) := by omega
            conv_rhs => rw [h4, popcount_two_pow_mul]
          have := ih ((n + 1) / 4) (by omega)
          omega

/-- `bitRuns1` satisfies exact base-2 shift recurrences. -/
private theorem bitRuns1_eq_sum_range {n K : ℕ} (hK : n < 2 ^ K) :
    bitRuns1 n =
      ∑ j ∈ Finset.range K, if n.testBit j = true ∧ n.testBit (j + 1) = false then 1 else 0 := by
  have hzero : ∀ j : ℕ, 2 ^ j > n →
      (if n.testBit j = true ∧ n.testBit (j + 1) = false then 1 else 0) = 0 := by
    intro j hj
    have hf : n.testBit j = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hj]; decide
    simp [hf]
  have hgrow : ∀ M N : ℕ, M ≤ N → n < 2 ^ M →
      (∑ j ∈ Finset.range M, if n.testBit j = true ∧ n.testBit (j + 1) = false then 1 else 0) =
      (∑ j ∈ Finset.range N, if n.testBit j = true ∧ n.testBit (j + 1) = false then 1 else 0) := by
    intro M N hMN hM
    induction N, hMN using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [Finset.sum_range_succ, ← ih,
          hzero k (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) hk)), add_zero]
  unfold bitRuns1
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have hM : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    rcases le_total (Nat.log 2 n + 1) K with hle | hge
    · exact hgrow _ _ hle hM
    · exact (hgrow _ _ hge hK).symm

theorem bitRuns1_zero : bitRuns1 0 = 0 := by simp [bitRuns1]

theorem bitRuns1_two_mul (n : ℕ) : bitRuns1 (2 * n) = bitRuns1 n := by
  set K := Nat.log 2 n + 2
  have hn : n < 2 ^ (K - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · exact Nat.pow_pos (by decide)
    · exact Nat.lt_pow_succ_log_self (by decide) n
  have h2n : 2 * n < 2 ^ K := by rw [show K = (K - 1) + 1 by omega, pow_succ']; omega
  rw [bitRuns1_eq_sum_range h2n, bitRuns1_eq_sum_range hn, show K = (K - 1) + 1 by omega,
      Finset.sum_range_succ']
  have h0 : (2 * n).testBit 0 = false := by rw [Nat.testBit_zero]; simp
  simp only [h0, Bool.false_eq_true, false_and, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [testBit_two_mul_succ, testBit_two_mul_succ]

theorem bitRuns1_two_pow_mul (k n : ℕ) : bitRuns1 (2 ^ k * n) = bitRuns1 n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, bitRuns1_two_mul, ih]

private theorem bitRuns1_two_mul_add_one (n : ℕ) :
    bitRuns1 (2 * n + 1) = bitRuns1 n + if n % 2 = 0 then 1 else 0 := by
  set K := Nat.log 2 n + 2
  have hn : n < 2 ^ (K - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · exact Nat.pow_pos (by decide)
    · exact Nat.lt_pow_succ_log_self (by decide) n
  have h2n : 2 * n + 1 < 2 ^ K := by rw [show K = (K - 1) + 1 by omega, pow_succ']; omega
  rw [bitRuns1_eq_sum_range h2n, bitRuns1_eq_sum_range hn, show K = (K - 1) + 1 by omega,
      Finset.sum_range_succ']
  have hbit : ∀ j : ℕ, (2 * n + 1).testBit (j + 1) = n.testBit j := by
    intro j
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_succ',
        ← Nat.div_div_eq_div_mul, show (2 * n + 1) / 2 = n by omega]
  have h0 : (2 * n + 1).testBit 0 = true := by rw [Nat.testBit_zero]; simp
  have h1 : (2 * n + 1).testBit 1 = n.testBit 0 := hbit 0
  have hterm :
      (∑ j ∈ Finset.range (K - 1),
        if (2 * n + 1).testBit (j + 1) = true ∧ (2 * n + 1).testBit (j + 1 + 1) = false then 1 else 0) =
      ∑ j ∈ Finset.range (K - 1), if n.testBit j = true ∧ n.testBit (j + 1) = false then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ => by rw [hbit, hbit]
  rw [hterm, h0, h1, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm]

/-- **Exact Bridge `nafWeight n ≤ 2 * bitRuns1 n`**: every maximal `1`-run contributes at most `2`
signed NAF digits (`+2^b - 2^a`)! -/
theorem nafWeight_le_two_mul_bitRuns1 (n : ℕ) : nafWeight n ≤ 2 * bitRuns1 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [nafWeight_zero, bitRuns1_zero]
    · by_cases hev : n % 2 = 0
      · have h2 : n = 2 * (n / 2) := by omega
        conv_lhs => rw [h2, nafWeight_two_mul]
        conv_rhs => rw [h2, bitRuns1_two_mul]
        exact ih (n / 2) (by omega)
      · have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
        rcases hmod4 with h1 | h3
        · -- `n = 4 * m + 1`: `bitRuns1 n = bitRuns1 m + 1`, `nafWeight n = 1 + nafWeight m`.
          rw [nafWeight_mod4_eq1 h1]
          have h4 : n = 2 * (2 * (n / 4)) + 1 := by omega
          conv_rhs => rw [h4, bitRuns1_two_mul_add_one]
          simp only [show (2 * (n / 4)) % 2 = 0 by omega, ↓reduceIte, bitRuns1_two_mul]
          have := ih (n / 4) (by omega)
          omega
        · -- `n = ...011...1` (trailing `1`-run of length `k ≥ 2`): `n + 1 = 2^k * m` with `m` odd.
          -- Better: strip trailing `1`-run! `bitRuns1 (n + 1) ≤ bitRuns1 n`, and if `m` even (`k ≥ 2`),
          -- `bitRuns1 (2 * t + 1) = bitRuns1 t` when `t` odd!
          -- Specifically, write `n = (2^k - 1) + 2^(k + 1) * q` where `k = twoVal (n + 1) ≥ 2`!
          have hmul := twoVal_mul_stripTwos (n + 1)
          set k := twoVal (n + 1)
          set r := stripTwos (n + 1)
          have hr_odd : r % 2 = 1 := stripTwos_mod_two (by omega)
          have hk_ge2 : 2 ≤ k := by
            have h1 : (n + 1) % 2 = 0 := by omega
            have h2 : ((n + 1) / 2) % 2 = 0 := by omega
            change 2 ≤ twoVal (n + 1)
            rw [twoVal_even (by omega) h1, twoVal_even (by omega) h2]; omega
          -- `n + 1 = 2^k * r` with `r = 2 * q + 1`, so `n = (2^k - 1) + 2^(k + 1) * q`.
          set q := r / 2
          have hr_eq : r = 2 * q + 1 := by omega
          have hn_eq : n = (2 ^ k - 1) + 2 ^ (k + 1) * q := by
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
            have hmul' : 2 ^ (k + 1) * q + 2 ^ k = n + 1 := by
              rw [← hmul, hr_eq, pow_succ]; ring
            omega
          -- Compute `nafWeight n`: `nafWeight n = 1 + nafWeight ((n + 1) / 4) = 1 + nafWeight r`!
          have hnaf_n : nafWeight n = 1 + nafWeight r := by
            rw [nafWeight_mod4_eq3 h3]
            have hdiv4 : (n + 1) / 4 = 2 ^ (k - 2) * r := by
              have h4 : 2 ^ k = 4 * 2 ^ (k - 2) := by
                have hk2 : (k - 2) + 2 = k := by omega
                calc 2 ^ k = 2 ^ ((k - 2) + 2) := by rw [hk2]
                  _ = 2 ^ (k - 2) * 2 ^ 2 := pow_add 2 (k - 2) 2
                  _ = 4 * 2 ^ (k - 2) := by ring
              rw [← hmul, h4, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
            rw [hdiv4, nafWeight_two_pow_mul]
          -- Compute `nafWeight r`: since `r = 2 * q + 1`, `nafWeight r ≤ 1 + nafWeight q`!
          -- Wait: if `q` is odd (`r % 4 = 3`), `nafWeight r` might carry into `q + 1`, so instead
          -- show `bitRuns1 n = 1 + bitRuns1 q` AND `bitRuns1 r ≤ 1 + bitRuns1 q`!
          -- Even cleaner: `r = 2 * q + 1` has `bitRuns1 r = bitRuns1 q + (if q % 2 = 0 then 1 else 0) ≤ bitRuns1 q + 1`,
          -- AND `bitRuns1 n = 1 + bitRuns1 q`! Wait: if `r % 4 = 1`, `q` is even so `bitRuns1 r = bitRuns1 q + 1 = bitRuns1 n`,
          -- which doesn't decrease `bitRuns1`; instead `nafWeight r = 1 + nafWeight (q / 2)`!
          -- Compute `bitRuns1 n = 1 + bitRuns1 q` directly via `bitRuns1_two_mul_add_one`!
          have hbr_n : bitRuns1 n = 1 + bitRuns1 q := by
            have hstrip : ∀ m t : ℕ, 1 ≤ m →
                bitRuns1 ((2 ^ m - 1) + 2 ^ (m + 1) * t) = 1 + bitRuns1 t := by
              intro m
              induction m with
              | zero => intro _ h; omega
              | succ m ihm =>
                intro t _
                cases m with
                | zero =>
                  have heq : (2 ^ 1 - 1) + 2 ^ 2 * t = 2 * (2 * t) + 1 := by omega
                  rw [heq, bitRuns1_two_mul_add_one]
                  simp [bitRuns1_two_mul, add_comm]
                | succ m =>
                  have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
                  have heq : (2 ^ (m + 2) - 1) + 2 ^ (m + 3) * t =
                      2 * ((2 ^ (m + 1) - 1) + 2 ^ (m + 2) * t) + 1 := by
                    have hp1 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
                    have hp2 : 2 ^ (m + 3) * t = 2 * (2 ^ (m + 2) * t) := by rw [pow_succ' 2 (m + 2)]; ring
                    omega
                  have hodd_in : ((2 ^ (m + 1) - 1) + 2 ^ (m + 2) * t) % 2 = 1 := by
                    have h2a : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (by omega)
                    have h2b : 2 ∣ 2 ^ (m + 2) * t := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) t
                    rcases h2a with ⟨u, hu⟩; rcases h2b with ⟨v, hv⟩; omega
                  rw [heq, bitRuns1_two_mul_add_one]
                  simp only [show ((2 ^ (m + 1) - 1) + 2 ^ (m + 2) * t) % 2 ≠ 0 by omega,
                      ↓reduceIte, add_zero]
                  exact ihm t (by omega)
            rw [hn_eq]
            exact hstrip k q (by omega)
          -- Now relate `nafWeight r` to `2 * bitRuns1 q + 1`!
          -- Case `q % 2 = 0`: `r = 2 * q + 1 ≡ 1 (mod 4)`, so `nafWeight r = 1 + nafWeight (q / 2)`
          -- and `bitRuns1 (q / 2) = bitRuns1 q`, so `nafWeight n = 2 + nafWeight (q / 2) ≤ 2 + 2 * bitRuns1 q = 2 * bitRuns1 n`!
          -- Case `q % 2 = 1`: `bitRuns1 r = bitRuns1 q` (since `q % 2 ≠ 0`!), and `r < n` (since `k ≥ 2`),
          -- so by IH `nafWeight r ≤ 2 * bitRuns1 r = 2 * bitRuns1 q`, hence `nafWeight n = 1 + nafWeight r ≤ 2 * bitRuns1 n`!
          have hr_lt : r < n := by
            have h4 : 4 ≤ 2 ^ k := by
              calc (4 : ℕ) = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge2
            nlinarith
          rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
          · have hr1 : r % 4 = 1 := by omega
            have hnaf_r : nafWeight r = 1 + nafWeight (q / 2) := by
              rw [nafWeight_mod4_eq1 hr1, show r / 4 = q / 2 by omega]
            have hq_eq : q = 2 * (q / 2) := by omega
            have hbr_q : bitRuns1 (q / 2) = bitRuns1 q := by
              conv_rhs => rw [hq_eq, bitRuns1_two_mul]
            have hih := ih (q / 2) (by omega)
            omega
          · have hbr_r : bitRuns1 r = bitRuns1 q := by
              rw [hr_eq, bitRuns1_two_mul_add_one]
              simp [hq1]
            have hih := ih r hr_lt
            omega

/-- **Theorem 2.1 (Exact Signed NAF Additivity — 25-Line List-Free Strong Induction on `s`)**:
for ALL `s : ℕ`, ALL `X : ℤ` (positive, zero, OR negative!), and ALL `Y : ℕ`:
if `3 * X.natAbs ≤ 2 ^ s`, then
`nafWeight (X + (2 ^ s : ℤ) * Y).natAbs = nafWeight X.natAbs + nafWeight Y`. -/
theorem nafWeight_signed_add :
    ∀ (s : ℕ) (X : ℤ) (Y : ℕ), 3 * X.natAbs ≤ 2 ^ s →
      nafWeight (X + (2 ^ s : ℤ) * Y).natAbs = nafWeight X.natAbs + nafWeight Y := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro X Y hX
    rcases Nat.eq_zero_or_pos Y with rfl | hY
    · simp [nafWeight_zero]
    · by_cases hX0 : X = 0
      · subst hX0
        have hnat : ((0 : ℤ) + (2 ^ s : ℤ) * (Y : ℤ)).natAbs = 2 ^ s * Y := by
          have : (0 : ℤ) + (2 ^ s : ℤ) * (Y : ℤ) = ((2 ^ s * Y : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.natAbs_natCast]
        rw [hnat, nafWeight_two_pow_mul]; simp [nafWeight_zero]
      · have hXa_pos : 1 ≤ X.natAbs := Int.natAbs_pos.mpr hX0
        have hs2 : 2 ≤ s := by
          by_contra hlt
          have : s = 0 ∨ s = 1 := by omega
          rcases this with rfl | rfl <;> norm_num at hX <;> omega
        have hpos_sum : 0 < X + (2 ^ s : ℤ) * Y := by
          have h1 : (X.natAbs : ℤ) < (2 ^ s : ℤ) := by
            have : X.natAbs < 2 ^ s := by omega
            exact_mod_cast this
          have h2 : (2 ^ s : ℤ) ≤ (2 ^ s : ℤ) * Y := by
            have : (1 : ℤ) ≤ (Y : ℤ) := by exact_mod_cast hY
            nlinarith [show (0 : ℤ) < (2 ^ s : ℤ) by positivity]
          have h3 : -(X.natAbs : ℤ) ≤ X := by rcases Int.natAbs_eq X with h | h <;> omega
          omega
        -- Split on `X % 2` (`X` even vs `X % 4 = 1` vs `X % 4 = 3`)!
        have hmod2 : X % 2 = 0 ∨ X % 2 = 1 := by omega
        rcases hmod2 with hXev | hXodd
        · -- `X = 2 * X'`
          set X' := X / 2
          have hX_eq : X = 2 * X' := by omega
          have hXa_eq : X.natAbs = 2 * X'.natAbs := by
            rw [hX_eq, Int.natAbs_mul]; rfl
          have h2s : (2 ^ s : ℤ) = 2 * (2 ^ (s - 1) : ℤ) := by
            have hs_eq : (s - 1) + 1 = s := by omega
            calc (2 ^ s : ℤ) = (2 ^ ((s - 1) + 1) : ℤ) := by rw [hs_eq]
              _ = 2 * (2 ^ (s - 1) : ℤ) := by rw [pow_succ']
          have hsum_eq : (X + (2 ^ s : ℤ) * Y).natAbs =
              2 * (X' + (2 ^ (s - 1) : ℤ) * Y).natAbs := by
            have hz : X + (2 ^ s : ℤ) * Y = 2 * (X' + (2 ^ (s - 1) : ℤ) * Y) := by
              rw [hX_eq, h2s]; ring
            rw [hz, Int.natAbs_mul]; rfl
          have hX'_le : 3 * X'.natAbs ≤ 2 ^ (s - 1) := by
            have : 2 ^ s = 2 * 2 ^ (s - 1) := by
              have hs_eq : (s - 1) + 1 = s := by omega
              calc 2 ^ s = 2 ^ ((s - 1) + 1) := by rw [hs_eq]
                _ = 2 * 2 ^ (s - 1) := pow_succ' 2 (s - 1)
            omega
          rw [hsum_eq, hXa_eq, nafWeight_two_mul, nafWeight_two_mul]
          exact ih (s - 1) (by omega) X' Y hX'_le
        · -- `X` odd: `X % 4 = 1` or `X % 4 = 3`.
          have h2s4 : (2 ^ s : ℤ) = 4 * (2 ^ (s - 2) : ℤ) := by
            have hs_eq : (s - 2) + 2 = s := by omega
            calc (2 ^ s : ℤ) = (2 ^ ((s - 2) + 2) : ℤ) := by rw [hs_eq]
              _ = 4 * (2 ^ (s - 2) : ℤ) := by rw [pow_add]; ring
          have h2s4_nat : 2 ^ s = 4 * 2 ^ (s - 2) := by
            have hs_eq : (s - 2) + 2 = s := by omega
            calc 2 ^ s = 2 ^ ((s - 2) + 2) := by rw [hs_eq]
              _ = 4 * 2 ^ (s - 2) := by rw [pow_add]; ring
          have hmod4 : X % 4 = 1 ∨ X % 4 = 3 := by omega
          rcases hmod4 with hX1 | hX3
          · -- `X = 4 * X' + 1`
            set X' := (X - 1) / 4
            have hX_eq : X = 4 * X' + 1 := by omega
            have hsum_mod4 : (X + (2 ^ s : ℤ) * Y).natAbs % 4 = 1 := by
              have hz : ((X + (2 ^ s : ℤ) * Y).natAbs : ℤ) =
                  4 * (X' + (2 ^ (s - 2) : ℤ) * Y) + 1 := by
                rw [Int.natAbs_of_nonneg (le_of_lt hpos_sum), hX_eq, h2s4]; ring
              omega
            have hsum_div4 : (X + (2 ^ s : ℤ) * Y).natAbs / 4 =
                (X' + (2 ^ (s - 2) : ℤ) * Y).natAbs := by
              have hz : ((X + (2 ^ s : ℤ) * Y).natAbs : ℤ) =
                  4 * (X' + (2 ^ (s - 2) : ℤ) * Y) + 1 := by
                rw [Int.natAbs_of_nonneg (le_of_lt hpos_sum), hX_eq, h2s4]; ring
              have hnonneg : 0 ≤ X' + (2 ^ (s - 2) : ℤ) * Y := by omega
              have hz2 : ((X' + (2 ^ (s - 2) : ℤ) * Y).natAbs : ℤ) =
                  X' + (2 ^ (s - 2) : ℤ) * Y := Int.natAbs_of_nonneg hnonneg
              omega
            have hX'_bound_and_naf :
                3 * X'.natAbs ≤ 2 ^ (s - 2) ∧ nafWeight X.natAbs = 1 + nafWeight X'.natAbs := by
              by_cases hXpos : 0 ≤ X
              · have hXa : (X.natAbs : ℤ) = X := Int.natAbs_of_nonneg hXpos
                have hX'a : (X'.natAbs : ℤ) = X' := Int.natAbs_of_nonneg (by omega)
                have hm1 : X.natAbs % 4 = 1 := by omega
                have hd : X.natAbs / 4 = X'.natAbs := by omega
                refine ⟨by omega, ?_⟩
                rw [nafWeight_mod4_eq1 hm1, hd]
              · have hXa : (X.natAbs : ℤ) = -X := Int.ofNat_natAbs_of_nonpos (by omega)
                have hX'a : (X'.natAbs : ℤ) = -X' := Int.ofNat_natAbs_of_nonpos (by omega)
                have hm3 : X.natAbs % 4 = 3 := by omega
                have hd : (X.natAbs + 1) / 4 = X'.natAbs := by omega
                -- Key mod-4 exactness: `3 * (4 * X'.natAbs - 1) = 12 * X'.natAbs - 3 ≤ 4 * 2^(s-2)`
                -- forces `12 * X'.natAbs ≤ 4 * 2^(s-2)` since `4 ∣ 4 * 2^(s-2)`!
                have hle : 3 * X'.natAbs ≤ 2 ^ (s - 2) := by omega
                refine ⟨hle, ?_⟩
                rw [nafWeight_mod4_eq3 hm3, hd]
            rw [nafWeight_mod4_eq1 hsum_mod4, hsum_div4,
                ih (s - 2) (by omega) X' Y hX'_bound_and_naf.1, hX'_bound_and_naf.2]
            omega
          · -- `X = 4 * X' - 1`
            set X' := (X + 1) / 4
            have hX_eq : X = 4 * X' - 1 := by omega
            have hsum_mod4 : (X + (2 ^ s : ℤ) * Y).natAbs % 4 = 3 := by
              have hz : ((X + (2 ^ s : ℤ) * Y).natAbs : ℤ) =
                  4 * (X' + (2 ^ (s - 2) : ℤ) * Y) - 1 := by
                rw [Int.natAbs_of_nonneg (le_of_lt hpos_sum), hX_eq, h2s4]; ring
              omega
            have hsum_div4 : ((X + (2 ^ s : ℤ) * Y).natAbs + 1) / 4 =
                (X' + (2 ^ (s - 2) : ℤ) * Y).natAbs := by
              have hz : ((X + (2 ^ s : ℤ) * Y).natAbs : ℤ) + 1 =
                  4 * (X' + (2 ^ (s - 2) : ℤ) * Y) := by
                rw [Int.natAbs_of_nonneg (le_of_lt hpos_sum), hX_eq, h2s4]; ring
              have hnonneg : 0 ≤ X' + (2 ^ (s - 2) : ℤ) * Y := by omega
              have hz2 : ((X' + (2 ^ (s - 2) : ℤ) * Y).natAbs : ℤ) =
                  X' + (2 ^ (s - 2) : ℤ) * Y := Int.natAbs_of_nonneg hnonneg
              omega
            have hX'_bound_and_naf :
                3 * X'.natAbs ≤ 2 ^ (s - 2) ∧ nafWeight X.natAbs = 1 + nafWeight X'.natAbs := by
              by_cases hXpos : 0 ≤ X
              · have hXa : (X.natAbs : ℤ) = X := Int.natAbs_of_nonneg hXpos
                have hX'a : (X'.natAbs : ℤ) = X' := Int.natAbs_of_nonneg (by omega)
                have hm3 : X.natAbs % 4 = 3 := by omega
                have hd : (X.natAbs + 1) / 4 = X'.natAbs := by omega
                have hle : 3 * X'.natAbs ≤ 2 ^ (s - 2) := by omega
                refine ⟨hle, ?_⟩
                rw [nafWeight_mod4_eq3 hm3, hd]
              · have hXa : (X.natAbs : ℤ) = -X := Int.ofNat_natAbs_of_nonpos (by omega)
                have hX'a : (X'.natAbs : ℤ) = -X' := Int.ofNat_natAbs_of_nonpos (by omega)
                have hm1 : X.natAbs % 4 = 1 := by omega
                have hd : X.natAbs / 4 = X'.natAbs := by omega
                refine ⟨by omega, ?_⟩
                rw [nafWeight_mod4_eq1 hm1, hd]
            rw [nafWeight_mod4_eq3 hsum_mod4, hsum_div4,
                ih (s - 2) (by omega) X' Y hX'_bound_and_naf.1, hX'_bound_and_naf.2]
            omega

/-- Bounded-NAF-gap inductive generator: `NafGen G k n` means `n` is an odd positive integer with
`k` canonical NAF digits whose consecutive digit gaps all lie in `[2, G]`. -/
inductive NafGen (G : ℕ) : ℕ → ℕ → Prop
  | one : NafGen G 1 1
  | step {k n' g : ℕ} {s : ℤ} :
      NafGen G k n' → 2 ≤ g → g ≤ G → (s = 1 ∨ s = -1) →
      NafGen G (k + 1) (s + (2 ^ g : ℤ) * n').natAbs

theorem NafGen.pos {G k n : ℕ} (h : NafGen G k n) : 1 ≤ n := by
  induction h with
  | one => omega
  | @step k n' g s _ hg1 _ hs ih =>
    have h4 : 4 ≤ 2 ^ g := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hg1
    have hge4 : (4 : ℤ) ≤ (2 ^ g : ℤ) * n' := by
      have : (4 : ℤ) ≤ (2 ^ g : ℤ) := by exact_mod_cast h4
      have : (1 : ℤ) ≤ (n' : ℤ) := by exact_mod_cast ih
      nlinarith
    rcases hs with rfl | rfl <;> omega

theorem NafGen.lt_two_pow {G k n : ℕ} (h : NafGen G k n) (hG : 1 ≤ G) :
    n < 2 ^ ((k - 1) * G + 1) := by
  induction h with
  | one => simp
  | @step k n' g s h' hg1 hg2 hs ih =>
    have hk_pos : 1 ≤ k := by cases h' <;> omega
    have hpow_g : 2 ^ g ≤ 2 ^ G := Nat.pow_le_pow_right (by decide) hg2
    have h2G : 2 ≤ 2 ^ G := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ G := Nat.pow_le_pow_right (by decide) hG
    have hbound : (s + (2 ^ g : ℤ) * n').natAbs ≤ 2 ^ G * n' + 1 := by
      have hge : 1 ≤ 2 ^ g * n' := Nat.mul_pos (Nat.pow_pos (by decide)) h'.pos
      have hle : 2 ^ g * n' ≤ 2 ^ G * n' := Nat.mul_le_mul_right n' hpow_g
      rcases hs with rfl | rfl
      · have hz : (1 : ℤ) + (2 ^ g : ℤ) * n' = ((2 ^ g * n' + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hz, Int.natAbs_natCast]; omega
      · have hz : (-1 : ℤ) + (2 ^ g : ℤ) * n' = ((2 ^ g * n' - 1 : ℕ) : ℤ) := by
          have : (2 ^ g : ℤ) * (n' : ℤ) = ((2 ^ g * n' : ℕ) : ℤ) := by push_cast; ring
          rw [this]; omega
        rw [hz, Int.natAbs_natCast]; omega
    have hexp : k * G + 1 = G + ((k - 1) * G + 1) := by
      have : k * G = (k - 1) * G + G := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    have hmul_le : 2 ^ G * n' + 1 < 2 ^ (k * G + 1) := by
      rw [hexp, pow_add]
      have h1 : n' + 1 ≤ 2 ^ ((k - 1) * G + 1) := ih
      have h2 : 2 ^ G * (n' + 1) ≤ 2 ^ G * 2 ^ ((k - 1) * G + 1) := Nat.mul_le_mul_left _ h1
      have hdist : 2 ^ G * n' + 2 ^ G = 2 ^ G * (n' + 1) := by ring
      omega
    simpa [Nat.add_sub_cancel] using lt_of_le_of_lt hbound hmul_le

/-- **Theorem 2.2 (Zero-Loss Canonical NAF Gap-Splitting Dichotomy)**:
for EVERY odd `n : ℕ` (`n % 2 = 1`) and EVERY gap threshold `G ≥ 2`, EITHER:
1. `NafGen (G - 1) (nafWeight n) n` (every adjacent NAF digit gap is in `[2, G - 1]`), OR
2. There exist odd `X : ℤ` (`X ≠ 0`), odd `Y : ℕ` (`1 ≤ Y`), and `s : ℕ` such that
   - `(n : ℤ) = X + (2 ^ s : ℤ) * Y`,
   - `nafWeight X.natAbs + nafWeight Y = nafWeight n` (hence `nafWeight Y ≤ nafWeight n - 1`),
   - `3 * 2 ^ (G - 2) * X.natAbs < 2 ^ s` (ZERO bit loss across arbitrary prefixes!). -/
theorem naf_split_or_nafGen {G : ℕ} (hG : 2 ≤ G) :
    ∀ {k n : ℕ}, n % 2 = 1 → nafWeight n = k →
      NafGen (G - 1) k n ∨
      ∃ (X : ℤ) (Y s : ℕ), X % 2 = 1 ∧ Y % 2 = 1 ∧
        (n : ℤ) = X + (2 ^ s : ℤ) * Y ∧
        nafWeight X.natAbs + nafWeight Y = k ∧
        3 * 2 ^ (G - 2) * X.natAbs < 2 ^ s := by
  intro k
  induction k with
  | zero =>
    intro n hodd h0
    have hpos : 0 < nafWeight n := nafWeight_pos_iff.mpr (by omega)
    omega
  | succ k ih =>
    intro n hodd hnaf
    -- Peel lowest NAF digit `s₀ ∈ {1, -1}` so `(n : ℤ) = s₀ + 4 * m`.
    have hpeel : ∃ (s₀ : ℤ) (m : ℕ), (s₀ = 1 ∨ s₀ = -1) ∧ (n : ℤ) = s₀ + 4 * m ∧
        nafWeight m = k := by
      have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases hmod4 with h1 | h3
      · refine ⟨1, n / 4, Or.inl rfl, by omega, ?_⟩
        rw [nafWeight_mod4_eq1 h1] at hnaf; omega
      · refine ⟨-1, (n + 1) / 4, Or.inr rfl, by omega, ?_⟩
        rw [nafWeight_mod4_eq3 h3] at hnaf; omega
    rcases hpeel with ⟨s₀, m, hs₀, hnm, hm_naf⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · -- `m = 0`: forces `k = 0`, `s₀ = 1`, `n = 1`!
      have hk0 : k = 0 := by rw [nafWeight_zero] at hm_naf; omega
      subst hk0
      have hn1 : n = 1 := by rcases hs₀ with rfl | rfl <;> omega
      subst hn1; exact Or.inl NafGen.one
    · -- `m > 0`: write `m = 2^e * n'` with `n'` odd and `g₀ = e + 2 ≥ 2`.
      set e := twoVal m
      set n' := stripTwos m
      have hm_eq : 2 ^ e * n' = m := twoVal_mul_stripTwos m
      have hn'_odd : n' % 2 = 1 := stripTwos_mod_two hm_pos
      have hn'_naf : nafWeight n' = k := by
        rw [← hm_eq, nafWeight_two_pow_mul] at hm_naf; exact hm_naf
      set g₀ := e + 2
      have h2g : (2 ^ g₀ : ℤ) = 4 * (2 ^ e : ℤ) := by
        change (2 ^ (e + 2) : ℤ) = 4 * (2 ^ e : ℤ)
        rw [pow_add]; ring
      have hn_split : (n : ℤ) = s₀ + (2 ^ g₀ : ℤ) * n' := by
        rw [hnm, ← hm_eq]; push_cast; rw [h2g]; ring
      by_cases hgap : G ≤ g₀
      · -- Large gap `g₀ ≥ G`: immediate clean split with `X = s₀, Y = n', s = g₀`!
        right
        refine ⟨s₀, n', g₀, ?_, hn'_odd, hn_split, ?_, ?_⟩
        · rcases hs₀ with rfl | rfl <;> decide
        · have h1 : nafWeight s₀.natAbs = 1 := by rcases hs₀ with rfl | rfl <;> rfl
          omega
        · have h1 : s₀.natAbs = 1 := by rcases hs₀ with rfl | rfl <;> rfl
          rw [h1, mul_one]
          have h4 : 4 * 2 ^ (G - 2) = 2 ^ G := by
            have hGeq : (G - 2) + 2 = G := by omega
            calc 4 * 2 ^ (G - 2) = 2 ^ (G - 2) * 2 ^ 2 := by ring
              _ = 2 ^ ((G - 2) + 2) := (pow_add 2 (G - 2) 2).symm
              _ = 2 ^ G := by rw [hGeq]
          have h2pos : 0 < 2 ^ (G - 2) := Nat.pow_pos (by decide)
          have hpow : 2 ^ G ≤ 2 ^ g₀ := Nat.pow_le_pow_right (by decide) hgap
          omega
      · -- Small gap `2 ≤ g₀ ≤ G - 1`: recurse on `n'`!
        rcases ih hn'_odd hn'_naf with hgen | ⟨X', Y, s', hX'odd, hYodd, hn'eq, hnaf', hlt'⟩
        · left
          have hnat : n = (s₀ + (2 ^ g₀ : ℤ) * n').natAbs := by
            rw [← hn_split, Int.natAbs_natCast]
          rw [hnat]
          exact NafGen.step hgen (by omega) (by omega) hs₀
        · -- Prepend `s₀ + 2^{g₀} * X'` with ZERO bit loss!
          right
          set X := s₀ + (2 ^ g₀ : ℤ) * X'
          have hXodd : X % 2 = 1 := by
            have h2dvd : (2 : ℤ) ∣ (2 ^ g₀ : ℤ) * X' := by
              have : 2 ∣ 2 ^ g₀ := dvd_pow_self 2 (by omega)
              exact dvd_mul_of_dvd_left (by exact_mod_cast this) X'
            rcases h2dvd with ⟨u, hu⟩
            rcases hs₀ with rfl | rfl <;> omega
          have hfull : (n : ℤ) = X + (2 ^ (g₀ + s') : ℤ) * Y := by
            rw [hn_split, hn'eq, pow_add]; push_cast; ring
          have hX'pos : 1 ≤ X'.natAbs := by
            by_contra h0
            have : X' = 0 := Int.natAbs_eq_zero.mp (by omega)
            subst this; omega
          have hs'_ge : G - 2 ≤ s' := by
            by_contra hlt
            have hpow : 2 ^ s' ≤ 2 ^ (G - 2) := Nat.pow_le_pow_right (by decide) (by omega)
            have h3ge : 2 ^ (G - 2) ≤ 3 * 2 ^ (G - 2) * X'.natAbs := by
              have h1 : 2 ^ (G - 2) * 1 ≤ 2 ^ (G - 2) * (3 * X'.natAbs) :=
                Nat.mul_le_mul_left _ (by omega)
              linarith
            omega
          have hdvd : 2 ^ (G - 2) ∣ 2 ^ s' := Nat.pow_dvd_pow 2 hs'_ge
          have htight : 3 * 2 ^ (G - 2) * X'.natAbs + 2 ^ (G - 2) ≤ 2 ^ s' := by
            rcases hdvd with ⟨q, hq⟩
            rw [hq] at hlt' ⊢
            have hpos : 0 < 2 ^ (G - 2) := Nat.pow_pos (by decide)
            have hmul_lt : 2 ^ (G - 2) * (3 * X'.natAbs) < 2 ^ (G - 2) * q := by linarith
            have hq_gt : 3 * X'.natAbs < q := Nat.lt_of_mul_lt_mul_left hmul_lt
            have : 2 ^ (G - 2) * (3 * X'.natAbs + 1) ≤ 2 ^ (G - 2) * q :=
              Nat.mul_le_mul_left _ hq_gt
            linarith
          have hXabs : X.natAbs ≤ 1 + 2 ^ g₀ * X'.natAbs := by
            have h1 : X.natAbs ≤ s₀.natAbs + ((2 ^ g₀ : ℤ) * X').natAbs := Int.natAbs_add_le _ _
            have h2 : s₀.natAbs = 1 := by rcases hs₀ with rfl | rfl <;> rfl
            have h3 : ((2 ^ g₀ : ℤ) * X').natAbs = 2 ^ g₀ * X'.natAbs := by
              rw [Int.natAbs_mul]; simp
            omega
          have h4g : 4 ≤ 2 ^ g₀ := by
            calc (4 : ℕ) = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ g₀ := Nat.pow_le_pow_right (by decide) (by omega)
          have hlt_new : 3 * 2 ^ (G - 2) * X.natAbs < 2 ^ (g₀ + s') := by
            rw [pow_add]
            have hpos : 0 < 2 ^ (G - 2) := Nat.pow_pos (by decide)
            have hstep1 : 3 * 2 ^ (G - 2) * X.natAbs ≤
                3 * 2 ^ (G - 2) + 2 ^ g₀ * (3 * 2 ^ (G - 2) * X'.natAbs) := by
              have := Nat.mul_le_mul_left (3 * 2 ^ (G - 2)) hXabs
              linarith
            have hstep2 : 2 ^ g₀ * (3 * 2 ^ (G - 2) * X'.natAbs) + 2 ^ g₀ * 2 ^ (G - 2) ≤
                2 ^ g₀ * 2 ^ s' := by
              have := Nat.mul_le_mul_left (2 ^ g₀) htight
              linarith
            have hstep3 : 4 * 2 ^ (G - 2) ≤ 2 ^ g₀ * 2 ^ (G - 2) :=
              Nat.mul_le_mul_right _ h4g
            omega
          have hnaf_new : nafWeight X.natAbs + nafWeight Y = k + 1 := by
            have h3le : 3 * X.natAbs ≤ 2 ^ (g₀ + s') := by
              have h1 : 1 ≤ 2 ^ (G - 2) := Nat.one_le_pow (G - 2) 2 (by decide)
              have h2 : 3 * X.natAbs ≤ 3 * 2 ^ (G - 2) * X.natAbs := by
                calc 3 * X.natAbs = 3 * 1 * X.natAbs := by ring
                  _ ≤ 3 * 2 ^ (G - 2) * X.natAbs :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h1)
              omega
            have hadd := nafWeight_signed_add (g₀ + s') X Y h3le
            rw [← hfull, Int.natAbs_natCast, hnaf] at hadd
            exact hadd.symm
          exact ⟨X, Y, g₀ + s', hXodd, hYodd, hfull, hnaf_new, hlt_new⟩

/-- **Theorem 2.3 (Signed `ℤ`-Gap-Decoupling Lemma for `syracuseIter`!)**:
Works for BOTH positive AND negative odd `A : ℤ` (since `3 * A + 1 ≠ 0` and `|3 * A + 1| ≤ 4 * |A|`
for EVERY odd `A ∈ ℤ`!): if `(n : ℤ) = A + (2 ^ s : ℤ) * B` with `A % 2 = 1`, `B % 2 = 1`, and
`3 * 4 ^ T * A.natAbs ≤ 2 ^ s`, then for EVERY `t ≤ T`, there exist odd `A_t : ℤ` and `s_t : ℕ` with:
1. `(syracuseIter t n : ℤ) = A_t + (2 ^ s_t : ℤ) * (3 ^ t * B)`,
2. `3 * 4 ^ (T - t) * A_t.natAbs ≤ 2 ^ s_t`,
3. `nafWeight (syracuseIter t n) = nafWeight A_t.natAbs + nafWeight (3 ^ t * B) ≥ 1 + nafWeight (3 ^ t * B)`. -/
theorem syracuseIter_signed_gap_decouple {n B s T : ℕ} {A : ℤ}
    (hAodd : A % 2 = 1) (hBodd : B % 2 = 1) (hn : (n : ℤ) = A + (2 ^ s : ℤ) * B)
    (hsep : 3 * 4 ^ T * A.natAbs ≤ 2 ^ s) :
    ∀ t ≤ T, ∃ (At : ℤ) (st : ℕ), At % 2 = 1 ∧
      (syracuseIter t n : ℤ) = At + (2 ^ st : ℤ) * (3 ^ t * B) ∧
      3 * 4 ^ (T - t) * At.natAbs ≤ 2 ^ st ∧
      nafWeight (syracuseIter t n) = nafWeight At.natAbs + nafWeight (3 ^ t * B) ∧
      1 + nafWeight (3 ^ t * B) ≤ nafWeight (syracuseIter t n) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨A, s, hAodd, by simpa [syracuseIter_zero] using hn, by simpa using hsep, ?_, ?_⟩
    · have h3le : 3 * A.natAbs ≤ 2 ^ s := by
        calc 3 * A.natAbs = 3 * 1 * A.natAbs := by ring
          _ ≤ 3 * 4 ^ T * A.natAbs :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.one_le_pow T 4 (by decide)))
          _ ≤ 2 ^ s := hsep
      have hadd := nafWeight_signed_add s A B h3le
      rw [← hn, Int.natAbs_natCast] at hadd
      simpa [syracuseIter_zero] using hadd
    · have h3le : 3 * A.natAbs ≤ 2 ^ s := by
        calc 3 * A.natAbs = 3 * 1 * A.natAbs := by ring
          _ ≤ 3 * 4 ^ T * A.natAbs :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.one_le_pow T 4 (by decide)))
          _ ≤ 2 ^ s := hsep
      have hadd := nafWeight_signed_add s A B h3le
      rw [← hn, Int.natAbs_natCast] at hadd
      have hApos : 1 ≤ nafWeight A.natAbs := nafWeight_pos_iff.mpr (by
        have hne : A ≠ 0 := by intro h0; subst h0; omega
        exact Int.natAbs_pos.mpr hne)
      simp only [syracuseIter_zero, pow_zero, one_mul]
      omega
  | succ t ih =>
    rcases ih (by omega) with ⟨At, st, hAt_odd, hnt, hsep_t, _, _⟩
    -- Since `t < T`, `T - t ≥ 1`, so `3 * 4 * |At| ≤ 2^st`, hence `|3 * At + 1| ≤ 4 * |At| < 2^st`!
    have h4pow : 4 ^ (T - t) = 4 * 4 ^ (T - (t + 1)) := by
      conv_lhs => rw [show T - t = (T - (t + 1)) + 1 by omega, pow_succ']
    have hAt_pos : 1 ≤ At.natAbs := by
      have hne : At ≠ 0 := by intro h0; subst h0; omega
      exact Int.natAbs_pos.mpr hne
    have h3At_ne0 : 3 * At + 1 ≠ 0 := by omega
    have h3At_abs_le : (3 * At + 1).natAbs ≤ 4 * At.natAbs := by
      have h1 : (3 * At + 1).natAbs ≤ (3 * At).natAbs + 1 := Int.natAbs_add_le _ _
      have h2 : (3 * At).natAbs = 3 * At.natAbs := by rw [Int.natAbs_mul]; rfl
      omega
    have h3At_lt : (3 * At + 1).natAbs < 2 ^ st := by
      have h1 : 1 ≤ 4 ^ (T - (t + 1)) := Nat.one_le_pow _ 4 (by decide)
      rw [h4pow] at hsep_t
      nlinarith
    -- Factor `2^v` out of `(3 * At + 1).natAbs`: `v = twoVal (3 * At + 1).natAbs < st`!
    set v := twoVal (3 * At + 1).natAbs
    have h3At_abs_pos : 0 < (3 * At + 1).natAbs := Int.natAbs_pos.mpr h3At_ne0
    have h2v_mul : 2 ^ v * stripTwos (3 * At + 1).natAbs = (3 * At + 1).natAbs :=
      twoVal_mul_stripTwos _
    have h2v_le : 2 ^ v ≤ (3 * At + 1).natAbs := by
      have hr : 1 ≤ stripTwos (3 * At + 1).natAbs := by
        have := stripTwos_mod_two h3At_abs_pos; omega
      nlinarith
    have hv_lt : v < st := by
      by_contra hge
      have hpow : 2 ^ st ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h2v_dvd_z : (2 ^ v : ℤ) ∣ (3 * At + 1) := by
      have hd : 2 ^ v ∣ (3 * At + 1).natAbs := ⟨stripTwos (3 * At + 1).natAbs, h2v_mul.symm⟩
      exact Int.natCast_dvd.mpr hd
    set At1 : ℤ := (3 * At + 1) / (2 ^ v : ℤ)
    have hAt1_mul : (2 ^ v : ℤ) * At1 = 3 * At + 1 := Int.mul_ediv_cancel' h2v_dvd_z
    have hAt1_abs : At1.natAbs = stripTwos (3 * At + 1).natAbs := by
      have h1 : 2 ^ v * At1.natAbs = (3 * At + 1).natAbs := by
        have := congrArg Int.natAbs hAt1_mul
        simpa [Int.natAbs_mul] using this
      have h2v_pos : 0 < 2 ^ v := Nat.pow_pos (by decide)
      exact Nat.eq_of_mul_eq_mul_left h2v_pos (h1.trans h2v_mul.symm)
    have hAt1_odd : At1 % 2 = 1 := by
      have hodd_nat : At1.natAbs % 2 = 1 := by rw [hAt1_abs]; exact stripTwos_mod_two h3At_abs_pos
      have := Int.natAbs_emod_two At1
      omega
    -- Exact `syracuseStep` factorization: `3 * n_t + 1 = 2^v * (At1 + 2^(st - v) * (3^(t+1) * B))`!
    set st1 := st - v
    have hst_eq : st = v + st1 := by omega
    have h2st_eq : (2 ^ st : ℤ) = (2 ^ v : ℤ) * (2 ^ st1 : ℤ) := by
      rw [hst_eq, pow_add]
    have h3nt : (3 * syracuseIter t n + 1 : ℤ) =
        (2 ^ v : ℤ) * (At1 + (2 ^ st1 : ℤ) * (3 ^ (t + 1) * B)) := by
      have h1 : (3 * syracuseIter t n + 1 : ℤ) = (3 * At + 1) + (2 ^ st : ℤ) * (3 ^ (t + 1) * B) := by
        rw [hnt, pow_succ']; ring
      rw [h1, ← hAt1_mul, h2st_eq]; ring
    -- Bound on `At1.natAbs`: `3 * 4^(T - (t+1)) * At1.natAbs ≤ 2^st1`!
    have hsep_t1 : 3 * 4 ^ (T - (t + 1)) * At1.natAbs ≤ 2 ^ st1 := by
      have hmul_le : 2 ^ v * (3 * 4 ^ (T - (t + 1)) * At1.natAbs) ≤ 2 ^ v * 2 ^ st1 := by
        have h1 : 2 ^ v * At1.natAbs = (3 * At + 1).natAbs := by rw [hAt1_abs, h2v_mul]
        have h2 : 2 ^ v * 2 ^ st1 = 2 ^ st := by rw [← pow_add, ← hst_eq]
        rw [h4pow] at hsep_t
        rw [h2]
        calc 2 ^ v * (3 * 4 ^ (T - (t + 1)) * At1.natAbs)
            = 3 * 4 ^ (T - (t + 1)) * (2 ^ v * At1.natAbs) := by ring
          _ = 3 * 4 ^ (T - (t + 1)) * (3 * At + 1).natAbs := by rw [h1]
          _ ≤ 3 * 4 ^ (T - (t + 1)) * (4 * At.natAbs) := Nat.mul_le_mul_left _ h3At_abs_le
          _ = 3 * (4 * 4 ^ (T - (t + 1))) * At.natAbs := by ring
          _ ≤ 2 ^ st := hsep_t
      exact Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos (by decide))
    -- Show `At1 + 2^st1 * (3^(t+1) * B)` is positive and odd, hence equals `syracuseStep (syracuseIter t n)`!
    have hB_pos : 1 ≤ 3 ^ (t + 1) * B :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have h3le_t1 : 3 * At1.natAbs ≤ 2 ^ st1 := by
      calc 3 * At1.natAbs = 3 * 1 * At1.natAbs := by ring
        _ ≤ 3 * 4 ^ (T - (t + 1)) * At1.natAbs :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.one_le_pow _ 4 (by decide)))
        _ ≤ 2 ^ st1 := hsep_t1
    have hrhs_pos : 0 < At1 + (2 ^ st1 : ℤ) * (3 ^ (t + 1) * B) := by
      have h2 : -(At1.natAbs : ℤ) ≤ At1 := by rcases Int.natAbs_eq At1 with h | h <;> omega
      have h3 : (At1.natAbs : ℤ) < (2 ^ st1 : ℤ) := by
        have hAt1_p : 1 ≤ At1.natAbs := by rw [hAt1_abs]; have := stripTwos_mod_two h3At_abs_pos; omega
        exact_mod_cast (show At1.natAbs < 2 ^ st1 by omega)
      have h4 : (2 ^ st1 : ℤ) ≤ (2 ^ st1 : ℤ) * ((3 ^ (t + 1) * B : ℕ) : ℤ) :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast hB_pos)
      push_cast at h4 ⊢
      omega
    set R := (At1 + (2 ^ st1 : ℤ) * (3 ^ (t + 1) * B)).natAbs
    have hR_z : (R : ℤ) = At1 + (2 ^ st1 : ℤ) * (3 ^ (t + 1) * B) :=
      Int.natAbs_of_nonneg (le_of_lt hrhs_pos)
    have hR_odd : R % 2 = 1 := by
      have h2dvd : (2 : ℤ) ∣ (2 ^ st1 : ℤ) * (3 ^ (t + 1) * B) := by
        have : 2 ∣ 2 ^ st1 := dvd_pow_self 2 (by omega)
        exact dvd_mul_of_dvd_left (by exact_mod_cast this) _
      rcases h2dvd with ⟨u, hu⟩
      omega
    have h3nt_nat : 3 * syracuseIter t n + 1 = 2 ^ v * R := by
      have hz : ((3 * syracuseIter t n + 1 : ℕ) : ℤ) = ((2 ^ v * R : ℕ) : ℤ) := by
        push_cast; rw [hR_z]; exact h3nt
      exact_mod_cast hz
    have hsyr_eq : syracuseIter (t + 1) n = R := by
      rw [syracuseIter_succ', syracuseStep, h3nt_nat]
      have hstrip : ∀ k m : ℕ, m % 2 = 1 → stripTwos (2 ^ k * m) = m := by
        intro k
        induction k with
        | zero => intro m hm; simpa using stripTwos_odd_self hm
        | succ k ihk =>
          intro m hm
          have hpos2 : 0 < 2 * (2 ^ k * m) :=
            Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
          rw [pow_succ', mul_assoc, stripTwos_even (Nat.ne_of_gt hpos2) (by omega),
              Nat.mul_div_cancel_left _ (by decide)]
          exact ihk m hm
      exact hstrip v R hR_odd
    have hnaf_eq : nafWeight (syracuseIter (t + 1) n) =
        nafWeight At1.natAbs + nafWeight (3 ^ (t + 1) * B) := by
      rw [hsyr_eq]
      have hadd := nafWeight_signed_add st1 At1 (3 ^ (t + 1) * B) h3le_t1
      simpa [R] using hadd
    have hAt1_naf_pos : 1 ≤ nafWeight At1.natAbs := nafWeight_pos_iff.mpr (by
      rw [hAt1_abs]; have := stripTwos_mod_two h3At_abs_pos; omega)
    refine ⟨At1, st1, hAt1_odd, ?_, hsep_t1, hnaf_eq, by omega⟩
    rw [hsyr_eq, hR_z]

/-- Explicit computable upper bound `T_NAF(M)` for the universal `×3` signed-digit growth theorem! -/
def nafMul3Steps : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | M + 1 =>
    let Tprev := nafMul3Steps M
    let G := 2 * Tprev + 2
    let L := M * (G - 1) + 1
    L + Tprev

/-- **Theorem 2.4 (Universal Elementary `×3` Signed-Digit Growth Theorem — FOR ALL `M ≥ 1`!)**:
ZERO Baker, ZERO S-unit theorem! For EVERY `M ≥ 1` and EVERY positive integer `B ≥ 1`,
there exists `t ≤ nafMul3Steps M` such that `nafWeight (3 ^ t * B) ≥ M + 1`! -/
theorem exists_mul_three_pow_nafWeight_gt :
    ∀ (M : ℕ), 1 ≤ M → ∀ (B : ℕ), 1 ≤ B →
      ∃ t ≤ nafMul3Steps M, M + 1 ≤ nafWeight (3 ^ t * B) := by
  intro M
  induction M with
  | zero => intro h; omega
  | succ M ih =>
    intro _ B hB
    -- Reduce `B` to its odd part `B' = stripTwos B`.
    set B' := stripTwos B
    have hB_eq : 2 ^ twoVal B * B' = B := twoVal_mul_stripTwos B
    have hB'_odd : B' % 2 = 1 := stripTwos_mod_two hB
    have hnaf_red : ∀ t, nafWeight (3 ^ t * B) = nafWeight (3 ^ t * B') := by
      intro t
      rw [← hB_eq, show 3 ^ t * (2 ^ twoVal B * B') = 2 ^ twoVal B * (3 ^ t * B') by ring,
          nafWeight_two_pow_mul]
    cases M with
    | zero =>
      -- Base `M + 1 = 1`: `nafMul3Steps 1 = 1`.
      by_cases h1 : 2 ≤ nafWeight B'
      · exact ⟨0, by simp [nafMul3Steps], by rw [hnaf_red 0, pow_zero, one_mul]; exact h1⟩
      · have hpos : 1 ≤ nafWeight B' := nafWeight_pos_iff.mpr (by omega)
        have hB'1 : B' = 1 := by
          have hmod4 : B' % 4 = 1 ∨ B' % 4 = 3 := by omega
          rcases hmod4 with h1' | h3'
          · rw [nafWeight_mod4_eq1 h1'] at h1
            have h0 : B' / 4 = 0 := by
              by_contra hne
              have := nafWeight_pos_iff.mpr (Nat.pos_of_ne_zero hne); omega
            omega
          · rw [nafWeight_mod4_eq3 h3'] at h1
            have h0 : (B' + 1) / 4 = 0 := by
              by_contra hne
              have := nafWeight_pos_iff.mpr (Nat.pos_of_ne_zero hne); omega
            omega
        exact ⟨1, by simp [nafMul3Steps], by rw [hnaf_red 1, hB'1]; decide⟩
    | succ m =>
      -- Inductive step `M = m + 1 ≥ 1` → `M + 1 = m + 2 ≥ 2`.
      set M1 := m + 1
      set Tprev := nafMul3Steps M1
      set G := 2 * Tprev + 2
      set L := M1 * (G - 1) + 1
      have hG2 : 2 ≤ G := by omega
      -- Step A (Gap-Lock): any odd `C` with `∀ u ≤ Tprev, nafWeight (3^u * C) ≤ M1 + 1` satisfies `C < 2^L`!
      have hgap_lock : ∀ C : ℕ, C % 2 = 1 →
          (∀ u ≤ Tprev, nafWeight (3 ^ u * C) ≤ M1 + 1) → C < 2 ^ L := by
        intro C hCodd hCle
        have hC0 : nafWeight C ≤ M1 + 1 := by simpa using hCle 0 (Nat.zero_le _)
        rcases naf_split_or_nafGen hG2 hCodd rfl with hgen | ⟨X, Y, s, hXodd, hYodd, hCeq, _, hsep⟩
        · have hlt := hgen.lt_two_pow (by omega : 1 ≤ G - 1)
          have hexp : (nafWeight C - 1) * (G - 1) + 1 ≤ L := by
            have : nafWeight C - 1 ≤ M1 := by omega
            have : (nafWeight C - 1) * (G - 1) ≤ M1 * (G - 1) := Nat.mul_le_mul_right _ this
            omega
          exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hexp)
        · -- Large gap in `C`: `3^u * C = 3^u * X + 2^s * (3^u * Y)` decouples for ALL `u ≤ Tprev`!
          exfalso
          have hYpos : 1 ≤ Y := by omega
          rcases ih (by omega : 1 ≤ M1) Y hYpos with ⟨u, hu_le, hu_gt⟩
          have h3u_le : 3 ^ u ≤ 2 ^ (G - 2) := by
            calc 3 ^ u ≤ 4 ^ u := Nat.pow_le_pow_left (by decide) u
              _ = 2 ^ (2 * u) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
              _ ≤ 2 ^ (G - 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have h3uX_le : 3 * ((3 ^ u : ℤ) * X).natAbs ≤ 2 ^ s := by
            have habs : ((3 ^ u : ℤ) * X).natAbs = 3 ^ u * X.natAbs := by
              rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
            rw [habs]
            have h1 : 3 * (3 ^ u * X.natAbs) ≤ 3 * (2 ^ (G - 2) * X.natAbs) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right X.natAbs h3u_le)
            linarith
          have hadd := nafWeight_signed_add s ((3 ^ u : ℤ) * X) (3 ^ u * Y) h3uX_le
          have hmul_eq : ((3 ^ u : ℤ) * X + (2 ^ s : ℤ) * (3 ^ u * Y : ℕ)).natAbs = 3 ^ u * C := by
            have hz : (3 ^ u : ℤ) * X + (2 ^ s : ℤ) * (3 ^ u * Y : ℕ) = ((3 ^ u * C : ℕ) : ℤ) := by
              push_cast; rw [hCeq]; ring
            rw [hz, Int.natAbs_natCast]
          rw [hmul_eq] at hadd
          have hXpos : 1 ≤ nafWeight ((3 ^ u : ℤ) * X).natAbs := nafWeight_pos_iff.mpr (by
            have hne : X ≠ 0 := by intro h0; subst h0; omega
            rw [Int.natAbs_mul, Int.natAbs_pow]
            exact Nat.mul_pos (Nat.pow_pos (by decide)) (Int.natAbs_pos.mpr hne))
          have hle_u := hCle u hu_le
          omega
      -- Step B (Contradiction at `t = L`): `C := 3^L * B' ≥ 3^L > 2^L`!
      by_contra hnot
      push Not at hnot
      have hCle : ∀ u ≤ Tprev, nafWeight (3 ^ u * (3 ^ L * B')) ≤ M1 + 1 := by
        intro u hu
        have hstep : u + L ≤ nafMul3Steps (M1 + 1) := by
          change u + L ≤ L + Tprev; omega
        have hlt := hnot (u + L) hstep
        rw [hnaf_red (u + L), pow_add, mul_assoc] at hlt
        omega
      have hCodd : (3 ^ L * B') % 2 = 1 := by
        have h3odd : 3 ^ L % 2 = 1 := by
          induction L with
          | zero => rfl
          | succ k ihk => rw [pow_succ, Nat.mul_mod, ihk]
        rw [Nat.mul_mod, h3odd, hB'_odd]
      have hlt2L := hgap_lock (3 ^ L * B') hCodd hCle
      have h2le3 : 2 ^ L ≤ 3 ^ L := Nat.pow_le_pow_left (by decide) L
      have hB'ge1 : 1 ≤ B' := by omega
      have h3le : 3 ^ L ≤ 3 ^ L * B' := Nat.le_mul_of_pos_right _ hB'ge1
      omega

/-- Explicit computable escape threshold `N_NAF(W) = 2 ^ ((W - 1) * (2 * T_NAF(W - 1) + 1) + 1)`. -/
def nafEscapeBound (W : ℕ) : ℕ :=
  2 ^ ((W - 1) * (2 * nafMul3Steps (W - 1) + 1) + 1)

/-- **Theorem 2.5 (Universal All-`W` Effective Signed-Digit Escape Theorem — ZERO Baker, ZERO PNT!)**:
for EVERY `W ≥ 2`, EVERY odd `n ≥ nafEscapeBound W` escapes `nafWeight ≤ W` within at most
`nafMul3Steps (W - 1)` Syracuse steps! (Works even on Mersenne `2^a - 1` where `S(2^a - 1) → ∞`!) -/
theorem syracuse_escape_nafWeight_of_ge {W : ℕ} (hW : 2 ≤ W) {n : ℕ} (hodd : n % 2 = 1)
    (hn : nafEscapeBound W ≤ n) :
    ∃ t ≤ nafMul3Steps (W - 1), W + 1 ≤ nafWeight (syracuseIter t n) := by
  by_cases h0 : W + 1 ≤ nafWeight n
  · exact ⟨0, Nat.zero_le _, by simpa [syracuseIter_zero] using h0⟩
  · set T := nafMul3Steps (W - 1)
    set G := 2 * T + 2
    rcases naf_split_or_nafGen (by omega : 2 ≤ G) hodd rfl with hgen | ⟨A, B, s, hAodd, hBodd, hneq, _, hsep⟩
    · -- Bounded-gap case contradicts `nafEscapeBound W ≤ n`!
      exfalso
      have hlt := hgen.lt_two_pow (by omega : 1 ≤ G - 1)
      have hexp : (nafWeight n - 1) * (G - 1) + 1 ≤ (W - 1) * (2 * T + 1) + 1 := by
        have : nafWeight n - 1 ≤ W - 1 := by omega
        have : (nafWeight n - 1) * (2 * T + 1) ≤ (W - 1) * (2 * T + 1) := Nat.mul_le_mul_right _ this
        have hG1 : G - 1 = 2 * T + 1 := by omega
        rw [hG1]; omega
      have hlt' : n < nafEscapeBound W := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hexp)
      omega
    · -- Large-gap case: decouple `T` Syracuse steps and apply Theorem 2.4 to `B ≥ 1`!
      have h4T : 4 ^ T = 2 ^ (G - 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, show G - 2 = 2 * T by omega]
      have hsep' : 3 * 4 ^ T * A.natAbs ≤ 2 ^ s := by rw [h4T]; omega
      have hdec := syracuseIter_signed_gap_decouple hAodd hBodd hneq hsep'
      rcases exists_mul_three_pow_nafWeight_gt (W - 1) (by omega) B (by omega) with ⟨t, ht_le, ht_gt⟩
      rcases hdec t ht_le with ⟨_, _, _, _, _, _, hge⟩
      exact ⟨t, ht_le, by omega⟩

/-- **Corollary 2.6A (Universal All-`W` Effective `nafWeight` Cycle Finiteness — ZERO Baker!)**:
for EVERY `W ≥ 2` and EVERY odd `3x + 1` cycle (`∀ K ≥ 1`) with `∀ j, nafWeight (syracuseIter j n₀) ≤ W`,
EVERY element satisfies `syracuseIter j n₀ < nafEscapeBound W`! -/
theorem cycle_lt_bound_of_nafWeight_le {W n₀ : ℕ} (hW : 2 ≤ W) (hodd : Odd n₀)
    (hbound : ∀ j : ℕ, nafWeight (syracuseIter j n₀) ≤ W) :
    ∀ j : ℕ, syracuseIter j n₀ < nafEscapeBound W := by
  intro j
  by_contra hge
  push Not at hge
  have hodd_j : syracuseIter j n₀ % 2 = 1 := syracuseIter_mod_two (Nat.odd_iff.mp hodd) j
  rcases syracuse_escape_nafWeight_of_ge hW hodd_j hge with ⟨t, _, ht_gt⟩
  have hle := hbound (t + j)
  rw [syracuseIter_add] at hle
  omega

/-- **Corollary 2.6B (Universal All-`R` Effective `bitRuns1` & All-`P` Effective `popcount` Cycle Finiteness)**:
immediately inherited from Corollary 2.6A via `nafWeight ≤ 2 * bitRuns1` and `nafWeight ≤ popcount`! -/
theorem cycle_lt_bound_of_bitRuns1_le {R n₀ : ℕ} (hR : 1 ≤ R) (hodd : Odd n₀)
    (hbound : ∀ j : ℕ, bitRuns1 (syracuseIter j n₀) ≤ R) :
    ∀ j : ℕ, syracuseIter j n₀ < nafEscapeBound (2 * R) :=
  cycle_lt_bound_of_nafWeight_le (by omega) hodd fun j =>
    le_trans (nafWeight_le_two_mul_bitRuns1 _) (by have := hbound j; omega)

theorem cycle_lt_bound_of_popcount_le {P n₀ : ℕ} (hP : 2 ≤ P) (hodd : Odd n₀)
    (hbound : ∀ j : ℕ, popcount (syracuseIter j n₀) ≤ P) :
    ∀ j : ℕ, syracuseIter j n₀ < nafEscapeBound P :=
  cycle_lt_bound_of_nafWeight_le hP hodd fun j =>
    le_trans (nafWeight_le_popcount _) (hbound j)

/-- **Theorem 2.7 (Universal Divergent-Orbit Complexity Unboundedness — ZERO Baker, ZERO PNT!)**:
EVERY unbounded (divergent) odd Syracuse orbit (`¬ SyracuseBoundedOrbit n₀`) has simultaneously
UNBOUNDED signed-digit `nafWeight`, UNBOUNDED `bitRuns1`, AND UNBOUNDED binary `popcount`! -/
theorem divergent_orbit_unbounded_nafWeight_runs1_popcount {n₀ : ℕ} (hodd : Odd n₀)
    (hdiv : ¬ SyracuseBoundedOrbit n₀) :
    (∀ W : ℕ, ∃ t : ℕ, W < nafWeight (syracuseIter t n₀)) ∧
    (∀ R : ℕ, ∃ t : ℕ, R < bitRuns1 (syracuseIter t n₀)) ∧
    (∀ P : ℕ, ∃ t : ℕ, P < popcount (syracuseIter t n₀)) := by
  have hnaf : ∀ W : ℕ, ∃ t : ℕ, W < nafWeight (syracuseIter t n₀) := by
    intro W
    by_contra hall
    push Not at hall
    have hW2 : 2 ≤ max W 2 := le_max_right W 2
    have hbdd : ∀ j, nafWeight (syracuseIter j n₀) ≤ max W 2 := fun j =>
      le_trans (hall j) (le_max_left W 2)
    have hlt := cycle_lt_bound_of_nafWeight_le hW2 hodd hbdd
    exact hdiv ⟨nafEscapeBound (max W 2), fun j => le_of_lt (hlt j)⟩
  refine ⟨hnaf, ?_, ?_⟩
  · intro R
    rcases hnaf (2 * R) with ⟨t, ht⟩
    have hle := nafWeight_le_two_mul_bitRuns1 (syracuseIter t n₀)
    exact ⟨t, by omega⟩
  · intro P
    rcases hnaf P with ⟨t, ht⟩
    have hle := nafWeight_le_popcount (syracuseIter t n₀)
    exact ⟨t, by omega⟩

/-! ### Exact Sharp `T_NAF*(1) = 1`, `T_NAF*(2) = 3`, `T_NAF*(3) = 5` & Unconditional All-`K` `nafWeight ≤ 4` / `bitRuns1 ≤ 2` Cycle Elimination -/

/-- Recursive bounded-NAF-gap checker over ALL `NafGen G (rem + 1) n` starting from top digit `1`. -/
private def checkNafGenRec (G : ℕ) (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, n => P n
  | rem + 1, n =>
    (List.range (G - 1)).all fun idx =>
      let g := idx + 2
      let m := n * 2 ^ g
      checkNafGenRec G P rem (m + 1) && checkNafGenRec G P rem (m - 1)

private theorem checkNafGenRec_add (G : ℕ) (P : ℕ → Bool) (a b n : ℕ) :
    checkNafGenRec G P (a + b) n =
      checkNafGenRec G (fun m => checkNafGenRec G P b m) a n := by
  induction a generalizing n with
  | zero => simp [checkNafGenRec]
  | succ a ih =>
    simp only [Nat.succ_add, checkNafGenRec]
    congr 1
    funext idx
    rw [ih, ih]

private theorem checkNafGenRec_sound {G : ℕ} :
    ∀ {k n : ℕ}, NafGen G (k + 1) n →
      ∀ {P : ℕ → Bool}, checkNafGenRec G P k 1 = true → P n = true := by
  intro k
  induction k with
  | zero =>
    intro n hgen P hchk
    cases hgen with
    | one => exact hchk
    | step h' _ _ _ => cases h'
  | succ k ih =>
    intro n hgen P hchk
    cases hgen with
    | @step k' n' g s h' hg1 hg2 hs =>
      rw [checkNafGenRec_add G P k 1 1] at hchk
      have h1 : checkNafGenRec G P 1 n' = true := ih h' hchk
      simp only [checkNafGenRec, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h1
      have hmem : g - 2 < G - 1 := by omega
      have hpair := h1 (g - 2) hmem
      have hg_eq : g - 2 + 2 = g := by omega
      rw [hg_eq] at hpair
      have hn'_pos : 1 ≤ n' := h'.pos
      have h4 : 4 ≤ 2 ^ g := by
        calc (4 : ℕ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hg1
      rcases hs with rfl | rfl
      · have heq : ((1 : ℤ) + (2 ^ g : ℤ) * n').natAbs = n' * 2 ^ g + 1 := by
          have hz : (1 : ℤ) + (2 ^ g : ℤ) * n' = ((n' * 2 ^ g + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hz, Int.natAbs_natCast]
        rw [heq]; exact hpair.1
      · have heq : ((-1 : ℤ) + (2 ^ g : ℤ) * n').natAbs = n' * 2 ^ g - 1 := by
          have hge1 : 1 ≤ n' * 2 ^ g := Nat.mul_pos hn'_pos (Nat.pow_pos (by decide))
          have hmul_z : (2 ^ g : ℤ) * (n' : ℤ) = ((n' * 2 ^ g : ℕ) : ℤ) := by push_cast; ring
          have hz : (-1 : ℤ) + (2 ^ g : ℤ) * n' = ((n' * 2 ^ g - 1 : ℕ) : ℤ) := by
            rw [hmul_z]; omega
          rw [hz, Int.natAbs_natCast]
        rw [heq]; exact hpair.2

/-- Fast fuel-64 kernel-friendly NAF weight checker (`nafWeightFast n = nafWeight n` for `n < 2^64`). -/
private def nafWeightFast (n : ℕ) : ℕ :=
  nafWeightAux 64 n

/-- Fast fuel-64 kernel-friendly `stripTwos` (`stripTwosFast 64 m = stripTwos m` whenever output is odd). -/
private def stripTwosFast : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then stripTwosFast fuel (n / 2) else n

private theorem stripTwosFast_sound :
    ∀ (f m : ℕ), 0 < m → stripTwosFast f m % 2 = 1 → stripTwosFast f m = stripTwos m := by
  intro f
  induction f with
  | zero =>
    intro m _ hodd
    exact (stripTwos_odd_self hodd).symm
  | succ f ih =>
    intro m hm hodd
    simp only [stripTwosFast] at hodd ⊢
    split_ifs at hodd ⊢ with hev
    · rw [stripTwos_even (by omega) hev]
      exact ih (m / 2) (by omega) hodd
    · exact (stripTwos_odd_self (by omega)).symm

/-- Sound `×3` escape checker: returns `true` only if `∃ t ≤ T, M + 1 ≤ nafWeight (3 ^ t * B)`. -/
private def checkMul3NafEsc (M : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < 2 ^ 64) && decide (M + 1 ≤ nafWeightFast x)
  | T + 1, x =>
    (decide (x < 2 ^ 64) && decide (M + 1 ≤ nafWeightFast x)) ||
    checkMul3NafEsc M T (3 * x)

private theorem checkMul3NafEsc_sound (M : ℕ) :
    ∀ (T x : ℕ), checkMul3NafEsc M T x = true →
      ∃ t ≤ T, M + 1 ≤ nafWeight (3 ^ t * x) := by
  intro T
  induction T with
  | zero =>
    intro x h
    simp only [checkMul3NafEsc, nafWeightFast, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨0, le_rfl, by simpa [nafWeight_eq_aux_of_lt_two_pow h.1] using h.2⟩
  | succ T ih =>
    intro x h
    simp only [checkMul3NafEsc, nafWeightFast, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hlt, hge⟩ | hrec
    · exact ⟨0, Nat.zero_le _, by simpa [nafWeight_eq_aux_of_lt_two_pow hlt] using hge⟩
    · rcases ih (3 * x) hrec with ⟨t, ht, hgt⟩
      exact ⟨t + 1, by omega, by rwa [pow_succ, mul_assoc]⟩

/-- **Exact Sharp `T_NAF*(2) = 3`**: for EVERY `B ≥ 1`, `∃ t ≤ 3, 3 ≤ nafWeight (3 ^ t * B)`!
(Only `5` bounded-gap candidates!) -/
theorem sharp_mul_three_pow_nafWeight_gt_two {B : ℕ} (hB : 1 ≤ B) :
    ∃ t ≤ 3, 3 ≤ nafWeight (3 ^ t * B) := by
  set B' := stripTwos B
  have hB_eq : 2 ^ twoVal B * B' = B := twoVal_mul_stripTwos B
  have hB'_odd : B' % 2 = 1 := stripTwos_mod_two hB
  have hred : ∀ t, nafWeight (3 ^ t * B) = nafWeight (3 ^ t * B') := fun t => by
    rw [← hB_eq, show 3 ^ t * (2 ^ twoVal B * B') = 2 ^ twoVal B * (3 ^ t * B') by ring,
        nafWeight_two_pow_mul]
  by_cases hgt : 3 ≤ nafWeight B'
  · exact ⟨0, Nat.zero_le _, by rw [hred 0, pow_zero, one_mul]; exact hgt⟩
  · rcases naf_split_or_nafGen (G := 4) (by decide) hB'_odd rfl with hgen | ⟨X, Y, s, hXodd, hYodd, hBeq, _, hsep⟩
    · -- `NafGen 3 (nafWeight B') B'` with `nafWeight B' ∈ {1, 2}`: check `1 + 4 = 5` cases!
      have hchk1 : checkNafGenRec 3 (checkMul3NafEsc 2 3) 0 1 = true := by decide
      have hchk2 : checkNafGenRec 3 (checkMul3NafEsc 2 3) 1 1 = true := by decide
      have hpos : 1 ≤ nafWeight B' := nafWeight_pos_iff.mpr (by omega)
      have hcase : nafWeight B' = 1 ∨ nafWeight B' = 2 := by omega
      rcases hcase with h1 | h2
      · rw [h1] at hgen
        rcases checkMul3NafEsc_sound 2 3 B' (checkNafGenRec_sound hgen hchk1) with ⟨t, ht, hge⟩
        exact ⟨t, ht, by rwa [hred t]⟩
      · rw [h2] at hgen
        rcases checkMul3NafEsc_sound 2 3 B' (checkNafGenRec_sound hgen hchk2) with ⟨t, ht, hge⟩
        exact ⟨t, ht, by rwa [hred t]⟩
    · -- Gap `≥ 4`: `3^1 = 3 ≤ 4 = 2^(4-2)`, so `t = 0` or `t = 1` hits `nafWeight ≥ 3`!
      rcases exists_mul_three_pow_nafWeight_gt 1 (by decide) Y (by omega) with ⟨t, ht, hgtY⟩
      have ht1 : t ≤ 1 := by simpa [nafMul3Steps] using ht
      have h3t_le : 3 ^ t ≤ 4 := by
        have : t = 0 ∨ t = 1 := by omega
        rcases this with rfl | rfl <;> norm_num
      have h3tX_le : 3 * ((3 ^ t : ℤ) * X).natAbs ≤ 2 ^ s := by
        have habs : ((3 ^ t : ℤ) * X).natAbs = 3 ^ t * X.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
        rw [habs]
        have h1 : 3 * (3 ^ t * X.natAbs) ≤ 3 * (4 * X.natAbs) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right X.natAbs h3t_le)
        norm_num at hsep; omega
      have hadd := nafWeight_signed_add s ((3 ^ t : ℤ) * X) (3 ^ t * Y) h3tX_le
      have hmul : ((3 ^ t : ℤ) * X + (2 ^ s : ℤ) * (3 ^ t * Y : ℕ)).natAbs = 3 ^ t * B' := by
        have hz : (3 ^ t : ℤ) * X + (2 ^ s : ℤ) * (3 ^ t * Y : ℕ) = ((3 ^ t * B' : ℕ) : ℤ) := by
          push_cast; rw [hBeq]; ring
        rw [hz, Int.natAbs_natCast]
      rw [hmul] at hadd
      have hXpos : 1 ≤ nafWeight ((3 ^ t : ℤ) * X).natAbs := nafWeight_pos_iff.mpr (by
        have hne : X ≠ 0 := by intro h0; subst h0; omega
        rw [Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.mul_pos (Nat.pow_pos (by decide)) (Int.natAbs_pos.mpr hne))
      exact ⟨t, by omega, by rw [hred t, hadd]; omega⟩

/-- **Exact Sharp `T_NAF*(3) = 5`**: for EVERY `B ≥ 1`, `∃ t ≤ 5, 4 ≤ nafWeight (3 ^ t * B)`!
(Only `111` bounded-gap candidates!) -/
theorem sharp_mul_three_pow_nafWeight_gt_three {B : ℕ} (hB : 1 ≤ B) :
    ∃ t ≤ 5, 4 ≤ nafWeight (3 ^ t * B) := by
  set B' := stripTwos B
  have hB_eq : 2 ^ twoVal B * B' = B := twoVal_mul_stripTwos B
  have hB'_odd : B' % 2 = 1 := stripTwos_mod_two hB
  have hred : ∀ t, nafWeight (3 ^ t * B) = nafWeight (3 ^ t * B') := fun t => by
    rw [← hB_eq, show 3 ^ t * (2 ^ twoVal B * B') = 2 ^ twoVal B * (3 ^ t * B') by ring,
        nafWeight_two_pow_mul]
  by_cases hgt : 4 ≤ nafWeight B'
  · exact ⟨0, Nat.zero_le _, by rw [hred 0, pow_zero, one_mul]; exact hgt⟩
  · rcases naf_split_or_nafGen (G := 7) (by decide) hB'_odd rfl with hgen | ⟨X, Y, s, hXodd, hYodd, hBeq, _, hsep⟩
    · -- `NafGen 6 (nafWeight B') B'` with `nafWeight B' ∈ {1, 2, 3}`: check `1 + 10 + 100 = 111` cases!
      have hchk1 : checkNafGenRec 6 (checkMul3NafEsc 3 5) 0 1 = true := by decide
      have hchk2 : checkNafGenRec 6 (checkMul3NafEsc 3 5) 1 1 = true := by decide
      have hchk3 : checkNafGenRec 6 (checkMul3NafEsc 3 5) 2 1 = true := by decide
      have hpos : 1 ≤ nafWeight B' := nafWeight_pos_iff.mpr (by omega)
      have hcase : nafWeight B' = 1 ∨ nafWeight B' = 2 ∨ nafWeight B' = 3 := by omega
      rcases hcase with h1 | h2 | h3
      · rw [h1] at hgen
        rcases checkMul3NafEsc_sound 3 5 B' (checkNafGenRec_sound hgen hchk1) with ⟨t, ht, hge⟩
        exact ⟨t, ht, by rwa [hred t]⟩
      · rw [h2] at hgen
        rcases checkMul3NafEsc_sound 3 5 B' (checkNafGenRec_sound hgen hchk2) with ⟨t, ht, hge⟩
        exact ⟨t, ht, by rwa [hred t]⟩
      · rw [h3] at hgen
        rcases checkMul3NafEsc_sound 3 5 B' (checkNafGenRec_sound hgen hchk3) with ⟨t, ht, hge⟩
        exact ⟨t, ht, by rwa [hred t]⟩
    · -- Gap `≥ 7`: `3^3 = 27 ≤ 32 = 2^(7-2)`, apply `sharp_mul_three_pow_nafWeight_gt_two` to `Y`!
      rcases sharp_mul_three_pow_nafWeight_gt_two (B := Y) (by omega) with ⟨t, ht3, hgtY⟩
      have h3t_le : 3 ^ t ≤ 32 := by
        calc 3 ^ t ≤ 3 ^ 3 := Nat.pow_le_pow_right (by decide) ht3
          _ ≤ 32 := by norm_num
      have h3tX_le : 3 * ((3 ^ t : ℤ) * X).natAbs ≤ 2 ^ s := by
        have habs : ((3 ^ t : ℤ) * X).natAbs = 3 ^ t * X.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
        rw [habs]
        have h1 : 3 * (3 ^ t * X.natAbs) ≤ 3 * (32 * X.natAbs) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right X.natAbs h3t_le)
        norm_num at hsep; omega
      have hadd := nafWeight_signed_add s ((3 ^ t : ℤ) * X) (3 ^ t * Y) h3tX_le
      have hmul : ((3 ^ t : ℤ) * X + (2 ^ s : ℤ) * (3 ^ t * Y : ℕ)).natAbs = 3 ^ t * B' := by
        have hz : (3 ^ t : ℤ) * X + (2 ^ s : ℤ) * (3 ^ t * Y : ℕ) = ((3 ^ t * B' : ℕ) : ℤ) := by
          push_cast; rw [hBeq]; ring
        rw [hz, Int.natAbs_natCast]
      rw [hmul] at hadd
      have hXpos : 1 ≤ nafWeight ((3 ^ t : ℤ) * X).natAbs := nafWeight_pos_iff.mpr (by
        have hne : X ≠ 0 := by intro h0; subst h0; omega
        rw [Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.mul_pos (Nat.pow_pos (by decide)) (Int.natAbs_pos.mpr hne))
      exact ⟨t, by omega, by rw [hred t, hadd]; omega⟩

/-- Sound Syracuse `nafWeight ≤ W` escape-or-hit-1 checker (`fuel` steps). -/
private def checkSyrNafEsc (W : ℕ) : ℕ → ℕ → Bool
  | 0, n => decide (n = 1) || (decide (n < 2 ^ 64) && decide (W + 1 ≤ nafWeightFast n))
  | fuel + 1, n =>
    if n = 1 then true
    else if decide (n < 2 ^ 64) && decide (W + 1 ≤ nafWeightFast n) then true
    else
      let nxt := stripTwosFast 64 (3 * n + 1)
      decide (nxt % 2 = 1) && checkSyrNafEsc W fuel nxt

private theorem checkSyrNafEsc_sound (W : ℕ) :
    ∀ (fuel n : ℕ), checkSyrNafEsc W fuel n = true →
      ∃ t ≤ fuel, syracuseIter t n = 1 ∨ W + 1 ≤ nafWeight (syracuseIter t n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n h
    simp only [checkSyrNafEsc, nafWeightFast, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | ⟨hlt, hge⟩
    · exact ⟨0, le_rfl, Or.inl rfl⟩
    · exact ⟨0, le_rfl, Or.inr (by simpa [syracuseIter_zero, nafWeight_eq_aux_of_lt_two_pow hlt] using hge)⟩
  | succ fuel ih =>
    intro n h
    simp only [checkSyrNafEsc] at h
    split_ifs at h with h1 hgt
    · exact ⟨0, Nat.zero_le _, Or.inl h1⟩
    · simp only [nafWeightFast, Bool.and_eq_true, decide_eq_true_eq] at hgt
      exact ⟨0, Nat.zero_le _, Or.inr (by simpa [syracuseIter_zero, nafWeight_eq_aux_of_lt_two_pow hgt.1] using hgt.2)⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hsyr : stripTwosFast 64 (3 * n + 1) = syracuseStep n :=
        stripTwosFast_sound 64 (3 * n + 1) (by omega) h.1
      rw [hsyr] at h
      rcases ih (syracuseStep n) h.2 with ⟨t, ht, hres⟩
      exact ⟨t + 1, by omega, by simpa [syracuseIter_succ] using hres⟩

private theorem hchk4_g2p : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 5 = true := by decide
private theorem hchk4_g2m : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 3 = true := by decide
private theorem hchk4_g3p : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 9 = true := by decide
private theorem hchk4_g3m : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 7 = true := by decide
private theorem hchk4_g4p : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 17 = true := by decide
private theorem hchk4_g4m : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 15 = true := by decide
private theorem hchk4_g5p : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 33 = true := by decide
private theorem hchk4_g5m : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 31 = true := by decide
private theorem hchk4_g6p : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 65 = true := by decide
private theorem hchk4_g6m : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 63 = true := by decide
private theorem hchk4_g7p : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 129 = true := by decide
private theorem hchk4_g7m : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 127 = true := by decide
private theorem hchk4_g8p : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 257 = true := by decide
private theorem hchk4_g8m : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 255 = true := by decide
private theorem hchk4_g9p : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 513 = true := by decide
private theorem hchk4_g9m : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 511 = true := by decide
private theorem hchk4_g10p : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 1025 = true := by decide
private theorem hchk4_g10m : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 1023 = true := by decide
private theorem hchk4_g11p : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 2049 = true := by decide
private theorem hchk4_g11m : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 2047 = true := by decide

private theorem hchk4_all : checkNafGenRec 11 (checkSyrNafEsc 4 18) 3 1 = true := by
  rw [checkNafGenRec]
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true]
  intro idx hidx
  have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨
      idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hchk4_g2p, hchk4_g2m⟩
  · exact ⟨hchk4_g3p, hchk4_g3m⟩
  · exact ⟨hchk4_g4p, hchk4_g4m⟩
  · exact ⟨hchk4_g5p, hchk4_g5m⟩
  · exact ⟨hchk4_g6p, hchk4_g6m⟩
  · exact ⟨hchk4_g7p, hchk4_g7m⟩
  · exact ⟨hchk4_g8p, hchk4_g8m⟩
  · exact ⟨hchk4_g9p, hchk4_g9m⟩
  · exact ⟨hchk4_g10p, hchk4_g10m⟩
  · exact ⟨hchk4_g11p, hchk4_g11m⟩

/-- **Theorem 2.8 (Universal Exact `≤ 18`-Step Escape from `nafWeight ≤ 4` for ALL Odd `n ≥ 1`!)**:
ZERO valley floor, ZERO sieve, ZERO Baker, ZERO PNT!
For EVERY odd `n : ℕ` (`n % 2 = 1`), within at most `18` Syracuse steps, `syracuseIter t n` EITHER
reaches `1` OR exceeds `nafWeight = 4` (`5 ≤ nafWeight (syracuseIter t n)`)! -/
theorem every_odd_escapes_nafWeight_le_four {n : ℕ} (hodd : n % 2 = 1) :
    ∃ t ≤ 18, syracuseIter t n = 1 ∨ 5 ≤ nafWeight (syracuseIter t n) := by
  by_cases hgt : 5 ≤ nafWeight n
  · exact ⟨0, Nat.zero_le _, Or.inr (by simpa [syracuseIter_zero] using hgt)⟩
  · -- Split at gap `G = 12` (`2 * 5 + 2 = 12`, since `T_NAF*(3) = 5`!):
    rcases naf_split_or_nafGen (G := 12) (by decide) hodd rfl with hgen | ⟨A, B, s, hAodd, hBodd, hneq, _, hsep⟩
    · -- Bounded-gap case: `NafGen 11 (nafWeight n) n`, `nafWeight n ∈ {1, 2, 3, 4}` (`8,421` nodes total!).
      have hchk1 : checkNafGenRec 11 (checkSyrNafEsc 4 18) 0 1 = true := by decide
      have hchk2 : checkNafGenRec 11 (checkSyrNafEsc 4 18) 1 1 = true := by decide
      have hchk3 : checkNafGenRec 11 (checkSyrNafEsc 4 18) 2 1 = true := by decide
      have hpos : 1 ≤ nafWeight n := nafWeight_pos_iff.mpr (by omega)
      have hcase : nafWeight n = 1 ∨ nafWeight n = 2 ∨ nafWeight n = 3 ∨ nafWeight n = 4 := by omega
      rcases hcase with h1 | h2 | h3 | h4
      · rw [h1] at hgen; exact checkSyrNafEsc_sound 4 18 n (checkNafGenRec_sound hgen hchk1)
      · rw [h2] at hgen; exact checkSyrNafEsc_sound 4 18 n (checkNafGenRec_sound hgen hchk2)
      · rw [h3] at hgen; exact checkSyrNafEsc_sound 4 18 n (checkNafGenRec_sound hgen hchk3)
      · rw [h4] at hgen; exact checkSyrNafEsc_sound 4 18 n (checkNafGenRec_sound hgen hchk4_all)
    · -- Large-gap case (`G = 12`): decouple `T = 5` steps (`4^5 = 2^10 = 2^(12-2)`) and apply `T_NAF*(3) = 5`!
      have hsep' : 3 * 4 ^ 5 * A.natAbs ≤ 2 ^ s := by norm_num at hsep ⊢; omega
      have hdec := syracuseIter_signed_gap_decouple hAodd hBodd hneq hsep'
      rcases sharp_mul_three_pow_nafWeight_gt_three (B := B) (by omega) with ⟨t, ht5, hgtB⟩
      rcases hdec t ht5 with ⟨_, _, _, _, _, _, hge⟩
      exact ⟨t, by omega, Or.inr (by omega)⟩

/-- **Theorem 2.9 (UNCONDITIONAL ZERO-SIEVE ALL-`K` `nafWeight ≤ 4` CYCLE ELIMINATION!)**:
NO nontrivial positive odd `3x + 1` cycle (`n₀ > 1`, arbitrary period `K ≥ 1`, arbitrary wave count,
UNBOUNDED popcount!) can stay within `nafWeight ≤ 4`! Equivalently, EVERY nontrivial `3x + 1`
cycle MUST contain an element with `nafWeight ≥ 5`!
- **Sharply separates `3x + 1` from BOTH nontrivial `3x - 1` cycles**: `{5, 7}` (`max nafWeight = 2`)
  AND `{17, 25, 37, 55, 41, 61, 91}` (`max nafWeight = 4`)! -/
theorem no_nontrivial_cycle_nafWeight_le_four {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀)
    (hnaf : ∀ j : ℕ, nafWeight (syracuseIter j n₀) ≤ 4) : False := by
  rcases every_odd_escapes_nafWeight_le_four (Nat.odd_iff.mp hodd) with ⟨t, _, h1 | h5⟩
  · -- Reaching `1` contradicts `n₀ > 1` on a cycle!
    have h1fix : ∀ u, syracuseIter u 1 = 1 := by
      intro u; induction u with
      | zero => rfl
      | succ u ih => rw [syracuseIter_succ', ih]; decide
    have hmod_cyc : ∀ q, syracuseIter (q * K) n₀ = n₀ := by
      intro q; induction q with
      | zero => simp [syracuseIter_zero]
      | succ q ih => rw [Nat.succ_mul, add_comm, syracuseIter_add, ih, hcyc]
    have hback : syracuseIter ((t + 1) * K - t) (syracuseIter t n₀) = n₀ := by
      have hge : t ≤ (t + 1) * K := by nlinarith
      rw [← syracuseIter_add, Nat.sub_add_cancel hge, hmod_cyc (t + 1)]
    rw [h1, h1fix] at hback; omega
  · have hle := hnaf t; omega

/-- **Corollary 2.10 (UNCONDITIONAL ZERO-SIEVE ALL-`K` `bitRuns1 ≤ 2` CYCLE ELIMINATION!)**:
NO nontrivial positive odd `3x + 1` cycle (`∀ K ≥ 1`, UNBOUNDED popcount!) can stay within at most
`2` maximal `1`-runs (`∀ j, bitRuns1 (syracuseIter j n₀) ≤ 2`)! Every nontrivial `3x + 1` cycle
MUST contain an element with `bitRuns1 ≥ 3`! (Sharply separates `3x + 1` from `3x - 1`'s `{5, 7}`!) -/
theorem no_nontrivial_cycle_bitRuns1_le_two {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀)
    (hr : ∀ j : ℕ, bitRuns1 (syracuseIter j n₀) ≤ 2) : False :=
  no_nontrivial_cycle_nafWeight_le_four hn hodd hK hcyc fun j =>
    le_trans (nafWeight_le_two_mul_bitRuns1 _) (by have := hr j; omega)

/-- **Explicit `3x - 1` Sharpness Witness for Theorems 2.9 & 2.10**:
BOTH nontrivial `3x - 1` cycles violate our `3x + 1` bounds:
`{5, 7}` satisfies `nafWeight ≤ 2` and `bitRuns1 ≤ 2`, AND
`{17, 25, 37, 55, 41, 61, 91}` satisfies `nafWeight ≤ 4` (`[2, 3, 3, 3, 3, 3, 4]`)! -/
theorem three_x_minus_one_nafWeight_runs1_sharpness_witness :
    (nafWeight 5 = 2 ∧ nafWeight 7 = 2 ∧ bitRuns1 5 = 2 ∧ bitRuns1 7 = 1) ∧
    (nafWeight 17 = 2 ∧ nafWeight 25 = 3 ∧ nafWeight 37 = 3 ∧ nafWeight 55 = 3 ∧
     nafWeight 41 = 3 ∧ nafWeight 61 = 3 ∧ nafWeight 91 = 4) := by
  decide

end SignedDigitNAF

/-!
## §3. Exact Base-`3` Digit-Sum (`base3Sum`) Cycle Conservation, Universal `×2` Base-`3` Growth, & Bounded-Valuation Effective Finiteness
-/

section Base3DigitSumTheory

/-- Fuel-bounded sum of base-`3` digits of `n : ℕ`. -/
def base3SumAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 3 + base3SumAux fuel (n / 3)

/-- Sum of base-`3` digits `s₃(n)` of `n : ℕ`. -/
def base3Sum (n : ℕ) : ℕ :=
  base3SumAux (n + 1) n

private theorem base3SumAux_eq_of_lt_three_pow :
    ∀ {f₁ f₂ n : ℕ}, n < 3 ^ f₁ → n < 3 ^ f₂ →
      base3SumAux f₁ n = base3SumAux f₂ n := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ n h1 h2
    have hn0 : n = 0 := by simp at h1; omega
    subst hn0; cases f₂ <;> simp [base3SumAux]
  | succ f₁ ih =>
    intro f₂ n h1 h2
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by simp at h2; omega
      subst hn0; simp [base3SumAux]
    | succ f₂ =>
      simp only [base3SumAux]
      split_ifs with h0
      · rfl
      · congr 1
        exact ih (by rw [pow_succ'] at h1; omega) (by rw [pow_succ'] at h2; omega)

private theorem lt_three_pow_succ (n : ℕ) : n < 3 ^ (n + 1) := by
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self (n := n)
  have h2 : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by decide) n
  have h3 : 3 ^ n < 3 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

theorem base3Sum_eq_aux_of_lt_three_pow {f n : ℕ} (h : n < 3 ^ f) :
    base3Sum n = base3SumAux f n :=
  base3SumAux_eq_of_lt_three_pow (lt_three_pow_succ n) h

theorem base3Sum_zero : base3Sum 0 = 0 := rfl

theorem base3Sum_one : base3Sum 1 = 1 := rfl

theorem base3Sum_three_mul_add {n r : ℕ} (hr : r < 3) :
    base3Sum (3 * n + r) = base3Sum n + r := by
  rcases Nat.eq_zero_or_pos (3 * n + r) with h0 | hpos
  · have hn0 : n = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hn0 hr0; rfl
  · have hlt : 3 * n + r < 3 ^ (3 * n + r + 1) := lt_three_pow_succ _
    rw [base3Sum_eq_aux_of_lt_three_pow hlt]
    simp only [base3SumAux, show 3 * n + r ≠ 0 by omega, ↓reduceIte,
        show (3 * n + r) % 3 = r by omega, show (3 * n + r) / 3 = n by omega]
    rw [← base3Sum_eq_aux_of_lt_three_pow (by rw [pow_succ'] at hlt; omega), add_comm]

theorem base3Sum_three_mul (n : ℕ) : base3Sum (3 * n) = base3Sum n := by
  simpa using base3Sum_three_mul_add (n := n) (r := 0) (by decide)

theorem base3Sum_three_pow_mul (k n : ℕ) : base3Sum (3 ^ k * n) = base3Sum n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, base3Sum_three_mul, ih]

/-- **Exact Zero-Carry Collatz Base-`3` Identity**: `s₃(3 * n + 1) = s₃(n) + 1` for EVERY `n : ℕ`! -/
theorem base3Sum_three_mul_add_one (n : ℕ) : base3Sum (3 * n + 1) = base3Sum n + 1 :=
  base3Sum_three_mul_add (by decide)

theorem base3Sum_pos_iff {n : ℕ} : 0 < base3Sum n ↔ 0 < n := by
  have hpos : ∀ m : ℕ, 0 < m → 0 < base3Sum m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hde : m = 3 * (m / 3) + m % 3 := by omega
      conv_rhs => rw [hde]
      rw [base3Sum_three_mul_add (Nat.mod_lt m (by decide))]
      rcases Nat.eq_zero_or_pos (m % 3) with h0 | hp
      · have hih := ih (m / 3) (by omega) (by omega); omega
      · omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [base3Sum_zero]
  · exact ⟨fun _ => hn, fun _ => hpos n hn⟩

/-- **Exact Base-`3` Parity Law**: `base3Sum n % 2 = n % 2` for EVERY `n : ℕ`
(hence every odd `n` has odd `base3Sum n`, in particular `base3Sum n ≠ 2`!). -/
theorem base3Sum_mod_two (n : ℕ) : base3Sum n % 2 = n % 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · have hde : n = 3 * (n / 3) + n % 3 := by omega
      conv_lhs => rw [hde]
      rw [base3Sum_three_mul_add (Nat.mod_lt n (by decide))]
      have hih := ih (n / 3) (by omega)
      omega

theorem base3Sum_eq_one_iff_pow_three {n : ℕ} : base3Sum n = 1 ↔ ∃ k : ℕ, n = 3 ^ k := by
  constructor
  · intro h1
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [base3Sum_zero] at h1
      · have hde : n = 3 * (n / 3) + n % 3 := by omega
        rw [hde, base3Sum_three_mul_add (Nat.mod_lt n (by decide))] at h1
        rcases Nat.eq_zero_or_pos (n % 3) with hr0 | hrpos
        · rcases ih (n / 3) (by omega) (by omega) with ⟨k, hk⟩
          exact ⟨k + 1, by rw [pow_succ', ← hk]; omega⟩
        · have hdiv0 : n / 3 = 0 := by
            by_contra hne
            have := base3Sum_pos_iff.mpr (Nat.pos_of_ne_zero hne); omega
          exact ⟨0, by omega⟩
  · rintro ⟨k, rfl⟩
    have := base3Sum_three_pow_mul k 1
    simpa [base3Sum_one] using this

/-- Disjoint base-`3` block additivity: `r < 3^k → base3Sum (r + 3^k * m) = base3Sum r + base3Sum m`. -/
theorem base3Sum_add_three_pow_mul {k r m : ℕ} (hr : r < 3 ^ k) :
    base3Sum (r + 3 ^ k * m) = base3Sum r + base3Sum m := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp [base3Sum_zero]
  | succ k ih =>
    have hdiv_lt : r / 3 < 3 ^ k := by rw [pow_succ'] at hr; omega
    have hsplit : r + 3 ^ (k + 1) * m = 3 * (r / 3 + 3 ^ k * m) + r % 3 := by
      rw [pow_succ', mul_assoc]; omega
    have hr_eq : r = 3 * (r / 3) + r % 3 := by omega
    rw [hsplit, base3Sum_three_mul_add (Nat.mod_lt r (by decide)), ih hdiv_lt]
    conv_rhs => rw [hr_eq, base3Sum_three_mul_add (Nat.mod_lt r (by decide))]
    omega

/-- Fuel-bounded base-`3` addition carry counter for `a + b + cin`. -/
def base3CarriesFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | k + 1, cin, a, b =>
    let cout := (a % 3 + b % 3 + cin) / 3
    cout + base3CarriesFuel k cout (a / 3) (b / 3)

/-- Total base-`3` addition carries when computing `a + b`. -/
def base3Carries (a b : ℕ) : ℕ :=
  base3CarriesFuel (a + b + 1) 0 a b

private theorem base3CarriesFuel_kummer :
    ∀ (k cin a b : ℕ), cin ≤ 1 → a + b + cin < 3 ^ k →
      base3Sum (a + b + cin) + 2 * base3CarriesFuel k cin a b =
        base3Sum a + base3Sum b + cin := by
  intro k
  induction k with
  | zero =>
    intro cin a b _ hlt
    simp at hlt
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : cin = 0 := by omega
    subst ha hb hc; simp [base3CarriesFuel, base3Sum_zero]
  | succ k ih =>
    intro cin a b hcin hlt
    simp only [base3CarriesFuel]
    set cout := (a % 3 + b % 3 + cin) / 3
    set d := (a % 3 + b % 3 + cin) % 3
    have hcout_le : cout ≤ 1 := by omega
    have hd_lt : d < 3 := Nat.mod_lt _ (by decide)
    have hdecomp : a + b + cin = 3 * (a / 3 + b / 3 + cout) + d := by omega
    have hlt' : a / 3 + b / 3 + cout < 3 ^ k := by rw [pow_succ'] at hlt; omega
    have hih := ih cout (a / 3) (b / 3) hcout_le hlt'
    have hs_sum : base3Sum (a + b + cin) = base3Sum (a / 3 + b / 3 + cout) + d := by
      rw [hdecomp]; exact base3Sum_three_mul_add hd_lt
    have hs_a : base3Sum a = base3Sum (a / 3) + a % 3 := by
      conv_lhs => rw [show a = 3 * (a / 3) + a % 3 by omega]
      exact base3Sum_three_mul_add (Nat.mod_lt a (by decide))
    have hs_b : base3Sum b = base3Sum (b / 3) + b % 3 := by
      conv_lhs => rw [show b = 3 * (b / 3) + b % 3 by omega]
      exact base3Sum_three_mul_add (Nat.mod_lt b (by decide))
    omega

/-- **Kummer's Base-`3` Carry Theorem (`kummer_base3Carries`)**:
for ALL `a, b : ℕ`, `base3Sum (a + b) + 2 * base3Carries a b = base3Sum a + base3Sum b`! -/
theorem kummer_base3Carries (a b : ℕ) :
    base3Sum (a + b) + 2 * base3Carries a b = base3Sum a + base3Sum b := by
  have hlt : a + b + 0 < 3 ^ (a + b + 1) := by
    simpa using lt_three_pow_succ (a + b)
  simpa [base3Carries] using base3CarriesFuel_kummer (a + b + 1) 0 a b (by decide) hlt

/-- Exact doubling identity in base `3`: `base3Sum (2 * m) + 2 * base3Carries m m = 2 * base3Sum m`. -/
theorem base3Sum_two_mul_add_carries (m : ℕ) :
    base3Sum (2 * m) + 2 * base3Carries m m = 2 * base3Sum m := by
  have h := kummer_base3Carries m m
  rw [show m + m = 2 * m by omega] at h
  omega

/-- Iterated base-`3` `2^v` multiplication carry identity:
`base3Sum (2^v * m) + 2 * ∑_{t < v} base3Carries (2^t * m) (2^t * m) = base3Sum m + ∑_{t < v} base3Sum (2^t * m)`. -/
theorem base3Sum_two_pow_mul_kummer (v m : ℕ) :
    base3Sum (2 ^ v * m) + 2 * (∑ t ∈ Finset.range v, base3Carries (2 ^ t * m) (2 ^ t * m)) =
      base3Sum m + ∑ t ∈ Finset.range v, base3Sum (2 ^ t * m) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ', mul_assoc]
    have hstep := base3Sum_two_mul_add_carries (2 ^ v * m)
    omega

/-- **Theorem 3.1 (Exact Base-`3` Digit-Sum Cycle Conservation Law for `3x + 1`)**:
for EVERY `K ≥ 1` and EVERY `3x + 1` Syracuse `K`-cycle (`syracuseIter K n₀ = n₀`),
summing over all even steps `2^t * n_{j+1}` (`0 ≤ t < syracuseVal n_j`) along the cycle:
`∑_{j < K} ∑_{t < a_j} base3Sum (2^t * n_{j+1}) = 2 * ∑_{j < K} ∑_{t < a_j} base3Carries (2^t * n_{j+1}) (2^t * n_{j+1}) + K`! -/
theorem syracuse_cycle_base3_kummer_conservation {n₀ K : ℕ}
    (hcyc : syracuseIter K n₀ = n₀) :
    (∑ j ∈ Finset.range K,
      ∑ t ∈ Finset.range (syracuseVal (syracuseIter j n₀)),
        base3Sum (2 ^ t * syracuseIter (j + 1) n₀)) =
    2 * (∑ j ∈ Finset.range K,
      ∑ t ∈ Finset.range (syracuseVal (syracuseIter j n₀)),
        base3Carries (2 ^ t * syracuseIter (j + 1) n₀) (2 ^ t * syracuseIter (j + 1) n₀)) + K := by
  have hstep : ∀ j : ℕ,
      base3Sum (syracuseIter j n₀) + 1 +
        2 * (∑ t ∈ Finset.range (syracuseVal (syracuseIter j n₀)),
          base3Carries (2 ^ t * syracuseIter (j + 1) n₀) (2 ^ t * syracuseIter (j + 1) n₀)) =
      base3Sum (syracuseIter (j + 1) n₀) +
        ∑ t ∈ Finset.range (syracuseVal (syracuseIter j n₀)),
          base3Sum (2 ^ t * syracuseIter (j + 1) n₀) := by
    intro j
    have hmul : 2 ^ syracuseVal (syracuseIter j n₀) * syracuseIter (j + 1) n₀ =
        3 * syracuseIter j n₀ + 1 := by
      rw [syracuseIter_succ']
      exact twoVal_mul_stripTwos (3 * syracuseIter j n₀ + 1)
    have hk := base3Sum_two_pow_mul_kummer (syracuseVal (syracuseIter j n₀)) (syracuseIter (j + 1) n₀)
    rw [hmul, base3Sum_three_mul_add_one] at hk
    exact hk
  have hsum :
      (∑ j ∈ Finset.range K, base3Sum (syracuseIter j n₀)) + K +
        2 * (∑ j ∈ Finset.range K,
          ∑ t ∈ Finset.range (syracuseVal (syracuseIter j n₀)),
            base3Carries (2 ^ t * syracuseIter (j + 1) n₀) (2 ^ t * syracuseIter (j + 1) n₀)) =
      (∑ j ∈ Finset.range K, base3Sum (syracuseIter (j + 1) n₀)) +
        ∑ j ∈ Finset.range K,
          ∑ t ∈ Finset.range (syracuseVal (syracuseIter j n₀)),
            base3Sum (2 ^ t * syracuseIter (j + 1) n₀) := by
    have h := Finset.sum_congr (s₁ := Finset.range K) rfl fun j _ => hstep j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one, ← Finset.mul_sum] at h
    exact h
  have hper : base3Sum (syracuseIter K n₀) = base3Sum (syracuseIter 0 n₀) := by
    rw [syracuseIter_zero, hcyc]
  have htel := sum_range_shift_eq_of_periodic (f := fun j => base3Sum (syracuseIter j n₀)) hper
  omega

/-- Base-`3` gap-splitting dichotomy: any `C ≥ 1` with `3 ∤ C` either has `C < 3 ^ ((s₃(C) - 1) * G + 1)`
or splits as `C = X + 3 ^ s * Y` with `X ≥ 1`, `Y ≥ 1`, `3 ∤ Y`, and `3 ^ G * X < 3 ^ s`! -/
theorem base3_split_or_lt (G : ℕ) :
    ∀ {k C : ℕ}, 1 ≤ C → C % 3 ≠ 0 → base3Sum C = k →
      C < 3 ^ ((k - 1) * G + 1) ∨
      ∃ (X Y s : ℕ), 1 ≤ X ∧ 1 ≤ Y ∧ Y % 3 ≠ 0 ∧
        C = X + 3 ^ s * Y ∧ 3 ^ G * X < 3 ^ s := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro C hCpos hC3 hk
    set d := C % 3
    set m := C / 3
    have hd_pos : 1 ≤ d := by omega
    have hd_lt : d < 3 := Nat.mod_lt C (by decide)
    have hC_eq : C = 3 * m + d := by omega
    have hm_sum : base3Sum m + d = k := by
      rw [hC_eq, base3Sum_three_mul_add hd_lt] at hk; exact hk
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · -- `m = 0`: `C = d < 3 = 3^1 ≤ 3^((k-1)*G + 1)`.
      left
      calc C = d := by rw [hm0] at hC_eq; omega
        _ < 3 ^ 1 := by norm_num; omega
        _ ≤ 3 ^ ((k - 1) * G + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    · -- `m > 0`: factor `m = 3^e * C'` with `3 ∤ C'`, `g₀ = e + 1 ≥ 1`.
      have hfactor : ∀ u : ℕ, 1 ≤ u → ∃ (e u' : ℕ), 1 ≤ u' ∧ u' % 3 ≠ 0 ∧ u = 3 ^ e * u' := by
        intro u
        induction u using Nat.strong_induction_on with
        | ind u ihu =>
          intro hu
          by_cases h3 : u % 3 = 0
          · rcases ihu (u / 3) (by omega) (by omega) with ⟨e, u', hu', hu'3, heq⟩
            exact ⟨e + 1, u', hu', hu'3, by rw [pow_succ', mul_assoc, ← heq]; omega⟩
          · exact ⟨0, u, hu, h3, by simp⟩
      rcases hfactor m hm_pos with ⟨e, C', hC'pos, hC'3, hm_eq⟩
      have hC'_sum : base3Sum C' = k - d := by
        rw [hm_eq, base3Sum_three_pow_mul] at hm_sum; omega
      set g₀ := e + 1
      have hC_split : C = d + 3 ^ g₀ * C' := by
        rw [hC_eq, hm_eq, pow_succ']; ring
      by_cases hgap : G + 1 ≤ g₀
      · -- Large base-3 gap `g₀ ≥ G + 1`: `3^G * d < 3^(G+1) ≤ 3^g₀`!
        right
        refine ⟨d, C', g₀, hd_pos, hC'pos, hC'3, hC_split, ?_⟩
        calc 3 ^ G * d < 3 ^ G * 3 := Nat.mul_lt_mul_of_pos_left hd_lt (Nat.pow_pos (by decide))
          _ = 3 ^ (G + 1) := (pow_succ 3 G).symm
          _ ≤ 3 ^ g₀ := Nat.pow_le_pow_right (by decide) hgap
      · -- Small base-3 gap `1 ≤ g₀ ≤ G`: recurse on `C'`!
        rcases ih (k - d) (by omega) hC'pos hC'3 hC'_sum with hlt' | ⟨X', Y, s', hX'p, hYp, hY3, hC'eq, hsep'⟩
        · left
          have hC'_sum_pos : 1 ≤ k - d := by rw [← hC'_sum]; exact base3Sum_pos_iff.mpr hC'pos
          have hexp : g₀ + ((k - d - 1) * G + 1) ≤ (k - 1) * G + 1 := by
            have hle : k - d - 1 + 1 ≤ k - 1 := by omega
            have hmul : (k - d - 1) * G + G ≤ (k - 1) * G := by
              rw [show (k - d - 1) * G + G = (k - d - 1 + 1) * G by ring]
              exact Nat.mul_le_mul_right G hle
            omega
          calc C = d + 3 ^ g₀ * C' := hC_split
            _ < 3 ^ g₀ + 3 ^ g₀ * C' := by
              have : d < 3 ^ g₀ := lt_of_lt_of_le hd_lt (by
                calc (3 : ℕ) = 3 ^ 1 := by norm_num
                  _ ≤ 3 ^ g₀ := Nat.pow_le_pow_right (by decide) (by omega))
              omega
            _ = 3 ^ g₀ * (C' + 1) := by ring
            _ ≤ 3 ^ g₀ * 3 ^ ((k - d - 1) * G + 1) := Nat.mul_le_mul_left _ hlt'
            _ = 3 ^ (g₀ + ((k - d - 1) * G + 1)) := (pow_add 3 _ _).symm
            _ ≤ 3 ^ ((k - 1) * G + 1) := Nat.pow_le_pow_right (by decide) hexp
        · -- Prepend `d + 3^g₀ * X'` with ZERO loss!
          right
          refine ⟨d + 3 ^ g₀ * X', Y, g₀ + s', by omega, hYp, hY3, ?_, ?_⟩
          · rw [hC_split, hC'eq, pow_add]; ring
          · have hs'_ge : G ≤ s' := by
              by_contra hlt
              have hpow : 3 ^ s' ≤ 3 ^ G := Nat.pow_le_pow_right (by decide) (by omega)
              have hle1 : 3 ^ G ≤ 3 ^ G * X' := Nat.le_mul_of_pos_right _ hX'p
              omega
            have hdvd : 3 ^ G ∣ 3 ^ s' := Nat.pow_dvd_pow 3 hs'_ge
            have htight : 3 ^ G * X' + 3 ^ G ≤ 3 ^ s' := by
              rcases hdvd with ⟨q, hq⟩
              rw [hq] at hsep' ⊢
              have hltq : X' < q := Nat.lt_of_mul_lt_mul_left hsep'
              have : 3 ^ G * (X' + 1) ≤ 3 ^ G * q := Nat.mul_le_mul_left _ hltq
              linarith
            rw [pow_add 3 g₀ s']
            have h3g : 3 ≤ 3 ^ g₀ := by
              calc (3 : ℕ) = 3 ^ 1 := by norm_num
                _ ≤ 3 ^ g₀ := Nat.pow_le_pow_right (by decide) (by omega)
            have h3G_pos : 0 < 3 ^ G := Nat.pow_pos (by decide)
            have h1 : 3 ^ G * d < 3 ^ G * 3 := Nat.mul_lt_mul_of_pos_left hd_lt h3G_pos
            have h2 : 3 ^ G * 3 ≤ 3 ^ G * 3 ^ g₀ := Nat.mul_le_mul_left _ h3g
            have h3 : 3 ^ g₀ * (3 ^ G * X') + 3 ^ g₀ * 3 ^ G ≤ 3 ^ g₀ * 3 ^ s' := by
              have := Nat.mul_le_mul_left (3 ^ g₀) htight; linarith
            have h4 : 3 ^ G * (d + 3 ^ g₀ * X') = 3 ^ G * d + 3 ^ g₀ * (3 ^ G * X') := by ring
            have h5 : 3 ^ g₀ * 3 ^ G = 3 ^ G * 3 ^ g₀ := mul_comm _ _
            omega

/-- Explicit computable step ceiling `U(M, A)` for universal `×2` base-`3` digit-sum growth. -/
def base3Mul2Steps (A : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | M + 1 =>
    let Uprev := base3Mul2Steps A M
    let G := A * Uprev
    let L := 2 * (M * G + 1)
    L + Uprev

/-- **Theorem 3.2 (Universal Elementary `×2` Base-`3` Growth Theorem — ZERO Baker, ZERO Stewart!)**:
for EVERY `M ≥ 1`, EVERY step ceiling `A ≥ 1`, EVERY `B ≥ 1`, and EVERY step sequence `a : ℕ → ℕ`
with `∀ i, 1 ≤ a i ∧ a i ≤ A`, there exists `t ≤ base3Mul2Steps A M` such that
`M + 1 ≤ base3Sum (2 ^ (∑ i ∈ Finset.range t, a i) * B)`! -/
theorem exists_step_two_pow_base3Sum_gt (A : ℕ) :
    ∀ (M : ℕ), 1 ≤ M → ∀ (B : ℕ), 1 ≤ B →
      ∀ (a : ℕ → ℕ), (∀ i, 1 ≤ a i ∧ a i ≤ A) →
        ∃ t ≤ base3Mul2Steps A M,
          M + 1 ≤ base3Sum (2 ^ (∑ i ∈ Finset.range t, a i) * B) := by
  intro M
  induction M with
  | zero => intro h; omega
  | succ M ih =>
    intro _ B hB a ha
    -- Factor out powers of `3` from `B`: `B = 3^v * B'` with `3 ∤ B'`.
    have hfactor : ∀ u : ℕ, 1 ≤ u → ∃ (e u' : ℕ), 1 ≤ u' ∧ u' % 3 ≠ 0 ∧ u = 3 ^ e * u' := by
      intro u
      induction u using Nat.strong_induction_on with
      | ind u ihu =>
        intro hu
        by_cases h3 : u % 3 = 0
        · rcases ihu (u / 3) (by omega) (by omega) with ⟨e, u', hu', hu'3, heq⟩
          exact ⟨e + 1, u', hu', hu'3, by rw [pow_succ', mul_assoc, ← heq]; omega⟩
        · exact ⟨0, u, hu, h3, by simp⟩
    rcases hfactor B hB with ⟨v3, B', hB'pos, hB'3, hBeq⟩
    have hred : ∀ S, base3Sum (2 ^ S * B) = base3Sum (2 ^ S * B') := fun S => by
      rw [hBeq, show 2 ^ S * (3 ^ v3 * B') = 3 ^ v3 * (2 ^ S * B') by ring, base3Sum_three_pow_mul]
    cases M with
    | zero =>
      -- Base `M + 1 = 1`: `base3Mul2Steps A 1 = 1`.
      by_cases h2 : 2 ≤ base3Sum B'
      · exact ⟨0, by simp [base3Mul2Steps], by rw [Finset.sum_range_zero, hred 0, pow_zero, one_mul]; exact h2⟩
      · have hpos : 1 ≤ base3Sum B' := base3Sum_pos_iff.mpr hB'pos
        have hB'1 : B' = 1 := by
          have hb1 : base3Sum B' = 1 := by omega
          rcases base3Sum_eq_one_iff_pow_three.mp hb1 with ⟨k, hk⟩
          cases k with
          | zero => exact hk
          | succ k => rw [hk, pow_succ'] at hB'3; omega
        refine ⟨1, by simp [base3Mul2Steps], ?_⟩
        rw [Finset.sum_range_one, hred (a 0), hB'1, mul_one]
        have ha0 : 1 ≤ a 0 := (ha 0).1
        have hne1 : base3Sum (2 ^ a 0) ≠ 1 := by
          intro h1
          rcases base3Sum_eq_one_iff_pow_three.mp h1 with ⟨k, hk⟩
          have hev : (2 ^ a 0) % 2 = 0 := by
            rw [show a 0 = (a 0 - 1) + 1 by omega, pow_succ']; omega
          have hodd : ∀ m : ℕ, (3 ^ m) % 2 = 1 := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm => rw [pow_succ, Nat.mul_mod, ihm]
          have h3k := hodd k
          omega
        have hpos2 : 1 ≤ base3Sum (2 ^ a 0) := base3Sum_pos_iff.mpr (Nat.pow_pos (by decide))
        omega
    | succ m =>
      set M1 := m + 1
      set Uprev := base3Mul2Steps A M1
      set G := A * Uprev
      set L := 2 * (M1 * G + 1)
      -- Gap-Lock: any `C ≥ 1` with `3 ∤ C` surviving `Uprev` steps of ANY shifted sequence `b` has `C < 3^(M1*G + 1)`!
      have hgap_lock : ∀ (C : ℕ) (b : ℕ → ℕ), 1 ≤ C → C % 3 ≠ 0 →
          (∀ i, 1 ≤ b i ∧ b i ≤ A) →
          (∀ u ≤ Uprev, base3Sum (2 ^ (∑ i ∈ Finset.range u, b i) * C) ≤ M1 + 1) →
          C < 3 ^ (M1 * G + 1) := by
        intro C b hCpos hC3 hb hCle
        have hC0 : base3Sum C ≤ M1 + 1 := by simpa using hCle 0 (Nat.zero_le _)
        rcases base3_split_or_lt G hCpos hC3 rfl with hlt | ⟨X, Y, s, hXpos, hYpos, _, hCeq, hsep⟩
        · have hexp : (base3Sum C - 1) * G + 1 ≤ M1 * G + 1 := by
            have : base3Sum C - 1 ≤ M1 := by omega
            have := Nat.mul_le_mul_right G this; omega
          exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hexp)
        · exfalso
          rcases ih (by omega : 1 ≤ M1) Y hYpos b hb with ⟨u, hu_le, hu_gt⟩
          set Su := ∑ i ∈ Finset.range u, b i
          have hSu_le : Su ≤ G := by
            have h1 : Su ≤ ∑ _i ∈ Finset.range u, A := Finset.sum_le_sum fun i _ => (hb i).2
            simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
            have h2 : u * A ≤ Uprev * A := Nat.mul_le_mul_right A hu_le
            have hcomm : Uprev * A = G := mul_comm Uprev A
            omega
          have h2X_lt : 2 ^ Su * X < 3 ^ s := by
            calc 2 ^ Su * X ≤ 3 ^ Su * X := Nat.mul_le_mul_right X (Nat.pow_le_pow_left (by decide) Su)
              _ ≤ 3 ^ G * X := Nat.mul_le_mul_right X (Nat.pow_le_pow_right (by decide) hSu_le)
              _ < 3 ^ s := hsep
          have hsplit : 2 ^ Su * C = 2 ^ Su * X + 3 ^ s * (2 ^ Su * Y) := by rw [hCeq]; ring
          have hadd := base3Sum_add_three_pow_mul (m := 2 ^ Su * Y) h2X_lt
          rw [← hsplit] at hadd
          have hXsum : 1 ≤ base3Sum (2 ^ Su * X) :=
            base3Sum_pos_iff.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) hXpos)
          have hle_u : base3Sum (2 ^ Su * C) ≤ M1 + 1 := hCle u hu_le
          have hgt_u : M1 + 1 ≤ base3Sum (2 ^ Su * Y) := hu_gt
          omega
      -- Contradiction at `t = L`: `C := 2^(S_L) * B' ≥ 2^L = 4^(M1*G + 1) > 3^(M1*G + 1)`!
      by_contra hnot
      push Not at hnot
      set SL := ∑ i ∈ Finset.range L, a i
      set C := 2 ^ SL * B'
      have hCpos : 1 ≤ C := Nat.mul_pos (Nat.pow_pos (by decide)) hB'pos
      have hC3 : C % 3 ≠ 0 := by
        have h23 : ∀ k, (2 ^ k) % 3 ≠ 0 := by
          intro k; induction k with
          | zero => decide
          | succ k ihk => rw [pow_succ]; omega
        have h1 := h23 SL
        rw [Nat.mul_mod]
        have : (2 ^ SL % 3 = 1 ∨ 2 ^ SL % 3 = 2) ∧ (B' % 3 = 1 ∨ B' % 3 = 2) := by omega
        rcases this with ⟨h2c | h2c, hBc | hBc⟩ <;> rw [h2c, hBc] <;> decide
      have hCle : ∀ u ≤ Uprev,
          base3Sum (2 ^ (∑ i ∈ Finset.range u, a (L + i)) * C) ≤ M1 + 1 := by
        intro u hu
        have hstep : L + u ≤ base3Mul2Steps A (M1 + 1) := by
          change L + u ≤ L + Uprev; omega
        have hlt := hnot (L + u) hstep
        have hsum_add : ∑ i ∈ Finset.range (L + u), a i =
            SL + ∑ i ∈ Finset.range u, a (L + i) := Finset.sum_range_add a L u
        rw [hred, hsum_add, pow_add, show 2 ^ SL * 2 ^ (∑ i ∈ Finset.range u, a (L + i)) * B' =
            2 ^ (∑ i ∈ Finset.range u, a (L + i)) * C by ring] at hlt
        omega
      have hlt3 := hgap_lock C (fun i => a (L + i)) hCpos hC3 (fun i => ha (L + i)) hCle
      have hSL_ge : L ≤ SL := by
        have h1 : ∑ _i ∈ Finset.range L, 1 ≤ SL := Finset.sum_le_sum fun i _ => (ha i).1
        simpa using h1
      have h2L_ge : 3 ^ (M1 * G + 1) ≤ 2 ^ L := by
        have h4 : 2 ^ L = 4 ^ (M1 * G + 1) := by
          change 2 ^ (2 * (M1 * G + 1)) = 4 ^ (M1 * G + 1)
          rw [pow_mul]; norm_num
        rw [h4]; exact Nat.pow_le_pow_left (by decide) _
      have h2SL_ge : 2 ^ L ≤ 2 ^ SL := Nat.pow_le_pow_right (by decide) hSL_ge
      have hleC : 2 ^ SL ≤ C := Nat.le_mul_of_pos_right _ hB'pos
      omega

/-- Specialization (`A = 1, a ≡ 1`): **Pure `×2` Base-`3` Digit-Sum Growth Theorem** (ZERO Baker /
Stewart!): for EVERY `M ≥ 1` and EVERY `B ≥ 1`, `∃ u ≤ base3Mul2Steps 1 M, M + 1 ≤ base3Sum (2^u * B)`! -/
theorem exists_mul_two_pow_base3Sum_gt {M : ℕ} (hM : 1 ≤ M) {B : ℕ} (hB : 1 ≤ B) :
    ∃ u ≤ base3Mul2Steps 1 M, M + 1 ≤ base3Sum (2 ^ u * B) := by
  rcases exists_step_two_pow_base3Sum_gt 1 M hM B hB (fun _ => 1) (fun _ => ⟨le_rfl, le_rfl⟩) with
    ⟨t, ht, hge⟩
  exact ⟨t, ht, by simpa using hge⟩

/-- Backward base-`3` gap-decoupling along a periodic Syracuse cycle with bounded valuations `≤ A`. -/
theorem syracuse_cycle_backward_base3_decouple {A T n₀ K : ℕ} (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀)
    (hval : ∀ j : ℕ, syracuseVal (syracuseIter j n₀) ≤ A)
    {j₀ X Y s : ℕ} (hXpos : 1 ≤ X)
    (hj₀ : syracuseIter j₀ n₀ = X + 3 ^ s * Y)
    (hsep : 2 ^ (A * T) * X < 3 ^ s) :
    ∃ a : ℕ → ℕ, (∀ i, 1 ≤ a i ∧ a i ≤ A) ∧
      ∀ t ≤ T, ∃ Xt : ℕ,
        1 ≤ Xt ∧ Xt < 3 ^ (s - t) ∧
        syracuseIter ((T + 1) * K + j₀ - t) n₀ =
          Xt + 3 ^ (s - t) * (2 ^ (∑ i ∈ Finset.range t, a i) * Y) ∧
        1 + base3Sum (2 ^ (∑ i ∈ Finset.range t, a i) * Y) ≤
          base3Sum (syracuseIter ((T + 1) * K + j₀ - t) n₀) := by
  set M := (T + 1) * K + j₀
  have hM_ge : T ≤ M := by
    have h1 : T + 1 ≤ (T + 1) * K := Nat.le_mul_of_pos_right _ hK
    omega
  have hper : ∀ q r, syracuseIter (q * K + r) n₀ = syracuseIter r n₀ := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show (q + 1) * K + r = (q * K + r) + K by ring, syracuseIter_add, hcyc, ih]
  have hK1 : K = (K - 1) + 1 := by omega
  have hn0_odd : n₀ % 2 = 1 := by
    rw [← hcyc, hK1, syracuseIter_succ']; exact syracuseStep_mod_two _
  have hA1 : 1 ≤ A := le_trans (syracuseVal_pos hn0_odd) (hval 0)
  set b : ℕ → ℕ := fun i =>
    if i < T then syracuseVal (syracuseIter (M - (i + 1)) n₀) else 1
  have hb_bounds : ∀ i, 1 ≤ b i ∧ b i ≤ A := by
    intro i
    dsimp only [b]
    split_ifs with hi
    · exact ⟨syracuseVal_pos (syracuseIter_mod_two hn0_odd _), hval _⟩
    · exact ⟨le_rfl, hA1⟩
  have hmain : ∀ t ≤ T, ∃ Xt : ℕ, 1 ≤ Xt ∧ t ≤ s ∧
      2 ^ (A * (T - t)) * Xt < 3 ^ (s - t) ∧
      syracuseIter (M - t) n₀ =
        Xt + 3 ^ (s - t) * (2 ^ (∑ i ∈ Finset.range t, b i) * Y) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨X, hXpos, Nat.zero_le s, by simpa using hsep, ?_⟩
      simp only [Nat.sub_zero, Finset.sum_range_zero, pow_zero, one_mul]
      rw [show M = (T + 1) * K + j₀ by rfl, hper (T + 1) j₀, hj₀]
    | succ t ih =>
      rcases ih (by omega) with ⟨Xt, hXt_pos, ht_le_s, hsep_t, heq_t⟩
      set prev := syracuseIter (M - (t + 1)) n₀
      have hstep_eq : syracuseStep prev = syracuseIter (M - t) n₀ := by
        rw [← syracuseIter_succ', show M - (t + 1) + 1 = M - t by omega]
      have hbt_eq : b t = syracuseVal prev := by simp [b, show t < T by omega, prev]
      have h3prev : 3 * prev + 1 = 2 ^ b t * syracuseIter (M - t) n₀ := by
        rw [hbt_eq, ← hstep_eq]; exact (twoVal_mul_stripTwos (3 * prev + 1)).symm
      have hst_ge1 : 1 ≤ s - t := by
        by_contra h0
        have hst0 : s - t = 0 := by omega
        rw [hst0, pow_zero] at hsep_t
        have h1 : 1 ≤ 2 ^ (A * (T - t)) := Nat.one_le_pow _ 2 (by decide)
        nlinarith
      set St := ∑ i ∈ Finset.range t, b i
      have hSt1 : ∑ i ∈ Finset.range (t + 1), b i = St + b t := Finset.sum_range_succ b t
      have h3prev_split : 3 * prev + 1 =
          2 ^ b t * Xt + 3 ^ (s - t) * (2 ^ (St + b t) * Y) := by
        rw [h3prev, heq_t, pow_add]; ring
      have h3dvd_pow : 3 ∣ 3 ^ (s - t) := dvd_pow_self 3 (by omega)
      have h2btXt_ge2 : 2 ≤ 2 ^ b t * Xt := by
        have h2 : 2 ≤ 2 ^ b t := by
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ b t := Nat.pow_le_pow_right (by decide) (hb_bounds t).1
        nlinarith
      have h3dvd_num : 3 ∣ (2 ^ b t * Xt - 1) := by
        rcases h3dvd_pow with ⟨q, hq⟩
        rw [hq, mul_assoc] at h3prev_split
        refine ⟨prev - q * (2 ^ (St + b t) * Y), ?_⟩
        have hle_q : q * (2 ^ (St + b t) * Y) ≤ prev := by omega
        omega
      set Xt1 := (2 ^ b t * Xt - 1) / 3
      have hXt1_3 : 3 * Xt1 = 2 ^ b t * Xt - 1 := Nat.mul_div_cancel' h3dvd_num
      have hXt1_pos : 1 ≤ Xt1 := by
        by_contra h0
        have : Xt1 = 0 := by omega
        rw [this] at hXt1_3
        omega
      have hpow3 : 3 ^ (s - t) = 3 * 3 ^ (s - (t + 1)) := by
        have hst_eq : s - (t + 1) + 1 = s - t := by
          rw [Nat.sub_add_eq]; exact Nat.sub_add_cancel hst_ge1
        calc 3 ^ (s - t) = 3 ^ (s - (t + 1) + 1) := by rw [hst_eq]
          _ = 3 * 3 ^ (s - (t + 1)) := pow_succ' 3 (s - (t + 1))
      have hprev_eq : prev = Xt1 + 3 ^ (s - (t + 1)) * (2 ^ (St + b t) * Y) := by
        have hmul3 : 3 * (3 ^ (s - (t + 1)) * (2 ^ (St + b t) * Y)) =
            3 ^ (s - t) * (2 ^ (St + b t) * Y) := by rw [hpow3]; ring
        omega
      have hsep_t1 : 2 ^ (A * (T - (t + 1))) * Xt1 < 3 ^ (s - (t + 1)) := by
        have hmul_lt : 3 * (2 ^ (A * (T - (t + 1))) * Xt1) < 3 * 3 ^ (s - (t + 1)) := by
          rw [← hpow3]
          have hbt_le : 2 ^ b t ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) (hb_bounds t).2
          have hexp : A * (T - t) = A * (T - (t + 1)) + A := by
            have : T - t = (T - (t + 1)) + 1 := by omega
            rw [this, Nat.mul_add, mul_one]
          calc 3 * (2 ^ (A * (T - (t + 1))) * Xt1)
              = 2 ^ (A * (T - (t + 1))) * (3 * Xt1) := by ring
            _ < 2 ^ (A * (T - (t + 1))) * (2 ^ b t * Xt) :=
                Nat.mul_lt_mul_of_pos_left (by omega : 3 * Xt1 < 2 ^ b t * Xt) (Nat.pow_pos (by decide))
            _ ≤ 2 ^ (A * (T - (t + 1))) * (2 ^ A * Xt) := by
                have := Nat.mul_le_mul_right Xt hbt_le
                exact Nat.mul_le_mul_left _ this
            _ = 2 ^ (A * (T - t)) * Xt := by rw [hexp, pow_add]; ring
            _ < 3 ^ (s - t) := hsep_t
        exact Nat.lt_of_mul_lt_mul_left hmul_lt
      exact ⟨Xt1, hXt1_pos, by omega, hsep_t1, by rwa [hSt1]⟩
  refine ⟨b, hb_bounds, fun t ht => ?_⟩
  rcases hmain t ht with ⟨Xt, hXt_pos, _, hsep_t, heq_t⟩
  have hXt_lt : Xt < 3 ^ (s - t) := by
    have h1 : 1 ≤ 2 ^ (A * (T - t)) := Nat.one_le_pow _ 2 (by decide)
    nlinarith
  have hadd := base3Sum_add_three_pow_mul (m := 2 ^ (∑ i ∈ Finset.range t, b i) * Y) hXt_lt
  rw [← heq_t] at hadd
  have hXt_sum : 1 ≤ base3Sum Xt := base3Sum_pos_iff.mpr hXt_pos
  exact ⟨Xt, hXt_pos, hXt_lt, heq_t, by omega⟩

/-- **Theorem 3.3 (All-`(Q, A, K)` Effective Base-`3` Cycle Finiteness — ZERO Baker, ZERO Stewart!)**:
for EVERY base-`3` digit-sum ceiling `Q ≥ 2`, EVERY valuation ceiling `A ≥ 1`, and EVERY odd
`3x + 1` cycle (`∀ K ≥ 1`, arbitrary binary popcount and NAF weight!) with
`∀ j, base3Sum (syracuseIter j n₀) ≤ Q` and `∀ j, syracuseVal (syracuseIter j n₀) ≤ A`,
EVERY element of the cycle satisfies `syracuseIter j n₀ < 3 ^ ((Q - 1) * (A * base3Mul2Steps A (Q - 1)) + 1)`! -/
theorem cycle_lt_bound_of_base3Sum_le_and_val_le {Q A n₀ K : ℕ} (hQ : 2 ≤ Q)
    (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀)
    (hsum : ∀ j : ℕ, base3Sum (syracuseIter j n₀) ≤ Q)
    (hval : ∀ j : ℕ, syracuseVal (syracuseIter j n₀) ≤ A) :
    ∀ j : ℕ, syracuseIter j n₀ < 3 ^ ((Q - 1) * (A * base3Mul2Steps A (Q - 1)) + 1) := by
  intro j₀
  set T := base3Mul2Steps A (Q - 1)
  set G := A * T
  have hper : ∀ q r, syracuseIter (q * K + r) n₀ = syracuseIter r n₀ := by
    intro q; induction q with
    | zero => intro r; simp
    | succ q ih => intro r; rw [show (q + 1) * K + r = (q * K + r) + K by ring, syracuseIter_add, hcyc, ih]
  have hpos_j : 1 ≤ syracuseIter j₀ n₀ := by
    have hK1 : K = (K - 1) + 1 := by omega
    have h0 : syracuseIter j₀ n₀ = syracuseStep (syracuseIter (K - 1 + j₀) n₀) := by
      rw [← syracuseIter_succ', show K - 1 + j₀ + 1 = 1 * K + j₀ by omega, hper 1 j₀]
    rw [h0]; exact syracuseStep_pos _
  have hcop3_j : syracuseIter j₀ n₀ % 3 ≠ 0 := by
    have h0 : syracuseIter j₀ n₀ = syracuseStep (syracuseIter (K - 1 + j₀) n₀) := by
      rw [← syracuseIter_succ', show K - 1 + j₀ + 1 = 1 * K + j₀ by omega, hper 1 j₀]
    set p := syracuseIter (K - 1 + j₀) n₀
    have hmul : 2 ^ syracuseVal p * syracuseIter j₀ n₀ = 3 * p + 1 := by
      rw [h0]; exact twoVal_mul_stripTwos (3 * p + 1)
    intro hdvd
    have h3 : (2 ^ syracuseVal p * syracuseIter j₀ n₀) % 3 = 0 := by
      rw [Nat.mul_mod, hdvd, mul_zero, Nat.zero_mod]
    omega
  rcases base3_split_or_lt G hpos_j hcop3_j rfl with hlt | ⟨X, Y, s, hXpos, hYpos, _, hj_eq, hsep⟩
  · have hQle : base3Sum (syracuseIter j₀ n₀) - 1 ≤ Q - 1 := by have := hsum j₀; omega
    have hexp : (base3Sum (syracuseIter j₀ n₀) - 1) * G + 1 ≤ (Q - 1) * G + 1 := by
      have := Nat.mul_le_mul_right G hQle; omega
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hexp)
  · exfalso
    have h2sep : 2 ^ (A * T) * X < 3 ^ s :=
      lt_of_le_of_lt (Nat.mul_le_mul_right X (Nat.pow_le_pow_left (by decide) (A * T))) hsep
    rcases syracuse_cycle_backward_base3_decouple hK hcyc hval hXpos hj_eq h2sep with
      ⟨a, ha, hdec⟩
    rcases exists_step_two_pow_base3Sum_gt A (Q - 1) (by omega) Y hYpos a ha with ⟨t, ht_le, ht_gt⟩
    rcases hdec t ht_le with ⟨_, _, _, _, hge⟩
    have hle := hsum ((T + 1) * K + j₀ - t)
    omega

end Base3DigitSumTheory

/-!
## §4. Master Capstone
-/

/-- **Master Capstone**: unifies all three non-sieve, all-`K` (`∀ K ≥ 1`, ZERO Baker, ZERO PNT,
ZERO valley sieve) Pillar-2 obstruction families together with their explicit `3x - 1` sharpness
witnesses. -/
theorem signed_digit_carry_base3_all_k_obstructions_master :
    -- 1. Exact `+K` vs `-K` cycle binary-carry conservation + `101`-free dominance & all-`K` obstruction
    (∀ {n₀ K : ℕ}, syracuseIter K n₀ = n₀ →
      ∑ j ∈ Finset.range K, addCarriesFull 1 (syracuseIter j n₀) =
        (∑ j ∈ Finset.range K, popcount (syracuseIter j n₀)) + K) ∧
    (∀ {n₀ K : ℕ}, Odd n₀ → syrMinusIter K n₀ = n₀ →
      (∑ j ∈ Finset.range K, binCarries (2 * syrMinusIter j n₀) (syrMinusIter j n₀ - 1)) + K =
        ∑ j ∈ Finset.range K, popcount (syrMinusIter j n₀)) ∧
    (∀ {n : ℕ}, No101 n → popcount n ≤ popcount (syracuseStep n)) ∧
    (No101 7 ∧ syrMinusStep 7 = 5 ∧ popcount (syrMinusStep 7) < popcount 7) ∧
    (∀ {n₀ K : ℕ}, 1 < n₀ → Odd n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∀ j, No101 (syracuseIter j n₀)) → False) ∧
    -- 2. Universal `×3` signed-digit growth, divergent unboundedness, & zero-sieve all-`K` `w_NAF ≤ 4` / `runs1 ≤ 2`
    (∀ {M B : ℕ}, 1 ≤ M → 1 ≤ B → ∃ t ≤ nafMul3Steps M, M + 1 ≤ nafWeight (3 ^ t * B)) ∧
    (∀ {n₀ : ℕ}, Odd n₀ → ¬ SyracuseBoundedOrbit n₀ →
      (∀ W, ∃ t, W < nafWeight (syracuseIter t n₀)) ∧
      (∀ R, ∃ t, R < bitRuns1 (syracuseIter t n₀)) ∧
      (∀ P, ∃ t, P < popcount (syracuseIter t n₀))) ∧
    (∀ {n₀ K : ℕ}, 1 < n₀ → Odd n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∀ j, nafWeight (syracuseIter j n₀) ≤ 4) → False) ∧
    (∀ {n₀ K : ℕ}, 1 < n₀ → Odd n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∀ j, bitRuns1 (syracuseIter j n₀) ≤ 2) → False) ∧
    -- 3. Exact base-`3` cycle conservation, universal `×2` base-`3` growth, & bounded-val base-`3` finiteness
    (∀ {n₀ K : ℕ}, syracuseIter K n₀ = n₀ →
      (∑ j ∈ Finset.range K, ∑ t ∈ Finset.range (syracuseVal (syracuseIter j n₀)),
        base3Sum (2 ^ t * syracuseIter (j + 1) n₀)) =
      2 * (∑ j ∈ Finset.range K, ∑ t ∈ Finset.range (syracuseVal (syracuseIter j n₀)),
        base3Carries (2 ^ t * syracuseIter (j + 1) n₀) (2 ^ t * syracuseIter (j + 1) n₀)) + K) ∧
    (∀ {M B : ℕ}, 1 ≤ M → 1 ≤ B → ∃ u ≤ base3Mul2Steps 1 M, M + 1 ≤ base3Sum (2 ^ u * B)) ∧
    (∀ {Q A n₀ K : ℕ}, 2 ≤ Q → 0 < K → syracuseIter K n₀ = n₀ →
      (∀ j, base3Sum (syracuseIter j n₀) ≤ Q) → (∀ j, syracuseVal (syracuseIter j n₀) ≤ A) →
      ∀ j, syracuseIter j n₀ < 3 ^ ((Q - 1) * (A * base3Mul2Steps A (Q - 1)) + 1)) :=
  ⟨fun hcyc => syracuse_cycle_addCarries_conservation_plus hcyc,
   fun hodd hcyc => syrMinus_cycle_binCarries_conservation hodd hcyc,
   fun hno => (popcount_syracuseStep_ge_of_no101 hno).2.2,
   three_x_minus_one_no101_popcount_drop_witness,
   fun hn hodd hK hcyc hno => no_nontrivial_101_free_cycle hn hodd hK hcyc hno,
   fun hM hB => exists_mul_three_pow_nafWeight_gt _ hM _ hB,
   fun hodd hdiv => divergent_orbit_unbounded_nafWeight_runs1_popcount hodd hdiv,
   fun hn hodd hK hcyc hnaf => no_nontrivial_cycle_nafWeight_le_four hn hodd hK hcyc hnaf,
   fun hn hodd hK hcyc hr => no_nontrivial_cycle_bitRuns1_le_two hn hodd hK hcyc hr,
   fun hcyc => syracuse_cycle_base3_kummer_conservation hcyc,
   fun hM hB => exists_mul_two_pow_base3Sum_gt hM hB,
   fun hQ hK hcyc hs hv => cycle_lt_bound_of_base3Sum_le_and_val_le hQ hK hcyc hs hv⟩

end SignedDigitGapDecouplingAndCarryBase3AllKObstructionsZeroPNT

end
