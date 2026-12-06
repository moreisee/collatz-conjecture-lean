module

public import Collatz.Basic
public import Collatz.Core
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Exact `4^K`-Deficit Law (`2K - S ≥ 6`), Zero-Sieve `K ≥ 15` Theorem, & Upgraded Dual
# `1`-Valuation Count (`#{j : v_j = 1} ≥ 8`) Across All Periods `K ≥ 1`

This standalone Phase 25 Pillar 2 pure-theory module (zero dependencies beyond committed
`HEAD == 92723d5`) establishes unconditional, **zero-Baker, zero-valley-sieve, zero-PNT,
all-period (`∀ K ≥ 1`, arbitrary valuation profile)** global cycle obstructions for `3x + 1`,
using ONLY the 12 tiny odd verifications `{3, 5, ..., 25}` (`x_min ≥ 27`) and compact
zero-allocation modular DFS checkers:

1. **§0. Exact Pure-`ℕ` Cycle Equation, `4^K`-Deficit Conservation, & `x_min ≥ 27` Ratio Law**:
   - Exact tail-recursive cycle identity `n₀ * (2 ^ S - 3 ^ K) = cycleWeightAux K (cycleVal n₀) 0 1`
     and `3 ^ K < 2 ^ S` for every nontrivial odd `3x + 1` `K`-cycle (`1 < n₀`).
   - Exact conservation law `S + c_1 = 2 * K + E` (`E := ∑_{j < K} (v_j - 2)`), implying
     `c_1 ≥ 2 * K - S`, `c_1 - c_{≥ 3} ≥ 2 * K - S`, and `K + (2 * K - S) ≤ 2 * c_{≤ 2}`.
   - From ONLY 12 tiny odd checks `{3, 5, ..., 25}` reaching `1`, every nontrivial cycle satisfies
     `∀ j, 27 ≤ syracuseIter j n₀`, giving the strict pure-`ℕ` product bound
     `2 ^ S * 27 ^ K < 82 ^ K`, hence `S < 2 * K`, **`54 ^ K < 41 ^ K * 2 ^ (2 * K - S)`**, and
     **`54 ^ K < 41 ^ K * 2 ^ c_1`** (`> 39.73%` of all odd steps!).

2. **§1. `[IX2]` Exact `4^K`-Deficit Law (`2K - S ≥ 6`) & Zero-Sieve `K ≥ 15, S ≥ 24` Theorem**:
   - Purely analytically eliminates `G := 2 * K - S ∈ {1, 3, 5}` (`0` words!) and collapses
     `G ∈ {2, 4}` to ONLY TWO pairs `(5, 8)` (`10` leaves) and `(10, 16)` (`1,287` leaves).
   - Proves for EVERY nontrivial `3x + 1` `K`-cycle (`∀ K ≥ 1`, arbitrary shape):
     * **`6 ≤ 2 * K - S`** and **`6 + ∑_{j < K} (v_j - 2) ≤ c_1`**,
     * **`15 ≤ K`**, **`24 ≤ S`**, **`9 ≤ S - K`**, and **`16,777,216 ≤ 2 ^ S`**,
     * **`K + (2 * K - S) ≤ 2 * c_{≤ 2}`** and **`54 ^ K * 2 ^ K < 41 ^ K * 4 ^ c_{≤ 2}`**
       (`c_{≤ 2} > 69.86% K`, `c_{≥ 3} < 30.14% K`).

3. **§2. `[IW2]`++ Upgraded Dual `1`-Valuation Count (`c_1 ≥ 8`) & Pure `{1, 2}` Cycle `K ≥ 20`**:
   - Composing `G = c_1 - E ≥ 6` collapses `c_1 ≤ 7` to ONLY three tiny families:
     `(15, 24, E = 0)` (`1,287` binary leaves), `(15, 24, E = 1)` (`1,716 + 1,716` binary leaves),
     and `(17, 27, E = 0)` (`2,002 + 3,003` binary leaves).
   - Proves EVERY nontrivial `3x + 1` `K`-cycle (`∀ K ≥ 1`, ALL shapes) satisfies
     **`8 ≤ #{j < K : v_j = 1}`** (upgrading `[IW2]` from `c_1 ≥ 7` to `c_1 ≥ 8`!), and EVERY
     pure `{1, 2}`-valuation cycle (`∀ j < K, v_j ≤ 2`) satisfies **`20 ≤ K`**, **`32 ≤ S`**,
     and **`4,294,967,296 ≤ 2 ^ S`**.

4. **§3. Mandatory Double Falsification (`3x - 1` & Positive `ℤ_{(2)}` Rational Cycles)**:
   - Contrasts with BOTH nontrivial `3x - 1` cycles: `{5, 7}` (`G = 1 < 6`, `c_1 = 1 < 8`, pure
     `{1, 2}` at `K = 2 < 20`) and `{17, 25, 37, 55, 41, 61, 91}` (`G = 3 < 6`, `c_1 = 5 < 8`).
   - Exhibits 10 explicit positive `ℤ_{(2)}` rational `3x + 1` cycles covering EVERY excluded
     value `c_1 ∈ {1, 2, 3, 4, 5, 6, 7}` and `G ∈ {0, 1, 2, 4, 6, 7}` (`5/7`, `23/5`, `283/13`,
     `227/13`, `211/13`, `76265/6487`, `5005/499`, `28606699/2428309`, `55344961/2428309`,
     `3496357/71515`).
-/

@[expose] public section

namespace FourPowDeficitDualOneCountEightAndZeroSieveFifteenAllKZeroPNT

open scoped BigOperators

/-!
## §0. Exact Pure-`ℕ` Cycle Equation, `4^K`-Deficit Conservation, & `x_min ≥ 27` Ratio Law
-/

section CycleFoundation

/-- The 2-adic valuation `v_j = v_2(3 * n_j + 1)` at the `j`-th Syracuse iterate of `n₀`. -/
def cycleVal (n₀ j : ℕ) : ℕ :=
  twoVal (3 * syracuseIter j n₀ + 1)

/-- Total 2-adic valuation sum `S = ∑_{j < K} v_j`. -/
def cycleSumVal (n₀ K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, cycleVal n₀ j

/-- Dual `1`-valuation count `c_1 = #{j < K : v_j = 1}`. -/
def cycleOneCount (n₀ K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, if cycleVal n₀ j = 1 then 1 else 0

/-- Count of small valuations `c_{≤ 2} = #{j < K : v_j ≤ 2}`. -/
def cycleLeTwoCount (n₀ K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, if cycleVal n₀ j ≤ 2 then 1 else 0

/-- Count of high valuations `c_{≥ 3} = #{j < K : 3 ≤ v_j}`. -/
def cycleGeThreeCount (n₀ K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, if 3 ≤ cycleVal n₀ j then 1 else 0

/-- Total high-valuation excess `E = ∑_{j < K} (v_j - 2) = ∑_{v_j ≥ 3} (v_j - 2)`. -/
def cycleHighExcess (n₀ K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, (cycleVal n₀ j - 2)

/-- Tail-recursive Syracuse cycle weight accumulator:
`cycleWeightAux K v 0 1 = ∑_{j < K} 3^(K - 1 - j) * 2^(∑_{i < j} v i)`. -/
def cycleWeightAux : ℕ → (ℕ → ℕ) → ℕ → ℕ → ℕ
  | 0, _, w, _ => w
  | k + 1, v, w, p2 => cycleWeightAux k (fun j => v (j + 1)) (3 * w + p2) (p2 * 2 ^ v 0)

theorem cycleWeightAux_mod (D : ℕ) :
    ∀ (k : ℕ) (v : ℕ → ℕ) (w p2 : ℕ),
      cycleWeightAux k v w p2 % D = cycleWeightAux k v (w % D) (p2 % D) % D := by
  intro k
  induction k with
  | zero => intro _ w _; simp [cycleWeightAux]
  | succ k ih =>
    intro v w p2
    simp only [cycleWeightAux]
    rw [ih (fun j => v (j + 1)) (3 * w + p2) (p2 * 2 ^ v 0),
        ih (fun j => v (j + 1)) (3 * (w % D) + p2 % D) ((p2 % D) * 2 ^ v 0)]
    have hw : (3 * w + p2) % D = (3 * (w % D) + p2 % D) % D := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (3 * (w % D)), Nat.mul_mod 3 (w % D),
          Nat.mod_mod, Nat.mod_mod]
    have hp : (p2 * 2 ^ v 0) % D = (p2 % D * 2 ^ v 0) % D := by
      simp only [Nat.mul_mod, Nat.mod_mod]
    rw [hw, hp]

theorem cycleWeightAux_congr {k : ℕ} {v₁ v₂ : ℕ → ℕ} (heq : ∀ j < k, v₁ j = v₂ j) :
    ∀ (w p2 : ℕ), cycleWeightAux k v₁ w p2 = cycleWeightAux k v₂ w p2 := by
  induction k generalizing v₁ v₂ with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro w p2
    simp only [cycleWeightAux]
    rw [heq 0 (Nat.zero_lt_succ k)]
    exact ih (fun j hj => heq (j + 1) (Nat.succ_lt_succ hj)) _ _

theorem cycleWeightAux_pos :
    ∀ (k : ℕ) (v : ℕ → ℕ) (w p2 : ℕ), 1 ≤ k → 0 < p2 → 0 < cycleWeightAux k v w p2 := by
  intro k
  induction k with
  | zero => intro _ _ _ hk _; omega
  | succ k ih =>
    intro v w p2 _ hp2
    cases k with
    | zero =>
      simp only [cycleWeightAux]; omega
    | succ k' =>
      simp only [cycleWeightAux]
      exact ih (fun j => v (j + 1)) (3 * w + p2) (p2 * 2 ^ v 0) (by omega)
        (Nat.mul_pos hp2 (Nat.pow_pos (by decide)))

theorem syracuseIter_odd {n₀ : ℕ} (hodd : Odd n₀) (j : ℕ) : Odd (syracuseIter j n₀) := by
  induction j with
  | zero => exact hodd
  | succ j ih =>
    rw [syracuseIter_succ']
    have hpos : 0 < 3 * syracuseIter j n₀ + 1 := by omega
    exact Nat.odd_iff.mpr (stripTwos_mod_two hpos)

theorem cycleVal_pos {n₀ : ℕ} (hodd : Odd n₀) (j : ℕ) : 1 ≤ cycleVal n₀ j := by
  have hj := syracuseIter_odd hodd j
  rcases hj with ⟨m, hm⟩
  unfold cycleVal
  rw [hm, twoVal_even (by omega) (by omega)]
  omega

/-- Exact identity relating `syracuseIter k n₀` and `cycleWeightAux k (cycleVal n₀) 0 1`. -/
theorem syracuseIter_weight_identity :
    ∀ (k n₀ : ℕ),
      2 ^ (cycleSumVal n₀ k) * syracuseIter k n₀ =
        3 ^ k * n₀ + cycleWeightAux k (cycleVal n₀) 0 1 := by
  have hgen : ∀ (k n₀ w p2 : ℕ),
      p2 * (2 ^ (cycleSumVal n₀ k) * syracuseIter k n₀) + 3 ^ k * w =
        3 ^ k * (p2 * n₀ + w) + cycleWeightAux k (cycleVal n₀) w p2 - 3 ^ k * w := by
    intro k
    induction k with
    | zero =>
      intro n₀ w p2
      simp only [cycleSumVal, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul,
        syracuseIter_zero, cycleWeightAux]
      omega
    | succ k ih =>
      intro n₀ w p2
      have hstep : 2 ^ cycleVal n₀ 0 * syracuseStep n₀ = 3 * n₀ + 1 := by
        unfold cycleVal syracuseStep
        rw [syracuseIter_zero]
        exact twoVal_mul_stripTwos (3 * n₀ + 1)
      have hsum : cycleSumVal n₀ (k + 1) = cycleVal n₀ 0 + cycleSumVal (syracuseStep n₀) k := by
        unfold cycleSumVal
        rw [Finset.sum_range_succ']
        have hshift : ∀ j, cycleVal n₀ (j + 1) = cycleVal (syracuseStep n₀) j := fun j => by
          unfold cycleVal; rw [syracuseIter_succ]
        simp only [hshift]
        omega
      have hiter : syracuseIter (k + 1) n₀ = syracuseIter k (syracuseStep n₀) :=
        syracuseIter_succ k n₀
      have hvshift : (fun j => cycleVal n₀ (j + 1)) = cycleVal (syracuseStep n₀) := by
        funext j; unfold cycleVal; rw [syracuseIter_succ]
      have hih := ih (syracuseStep n₀) (3 * w + p2) (p2 * 2 ^ cycleVal n₀ 0)
      have hsub1 : 3 ^ k * (3 * w + p2) ≤
          3 ^ k * (p2 * 2 ^ cycleVal n₀ 0 * syracuseStep n₀ + (3 * w + p2)) +
            cycleWeightAux k (cycleVal (syracuseStep n₀)) (3 * w + p2) (p2 * 2 ^ cycleVal n₀ 0) := by
        have : 3 ^ k * (3 * w + p2) ≤
            3 ^ k * (p2 * 2 ^ cycleVal n₀ 0 * syracuseStep n₀ + (3 * w + p2)) :=
          Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
        omega
      have hih_eq :
          p2 * 2 ^ cycleVal n₀ 0 * (2 ^ cycleSumVal (syracuseStep n₀) k * syracuseIter k (syracuseStep n₀)) +
            3 ^ k * (3 * w + p2) =
          3 ^ k * (p2 * 2 ^ cycleVal n₀ 0 * syracuseStep n₀) +
            cycleWeightAux k (cycleVal (syracuseStep n₀)) (3 * w + p2) (p2 * 2 ^ cycleVal n₀ 0) := by
        have hmul : 3 ^ k * (p2 * 2 ^ cycleVal n₀ 0 * syracuseStep n₀ + (3 * w + p2)) =
            3 ^ k * (p2 * 2 ^ cycleVal n₀ 0 * syracuseStep n₀) + 3 ^ k * (3 * w + p2) := by ring
        rw [hmul] at hih
        omega
      have hmain :
          p2 * (2 ^ cycleSumVal n₀ (k + 1) * syracuseIter (k + 1) n₀) + 3 ^ (k + 1) * w =
          3 ^ (k + 1) * (p2 * n₀) + cycleWeightAux (k + 1) (cycleVal n₀) w p2 := by
        simp only [cycleWeightAux, hvshift]
        rw [hsum, hiter, pow_add]
        have hlhs : p2 * (2 ^ cycleVal n₀ 0 * 2 ^ cycleSumVal (syracuseStep n₀) k *
              syracuseIter k (syracuseStep n₀)) =
            p2 * 2 ^ cycleVal n₀ 0 * (2 ^ cycleSumVal (syracuseStep n₀) k *
              syracuseIter k (syracuseStep n₀)) := by ring
        rw [hlhs]
        have hrhs : p2 * 2 ^ cycleVal n₀ 0 * syracuseStep n₀ = p2 * (3 * n₀ + 1) := by
          rw [mul_assoc, hstep]
        rw [hrhs] at hih_eq
        have h3pow : 3 ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
        rw [h3pow]
        linarith
      have hmul2 : 3 ^ (k + 1) * (p2 * n₀ + w) = 3 ^ (k + 1) * (p2 * n₀) + 3 ^ (k + 1) * w := by ring
      rw [hmul2]
      omega
  intro k n₀
  have h := hgen k n₀ 0 1
  simpa using h

/-- **Theorem 0.1 (`cycle_exact_equation`)**:
for EVERY odd `3x + 1` `K`-cycle (`1 ≤ K`, `syracuseIter K n₀ = n₀`),
`3 ^ K < 2 ^ S` and `n₀ * (2 ^ S - 3 ^ K) = cycleWeightAux K (cycleVal n₀) 0 1`! -/
theorem cycle_exact_equation {n₀ K : ℕ} (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀) :
    3 ^ K < 2 ^ cycleSumVal n₀ K ∧
    n₀ * (2 ^ cycleSumVal n₀ K - 3 ^ K) = cycleWeightAux K (cycleVal n₀) 0 1 := by
  have hid := syracuseIter_weight_identity K n₀
  rw [hcyc] at hid
  have hwpos : 0 < cycleWeightAux K (cycleVal n₀) 0 1 := cycleWeightAux_pos K _ 0 1 hK (by decide)
  have hlt : 3 ^ K < 2 ^ cycleSumVal n₀ K := by
    by_contra hle
    have h1 : 2 ^ cycleSumVal n₀ K * n₀ ≤ 3 ^ K * n₀ := Nat.mul_le_mul_right n₀ (by omega)
    omega
  refine ⟨hlt, ?_⟩
  rw [Nat.mul_sub, mul_comm n₀, mul_comm n₀]
  omega

/-- **Theorem 0.2 (`cycle_deficit_conservation`) — Exact `4^K`-Deficit Conservation Law**:
for EVERY odd `n₀` and EVERY `K : ℕ`:
1. `S + c_1 = 2 * K + E` (`E = ∑_{j < K} (v_j - 2)`),
2. `c_{≤ 2} + c_{≥ 3} = K` and `c_{≥ 3} ≤ E`,
3. `2 * K - S ≤ c_1` and `2 * K - S + E = c_1` (when `S ≤ 2 * K`),
4. `K + (2 * K - S) ≤ 2 * c_{≤ 2}` (when `S ≤ 2 * K`)! -/
theorem cycle_deficit_conservation {n₀ K : ℕ} (hodd : Odd n₀) :
    cycleSumVal n₀ K + cycleOneCount n₀ K = 2 * K + cycleHighExcess n₀ K ∧
    cycleLeTwoCount n₀ K + cycleGeThreeCount n₀ K = K ∧
    cycleGeThreeCount n₀ K ≤ cycleHighExcess n₀ K ∧
    (cycleSumVal n₀ K ≤ 2 * K →
      2 * K - cycleSumVal n₀ K + cycleHighExcess n₀ K = cycleOneCount n₀ K ∧
      K + (2 * K - cycleSumVal n₀ K) ≤ 2 * cycleLeTwoCount n₀ K) := by
  have hpt1 : ∀ j ∈ Finset.range K,
      cycleVal n₀ j + (if cycleVal n₀ j = 1 then 1 else 0) = 2 + (cycleVal n₀ j - 2) := by
    intro j _
    have hv1 := cycleVal_pos hodd j
    split_ifs <;> omega
  have h1 : cycleSumVal n₀ K + cycleOneCount n₀ K = 2 * K + cycleHighExcess n₀ K := by
    unfold cycleSumVal cycleOneCount cycleHighExcess
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpt1, Finset.sum_add_distrib]
    simp [mul_comm]
  have h2 : cycleLeTwoCount n₀ K + cycleGeThreeCount n₀ K = K := by
    unfold cycleLeTwoCount cycleGeThreeCount
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ j ∈ Finset.range K,
        (if cycleVal n₀ j ≤ 2 then 1 else 0) + (if 3 ≤ cycleVal n₀ j then 1 else 0) = 1 := by
      intro j _; split_ifs <;> omega
    rw [Finset.sum_congr rfl hpt]; simp
  have h3 : cycleGeThreeCount n₀ K ≤ cycleHighExcess n₀ K := by
    unfold cycleGeThreeCount cycleHighExcess
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs <;> omega
  have h1_le_le2 : cycleOneCount n₀ K ≤ cycleLeTwoCount n₀ K := by
    unfold cycleOneCount cycleLeTwoCount
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs <;> omega
  refine ⟨h1, h2, h3, fun hle => ⟨by omega, by omega⟩⟩

/-- Fast structural Syracuse reach-1 checker for tiny odd numbers `{3, 5, ..., 25}` (ZERO valley sieve!). -/
private def stripTwosSmall : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then stripTwosSmall fuel (n / 2) else n

private theorem stripTwosSmall_sound :
    ∀ (f n : ℕ), 0 < n → stripTwosSmall f n % 2 = 1 → stripTwosSmall f n = stripTwos n := by
  intro f
  induction f with
  | zero =>
    intro n _ hodd
    exact (stripTwos_odd_self hodd).symm
  | succ f ih =>
    intro n hpos hodd
    unfold stripTwosSmall at hodd ⊢
    split_ifs at hodd ⊢ with hev
    · rw [stripTwos_even (by omega) hev]
      exact ih (n / 2) (by omega) hodd
    · exact (stripTwos_odd_self (by omega)).symm

private def reachesOneSyrFast : ℕ → ℕ → Bool
  | 0, n => decide (n = 1)
  | fuel + 1, n =>
    decide (n = 1) ||
    (let y := stripTwosSmall 20 (3 * n + 1)
     decide (y % 2 = 1) && reachesOneSyrFast fuel y)

private theorem reachesOneSyrFast_sound :
    ∀ (f n : ℕ), reachesOneSyrFast f n = true → ∃ t ≤ f, syracuseIter t n = 1 := by
  intro f
  induction f with
  | zero =>
    intro n h
    simp only [reachesOneSyrFast, decide_eq_true_eq] at h
    exact ⟨0, le_rfl, h⟩
  | succ f ih =>
    intro n h
    simp only [reachesOneSyrFast, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | ⟨hodd, hrec⟩
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · have hy : stripTwosSmall 20 (3 * n + 1) = syracuseStep n :=
        stripTwosSmall_sound 20 (3 * n + 1) (by omega) hodd
      rw [hy] at hrec
      rcases ih (syracuseStep n) hrec with ⟨t, ht, h1⟩
      exact ⟨t + 1, by omega, by simpa [syracuseIter, Function.iterate_succ_apply] using h1⟩

private theorem tiny_twelve_odds_reach_one :
    (List.range 12).all (fun i => reachesOneSyrFast 40 (2 * i + 3)) = true := by
  decide

/-- Helper: no element of a nontrivial `3x + 1` cycle can ever reach `1`. -/
theorem nontrivial_cycle_never_one {n₀ K : ℕ} (hn : 1 < n₀) (hK : 1 ≤ K)
    (hcyc : syracuseIter K n₀ = n₀) (t : ℕ) : syracuseIter t n₀ ≠ 1 := by
  intro h1
  have hfix : ∀ d, syracuseIter d 1 = 1 := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => rw [syracuseIter_succ', ih]; decide
  have hmult : ∀ q, syracuseIter (K * q) n₀ = n₀ := by
    intro q
    induction q with
    | zero => simp [syracuseIter_zero]
    | succ q ih =>
      rw [show K * (q + 1) = K * q + K by ring]
      have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
      dsimp only [syracuseIter]
      rw [Function.iterate_add_apply, hcyc']
      exact ih
  have hm := hmult (t + 1)
  have hge : t ≤ K * (t + 1) := by nlinarith
  have hcomp : syracuseIter (K * (t + 1)) n₀ =
      syracuseIter (K * (t + 1) - t) (syracuseIter t n₀) := by
    dsimp only [syracuseIter]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge]
  rw [hcomp, h1, hfix] at hm
  omega

/-- **Theorem 0.3 (`nontrivial_cycle_min_ge_27`) — Tiny 12-Odd-Check Floor (`x_min ≥ 27`)**:
checking ONLY `{3, 5, 7, ..., 25}` (12 odd integers, ZERO valley sieve!) proves every element
of EVERY nontrivial odd `3x + 1` cycle satisfies `27 ≤ syracuseIter j n₀`! -/
theorem nontrivial_cycle_min_ge_27 {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    27 ≤ syracuseIter j n₀ := by
  have hj_odd := syracuseIter_odd hodd j
  rcases hj_odd with ⟨m, hm⟩
  by_contra hlt
  have hne1 : syracuseIter j n₀ ≠ 1 := nontrivial_cycle_never_one hn hK hcyc j
  have hm_ge : 1 ≤ m := by omega
  have hm_lt : m - 1 < 12 := by omega
  have hall := tiny_twelve_odds_reach_one
  simp only [List.all_eq_true, List.mem_range] at hall
  have hchk := hall (m - 1) hm_lt
  rw [show 2 * (m - 1) + 3 = syracuseIter j n₀ by omega] at hchk
  rcases reachesOneSyrFast_sound 40 (syracuseIter j n₀) hchk with ⟨t, _, ht1⟩
  have hcomp : syracuseIter (t + j) n₀ = 1 := by
    dsimp only [syracuseIter] at ht1 ⊢
    rw [Function.iterate_add_apply]
    exact ht1
  exact nontrivial_cycle_never_one hn hK hcyc (t + j) hcomp

/-- **Theorem 0.4 (`nontrivial_cycle_54_41_ratio_law`) — Elementary `x_min ≥ 27` Product & Ratio Law**:
for EVERY nontrivial odd `3x + 1` `K`-cycle (`1 < n₀`, `1 ≤ K`):
1. **`2 ^ S * 27 ^ K < 82 ^ K`** (strict pure-`ℕ` inequality!),
2. **`S < 2 * K`** (so `G := 2 * K - S ≥ 1`),
3. **`54 ^ K < 41 ^ K * 2 ^ (2 * K - S)`**,
4. **`54 ^ K < 41 ^ K * 2 ^ c_1`** (`> 39.73%` of all odd steps have `v_j = 1`)! -/
theorem nontrivial_cycle_54_41_ratio_law {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀) :
    2 ^ cycleSumVal n₀ K * 27 ^ K < 82 ^ K ∧
    cycleSumVal n₀ K < 2 * K ∧
    54 ^ K < 41 ^ K * 2 ^ (2 * K - cycleSumVal n₀ K) ∧
    54 ^ K < 41 ^ K * 2 ^ cycleOneCount n₀ K := by
  have hmin : ∀ j, 27 ≤ syracuseIter j n₀ := nontrivial_cycle_min_ge_27 hn hodd hK hcyc
  -- Each step satisfies `27 * (2^(v_j) * n_{j+1}) ≤ 82 * n_j`, and AT LEAST ONE `j < K` is strict (`28 ≤ n_j`)!
  have hstep_le : ∀ j, 27 * (2 ^ cycleVal n₀ j * syracuseIter (j + 1) n₀) ≤ 82 * syracuseIter j n₀ := by
    intro j
    have hmul : 2 ^ cycleVal n₀ j * syracuseIter (j + 1) n₀ = 3 * syracuseIter j n₀ + 1 := by
      rw [syracuseIter_succ']
      exact twoVal_mul_stripTwos (3 * syracuseIter j n₀ + 1)
    rw [hmul]
    have := hmin j
    omega
  have hex_strict : ∃ j₀ < K, 27 < syracuseIter j₀ n₀ := by
    by_cases h27 : n₀ = 27
    · have hK2 : 2 ≤ K := by
        by_contra hlt
        have hK1 : K = 1 := by omega
        subst hK1
        rw [h27] at hcyc
        have hs27 : syracuseIter 1 27 = 41 := by decide
        omega
      refine ⟨1, by omega, ?_⟩
      rw [h27, show syracuseIter 1 27 = 41 by decide]
      omega
    · have := hmin 0
      rw [syracuseIter_zero] at this
      exact ⟨0, by omega, by rw [syracuseIter_zero]; omega⟩
  rcases hex_strict with ⟨j₀, hj₀, hgt27⟩
  have hstep_lt : 27 * (2 ^ cycleVal n₀ j₀ * syracuseIter (j₀ + 1) n₀) < 82 * syracuseIter j₀ n₀ := by
    have hmul : 2 ^ cycleVal n₀ j₀ * syracuseIter (j₀ + 1) n₀ = 3 * syracuseIter j₀ n₀ + 1 := by
      rw [syracuseIter_succ']
      exact twoVal_mul_stripTwos (3 * syracuseIter j₀ n₀ + 1)
    rw [hmul]; omega
  -- Multiply across `j ∈ Finset.range K`:
  have hprod_pos : ∀ j, 0 < 27 * (2 ^ cycleVal n₀ j * syracuseIter (j + 1) n₀) := fun j =>
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by have := hmin (j + 1); omega))
  have hprod_lt :
      (∏ j ∈ Finset.range K, (27 * (2 ^ cycleVal n₀ j * syracuseIter (j + 1) n₀))) <
        ∏ j ∈ Finset.range K, (82 * syracuseIter j n₀) := by
    have hsplit : Finset.range K = insert j₀ ((Finset.range K).erase j₀) :=
      (Finset.insert_erase (Finset.mem_range.mpr hj₀)).symm
    rw [hsplit, Finset.prod_insert (Finset.notMem_erase j₀ _),
        Finset.prod_insert (Finset.notMem_erase j₀ _)]
    have hrest_le :
        (∏ j ∈ (Finset.range K).erase j₀, (27 * (2 ^ cycleVal n₀ j * syracuseIter (j + 1) n₀))) ≤
          ∏ j ∈ (Finset.range K).erase j₀, (82 * syracuseIter j n₀) :=
      Finset.prod_le_prod fun j _ => hstep_le j
    have hrest_pos :
        0 < ∏ j ∈ (Finset.range K).erase j₀, (27 * (2 ^ cycleVal n₀ j * syracuseIter (j + 1) n₀)) :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => (hprod_pos j).ne')
    calc (27 * (2 ^ cycleVal n₀ j₀ * syracuseIter (j₀ + 1) n₀)) *
            (∏ j ∈ (Finset.range K).erase j₀, (27 * (2 ^ cycleVal n₀ j * syracuseIter (j + 1) n₀)))
        ≤ (27 * (2 ^ cycleVal n₀ j₀ * syracuseIter (j₀ + 1) n₀)) *
            (∏ j ∈ (Finset.range K).erase j₀, (82 * syracuseIter j n₀)) :=
          Nat.mul_le_mul_left _ hrest_le
      _ < (82 * syracuseIter j₀ n₀) *
            (∏ j ∈ (Finset.range K).erase j₀, (82 * syracuseIter j n₀)) :=
          Nat.mul_lt_mul_of_pos_right hstep_lt (lt_of_lt_of_le hrest_pos hrest_le)
  -- Telescope `∏_{j < K} syracuseIter (j + 1) n₀ = ∏_{j < K} syracuseIter j n₀`:
  have htel :
      (∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀) =
        ∏ j ∈ Finset.range K, syracuseIter j n₀ := by
    have h1 := Finset.prod_range_succ (fun j => syracuseIter j n₀) K
    have h2 := Finset.prod_range_succ' (fun j => syracuseIter j n₀) K
    rw [hcyc] at h1
    rw [syracuseIter_zero] at h2
    have hn0 : 0 < n₀ := by omega
    exact Nat.eq_of_mul_eq_mul_right hn0 (by rw [← h2, ← h1])
  have hlhs_eq :
      (∏ j ∈ Finset.range K, (27 * (2 ^ cycleVal n₀ j * syracuseIter (j + 1) n₀))) =
        (2 ^ cycleSumVal n₀ K * 27 ^ K) * (∏ j ∈ Finset.range K, syracuseIter j n₀) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, htel]
    rw [Finset.prod_pow_eq_pow_sum]
    unfold cycleSumVal
    ring
  have hrhs_eq :
      (∏ j ∈ Finset.range K, (82 * syracuseIter j n₀)) =
        82 ^ K * (∏ j ∈ Finset.range K, syracuseIter j n₀) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hlhs_eq, hrhs_eq] at hprod_lt
  have hbound : 2 ^ cycleSumVal n₀ K * 27 ^ K < 82 ^ K :=
    Nat.lt_of_mul_lt_mul_right hprod_lt
  have hS_lt : cycleSumVal n₀ K < 2 * K := by
    by_contra hge
    have hpow : 4 ^ K ≤ 2 ^ cycleSumVal n₀ K := by
      have : 4 ^ K = 2 ^ (2 * K) := by rw [pow_mul]; norm_num
      rw [this]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h108 : 108 ^ K ≤ 2 ^ cycleSumVal n₀ K * 27 ^ K := by
      have : 108 ^ K = 4 ^ K * 27 ^ K := by rw [← mul_pow]; norm_num
      rw [this]
      exact Nat.mul_le_mul_right _ hpow
    have h82_lt : 82 ^ K < 108 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have h54_41 : 54 ^ K < 41 ^ K * 2 ^ (2 * K - cycleSumVal n₀ K) := by
    have hmul : 2 ^ (2 * K) * 27 ^ K < 82 ^ K * 2 ^ (2 * K - cycleSumVal n₀ K) := by
      have h1 : 2 ^ (2 * K) = 2 ^ cycleSumVal n₀ K * 2 ^ (2 * K - cycleSumVal n₀ K) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hS_lt)]
      rw [h1, show 2 ^ cycleSumVal n₀ K * 2 ^ (2 * K - cycleSumVal n₀ K) * 27 ^ K =
          (2 ^ cycleSumVal n₀ K * 27 ^ K) * 2 ^ (2 * K - cycleSumVal n₀ K) by ring]
      exact Nat.mul_lt_mul_of_pos_right hbound (Nat.pow_pos (by decide))
    have hlhs : 2 ^ (2 * K) * 27 ^ K = 2 ^ K * 54 ^ K := by
      have : 2 ^ (2 * K) = 2 ^ K * 2 ^ K := by rw [← pow_add, two_mul]
      rw [this, mul_assoc, ← mul_pow]; norm_num
    have hrhs : 82 ^ K * 2 ^ (2 * K - cycleSumVal n₀ K) =
        2 ^ K * (41 ^ K * 2 ^ (2 * K - cycleSumVal n₀ K)) := by
      have : 82 ^ K = 2 ^ K * 41 ^ K := by rw [← mul_pow]; norm_num
      rw [this, mul_assoc]
    rw [hlhs, hrhs] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h54_c1 : 54 ^ K < 41 ^ K * 2 ^ cycleOneCount n₀ K := by
    have hcons := (cycle_deficit_conservation (K := K) hodd).2.2.2 (le_of_lt hS_lt)
    have hle : 2 * K - cycleSumVal n₀ K ≤ cycleOneCount n₀ K := by omega
    exact lt_of_lt_of_le h54_41 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle))
  exact ⟨hbound, hS_lt, h54_41, h54_c1⟩

/-- Helper: cyclic rotation of a `K`-cycle preserves all invariants and shifts `cycleVal` cyclically. -/
theorem cycle_rotate_invariants {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀) (r : ℕ) :
    let m₀ := syracuseIter r n₀
    1 < m₀ ∧ Odd m₀ ∧ syracuseIter K m₀ = m₀ ∧
    (∀ j, cycleVal m₀ j = cycleVal n₀ ((r + j) % K)) ∧
    cycleSumVal m₀ K = cycleSumVal n₀ K ∧
    cycleOneCount m₀ K = cycleOneCount n₀ K ∧
    cycleHighExcess m₀ K = cycleHighExcess n₀ K := by
  have hper : ∀ t, syracuseIter t n₀ = syracuseIter (t % K) n₀ := by
    intro t
    have haux : ∀ q s, syracuseIter (K * q + s) n₀ = syracuseIter s n₀ := by
      intro q s
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show K * (q + 1) + s = (K * q + s) + K by ring]
        have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
        dsimp only [syracuseIter]
        rw [Function.iterate_add_apply, hcyc']
        exact ih
    conv_lhs => rw [← Nat.div_add_mod t K]
    exact haux (t / K) (t % K)
  set m₀ := syracuseIter r n₀
  have hm_gt : 1 < m₀ := by
    have := nontrivial_cycle_min_ge_27 hn hodd hK hcyc r; omega
  have hm_odd : Odd m₀ := syracuseIter_odd hodd r
  have hm_cyc : syracuseIter K m₀ = m₀ := by
    dsimp only [m₀, syracuseIter]
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
    rw [hcyc']
  have hm_val : ∀ j, cycleVal m₀ j = cycleVal n₀ ((r + j) % K) := fun j => by
    unfold cycleVal
    have hcomp : syracuseIter j m₀ = syracuseIter (r + j) n₀ := by
      dsimp only [m₀, syracuseIter]
      rw [add_comm, Function.iterate_add_apply]
    rw [hcomp, hper (r + j)]
  -- Cyclic shift `j ↦ (r + j) % K` is a bijection on `Finset.range K`!
  have hbij : ∀ (f : ℕ → ℕ),
      (∑ j ∈ Finset.range K, f (cycleVal m₀ j)) = ∑ j ∈ Finset.range K, f (cycleVal n₀ j) := by
    intro f
    have h1 : (∑ j ∈ Finset.range K, f (cycleVal m₀ j)) =
        ∑ j ∈ Finset.range K, f (cycleVal n₀ ((r + j) % K)) :=
      Finset.sum_congr rfl fun j _ => by rw [hm_val j]
    rw [h1]
    refine Finset.sum_bij (fun j _ => (r + j) % K) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro a ha b hb heq
      rw [Finset.mem_range] at ha hb
      have hsub : (r + a) % K = (r + b) % K := heq
      have hmod_a : a = ((r + a) + (K - r % K)) % K := by
        have hdiv : K * (r / K) + r % K = r := Nat.div_add_mod r K
        have hlt_r : r % K < K := Nat.mod_lt r (by omega)
        have hmul : K * (r / K + 1) = K * (r / K) + K := by ring
        have h1 : (r + a) + (K - r % K) = K * (r / K + 1) + a := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
      have hmod_b : b = ((r + b) + (K - r % K)) % K := by
        have hdiv : K * (r / K) + r % K = r := Nat.div_add_mod r K
        have hlt_r : r % K < K := Nat.mod_lt r (by omega)
        have hmul : K * (r / K + 1) = K * (r / K) + K := by ring
        have h1 : (r + b) + (K - r % K) = K * (r / K + 1) + b := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      rw [hmod_a, hmod_b, Nat.add_mod (r + a), Nat.add_mod (r + b), hsub]
    · intro y hy
      rw [Finset.mem_range] at hy
      refine ⟨(y + (K - r % K)) % K, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hdiv : K * (r / K) + r % K = r := Nat.div_add_mod r K
      have hlt_r : r % K < K := Nat.mod_lt r (by omega)
      have hmul : K * (r / K + 1) = K * (r / K) + K := by ring
      have h1 : r + (y + (K - r % K)) = K * (r / K + 1) + y := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  exact ⟨hm_gt, hm_odd, hm_cyc, hm_val,
    hbij id, hbij (fun x => if x = 1 then 1 else 0), hbij (fun x => x - 2)⟩

/-- Helper: whenever a `K`-cycle has at least one `v = 1` AND at least one `v ≥ 2`, there exists
a cyclic rotation `r < K` placing `v_0 = 1` and `v_{K-1} ≥ 2`! -/
theorem exists_rotation_one_after_ge_two {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀)
    (hc1_pos : 1 ≤ cycleOneCount n₀ K) (hc1_lt : cycleOneCount n₀ K < K) :
    ∃ r < K, cycleVal (syracuseIter r n₀) 0 = 1 ∧ 2 ≤ cycleVal (syracuseIter r n₀) (K - 1) := by
  have h1 : ∃ i < K, cycleVal n₀ i = 1 := by
    by_contra hall
    push Not at hall
    have hzero : cycleOneCount n₀ K = 0 := by
      unfold cycleOneCount
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne := hall j (Finset.mem_range.mp hj)
      simp [hne]
    omega
  have h2 : ∃ j < K, 2 ≤ cycleVal n₀ j := by
    by_contra hall
    push Not at hall
    have hall1 : cycleOneCount n₀ K = K := by
      unfold cycleOneCount
      have hpt : ∀ j ∈ Finset.range K, (if cycleVal n₀ j = 1 then 1 else 0) = 1 := by
        intro j hj
        have hv1 := cycleVal_pos hodd j
        have hlt2 := hall j (Finset.mem_range.mp hj)
        have : cycleVal n₀ j = 1 := by omega
        simp [this]
      rw [Finset.sum_congr rfl hpt]; simp
    omega
  -- Walk forward from a `≥ 2` index `j` until the first `= 1` index!
  rcases h1 with ⟨i, hi, hvi⟩
  rcases h2 with ⟨j, hj, hvj⟩
  have hex_d : ∃ d, cycleVal n₀ ((j + d) % K) = 1 := by
    refine ⟨(i + (K - j)) % K, ?_⟩
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : j + (i + (K - j)) = K + i := by omega
    rw [hsum, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
    exact hvi
  classical
  let d := Nat.find hex_d
  have hd_spec : cycleVal n₀ ((j + d) % K) = 1 := Nat.find_spec hex_d
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, add_zero, Nat.mod_eq_of_lt hj] at hd_spec
    omega
  have hprev_ne : cycleVal n₀ ((j + (d - 1)) % K) ≠ 1 :=
    Nat.find_min hex_d (by omega)
  have hprev_ge2 : 2 ≤ cycleVal n₀ ((j + (d - 1)) % K) := by
    have := cycleVal_pos hodd ((j + (d - 1)) % K); omega
  set r := (j + d) % K
  have hr_lt : r < K := Nat.mod_lt _ (by omega)
  have hrot := cycle_rotate_invariants hn hodd hK hcyc r
  refine ⟨r, hr_lt, ?_, ?_⟩
  · rw [hrot.2.2.2.1 0, add_zero, Nat.mod_eq_of_lt hr_lt]
    exact hd_spec
  · rw [hrot.2.2.2.1 (K - 1)]
    have heq : (r + (K - 1)) % K = (j + (d - 1)) % K := by
      dsimp only [r]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : j + d + (K - 1) = K + (j + (d - 1)) := by omega
      rw [h1, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
    rw [heq]
    exact hprev_ge2

end CycleFoundation

/-!
## §1. `[IX2]` Exact `4^K`-Deficit Law (`2K - S ≥ 6`) & Zero-Sieve `K ≥ 15, S ≥ 24` Theorem
-/

section FourPowDeficitLaw

/-- Zero-allocation modular step loop verifying `f (r - e) ((p2 * 2^e) % D) = true` for `0 ≤ e ≤ k`. -/
private def checkAllStep (f : ℕ → ℕ → Bool) (D : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, r, p2 => f r p2
  | k + 1, r, p2 => f r p2 && checkAllStep f D k (r - 1) ((2 * p2) % D)

private theorem checkAllStep_sound (f : ℕ → ℕ → Bool) (D : ℕ) (hD : 0 < D) :
    ∀ (k r p2 : ℕ), p2 < D → checkAllStep f D k r p2 = true →
      ∀ e ≤ k, e ≤ r → f (r - e) ((p2 * 2 ^ e) % D) = true := by
  intro k
  induction k with
  | zero =>
    intro r p2 hp2 hchk e he _
    have he0 : e = 0 := by omega
    subst he0
    simp only [Nat.sub_zero, pow_zero, mul_one, Nat.mod_eq_of_lt hp2]
    exact hchk
  | succ k ih =>
    intro r p2 hp2 hchk e he her
    simp only [checkAllStep, Bool.and_eq_true] at hchk
    cases e with
    | zero =>
      simp only [Nat.sub_zero, pow_zero, mul_one, Nat.mod_eq_of_lt hp2]
      exact hchk.1
    | succ e =>
      have hrec := ih (r - 1) ((2 * p2) % D) (Nat.mod_lt _ hD) hchk.2 e (by omega) (by omega)
      have hsub : r - 1 - e = r - (e + 1) := by omega
      have hpow : (2 * p2) % D * 2 ^ e % D = p2 * 2 ^ (e + 1) % D := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show 2 * p2 * 2 ^ e = p2 * 2 ^ (e + 1) by
          rw [pow_succ']; ring]
      rw [hsub, hpow] at hrec
      exact hrec

/-- Zero-allocation recursive modular DFS checking EVERY composition `(v_0, ..., v_{slots-1})`
with `∑ (v_j - 1) ≤ rem` has `cycleWeightAux (slots + 1) v wMod pow2Mod % D ≠ 0`! -/
private def checkCompsGenMod (D : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, wMod, pow2Mod => decide ((3 * wMod + pow2Mod) % D ≠ 0)
  | slots + 1, rem, wMod, pow2Mod =>
    let w' := (3 * wMod + pow2Mod) % D
    checkAllStep (fun r p2 => checkCompsGenMod D slots r w' p2) D rem rem ((2 * pow2Mod) % D)

private theorem checkCompsGenMod_sound (D : ℕ) (hD : 0 < D) :
    ∀ (slots rem wMod pow2Mod : ℕ) (v : ℕ → ℕ),
      checkCompsGenMod D slots rem wMod pow2Mod = true →
      (∀ j < slots, 1 ≤ v j) →
      (∑ j ∈ Finset.range slots, (v j - 1)) ≤ rem →
      cycleWeightAux (slots + 1) v wMod pow2Mod % D ≠ 0 := by
  intro slots
  induction slots with
  | zero =>
    intro rem wMod pow2Mod v hchk _ _
    simp only [checkCompsGenMod, decide_eq_true_eq] at hchk
    simpa [cycleWeightAux] using hchk
  | succ slots ih =>
    intro rem wMod pow2Mod v hchk hv1 hsum
    simp only [checkCompsGenMod] at hchk
    set e := v 0 - 1
    have hv0_ge : 1 ≤ v 0 := hv1 0 (Nat.zero_lt_succ slots)
    have hsum_split : (∑ j ∈ Finset.range (slots + 1), (v j - 1)) =
        e + ∑ j ∈ Finset.range slots, (v (j + 1) - 1) := by
      rw [Finset.sum_range_succ']
      dsimp only [e]; omega
    have he_le : e ≤ rem := by omega
    have hsub := checkAllStep_sound
      (fun r p2 => checkCompsGenMod D slots r ((3 * wMod + pow2Mod) % D) p2)
      D hD rem rem ((2 * pow2Mod) % D) (Nat.mod_lt _ hD) hchk e he_le he_le
    have hih := ih (rem - e) ((3 * wMod + pow2Mod) % D) (((2 * pow2Mod) % D * 2 ^ e) % D)
      (fun j => v (j + 1)) hsub (fun j hj => hv1 (j + 1) (Nat.succ_lt_succ hj)) (by omega)
    have hp2_eq : ((2 * pow2Mod) % D * 2 ^ e) % D = (pow2Mod * 2 ^ v 0) % D := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show 2 * pow2Mod * 2 ^ e = pow2Mod * 2 ^ v 0 by
        have : v 0 = e + 1 := by omega
        rw [this, pow_succ']; ring]
    rw [hp2_eq] at hih
    change cycleWeightAux (slots + 1) (fun j => v (j + 1)) (3 * wMod + pow2Mod)
      (pow2Mod * 2 ^ v 0) % D ≠ 0
    rw [cycleWeightAux_mod D (slots + 1)]
    exact hih

-- Compact modular DFS certificates for `(5, 8)` (`10` leaves) and `(10, 16)` (`1,287` leaves)!
private theorem hcert_K5_S8 : checkCompsGenMod 13 3 2 1 2 = true := by decide
private theorem hcert_K10_S16 : checkCompsGenMod 6487 8 5 1 2 = true := by decide

/-- Elimination of ALL `(K, S) = (5, 8)` cycles (`10` leaves mod `13`)! -/
theorem no_cycle_K5_S8 {n₀ : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hcyc : syracuseIter 5 n₀ = n₀) (hS : cycleSumVal n₀ 5 = 8) : False := by
  have hcons := cycle_deficit_conservation (K := 5) hodd
  have hc1_pos : 1 ≤ cycleOneCount n₀ 5 := by omega
  have hc1_lt : cycleOneCount n₀ 5 < 5 := by
    by_contra hge
    have hall1 : ∀ j < 5, cycleVal n₀ j = 1 := by
      intro j hj
      by_contra hne
      have hle4 : cycleOneCount n₀ 5 ≤ 4 := by
        unfold cycleOneCount
        have hsplit : Finset.range 5 = insert j ((Finset.range 5).erase j) :=
          (Finset.insert_erase (Finset.mem_range.mpr hj)).symm
        rw [hsplit, Finset.sum_insert (Finset.notMem_erase j _)]
        simp only [hne, ↓reduceIte, zero_add]
        calc ∑ x ∈ (Finset.range 5).erase j, (if cycleVal n₀ x = 1 then 1 else 0)
            ≤ ∑ _x ∈ (Finset.range 5).erase j, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = 4 := by simp [Finset.card_erase_of_mem (Finset.mem_range.mpr hj)]
      omega
    have hS5 : cycleSumVal n₀ 5 = 5 := by
      unfold cycleSumVal
      rw [Finset.sum_congr rfl fun j hj => hall1 j (Finset.mem_range.mp hj)]; simp
    omega
  rcases exists_rotation_one_after_ge_two hn hodd (by decide) hcyc hc1_pos hc1_lt with ⟨r, _, hv0, hv4⟩
  set m₀ := syracuseIter r n₀
  change cycleVal m₀ 0 = 1 at hv0
  change 2 ≤ cycleVal m₀ 4 at hv4
  have hrot := cycle_rotate_invariants hn hodd (by decide) hcyc r
  have hm_odd : Odd m₀ := hrot.2.1
  have hSm : cycleSumVal m₀ 5 = 8 := by rw [hrot.2.2.2.2.1, hS]
  have heq := (cycle_exact_equation (by decide) hrot.2.2.1).2
  rw [hSm] at heq
  have hdiv0 : cycleWeightAux 5 (cycleVal m₀) 0 1 % 13 = 0 := by
    rw [← heq, show 2 ^ 8 - 3 ^ 5 = 13 by norm_num, Nat.mul_mod_left]
  -- Peel `j = 0` (`v_0 = 1`), leaving `slots = 3` (`j = 1, 2, 3`) with excess `≤ 2` (since `v_4 ≥ 2`)!
  have hsum_mid : (∑ j ∈ Finset.range 3, (cycleVal m₀ (j + 1) - 1)) ≤ 2 := by
    have hsplit : cycleSumVal m₀ 5 =
        cycleVal m₀ 0 + (∑ j ∈ Finset.range 3, cycleVal m₀ (j + 1)) + cycleVal m₀ 4 := by
      unfold cycleSumVal
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      omega
    have hsub : (∑ j ∈ Finset.range 3, (cycleVal m₀ (j + 1) - 1)) + 3 =
        ∑ j ∈ Finset.range 3, cycleVal m₀ (j + 1) := by
      have h1 : ∀ j ∈ Finset.range 3, (cycleVal m₀ (j + 1) - 1) + 1 = cycleVal m₀ (j + 1) := by
        intro j _; have := cycleVal_pos hm_odd (j + 1); omega
      calc (∑ j ∈ Finset.range 3, (cycleVal m₀ (j + 1) - 1)) + 3
          = (∑ j ∈ Finset.range 3, (cycleVal m₀ (j + 1) - 1)) + ∑ _j ∈ Finset.range 3, 1 := by simp
        _ = ∑ j ∈ Finset.range 3, ((cycleVal m₀ (j + 1) - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ j ∈ Finset.range 3, cycleVal m₀ (j + 1) := Finset.sum_congr rfl h1
    omega
  have hne0 := checkCompsGenMod_sound 13 (by decide) 3 2 1 2 (fun j => cycleVal m₀ (j + 1))
    hcert_K5_S8 (fun j _ => cycleVal_pos hm_odd (j + 1)) hsum_mid
  have hpeel : cycleWeightAux 5 (cycleVal m₀) 0 1 =
      cycleWeightAux 4 (fun j => cycleVal m₀ (j + 1)) 1 2 := by
    simp only [cycleWeightAux, hv0]; norm_num
  rw [hpeel] at hdiv0
  exact hne0 hdiv0

/-- Elimination of ALL `(K, S) = (10, 16)` cycles (`1,287` leaves mod `6487`)! -/
theorem no_cycle_K10_S16 {n₀ : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hcyc : syracuseIter 10 n₀ = n₀) (hS : cycleSumVal n₀ 10 = 16) : False := by
  have hcons := cycle_deficit_conservation (K := 10) hodd
  have hc1_pos : 1 ≤ cycleOneCount n₀ 10 := by omega
  have hc1_lt : cycleOneCount n₀ 10 < 10 := by
    by_contra hge
    have hall1 : ∀ j < 10, cycleVal n₀ j = 1 := by
      intro j hj
      by_contra hne
      have hle9 : cycleOneCount n₀ 10 ≤ 9 := by
        unfold cycleOneCount
        have hsplit : Finset.range 10 = insert j ((Finset.range 10).erase j) :=
          (Finset.insert_erase (Finset.mem_range.mpr hj)).symm
        rw [hsplit, Finset.sum_insert (Finset.notMem_erase j _)]
        simp only [hne, ↓reduceIte, zero_add]
        calc ∑ x ∈ (Finset.range 10).erase j, (if cycleVal n₀ x = 1 then 1 else 0)
            ≤ ∑ _x ∈ (Finset.range 10).erase j, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = 9 := by simp [Finset.card_erase_of_mem (Finset.mem_range.mpr hj)]
      omega
    have hS10 : cycleSumVal n₀ 10 = 10 := by
      unfold cycleSumVal
      rw [Finset.sum_congr rfl fun j hj => hall1 j (Finset.mem_range.mp hj)]; simp
    omega
  rcases exists_rotation_one_after_ge_two hn hodd (by decide) hcyc hc1_pos hc1_lt with ⟨r, _, hv0, hv9⟩
  set m₀ := syracuseIter r n₀
  change cycleVal m₀ 0 = 1 at hv0
  change 2 ≤ cycleVal m₀ 9 at hv9
  have hrot := cycle_rotate_invariants hn hodd (by decide) hcyc r
  have hm_odd : Odd m₀ := hrot.2.1
  have hSm : cycleSumVal m₀ 10 = 16 := by rw [hrot.2.2.2.2.1, hS]
  have heq := (cycle_exact_equation (by decide) hrot.2.2.1).2
  rw [hSm] at heq
  have hdiv0 : cycleWeightAux 10 (cycleVal m₀) 0 1 % 6487 = 0 := by
    rw [← heq, show 2 ^ 16 - 3 ^ 10 = 6487 by norm_num, Nat.mul_mod_left]
  have hsum_mid : (∑ j ∈ Finset.range 8, (cycleVal m₀ (j + 1) - 1)) ≤ 5 := by
    have hsplit : cycleSumVal m₀ 10 =
        cycleVal m₀ 0 + (∑ j ∈ Finset.range 8, cycleVal m₀ (j + 1)) + cycleVal m₀ 9 := by
      unfold cycleSumVal
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      omega
    have hsub : (∑ j ∈ Finset.range 8, (cycleVal m₀ (j + 1) - 1)) + 8 =
        ∑ j ∈ Finset.range 8, cycleVal m₀ (j + 1) := by
      have h1 : ∀ j ∈ Finset.range 8, (cycleVal m₀ (j + 1) - 1) + 1 = cycleVal m₀ (j + 1) := by
        intro j _; have := cycleVal_pos hm_odd (j + 1); omega
      calc (∑ j ∈ Finset.range 8, (cycleVal m₀ (j + 1) - 1)) + 8
          = (∑ j ∈ Finset.range 8, (cycleVal m₀ (j + 1) - 1)) + ∑ _j ∈ Finset.range 8, 1 := by simp
        _ = ∑ j ∈ Finset.range 8, ((cycleVal m₀ (j + 1) - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ j ∈ Finset.range 8, cycleVal m₀ (j + 1) := Finset.sum_congr rfl h1
    omega
  have hne0 := checkCompsGenMod_sound 6487 (by decide) 8 5 1 2 (fun j => cycleVal m₀ (j + 1))
    hcert_K10_S16 (fun j _ => cycleVal_pos hm_odd (j + 1)) hsum_mid
  have hpeel : cycleWeightAux 10 (cycleVal m₀) 0 1 =
      cycleWeightAux 9 (fun j => cycleVal m₀ (j + 1)) 1 2 := by
    simp only [cycleWeightAux, hv0]; norm_num
  rw [hpeel] at hdiv0
  exact hne0 hdiv0

/-- Helper: monotonicity of `(54/41)^K`: if `41^K0 * B ≤ 54^K0` and `K0 ≤ K`, then `41^K * B ≤ 54^K`. -/
private theorem ratio_54_41_mono {K0 K B : ℕ} (h0 : 41 ^ K0 * B ≤ 54 ^ K0) (hle : K0 ≤ K) :
    41 ^ K * B ≤ 54 ^ K := by
  have hdiff : K = K0 + (K - K0) := by omega
  rw [hdiff, pow_add, pow_add, show 41 ^ K0 * 41 ^ (K - K0) * B = (41 ^ K0 * B) * 41 ^ (K - K0) by ring]
  exact Nat.mul_le_mul h0 (Nat.pow_le_pow_left (by decide) _)

/-- **Theorem 1.1 (`nontrivial_cycle_four_pow_deficit_ge_six`) — Exact `4^K`-Deficit Law
(`2K - S ≥ 6`) & Zero-Sieve `K ≥ 15, S ≥ 24` Theorem**:
for EVERY `K ≥ 1` and EVERY nontrivial odd `3x + 1` `K`-cycle (`1 < n₀`, arbitrary valuation profile):
1. **`6 ≤ 2 * K - S`** (`S + 6 ≤ 2 * K`),
2. **`6 + ∑_{j < K} (v_j - 2) ≤ c_1`** (`c_1 - E ≥ 6`),
3. **`15 ≤ K`**, **`24 ≤ S`**, **`9 ≤ S - K`**, and **`16,777,216 ≤ 2 ^ S`**,
4. **`54 ^ K < 41 ^ K * 2 ^ (2 * K - S)`**, **`K + (2 * K - S) ≤ 2 * c_{≤ 2}`**, and
   **`54 ^ K * 2 ^ K < 41 ^ K * 4 ^ c_{≤ 2}`** (`c_{≤ 2} > 69.86% K`)! -/
theorem nontrivial_cycle_four_pow_deficit_ge_six {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀) :
    6 ≤ 2 * K - cycleSumVal n₀ K ∧
    6 + cycleHighExcess n₀ K ≤ cycleOneCount n₀ K ∧
    15 ≤ K ∧
    24 ≤ cycleSumVal n₀ K ∧
    9 ≤ cycleSumVal n₀ K - K ∧
    16777216 ≤ 2 ^ cycleSumVal n₀ K ∧
    54 ^ K < 41 ^ K * 2 ^ (2 * K - cycleSumVal n₀ K) ∧
    K + (2 * K - cycleSumVal n₀ K) ≤ 2 * cycleLeTwoCount n₀ K ∧
    54 ^ K * 2 ^ K < 41 ^ K * 4 ^ cycleLeTwoCount n₀ K := by
  have hrat := nontrivial_cycle_54_41_ratio_law hn hodd hK hcyc
  have heq := (cycle_exact_equation hK hcyc).1
  set S := cycleSumVal n₀ K
  set G := 2 * K - S
  have hG_pos : 1 ≤ G := by omega
  have hG6 : 6 ≤ G := by
    by_contra hlt
    have hK_le12 : K ≤ 12 := by
      by_contra hK13
      have h13 : 41 ^ 13 * 2 ^ 5 ≤ 54 ^ 13 := by norm_num
      have hK_bd := ratio_54_41_mono h13 (by omega : 13 ≤ K)
      have hpowG : 2 ^ G ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : 41 ^ K * 2 ^ G ≤ 41 ^ K * 2 ^ 5 := Nat.mul_le_mul_left _ hpowG
      omega
    -- Filter all `G ∈ {1..5}`, `K ∈ {1..12}`: ONLY `(K, G) ∈ {(5, 2), (10, 4)}` satisfy `3^K < 2^(2K-G) < (82/27)^K`!
    have hS_eq : S = 2 * K - G := by omega
    have h3_lt : 3 ^ K < 2 ^ (2 * K - G) := by rw [← hS_eq]; exact heq
    have h82_lt : 2 ^ (2 * K - G) * 27 ^ K < 82 ^ K := by rw [← hS_eq]; exact hrat.1
    have hfilter :
        ∀ i ∈ List.range 5, ∀ j ∈ List.range 12,
          i + 1 ≤ 2 * (j + 1) →
          3 ^ (j + 1) < 2 ^ (2 * (j + 1) - (i + 1)) →
          2 ^ (2 * (j + 1) - (i + 1)) * 27 ^ (j + 1) < 82 ^ (j + 1) →
          (j + 1 = 5 ∧ i + 1 = 2) ∨ (j + 1 = 10 ∧ i + 1 = 4) := by
      decide
    have hhit := hfilter (G - 1) (List.mem_range.mpr (by omega)) (K - 1)
      (List.mem_range.mpr (by omega))
    rw [show G - 1 + 1 = G by omega, show K - 1 + 1 = K by omega] at hhit
    rcases hhit (by omega) h3_lt h82_lt with ⟨rfl, hG2⟩ | ⟨rfl, hG4⟩
    · exact no_cycle_K5_S8 hn hodd hcyc (by change S = 8; omega)
    · exact no_cycle_K10_S16 hn hodd hcyc (by change S = 16; omega)
  have hcons := (cycle_deficit_conservation (K := K) hodd).2.2.2 (le_of_lt hrat.2.1)
  -- `K ≥ 15` immediately from `3^K < 2^S ≤ 2^(2K - 6) ⇒ 64 * 3^K < 4^K`!
  have hK15 : 15 ≤ K := by
    by_contra hlt
    have hpow : 64 * 3 ^ K < 4 ^ K := by
      have h1 : 2 ^ (2 * K) = 4 ^ K := by rw [pow_mul]; norm_num
      have h2 : 2 ^ S * 2 ^ G = 2 ^ (2 * K) := by rw [← pow_add, show S + G = 2 * K by omega]
      have h3 : 64 ≤ 2 ^ G := by
        calc 64 = 2 ^ 6 := by norm_num
          _ ≤ 2 ^ G := Nat.pow_le_pow_right (by decide) hG6
      calc 64 * 3 ^ K < 64 * 2 ^ S := Nat.mul_lt_mul_of_pos_left heq (by decide)
        _ ≤ 2 ^ G * 2 ^ S := Nat.mul_le_mul_right _ h3
        _ = 4 ^ K := by rw [mul_comm, h2, h1]
    interval_cases K <;> norm_num at hpow
  -- `S ≥ 24` from `3^15 ≤ 3^K < 2^S`!
  have hS24 : 24 ≤ S := by
    by_contra hlt
    have h1 : 3 ^ 15 ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK15
    have h2 : 2 ^ S ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ 23 < 3 ^ 15 := by norm_num
    omega
  -- `S - K ≥ 9` from `(3/2)^15 > 2^8` (`3^K < 2^S ⇒ 3^K < 2^K * 2^(S - K)`):
  have hSK9 : 9 ≤ S - K := by
    by_contra hlt
    have h1 : 2 ^ S ≤ 2 ^ K * 2 ^ 8 := by
      have : S ≤ K + 8 := by omega
      calc 2 ^ S ≤ 2 ^ (K + 8) := Nat.pow_le_pow_right (by decide) this
        _ = 2 ^ K * 2 ^ 8 := pow_add 2 K 8
    have h15 : 2 ^ 15 * 2 ^ 8 ≤ 3 ^ 15 := by norm_num
    have hmono : 2 ^ K * 2 ^ 8 ≤ 3 ^ K := by
      have hdiff : K = 15 + (K - 15) := by omega
      rw [hdiff, pow_add, pow_add, show 2 ^ 15 * 2 ^ (K - 15) * 2 ^ 8 = (2 ^ 15 * 2 ^ 8) * 2 ^ (K - 15) by ring]
      exact Nat.mul_le_mul h15 (Nat.pow_le_pow_left (by decide) _)
    omega
  have h2S_ge : 16777216 ≤ 2 ^ S := by
    calc 16777216 = 2 ^ 24 := by norm_num
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS24
  have hle2_exp : 54 ^ K * 2 ^ K < 41 ^ K * 4 ^ cycleLeTwoCount n₀ K := by
    have hmul := Nat.mul_lt_mul_of_pos_right hrat.2.2.1 (Nat.pow_pos (by decide : 0 < 2) (n := K))
    have hpow : 2 ^ (K + G) ≤ 4 ^ cycleLeTwoCount n₀ K := by
      have : 4 ^ cycleLeTwoCount n₀ K = 2 ^ (2 * cycleLeTwoCount n₀ K) := by rw [pow_mul]; norm_num
      rw [this]
      exact Nat.pow_le_pow_right (by decide) hcons.2
    calc 54 ^ K * 2 ^ K < 41 ^ K * 2 ^ G * 2 ^ K := hmul
      _ = 41 ^ K * 2 ^ (K + G) := by rw [pow_add]; ring
      _ ≤ 41 ^ K * 4 ^ cycleLeTwoCount n₀ K := Nat.mul_le_mul_left _ hpow
  exact ⟨hG6, by omega, hK15, hS24, hSK9, h2S_ge, hrat.2.2.1, hcons.2, hle2_exp⟩

end FourPowDeficitLaw

/-!
## §2. `[IW2]`++ Upgraded Dual `1`-Valuation Count (`c_1 ≥ 8`) & Pure `{1, 2}` Cycle `K ≥ 20`
-/

section DualOneCountEight

/-- Zero-allocation structural binary (`v_j ∈ {1, 2}`) modular DFS checking EVERY sequence of
`ones` ones and `twos` twos (`fuel = ones + twos`) followed by one final step has
`cycleWeightAux (fuel + 1) v wMod pow2Mod % D ≠ 0`! -/
private def checkBinMod (D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, wMod, pow2Mod => decide ((3 * wMod + pow2Mod) % D ≠ 0)
  | fuel + 1, 0, twos, wMod, pow2Mod =>
    checkBinMod D fuel 0 (twos - 1) ((3 * wMod + pow2Mod) % D) ((4 * pow2Mod) % D)
  | fuel + 1, ones + 1, 0, wMod, pow2Mod =>
    checkBinMod D fuel ones 0 ((3 * wMod + pow2Mod) % D) ((2 * pow2Mod) % D)
  | fuel + 1, ones + 1, twos + 1, wMod, pow2Mod =>
    let w' := (3 * wMod + pow2Mod) % D
    checkBinMod D fuel ones (twos + 1) w' ((2 * pow2Mod) % D) &&
    checkBinMod D fuel (ones + 1) twos w' ((4 * pow2Mod) % D)

private theorem checkBinMod_sound (D : ℕ) :
    ∀ (N ones twos : ℕ), ones + twos = N →
      ∀ (wMod pow2Mod : ℕ) (v : ℕ → ℕ),
        checkBinMod D N ones twos wMod pow2Mod = true →
        (∀ j < N, v j = 1 ∨ v j = 2) →
        (∑ j ∈ Finset.range N, if v j = 1 then 1 else 0) = ones →
        cycleWeightAux (N + 1) v wMod pow2Mod % D ≠ 0 := by
  intro N
  induction N with
  | zero =>
    intro ones twos _ wMod pow2Mod v hchk _ _
    simp only [checkBinMod, decide_eq_true_eq] at hchk
    simpa [cycleWeightAux] using hchk
  | succ N ih =>
    intro ones twos hsum wMod pow2Mod v hchk hbin hones
    have hv0 : v 0 = 1 ∨ v 0 = 2 := hbin 0 (Nat.zero_lt_succ N)
    have hones_split :
        (∑ j ∈ Finset.range (N + 1), if v j = 1 then 1 else 0) =
          (if v 0 = 1 then 1 else 0) + ∑ j ∈ Finset.range N, if v (j + 1) = 1 then 1 else 0 := by
      rw [Finset.sum_range_succ']
      omega
    have hrest_le : (∑ j ∈ Finset.range N, if v (j + 1) = 1 then 1 else 0) ≤ N := by
      calc ∑ j ∈ Finset.range N, (if v (j + 1) = 1 then 1 else 0)
          ≤ ∑ _j ∈ Finset.range N, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = N := by simp
    rcases hv0 with hv01 | hv02
    · have hones_pos : 1 ≤ ones := by simp only [hv01, ↓reduceIte] at hones_split; omega
      obtain ⟨ones', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ones ≠ 0)
      have hsub : checkBinMod D N ones' twos ((3 * wMod + pow2Mod) % D) ((2 * pow2Mod) % D) = true := by
        cases twos with
        | zero => simpa [checkBinMod] using hchk
        | succ twos' =>
          simp only [checkBinMod, Bool.and_eq_true] at hchk
          exact hchk.1
      have hrest_ones : (∑ j ∈ Finset.range N, if v (j + 1) = 1 then 1 else 0) = ones' := by
        simp only [hv01, ↓reduceIte] at hones_split; omega
      have hih := ih ones' twos (by omega) ((3 * wMod + pow2Mod) % D) ((2 * pow2Mod) % D)
        (fun j => v (j + 1)) hsub (fun j hj => hbin (j + 1) (Nat.succ_lt_succ hj)) hrest_ones
      change cycleWeightAux (N + 1) (fun j => v (j + 1)) (3 * wMod + pow2Mod)
        (pow2Mod * 2 ^ v 0) % D ≠ 0
      rw [hv01, cycleWeightAux_mod D (N + 1), show pow2Mod * 2 ^ 1 = 2 * pow2Mod by ring]
      exact hih
    · have hrest_ones : (∑ j ∈ Finset.range N, if v (j + 1) = 1 then 1 else 0) = ones := by
        simp only [hv02, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add] at hones_split; omega
      have htwos_pos : 1 ≤ twos := by omega
      obtain ⟨twos', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : twos ≠ 0)
      have hsub : checkBinMod D N ones twos' ((3 * wMod + pow2Mod) % D) ((4 * pow2Mod) % D) = true := by
        cases ones with
        | zero => simpa [checkBinMod] using hchk
        | succ ones' =>
          simp only [checkBinMod, Bool.and_eq_true] at hchk
          exact hchk.2
      have hih := ih ones twos' (by omega) ((3 * wMod + pow2Mod) % D) ((4 * pow2Mod) % D)
        (fun j => v (j + 1)) hsub (fun j hj => hbin (j + 1) (Nat.succ_lt_succ hj)) hrest_ones
      change cycleWeightAux (N + 1) (fun j => v (j + 1)) (3 * wMod + pow2Mod)
        (pow2Mod * 2 ^ v 0) % D ≠ 0
      rw [hv02, cycleWeightAux_mod D (N + 1), show pow2Mod * 2 ^ 2 = 4 * pow2Mod by ring]
      exact hih

-- Five ultra-fast sharded binary modular DFS certificates (≤ 3,003 leaves each!):
-- 1. `(15, 24, E = 0, c_1 = 6)`: `v_0 = 1, v_14 = 2`, middle 13 steps `(5 ones, 8 twos)` (`1,287` leaves)
private theorem hcert_K15_E0 : checkBinMod 2428309 13 5 8 1 2 = true := by decide
-- 2. `(15, 24, E = 1, c_1 = 7)`: `v_0 = 3`, middle 13 steps `(6 ones, 7 twos)` or `(7 ones, 6 twos)` (`1,716` + `1,716` leaves)
private theorem hcert_K15_E1_end1 : checkBinMod 2428309 13 6 7 1 8 = true := by decide
private theorem hcert_K15_E1_end2 : checkBinMod 2428309 13 7 6 1 8 = true := by decide
-- 3. `(17, 27, E = 0, c_1 = 7)`: `v_0 = 1, v_16 = 2`, shard by `v_1 ∈ {1, 2}` (`2,002` + `3,003` leaves)
private theorem hcert_K17_E0_v1 : checkBinMod 5077565 14 5 9 5 4 = true := by decide
private theorem hcert_K17_E0_v2 : checkBinMod 5077565 14 6 8 5 8 = true := by decide

/-- Elimination of ALL `(K, S, E) = (15, 24, 0)` cycles (`c_1 = 6`, `1,287` binary leaves)! -/
theorem no_cycle_K15_S24_E0 {n₀ : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hcyc : syracuseIter 15 n₀ = n₀) (hS : cycleSumVal n₀ 15 = 24)
    (hc1 : cycleOneCount n₀ 15 = 6) : False := by
  rcases exists_rotation_one_after_ge_two hn hodd (by decide) hcyc (by omega) (by omega) with
    ⟨r, _, hv0, hv14⟩
  set m₀ := syracuseIter r n₀
  change cycleVal m₀ 0 = 1 at hv0
  change 2 ≤ cycleVal m₀ 14 at hv14
  have hrot := cycle_rotate_invariants hn hodd (by decide) hcyc r
  have hm_odd : Odd m₀ := hrot.2.1
  have hSm : cycleSumVal m₀ 15 = 24 := by rw [hrot.2.2.2.2.1, hS]
  have hc1m : cycleOneCount m₀ 15 = 6 := by rw [hrot.2.2.2.2.2.1, hc1]
  have hcons := (cycle_deficit_conservation (K := 15) hm_odd).1
  have hE0 : cycleHighExcess m₀ 15 = 0 := by omega
  have hbin : ∀ j < 15, cycleVal m₀ j = 1 ∨ cycleVal m₀ j = 2 := by
    intro j hj
    have hv1 := cycleVal_pos hm_odd j
    have hle : cycleVal m₀ j - 2 ≤ cycleHighExcess m₀ 15 :=
      Finset.single_le_sum (f := fun i => cycleVal m₀ i - 2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hj)
    omega
  have hv14_eq2 : cycleVal m₀ 14 = 2 := by
    rcases hbin 14 (by decide) with h | h <;> omega
  have hones_mid : (∑ j ∈ Finset.range 13, if cycleVal m₀ (j + 1) = 1 then 1 else 0) = 5 := by
    have hsplit : cycleOneCount m₀ 15 =
        (if cycleVal m₀ 0 = 1 then 1 else 0) +
        (∑ j ∈ Finset.range 13, if cycleVal m₀ (j + 1) = 1 then 1 else 0) +
        (if cycleVal m₀ 14 = 1 then 1 else 0) := by
      unfold cycleOneCount
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      omega
    rw [hv0, hv14_eq2] at hsplit
    simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide] at hsplit
    omega
  have heq := (cycle_exact_equation (by decide) hrot.2.2.1).2
  rw [hSm] at heq
  have hdiv0 : cycleWeightAux 15 (cycleVal m₀) 0 1 % 2428309 = 0 := by
    rw [← heq, show 2 ^ 24 - 3 ^ 15 = 2428309 by norm_num, Nat.mul_mod_left]
  have hne0 := checkBinMod_sound 2428309 13 5 8 (by decide) 1 2 (fun j => cycleVal m₀ (j + 1))
    hcert_K15_E0 (fun j hj => hbin (j + 1) (by omega)) hones_mid
  have hpeel : cycleWeightAux 15 (cycleVal m₀) 0 1 =
      cycleWeightAux 14 (fun j => cycleVal m₀ (j + 1)) 1 2 := by
    simp only [cycleWeightAux, hv0]; norm_num
  rw [hpeel] at hdiv0
  exact hne0 hdiv0

/-- Elimination of ALL `(K, S, E) = (15, 24, 1)` cycles (`c_1 = 7`, `1,716 + 1,716` binary leaves)! -/
theorem no_cycle_K15_S24_E1 {n₀ : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hcyc : syracuseIter 15 n₀ = n₀) (hS : cycleSumVal n₀ 15 = 24)
    (hc1 : cycleOneCount n₀ 15 = 7) : False := by
  have hcons := (cycle_deficit_conservation (K := 15) hodd).1
  have hE1 : cycleHighExcess n₀ 15 = 1 := by omega
  -- Locate the unique index `r < 15` with `cycleVal n₀ r - 2 ≥ 1`, hence `cycleVal n₀ r = 3`!
  have hex3 : ∃ r < 15, 3 ≤ cycleVal n₀ r := by
    by_contra hall
    push Not at hall
    have hzero : cycleHighExcess n₀ 15 = 0 := by
      unfold cycleHighExcess
      refine Finset.sum_eq_zero fun j hj => ?_
      have := hall j (Finset.mem_range.mp hj); omega
    omega
  rcases hex3 with ⟨r, hr, hvr3⟩
  set m₀ := syracuseIter r n₀
  have hrot := cycle_rotate_invariants hn hodd (by decide) hcyc r
  have hm_odd : Odd m₀ := hrot.2.1
  have hSm : cycleSumVal m₀ 15 = 24 := by rw [hrot.2.2.2.2.1, hS]
  have hc1m : cycleOneCount m₀ 15 = 7 := by rw [hrot.2.2.2.2.2.1, hc1]
  have hEm : cycleHighExcess m₀ 15 = 1 := by rw [hrot.2.2.2.2.2.2, hE1]
  have hv0_ge3 : 3 ≤ cycleVal m₀ 0 := by
    rw [hrot.2.2.2.1 0, add_zero, Nat.mod_eq_of_lt hr]; exact hvr3
  have hv0_eq3 : cycleVal m₀ 0 = 3 := by
    have hle : cycleVal m₀ 0 - 2 ≤ cycleHighExcess m₀ 15 :=
      Finset.single_le_sum (f := fun i => cycleVal m₀ i - 2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by decide))
    omega
  have hE_tail : (∑ j ∈ Finset.range 14, (cycleVal m₀ (j + 1) - 2)) = 0 := by
    have hsplit : cycleHighExcess m₀ 15 =
        (cycleVal m₀ 0 - 2) + ∑ j ∈ Finset.range 14, (cycleVal m₀ (j + 1) - 2) := by
      unfold cycleHighExcess; rw [Finset.sum_range_succ']; omega
    rw [hv0_eq3] at hsplit; omega
  have hbin_tail : ∀ j < 14, cycleVal m₀ (j + 1) = 1 ∨ cycleVal m₀ (j + 1) = 2 := by
    intro j hj
    have hv1 := cycleVal_pos hm_odd (j + 1)
    have hle : cycleVal m₀ (j + 1) - 2 ≤ ∑ i ∈ Finset.range 14, (cycleVal m₀ (i + 1) - 2) :=
      Finset.single_le_sum (f := fun i => cycleVal m₀ (i + 1) - 2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hj)
    omega
  have hones_split :
      (∑ j ∈ Finset.range 13, if cycleVal m₀ (j + 1) = 1 then 1 else 0) +
        (if cycleVal m₀ 14 = 1 then 1 else 0) = 7 := by
    have h1 : cycleOneCount m₀ 15 =
        (if cycleVal m₀ 0 = 1 then 1 else 0) +
        (∑ j ∈ Finset.range 13, if cycleVal m₀ (j + 1) = 1 then 1 else 0) +
        (if cycleVal m₀ 14 = 1 then 1 else 0) := by
      unfold cycleOneCount
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      omega
    rw [hv0_eq3] at h1
    simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add] at h1
    omega
  have heq := (cycle_exact_equation (by decide) hrot.2.2.1).2
  rw [hSm] at heq
  have hdiv0 : cycleWeightAux 15 (cycleVal m₀) 0 1 % 2428309 = 0 := by
    rw [← heq, show 2 ^ 24 - 3 ^ 15 = 2428309 by norm_num, Nat.mul_mod_left]
  have hpeel : cycleWeightAux 15 (cycleVal m₀) 0 1 =
      cycleWeightAux 14 (fun j => cycleVal m₀ (j + 1)) 1 8 := by
    simp only [cycleWeightAux, hv0_eq3]; norm_num
  rw [hpeel] at hdiv0
  rcases hbin_tail 13 (by decide) with hv14_1 | hv14_2
  · have hones6 : (∑ j ∈ Finset.range 13, if cycleVal m₀ (j + 1) = 1 then 1 else 0) = 6 := by
      rw [hv14_1] at hones_split; simp only [↓reduceIte] at hones_split; omega
    exact checkBinMod_sound 2428309 13 6 7 (by decide) 1 8 (fun j => cycleVal m₀ (j + 1))
      hcert_K15_E1_end1 (fun j hj => hbin_tail j (by omega)) hones6 hdiv0
  · have hones7 : (∑ j ∈ Finset.range 13, if cycleVal m₀ (j + 1) = 1 then 1 else 0) = 7 := by
      rw [hv14_2] at hones_split; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero] at hones_split; omega
    exact checkBinMod_sound 2428309 13 7 6 (by decide) 1 8 (fun j => cycleVal m₀ (j + 1))
      hcert_K15_E1_end2 (fun j hj => hbin_tail j (by omega)) hones7 hdiv0

/-- Elimination of ALL `(K, S, E) = (17, 27, 0)` cycles (`c_1 = 7`, `2,002 + 3,003` binary leaves)! -/
theorem no_cycle_K17_S27_E0 {n₀ : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hcyc : syracuseIter 17 n₀ = n₀) (hS : cycleSumVal n₀ 17 = 27)
    (hc1 : cycleOneCount n₀ 17 = 7) : False := by
  rcases exists_rotation_one_after_ge_two hn hodd (by decide) hcyc (by omega) (by omega) with
    ⟨r, _, hv0, hv16⟩
  set m₀ := syracuseIter r n₀
  change cycleVal m₀ 0 = 1 at hv0
  change 2 ≤ cycleVal m₀ 16 at hv16
  have hrot := cycle_rotate_invariants hn hodd (by decide) hcyc r
  have hm_odd : Odd m₀ := hrot.2.1
  have hSm : cycleSumVal m₀ 17 = 27 := by rw [hrot.2.2.2.2.1, hS]
  have hc1m : cycleOneCount m₀ 17 = 7 := by rw [hrot.2.2.2.2.2.1, hc1]
  have hcons := (cycle_deficit_conservation (K := 17) hm_odd).1
  have hE0 : cycleHighExcess m₀ 17 = 0 := by omega
  have hbin : ∀ j < 17, cycleVal m₀ j = 1 ∨ cycleVal m₀ j = 2 := by
    intro j hj
    have hv1 := cycleVal_pos hm_odd j
    have hle : cycleVal m₀ j - 2 ≤ cycleHighExcess m₀ 17 :=
      Finset.single_le_sum (f := fun i => cycleVal m₀ i - 2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hj)
    omega
  have hv16_eq2 : cycleVal m₀ 16 = 2 := by
    rcases hbin 16 (by decide) with h | h <;> omega
  have hones_split :
      (if cycleVal m₀ 1 = 1 then 1 else 0) +
        (∑ j ∈ Finset.range 14, if cycleVal m₀ (j + 2) = 1 then 1 else 0) = 6 := by
    have h1 : cycleOneCount m₀ 17 =
        (if cycleVal m₀ 0 = 1 then 1 else 0) +
        ((if cycleVal m₀ 1 = 1 then 1 else 0) +
          ∑ j ∈ Finset.range 14, if cycleVal m₀ (j + 2) = 1 then 1 else 0) +
        (if cycleVal m₀ 16 = 1 then 1 else 0) := by
      unfold cycleOneCount
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_add, show ∀ k : ℕ, k + 1 + 1 = k + 2 from fun _ => rfl]
      omega
    rw [hv0, hv16_eq2] at h1
    simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide] at h1
    omega
  have heq := (cycle_exact_equation (by decide) hrot.2.2.1).2
  rw [hSm] at heq
  have hdiv0 : cycleWeightAux 17 (cycleVal m₀) 0 1 % 5077565 = 0 := by
    rw [← heq, show 2 ^ 27 - 3 ^ 17 = 5077565 by norm_num, Nat.mul_mod_left]
  rcases hbin 1 (by decide) with hv1_1 | hv1_2
  · have hones5 : (∑ j ∈ Finset.range 14, if cycleVal m₀ (j + 2) = 1 then 1 else 0) = 5 := by
      rw [hv1_1] at hones_split; simp only [↓reduceIte] at hones_split; omega
    have hpeel : cycleWeightAux 17 (cycleVal m₀) 0 1 =
        cycleWeightAux 15 (fun j => cycleVal m₀ (j + 2)) 5 4 := by
      simp only [cycleWeightAux, hv0, hv1_1]; norm_num
    rw [hpeel] at hdiv0
    exact checkBinMod_sound 5077565 14 5 9 (by decide) 5 4 (fun j => cycleVal m₀ (j + 2))
      hcert_K17_E0_v1 (fun j hj => hbin (j + 2) (by omega)) hones5 hdiv0
  · have hones6 : (∑ j ∈ Finset.range 14, if cycleVal m₀ (j + 2) = 1 then 1 else 0) = 6 := by
      rw [hv1_2] at hones_split
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add] at hones_split; omega
    have hpeel : cycleWeightAux 17 (cycleVal m₀) 0 1 =
        cycleWeightAux 15 (fun j => cycleVal m₀ (j + 2)) 5 8 := by
      simp only [cycleWeightAux, hv0, hv1_2]; norm_num
    rw [hpeel] at hdiv0
    exact checkBinMod_sound 5077565 14 6 8 (by decide) 5 8 (fun j => cycleVal m₀ (j + 2))
      hcert_K17_E0_v2 (fun j hj => hbin (j + 2) (by omega)) hones6 hdiv0

/-- **Theorem 2.1 (`nontrivial_cycle_one_valuation_count_ge_eight`) — Upgraded `[IW2]`++ Dual
`1`-Valuation Count Law (`c_1 ≥ 8`, ALL `K ≥ 1`, ALL Shapes, ZERO Baker/Sieves/PNT!)**:
for EVERY `K ≥ 1` and EVERY nontrivial odd `3x + 1` `K`-cycle (`1 < n₀`):
1. **`8 ≤ #{j < K : twoVal (3 * syracuseIter j n₀ + 1) = 1}`**, AND
2. **`54 ^ K < 41 ^ K * 2 ^ (cycleOneCount n₀ K)`** (`> 39.73%` of all odd steps have `v_j = 1`)! -/
theorem nontrivial_cycle_one_valuation_count_ge_eight {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀) :
    8 ≤ cycleOneCount n₀ K ∧
    54 ^ K < 41 ^ K * 2 ^ cycleOneCount n₀ K := by
  have hdef := nontrivial_cycle_four_pow_deficit_ge_six hn hodd hK hcyc
  have hrat := nontrivial_cycle_54_41_ratio_law hn hodd hK hcyc
  have heq := (cycle_exact_equation hK hcyc).1
  refine ⟨?_, hrat.2.2.2⟩
  by_contra hlt
  set S := cycleSumVal n₀ K
  set G := 2 * K - S
  have hG6 : 6 ≤ G := hdef.1
  have hK15 : 15 ≤ K := hdef.2.2.1
  have hcons := (cycle_deficit_conservation (K := K) hodd).2.2.2 (le_of_lt hrat.2.1)
  have hc1_le7 : cycleOneCount n₀ K ≤ 7 := by omega
  have hG_le7 : G ≤ 7 := by omega
  -- `54^K < 41^K * 2^G ≤ 41^K * 128 ⇒ K ≤ 17`!
  have hK17 : K ≤ 17 := by
    by_contra hK18
    have h18 : 41 ^ 18 * 2 ^ 7 ≤ 54 ^ 18 := by norm_num
    have hbd := ratio_54_41_mono h18 (by omega : 18 ≤ K)
    have hpowG : 2 ^ G ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hG_le7
    have h1 : 41 ^ K * 2 ^ G ≤ 41 ^ K * 2 ^ 7 := Nat.mul_le_mul_left _ hpowG
    omega
  have hG67 : G = 6 ∨ G = 7 := by omega
  rcases hG67 with hG6_eq | hG7_eq
  · -- `G = 6`: `54^K < 41^K * 64 ⇒ K ≤ 15`, so `K = 15, S = 24`, and `c_1 ∈ {6, 7}`!
    have hK15_eq : K = 15 := by
      have h16 : 41 ^ 16 * 2 ^ 6 ≤ 54 ^ 16 := by norm_num
      by_contra hne
      have hbd := ratio_54_41_mono h16 (by omega : 16 ≤ K)
      rw [hG6_eq] at hrat
      omega
    subst hK15_eq
    have hS24 : cycleSumVal n₀ 15 = 24 := by omega
    have hc1_67 : cycleOneCount n₀ 15 = 6 ∨ cycleOneCount n₀ 15 = 7 := by omega
    rcases hc1_67 with hc6 | hc7
    · exact no_cycle_K15_S24_E0 hn hodd hcyc hS24 hc6
    · exact no_cycle_K15_S24_E1 hn hodd hcyc hS24 hc7
  · -- `G = 7`: `K ∈ {15, 16, 17}` with `S = 2K - 7` and `3^K < 2^S` forces `K = 17, S = 27, c_1 = 7`!
    have hS_eq : S = 2 * K - 7 := by omega
    have h3_lt : 3 ^ K < 2 ^ (2 * K - 7) := by rwa [← hS_eq]
    have hK17_eq : K = 17 := by
      have hK_cases : K = 15 ∨ K = 16 ∨ K = 17 := by omega
      rcases hK_cases with h | h | h
      · rw [h] at h3_lt; norm_num at h3_lt
      · rw [h] at h3_lt; norm_num at h3_lt
      · exact h
    subst hK17_eq
    exact no_cycle_K17_S27_E0 hn hodd hcyc (by omega) (by omega)

/-- **Theorem 2.2 (`nontrivial_cycle_binary_vals_K_ge_20`) — Pure `{1, 2}`-Valuation Cycle Corollary**:
for EVERY nontrivial odd `3x + 1` `K`-cycle whose valuations lie strictly in `{1, 2}` (`∀ j < K, v_j ≤ 2`):
**`20 ≤ K`**, **`32 ≤ S`**, and **`4,294,967,296 ≤ 2 ^ S`** (ZERO Baker, ZERO valley sieves!)! -/
theorem nontrivial_cycle_binary_vals_K_ge_20 {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀)
    (hbin : ∀ j < K, cycleVal n₀ j ≤ 2) :
    20 ≤ K ∧ 32 ≤ cycleSumVal n₀ K ∧ 4294967296 ≤ 2 ^ cycleSumVal n₀ K := by
  have hc8 := (nontrivial_cycle_one_valuation_count_ge_eight hn hodd hK hcyc).1
  have hrat := nontrivial_cycle_54_41_ratio_law hn hodd hK hcyc
  have heq := (cycle_exact_equation hK hcyc).1
  have hE0 : cycleHighExcess n₀ K = 0 := by
    unfold cycleHighExcess
    refine Finset.sum_eq_zero fun j hj => ?_
    have := hbin j (Finset.mem_range.mp hj); omega
  have hcons := (cycle_deficit_conservation (K := K) hodd).2.2.2 (le_of_lt hrat.2.1)
  have hG8 : 8 ≤ 2 * K - cycleSumVal n₀ K := by omega
  have hK20 : 20 ≤ K := by
    by_contra hlt
    have hpow : 256 * 3 ^ K < 4 ^ K := by
      have h1 : 2 ^ (2 * K) = 4 ^ K := by rw [pow_mul]; norm_num
      have h2 : 2 ^ cycleSumVal n₀ K * 2 ^ (2 * K - cycleSumVal n₀ K) = 2 ^ (2 * K) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hrat.2.1)]
      have h3 : 256 ≤ 2 ^ (2 * K - cycleSumVal n₀ K) := by
        calc 256 = 2 ^ 8 := by norm_num
          _ ≤ 2 ^ (2 * K - cycleSumVal n₀ K) := Nat.pow_le_pow_right (by decide) hG8
      calc 256 * 3 ^ K < 256 * 2 ^ cycleSumVal n₀ K := Nat.mul_lt_mul_of_pos_left heq (by decide)
        _ ≤ 2 ^ (2 * K - cycleSumVal n₀ K) * 2 ^ cycleSumVal n₀ K := Nat.mul_le_mul_right _ h3
        _ = 4 ^ K := by rw [mul_comm, h2, h1]
    interval_cases K <;> norm_num at hpow
  have hS32 : 32 ≤ cycleSumVal n₀ K := by
    by_contra hlt
    have h1 : 3 ^ 20 ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK20
    have h2 : 2 ^ cycleSumVal n₀ K ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ 31 < 3 ^ 20 := by norm_num
    omega
  have h2S : 4294967296 ≤ 2 ^ cycleSumVal n₀ K := by
    calc 4294967296 = 2 ^ 32 := by norm_num
      _ ≤ 2 ^ cycleSumVal n₀ K := Nat.pow_le_pow_right (by decide) hS32
  exact ⟨hK20, hS32, h2S⟩

end DualOneCountEight

/-!
## §3. Mandatory Double Brutal Falsification (`3x - 1` & Positive `ℤ_{(2)}` Rational Cycles)
-/

section DoubleFalsification

/-- Accelerated `3x - 1` Syracuse step and its 2-adic valuation (for explicit contrast). -/
def syrMinusStep (n : ℕ) : ℕ :=
  stripTwos (3 * n - 1)

def syrMinusVal (n : ℕ) : ℕ :=
  twoVal (3 * n - 1)

/-- **Theorem 3.1 (`three_x_minus_one_deficit_and_one_count_contrast`) — Sharp `3x - 1` Contrast**:
BOTH nontrivial `3x - 1` cycles violate ALL THREE Wave 4 obstructions:
1. `{5, 7}`: `K = 2`, `S = 3`, `G = 2K - S = 1 < 6`, `c_1 = 1 < 8`, pure `{1, 2}` (`K = 2 < 20`)!
2. `{17, 25, 37, 55, 41, 61, 91}`: `K = 7`, `S = 11`, `G = 2K - S = 3 < 6`, `c_1 = 5 < 8`! -/
theorem three_x_minus_one_deficit_and_one_count_contrast :
    -- Cycle 1: `{5, 7}` (`v = [1, 2]`)
    (syrMinusStep 5 = 7 ∧ syrMinusStep 7 = 5 ∧
      syrMinusVal 5 = 1 ∧ syrMinusVal 7 = 2 ∧
      2 * 2 - (syrMinusVal 5 + syrMinusVal 7) = 1 ∧
      (1 : ℕ) < 6 ∧ (1 : ℕ) < 8) ∧
    -- Cycle 2: `{17, 25, 37, 55, 41, 61, 91}` (`v = [1, 1, 1, 2, 1, 1, 4]`)
    (syrMinusStep 17 = 25 ∧ syrMinusStep 25 = 37 ∧ syrMinusStep 37 = 55 ∧
      syrMinusStep 55 = 41 ∧ syrMinusStep 41 = 61 ∧ syrMinusStep 61 = 91 ∧
      syrMinusStep 91 = 17 ∧
      syrMinusVal 17 = 1 ∧ syrMinusVal 25 = 1 ∧ syrMinusVal 37 = 1 ∧
      syrMinusVal 55 = 2 ∧ syrMinusVal 41 = 1 ∧ syrMinusVal 61 = 1 ∧
      syrMinusVal 91 = 4 ∧
      2 * 7 - (syrMinusVal 17 + syrMinusVal 25 + syrMinusVal 37 + syrMinusVal 55 +
        syrMinusVal 41 + syrMinusVal 61 + syrMinusVal 91) = 3) := by
  decide

/-- Tail-recursive weight `W(v)` of a valuation list `v : List ℕ`. -/
def cycleWeightListAux : List ℕ → ℕ → ℕ → ℕ
  | [], w, _ => w
  | v₀ :: vs, w, p2 => cycleWeightListAux vs (3 * w + p2) (p2 * 2 ^ v₀)

def cycleWeightList (v : List ℕ) : ℕ :=
  cycleWeightListAux v 0 1

/-- Exact step-by-step positive `ℤ_{(2)}` rational `3x + 1` cycle closure checker:
verifies that starting from `p / q` (`q` odd, `p > 0`), each step satisfies
`2^{v_j} ∣ (3 * p_j + q)` with odd quotient `p_{j+1} := (3 * p_j + q) / 2^{v_j}` and returns to `p_0 = p`! -/
def checkZ2CycleSteps : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], p0, pCur, _ => decide (pCur = p0)
  | v₀ :: vs, p0, pCur, q =>
    let y := 3 * pCur + q
    let d := 2 ^ v₀
    decide (y % d = 0) && decide ((y / d) % 2 = 1) && checkZ2CycleSteps vs p0 (y / d) q

/-- Exact positive `ℤ_{(2)}` rational `3x + 1` cycle certificate predicate. -/
def IsZ2RationalCycle (v : List ℕ) (p q : ℕ) : Prop :=
  0 < p ∧ q % 2 = 1 ∧ 3 ^ v.length < 2 ^ v.sum ∧
  p * (2 ^ v.sum - 3 ^ v.length) = q * cycleWeightList v ∧
  checkZ2CycleSteps v p p q = true

/-- **Theorem 3.2 (`z2_rational_cycle_witnesses_all_c1_le_seven`) — Complete `ℤ_{(2)}` Rational-Cycle
Double Falsification Across EVERY Excluded `c_1 ∈ {1..7}` and `G ∈ {0, 1, 2, 4, 6, 7}`**:
exhibits 10 explicit positive `ℤ_{(2)}` rational `3x + 1` cycles (exact fraction closure AND exact
denominator equation `p * (2^S - 3^K) = q * W(v)`) proving that EVERY single eliminated regime in
Theorems 1.1, 2.1, and 2.2 genuinely requires `ℤ`-integrality (`D ∣ W`)! -/
theorem z2_rational_cycle_witnesses_all_c1_le_seven :
    -- `c_1 = 1, G = 0`: `5 / 7` (`K = 2, S = 4`)
    IsZ2RationalCycle [1, 3] 5 7 ∧
    -- `c_1 = 1, G = 1`: `23 / 5` (`K = 3, S = 5`, pure `{1, 2}`!)
    IsZ2RationalCycle [1, 2, 2] 23 5 ∧
    -- `c_1 = 2, G = 2`: `283 / 13` (`K = 5, S = 8`, pure `{1, 2}`!)
    IsZ2RationalCycle [1, 1, 2, 2, 2] 283 13 ∧
    -- `c_1 = 3, G = 2`: `227 / 13` (`K = 5, S = 8`)
    IsZ2RationalCycle [1, 1, 1, 2, 3] 227 13 ∧
    -- `c_1 = 4, G = 2`: `211 / 13` (`K = 5, S = 8`)
    IsZ2RationalCycle [1, 1, 1, 1, 4] 211 13 ∧
    -- `c_1 = 5, G = 4`: `76265 / 6487` (`K = 10, S = 16`)
    IsZ2RationalCycle [1, 1, 1, 1, 1, 2, 2, 2, 2, 3] 76265 6487 ∧
    -- `c_1 = 6, G = 4`: `5005 / 499` (`K = 10, S = 16`)
    IsZ2RationalCycle [1, 1, 1, 1, 1, 1, 2, 2, 2, 4] 5005 499 ∧
    -- `c_1 = 6, G = 6`: `28606699 / 2428309` (`K = 15, S = 24`, pure `{1, 2}`!)
    IsZ2RationalCycle [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2] 28606699 2428309 ∧
    -- `c_1 = 7, G = 6`: `55344961 / 2428309` (`K = 15, S = 24`, `E = 1`!)
    IsZ2RationalCycle [3, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2] 55344961 2428309 ∧
    -- `c_1 = 7, G = 7`: `3496357 / 71515` (`K = 17, S = 27`, pure `{1, 2}`!)
    IsZ2RationalCycle [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] 3496357 71515 := by
  unfold IsZ2RationalCycle
  decide

end DoubleFalsification

/-!
## §4. Master Capstone
-/

/-- **Master Capstone (`four_pow_deficit_dual_one_count_eight_and_zero_sieve_fifteen_master`)**:
bundles all Phase 25 Pillar 2 Wave 4 zero-Baker, zero-valley-sieve, zero-PNT, all-`K` theorems
and their complete `3x - 1` and `ℤ_{(2)}` double falsification witnesses. -/
theorem four_pow_deficit_dual_one_count_eight_and_zero_sieve_fifteen_master :
    -- 1. `[IX2]` Exact `4^K`-Deficit Law `2K - S ≥ 6` & Zero-Sieve `K ≥ 15, S ≥ 24, S - K ≥ 9`
    (∀ n₀ K, 1 < n₀ → Odd n₀ → 1 ≤ K → syracuseIter K n₀ = n₀ →
      6 ≤ 2 * K - cycleSumVal n₀ K ∧
      6 + cycleHighExcess n₀ K ≤ cycleOneCount n₀ K ∧
      15 ≤ K ∧ 24 ≤ cycleSumVal n₀ K ∧ 9 ≤ cycleSumVal n₀ K - K ∧
      K + (2 * K - cycleSumVal n₀ K) ≤ 2 * cycleLeTwoCount n₀ K ∧
      54 ^ K * 2 ^ K < 41 ^ K * 4 ^ cycleLeTwoCount n₀ K) ∧
    -- 2. `[IW2]`++ Upgraded Dual `1`-Valuation Count `c_1 ≥ 8` (`> 39.73%` of all odd steps)
    (∀ n₀ K, 1 < n₀ → Odd n₀ → 1 ≤ K → syracuseIter K n₀ = n₀ →
      8 ≤ cycleOneCount n₀ K ∧ 54 ^ K < 41 ^ K * 2 ^ cycleOneCount n₀ K) ∧
    -- 3. Pure `{1, 2}`-Valuation Cycle `K ≥ 20, S ≥ 32`
    (∀ n₀ K, 1 < n₀ → Odd n₀ → 1 ≤ K → syracuseIter K n₀ = n₀ →
      (∀ j < K, cycleVal n₀ j ≤ 2) → 20 ≤ K ∧ 32 ≤ cycleSumVal n₀ K) ∧
    -- 4. Double Falsification Witnesses (`3x - 1` + ALL 10 positive `ℤ_{(2)}` rational cycles)
    (syrMinusStep 5 = 7 ∧ syrMinusStep 17 = 25 ∧
      IsZ2RationalCycle [1, 3] 5 7 ∧
      IsZ2RationalCycle [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] 3496357 71515) := by
  refine ⟨fun _ _ hn hodd hK hcyc => ?_,
    fun _ _ hn hodd hK hcyc => nontrivial_cycle_one_valuation_count_ge_eight hn hodd hK hcyc,
    fun _ _ hn hodd hK hcyc hbin => ?_,
    ?_,⟩
  · have h := nontrivial_cycle_four_pow_deficit_ge_six hn hodd hK hcyc
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  · have h := nontrivial_cycle_binary_vals_K_ge_20 hn hodd hK hcyc hbin
    exact ⟨h.1, h.2.1⟩
  · have h1 := three_x_minus_one_deficit_and_one_count_contrast
    have h2 := z2_rational_cycle_witnesses_all_c1_le_seven
    exact ⟨h1.1.1, h1.2.1, h2.1, h2.2.2.2.2.2.2.2.2.2⟩

end FourPowDeficitDualOneCountEightAndZeroSieveFifteenAllKZeroPNT

end
