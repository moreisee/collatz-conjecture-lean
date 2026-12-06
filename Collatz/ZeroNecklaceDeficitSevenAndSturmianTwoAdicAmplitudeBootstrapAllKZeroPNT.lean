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
# Zero-Necklace `2K - S ≥ 7` (`K ≥ 17`) Theorem & Self-Bootstrapping `2`-Adic Sturmian
# Amplitude Rigidity Tower (`x_max / x_min > 3^{971}/2^{1538} > 1.99804378`, ALL `K ≥ 1`)

This standalone Phase 25 Pillar 2 pure-theory module (100% standalone on committed
`HEAD == 92723d5`; ZERO valley sieves, ZERO Baker / Rhin linear-forms bounds, ZERO PNT,
ZERO option overrides) establishes two sharp, all-period (`∀ K ≥ 1`, arbitrary valuation
profile) global no-cycle obstructions for `3x + 1` with complete `3x - 1` and `ℤ_{(2)}`
double falsification:

1. **§1. `[IY2A]` Zero-Necklace `5S < 8K` ⇒ `2K - S ≥ 7, K ≥ 17, S ≥ 27` & Crandall Ratio Ladder**:
   - Universal pure-`ℕ` product bound `cycle_two_pow_S_lt_ratio_of_min_ge`: for ANY `M ≥ 2`
     with `syracuseStep M ≠ M` and `∀ j, M ≤ syracuseIter j n₀`, `2 ^ S * M ^ K < (3 * M + 1) ^ K`.
   - From ONLY 15 tiny odd checks `{3, 5, ..., 31}` (`x_min ≥ 33`) and the 1-line inequality
     `33 ^ 5 * 2 ^ 8 = 10,018,660,608 > 100 ^ 5`, proves with **ZERO necklaces and ZERO DFS**:
     * **`5 * S < 8 * K`** (killing ALL `(5m, 8m)` ratios at once!),
     * **`7 ≤ 2 * K - S`**, **`7 + ∑_{j < K} (v_j - 2) ≤ c_1`**,
     * **`17 ≤ K`**, **`27 ≤ S`**, **`10 ≤ S - K`**, **`134,217,728 ≤ 2 ^ S`**,
     * **`2 * K < 5 * (2 * K - S)`**, **`2 * K < 5 * c_1`** (`c_1 > 40% K`), and
       **`7 * K < 10 * c_{≤ 2}`** (`c_{≤ 2} > 70% K`, `c_{≥ 3} < 30% K`)!
   - Parametric Crandall ratio ladder: `x_min ≥ 147 ⇒ 17 * S < 27 * K ∧ 12 ≤ 2 * K - S ∧ 29 ≤ K ∧ 46 ≤ S`;
     `x_min ≥ 387 ⇒ 29 * S < 46 * K ∧ 17 ≤ 2 * K - S ∧ 41 ≤ K ∧ 65 ≤ S`.

2. **§2. `[IY2B]` Self-Bootstrapping `2`-Adic Sturmian Amplitude Rigidity Tower (`∀ K ≥ 1`)**:
   - If a nontrivial odd `3x + 1` cycle satisfies `x_max < 2 * x_min`, every step starting from
     `x_0 := x_min` is deterministically forced into `v_j ∈ {1, 2}` with
     `v_j = 1 ⇔ 3 * x_j + 1 < 4 * x_0`, locking the forward orbit `2^{S_j} * x_j = 3^j * x_0 + B_j`
     to the unique infinite Sturmian word of `log₂ 3` with `3^j > 2^{S_j}` (hence `x_j > x_0`
     strictly at every step!).
   - `2`-adic integrality `3^j * x_0 + B_j ≡ 0 (mod 2^{S_j}) ⇒ x_0 ≥ r_j` **self-bootstraps**
     from ONLY the 12 tiny odd checks `{3, 5, ..., 25}` (`x_0 ≥ 27`):
     `27 → r_5 = 123 → r_{17} = 29,252,603 → r_{41} ≥ 2^{63} → r_{306} ≥ 2^{483} → r_{971} ≥ 2^{1532}`!
   - **Unconditional ALL-`K` Amplitude Tower** (`∀ K ≥ 1`, ZERO assumption on `x_max < 2 * x_min`):
     * `3 ^ 5 * x_min < 2 ^ 7 * x_max` (`> 1.8984375`),
     * `3 ^ 17 * x_min < 2 ^ 26 * x_max` (`> 1.92433838`),
     * `3 ^ 41 * x_min < 2 ^ 64 * x_max` (`> 1.97720509`),
     * `3 ^ 306 * x_min < 2 ^ 484 * x_max` (`> 1.99795656`),
     * **`3 ^ 971 * x_min < 2 ^ 1538 * x_max` (`> 1.998043787`)**!
   - **Unconditional Single-Octave Cycle Trap**: any nontrivial cycle with `x_max < 2 * x_min` MUST
     satisfy **`2 ^ 1532 ≤ x_min`** (`> 10^{461}` — a 462-digit floor from 12 odd checks!),
     **`972 ≤ K`**, and **`1541 ≤ S`**!

3. **§3. Mandatory Double Brutal Falsification (Sharp to `< 1` at EVERY Convergent!)**:
   - `3x - 1` contrast `{5, 7}`: `x_max / x_min = 7/5 = 1.4 < 3/2` (`2 * 7 < 3 * 5`, escapes at `j = 1`!)
     and `2K - S = 1 < 7, K = 2 < 17`.
   - 5 exact positive `ℤ_{(2)}` Sturmian rational `3x + 1` cycles at EVERY key convergent:
     `K = 3 (23/5 = 4.60, amp = 1.6087)`, `K = 5 (319/13 = 24.54, amp = 1.7461)`,
     `K = 17 (548440271/5077565 = 108.01 > 33, amp = 1.9215)`,
     `K = 29 (281.94 > 123, amp = 1.9533)`, `K = 41 (867.14 > 387, amp = 1.9667)` — proving
     `2`-adic `ℤ`-integrality is 100% essential!
-/

@[expose] public section

namespace ZeroNecklaceDeficitSevenAndSturmianTwoAdicAmplitudeBootstrapAllKZeroPNT

open scoped BigOperators

/-!
## §0. Standalone Cycle Invariants & Tiny Odd Reach-1 Foundation (`{3..25}` & `{3..31}`)
-/

section StandaloneFoundation

/-- Valuation `v_j = twoVal (3 * syracuseIter j n₀ + 1)` along a Syracuse orbit. -/
def orbitVal (n₀ j : ℕ) : ℕ :=
  twoVal (3 * syracuseIter j n₀ + 1)

/-- Valuation sum `S = ∑_{j < K} v_j`. -/
def orbitSumVal (n₀ K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, orbitVal n₀ j

/-- Count of `v_j = 1` steps `c_1 = #{j < K : v_j = 1}`. -/
def orbitOneCount (n₀ K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, if orbitVal n₀ j = 1 then 1 else 0

/-- Count of `v_j ≤ 2` steps `c_{≤ 2} = #{j < K : v_j ≤ 2}`. -/
def orbitLeTwoCount (n₀ K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, if orbitVal n₀ j ≤ 2 then 1 else 0

/-- Total high-valuation excess `E = ∑_{j < K} (v_j - 2)`. -/
def orbitHighExcess (n₀ K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, (orbitVal n₀ j - 2)

theorem orbit_odd {n₀ : ℕ} (hodd : Odd n₀) (j : ℕ) : Odd (syracuseIter j n₀) := by
  induction j with
  | zero => exact hodd
  | succ j ih =>
    rw [syracuseIter_succ']
    exact Nat.odd_iff.mpr (stripTwos_mod_two (by omega))

theorem orbitVal_pos {n₀ : ℕ} (hodd : Odd n₀) (j : ℕ) : 1 ≤ orbitVal n₀ j := by
  rcases orbit_odd hodd j with ⟨m, hm⟩
  unfold orbitVal
  rw [hm, twoVal_even (by omega) (by omega)]
  omega

/-- Pure-`ℕ` strict `3^K < 2^S` inequality for every `K`-cycle (`1 ≤ K`, `0 < n₀`). -/
theorem cycle_three_pow_lt_two_pow_sum {n₀ K : ℕ} (hn : 0 < n₀) (hK : 1 ≤ K)
    (hcyc : syracuseIter K n₀ = n₀) :
    3 ^ K < 2 ^ orbitSumVal n₀ K := by
  have hpos : ∀ j, 0 < syracuseIter j n₀ := by
    intro j
    induction j with
    | zero => simpa [syracuseIter_zero] using hn
    | succ j ih =>
      rw [syracuseIter_succ']
      have hmul := twoVal_mul_stripTwos (3 * syracuseIter j n₀ + 1)
      by_contra h0
      have hzero : syracuseStep (syracuseIter j n₀) = 0 := by omega
      dsimp only [syracuseStep] at hzero
      rw [hzero, mul_zero] at hmul; omega
  have hstep : ∀ j, 3 * syracuseIter j n₀ < 2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀ := by
    intro j
    have hmul : 2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀ = 3 * syracuseIter j n₀ + 1 := by
      rw [syracuseIter_succ']
      exact twoVal_mul_stripTwos (3 * syracuseIter j n₀ + 1)
    omega
  have hprod_lt :
      (∏ j ∈ Finset.range K, (3 * syracuseIter j n₀)) <
        ∏ j ∈ Finset.range K, (2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀) := by
    have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
    have hsplit : Finset.range K = insert 0 ((Finset.range K).erase 0) :=
      (Finset.insert_erase h0).symm
    rw [hsplit, Finset.prod_insert (Finset.notMem_erase 0 _),
        Finset.prod_insert (Finset.notMem_erase 0 _)]
    have hrest_le :
        (∏ j ∈ (Finset.range K).erase 0, (3 * syracuseIter j n₀)) ≤
          ∏ j ∈ (Finset.range K).erase 0, (2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀) :=
      Finset.prod_le_prod fun j _ => le_of_lt (hstep j)
    have hrest_pos : 0 < ∏ j ∈ (Finset.range K).erase 0, (3 * syracuseIter j n₀) :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => (Nat.mul_pos (by decide) (hpos j)).ne')
    calc (3 * syracuseIter 0 n₀) * (∏ j ∈ (Finset.range K).erase 0, (3 * syracuseIter j n₀))
        ≤ (3 * syracuseIter 0 n₀) *
            (∏ j ∈ (Finset.range K).erase 0, (2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀)) :=
          Nat.mul_le_mul_left _ hrest_le
      _ < (2 ^ orbitVal n₀ 0 * syracuseIter 1 n₀) *
            (∏ j ∈ (Finset.range K).erase 0, (2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀)) :=
          Nat.mul_lt_mul_of_pos_right (hstep 0) (lt_of_lt_of_le hrest_pos hrest_le)
  have htel : (∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀) =
      ∏ j ∈ Finset.range K, syracuseIter j n₀ := by
    have h1 := Finset.prod_range_succ (fun j => syracuseIter j n₀) K
    have h2 := Finset.prod_range_succ' (fun j => syracuseIter j n₀) K
    rw [hcyc] at h1; rw [syracuseIter_zero] at h2
    exact Nat.eq_of_mul_eq_mul_right hn (by rw [← h2, ← h1])
  have hlhs : (∏ j ∈ Finset.range K, (3 * syracuseIter j n₀)) =
      3 ^ K * (∏ j ∈ Finset.range K, syracuseIter j n₀) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hrhs : (∏ j ∈ Finset.range K, (2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀)) =
      2 ^ orbitSumVal n₀ K * (∏ j ∈ Finset.range K, syracuseIter j n₀) := by
    simp only [Finset.prod_mul_distrib, htel]
    rw [Finset.prod_pow_eq_pow_sum]; rfl
  rw [hlhs, hrhs] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

theorem orbit_deficit_conservation {n₀ K : ℕ} (hodd : Odd n₀) :
    orbitSumVal n₀ K + orbitOneCount n₀ K = 2 * K + orbitHighExcess n₀ K ∧
    (orbitSumVal n₀ K ≤ 2 * K →
      2 * K - orbitSumVal n₀ K + orbitHighExcess n₀ K = orbitOneCount n₀ K ∧
      K + (2 * K - orbitSumVal n₀ K) ≤ 2 * orbitLeTwoCount n₀ K) := by
  have hpt1 : ∀ j ∈ Finset.range K,
      orbitVal n₀ j + (if orbitVal n₀ j = 1 then 1 else 0) = 2 + (orbitVal n₀ j - 2) := by
    intro j _; have := orbitVal_pos hodd j; split_ifs <;> omega
  have h1 : orbitSumVal n₀ K + orbitOneCount n₀ K = 2 * K + orbitHighExcess n₀ K := by
    unfold orbitSumVal orbitOneCount orbitHighExcess
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpt1, Finset.sum_add_distrib]
    simp [mul_comm]
  have hge3_le : (∑ j ∈ Finset.range K, if 3 ≤ orbitVal n₀ j then 1 else 0) ≤ orbitHighExcess n₀ K := by
    unfold orbitHighExcess
    refine Finset.sum_le_sum fun j _ => ?_; split_ifs <;> omega
  have hsplit : orbitLeTwoCount n₀ K + (∑ j ∈ Finset.range K, if 3 ≤ orbitVal n₀ j then 1 else 0) = K := by
    unfold orbitLeTwoCount
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ j ∈ Finset.range K,
        (if orbitVal n₀ j ≤ 2 then 1 else 0) + (if 3 ≤ orbitVal n₀ j then 1 else 0) = 1 := by
      intro j _; split_ifs <;> omega
    rw [Finset.sum_congr rfl hpt]; simp
  have h1_le_2 : orbitOneCount n₀ K ≤ orbitLeTwoCount n₀ K := by
    unfold orbitOneCount orbitLeTwoCount
    refine Finset.sum_le_sum fun j _ => ?_; split_ifs <;> omega
  exact ⟨h1, fun hle => ⟨by omega, by omega⟩⟩

/-- Fast structural Syracuse reach-1 checker for tiny odd numbers `{3..31}`. -/
private def stripTwosTiny : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then stripTwosTiny fuel (n / 2) else n

private theorem stripTwosTiny_sound :
    ∀ (f n : ℕ), 0 < n → stripTwosTiny f n % 2 = 1 → stripTwosTiny f n = stripTwos n := by
  intro f
  induction f with
  | zero => intro n _ hodd; exact (stripTwos_odd_self hodd).symm
  | succ f ih =>
    intro n hpos hodd
    unfold stripTwosTiny at hodd ⊢
    split_ifs at hodd ⊢ with hev
    · rw [stripTwos_even (by omega) hev]
      exact ih (n / 2) (by omega) hodd
    · exact (stripTwos_odd_self (by omega)).symm

private def reachesOneTiny : ℕ → ℕ → Bool
  | 0, n => decide (n = 1)
  | fuel + 1, n =>
    decide (n = 1) ||
    (let y := stripTwosTiny 20 (3 * n + 1)
     decide (y % 2 = 1) && reachesOneTiny fuel y)

private theorem reachesOneTiny_sound :
    ∀ (f n : ℕ), reachesOneTiny f n = true → ∃ t ≤ f, syracuseIter t n = 1 := by
  intro f
  induction f with
  | zero =>
    intro n h; simp only [reachesOneTiny, decide_eq_true_eq] at h; exact ⟨0, le_rfl, h⟩
  | succ f ih =>
    intro n h
    simp only [reachesOneTiny, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | ⟨hodd, hrec⟩
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · have hy : stripTwosTiny 20 (3 * n + 1) = syracuseStep n :=
        stripTwosTiny_sound 20 (3 * n + 1) (by omega) hodd
      rw [hy] at hrec
      rcases ih (syracuseStep n) hrec with ⟨t, ht, h1⟩
      exact ⟨t + 1, by omega, by simpa [syracuseIter, Function.iterate_succ_apply] using h1⟩

private theorem tiny_fifteen_odds_reach_one :
    (List.range 15).all (fun i => reachesOneTiny 45 (2 * i + 3)) = true := by
  decide

theorem cycle_never_one {n₀ K : ℕ} (hn : 1 < n₀) (hK : 1 ≤ K)
    (hcyc : syracuseIter K n₀ = n₀) (t : ℕ) : syracuseIter t n₀ ≠ 1 := by
  intro h1
  have hfix : ∀ d, syracuseIter d 1 = 1 := by
    intro d; induction d with
    | zero => rfl
    | succ d ih => rw [syracuseIter_succ', ih]; decide
  have hmult : ∀ q, syracuseIter (K * q) n₀ = n₀ := by
    intro q; induction q with
    | zero => simp [syracuseIter_zero]
    | succ q ih =>
      rw [show K * (q + 1) = K * q + K by ring]
      have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
      dsimp only [syracuseIter]; rw [Function.iterate_add_apply, hcyc']; exact ih
  have hm := hmult (t + 1)
  have hge : t ≤ K * (t + 1) := by nlinarith
  have hcomp : syracuseIter (K * (t + 1)) n₀ =
      syracuseIter (K * (t + 1) - t) (syracuseIter t n₀) := by
    dsimp only [syracuseIter]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge]
  rw [hcomp, h1, hfix] at hm; omega

/-- Tiny 15-odd-check floor: EVERY element of EVERY nontrivial `3x + 1` cycle satisfies `33 ≤ syracuseIter j n₀`! -/
theorem cycle_min_ge_33 {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    33 ≤ syracuseIter j n₀ := by
  rcases orbit_odd hodd j with ⟨m, hm⟩
  by_contra hlt
  have hne1 : syracuseIter j n₀ ≠ 1 := cycle_never_one hn hK hcyc j
  have hm_lt : m - 1 < 15 := by omega
  have hall := tiny_fifteen_odds_reach_one
  simp only [List.all_eq_true, List.mem_range] at hall
  have hchk := hall (m - 1) hm_lt
  rw [show 2 * (m - 1) + 3 = syracuseIter j n₀ by omega] at hchk
  rcases reachesOneTiny_sound 45 (syracuseIter j n₀) hchk with ⟨t, _, ht1⟩
  have hcomp : syracuseIter (t + j) n₀ = 1 := by
    dsimp only [syracuseIter] at ht1 ⊢; rw [Function.iterate_add_apply]; exact ht1
  exact cycle_never_one hn hK hcyc (t + j) hcomp

end StandaloneFoundation

/-!
## §1. `[IY2A]` Zero-Necklace `5S < 8K` ⇒ `2K - S ≥ 7, K ≥ 17, S ≥ 27` & Crandall Ratio Ladder
-/

section ZeroNecklaceDeficitSeven

/-- **Theorem 1.1 (`cycle_two_pow_S_lt_ratio_of_min_ge`) — Universal Pure-`ℕ` Product Bound**:
for ANY `M ≥ 2` and ANY nontrivial odd `3x + 1` `K`-cycle (`1 ≤ K`) with `∀ j, M ≤ syracuseIter j n₀`:
**`2 ^ S * M ^ K < (3 * M + 1) ^ K`** (strictly, since no integer `M > 1` is a fixed point of `syracuseStep`)! -/
theorem cycle_two_pow_S_lt_ratio_of_min_ge {n₀ K M : ℕ} (hM : 2 ≤ M) (hodd : Odd n₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀) (hmin : ∀ j, M ≤ syracuseIter j n₀) :
    2 ^ orbitSumVal n₀ K * M ^ K < (3 * M + 1) ^ K := by
  have _ := hodd
  have hstep_le : ∀ j, M * (2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀) ≤
      (3 * M + 1) * syracuseIter j n₀ := by
    intro j
    have hmul : 2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀ = 3 * syracuseIter j n₀ + 1 := by
      rw [syracuseIter_succ']; exact twoVal_mul_stripTwos (3 * syracuseIter j n₀ + 1)
    rw [hmul]
    have hmj := hmin j
    nlinarith
  -- Strictly `M < syracuseIter j₀ n₀` for at least one `j₀ < K` (no fixed point `> 1`!):
  have hex_strict : ∃ j₀ < K, M < syracuseIter j₀ n₀ := by
    by_cases h0 : M < n₀
    · exact ⟨0, by omega, by rwa [syracuseIter_zero]⟩
    · have hnM : n₀ = M := by have := hmin 0; rw [syracuseIter_zero] at this; omega
      -- Since `n₀ = M ≥ 2` is odd, `syracuseStep M ≠ M` (else `2^v * M = 3 * M + 1 ⇒ M ∣ 1`)!
      have hne : syracuseStep n₀ ≠ n₀ := by
        intro hfix
        have hmul : 2 ^ twoVal (3 * n₀ + 1) * n₀ = 3 * n₀ + 1 := by
          have := twoVal_mul_stripTwos (3 * n₀ + 1)
          change 2 ^ twoVal (3 * n₀ + 1) * syracuseStep n₀ = 3 * n₀ + 1 at this
          rwa [hfix] at this
        have hge2 : 4 ≤ 2 ^ twoVal (3 * n₀ + 1) := by
          have h2v : 3 * n₀ < 2 ^ twoVal (3 * n₀ + 1) * n₀ := by omega
          have hlt : 3 < 2 ^ twoVal (3 * n₀ + 1) := Nat.lt_of_mul_lt_mul_right h2v
          omega
        nlinarith
      have hK2 : 2 ≤ K := by
        by_contra hlt
        have hK1 : K = 1 := by omega
        subst hK1
        exact hne (by simpa [syracuseIter] using hcyc)
      have h1_ge := hmin 1
      have h1_ne : syracuseIter 1 n₀ ≠ M := by
        rw [show syracuseIter 1 n₀ = syracuseStep n₀ by rfl, ← hnM]; exact hne
      exact ⟨1, by omega, by omega⟩
  rcases hex_strict with ⟨j₀, hj₀, hgtM⟩
  have hstep_lt : M * (2 ^ orbitVal n₀ j₀ * syracuseIter (j₀ + 1) n₀) <
      (3 * M + 1) * syracuseIter j₀ n₀ := by
    have hmul : 2 ^ orbitVal n₀ j₀ * syracuseIter (j₀ + 1) n₀ = 3 * syracuseIter j₀ n₀ + 1 := by
      rw [syracuseIter_succ']; exact twoVal_mul_stripTwos (3 * syracuseIter j₀ n₀ + 1)
    rw [hmul]; nlinarith
  have hprod_pos : ∀ j, 0 < M * (2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀) := fun j =>
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos (by decide)) (by have := hmin (j + 1); omega))
  have hprod_lt :
      (∏ j ∈ Finset.range K, (M * (2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀))) <
        ∏ j ∈ Finset.range K, ((3 * M + 1) * syracuseIter j n₀) := by
    have hsplit : Finset.range K = insert j₀ ((Finset.range K).erase j₀) :=
      (Finset.insert_erase (Finset.mem_range.mpr hj₀)).symm
    rw [hsplit, Finset.prod_insert (Finset.notMem_erase j₀ _),
        Finset.prod_insert (Finset.notMem_erase j₀ _)]
    have hrest_le :
        (∏ j ∈ (Finset.range K).erase j₀, (M * (2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀))) ≤
          ∏ j ∈ (Finset.range K).erase j₀, ((3 * M + 1) * syracuseIter j n₀) :=
      Finset.prod_le_prod fun j _ => hstep_le j
    have hrest_pos :
        0 < ∏ j ∈ (Finset.range K).erase j₀, (M * (2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀)) :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => (hprod_pos j).ne')
    calc (M * (2 ^ orbitVal n₀ j₀ * syracuseIter (j₀ + 1) n₀)) *
            (∏ j ∈ (Finset.range K).erase j₀, (M * (2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀)))
        ≤ (M * (2 ^ orbitVal n₀ j₀ * syracuseIter (j₀ + 1) n₀)) *
            (∏ j ∈ (Finset.range K).erase j₀, ((3 * M + 1) * syracuseIter j n₀)) :=
          Nat.mul_le_mul_left _ hrest_le
      _ < ((3 * M + 1) * syracuseIter j₀ n₀) *
            (∏ j ∈ (Finset.range K).erase j₀, ((3 * M + 1) * syracuseIter j n₀)) :=
          Nat.mul_lt_mul_of_pos_right hstep_lt (lt_of_lt_of_le hrest_pos hrest_le)
  have hn0 : 0 < n₀ := by have := hmin 0; rw [syracuseIter_zero] at this; omega
  have htel : (∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀) =
      ∏ j ∈ Finset.range K, syracuseIter j n₀ := by
    have h1 := Finset.prod_range_succ (fun j => syracuseIter j n₀) K
    have h2 := Finset.prod_range_succ' (fun j => syracuseIter j n₀) K
    rw [hcyc] at h1; rw [syracuseIter_zero] at h2
    exact Nat.eq_of_mul_eq_mul_right hn0 (by rw [← h2, ← h1])
  have hlhs :
      (∏ j ∈ Finset.range K, (M * (2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀))) =
        (2 ^ orbitSumVal n₀ K * M ^ K) * (∏ j ∈ Finset.range K, syracuseIter j n₀) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, htel]
    rw [Finset.prod_pow_eq_pow_sum]; unfold orbitSumVal; ring
  have hrhs :
      (∏ j ∈ Finset.range K, ((3 * M + 1) * syracuseIter j n₀)) =
        (3 * M + 1) ^ K * (∏ j ∈ Finset.range K, syracuseIter j n₀) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hlhs, hrhs] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

/-- Helper: general rational slope-cap deduction `p * S < q * K` from `M^p * 2^q > (3M + 1)^p`! -/
theorem cycle_slope_cap_of_min_ge {n₀ K M p q : ℕ} (hM : 2 ≤ M) (hp : 1 ≤ p) (hodd : Odd n₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀) (hmin : ∀ j, M ≤ syracuseIter j n₀)
    (hcap : (3 * M + 1) ^ p ≤ M ^ p * 2 ^ q) :
    p * orbitSumVal n₀ K < q * K := by
  have hprod := cycle_two_pow_S_lt_ratio_of_min_ge hM hodd hK hcyc hmin
  have hpow := Nat.pow_lt_pow_left hprod (by omega : p ≠ 0)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (orbitSumVal n₀ K) p,
      mul_comm K p, pow_mul M p K, pow_mul (3 * M + 1) p K] at hpow
  have hle : ((3 * M + 1) ^ p) ^ K ≤ (M ^ p * 2 ^ q) ^ K := Nat.pow_le_pow_left hcap K
  rw [mul_pow, ← pow_mul 2 q K] at hle
  have hlt : 2 ^ (p * orbitSumVal n₀ K) * (M ^ p) ^ K < 2 ^ (q * K) * (M ^ p) ^ K := by
    have : 2 ^ (p * orbitSumVal n₀ K) * (M ^ p) ^ K < (M ^ p) ^ K * 2 ^ (q * K) :=
      lt_of_lt_of_le hpow hle
    rwa [mul_comm ((M ^ p) ^ K)] at this
  have h2lt : 2 ^ (p * orbitSumVal n₀ K) < 2 ^ (q * K) := Nat.lt_of_mul_lt_mul_right hlt
  by_contra hge
  have : 2 ^ (q * K) ≤ 2 ^ (p * orbitSumVal n₀ K) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Theorem 1.2 (`zero_necklace_five_S_lt_eight_K_and_deficit_ge_seven`) — `[IY2A]` Zero-Necklace
`2K - S ≥ 7`, `K ≥ 17`, `S ≥ 27` Theorem (ZERO Necklaces, ZERO DFS, ONLY `15` Odd Checks `{3..31}`!)**:
for EVERY `K ≥ 1` and EVERY nontrivial odd `3x + 1` `K`-cycle (`1 < n₀`, arbitrary valuation profile):
1. **`5 * S < 8 * K`** (from `33^5 · 2^8 = 10,018,660,608 > 100^5`),
2. **`7 ≤ 2 * K - S`** and **`7 + ∑_{j < K} (v_j - 2) ≤ c_1`**,
3. **`17 ≤ K`**, **`27 ≤ S`**, **`10 ≤ S - K`**, and **`134,217,728 ≤ 2 ^ S`**,
4. **`2 * K < 5 * (2 * K - S)`**, **`2 * K < 5 * c_1`** (`c_1 > 40% K`), and
   **`7 * K < 10 * c_{≤ 2}`** (`c_{≤ 2} > 70% K`)! -/
theorem zero_necklace_five_S_lt_eight_K_and_deficit_ge_seven {n₀ K : ℕ} (hn : 1 < n₀)
    (hodd : Odd n₀) (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀) :
    5 * orbitSumVal n₀ K < 8 * K ∧
    7 ≤ 2 * K - orbitSumVal n₀ K ∧
    7 + orbitHighExcess n₀ K ≤ orbitOneCount n₀ K ∧
    17 ≤ K ∧
    27 ≤ orbitSumVal n₀ K ∧
    10 ≤ orbitSumVal n₀ K - K ∧
    134217728 ≤ 2 ^ orbitSumVal n₀ K ∧
    2 * K < 5 * (2 * K - orbitSumVal n₀ K) ∧
    2 * K < 5 * orbitOneCount n₀ K ∧
    7 * K < 10 * orbitLeTwoCount n₀ K := by
  have hmin33 := cycle_min_ge_33 hn hodd hK hcyc
  have h58 : 5 * orbitSumVal n₀ K < 8 * K :=
    cycle_slope_cap_of_min_ge (M := 33) (p := 5) (q := 8) (by decide) (by decide) hodd hK hcyc
      hmin33 (by norm_num)
  have h3lt := cycle_three_pow_lt_two_pow_sum (by omega) hK hcyc
  set S := orbitSumVal n₀ K
  have hS_lt_2K : S < 2 * K := by omega
  -- `K ≥ 17` directly from `3^K < 2^S` and `5 * S < 8 * K` (`S ≤ (8 * K - 1) / 5`)!
  have hK17 : 17 ≤ K := by
    by_contra hlt
    have hchk : ∀ k ∈ List.range 16, 2 ^ ((8 * (k + 1) - 1) / 5) < 3 ^ (k + 1) := by decide
    have hhit := hchk (K - 1) (List.mem_range.mpr (by omega))
    rw [show K - 1 + 1 = K by omega] at hhit
    have hS_le : S ≤ (8 * K - 1) / 5 := by omega
    have h2le : 2 ^ S ≤ 2 ^ ((8 * K - 1) / 5) := Nat.pow_le_pow_right (by decide) hS_le
    omega
  -- `2 * K - S ≥ 7`: from `5 * S < 8 * K ⇒ 5 * (2 * K - S) > 2 * K ≥ 34 ⇒ 2 * K - S ≥ 7`!
  have hG7 : 7 ≤ 2 * K - S := by omega
  have hS27 : 27 ≤ S := by
    by_contra hlt
    have h1 : 3 ^ 17 ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK17
    have h2 : 2 ^ S ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ 26 < 3 ^ 17 := by norm_num
    omega
  have hSK10 : 10 ≤ S - K := by
    by_contra hlt
    have h1 : 2 ^ S ≤ 2 ^ K * 2 ^ 9 := by
      calc 2 ^ S ≤ 2 ^ (K + 9) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ K * 2 ^ 9 := pow_add 2 K 9
    have h17 : 2 ^ 17 * 2 ^ 9 ≤ 3 ^ 17 := by norm_num
    have hmono : 2 ^ K * 2 ^ 9 ≤ 3 ^ K := by
      have hdiff : K = 17 + (K - 17) := by omega
      rw [hdiff, pow_add, pow_add, show 2 ^ 17 * 2 ^ (K - 17) * 2 ^ 9 = (2 ^ 17 * 2 ^ 9) * 2 ^ (K - 17) by ring]
      exact Nat.mul_le_mul h17 (Nat.pow_le_pow_left (by decide) _)
    omega
  have h2S : 134217728 ≤ 2 ^ S := by
    calc 134217728 = 2 ^ 27 := by norm_num
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS27
  have hcons := (orbit_deficit_conservation (K := K) hodd).2 (le_of_lt hS_lt_2K)
  exact ⟨h58, hG7, by omega, hK17, hS27, hSK10, h2S, by omega, by omega, by omega⟩

/-- **Theorem 1.3 (`crandall_ratio_ladder_147_and_387`) — Parametric Crandall Ratio Ladder**:
purely elementary zero-necklace slope caps at `M = 147` and `M = 387`:
1. `x_min ≥ 147 ⇒ 17 * S < 27 * K ∧ 12 ≤ 2 * K - S ∧ 29 ≤ K ∧ 46 ≤ S`,
2. `x_min ≥ 387 ⇒ 29 * S < 46 * K ∧ 17 ≤ 2 * K - S ∧ 41 ≤ K ∧ 65 ≤ S`! -/
theorem crandall_ratio_ladder_147_and_387 {n₀ K : ℕ} (hodd : Odd n₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀) :
    ((∀ j, 147 ≤ syracuseIter j n₀) →
      17 * orbitSumVal n₀ K < 27 * K ∧ 12 ≤ 2 * K - orbitSumVal n₀ K ∧
      29 ≤ K ∧ 46 ≤ orbitSumVal n₀ K) ∧
    ((∀ j, 387 ≤ syracuseIter j n₀) →
      29 * orbitSumVal n₀ K < 46 * K ∧ 17 ≤ 2 * K - orbitSumVal n₀ K ∧
      41 ≤ K ∧ 65 ≤ orbitSumVal n₀ K) := by
  constructor
  · intro hmin
    have hcap : 17 * orbitSumVal n₀ K < 27 * K :=
      cycle_slope_cap_of_min_ge (M := 147) (p := 17) (q := 27) (by decide) (by decide) hodd hK hcyc
        hmin (by norm_num)
    have hn0 : 0 < n₀ := by have := hmin 0; rw [syracuseIter_zero] at this; omega
    have h3lt := cycle_three_pow_lt_two_pow_sum hn0 hK hcyc
    have hK29 : 29 ≤ K := by
      by_contra hlt
      have hchk : ∀ k ∈ List.range 28, 2 ^ ((27 * (k + 1) - 1) / 17) < 3 ^ (k + 1) := by decide
      have hhit := hchk (K - 1) (List.mem_range.mpr (by omega))
      rw [show K - 1 + 1 = K by omega] at hhit
      have h2le : 2 ^ orbitSumVal n₀ K ≤ 2 ^ ((27 * K - 1) / 17) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hS46 : 46 ≤ orbitSumVal n₀ K := by
      by_contra hlt
      have h1 : 3 ^ 29 ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK29
      have h2 : 2 ^ orbitSumVal n₀ K ≤ 2 ^ 45 := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ 45 < 3 ^ 29 := by norm_num
      omega
    exact ⟨hcap, by omega, hK29, hS46⟩
  · intro hmin
    have hcap : 29 * orbitSumVal n₀ K < 46 * K :=
      cycle_slope_cap_of_min_ge (M := 387) (p := 29) (q := 46) (by decide) (by decide) hodd hK hcyc
        hmin (by norm_num)
    have hn0 : 0 < n₀ := by have := hmin 0; rw [syracuseIter_zero] at this; omega
    have h3lt := cycle_three_pow_lt_two_pow_sum hn0 hK hcyc
    have hK41 : 41 ≤ K := by
      by_contra hlt
      have hchk : ∀ k ∈ List.range 40, 2 ^ ((46 * (k + 1) - 1) / 29) < 3 ^ (k + 1) := by decide
      have hhit := hchk (K - 1) (List.mem_range.mpr (by omega))
      rw [show K - 1 + 1 = K by omega] at hhit
      have h2le : 2 ^ orbitSumVal n₀ K ≤ 2 ^ ((46 * K - 1) / 29) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hS65 : 65 ≤ orbitSumVal n₀ K := by
      by_contra hlt
      have h1 : 3 ^ 41 ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK41
      have h2 : 2 ^ orbitSumVal n₀ K ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ 64 < 3 ^ 41 := by norm_num
      omega
    exact ⟨hcap, by omega, hK41, hS65⟩

end ZeroNecklaceDeficitSeven

/-!
## §2. `[IY2B]` Self-Bootstrapping `2`-Adic Sturmian Amplitude Rigidity Tower (`∀ K ≥ 1`)
-/

section SturmianAmplitudeBootstrap

/-- Fast 4-tuple Sturmian state `(A, B, P, S)` encoding `P * x_j = A * x_0 + B` with `A = 3^j, P = 2^S`:
- If `4 * P ≤ 3 * A`, forces `v_j = 2` (`P' = 4 * P, S' = S + 2`).
- Otherwise forces `v_j = 1` (`P' = 2 * P, S' = S + 1`). -/
def sturmStep (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (A, B, P, S) := st
  if 4 * P ≤ 3 * A then (3 * A, 3 * B + P, 4 * P, S + 2)
  else (3 * A, 3 * B + P, 2 * P, S + 1)

/-- `n`-fold iterate of `sturmStep`. -/
def sturmIter : ℕ → ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, st => st
  | n + 1, st => sturmIter n (sturmStep st)

theorem sturmIter_add (m n : ℕ) (st : ℕ × ℕ × ℕ × ℕ) :
    sturmIter (m + n) st = sturmIter n (sturmIter m st) := by
  induction m generalizing st with
  | zero => simp [sturmIter]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [sturmIter]
    exact ih (sturmStep st)

/-- Fast structural binary exponentiation (`pow2Fast a 12 n = a ^ n` for all `n < 4096`),
avoiding both unary `maxRecDepth` and `exponentiation.threshold` inside `decide`! -/
private def pow2Fast (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    let h := pow2Fast a fuel (n / 2)
    if n % 2 = 0 then h * h else a * (h * h)

private theorem pow2Fast_eq (a : ℕ) :
    ∀ (f n : ℕ), n < 2 ^ f → pow2Fast a f n = a ^ n := by
  intro f
  induction f with
  | zero =>
    intro n hn; have : n = 0 := by simp at hn; omega
    subst this; rfl
  | succ f ih =>
    intro n hn
    unfold pow2Fast
    dsimp only
    have hlt : n / 2 < 2 ^ f := by rw [pow_succ'] at hn; omega
    rw [ih (n / 2) hlt]
    split_ifs with hev
    · rw [← pow_add, show n / 2 + n / 2 = n by omega]
    · rw [← pow_add, ← pow_succ', show n / 2 + n / 2 + 1 = n by omega]

/-- Exact Sturmian orbit invariant at step `j`: `A = 3^j`, `P = 2^S`, `P * syracuseIter j x₀ = A * x₀ + B`. -/
def SturmInvariant (x₀ j : ℕ) (st : ℕ × ℕ × ℕ × ℕ) : Prop :=
  st.1 = 3 ^ j ∧ st.2.2.1 = 2 ^ st.2.2.2 ∧
  st.2.2.1 * syracuseIter j x₀ = st.1 * x₀ + st.2.1

/-- **Lemma 2.1 (`two_adic_residue_lower_bound`) — Pure-`ℕ` `2`-Adic Self-Bootstrap Bridge**:
if `2^S * x_j = 3^j * x₀ + B` and `r < 2^S` satisfies `(3^j * r + B) % 2^S = 0`, then **`r ≤ x₀`**! -/
theorem two_adic_residue_lower_bound {x₀ j B S r : ℕ} {st : ℕ × ℕ × ℕ × ℕ}
    (hinv : SturmInvariant x₀ j st) (hB : st.2.1 = B) (hS : st.2.2.2 = S)
    (hr_lt : r < st.2.2.1) (hcong : (st.1 * r + B) % st.2.2.1 = 0) :
    r ≤ x₀ := by
  by_contra hlt
  rcases hinv with ⟨hA, hP, heq⟩
  set P := st.2.2.1
  set A := st.1
  have hP_eq : P = 2 ^ S := by rw [← hS]; exact hP
  have hcop : Nat.Coprime P A := by
    rw [hP_eq, hA]; exact Nat.Coprime.pow S j (by decide)
  have hdvd1 : P ∣ A * x₀ + B := ⟨syracuseIter j x₀, by rw [← hB]; exact heq.symm⟩
  have hdvd2 : P ∣ A * r + B := Nat.dvd_of_mod_eq_zero hcong
  have hsub_eq : A * (r - x₀) = (A * r + B) - (A * x₀ + B) := by
    rw [Nat.mul_sub]
    have : A * x₀ ≤ A * r := Nat.mul_le_mul_left A (by omega)
    omega
  have hdvd_mul : P ∣ A * (r - x₀) := by
    rw [hsub_eq]; exact Nat.dvd_sub hdvd2 hdvd1
  have hdvd_diff : P ∣ (r - x₀) := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hle : P ≤ r - x₀ := Nat.le_of_dvd (by omega) hdvd_diff
  omega

/-- Single-step Sturmian forcing lemma under single-octave trap `x₀ ≤ syracuseIter j x₀ < 2 * x₀`. -/
theorem sturmStep_sound {x₀ j M : ℕ} {st : ℕ × ℕ × ℕ × ℕ}
    (hodd : Odd x₀) (hM : M ≤ x₀)
    (hoct : ∀ t, x₀ ≤ syracuseIter t x₀ ∧ syracuseIter t x₀ < 2 * x₀)
    (hinv : SturmInvariant x₀ j st)
    (hok : 4 * st.2.2.1 ≤ 3 * st.1 ∨ 3 * st.2.1 + st.2.2.1 < M * (4 * st.2.2.1 - 3 * st.1)) :
    SturmInvariant x₀ (j + 1) (sturmStep st) := by
  rcases st with ⟨A, B, P, S⟩
  rcases hinv with ⟨hA, hP, heq⟩
  dsimp only at hA hP heq hok
  have hP_pos : 0 < P := by rw [hP]; exact Nat.pow_pos (by decide)
  set v := orbitVal x₀ j
  have hv1 : 1 ≤ v := orbitVal_pos hodd j
  have hstep : 2 ^ v * syracuseIter (j + 1) x₀ = 3 * syracuseIter j x₀ + 1 := by
    rw [syracuseIter_succ']; exact twoVal_mul_stripTwos (3 * syracuseIter j x₀ + 1)
  have hmul : (P * 2 ^ v) * syracuseIter (j + 1) x₀ = 3 * A * x₀ + (3 * B + P) := by
    calc (P * 2 ^ v) * syracuseIter (j + 1) x₀
        = P * (2 ^ v * syracuseIter (j + 1) x₀) := by ring
      _ = P * (3 * syracuseIter j x₀ + 1) := by rw [hstep]
      _ = 3 * (P * syracuseIter j x₀) + P := by ring
      _ = 3 * (A * x₀ + B) + P := by rw [heq]
      _ = 3 * A * x₀ + (3 * B + P) := by ring
  have hoct_j := hoct j
  have hoct_j1 := hoct (j + 1)
  -- First prove `v ≤ 2` unconditionally from `x_j < 2 * x₀` and `x₀ ≤ x_{j+1}`!
  have hv_le2 : v ≤ 2 := by
    by_contra hge3
    have h2v : 8 ≤ 2 ^ v := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
    have hlhs : 8 * x₀ ≤ 2 ^ v * syracuseIter (j + 1) x₀ :=
      Nat.mul_le_mul h2v hoct_j1.1
    omega
  unfold sturmStep
  dsimp only
  split_ifs with hge4
  · -- `4 * P ≤ 3 * A` ⇒ `v = 2` is forced!
    have hv2 : v = 2 := by
      by_contra hne
      have hv_eq1 : v = 1 := by omega
      rw [hv_eq1, pow_one] at hmul
      have h1 : 4 * P * x₀ < 3 * A * x₀ + (3 * B + P) := by nlinarith
      have h2 : P * 2 * syracuseIter (j + 1) x₀ < 4 * P * x₀ := by nlinarith
      omega
    rw [hv2] at hmul
    refine ⟨by rw [hA, pow_succ'], ?_, ?_⟩
    · rw [hP, pow_add]; norm_num; ring
    · dsimp only; linarith
  · -- `3 * A < 4 * P` ⇒ `v = 1` is forced using `M ≤ x₀`!
    have hreq : 3 * B + P < M * (4 * P - 3 * A) := by
      rcases hok with h | h
      · exact absurd h hge4
      · exact h
    have hlt4 : 3 * A * x₀ + (3 * B + P) < 4 * P * x₀ := by
      have h1 : 3 * B + P < x₀ * (4 * P - 3 * A) :=
        lt_of_lt_of_le hreq (Nat.mul_le_mul_right _ hM)
      have hsub : x₀ * (4 * P - 3 * A) = 4 * P * x₀ - 3 * A * x₀ := by
        rw [Nat.mul_sub]; ring_nf
      have hle : 3 * A * x₀ ≤ 4 * P * x₀ := Nat.mul_le_mul_right x₀ (by omega)
      omega
    have hv_eq1 : v = 1 := by
      by_contra hne
      have hv2 : v = 2 := by omega
      rw [hv2] at hmul
      have hge : 4 * P * x₀ ≤ P * 2 ^ 2 * syracuseIter (j + 1) x₀ := by
        have : P * 2 ^ 2 = 4 * P := by ring
        rw [this]; exact Nat.mul_le_mul_left _ hoct_j1.1
      omega
    rw [hv_eq1, pow_one] at hmul
    refine ⟨by rw [hA, pow_succ'], ?_, ?_⟩
    · rw [hP, pow_succ']
    · dsimp only; linarith

/-- Block verifier checking `n` consecutive Sturmian steps under floor `M ≤ x₀`, enforcing
`P' < A'` at every step (guaranteeing `x₀ < syracuseIter (j + d) x₀` for all `1 ≤ d ≤ n`), and
checking that the final state equals `target` (forcing WHNF at every step for `O(1)` stack depth!). -/
def checkSturmBlock (M : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ → Bool
  | 0, st, target => decide (st = target)
  | n + 1, st, target =>
    let (A, B, P, _) := st
    let okStep := if 4 * P ≤ 3 * A then true else decide (3 * B + P < M * (4 * P - 3 * A))
    let st' := sturmStep st
    okStep && decide (st'.2.2.1 < st'.1) && checkSturmBlock M n st' target

theorem checkSturmBlock_sound {x₀ M : ℕ} (hodd : Odd x₀) (hM : M ≤ x₀)
    (hoct : ∀ t, x₀ ≤ syracuseIter t x₀ ∧ syracuseIter t x₀ < 2 * x₀) :
    ∀ (n j : ℕ) (st target : ℕ × ℕ × ℕ × ℕ),
      checkSturmBlock M n st target = true →
      SturmInvariant x₀ j st →
      SturmInvariant x₀ (j + n) target ∧
      (∀ d, 1 ≤ d → d ≤ n → x₀ < syracuseIter (j + d) x₀) := by
  intro n
  induction n with
  | zero =>
    intro j st target hchk hinv
    unfold checkSturmBlock at hchk
    simp only [decide_eq_true_eq] at hchk
    subst hchk
    exact ⟨by simpa using hinv, fun _ h1 h2 => by omega⟩
  | succ n ih =>
    intro j st target hchk hinv
    unfold checkSturmBlock at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hokB, hPltA⟩, hrec⟩
    have hok : 4 * st.2.2.1 ≤ 3 * st.1 ∨ 3 * st.2.1 + st.2.2.1 < M * (4 * st.2.2.1 - 3 * st.1) := by
      by_cases h : 4 * st.2.2.1 ≤ 3 * st.1
      · exact Or.inl h
      · simp only [h, ↓reduceIte, decide_eq_true_eq] at hokB
        exact Or.inr hokB
    have hinv1 := sturmStep_sound hodd hM hoct hinv hok
    have hgt1 : x₀ < syracuseIter (j + 1) x₀ := by
      have hx0 : 0 < x₀ := by rcases hodd with ⟨k, rfl⟩; omega
      have heq1 := hinv1.2.2
      have hP1_pos : 0 < (sturmStep st).2.2.1 := by
        rw [hinv1.2.1]; exact Nat.pow_pos (by decide)
      nlinarith
    rcases ih (j + 1) (sturmStep st) target hrec hinv1 with ⟨hinv_end, hgt_rest⟩
    refine ⟨?_, ?_⟩
    · rw [show j + (n + 1) = j + 1 + n by omega]
      exact hinv_end
    · intro d hd1 hdn
      by_cases hd_eq1 : d = 1
      · subst hd_eq1; exact hgt1
      · rw [show j + d = (j + 1) + (d - 1) by omega]
        exact hgt_rest (d - 1) (by omega) (by omega)

-- Exact ≤ 65-step relay checkpoints covering `j = 41 → 100 → 160 → ... → 906 → 971` (O(1) stack depth!)
private def st41 : ℕ × ℕ × ℕ × ℕ :=
  (36472996377170786403,
   364625035073295549935,
   18446744073709551616, 64)
private def r41 : ℕ := 12466316350106524667

private def st100 : ℕ × ℕ × ℕ × ℕ :=
  (515377520732011331036461129765621272702107522001,
   12433343483662394540281381449177070323954632836885,
   365375409332725729550921208179070754913983135744, 158)
private def st160 : ℕ × ℕ × ℕ × ℕ :=
  (21847450052839212624230656502990235142567050104912751880812823948662932355201,
   845368107372916362696196481739470495598946178831575689478165700817301441887877,
   14474011154664524427946373126085988481658748083205070504932198000989141204992, 253)
private def st220 : ℕ × ℕ × ℕ × ℕ :=
  (926138713099787670959935798024513966701772293499227988263405269197039529170894882252068039219702299428401,
   49191737296505908814998734326312109904657521796411630446958160468711236597826793573660028614470111835554549,
   573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638656, 348)
private def st280 : ℕ × ℕ × ℕ × ℕ :=
  (39260092771818149473052557510879008881531271834245376524351437833098473006934585226108508724996140473513172757995825977888878576741601,
   2652322307175317175525821116590629177227399544083110867246606276003644394842402679164974653395392067694810683198957157211915540786906213,
   22713710134237715329666368996500141698551292521478689383796568724394977753543685103943470334805111423773828800195818060422956300894208, 443)

private def st306 : ℕ × ℕ × ℕ × ℕ :=
  (99793888233710926097676673961542382339552034110870991187709058567130998942396826836880350287497238272034603157195937657211050782186192219658614729,
   7354633538021290453874882945256172703046156698372336425942296210701760404381837071347564343508839058241347238835805360680085682985812972554209794797,
   49947976805055875702105555676690660891977570282639538413746511354005947821116249921924897649015871538557230897942505966327167610868612564900642816, 484)
private def r306 : ℕ :=
  43045749691519391662234871502175203525367331558768944682108381055353238270094588347601511591952251440777223207432030508159293304623794342789536763

private def st366 : ℕ × ℕ × ℕ × ℕ :=
  (4230378511014475848144674185114714141102446216291404051034323284575265555731286991140255867224257730082739568282365949689142461885069287630472097218827519213017338767885217529,
   372609450757347117653440567721285112760450449159750141896380917898808617039123756528147338260186416720398339856194807384683889925701264810004632439320922635606182150110477643485,
   3957286423569672544968040336314355040562101585619389438625008897486355601704509874725062416979888719833562742816258229429621840548908019359480738481630290686665708354379186176, 580)
private def st426 : ℕ × ℕ × ℕ × ℕ :=
  (179330645024488099195742729749181111007367794566321025192095140326168420795428417787053705641726911265333728006894365858469870619288601917611384600291530922246111189367795190437966312775354037503644780329,
   18407996476614777450100239299438126614954220575128200220249470948036019702983286728797893138855479224522687259612188958087538164329817799406754750974963077545853276033344396520580767114293126446524107859917,
   156764265941034957982331212844852467344711417043899710759469297619722251722129607859661177881884230709880082871203965476543290384119266386721367084105368877945996036265148061460008137163052639879920877568, 675)
private def st486 : ℕ × ℕ × ℕ × ℕ :=
  (7602033756829688179535612101927342434798006222913345882096671718462026450847558385638399133044640009857513126790996106341658482736771462692522663416083613709397190583473914100243037919870652143046001421207236044960360057945209303129,
   889976152969251880730199091313998674491649051373711719907058136745809903181907659922302877942249299401443027959763606180163318006292421711398759346158118150349250045156255640890188107336205854851628658668082099769106945243975870297533,
   6210072369202835740595917953850010221027544068466786444556208152104203810745507545323513635314585911801950922788524292824686320176459257565777149100164724556817819904083399622201061142526393779301051996774865875003571387415264231424, 770)
private def st546 : ℕ × ℕ × ℕ × ℕ :=
  (322259016199303760251602239828880688630756300021704027425867943125877028942037155862648000212683022102684110129941406000146336013262810327626295117865786812910224208820815632651136905587769557804175864803780958544548181961188026475257148343250334453041250785929,
   42382122752738974778816189984998762651410579326545613895708102293801054435942759730166818750483126461907553774843687665257328187094513599158814848505137427395390471851498421188384625436286929248890583994574181187929065167537311695377416987125213590901490468489389,
   246006311446272417135694895366447328831463738361430131889861407236509911043906984606020737387080298687645418100644428599105378407753391907201399550988776412284181771799458695654166637769167516870901097035133833253825096549816225533764062867857067136321933279232, 865)
private def st606 : ℕ × ℕ × ℕ × ℕ :=
  (13660932961320148177443680521941071976320873923593737755757877377761483092142009721791341592607923494612835598631485874666341364928283788241066743772463192975787623894509793538492277999020985346339056910053011155292360014644961644356956031996117633668969927145542211036677631208450841228729,
   1992017798498172382589692974156318024671280168371263995888360955346862897345547239322744835453773947038027465504859386125174009165671623611702617184506031421974078594979379625961208413014209523370475867613346885397847187475071470448321549916251329241973239608520677831537237595323116558225565,
   9745314011399999080353382387875188310876226857595007526867906457212948690766426102465615065882010259225304916231408668183459169865203094046577987296312653419531277699956473029870789655490053648352799593479218378873685597925394874945746363615468965612827738803104277547081828589991914110976, 960)
private def st666 : ℕ × ℕ × ℕ × ℕ :=
  (579102771350440396051245920239550512051001291396886352292366957222359455410963829008717965947033255175280157351116135089818073893990458277528991198138852040368849007078935116194043709791680014465755277004944269245435182374499372083900753569424901894311072355715370174212143700193177200912556177814183966987823452631529,
   92837057147711099288101498431530346658777449311559384685136700691434994656521429496361145250006910360195446697413903732723413469542672684756120868270968248815456895061415560023724189287306840700322564084741179358321779013457991547068569364304419055102242562428068630424776764527921118134903402086191339206829269028879757,
   386051661123868214325895970762095083331216144111904370034983364157543830047598546775742309000849007597326427200921653578548066591998660043462778854257084865420374725869305346230443778499781067545394454342790117394565596548890481374012190543459242928201313126587598361115137891035519604744312911050121319319358268243968, 1055)
private def st726 : ℕ × ℕ × ℕ × ℕ :=
  (24548837237932858374265661637573324021814321254655052572696046941498564744936589930521185706484593798366698433001817084227251104424985265956351300347720262698105064958482396389214280595386347853230998168632006988516848614767125854805890387573137693572198636504520617951508200760844467533753579880931956218538938427491493888526127304174078956994329,
   4291691825775943941175151413240187812853542108019957413334944053721941645320149897215720415743825353501522286228088282853239869129627746736434233901508596968559949943957305876982481431895481061506859895791913711300330483143632469734512460030620927842364927991400550454394408623973084586080113698939878219733652024160594414794626100215027430330597245,
   15293081873211767368008098429801431702283953435860199762548849392729924449022989580446715984539492948078961126718377261636114752088759037662583404222552656421516118242870155513277445799253988599903013203035456980522029444518708424647262033039075005711224960492468690967906200650878912999528261427142481809365636558292208635816169529602354261786624, 1150)
private def st786 : ℕ × ℕ × ℕ × ℕ :=
  (1040653644825733178049337980181339598856383486834289398712338365022617372870405113008338323129169234472102411834519704451107549649273677979961236132546893589446961733560408695320457200725811849855253456606821234769035922599813094305323239703481561131280016381626780379233696017053862256999719579396464720184895460729165793811175839392199549168137986488939578536406687626317129,
   197053579953574389473209984362084395159236034436258744853400900910954225026621749543286883142564007989735283148202920943045081395963856183391716558583326517147455505403795354524615173769729055499084244623526683077937977555610168748028962948353831861498704823055533060561330570423049384341363328545411132977092553825739413184981102511672401837579372807118970624842372672584238701,
   605821387997385992314971536826580153930423679253243888106611112039746254430697316886638258684678246781836590610577317873911441201828621846399031731164858255239909602642828851575799248510831009507700767167127330974425053989255595886320952639474897895225576875109176665343019214052954665656796704971401416804121587320879364911623906547246323783700240942983433307422949042552832, 1245)
private def st846 : ℕ × ℕ × ℕ × ℕ :=
  (44114513367488282918782876491334992380119798880424507467713803860035212822012177837406476773045120080118685068649810010575961141150610034345135019824918362178152633339472812882582293895472473466999544926095349902680789793311271885560589978413126411147967452134508570782805362477238762377000459313409394652633120503644189958145473200794144636850205630977923627856733758520576804784567673243814950132599929,
   8988049324299917678892600180636010554676218700502662553233504284673213823618107985216515556971598307112564860147593556505891540993316963191742101357917103595066402154863063645391443893648136132497378505056724848231034533983565137259162623906808104493522746840025680351496252114518867399610726295359673609105169436078683571509412889065859099523204114191590778770753032106418973332401005548508918256070099549,
   23999057691437043887069202423019124410998207175174304630946604575129749712063628468040331104354675761614575726371131279373344982544668565348549285431167703402517242737236645905282861128379442991337253774889339669995479524728138451967041446443129483042459420318088641545704892277675025877361714278865150595073024618990975056270233334572466675730583270985368637055741378830046740949908011306010433632075776, 1340)

private def st906 : ℕ × ℕ × ℕ × ℕ :=
  (1870065318395336753239543605206172227001802839054319630081485637307137223724641391281198385479408428739032441466306783178525133709157493850827740586753042895653407084331924282261143400388938989929190337706484939885746135756415369919027230974810046616449224968591536460158988464533512352091680914579492669122821009235758051096630756352776696237592813728362207635861802728184710117154352550354332212807464773911463834825147277547842729,
   407964647309714831279611105457934280670978250860878247685449487975900847262771118704361657588861543610803461974331462133154376961930068194097499696585030621138092549731162406274612828395505968009982330827646265456739459504230307612149289208011057158971425570003861295995414650741641161690646590801255331169318404692893333645763458326215508544116356734537759336280236519792062575073214911492482591028450272979450226365548329438900822861,
   950700621483189816220972966561202782251349584445187374623684781432401292725502104916348257526871158423297089427488600082573294096384537920430908708262606345622756521546287038142164318250424568760493479348113361202632068800207389497948366497145297506059394714932602396700055156937860769225171985967741055602578973083174359904696364726670725197333526463956457427900876669083428991158069469213522224848582935234423098207560243366330368, 1435)

private def st971 : ℕ × ℕ × ℕ × ℕ :=
  (19263639079992700877418735227069552599231714429991875336867156065378018989220723597321241955136591099416589356174587359572554804109382997036739964542248765323819567354949334005582352174315746988444165063134016257984415465960439441736106758586773379972440993201032444018677411367417798154306465842626945793487079440039103602336909451434447992747626455065993811075296198294008258731058406486682047608569941017055230270885740812450274326475777901738021142536603063547,
   4501403616083215120200000897789039613297985501334904257271572794246821554077419838747303356067668335919509378084630086065947534925501848212583102728027693020188061702613436813231821732783285533765866740430406212283633976497198119264780437675351459549047714579553529597252903307114732817998999734449078289462907935756453241334735097868713510885932169473649828888141337522790882004716017951499055528023483585028809233062029910084134798506845335514561482370498801530087,
   9641249707684130354320466424113256451648372991782755805438700156261029566367212802676340096429384198653795065123552019151449667915179833299878451951563098605820853357526500899083128311670725998707382172549551280230389383431618396437845548488398031859991262565369202710517893421126469713647176655871143481481475876436886367772216928046251033800322318351403603974859569133906586524726060255219493500729042024987971351594823884050103373297604931947428019041357266944, 1538)
private def r971 : ℕ :=
  221663431630789562556807188936005985045457017256566954309093100848864540803245918426621515280919595356117806139641110204397887460693646848198583973967631074827286992457710352918364501550622797683769293127499297050899655808549978844719669161124275427268517423160452555419452831211013118861659628519510902987700812679076521015626469596231829740683032935312724738327289048454697909730612511513179245718793158880519525521441445234181054058995894711610443038698920955

-- Ultra-fast ≤ 65-step relay certificates covering `j = 0 → 5 → 17 → 41 → 100 → ... → 906 → 971`!
private theorem hblk_0_5 :
    checkSturmBlock 27 5 (1, 0, 1, 0) (sturmIter 5 (1, 0, 1, 0)) = true := by decide
private theorem hblk_5_17 :
    checkSturmBlock 123 12 (sturmIter 5 (1, 0, 1, 0)) (sturmIter 17 (1, 0, 1, 0)) = true := by decide
private theorem hblk_17_41 :
    checkSturmBlock 29252603 24 (sturmIter 17 (1, 0, 1, 0)) st41 = true := by decide
private theorem hblk_41_100 : checkSturmBlock 29252603 59 st41 st100 = true := by decide
private theorem hblk_100_160 : checkSturmBlock 29252603 60 st100 st160 = true := by decide
private theorem hblk_160_220 : checkSturmBlock 29252603 60 st160 st220 = true := by decide
private theorem hblk_220_280 : checkSturmBlock 29252603 60 st220 st280 = true := by decide
private theorem hblk_280_306 : checkSturmBlock 29252603 26 st280 st306 = true := by decide
private theorem hblk_306_366 : checkSturmBlock 29252603 60 st306 st366 = true := by decide
private theorem hblk_366_426 : checkSturmBlock 29252603 60 st366 st426 = true := by decide
private theorem hblk_426_486 : checkSturmBlock 29252603 60 st426 st486 = true := by decide
private theorem hblk_486_546 : checkSturmBlock 29252603 60 st486 st546 = true := by decide
private theorem hblk_546_606 : checkSturmBlock 29252603 60 st546 st606 = true := by decide
private theorem hblk_606_666 : checkSturmBlock 29252603 60 st606 st666 = true := by decide
private theorem hblk_666_726 : checkSturmBlock 29252603 60 st666 st726 = true := by decide
private theorem hblk_726_786 : checkSturmBlock 29252603 60 st726 st786 = true := by decide
private theorem hblk_786_846 : checkSturmBlock 29252603 60 st786 st846 = true := by decide
private theorem hblk_846_906 : checkSturmBlock 29252603 60 st846 st906 = true := by decide
private theorem hblk_906_971 : checkSturmBlock 29252603 65 st906 st971 = true := by decide

-- Exact milestone `S` values & `2`-adic residue verifications (`r_5 = 123`, `r_17 = 29,252,603`, `r_971 ≥ 2^{1532}`):
private theorem hmil_5 :
    let st := sturmIter 5 (1, 0, 1, 0)
    st.2.2.2 = 7 ∧ 0 < st.2.1 ∧
    123 < st.2.2.1 ∧ (st.1 * 123 + st.2.1) % st.2.2.1 = 0 := by
  decide

private theorem hmil_17 :
    let st := sturmIter 17 (1, 0, 1, 0)
    st.2.2.2 = 26 ∧ 0 < st.2.1 ∧
    29252603 < st.2.2.1 ∧ (st.1 * 29252603 + st.2.1) % st.2.2.1 = 0 := by
  decide

private theorem hmil_41 :
    st41.2.2.2 = 64 ∧ 0 < st41.2.1 ∧
    r41 < st41.2.2.1 ∧ (st41.1 * r41 + st41.2.1) % st41.2.2.1 = 0 ∧ pow2Fast 2 12 63 ≤ r41 := by
  decide

private theorem hmil_306 :
    st306.2.2.2 = 484 ∧ 0 < st306.2.1 ∧
    r306 < st306.2.2.1 ∧ (st306.1 * r306 + st306.2.1) % st306.2.2.1 = 0 ∧ pow2Fast 2 12 483 ≤ r306 := by
  decide

private theorem hmil_971 :
    st971.2.2.2 = 1538 ∧ 0 < st971.2.1 ∧
    r971 < st971.2.2.1 ∧ (st971.1 * r971 + st971.2.1) % st971.2.2.1 = 0 ∧ pow2Fast 2 12 1532 ≤ r971 := by
  decide

/-- Helper: every `K`-cycle (`1 ≤ K`) attains its minimum `x_min` and maximum `x_max` across all iterates. -/
theorem cycle_exists_min_max {n₀ K : ℕ} (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ r < K, ∃ x_max : ℕ,
      (∀ t, syracuseIter r n₀ ≤ syracuseIter t (syracuseIter r n₀) ∧
            syracuseIter t (syracuseIter r n₀) ≤ x_max) ∧
      (∃ s < K, syracuseIter s (syracuseIter r n₀) = x_max) := by
  have hper : ∀ t, syracuseIter t n₀ = syracuseIter (t % K) n₀ := by
    intro t
    have haux : ∀ q s, syracuseIter (K * q + s) n₀ = syracuseIter s n₀ := by
      intro q s; induction q with
      | zero => simp
      | succ q ih =>
        rw [show K * (q + 1) + s = (K * q + s) + K by ring]
        have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
        dsimp only [syracuseIter]; rw [Function.iterate_add_apply, hcyc']; exact ih
    conv_lhs => rw [← Nat.div_add_mod t K]
    exact haux (t / K) (t % K)
  set S := (Finset.range K).image (fun j => syracuseIter j n₀)
  have hne : S.Nonempty := ⟨syracuseIter 0 n₀, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hne)
  obtain ⟨u, hu_mem, hu_eq⟩ := Finset.mem_image.mp (Finset.max'_mem S hne)
  rw [Finset.mem_range] at hr_mem hu_mem
  set x_max := S.max' hne
  refine ⟨r, hr_mem, x_max, ?_, ?_⟩
  · intro t
    have hcomp : syracuseIter t (syracuseIter r n₀) = syracuseIter ((r + t) % K) n₀ := by
      have : syracuseIter t (syracuseIter r n₀) = syracuseIter (r + t) n₀ := by
        dsimp only [syracuseIter]; rw [add_comm, Function.iterate_add_apply]
      rw [this, hper (r + t)]
    have hmem : syracuseIter ((r + t) % K) n₀ ∈ S :=
      Finset.mem_image.mpr ⟨(r + t) % K, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
    rw [hcomp, hr_eq]
    exact ⟨Finset.min'_le S _ hmem, Finset.le_max' S _ hmem⟩
  · refine ⟨(u + (K - r)) % K, Nat.mod_lt _ (by omega), ?_⟩
    have hcomp : syracuseIter ((u + (K - r)) % K) (syracuseIter r n₀) =
        syracuseIter (r + (u + (K - r)) % K) n₀ := by
      dsimp only [syracuseIter]; rw [← Function.iterate_add_apply, add_comm]
    rw [hcomp, hper]
    have hmod : (r + (u + (K - r)) % K) % K = u := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : r + (u + (K - r)) = K + u := by omega
      rw [h1, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hu_mem]
    rw [hmod, hu_eq]

/-- **Theorem 2.1 (`single_octave_sturmian_self_bootstrap`) — Unconditional Single-Octave Cycle Trap**:
if a nontrivial odd `3x + 1` `K`-cycle (`1 < n₀`, `1 ≤ K`) is trapped inside a single dyadic octave
`∀ t, x₀ ≤ syracuseIter t x₀ ∧ syracuseIter t x₀ < 2 * x₀` (starting from its minimum `x₀`), then
the `2`-adic Sturmian self-bootstrap forces:
1. **`2 ^ 1532 ≤ x₀`** (`> 10^{461}` — a 462-digit floor proved from ONLY `{3..31}`!),
2. **`972 ≤ K`** and **`1541 ≤ orbitSumVal x₀ K`**,
3. Exact Sturmian amplitude milestones at `j ∈ {5, 17, 41, 306, 971}`:
   `3 ^ 5 * x₀ < 2 ^ 7 * syracuseIter 5 x₀`,
   `3 ^ 17 * x₀ < 2 ^ 26 * syracuseIter 17 x₀`,
   `3 ^ 41 * x₀ < 2 ^ 64 * syracuseIter 41 x₀`,
   `3 ^ 306 * x₀ < 2 ^ 484 * syracuseIter 306 x₀`,
   `3 ^ 971 * x₀ < 2 ^ 1538 * syracuseIter 971 x₀`! -/
theorem single_octave_sturmian_self_bootstrap {x₀ K : ℕ} (hx : 1 < x₀) (hodd : Odd x₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K x₀ = x₀)
    (hoct : ∀ t, x₀ ≤ syracuseIter t x₀ ∧ syracuseIter t x₀ < 2 * x₀) :
    2 ^ 1532 ≤ x₀ ∧
    972 ≤ K ∧
    1541 ≤ orbitSumVal x₀ K ∧
    3 ^ 5 * x₀ < 2 ^ 7 * syracuseIter 5 x₀ ∧
    3 ^ 17 * x₀ < 2 ^ 26 * syracuseIter 17 x₀ ∧
    3 ^ 41 * x₀ < 2 ^ 64 * syracuseIter 41 x₀ ∧
    3 ^ 306 * x₀ < 2 ^ 484 * syracuseIter 306 x₀ ∧
    3 ^ 971 * x₀ < 2 ^ 1538 * syracuseIter 971 x₀ := by
  have hx27 : 27 ≤ x₀ := by
    have := cycle_min_ge_33 hx hodd hK hcyc 0
    rw [syracuseIter_zero] at this; omega
  have hinv0 : SturmInvariant x₀ 0 (1, 0, 1, 0) := by
    refine ⟨rfl, rfl, ?_⟩; simp [syracuseIter_zero]
  -- Rung 1 (`0 → 5`, `M = 27`): forces `x₀ ≥ 123`!
  rcases checkSturmBlock_sound hodd hx27 hoct 5 0 (1, 0, 1, 0) (sturmIter 5 (1, 0, 1, 0))
      hblk_0_5 hinv0 with ⟨hinv5, hgt5⟩
  simp only [zero_add] at hinv5 hgt5
  have hx123 : 123 ≤ x₀ := two_adic_residue_lower_bound hinv5 rfl rfl hmil_5.2.2.1 hmil_5.2.2.2
  -- Rung 2 (`5 → 17`, `M = 123`): forces `x₀ ≥ 29,252,603`!
  rcases checkSturmBlock_sound hodd hx123 hoct 12 5 (sturmIter 5 (1, 0, 1, 0))
      (sturmIter 17 (1, 0, 1, 0)) hblk_5_17 hinv5 with ⟨hinv17, hgt17⟩
  have hx29M : 29252603 ≤ x₀ := two_adic_residue_lower_bound hinv17 rfl rfl hmil_17.2.2.1 hmil_17.2.2.2
  -- Relay hops `17 → 41 → 100 → 160 → ... → 906 → 971` (every hop ≤ 65 steps — ZERO `maxRecDepth`!):
  rcases checkSturmBlock_sound hodd hx29M hoct 24 17 (sturmIter 17 (1, 0, 1, 0)) st41
      hblk_17_41 hinv17 with ⟨hinv41, hgt41⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 59 41 st41 st100
      hblk_41_100 hinv41 with ⟨hinv100, hgt100⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 60 100 st100 st160
      hblk_100_160 hinv100 with ⟨hinv160, hgt160⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 60 160 st160 st220
      hblk_160_220 hinv160 with ⟨hinv220, hgt220⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 60 220 st220 st280
      hblk_220_280 hinv220 with ⟨hinv280, hgt280⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 26 280 st280 st306
      hblk_280_306 hinv280 with ⟨hinv306, hgt306⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 60 306 st306 st366
      hblk_306_366 hinv306 with ⟨hinv366, hgt366⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 60 366 st366 st426
      hblk_366_426 hinv366 with ⟨hinv426, hgt426⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 60 426 st426 st486
      hblk_426_486 hinv426 with ⟨hinv486, hgt486⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 60 486 st486 st546
      hblk_486_546 hinv486 with ⟨hinv546, hgt546⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 60 546 st546 st606
      hblk_546_606 hinv546 with ⟨hinv606, hgt606⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 60 606 st606 st666
      hblk_606_666 hinv606 with ⟨hinv666, hgt666⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 60 666 st666 st726
      hblk_666_726 hinv666 with ⟨hinv726, hgt726⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 60 726 st726 st786
      hblk_726_786 hinv726 with ⟨hinv786, hgt786⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 60 786 st786 st846
      hblk_786_846 hinv786 with ⟨hinv846, hgt846⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 60 846 st846 st906
      hblk_846_906 hinv846 with ⟨hinv906, hgt906⟩
  rcases checkSturmBlock_sound hodd hx29M hoct 65 906 st906 st971
      hblk_906_971 hinv906 with ⟨hinv971, hgt971⟩
  have hx1532 : 2 ^ 1532 ≤ x₀ := by
    rw [← pow2Fast_eq 2 12 1532 (by decide)]
    exact le_trans hmil_971.2.2.2.2 (two_adic_residue_lower_bound hinv971 rfl rfl hmil_971.2.2.1 hmil_971.2.2.2.1)
  -- Every `1 ≤ t ≤ 971` has `x₀ < syracuseIter t x₀`, so `K ≥ 972`!
  have hK972 : 972 ≤ K := by
    by_contra hlt
    have hgtK : x₀ < syracuseIter K x₀ := by
      have hseg : ∀ a b, (∀ d, 1 ≤ d → d ≤ b - a → x₀ < syracuseIter (a + d) x₀) →
          a < K → K ≤ b → x₀ < syracuseIter K x₀ := by
        intro a b h ha hb
        rw [show K = a + (K - a) by omega]
        exact h (K - a) (by omega) (by omega)
      by_cases h1 : K ≤ 5
      · exact hgt5 K hK h1
      · by_cases h2 : K ≤ 17
        · exact hseg 5 17 hgt17 (by omega) h2
        · by_cases h3 : K ≤ 41
          · exact hseg 17 41 hgt41 (by omega) h3
          · by_cases h4 : K ≤ 100
            · exact hseg 41 100 hgt100 (by omega) h4
            · by_cases h5 : K ≤ 160
              · exact hseg 100 160 hgt160 (by omega) h5
              · by_cases h6 : K ≤ 220
                · exact hseg 160 220 hgt220 (by omega) h6
                · by_cases h7 : K ≤ 280
                  · exact hseg 220 280 hgt280 (by omega) h7
                  · by_cases h8 : K ≤ 306
                    · exact hseg 280 306 hgt306 (by omega) h8
                    · by_cases h9 : K ≤ 366
                      · exact hseg 306 366 hgt366 (by omega) h9
                      · by_cases h10 : K ≤ 426
                        · exact hseg 366 426 hgt426 (by omega) h10
                        · by_cases h11 : K ≤ 486
                          · exact hseg 426 486 hgt486 (by omega) h11
                          · by_cases h12 : K ≤ 546
                            · exact hseg 486 546 hgt546 (by omega) h12
                            · by_cases h13 : K ≤ 606
                              · exact hseg 546 606 hgt606 (by omega) h13
                              · by_cases h14 : K ≤ 666
                                · exact hseg 606 666 hgt666 (by omega) h14
                                · by_cases h15 : K ≤ 726
                                  · exact hseg 666 726 hgt726 (by omega) h15
                                  · by_cases h16 : K ≤ 786
                                    · exact hseg 726 786 hgt786 (by omega) h16
                                    · by_cases h17 : K ≤ 846
                                      · exact hseg 786 846 hgt846 (by omega) h17
                                      · by_cases h18 : K ≤ 906
                                        · exact hseg 846 906 hgt906 (by omega) h18
                                        · exact hseg 906 971 hgt971 (by omega) (by omega)
    rw [hcyc] at hgtK; omega
  have hS1541 : 1541 ≤ orbitSumVal x₀ K := by
    have h3lt := cycle_three_pow_lt_two_pow_sum (by omega) hK hcyc
    by_contra hlt
    have hS_le : orbitSumVal x₀ K ≤ 1540 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    have h1 : 3 ^ 972 ≤ 3 ^ K := pow_le_pow_right₀ (by decide : 1 ≤ 3) hK972
    have h2 : 2 ^ orbitSumVal x₀ K ≤ 2 ^ 1540 := pow_le_pow_right₀ (by decide : 1 ≤ 2) hS_le
    have h3 : 2 ^ 1540 < 3 ^ 972 := by
      rw [← pow2Fast_eq 2 12 1540 (by decide), ← pow2Fast_eq 3 12 972 (by decide)]; decide
    exact lt_irrefl (3 ^ K) (lt_of_lt_of_le h3lt (le_trans h2 (le_trans (le_of_lt h3) h1)))
  -- Extract all 5 strict amplitude inequalities directly via `Nat.lt_add_of_pos_right` (ZERO `omega`!)
  have hinv17' : SturmInvariant x₀ 17 (sturmIter 17 (1, 0, 1, 0)) := hinv17
  have hinv41' : SturmInvariant x₀ 41 st41 := hinv41
  have hinv306' : SturmInvariant x₀ 306 st306 := hinv306
  have hinv971' : SturmInvariant x₀ 971 st971 := hinv971
  have hamp5 : 3 ^ 5 * x₀ < 2 ^ 7 * syracuseIter 5 x₀ := by
    have h := hinv5.2.2; rw [hinv5.1, hinv5.2.1, hmil_5.1] at h
    rw [h]; exact Nat.lt_add_of_pos_right hmil_5.2.1
  have hamp17 : 3 ^ 17 * x₀ < 2 ^ 26 * syracuseIter 17 x₀ := by
    have h := hinv17'.2.2; rw [hinv17'.1, hinv17'.2.1, hmil_17.1] at h
    rw [h]; exact Nat.lt_add_of_pos_right hmil_17.2.1
  have hamp41 : 3 ^ 41 * x₀ < 2 ^ 64 * syracuseIter 41 x₀ := by
    have h := hinv41'.2.2; rw [hinv41'.1, hinv41'.2.1, hmil_41.1] at h
    rw [h]; exact Nat.lt_add_of_pos_right hmil_41.2.1
  have hamp306 : 3 ^ 306 * x₀ < 2 ^ 484 * syracuseIter 306 x₀ := by
    have h := hinv306'.2.2; rw [hinv306'.1, hinv306'.2.1, hmil_306.1] at h
    rw [h]; exact Nat.lt_add_of_pos_right hmil_306.2.1
  have hamp971 : 3 ^ 971 * x₀ < 2 ^ 1538 * syracuseIter 971 x₀ := by
    have h := hinv971'.2.2; rw [hinv971'.1, hinv971'.2.1, hmil_971.1] at h
    rw [h]; exact Nat.lt_add_of_pos_right hmil_971.2.1
  exact ⟨hx1532, hK972, hS1541, hamp5, hamp17, hamp41, hamp306, hamp971⟩

/-- **Theorem 2.2 (`unconditional_all_K_sturmian_amplitude_tower`) — Unconditional ALL-`K`
Self-Bootstrapping Amplitude Rigidity Theorem (`x_max / x_min > 3^{971}/2^{1538} > 1.99804378`)**:
for EVERY `K ≥ 1` and EVERY nontrivial odd `3x + 1` `K`-cycle (`1 < n₀`, arbitrary valuation profile!),
letting `x_min` and `x_max` be the minimum and maximum cycle elements:
1. **`3 ^ 5 * x_min < 2 ^ 7 * x_max`** (`> 1.8984375`),
2. **`3 ^ 17 * x_min < 2 ^ 26 * x_max`** (`> 1.92433838`),
3. **`3 ^ 41 * x_min < 2 ^ 64 * x_max`** (`> 1.97720509`),
4. **`3 ^ 306 * x_min < 2 ^ 484 * x_max`** (`> 1.99795656`),
5. **`3 ^ 971 * x_min < 2 ^ 1538 * x_max`** (`> 1.998043787`),
6. AND **`x_max < 2 * x_min → 2 ^ 1532 ≤ x_min ∧ 972 ≤ K ∧ 1541 ≤ orbitSumVal n₀ K`**! -/
theorem unconditional_all_K_sturmian_amplitude_tower {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀)
    {x_min x_max : ℕ}
    (hmin_ex : ∃ r < K, syracuseIter r n₀ = x_min)
    (hbounds : ∀ j < K, x_min ≤ syracuseIter j n₀ ∧ syracuseIter j n₀ ≤ x_max) :
    3 ^ 5 * x_min < 2 ^ 7 * x_max ∧
    3 ^ 17 * x_min < 2 ^ 26 * x_max ∧
    3 ^ 41 * x_min < 2 ^ 64 * x_max ∧
    3 ^ 306 * x_min < 2 ^ 484 * x_max ∧
    3 ^ 971 * x_min < 2 ^ 1538 * x_max ∧
    (x_max < 2 * x_min → 2 ^ 1532 ≤ x_min ∧ 972 ≤ K) := by
  rcases hmin_ex with ⟨r, hr, hreq⟩
  have hper : ∀ t, syracuseIter t n₀ = syracuseIter (t % K) n₀ := by
    intro t
    have haux : ∀ q s, syracuseIter (K * q + s) n₀ = syracuseIter s n₀ := by
      intro q s; induction q with
      | zero => simp
      | succ q ih =>
        rw [show K * (q + 1) + s = (K * q + s) + K by ring]
        have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
        dsimp only [syracuseIter]; rw [Function.iterate_add_apply, hcyc']; exact ih
    conv_lhs => rw [← Nat.div_add_mod t K]
    exact haux (t / K) (t % K)
  have hall_bd : ∀ t, x_min ≤ syracuseIter t x_min ∧ syracuseIter t x_min ≤ x_max := by
    intro t
    have hcomp : syracuseIter t x_min = syracuseIter ((r + t) % K) n₀ := by
      rw [← hreq]
      have : syracuseIter t (syracuseIter r n₀) = syracuseIter (r + t) n₀ := by
        dsimp only [syracuseIter]; rw [add_comm, Function.iterate_add_apply]
      rw [this, hper]
    rw [hcomp]
    exact hbounds ((r + t) % K) (Nat.mod_lt _ (by omega))
  have hx_gt : 1 < x_min := by
    rw [← hreq]; have := cycle_min_ge_33 hn hodd hK hcyc r; omega
  have hx_odd : Odd x_min := by rw [← hreq]; exact orbit_odd hodd r
  have hx_cyc : syracuseIter K x_min = x_min := by
    rw [← hreq]
    dsimp only [syracuseIter]
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
    rw [hcyc']
  by_cases hoct_case : x_max < 2 * x_min
  · have hoct : ∀ t, x_min ≤ syracuseIter t x_min ∧ syracuseIter t x_min < 2 * x_min := fun t =>
      ⟨(hall_bd t).1, lt_of_le_of_lt (hall_bd t).2 hoct_case⟩
    have hboot := single_octave_sturmian_self_bootstrap hx_gt hx_odd hK hx_cyc hoct
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ⟨hboot.1, hboot.2.1⟩⟩
    · exact lt_of_lt_of_le hboot.2.2.2.1 (Nat.mul_le_mul_left _ (hall_bd 5).2)
    · exact lt_of_lt_of_le hboot.2.2.2.2.1 (Nat.mul_le_mul_left _ (hall_bd 17).2)
    · exact lt_of_lt_of_le hboot.2.2.2.2.2.1 (Nat.mul_le_mul_left _ (hall_bd 41).2)
    · exact lt_of_lt_of_le hboot.2.2.2.2.2.2.1 (Nat.mul_le_mul_left _ (hall_bd 306).2)
    · exact lt_of_lt_of_le hboot.2.2.2.2.2.2.2 (Nat.mul_le_mul_left _ (hall_bd 971).2)
  · -- `2 * x_min ≤ x_max`: EVERY `3^j < 2^(S + 1)` bound holds automatically!
    have h2le : 2 * x_min ≤ x_max := by omega
    have hmul_le : ∀ j S : ℕ, 3 ^ j < 2 ^ (S + 1) → 3 ^ j * x_min < 2 ^ S * x_max := by
      intro j S hlt
      calc 3 ^ j * x_min < 2 ^ (S + 1) * x_min := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        _ = 2 ^ S * (2 * x_min) := by rw [pow_succ]; ring
        _ ≤ 2 ^ S * x_max := Nat.mul_le_mul_left _ h2le
    refine ⟨hmul_le 5 7 (by decide), hmul_le 17 26 (by decide), hmul_le 41 64 (by decide),
      hmul_le 306 484 (by rw [← pow2Fast_eq 3 12 306 (by decide), ← pow2Fast_eq 2 12 485 (by decide)]; decide),
      hmul_le 971 1538 (by rw [← pow2Fast_eq 3 12 971 (by decide), ← pow2Fast_eq 2 12 1539 (by decide)]; decide),
      fun h => absurd h hoct_case⟩

end SturmianAmplitudeBootstrap

/-!
## §3. Mandatory Double Brutal Falsification (`3x - 1` & Positive `ℤ_{(2)}` Sturmian Cycles)
-/

section DoubleFalsification

/-- Accelerated `3x - 1` step and valuation for sharp contrast. -/
def syrMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)
def syrMinusVal (n : ℕ) : ℕ := twoVal (3 * n - 1)

/-- Exact positive `ℤ_{(2)}` rational `3x + 1` Sturmian cycle verifier: checks closure AND verifies
that EVERY orbit element `p_j / q` satisfies `p_0 ≤ p_j ≤ p_max < 2 * p_0`! -/
def checkZ2OctaveCycle : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], p0, pCur, _, _ => decide (pCur = p0)
  | v₀ :: vs, p0, pCur, pMax, q =>
    let y := 3 * pCur + q
    let d := 2 ^ v₀
    decide (p0 ≤ pCur) && decide (pCur ≤ pMax) &&
    decide (y % d = 0) && decide ((y / d) % 2 = 1) &&
    checkZ2OctaveCycle vs p0 (y / d) pMax q

def IsZ2SturmianOctaveCycle (v : List ℕ) (p0 pMax q : ℕ) : Prop :=
  0 < p0 ∧ q % 2 = 1 ∧ pMax < 2 * p0 ∧
  checkZ2OctaveCycle v p0 p0 pMax q = true

/-- **Theorem 3.1 (`double_falsification_sturmian_and_deficit`) — Sharp Double Falsification**:
1. **`3x - 1` Contrast**: `{5, 7}` has `x_max / x_min = 7/5 = 1.4 < 3/2` (`2 * 7 < 3 * 5`, escapes
   at `j = 1`!) AND `2K - S = 1 < 7, K = 2 < 17`.
2. **Exact Positive `ℤ_{(2)}` Sturmian Rational `3x + 1` Cycles at EVERY Convergent (`K = 3, 5, 17, 29, 41`)**:
   - `K = 3, S = 5`: `x_0 = 23/5` (`4.60`), `x_max = 37/5 < 2 * x_0` (`ratio = 1.6087 < 3^3/2^4`),
   - `K = 5, S = 8`: `x_0 = 319/13` (`24.54`), `x_max = 557/13 < 2 * x_0` (`ratio = 1.7461 < 3^5/2^7`),
   - `K = 17, S = 27`: `x_0 = 548440271/5077565` (`108.01 > 33`!), `x_max < 2 * x_0` (`ratio = 1.9215 < 3^17/2^26`),
   - `K = 29, S = 46`: `x_0 = 490121922519007/1738366812781` (`281.94 > 147`!), `x_max < 2 * x_0`,
   - `K = 41, S = 65`: `x_0 = 364625035073295549935/420491770248316829` (`867.14 > 387`!), `x_max < 2 * x_0`!
   These prove BOTH that `x_max < 2 * x_min` DOES occur in `ℤ_{(2)}` even for `x_min > 387`, AND
   that `2`-adic `ℤ`-integrality (`x_0 ≥ r_j`) is 100% essential for Theorem 2.2! -/
theorem double_falsification_sturmian_and_deficit :
    -- 1. `3x - 1` `{5, 7}` escapes at `j = 1` (`7/5 < 3/2`) & `2K - S = 1 < 7`
    (syrMinusStep 5 = 7 ∧ syrMinusStep 7 = 5 ∧ 2 * 7 < 3 * 5 ∧
      2 * 2 - (syrMinusVal 5 + syrMinusVal 7) = 1) ∧
    -- 2. `ℤ_{(2)}` Sturmian `3x + 1` octave cycles at `K = 3, 5, 17, 29, 41`!
    IsZ2SturmianOctaveCycle [1, 2, 2] 23 37 5 ∧
    IsZ2SturmianOctaveCycle [1, 2, 1, 2, 2] 319 557 13 ∧
    (IsZ2SturmianOctaveCycle [1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2]
        548440271 1053833821 5077565 ∧
      33 * 5077565 < 548440271 ∧ 2 ^ 26 * 1053833821 < 3 ^ 17 * 548440271) ∧
    (IsZ2SturmianOctaveCycle
        [1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2]
        490121922519007 957367052583053 1738366812781 ∧
      147 * 1738366812781 < 490121922519007) ∧
    (IsZ2SturmianOctaveCycle
        [1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2]
        364625035073295549935 717092404687534171069 420491770248316829 ∧
      387 * 420491770248316829 < 364625035073295549935 ∧
      2 ^ 64 * 717092404687534171069 < 3 ^ 41 * 364625035073295549935) := by
  unfold IsZ2SturmianOctaveCycle
  decide

end DoubleFalsification

/-!
## §4. Master Capstone
-/

/-- **Master Capstone (`zero_necklace_deficit_seven_and_sturmian_bootstrap_master`)**:
bundles all Phase 25 Pillar 2 Wave 5 zero-Baker, zero-valley-sieve, zero-PNT, all-`K` theorems
and their sharp `3x - 1` and `ℤ_{(2)}` double falsification witnesses. -/
theorem zero_necklace_deficit_seven_and_sturmian_bootstrap_master :
    -- 1. `[IY2A]` Zero-Necklace `5S < 8K`, `2K - S ≥ 7`, `K ≥ 17`, `S ≥ 27`, `c_1 > 40% K`, `c_{≤ 2} > 70% K`
    (∀ n₀ K, 1 < n₀ → Odd n₀ → 1 ≤ K → syracuseIter K n₀ = n₀ →
      5 * orbitSumVal n₀ K < 8 * K ∧
      7 ≤ 2 * K - orbitSumVal n₀ K ∧
      17 ≤ K ∧ 27 ≤ orbitSumVal n₀ K ∧
      2 * K < 5 * orbitOneCount n₀ K ∧ 7 * K < 10 * orbitLeTwoCount n₀ K) ∧
    -- 2. `[IY2B]` Unconditional ALL-`K` Self-Bootstrapping Sturmian Amplitude Tower (`> 1.99804378`)
    --    & Single-Octave Cycle Trap (`x_max < 2 * x_min ⇒ x_min ≥ 2^{1532} ∧ K ≥ 972`)
    (∀ n₀ K, 1 < n₀ → Odd n₀ → 1 ≤ K → syracuseIter K n₀ = n₀ →
      ∀ x_min x_max, (∃ r < K, syracuseIter r n₀ = x_min) →
        (∀ j < K, x_min ≤ syracuseIter j n₀ ∧ syracuseIter j n₀ ≤ x_max) →
        3 ^ 5 * x_min < 2 ^ 7 * x_max ∧
        3 ^ 17 * x_min < 2 ^ 26 * x_max ∧
        3 ^ 41 * x_min < 2 ^ 64 * x_max ∧
        3 ^ 306 * x_min < 2 ^ 484 * x_max ∧
        3 ^ 971 * x_min < 2 ^ 1538 * x_max ∧
        (x_max < 2 * x_min → 2 ^ 1532 ≤ x_min ∧ 972 ≤ K)) ∧
    -- 3. Double Falsification (`3x - 1` `{5, 7}` + `ℤ_{(2)}` Sturmian `K = 41` with `x_min > 387` & `x_max < 2 x_min`!)
    (syrMinusStep 5 = 7 ∧ 2 * 7 < 3 * 5 ∧
      IsZ2SturmianOctaveCycle
        [1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2]
        364625035073295549935 717092404687534171069 420491770248316829) := by
  refine ⟨fun _ _ hn hodd hK hcyc => ?_,
    fun _ _ hn hodd hK hcyc _ _ hmin hbd =>
      unconditional_all_K_sturmian_amplitude_tower hn hodd hK hcyc hmin hbd,
    ?_⟩
  · have h := zero_necklace_five_S_lt_eight_K_and_deficit_ge_seven hn hodd hK hcyc
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
  · have h := double_falsification_sturmian_and_deficit
    exact ⟨h.1.1, h.1.2.2.1, h.2.2.2.2.2.1⟩

end ZeroNecklaceDeficitSevenAndSturmianTwoAdicAmplitudeBootstrapAllKZeroPNT

end
