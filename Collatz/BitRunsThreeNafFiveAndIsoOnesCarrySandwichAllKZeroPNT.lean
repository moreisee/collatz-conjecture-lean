module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.BinaryCarryTransducer
public import Collatz.CollatzCarryMarkovAndPopcount
public import Collatz.SignedDigitGapDecouplingAndCarryBase3AllKObstructionsZeroPNT
public import Collatz.UnimodalTwoValuedMod48LiftingAndCarryVariationAllKZeroPNT
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Unconditional Zero-Sieve All-`K` `bitRuns1 ≤ 3` & `nafWeight ≤ 5` Cycle Elimination,
# Sharp `×3` Binary-Run / Signed-NAF Growth (`T_runs1*(1,2,3) = (2,4,6)`, `T_NAF*(4) = 6`),
# & Two-Sided `(count101, isoOnesHi)` Popcount-Carry Sandwich with Half-Cycle Density Floor

This standalone Phase 25 Pillar 2 Wave 3 pure-theory module establishes three orthogonal,
**100% unconditional, non-sieve, all-period (`∀ K ≥ 1`)** obstruction and rigidity frameworks
for `3x + 1` cycles and unbounded orbits, using **ZERO valley sieves**, **ZERO Baker / Rhin
linear-forms bounds**, **ZERO PNT**, **ZERO option overrides**, and strictly standard Lean
foundations (`{propext, Classical.choice, Quot.sound}`), with explicit `3x - 1` and `ℤ₂`
falsification contrasts throughout:

1. **§1. Direct `bitRuns1` Universal `ℤ`-Gap-Decoupling Engine, Sharp `T_runs1*(1,2,3) = (2,4,6)`,
   & Unconditional All-`K` `bitRuns1 ≤ 3` Elimination**:
   - Exact recurrence `bitRuns1 n = (if n % 4 = 1 then 1 else 0) + bitRuns1 (n / 2)`, exact
     positive-gap additivity `bitRuns1 (A + 2^s * B) = bitRuns1 A + bitRuns1 B` (`A < 2^(s - 1)`),
     exact negative-gap additivity `bitRuns1 (2^s * B - C) = bitRuns1 (2^s - C) + bitRuns1 (B - 1)`,
     stabilization `bitRuns1 (2^(s + 1) - C) = bitRuns1 (2^s - C)` (`≥ 2` for every odd `C ≥ 3`),
     and `bitRuns1 B ≤ bitRuns1 (B - 1) + 1` for odd `B`.
   - **Exact Sharp `×3` Binary-Run Growth**:
     * `sharp_mul_three_pow_bitRuns1_ge_two` (`T_runs1*(1) = 2`, 5-line analytic proof, sharp at `B = 1`),
     * `sharp_mul_three_pow_bitRuns1_ge_three` (`T_runs1*(2) = 4`, sharp at `B = 1`),
     * `sharp_mul_three_pow_bitRuns1_ge_four` (`T_runs1*(3) = 6`, sharp at `B = 1`).
   - **Orbit Bottom-Gap Reduction + `626`-Node Signed-Decoupling Certificate**:
     * `every_odd_escapes_bitRuns1_le_three`: EVERY odd `n > 1` reaches `1` or hits `bitRuns1 ≥ 4`!
     * **`no_nontrivial_cycle_bitRuns1_le_three`**: EVERY nontrivial `3x + 1` cycle (`∀ K ≥ 1`)
       MUST reach **`bitRuns1 ≥ 4`** (`≥ 7` binary `0↔1` transitions, on unbounded popcount!)
       — strictly separating `3x + 1` from **BOTH** nontrivial `3x - 1` cycles `{5, 7}`
       (`max bitRuns1 = 2`) AND `{17, 25, 37, 55, 41, 61, 91}` (`max bitRuns1 = 3`)!

2. **§2. Exact Sharp `T_NAF*(4) = 6` & Unconditional All-`K` `nafWeight ≤ 5` Elimination**:
   - **`sharp_mul_three_pow_nafWeight_gt_four`** (`T_NAF*(4) = 6`, `930`-node certificate, sharp at
     `B = 1` where `nafWeight (3^5) = 4` and `nafWeight (3^6) = 5`):
     `∀ B ≥ 1, ∃ t ≤ 6, 5 ≤ nafWeight (3^t * B)`!
   - **Orbit Bottom-Gap Reduction + `3,915`-Node Sharded Signed-Decoupling Certificate**:
     * `every_odd_escapes_nafWeight_le_five`: EVERY odd `n > 1` reaches `1` or hits `nafWeight ≥ 6`!
     * **`no_nontrivial_cycle_nafWeight_le_five`** & **`no_nontrivial_cycle_popcount_le_five`**:
       EVERY nontrivial `3x + 1` cycle (`∀ K ≥ 1`) MUST reach **`nafWeight ≥ 6`** (beating BOTH
       `3x - 1` cycles `{5, 7}` [`≤ 2`] and `{17..91}` [`≤ 4`] by **2 full signed-NAF digits**,
       operating on unbounded popcount!).

3. **§3. Universal Two-Sided `(count101, isoOnesHi)` Popcount-Carry Sandwich, Dual All-`K` Cycle
   Total-Variation Law, & Top-Bit `11 → 10` Half-Cycle Density Floor (`K ≤ 2 ∑ isoOnesHi`)**:
   - Pointwise shifted carry lower bound `(n.testBit j).toNat ≤ (addCarryAt 1 n (j + 2)).val + isIsoOneHiAt n j`.
   - For EVERY odd `n : ℕ`: `popcount n + 1 ≤ addCarriesFull 1 n + isoOnesHi n` and
     `popcount (syracuseStep n) ≤ popcount n + isoOnesHi n` (sharp on the infinite family
     `spreadNum k = ∑_{j=0}^k 8^j` where `popcount (syr) = popcount + k = popcount + isoOnesHi`).
   - **Exact Two-Sided Popcount Sandwich**: for EVERY odd `n : ℕ`,
     `-(count101 n : ℤ) ≤ (popcount (syracuseStep n) : ℤ) - popcount n ≤ (isoOnesHi n : ℤ)`.
   - **Dual All-`K` Cycle Total-Variation Law**: for EVERY odd `3x + 1` `K`-cycle,
     `∑_{j < K} |(popcount n_{j+1} : ℤ) - popcount n_j| ≤ 2 * min (∑ count101 n_j) (∑ isoOnesHi n_j)`.
   - **Universal Top-Bit `11 → 10` Flip Law & Half-Cycle Density Floor**:
     for EVERY odd `n > 1`, `isoOnesHi n = 0 → 1 ≤ isoOnesHi (syracuseStep n)` (contrasted with
     `3x - 1` at `3 → 1` where BOTH have `isoOnesHi = 0`, and with `ℤ₂`'s `-1 = ...111₂`),
     forcing **`K ≤ 2 * ∑_{j < K} isoOnesHi (syracuseIter j n₀)`** on EVERY nontrivial `3x + 1`
     `K`-cycle (`∀ K ≥ 1`)!

4. **§4. Master Capstone**: `bitRuns3_naf5_and_isoOnes_sandwich_master`.
-/

@[expose] public section

open scoped BigOperators
open SignedDigitGapDecouplingAndCarryBase3AllKObstructionsZeroPNT
open UnimodalTwoValuedMod48LiftingAndCarryVariationAllKZeroPNT

namespace BitRunsThreeNafFiveAndIsoOnesCarrySandwichAllKZeroPNT

/-!
## §0. Exact Fast Kernel Helpers & Universal Orbit Bottom-Gap Reduction
-/

section FastKernelAndOrbitReduction

/-- Fast fuel-bounded `stripTwos` (`stripTwosFast f m = stripTwos m` whenever output is odd). -/
def stripTwosFast : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then stripTwosFast fuel (n / 2) else n

/-- Fast fuel-bounded `twoVal` (`twoValFast f m = twoVal m` whenever `stripTwosFast f m` is odd). -/
def twoValFast : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 0 then 1 + twoValFast fuel (n / 2) else 0

theorem stripTwosFast_and_twoValFast_sound :
    ∀ (f m : ℕ), 0 < m → stripTwosFast f m % 2 = 1 →
      stripTwosFast f m = stripTwos m ∧
      twoValFast f m = twoVal m ∧
      2 ^ twoValFast f m * stripTwosFast f m = m := by
  intro f
  induction f with
  | zero =>
    intro m _ hodd
    have hs : stripTwosFast 0 m = stripTwos m := (stripTwos_odd_self hodd).symm
    have hv : twoValFast 0 m = twoVal m := (twoVal_odd hodd).symm
    refine ⟨hs, hv, ?_⟩
    simp [twoValFast, stripTwosFast]
  | succ f ih =>
    intro m hm hodd
    simp only [stripTwosFast, twoValFast] at hodd ⊢
    split_ifs at hodd ⊢ with hev
    · rcases ih (m / 2) (by omega) hodd with ⟨hs, hv, hmul⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hs, stripTwos_even (by omega) hev]
      · rw [hv, twoVal_even (by omega) hev]; omega
      · rw [show 1 + twoValFast f (m / 2) = twoValFast f (m / 2) + 1 by omega, pow_succ',
            mul_assoc, hmul]
        omega
    · have hmod1 : m % 2 = 1 := by omega
      refine ⟨(stripTwos_odd_self hmod1).symm, (twoVal_odd hmod1).symm, by simp⟩

/-- Fast signed integer Syracuse step `(A', v)` with `2^v * A' = 3 * A + 1`. -/
def syrIntStepFast (A : ℤ) : ℤ × ℕ :=
  let x := 3 * A + 1
  let v := twoValFast 32 x.natAbs
  let q := stripTwosFast 32 x.natAbs
  (if 0 ≤ x then (q : ℤ) else -(q : ℤ), v)

theorem syrIntStepFast_sound {A : ℤ} (hAodd : A % 2 = 1)
    (hqodd : (syrIntStepFast A).1 % 2 = 1) :
    ((2 : ℤ) ^ (syrIntStepFast A).2) * (syrIntStepFast A).1 = 3 * A + 1 := by
  unfold syrIntStepFast at hqodd ⊢
  dsimp only at hqodd ⊢
  set x := 3 * A + 1
  have hxne : x ≠ 0 := by omega
  have hxpos : 0 < x.natAbs := Int.natAbs_pos.mpr hxne
  have hstrip_odd : stripTwosFast 32 x.natAbs % 2 = 1 := by
    split_ifs at hqodd <;> omega
  have hmul_nat := (stripTwosFast_and_twoValFast_sound 32 x.natAbs hxpos hstrip_odd).2.2
  have hmul_z : ((2 : ℤ) ^ twoValFast 32 x.natAbs) * (stripTwosFast 32 x.natAbs : ℤ) =
      (x.natAbs : ℤ) := by exact_mod_cast hmul_nat
  split_ifs with hnonneg
  · rw [hmul_z, Int.natAbs_of_nonneg hnonneg]
  · have hneg : x ≤ 0 := by omega
    rw [mul_neg, hmul_z]
    have hna : (x.natAbs : ℤ) = -x := Int.ofNat_natAbs_of_nonpos hneg
    omega

/-- **Theorem 0.1 (`syracuseStep_exact_signed_decouple`) — Exact Single-Step Signed Decoupling**:
if `(n : ℤ) = A + (2^s : ℤ) * B` with `A % 2 = 1`, `B % 2 = 1`, `A' := (syrIntStepFast A).1`,
`v := (syrIntStepFast A).2`, `A' % 2 = 1`, and **`v < s`**, then:
`(syracuseStep n : ℤ) = A' + (2 ^ (s - v) : ℤ) * (3 * B)`! -/
theorem syracuseStep_exact_signed_decouple {n B s : ℕ} {A : ℤ}
    (hAodd : A % 2 = 1) (hBodd : B % 2 = 1) (hn : (n : ℤ) = A + (2 ^ s : ℤ) * B)
    (hA'odd : (syrIntStepFast A).1 % 2 = 1) (hvlt : (syrIntStepFast A).2 < s) :
    (syracuseStep n : ℤ) =
      (syrIntStepFast A).1 + (2 ^ (s - (syrIntStepFast A).2) : ℤ) * (3 * B : ℕ) := by
  set A' := (syrIntStepFast A).1
  set v := (syrIntStepFast A).2
  have _ := hBodd
  have hstep := syrIntStepFast_sound hAodd hA'odd
  have hpow_split : (2 : ℤ) ^ s = (2 : ℤ) ^ v * (2 : ℤ) ^ (s - v) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hvlt)]
  set R : ℤ := A' + (2 ^ (s - v) : ℤ) * (3 * B : ℕ)
  have h3n1_z : ((3 * n + 1 : ℕ) : ℤ) = (2 : ℤ) ^ v * R := by
    push_cast
    rw [hn, show 3 * (A + 2 ^ s * (B : ℤ)) + 1 = (3 * A + 1) + 2 ^ s * (3 * (B : ℤ)) by ring,
        ← hstep, hpow_split]
    dsimp only [R]; push_cast; ring
  have hR_pos : 0 < R := by
    have h2v_pos : (0 : ℤ) < (2 : ℤ) ^ v := by positivity
    have h3n_pos : (0 : ℤ) < ((3 * n + 1 : ℕ) : ℤ) := by omega
    nlinarith
  have hR_odd : R.toNat % 2 = 1 := by
    have h2sv_even : (2 : ℤ) ∣ (2 : ℤ) ^ (s - v) := by
      rw [show s - v = (s - v - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
    rcases h2sv_even with ⟨u, hu⟩
    have hR_mod : R % 2 = 1 := by
      dsimp only [R]
      rw [hu, show 2 * u * ((3 * B : ℕ) : ℤ) = 2 * (u * ((3 * B : ℕ) : ℤ)) by ring]
      omega
    omega
  have h3n1_nat : 3 * n + 1 = 2 ^ v * R.toNat := by
    have hcast : ((3 * n + 1 : ℕ) : ℤ) = ((2 ^ v * R.toNat : ℕ) : ℤ) := by
      rw [h3n1_z]; push_cast; rw [Int.toNat_of_nonneg (le_of_lt hR_pos)]
    exact_mod_cast hcast
  have hstrip_pow : ∀ t u : ℕ, u % 2 = 1 → stripTwos (2 ^ t * u) = u := by
    intro t u hu
    induction t with
    | zero => rw [pow_zero, one_mul]; exact stripTwos_odd_self hu
    | succ t ih =>
      have hne : 2 * (2 ^ t * u) ≠ 0 := by
        have h2t : 0 < 2 ^ t := Nat.pow_pos (by decide)
        have hu1 : 0 < u := by omega
        exact (Nat.mul_pos (by decide) (Nat.mul_pos h2t hu1)).ne'
      rw [pow_succ', mul_assoc, stripTwos_even hne (Nat.mul_mod_right 2 _),
          Nat.mul_div_cancel_left _ (by decide), ih]
  have hsyr : syracuseStep n = R.toNat := by
    dsimp only [syracuseStep]
    rw [h3n1_nat, hstrip_pow v R.toNat hR_odd]
  rw [hsyr, Int.toNat_of_nonneg (le_of_lt hR_pos)]

/-- Helper: `syracuseStep (1 + 2^s * B) = 1 + 2^(s - 2) * (3 * B)` for `s ≥ 4`, `B` odd. -/
theorem syracuseStep_one_add_two_pow {s B : ℕ} (hs : 4 ≤ s) (hB : B % 2 = 1) :
    syracuseStep (1 + 2 ^ s * B) = 1 + 2 ^ (s - 2) * (3 * B) := by
  have h := syracuseStep_exact_signed_decouple (n := 1 + 2 ^ s * B) (A := 1) (B := B) (s := s)
    (by decide) hB (by push_cast; rfl) (by decide) (by simpa [syrIntStepFast, twoValFast] using (show 2 < s by omega))
  have h1 : (syrIntStepFast 1).1 = 1 := by decide
  have h2 : (syrIntStepFast 1).2 = 2 := by decide
  rw [h1, h2] at h
  exact_mod_cast h

/-- Helper: `syracuseStep (2^s * B - 1) = 2^(s - 1) * (3 * B) - 1` for `s ≥ 3`, `B` odd. -/
theorem syracuseStep_two_pow_sub_one {s B : ℕ} (hs : 3 ≤ s) (hB : B % 2 = 1) :
    syracuseStep (2 ^ s * B - 1) = 2 ^ (s - 1) * (3 * B) - 1 := by
  have hB1 : 1 ≤ B := by omega
  have h2s : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  have hge1 : 1 ≤ 2 ^ s * B := Nat.mul_le_mul h2s hB1
  have hge1' : 1 ≤ 2 ^ (s - 1) * (3 * B) :=
    Nat.mul_le_mul (Nat.one_le_pow (s - 1) 2 (by decide)) (show 1 ≤ 3 * B by omega)
  have hn : ((2 ^ s * B - 1 : ℕ) : ℤ) = (-1 : ℤ) + (2 ^ s : ℤ) * B := by
    zify [hge1]; ring
  have h := syracuseStep_exact_signed_decouple (n := 2 ^ s * B - 1) (A := -1) (B := B) (s := s)
    (by decide) hB hn (by decide) (by simpa [syrIntStepFast, twoValFast] using (show 1 < s by omega))
  have h1 : (syrIntStepFast (-1)).1 = -1 := by decide
  have h2 : (syrIntStepFast (-1)).2 = 1 := by decide
  rw [h1, h2] at h
  zify [hge1']
  push_cast at h ⊢
  linarith

/-- **Theorem 0.2 (`orbit_reduces_to_low_bottom_gap`) — Universal Orbit Bottom-Gap Reduction**:
for EVERY odd `n > 1`, there exists `t₀ : ℕ` such that `m := syracuseIter t₀ n` satisfies:
1. `Odd m` and `1 < m`, AND
2. EITHER `∃ s B, (s = 2 ∨ s = 3) ∧ B % 2 = 1 ∧ 1 ≤ B ∧ m = 1 + 2 ^ s * B`
   OR `∃ B, B % 2 = 1 ∧ 1 ≤ B ∧ m = 4 * B - 1`! -/
theorem orbit_reduces_to_low_bottom_gap {n : ℕ} (hodd : n % 2 = 1) (hgt : 1 < n) :
    ∃ t₀ : ℕ, 1 < syracuseIter t₀ n ∧ syracuseIter t₀ n % 2 = 1 ∧
      ((∃ s B : ℕ, (s = 2 ∨ s = 3) ∧ B % 2 = 1 ∧ 1 ≤ B ∧ syracuseIter t₀ n = 1 + 2 ^ s * B) ∨
       (∃ B : ℕ, B % 2 = 1 ∧ 1 ≤ B ∧ syracuseIter t₀ n = 4 * B - 1)) := by
  have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · -- Case `n % 4 = 1`: peel `n = 1 + 2^s * B` (`s ≥ 2`), reduce `s` by `2` per step!
    have hsub_pos : 0 < n - 1 := by omega
    set s := twoVal (n - 1)
    set B := stripTwos (n - 1)
    have hBodd : B % 2 = 1 := stripTwos_mod_two hsub_pos
    have hmul : 2 ^ s * B = n - 1 := twoVal_mul_stripTwos (n - 1)
    have hn_eq : n = 1 + 2 ^ s * B := by omega
    have hs2 : 2 ≤ s := by
      have h4dvd : 4 ∣ n - 1 := by omega
      have hne0 : n - 1 ≠ 0 := by omega
      have hdiv2_ne : (n - 1) / 2 ≠ 0 := by omega
      have hs_eq : s = twoVal ((n - 1) / 2 / 2) + 2 := by
        dsimp only [s]
        rw [twoVal_even hne0 (by omega), twoVal_even hdiv2_ne (by omega)]
      omega
    have hred : ∀ s' : ℕ, 2 ≤ s' → ∀ B' : ℕ, B' % 2 = 1 →
        ∃ t₀ : ℕ, 1 < syracuseIter t₀ (1 + 2 ^ s' * B') ∧
          syracuseIter t₀ (1 + 2 ^ s' * B') % 2 = 1 ∧
          ∃ s'' B'' : ℕ, (s'' = 2 ∨ s'' = 3) ∧ B'' % 2 = 1 ∧ 1 ≤ B'' ∧
            syracuseIter t₀ (1 + 2 ^ s' * B') = 1 + 2 ^ s'' * B'' := by
      intro s'
      induction s' using Nat.strong_induction_on with
      | _ s' ih =>
        intro hs' B' hB'
        by_cases hs4 : 4 ≤ s'
        · rcases ih (s' - 2) (by omega) (by omega) (3 * B') (by omega) with
            ⟨t', hgt', hodd', s'', B'', hs'', hB''o, hB''1, heq'⟩
          refine ⟨t' + 1, ?_, ?_, s'', B'', hs'', hB''o, hB''1, ?_⟩
          · rw [syracuseIter, Function.iterate_succ_apply, syracuseStep_one_add_two_pow hs4 hB']
            exact hgt'
          · rw [syracuseIter, Function.iterate_succ_apply, syracuseStep_one_add_two_pow hs4 hB']
            exact hodd'
          · rw [syracuseIter, Function.iterate_succ_apply, syracuseStep_one_add_two_pow hs4 hB']
            exact heq'
        · have hs23 : s' = 2 ∨ s' = 3 := by omega
          have h2pos : 4 ≤ 2 ^ s' := by
            rcases hs23 with rfl | rfl <;> norm_num
          have hB'1 : 1 ≤ B' := by omega
          have hgt1 : 1 < 1 + 2 ^ s' * B' := by
            have := Nat.mul_le_mul h2pos hB'1; omega
          have hodd1 : (1 + 2 ^ s' * B') % 2 = 1 := by
            rcases hs23 with rfl | rfl <;> omega
          exact ⟨0, by simpa [syracuseIter_zero] using hgt1,
            by simpa [syracuseIter_zero] using hodd1,
            s', B', hs23, hB', hB'1, by simp [syracuseIter_zero]⟩
    rcases hred s hs2 B hBodd with ⟨t₀, hgt', hodd', hrest⟩
    rw [hn_eq]
    exact ⟨t₀, hgt', hodd', Or.inl hrest⟩
  · -- Case `n % 4 = 3`: peel `n = 2^s * B - 1` (`s ≥ 2`), reduce `s` by `1` per step to `s = 2`!
    have hadd_pos : 0 < n + 1 := by omega
    set s := twoVal (n + 1)
    set B := stripTwos (n + 1)
    have hBodd : B % 2 = 1 := stripTwos_mod_two hadd_pos
    have hmul : 2 ^ s * B = n + 1 := twoVal_mul_stripTwos (n + 1)
    have hn_eq : n = 2 ^ s * B - 1 := by omega
    have hs2 : 2 ≤ s := by
      have hne0 : n + 1 ≠ 0 := by omega
      have hdiv2_ne : (n + 1) / 2 ≠ 0 := by omega
      have hs_eq : s = twoVal ((n + 1) / 2 / 2) + 2 := by
        dsimp only [s]
        rw [twoVal_even hne0 (by omega), twoVal_even hdiv2_ne (by omega)]
      omega
    have hred : ∀ s' : ℕ, 2 ≤ s' → ∀ B' : ℕ, B' % 2 = 1 →
        ∃ t₀ : ℕ, 1 < syracuseIter t₀ (2 ^ s' * B' - 1) ∧
          syracuseIter t₀ (2 ^ s' * B' - 1) % 2 = 1 ∧
          ∃ B'' : ℕ, B'' % 2 = 1 ∧ 1 ≤ B'' ∧
            syracuseIter t₀ (2 ^ s' * B' - 1) = 4 * B'' - 1 := by
      intro s'
      induction s' using Nat.strong_induction_on with
      | _ s' ih =>
        intro hs' B' hB'
        by_cases hs3 : 3 ≤ s'
        · rcases ih (s' - 1) (by omega) (by omega) (3 * B') (by omega) with
            ⟨t', hgt', hodd', B'', hB''o, hB''1, heq'⟩
          refine ⟨t' + 1, ?_, ?_, B'', hB''o, hB''1, ?_⟩
          · rw [syracuseIter, Function.iterate_succ_apply, syracuseStep_two_pow_sub_one hs3 hB']
            exact hgt'
          · rw [syracuseIter, Function.iterate_succ_apply, syracuseStep_two_pow_sub_one hs3 hB']
            exact hodd'
          · rw [syracuseIter, Function.iterate_succ_apply, syracuseStep_two_pow_sub_one hs3 hB']
            exact heq'
        · have hs_eq : s' = 2 := by omega
          subst hs_eq
          have hB'1 : 1 ≤ B' := by omega
          exact ⟨0, by simp [syracuseIter_zero]; omega,
            by simp [syracuseIter_zero]; omega,
            B', hB', hB'1, by simp [syracuseIter_zero]⟩
    rcases hred s hs2 B hBodd with ⟨t₀, hgt', hodd', hrest⟩
    rw [hn_eq]
    exact ⟨t₀, hgt', hodd', Or.inr hrest⟩

private theorem three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem testBit_log_two_self {n : ℕ} (hn : 0 < n) :
    n.testBit (Nat.log 2 n) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlo : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hhi : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hdiv : n / 2 ^ Nat.log 2 n = 1 := by
    have h1 : 1 ≤ n / 2 ^ Nat.log 2 n :=
      (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by simpa using hlo)
    have h2 : n / 2 ^ Nat.log 2 n < 2 :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by rw [pow_succ'] at hhi; omega)
    omega
  rw [hdiv]; decide

end FastKernelAndOrbitReduction

/-!
## §1. Direct `bitRuns1` Universal `ℤ`-Gap-Decoupling Engine, Sharp `T_runs1*(1,2,3) = (2,4,6)`,
## & Unconditional All-`K` `bitRuns1 ≤ 3` Elimination
-/

section BitRuns1EngineAndElimination

/-- Fast fuel-bounded binary `1`-runs counter matching `bitRuns1 n` for `n < 2 ^ f`. -/
def bitRuns1Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0
    else (if n % 4 = 1 then 1 else 0) + bitRuns1Aux fuel (n / 2)

/-- Exact binary `1`-runs recurrence:
`bitRuns1 n = (if n % 4 = 1 then 1 else 0) + bitRuns1 (n / 2)` for EVERY `n : ℕ`. -/
theorem bitRuns1_rec (n : ℕ) :
    bitRuns1 n = (if n % 4 = 1 then 1 else 0) + bitRuns1 (n / 2) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [bitRuns1_zero]
  · set f : ℕ → ℕ := fun j => if n.testBit j = true ∧ n.testBit (j + 1) = false then 1 else 0
    set g : ℕ → ℕ := fun j => if (n / 2).testBit j = true ∧ (n / 2).testBit (j + 1) = false then 1 else 0
    have hfg : ∀ j, f (j + 1) = g j := fun j => by
      dsimp only [f, g]
      rw [Nat.testBit_succ, Nat.testBit_succ]
    have hf0 : f 0 = if n % 4 = 1 then 1 else 0 := by
      dsimp only [f]
      rw [Nat.testBit_zero, Nat.testBit_succ, Nat.testBit_zero]
      have hmod : n % 4 < 4 := Nat.mod_lt n (by decide)
      have h1 : n % 2 = (n % 4) % 2 := by omega
      have h2 : n / 2 % 2 = n % 4 / 2 := by omega
      rw [h1, h2]
      set r := n % 4
      interval_cases r <;> decide
    have hf_zero : ∀ j, Nat.log 2 n + 1 ≤ j → f j = 0 := by
      intro j hj
      dsimp only [f]
      have hlt : n < 2 ^ j :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) n) (Nat.pow_le_pow_right (by decide) hj)
      have hfalse : n.testBit j = false := Nat.testBit_lt_two_pow hlt
      simp [hfalse]
    have hg_zero : ∀ j, Nat.log 2 (n / 2) + 1 ≤ j → g j = 0 := by
      intro j hj
      dsimp only [g]
      by_cases hd0 : n / 2 = 0
      · rw [hd0]; simp
      · have hlt : n / 2 < 2 ^ j :=
          lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) (n / 2))
            (Nat.pow_le_pow_right (by decide) hj)
        have hfalse : (n / 2).testBit j = false := Nat.testBit_lt_two_pow hlt
        simp [hfalse]
    have hlog_le : Nat.log 2 (n / 2) + 1 ≤ Nat.log 2 n + 1 := by
      exact Nat.add_le_add_right (Nat.log_mono_right (Nat.div_le_self n 2)) 1
    have hM_f : bitRuns1 n = ∑ j ∈ Finset.range (Nat.log 2 n + 2), f j := by
      unfold bitRuns1
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
      rw [Finset.mem_range] at hnot
      exact hf_zero j (by omega)
    have hM_g : bitRuns1 (n / 2) = ∑ j ∈ Finset.range (Nat.log 2 n + 1), g j := by
      unfold bitRuns1
      refine Finset.sum_subset (Finset.range_mono hlog_le) fun j _ hnot => ?_
      rw [Finset.mem_range] at hnot
      exact hg_zero j (by omega)
    rw [hM_f, Finset.sum_range_succ', hf0, hM_g]
    have hshift : ∑ j ∈ Finset.range (Nat.log 2 n + 1), f (j + 1) =
        ∑ j ∈ Finset.range (Nat.log 2 n + 1), g j :=
      Finset.sum_congr rfl fun j _ => hfg j
    rw [hshift, add_comm]

theorem bitRuns1Aux_eq_of_lt_two_pow :
    ∀ {f n : ℕ}, n < 2 ^ f → bitRuns1Aux f n = bitRuns1 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp [bitRuns1Aux, bitRuns1_zero]
  | succ f ih =>
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0; simp [bitRuns1Aux, bitRuns1_zero]
    · simp only [bitRuns1Aux, hn0, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ f := by rw [pow_succ'] at hn; omega
      rw [ih hhalf, ← bitRuns1_rec]

theorem bitRuns1_pos_iff {n : ℕ} : 0 < bitRuns1 n ↔ 0 < n := by
  constructor
  · intro h; by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, bitRuns1_zero] at h; omega
  · intro hpos
    have hlt : Nat.log 2 n < Nat.log 2 n + 1 := Nat.lt_succ_self _
    have htop1 : n.testBit (Nat.log 2 n) = true := testBit_log_two_self hpos
    have htop0 : n.testBit (Nat.log 2 n + 1) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_pow_succ_log_self (by decide) n)
    have hge : 1 ≤ bitRuns1 n := by
      unfold bitRuns1
      have hterm : (if n.testBit (Nat.log 2 n) = true ∧ n.testBit (Nat.log 2 n + 1) = false
          then 1 else 0) = 1 := by simp [htop1, htop0]
      calc 1 = (if n.testBit (Nat.log 2 n) = true ∧ n.testBit (Nat.log 2 n + 1) = false
                  then 1 else 0) := hterm.symm
        _ ≤ ∑ j ∈ Finset.range (Nat.log 2 n + 1),
              if n.testBit j = true ∧ n.testBit (j + 1) = false then 1 else 0 :=
            Finset.single_le_sum (f := fun j =>
              if n.testBit j = true ∧ n.testBit (j + 1) = false then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
    omega

theorem bitRuns1_one : bitRuns1 1 = 1 := by decide

theorem bitRuns1_two_pow_sub_one {a : ℕ} (ha : 1 ≤ a) : bitRuns1 (2 ^ a - 1) = 1 := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases ha0 : a = 0
    · subst ha0; decide
    · rw [bitRuns1_rec]
      have h4 : 4 ≤ 2 ^ (a + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmod4 : (2 ^ (a + 1) - 1) % 4 = 3 := by
        have hdvd : 4 ∣ 2 ^ (a + 1) :=
          dvd_trans (show 2 ^ 2 ∣ 2 ^ (a + 1) from Nat.pow_dvd_pow 2 (by omega)) (dvd_refl _)
        rcases hdvd with ⟨q, hq⟩; omega
      have hdiv : (2 ^ (a + 1) - 1) / 2 = 2 ^ a - 1 := by
        rw [pow_succ']
        have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
        omega
      rw [hmod4, hdiv, ih (by omega)]
      simp

/-- **Theorem 1.1 (`bitRuns1_add_two_pow_of_lt`) — Exact Positive-Gap `bitRuns1` Additivity**:
for EVERY `s ≥ 1`, `A < 2 ^ (s - 1)`, and `B : ℕ`,
`bitRuns1 (A + 2 ^ s * B) = bitRuns1 A + bitRuns1 B`! -/
theorem bitRuns1_add_two_pow_of_lt :
    ∀ {s A B : ℕ}, 1 ≤ s → A < 2 ^ (s - 1) →
      bitRuns1 (A + 2 ^ s * B) = bitRuns1 A + bitRuns1 B := by
  intro s
  induction s with
  | zero => intro _ _ hs; omega
  | succ s ih =>
    intro A B _ hA
    by_cases hs0 : s = 0
    · subst hs0
      have hA0 : A = 0 := by simp at hA; omega
      subst hA0
      simp [bitRuns1_zero, bitRuns1_two_mul]
    · rw [bitRuns1_rec (A + 2 ^ (s + 1) * B), bitRuns1_rec A]
      have h4dvd : 4 ∣ 2 ^ (s + 1) := Nat.pow_dvd_pow 2 (by omega : 2 ≤ s + 1)
      rcases h4dvd with ⟨q, hq⟩
      have hmod4 : (A + 2 ^ (s + 1) * B) % 4 = A % 4 := by
        rw [hq, show A + 4 * q * B = A + 4 * (q * B) by ring, Nat.add_mul_mod_self_left]
      have hdiv : (A + 2 ^ (s + 1) * B) / 2 = A / 2 + 2 ^ s * B := by
        rw [pow_succ', mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
      have hA_half : A / 2 < 2 ^ (s - 1) := by
        have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
        simp only [Nat.add_sub_cancel] at hA
        omega
      rw [hmod4, hdiv, ih (by omega) hA_half]
      omega

/-- **Theorem 1.2 (`bitRuns1_sub_one_ge_of_odd`)**:
for EVERY odd `B ≥ 1`, `bitRuns1 B ≤ bitRuns1 (B - 1) + 1`. -/
theorem bitRuns1_sub_one_ge_of_odd {B : ℕ} (hB : B % 2 = 1) :
    bitRuns1 B ≤ bitRuns1 (B - 1) + 1 := by
  rw [bitRuns1_rec B]
  have hsub : B - 1 = 2 * (B / 2) := by omega
  rw [hsub, bitRuns1_two_mul]
  split_ifs <;> omega

/-- **Theorem 1.3 (`bitRuns1_two_pow_sub_succ`) — Stabilization of `bitRuns1 (2^s - C)`**:
for EVERY `s ≥ 2` and `1 ≤ C < 2 ^ (s - 1)`, `bitRuns1 (2 ^ (s + 1) - C) = bitRuns1 (2 ^ s - C)`! -/
theorem bitRuns1_two_pow_sub_succ :
    ∀ {s C : ℕ}, 2 ≤ s → 1 ≤ C → C < 2 ^ (s - 1) →
      bitRuns1 (2 ^ (s + 1) - C) = bitRuns1 (2 ^ s - C) := by
  intro s
  induction s with
  | zero => intro _ hs; omega
  | succ s ih =>
    intro C hs hC1 hClt
    by_cases hs1 : s = 1
    · subst hs1
      have hC_eq : C = 1 := by norm_num at hClt; omega
      subst hC_eq; decide
    · have h4s : 4 ∣ 2 ^ (s + 1) := Nat.pow_dvd_pow 2 (by omega : 2 ≤ s + 1)
      have h4s1 : 4 ∣ 2 ^ (s + 2) := Nat.pow_dvd_pow 2 (by omega : 2 ≤ s + 2)
      have hle1 : C ≤ 2 ^ (s + 1) := by
        have : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simp only [Nat.add_sub_cancel] at hClt; omega
      have hle2 : C ≤ 2 ^ (s + 2) := by
        have : 2 ^ (s + 1) ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hmod4 : (2 ^ (s + 2) - C) % 4 = (2 ^ (s + 1) - C) % 4 := by
        rcases h4s with ⟨q1, hq1⟩
        rcases h4s1 with ⟨q2, hq2⟩
        omega
      rw [bitRuns1_rec (2 ^ (s + 2) - C), bitRuns1_rec (2 ^ (s + 1) - C), hmod4]
      by_cases hCev : C % 2 = 0
      · have hdiv1 : (2 ^ (s + 2) - C) / 2 = 2 ^ (s + 1) - C / 2 := by
          rw [pow_succ']; omega
        have hdiv2 : (2 ^ (s + 1) - C) / 2 = 2 ^ s - C / 2 := by
          rw [pow_succ']; omega
        have hC2_lt : C / 2 < 2 ^ (s - 1) := by
          have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
          simp only [Nat.add_sub_cancel] at hClt; omega
        rw [hdiv1, hdiv2, ih (by omega) (by omega) hC2_lt]
      · have hdiv1 : (2 ^ (s + 2) - C) / 2 = 2 ^ (s + 1) - (C / 2 + 1) := by
          rw [pow_succ']; omega
        have hdiv2 : (2 ^ (s + 1) - C) / 2 = 2 ^ s - (C / 2 + 1) := by
          rw [pow_succ']; omega
        have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
        simp only [Nat.add_sub_cancel] at hClt
        by_cases hC2_lt : C / 2 + 1 < 2 ^ (s - 1)
        · rw [hdiv1, hdiv2, ih (by omega) (by omega) hC2_lt]
        · have hC2_eq : C / 2 + 1 = 2 ^ (s - 1) := by omega
          rw [hdiv1, hdiv2, hC2_eq]
          have hL : 2 ^ (s + 1) - 2 ^ (s - 1) = 2 ^ (s - 1) * 3 := by
            have : 2 ^ (s + 1) = 4 * 2 ^ (s - 1) := by
              rw [show s + 1 = (s - 1) + 2 by omega, pow_add]; ring
            omega
          have hR : 2 ^ s - 2 ^ (s - 1) = 2 ^ (s - 1) * 1 := by omega
          rw [hL, hR, bitRuns1_two_pow_mul, bitRuns1_two_pow_mul,
              show bitRuns1 3 = 1 by decide, show bitRuns1 1 = 1 by decide]

/-- Constant negative-gap `bitRuns1` value `bitRuns1Neg C = bitRuns1 (2^(Nat.log 2 C + 2) - C)`. -/
def bitRuns1Neg (C : ℕ) : ℕ :=
  bitRuns1 (2 ^ (Nat.log 2 C + 2) - C)

theorem bitRuns1_two_pow_sub_eq_neg {s C : ℕ} (hC : 1 ≤ C) (hClt : C < 2 ^ (s - 1)) :
    bitRuns1 (2 ^ s - C) = bitRuns1Neg C := by
  have hlog_le : Nat.log 2 C + 2 ≤ s := by
    have hlt : Nat.log 2 C < s - 1 := Nat.log_lt_of_lt_pow (by omega) hClt
    omega
  set L := Nat.log 2 C + 2
  have hL2 : 2 ≤ L := by omega
  have hC_L : C < 2 ^ (L - 1) := by
    have : L - 1 = Nat.log 2 C + 1 := by omega
    rw [this]; exact Nat.lt_pow_succ_log_self (by decide) C
  have hstep : ∀ d : ℕ, bitRuns1 (2 ^ (L + d) - C) = bitRuns1 (2 ^ L - C) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [show L + (d + 1) = (L + d) + 1 by omega]
      have hC_Ld : C < 2 ^ (L + d - 1) :=
        lt_of_lt_of_le hC_L (Nat.pow_le_pow_right (by decide) (by omega))
      rw [bitRuns1_two_pow_sub_succ (by omega) hC hC_Ld, ih]
  have hs_eq : s = L + (s - L) := by omega
  rw [hs_eq, hstep (s - L)]
  rfl

/-- **Theorem 1.4 (`bitRuns1_two_pow_mul_sub_of_lt`) — Exact Negative-Gap `bitRuns1` Additivity**:
for EVERY odd `B ≥ 1`, `1 ≤ C < 2 ^ (s - 1)`,
`bitRuns1 (2 ^ s * B - C) = bitRuns1Neg C + bitRuns1 (B - 1)`! -/
theorem bitRuns1_two_pow_mul_sub_of_lt {s B C : ℕ} (hB : B % 2 = 1)
    (hC1 : 1 ≤ C) (hClt : C < 2 ^ (s - 1)) :
    bitRuns1 (2 ^ s * B - C) = bitRuns1Neg C + bitRuns1 (B - 1) := by
  have hB1 : 1 ≤ B := by omega
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have hs1 : s - 1 = 0 := by omega
    rw [hs1, pow_zero] at hClt; omega
  have hC_le_2s : C ≤ 2 ^ s := le_trans (le_of_lt hClt) (Nat.pow_le_pow_right (by decide) (by omega))
  have hsplit : 2 ^ s * B - C = (2 ^ s - C) + 2 ^ (s + 1) * (B / 2) := by
    have hB_eq : B = 2 * (B / 2) + 1 := by omega
    conv_lhs => rw [hB_eq, mul_add, mul_one, ← mul_assoc, show 2 ^ s * 2 = 2 ^ (s + 1) by rw [pow_succ]]
    omega
  have hlt_sub : 2 ^ s - C < 2 ^ ((s + 1) - 1) := by
    simp only [Nat.add_sub_cancel]; omega
  rw [hsplit, bitRuns1_add_two_pow_of_lt (by omega) hlt_sub, bitRuns1_two_pow_sub_eq_neg hC1 hClt]
  have hsub_eq : B - 1 = 2 * (B / 2) := by omega
  rw [hsub_eq, bitRuns1_two_mul]

/-- **Theorem 1.5 (`bitRuns1_two_pow_sub_ge_two_of_odd_ge_three`)**:
for EVERY odd `C ≥ 3`, `2 ≤ bitRuns1Neg C` (and `1 ≤ bitRuns1Neg C` for ALL `C ≥ 1`). -/
theorem bitRuns1Neg_pos {C : ℕ} (hC : 1 ≤ C) : 1 ≤ bitRuns1Neg C := by
  unfold bitRuns1Neg
  have hlt : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by decide) C
  have hlt2 : C < 2 ^ (Nat.log 2 C + 2) :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  exact bitRuns1_pos_iff.mpr (by have := hC; omega)

theorem bitRuns1Neg_ge_two_of_odd_ge_three {C : ℕ} (hCodd : C % 2 = 1) (hC3 : 3 ≤ C) :
    2 ≤ bitRuns1Neg C := by
  unfold bitRuns1Neg
  set L := Nat.log 2 C + 2
  set M := 2 ^ L - C
  have hlt1 : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by decide) C
  have hpowL : 2 ^ L = 2 * 2 ^ (Nat.log 2 C + 1) := by
    dsimp only [L]; rw [show Nat.log 2 C + 2 = (Nat.log 2 C + 1) + 1 by omega, pow_succ']
  have hM_lo : 2 ^ (L - 1) < M := by
    have : L - 1 = Nat.log 2 C + 1 := by omega
    rw [this]; omega
  have hM_hi : M < 2 ^ L - 1 := by omega
  have hM_log : Nat.log 2 M = L - 1 := by
    refine le_antisymm ?_ ?_
    · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) (by rw [show (L - 1).succ = L by omega]; omega))
    · exact Nat.le_log_of_pow_le (by decide) (le_of_lt hM_lo)
  have hM_bit0 : M.testBit 0 = true := by
    rw [Nat.testBit_zero]
    have h2L_ev : 2 ^ L % 2 = 0 := by omega
    have : M % 2 = 1 := by omega
    simp [this]
  have hM_top1 : M.testBit (L - 1) = true := by
    rw [← hM_log]; exact testBit_log_two_self (by omega)
  have hM_top0 : M.testBit L = false := Nat.testBit_lt_two_pow (by omega)
  -- Since `M < 2^L - 1`, some bit `< L - 1` of `M` is `false`!
  have hex_zero : ∃ j < L - 1, M.testBit j = false := by
    by_contra hall
    push Not at hall
    have hallL : ∀ j < L, M.testBit j = true := by
      intro j hj
      by_cases htop : j = L - 1
      · subst htop; exact hM_top1
      · have hne := hall j (by omega)
        cases h : M.testBit j
        · exact absurd h hne
        · rfl
    have heq : M = 2 ^ L - 1 := by
      refine Nat.eq_of_testBit_eq fun j => ?_
      by_cases hj : j < L
      · rw [hallL j hj, Nat.testBit_two_pow_sub_one]; simp [hj]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : M < 2 ^ L)
          (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_two_pow_sub_one]; simp [hj]
    omega
  -- Pick the smallest `j < L - 1` with `M.testBit j = false`; since `M.testBit 0 = true`, `j ≥ 1`
  -- and `M.testBit (j - 1) = true`, giving a `1 → 0` transition at `j - 1 < L - 1`!
  classical
  let k := Nat.find hex_zero
  have hk_spec : k < L - 1 ∧ M.testBit k = false := Nat.find_spec hex_zero
  have hk_pos : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by omega
    rw [hk0, hM_bit0] at hk_spec; exact absurd hk_spec.2 (by decide)
  have hk_prev : M.testBit (k - 1) = true := by
    have hlt : k - 1 < k := by omega
    have hnot := Nat.find_min hex_zero hlt
    push Not at hnot
    have hne := hnot (by omega)
    cases h : M.testBit (k - 1)
    · exact absurd h hne
    · rfl
  -- Two distinct indices `k - 1` and `L - 1` in `Finset.range (Nat.log 2 M + 1)` both contribute `1`!
  set f : ℕ → ℕ := fun j => if M.testBit j = true ∧ M.testBit (j + 1) = false then 1 else 0
  have hmem1 : k - 1 ∈ Finset.range (Nat.log 2 M + 1) := Finset.mem_range.mpr (by rw [hM_log]; omega)
  have hmem2 : L - 1 ∈ Finset.range (Nat.log 2 M + 1) := Finset.mem_range.mpr (by rw [hM_log]; omega)
  have hne : k - 1 ≠ L - 1 := by omega
  have hf1 : f (k - 1) = 1 := by
    dsimp only [f]
    have heq : k - 1 + 1 = k := by omega
    rw [heq, hk_prev, hk_spec.2]; decide
  have hf2 : f (L - 1) = 1 := by
    dsimp only [f]
    have heq : L - 1 + 1 = L := by omega
    rw [heq, hM_top1, hM_top0]; decide
  have hsub : ({k - 1, L - 1} : Finset ℕ) ⊆ Finset.range (Nat.log 2 M + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = f (k - 1) + f (L - 1) := by omega
    _ = ∑ j ∈ ({k - 1, L - 1} : Finset ℕ), f j := by rw [Finset.sum_pair hne]
    _ ≤ ∑ j ∈ Finset.range (Nat.log 2 M + 1), f j := Finset.sum_le_sum_of_subset hsub

/-! ### Exact Sharp `×3` Binary-Run Growth (`T_runs1*(1) = 2`, `T_runs1*(2) = 4`, `T_runs1*(3) = 6`) -/

/-- Classification of odd integers with `bitRuns1 n = 1`: `n = 2^a - 1` (`a ≥ 1`). -/
theorem eq_two_pow_sub_one_of_bitRuns1_eq_one {n : ℕ} (hodd : n % 2 = 1) (h1 : bitRuns1 n = 1) :
    ∃ a ≥ 1, n = 2 ^ a - 1 := by
  set a := twoVal (n + 1)
  set B := stripTwos (n + 1)
  have hBodd : B % 2 = 1 := stripTwos_mod_two (by omega)
  have hmul : 2 ^ a * B = n + 1 := twoVal_mul_stripTwos (n + 1)
  have ha1 : 1 ≤ a := by
    dsimp only [a]; rw [twoVal_even (by omega) (by omega)]; omega
  have hB1 : B = 1 := by
    by_contra hne
    have hB3 : 3 ≤ B := by omega
    have hsub : 0 < B - 1 := by omega
    have hsplit : n = (2 ^ a - 1) + 2 ^ (a + 1) * (B / 2) := by
      have hBeq : B = 2 * (B / 2) + 1 := by omega
      have hmul2 : 2 ^ a * B = 2 ^ a + 2 ^ (a + 1) * (B / 2) := by
        conv_lhs => rw [hBeq]
        rw [mul_add, mul_one, ← mul_assoc, show 2 ^ a * 2 = 2 ^ (a + 1) by rw [pow_succ]]
        exact Nat.add_comm _ _
      have h2a : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
      omega
    have hlt : 2 ^ a - 1 < 2 ^ ((a + 1) - 1) := by
      simp only [Nat.add_sub_cancel]; have := Nat.one_le_pow a 2 (by decide); omega
    have hadd := bitRuns1_add_two_pow_of_lt (s := a + 1) (A := 2 ^ a - 1) (B := B / 2)
      (by omega) hlt
    rw [← hsplit, bitRuns1_two_pow_sub_one ha1] at hadd
    have hpos : 1 ≤ bitRuns1 (B / 2) := bitRuns1_pos_iff.mpr (by omega)
    omega
  rw [hB1, mul_one] at hmul
  exact ⟨a, ha1, by omega⟩

/-- Classification of odd integers with `bitRuns1 n = 2`:
`n = (2^a - 1) + 2^(a + g) * (2^b - 1)` with `a, g, b ≥ 1`. -/
theorem eq_two_runs_of_bitRuns1_eq_two {n : ℕ} (hodd : n % 2 = 1) (h2 : bitRuns1 n = 2) :
    ∃ a g b : ℕ, 1 ≤ a ∧ 1 ≤ g ∧ 1 ≤ b ∧ n = (2 ^ a - 1) + 2 ^ (a + g) * (2 ^ b - 1) := by
  set a := twoVal (n + 1)
  set B := stripTwos (n + 1)
  have hBodd : B % 2 = 1 := stripTwos_mod_two (by omega)
  have hmul : 2 ^ a * B = n + 1 := twoVal_mul_stripTwos (n + 1)
  have ha1 : 1 ≤ a := by dsimp only [a]; rw [twoVal_even (by omega) (by omega)]; omega
  have hB3 : 3 ≤ B := by
    by_contra hlt
    have hB1 : B = 1 := by omega
    rw [hB1, mul_one] at hmul
    have hn : n = 2 ^ a - 1 := by omega
    rw [hn, bitRuns1_two_pow_sub_one ha1] at h2; omega
  have hBsub_pos : 0 < B - 1 := by omega
  set g := twoVal (B - 1)
  set Y := stripTwos (B - 1)
  have hYodd : Y % 2 = 1 := stripTwos_mod_two hBsub_pos
  have hYmul : 2 ^ g * Y = B - 1 := twoVal_mul_stripTwos (B - 1)
  have hg1 : 1 ≤ g := by dsimp only [g]; rw [twoVal_even (by omega) (by omega)]; omega
  have hn_eq : n = (2 ^ a - 1) + 2 ^ (a + g) * Y := by
    have h1 : 2 ^ a * B = 2 ^ a + 2 ^ (a + g) * Y := by
      have : B = 1 + 2 ^ g * Y := by omega
      rw [this, mul_add, mul_one, ← mul_assoc, ← pow_add]
    have h2a : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    omega
  have hlt : 2 ^ a - 1 < 2 ^ (a + g - 1) := by
    have : 2 ^ a ≤ 2 ^ (a + g - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    omega
  have hadd := bitRuns1_add_two_pow_of_lt (s := a + g) (A := 2 ^ a - 1) (B := Y) (by omega) hlt
  rw [← hn_eq, bitRuns1_two_pow_sub_one ha1] at hadd
  have hY1 : bitRuns1 Y = 1 := by omega
  rcases eq_two_pow_sub_one_of_bitRuns1_eq_one hYodd hY1 with ⟨b, hb1, hYeq⟩
  rw [hYeq] at hn_eq
  exact ⟨a, g, b, ha1, hg1, hb1, hn_eq⟩

/-- **Theorem 1.6 (`sharp_mul_three_pow_bitRuns1_ge_two`) — Exact Sharp `T_runs1*(1) = 2`**:
for EVERY `B ≥ 1`, `∃ t ≤ 2, 2 ≤ bitRuns1 (3 ^ t * B)` (5-line analytic proof, sharp at `B = 1`
since `bitRuns1 1 = bitRuns1 3 = 1` and `bitRuns1 9 = 2`)! -/
theorem sharp_mul_three_pow_bitRuns1_ge_two {B : ℕ} (hB : 1 ≤ B) :
    ∃ t ≤ 2, 2 ≤ bitRuns1 (3 ^ t * B) := by
  set B' := stripTwos B
  have hB_eq : 2 ^ twoVal B * B' = B := twoVal_mul_stripTwos B
  have hB'_odd : B' % 2 = 1 := stripTwos_mod_two hB
  have hred : ∀ t, bitRuns1 (3 ^ t * B) = bitRuns1 (3 ^ t * B') := fun t => by
    rw [← hB_eq, show 3 ^ t * (2 ^ twoVal B * B') = 2 ^ twoVal B * (3 ^ t * B') by ring,
        bitRuns1_two_pow_mul]
  by_cases h2 : 2 ≤ bitRuns1 B'
  · exact ⟨0, Nat.zero_le _, by rw [hred 0, pow_zero, one_mul]; exact h2⟩
  · have h1 : bitRuns1 B' = 1 := by
      have := bitRuns1_pos_iff.mpr (by omega : 0 < B'); omega
    rcases eq_two_pow_sub_one_of_bitRuns1_eq_one hB'_odd h1 with ⟨a, ha1, hBeq⟩
    by_cases ha3 : 3 ≤ a
    · -- `3 * (2^a - 1) = 2^a * 3 - 3`: negative-gap additivity gives `bitRuns1Neg 3 + bitRuns1 2 = 2 + 1 = 3 ≥ 2`!
      refine ⟨1, by omega, ?_⟩
      rw [hred 1, pow_one, hBeq]
      have hmul : 3 * (2 ^ a - 1) = 2 ^ a * 3 - 3 := by
        rw [Nat.mul_sub, mul_one, mul_comm]
      rw [hmul, bitRuns1_two_pow_mul_sub_of_lt (by decide) (by decide)
        (by calc 3 < 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega))]
      have hge2 := bitRuns1Neg_ge_two_of_odd_ge_three (by decide : 3 % 2 = 1) le_rfl
      omega
    · have ha12 : a = 1 ∨ a = 2 := by omega
      rcases ha12 with rfl | rfl
      · exact ⟨2, le_rfl, by rw [hred 2, hBeq]; decide⟩
      · exact ⟨1, by omega, by rw [hred 1, hBeq]; decide⟩

/-- Sound fast `bitRuns1` `×3` escape checker (`fuel = 32`, literal `4294967296 = 2^32`). -/
private def checkMul3RunsEsc (R : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < 4294967296) && decide (R + 1 ≤ bitRuns1Aux 32 x)
  | T + 1, x =>
    (decide (x < 4294967296) && decide (R + 1 ≤ bitRuns1Aux 32 x)) ||
    checkMul3RunsEsc R T (3 * x)

private theorem checkMul3RunsEsc_sound (R : ℕ) :
    ∀ (T x : ℕ), checkMul3RunsEsc R T x = true →
      ∃ t ≤ T, R + 1 ≤ bitRuns1 (3 ^ t * x) := by
  intro T
  induction T with
  | zero =>
    intro x h
    simp only [checkMul3RunsEsc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hlt : x < 2 ^ 32 := by norm_num; exact h.1
    exact ⟨0, le_rfl, by simpa [bitRuns1Aux_eq_of_lt_two_pow hlt] using h.2⟩
  | succ T ih =>
    intro x h
    simp only [checkMul3RunsEsc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hlt, hge⟩ | hrec
    · have hlt' : x < 2 ^ 32 := by norm_num; exact hlt
      exact ⟨0, Nat.zero_le _, by simpa [bitRuns1Aux_eq_of_lt_two_pow hlt'] using hge⟩
    · rcases ih (3 * x) hrec with ⟨t, ht, hgt⟩
      exact ⟨t + 1, by omega, by rwa [pow_succ, mul_assoc]⟩

/-- **Theorem 1.7 (`sharp_mul_three_pow_bitRuns1_ge_three`) — Exact Sharp `T_runs1*(2) = 4`**:
for EVERY `B ≥ 1`, `∃ t ≤ 4, 3 ≤ bitRuns1 (3 ^ t * B)` (only `56` bounded-gap cases; sharp at `B = 1`
since `bitRuns1 (3^3) = 2` and `bitRuns1 (3^4) = 3`)! -/
theorem sharp_mul_three_pow_bitRuns1_ge_three {B : ℕ} (hB : 1 ≤ B) :
    ∃ t ≤ 4, 3 ≤ bitRuns1 (3 ^ t * B) := by
  set B' := stripTwos B
  have hB_eq : 2 ^ twoVal B * B' = B := twoVal_mul_stripTwos B
  have hB'_odd : B' % 2 = 1 := stripTwos_mod_two hB
  have hred : ∀ t, bitRuns1 (3 ^ t * B) = bitRuns1 (3 ^ t * B') := fun t => by
    rw [← hB_eq, show 3 ^ t * (2 ^ twoVal B * B') = 2 ^ twoVal B * (3 ^ t * B') by ring,
        bitRuns1_two_pow_mul]
  by_cases h3 : 3 ≤ bitRuns1 B'
  · exact ⟨0, Nat.zero_le _, by rw [hred 0, pow_zero, one_mul]; exact h3⟩
  · have hpos : 1 ≤ bitRuns1 B' := bitRuns1_pos_iff.mpr (by omega)
    have hcase : bitRuns1 B' = 1 ∨ bitRuns1 B' = 2 := by omega
    rcases hcase with h1 | h2
    · rcases eq_two_pow_sub_one_of_bitRuns1_eq_one hB'_odd h1 with ⟨a, ha1, hBeq⟩
      by_cases ha6 : 6 ≤ a
      · -- At `t = 3`: `27 * (2^a - 1) = 2^a * 27 - 27`, `bitRuns1Neg 27 = 3`!
        refine ⟨3, by omega, ?_⟩
        rw [hred 3, hBeq]
        have hmul : 3 ^ 3 * (2 ^ a - 1) = 2 ^ a * 27 - 27 := by
          rw [Nat.mul_sub, mul_one, show 3 ^ 3 = 27 by norm_num, mul_comm]
        rw [hmul, bitRuns1_two_pow_mul_sub_of_lt (by decide) (by decide)
          (by calc 27 < 2 ^ 5 := by norm_num
                _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega))]
        have hneg27 : bitRuns1Neg 27 = 3 := by decide
        omega
      · have hchk : (List.range 5).all (fun k => checkMul3RunsEsc 2 4 (2 ^ (k + 1) - 1)) = true := by
          decide
        simp only [List.all_eq_true, List.mem_range] at hchk
        have hmem := hchk (a - 1) (by omega)
        rw [show a - 1 + 1 = a by omega] at hmem
        rcases checkMul3RunsEsc_sound 2 4 (2 ^ a - 1) hmem with ⟨t, ht, hge⟩
        exact ⟨t, ht, by rw [hred t, hBeq]; exact hge⟩
    · rcases eq_two_runs_of_bitRuns1_eq_two hB'_odd h2 with ⟨a, g, b, ha1, hg1, hb1, hBeq⟩
      by_cases ha6 : 6 ≤ a
      · -- Write `B' = 2^a * C - 1` (`C` odd); at `t = 3`, `bitRuns1Neg 27 = 3`!
        set C := 1 + 2 ^ g * (2 ^ b - 1)
        have hCodd : C % 2 = 1 := by
          dsimp only [C]
          have h2g : 2 ∣ 2 ^ g := by rw [show g = (g - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
          rcases h2g with ⟨u, hu⟩
          rw [hu, mul_assoc]; omega
        have hBeq' : B' = 2 ^ a * C - 1 := by
          dsimp only [C]
          have h2a : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
          rw [hBeq, mul_add, mul_one, ← mul_assoc, ← pow_add]; omega
        refine ⟨3, by omega, ?_⟩
        rw [hred 3, hBeq']
        have hmul : 3 ^ 3 * (2 ^ a * C - 1) = 2 ^ a * (27 * C) - 27 := by
          rw [Nat.mul_sub, mul_one, show 3 ^ 3 = 27 by norm_num,
              show 27 * (2 ^ a * C) = 2 ^ a * (27 * C) by ring]
        rw [hmul, bitRuns1_two_pow_mul_sub_of_lt (by omega) (by decide)
          (by calc 27 < 2 ^ 5 := by norm_num
                _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega))]
        have hneg27 : bitRuns1Neg 27 = 3 := by decide
        omega
      · -- Now `1 ≤ a ≤ 5`: if `9 * (2^a - 1) < 2^(a + g - 1)`, positive gap + `T_runs1*(1) = 2`!
        by_cases hg_big : 9 * (2 ^ a - 1) < 2 ^ (a + g - 1)
        · rcases sharp_mul_three_pow_bitRuns1_ge_two (B := 2 ^ b - 1)
            (by have : 2 ≤ 2 ^ b := by calc 2 = 2 ^ 1 := by norm_num
                                         _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
                omega) with ⟨t, ht, hgeY⟩
          refine ⟨t, by omega, ?_⟩
          rw [hred t, hBeq, mul_add, show 3 ^ t * (2 ^ (a + g) * (2 ^ b - 1)) =
              2 ^ (a + g) * (3 ^ t * (2 ^ b - 1)) by ring]
          have h3t_le : 3 ^ t ≤ 9 := by
            have : t ≤ 2 := ht; interval_cases t <;> norm_num
          have hltX : 3 ^ t * (2 ^ a - 1) < 2 ^ (a + g - 1) :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ h3t_le) hg_big
          rw [bitRuns1_add_two_pow_of_lt (by omega) hltX]
          have hXpos : 1 ≤ bitRuns1 (3 ^ t * (2 ^ a - 1)) :=
            bitRuns1_pos_iff.mpr (Nat.mul_pos (Nat.pow_pos (by decide))
              (by have : 2 ≤ 2 ^ a := by calc 2 = 2 ^ 1 := by norm_num
                                           _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
                  omega))
          omega
        · -- Now `a ≤ 5`, `a + g ≤ 10` (`9 * 31 = 279 < 512 = 2^9`): check `D = 2^(a+g) - (2^a - 1)`!
          set D := 2 ^ (a + g) - (2 ^ a - 1)
          have hD_odd : D % 2 = 1 := by
            dsimp only [D]
            have h2ag : 2 ∣ 2 ^ (a + g) := by
              rw [show a + g = (a + g - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
            have h2a : 2 ∣ 2 ^ a := by
              rw [show a = (a - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
            have h2a_ge2 : 2 ≤ 2 ^ a := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
            have hle : 2 ^ a ≤ 2 ^ (a + g) := Nat.pow_le_pow_right (by decide) (by omega)
            rcases h2ag with ⟨u, hu⟩; rcases h2a with ⟨v, hv⟩
            rw [hu] at hle ⊢; rw [hv] at hle h2a_ge2 ⊢; omega
          have hD_ge3 : 3 ≤ D := by
            have h1 : 2 * 2 ^ a ≤ 2 ^ (a + g) := by
              rw [pow_add, mul_comm (2 ^ a)]
              have : 2 ≤ 2 ^ g := by calc 2 = 2 ^ 1 := by norm_num
                                       _ ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hg1
              exact Nat.mul_le_mul_right (2 ^ a) this
            have h2a : 2 ≤ 2 ^ a := by calc 2 = 2 ^ 1 := by norm_num
                                         _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
            omega
          by_cases hb_big : 9 * D < 2 ^ (a + g + b - 1)
          · -- At `t = 2`: `9 * B' = 2^(a+g+b) * 9 - 9 * D`, `bitRuns1Neg (9*D) ≥ 2` and `bitRuns1 8 = 1`!
            refine ⟨2, by omega, ?_⟩
            rw [hred 2, hBeq]
            have hBeqD : (2 ^ a - 1) + 2 ^ (a + g) * (2 ^ b - 1) = 2 ^ (a + g + b) - D := by
              have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
              have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
              have hle : 2 ^ a - 1 ≤ 2 ^ (a + g) :=
                le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (by omega))
              have hleD : D ≤ 2 ^ (a + g + b) :=
                le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (by omega))
              dsimp only [D] at hleD ⊢
              zify [h1, h2b, hle, hleD]
              rw [pow_add]; ring
            rw [hBeqD]
            have hmul : 3 ^ 2 * (2 ^ (a + g + b) - D) = 2 ^ (a + g + b) * 9 - 9 * D := by
              rw [Nat.mul_sub, show 3 ^ 2 = 9 by norm_num, mul_comm 9 (2 ^ (a + g + b))]
            rw [hmul, bitRuns1_two_pow_mul_sub_of_lt (by decide) (by omega) hb_big]
            have hge2 := bitRuns1Neg_ge_two_of_odd_ge_three (C := 9 * D) (by omega) (by omega)
            have h8 : bitRuns1 (9 - 1) = 1 := by decide
            omega
          · -- Finite box `a ∈ 1..5, g ∈ 1..9, b ∈ 1..14` with `!(9*(2^a-1) < 2^(a+g-1))` and `!(9*D < 2^(a+g+b-1))` (`56` cases!)
            have hbox :
                (List.range 5).all (fun i =>
                  let a' := i + 1
                  (List.range 9).all (fun j =>
                    let g' := j + 1
                    let x1 := 2 ^ a' - 1
                    if 9 * x1 < 2 ^ (a' + g' - 1) then true
                    else
                      let d' := 2 ^ (a' + g') - x1
                      (List.range 14).all (fun l =>
                        let b' := l + 1
                        if 9 * d' < 2 ^ (a' + g' + b' - 1) then true
                        else checkMul3RunsEsc 2 4 (x1 + 2 ^ (a' + g') * (2 ^ b' - 1))))) = true := by
              decide
            have ha_lt : a - 1 < 5 := by omega
            have hg_lt : g - 1 < 9 := by
              by_contra hge
              have h2a_le : 2 ^ a - 1 ≤ 31 := by
                have : 2 ^ a ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega); omega
              have hpow : 512 ≤ 2 ^ (a + g - 1) := by
                calc 512 = 2 ^ 9 := by norm_num
                  _ ≤ 2 ^ (a + g - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have hb_lt : b - 1 < 14 := by
              by_contra hge
              have hpow : 16 * 2 ^ (a + g) ≤ 2 ^ (a + g + b - 1) := by
                have h1 : 16 * 2 ^ (a + g) = 2 ^ (a + g + 4) := by
                  rw [pow_add]; ring
                rw [h1]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have hD_le : D ≤ 2 ^ (a + g) := Nat.sub_le _ _
              omega
            simp only [List.all_eq_true, List.mem_range] at hbox
            have h1 := hbox (a - 1) ha_lt (g - 1) hg_lt
            rw [show a - 1 + 1 = a by omega, show g - 1 + 1 = g by omega] at h1
            simp only [hg_big, ↓reduceIte, List.all_eq_true, List.mem_range] at h1
            have h2 := h1 (b - 1) hb_lt
            rw [show b - 1 + 1 = b by omega] at h2
            simp only [show ¬(9 * (2 ^ (a + g) - (2 ^ a - 1)) < 2 ^ (a + g + b - 1)) from hb_big,
              ↓reduceIte] at h2
            rcases checkMul3RunsEsc_sound 2 4 _ h2 with ⟨t, ht, hge⟩
            exact ⟨t, ht, by rw [hred t, hBeq]; exact hge⟩

/-- Fast structural bit-length (`= Nat.log 2 C + 1` for `1 ≤ C < 2 ^ f`). -/
def bitLenAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else 1 + bitLenAux fuel (n / 2)

private theorem bitLenAux_eq_log_succ :
    ∀ {f C : ℕ}, 1 ≤ C → C < 2 ^ f → bitLenAux f C = Nat.log 2 C + 1 := by
  intro f
  induction f with
  | zero => intro C hC hlt; simp at hlt; omega
  | succ f ih =>
    intro C hC hlt
    unfold bitLenAux
    have hC0 : C ≠ 0 := by omega
    simp only [hC0, ↓reduceIte]
    by_cases hC1 : C = 1
    · subst hC1; cases f <;> simp [bitLenAux]
    · have hhalf_ge : 1 ≤ C / 2 := by omega
      have hhalf_lt : C / 2 < 2 ^ f := by rw [pow_succ'] at hlt; omega
      rw [ih hhalf_ge hhalf_lt]
      have hlog : Nat.log 2 C = Nat.log 2 (C / 2) + 1 := by
        refine le_antisymm ?_ ?_
        · apply Nat.le_of_lt_succ
          apply Nat.log_lt_of_lt_pow hC0
          have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (C / 2)
          rw [show (Nat.log 2 (C / 2) + 1).succ = (Nat.log 2 (C / 2) + 1) + 1 by rfl, pow_succ']
          omega
        · apply Nat.le_log_of_pow_le (by decide : 1 < 2)
          have h1 := Nat.pow_log_le_self 2 (by omega : C / 2 ≠ 0)
          rw [pow_succ']
          omega
      omega

/-- Fast structural checker for `bitRuns1Neg C` (zero `Nat.log` overhead inside `decide`!). -/
def bitRuns1NegFast (C : ℕ) : ℕ :=
  bitRuns1Aux 32 (2 ^ (bitLenAux 32 C + 1) - C)

theorem bitRuns1NegFast_eq {C : ℕ} (hC1 : 1 ≤ C) (hC : C < 2 ^ 30) :
    bitRuns1NegFast C = bitRuns1Neg C := by
  unfold bitRuns1NegFast bitRuns1Neg
  have hbl : bitLenAux 32 C = Nat.log 2 C + 1 :=
    bitLenAux_eq_log_succ hC1 (lt_trans hC (by norm_num))
  rw [hbl, show Nat.log 2 C + 1 + 1 = Nat.log 2 C + 2 by omega]
  refine bitRuns1Aux_eq_of_lt_two_pow ?_
  have hlog : Nat.log 2 C < 30 := Nat.log_lt_of_lt_pow (by omega) hC
  have hle : 2 ^ (Nat.log 2 C + 2) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Sharded finite-box verifier for `T_runs1*(3) = 6` (`bitRuns1 B' = 3`, `1 ≤ a' ≤ 5`). -/
private def checkBox3ForA (a' : ℕ) : Bool :=
  let x1 := 2 ^ a' - 1
  (List.range 12).all fun ig1 =>
    let g1' := ig1 + 1
    let p1' := a' + g1'
    if 81 * x1 < 2 ^ (p1' - 1) then true
    else
      let d1' := 2 ^ p1' - x1
      let limB := if 3 ≤ bitRuns1NegFast (27 * d1') then 27 * d1' else 81 * d1'
      (List.range 8).all fun ib =>
        let b' := ib + 1
        let q1' := p1' + b'
        if limB < 2 ^ (q1' - 1) then true
        else
          let x2 := x1 + 2 ^ p1' * (2 ^ b' - 1)
          let limG2 := if 3 ≤ bitRuns1Aux 32 (9 * x2) then 9 * x2
                       else if 3 ≤ bitRuns1Aux 32 (27 * x2) then 27 * x2
                       else 81 * x2
          (List.range 8).all fun ig2 =>
            let g2' := ig2 + 1
            let p2' := q1' + g2'
            if limG2 < 2 ^ (p2' - 1) then true
            else
              let d2' := 2 ^ p2' - x2
              (List.range 6).all fun ic =>
                let c' := ic + 1
                if 27 * d2' < 2 ^ (p2' + c' - 1) then true
                else checkMul3RunsEsc 3 6 (x2 + 2 ^ p2' * (2 ^ c' - 1))

private theorem hbox3_a1 : checkBox3ForA 1 = true := by decide
private theorem hbox3_a2 : checkBox3ForA 2 = true := by decide
private theorem hbox3_a3 : checkBox3ForA 3 = true := by decide
private theorem hbox3_a4 : checkBox3ForA 4 = true := by decide
private theorem hbox3_a5 : checkBox3ForA 5 = true := by decide

/-- Classification of odd integers with `bitRuns1 n = 3`:
`n = (2^a - 1) + 2^(a + g₁) * ((2^b - 1) + 2^(b + g₂) * (2^c - 1))` with `a, g₁, b, g₂, c ≥ 1`. -/
theorem eq_three_runs_of_bitRuns1_eq_three {n : ℕ} (hodd : n % 2 = 1) (h3 : bitRuns1 n = 3) :
    ∃ a g₁ b g₂ c : ℕ, 1 ≤ a ∧ 1 ≤ g₁ ∧ 1 ≤ b ∧ 1 ≤ g₂ ∧ 1 ≤ c ∧
      n = (2 ^ a - 1) + 2 ^ (a + g₁) * ((2 ^ b - 1) + 2 ^ (b + g₂) * (2 ^ c - 1)) := by
  set a := twoVal (n + 1)
  set B := stripTwos (n + 1)
  have hBodd : B % 2 = 1 := stripTwos_mod_two (by omega)
  have hmul : 2 ^ a * B = n + 1 := twoVal_mul_stripTwos (n + 1)
  have ha1 : 1 ≤ a := by dsimp only [a]; rw [twoVal_even (by omega) (by omega)]; omega
  have hB3 : 3 ≤ B := by
    by_contra hlt
    have hB1 : B = 1 := by omega
    rw [hB1, mul_one] at hmul
    have hn : n = 2 ^ a - 1 := by omega
    rw [hn, bitRuns1_two_pow_sub_one ha1] at h3; omega
  set g₁ := twoVal (B - 1)
  set Y := stripTwos (B - 1)
  have hYodd : Y % 2 = 1 := stripTwos_mod_two (by omega)
  have hYmul : 2 ^ g₁ * Y = B - 1 := twoVal_mul_stripTwos (B - 1)
  have hg1 : 1 ≤ g₁ := by dsimp only [g₁]; rw [twoVal_even (by omega) (by omega)]; omega
  have hn_eq : n = (2 ^ a - 1) + 2 ^ (a + g₁) * Y := by
    have h1 : 2 ^ a * B = 2 ^ a + 2 ^ (a + g₁) * Y := by
      have : B = 1 + 2 ^ g₁ * Y := by omega
      rw [this, mul_add, mul_one, ← mul_assoc, ← pow_add]
    have h2a : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    omega
  have hlt : 2 ^ a - 1 < 2 ^ (a + g₁ - 1) := by
    have : 2 ^ a ≤ 2 ^ (a + g₁ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    omega
  have hadd := bitRuns1_add_two_pow_of_lt (s := a + g₁) (A := 2 ^ a - 1) (B := Y) (by omega) hlt
  rw [← hn_eq, bitRuns1_two_pow_sub_one ha1] at hadd
  have hY2 : bitRuns1 Y = 2 := by omega
  rcases eq_two_runs_of_bitRuns1_eq_two hYodd hY2 with ⟨b, g₂, c, hb1, hg2, hc1, hYeq⟩
  rw [hYeq] at hn_eq
  exact ⟨a, g₁, b, g₂, c, ha1, hg1, hb1, hg2, hc1, hn_eq⟩

/-- **Theorem 1.8 (`sharp_mul_three_pow_bitRuns1_ge_four`) — Exact Sharp `T_runs1*(3) = 6`**:
for EVERY `B ≥ 1`, `∃ t ≤ 6, 4 ≤ bitRuns1 (3 ^ t * B)` (sharp at `B = 1` since `bitRuns1 (3^5) = 2`
and `bitRuns1 (3^6) = 4`)! -/
theorem sharp_mul_three_pow_bitRuns1_ge_four {B : ℕ} (hB : 1 ≤ B) :
    ∃ t ≤ 6, 4 ≤ bitRuns1 (3 ^ t * B) := by
  set B' := stripTwos B
  have hB_eq : 2 ^ twoVal B * B' = B := twoVal_mul_stripTwos B
  have hB'_odd : B' % 2 = 1 := stripTwos_mod_two hB
  have hred : ∀ t, bitRuns1 (3 ^ t * B) = bitRuns1 (3 ^ t * B') := fun t => by
    rw [← hB_eq, show 3 ^ t * (2 ^ twoVal B * B') = 2 ^ twoVal B * (3 ^ t * B') by ring,
        bitRuns1_two_pow_mul]
  by_cases h4 : 4 ≤ bitRuns1 B'
  · exact ⟨0, Nat.zero_le _, by rw [hred 0, pow_zero, one_mul]; exact h4⟩
  · -- Universal `a ≥ 6` killer: if `B' = 2^a * C - 1` (`a ≥ 6`, `C` odd), at `t = 3`:
    -- `27 * B' = 2^a * (27 * C) - 27`, `bitRuns1Neg 27 = 3` and `bitRuns1 (27 * C - 1) ≥ 1`, sum `≥ 4`!
    have hkill_a6 : ∀ a C : ℕ, 6 ≤ a → C % 2 = 1 → B' = 2 ^ a * C - 1 →
        ∃ t ≤ 6, 4 ≤ bitRuns1 (3 ^ t * B) := by
      intro a C ha6 hCodd hBeq
      refine ⟨3, by omega, ?_⟩
      rw [hred 3, hBeq]
      have hmul : 3 ^ 3 * (2 ^ a * C - 1) = 2 ^ a * (27 * C) - 27 := by
        rw [Nat.mul_sub, mul_one, show 3 ^ 3 = 27 by norm_num,
            show 27 * (2 ^ a * C) = 2 ^ a * (27 * C) by ring]
      rw [hmul, bitRuns1_two_pow_mul_sub_of_lt (by omega) (by decide)
        (by calc 27 < 2 ^ 5 := by norm_num
              _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega))]
      have hneg27 : bitRuns1Neg 27 = 3 := by decide
      have hposC : 1 ≤ bitRuns1 (27 * C - 1) := bitRuns1_pos_iff.mpr (by omega)
      omega
    -- Universal positive-gap killer: if `B' = X + 2^p * Y` (`X ≥ 1`, `Y ≥ 1`, `81 * X < 2^(p - 1)`),
    -- `T_runs1*(2) = 4` gives `t ≤ 4` with `bitRuns1 (3^t * Y) ≥ 3` and `bitRuns1 (3^t * X) ≥ 1`!
    have hkill_pos : ∀ X p Y : ℕ, 1 ≤ X → 1 ≤ Y → 81 * X < 2 ^ (p - 1) →
        B' = X + 2 ^ p * Y → ∃ t ≤ 6, 4 ≤ bitRuns1 (3 ^ t * B) := by
      intro X p Y hX1 hY1 hsep hBeq
      rcases sharp_mul_three_pow_bitRuns1_ge_three hY1 with ⟨t, ht, hgeY⟩
      refine ⟨t, by omega, ?_⟩
      rw [hred t, hBeq, mul_add, show 3 ^ t * (2 ^ p * Y) = 2 ^ p * (3 ^ t * Y) by ring]
      have h3t_le : 3 ^ t ≤ 81 := by
        have : t ≤ 4 := ht; interval_cases t <;> norm_num
      have hltX : 3 ^ t * X < 2 ^ (p - 1) := lt_of_le_of_lt (Nat.mul_le_mul_right X h3t_le) hsep
      have hp1 : 1 ≤ p := by
        by_contra h0
        have hp0 : p = 0 := by omega
        rw [hp0] at hsep; norm_num at hsep; omega
      rw [bitRuns1_add_two_pow_of_lt hp1 hltX]
      have hXpos : 1 ≤ bitRuns1 (3 ^ t * X) := bitRuns1_pos_iff.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) hX1)
      omega
    -- Universal negative-gap killer: if `B' = 2^q * C - D` (`C` odd, `D` odd `≥ 3`, `81 * D < 2^(q - 1)`),
    -- `T_runs1*(2) = 4` gives `t ≤ 4` with `bitRuns1 (3^t * C) ≥ 3 → bitRuns1 (3^t * C - 1) ≥ 2` and `bitRuns1Neg (3^t * D) ≥ 2`!
    have hkill_neg : ∀ q C D : ℕ, C % 2 = 1 → D % 2 = 1 → 3 ≤ D → 81 * D < 2 ^ (q - 1) →
        B' = 2 ^ q * C - D → ∃ t ≤ 6, 4 ≤ bitRuns1 (3 ^ t * B) := by
      intro q C D hCodd hDodd hD3 hsep hBeq
      rcases sharp_mul_three_pow_bitRuns1_ge_three (by omega : 1 ≤ C) with ⟨t, ht, hgeC⟩
      refine ⟨t, by omega, ?_⟩
      rw [hred t, hBeq]
      have h3t_le : 3 ^ t ≤ 81 := by
        have : t ≤ 4 := ht; interval_cases t <;> norm_num
      have hltD : 3 ^ t * D < 2 ^ (q - 1) := lt_of_le_of_lt (Nat.mul_le_mul_right D h3t_le) hsep
      have hD_le : D ≤ 2 ^ q * C := by
        have h1 : D < 2 ^ (q - 1) := lt_of_le_of_lt (Nat.le_mul_of_pos_left D (by decide)) hsep
        have h2 : 2 ^ (q - 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2 ^ q ≤ 2 ^ q * C := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hmul : 3 ^ t * (2 ^ q * C - D) = 2 ^ q * (3 ^ t * C) - 3 ^ t * D := by
        rw [Nat.mul_sub, show 3 ^ t * (2 ^ q * C) = 2 ^ q * (3 ^ t * C) by ring]
      have h3t_odd : 3 ^ t % 2 = 1 := three_pow_mod_two t
      have h3tC_odd : (3 ^ t * C) % 2 = 1 := by rw [Nat.mul_mod, h3t_odd, hCodd]
      have h3tD_odd : (3 ^ t * D) % 2 = 1 := by rw [Nat.mul_mod, h3t_odd, hDodd]
      have h3tD_ge3 : 3 ≤ 3 ^ t * D := by
        have := Nat.one_le_pow t 3 (by decide); nlinarith
      rw [hmul, bitRuns1_two_pow_mul_sub_of_lt h3tC_odd (by omega) hltD]
      have hneg := bitRuns1Neg_ge_two_of_odd_ge_three h3tD_odd h3tD_ge3
      have hsub := bitRuns1_sub_one_ge_of_odd h3tC_odd
      omega
    -- Tight negative-gap killer at `t = 3` (`C = 1`, `27 * D < 2^(q - 1)`): `bitRuns1Neg (27*D) ≥ 2`, `bitRuns1 26 = 2`!
    have hkill_neg_last : ∀ q D : ℕ, D % 2 = 1 → 3 ≤ D → 27 * D < 2 ^ (q - 1) →
        B' = 2 ^ q - D → ∃ t ≤ 6, 4 ≤ bitRuns1 (3 ^ t * B) := by
      intro q D hDodd hD3 hsep hBeq
      refine ⟨3, by omega, ?_⟩
      rw [hred 3, hBeq]
      have hD_le : D ≤ 2 ^ q := by
        have h1 : D < 2 ^ (q - 1) := lt_of_le_of_lt (Nat.le_mul_of_pos_left D (by decide)) hsep
        have h2 : 2 ^ (q - 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hmul : 3 ^ 3 * (2 ^ q - D) = 2 ^ q * 27 - 27 * D := by
        rw [Nat.mul_sub, show 3 ^ 3 = 27 by norm_num, mul_comm 27 (2 ^ q)]
      rw [hmul, bitRuns1_two_pow_mul_sub_of_lt (by decide) (by omega) hsep]
      have hneg := bitRuns1Neg_ge_two_of_odd_ge_three (C := 27 * D) (by omega) (by omega)
      have h26 : bitRuns1 (27 - 1) = 2 := by decide
      omega
    -- Now split by `bitRuns1 B' ∈ {1, 2, 3}`!
    have hpos : 1 ≤ bitRuns1 B' := bitRuns1_pos_iff.mpr (by omega)
    have hcase : bitRuns1 B' = 1 ∨ bitRuns1 B' = 2 ∨ bitRuns1 B' = 3 := by omega
    rcases hcase with h1 | h2 | h3
    · rcases eq_two_pow_sub_one_of_bitRuns1_eq_one hB'_odd h1 with ⟨a, ha1, hBeq⟩
      by_cases ha6 : 6 ≤ a
      · exact hkill_a6 a 1 ha6 (by decide) (by simpa using hBeq)
      · have hchk : (List.range 5).all (fun i => checkMul3RunsEsc 3 6 (2 ^ (i + 1) - 1)) = true := by
          decide
        simp only [List.all_eq_true, List.mem_range] at hchk
        have hmem := hchk (a - 1) (by omega)
        rw [show a - 1 + 1 = a by omega] at hmem
        rcases checkMul3RunsEsc_sound 3 6 _ hmem with ⟨t, ht, hge⟩
        exact ⟨t, ht, by rw [hred t, hBeq]; exact hge⟩
    · rcases eq_two_runs_of_bitRuns1_eq_two hB'_odd h2 with ⟨a, g, b, ha1, hg1, hb1, hBeq⟩
      by_cases ha6 : 6 ≤ a
      · set C := 1 + 2 ^ g * (2 ^ b - 1)
        have hCodd : C % 2 = 1 := by
          dsimp only [C]
          have h2g : 2 ∣ 2 ^ g := by rw [show g = (g - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
          rcases h2g with ⟨u, hu⟩
          rw [hu, mul_assoc]; omega
        exact hkill_a6 a C ha6 hCodd (by
          dsimp only [C]; have h2a : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
          rw [hBeq, mul_add, mul_one, ← mul_assoc, ← pow_add]; omega)
      · by_cases hg_big : 81 * (2 ^ a - 1) < 2 ^ (a + g - 1)
        · have hX1 : 1 ≤ 2 ^ a - 1 := by
            have : 2 ≤ 2 ^ a := by calc 2 = 2 ^ 1 := by norm_num
                                     _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
            omega
          have hY1 : 1 ≤ 2 ^ b - 1 := by
            have : 2 ≤ 2 ^ b := by calc 2 = 2 ^ 1 := by norm_num
                                     _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
            omega
          exact hkill_pos (2 ^ a - 1) (a + g) (2 ^ b - 1) hX1 hY1 hg_big hBeq
        · set D := 2 ^ (a + g) - (2 ^ a - 1)
          have hD_odd : D % 2 = 1 := by
            dsimp only [D]
            have h2ag : 2 ∣ 2 ^ (a + g) := by
              rw [show a + g = (a + g - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
            have h2a : 2 ∣ 2 ^ a := by
              rw [show a = (a - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
            have h2a_ge2 : 2 ≤ 2 ^ a := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
            have hle : 2 ^ a ≤ 2 ^ (a + g) := Nat.pow_le_pow_right (by decide) (by omega)
            rcases h2ag with ⟨u, hu⟩; rcases h2a with ⟨v, hv⟩
            rw [hu] at hle ⊢; rw [hv] at hle h2a_ge2 ⊢; omega
          have hD_ge3 : 3 ≤ D := by
            have h1 : 2 * 2 ^ a ≤ 2 ^ (a + g) := by
              rw [pow_add, mul_comm (2 ^ a)]
              have : 2 ≤ 2 ^ g := by calc 2 = 2 ^ 1 := by norm_num
                                       _ ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hg1
              exact Nat.mul_le_mul_right (2 ^ a) this
            have h2a : 2 ≤ 2 ^ a := by calc 2 = 2 ^ 1 := by norm_num
                                         _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
            omega
          by_cases hb_big : 27 * D < 2 ^ (a + g + b - 1)
          · refine hkill_neg_last (a + g + b) D hD_odd hD_ge3 hb_big ?_
            have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
            have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
            have hle : 2 ^ a - 1 ≤ 2 ^ (a + g) :=
              le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (by omega))
            have hleD : D ≤ 2 ^ (a + g + b) :=
              le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (by omega))
            rw [hBeq]; dsimp only [D] at hleD ⊢; zify [h1, h2b, hle, hleD]; rw [pow_add]; ring
          · have hbox2 :
                (List.range 5).all (fun i =>
                  let a' := i + 1
                  (List.range 12).all (fun j =>
                    let g' := j + 1
                    let x1 := 2 ^ a' - 1
                    if 81 * x1 < 2 ^ (a' + g' - 1) then true
                    else
                      let d' := 2 ^ (a' + g') - x1
                      (List.range 7).all (fun l =>
                        let b' := l + 1
                        if 27 * d' < 2 ^ (a' + g' + b' - 1) then true
                        else checkMul3RunsEsc 3 6 (x1 + 2 ^ (a' + g') * (2 ^ b' - 1))))) = true := by
              decide
            have hg_lt : g - 1 < 12 := by
              by_contra hge
              have h2a_le : 2 ^ a - 1 ≤ 31 := by
                have : 2 ^ a ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega); omega
              have hpow : 4096 ≤ 2 ^ (a + g - 1) := by
                calc 4096 = 2 ^ 12 := by norm_num
                  _ ≤ 2 ^ (a + g - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have hb_lt : b - 1 < 7 := by
              by_contra hge
              have hpow : 64 * 2 ^ (a + g) ≤ 2 ^ (a + g + b - 1) := by
                have h1 : 64 * 2 ^ (a + g) = 2 ^ (a + g + 6) := by rw [pow_add]; ring
                rw [h1]; exact Nat.pow_le_pow_right (by decide) (by omega)
              have hD_le : D ≤ 2 ^ (a + g) := Nat.sub_le _ _
              omega
            simp only [List.all_eq_true, List.mem_range] at hbox2
            have h1 := hbox2 (a - 1) (by omega) (g - 1) hg_lt
            rw [show a - 1 + 1 = a by omega, show g - 1 + 1 = g by omega] at h1
            simp only [hg_big, ↓reduceIte, List.all_eq_true, List.mem_range] at h1
            have h2 := h1 (b - 1) hb_lt
            rw [show b - 1 + 1 = b by omega] at h2
            simp only [show ¬(27 * (2 ^ (a + g) - (2 ^ a - 1)) < 2 ^ (a + g + b - 1)) from hb_big,
              ↓reduceIte] at h2
            rcases checkMul3RunsEsc_sound 3 6 _ h2 with ⟨t, ht, hge⟩
            exact ⟨t, ht, by rw [hred t, hBeq]; exact hge⟩
    · -- `bitRuns1 B' = 3`: peel `(a, g₁, b, g₂, c)` with tight per-level decoupling (`< 500` cases)!
      rcases eq_three_runs_of_bitRuns1_eq_three hB'_odd h3 with
        ⟨a, g₁, b, g₂, c, ha1, hg1, hb1, hg2, hc1, hBeq⟩
      by_cases ha6 : 6 ≤ a
      · set Y := (2 ^ b - 1) + 2 ^ (b + g₂) * (2 ^ c - 1)
        set C := 1 + 2 ^ g₁ * Y
        have hCodd : C % 2 = 1 := by
          dsimp only [C]
          have h2g : 2 ∣ 2 ^ g₁ := by rw [show g₁ = (g₁ - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
          rcases h2g with ⟨u, hu⟩
          rw [hu, mul_assoc]; omega
        exact hkill_a6 a C ha6 hCodd (by
          dsimp only [C]; have h2a : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
          have h1 : 2 ^ a * (1 + 2 ^ g₁ * Y) = 2 ^ a + 2 ^ (a + g₁) * Y := by
            rw [mul_add, mul_one, ← mul_assoc, ← pow_add]
          rw [h1, hBeq]; dsimp only [Y]; omega)
      · set X1 := 2 ^ a - 1
        set Y1 := (2 ^ b - 1) + 2 ^ (b + g₂) * (2 ^ c - 1)
        have hX1_pos : 1 ≤ X1 := by
          dsimp only [X1]
          have : 2 ≤ 2 ^ a := by calc 2 = 2 ^ 1 := by norm_num
                                   _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
          omega
        have hY1_pos : 1 ≤ Y1 := by
          dsimp only [Y1]
          have : 2 ≤ 2 ^ b := by calc 2 = 2 ^ 1 := by norm_num
                                   _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
          omega
        by_cases hg1_big : 81 * X1 < 2 ^ (a + g₁ - 1)
        · exact hkill_pos X1 (a + g₁) Y1 hX1_pos hY1_pos hg1_big hBeq
        · set p1 := a + g₁
          set D1 := 2 ^ p1 - X1
          have hD1_odd : D1 % 2 = 1 := by
            dsimp only [D1, X1, p1]
            have h2p : 2 ∣ 2 ^ (a + g₁) := by
              rw [show a + g₁ = (a + g₁ - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
            have h2a : 2 ∣ 2 ^ a := by
              rw [show a = (a - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
            have h2a_ge2 : 2 ≤ 2 ^ a := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
            have hle : 2 ^ a ≤ 2 ^ (a + g₁) := Nat.pow_le_pow_right (by decide) (by omega)
            rcases h2p with ⟨u, hu⟩; rcases h2a with ⟨v, hv⟩
            rw [hu] at hle ⊢; rw [hv] at hle h2a_ge2 ⊢; omega
          have hD1_ge3 : 3 ≤ D1 := by
            dsimp only [D1, X1, p1]
            have h1 : 2 * 2 ^ a ≤ 2 ^ (a + g₁) := by
              rw [pow_add, mul_comm (2 ^ a)]
              have : 2 ≤ 2 ^ g₁ := by calc 2 = 2 ^ 1 := by norm_num
                                        _ ≤ 2 ^ g₁ := Nat.pow_le_pow_right (by decide) hg1
              exact Nat.mul_le_mul_right (2 ^ a) this
            have h2a : 2 ≤ 2 ^ a := by calc 2 = 2 ^ 1 := by norm_num
                                         _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
            omega
          set C1 := 1 + 2 ^ g₂ * (2 ^ c - 1)
          have hC1_odd : C1 % 2 = 1 := by
            dsimp only [C1]
            have h2g : 2 ∣ 2 ^ g₂ := by rw [show g₂ = (g₂ - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
            rcases h2g with ⟨u, hu⟩
            rw [hu, mul_assoc]; omega
          have hBeq_D1 : B' = 2 ^ (p1 + b) * C1 - D1 := by
            rw [hBeq]
            dsimp only [D1, C1, X1, Y1, p1]
            have h2a : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
            have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
            have h2c : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
            have hle : 2 ^ a - 1 ≤ 2 ^ (a + g₁) :=
              le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (by omega))
            have hleD : 2 ^ (a + g₁) - (2 ^ a - 1) ≤ 2 ^ (a + g₁ + b) * (1 + 2 ^ g₂ * (2 ^ c - 1)) := by
              have h1 : 2 ^ (a + g₁) ≤ 2 ^ (a + g₁ + b) := Nat.pow_le_pow_right (by decide) (by omega)
              have h2 : 2 ^ (a + g₁ + b) ≤ 2 ^ (a + g₁ + b) * (1 + 2 ^ g₂ * (2 ^ c - 1)) :=
                Nat.le_mul_of_pos_right _ (by omega)
              omega
            zify [h2a, h2b, h2c, hle, hleD]
            simp only [pow_add]; ring
          -- Tighten `b` using `27 * D1` if `bitRuns1Neg (27 * D1) ≥ 3`, else `81 * D1`!
          by_cases hb_big : (if 3 ≤ bitRuns1NegFast (27 * D1) then 27 * D1 else 81 * D1) <
              2 ^ (p1 + b - 1)
          · split_ifs at hb_big with hneg27
            · -- At `t = 3`: `bitRuns1Neg (27 * D1) ≥ 3` and `bitRuns1 (27 * C1 - 1) ≥ 1`!
              refine ⟨3, by omega, ?_⟩
              rw [hred 3, hBeq_D1]
              have hmul : 3 ^ 3 * (2 ^ (p1 + b) * C1 - D1) = 2 ^ (p1 + b) * (27 * C1) - 27 * D1 := by
                rw [Nat.mul_sub, show 3 ^ 3 = 27 by norm_num,
                    show 27 * (2 ^ (p1 + b) * C1) = 2 ^ (p1 + b) * (27 * C1) by ring]
              rw [hmul, bitRuns1_two_pow_mul_sub_of_lt (by omega) (by omega) hb_big]
              have hD1_lt : 27 * D1 < 2 ^ 30 := by
                have h2a_le : X1 ≤ 31 := by
                  dsimp only [X1]
                  have : 2 ^ a ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega); omega
                have h2p_le : 2 ^ p1 ≤ 2 ^ 13 := by
                  have hle2511 : 2 ^ (p1 - 1) ≤ 81 * 31 := by omega
                  have hp_le : p1 - 1 < 12 := by
                    by_contra hge
                    have : 4096 ≤ 2 ^ (p1 - 1) := by
                      calc 4096 = 2 ^ 12 := by norm_num
                        _ ≤ 2 ^ (p1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                    omega
                  exact Nat.pow_le_pow_right (by decide) (by omega)
                have : D1 ≤ 2 ^ p1 := Nat.sub_le _ _
                omega
              rw [bitRuns1NegFast_eq (by omega) hD1_lt] at hneg27
              have hC1_pos : 1 ≤ bitRuns1 (27 * C1 - 1) := bitRuns1_pos_iff.mpr (by omega)
              omega
            · exact hkill_neg (p1 + b) C1 D1 hC1_odd hD1_odd hD1_ge3 hb_big hBeq_D1
          · -- Now `a, g₁, b` are all bounded! Set `X2 := X1 + 2^p1 * (2^b - 1)`, `q1 := p1 + b`.
            set q1 := p1 + b
            set X2 := X1 + 2 ^ p1 * (2 ^ b - 1)
            have hX2_pos : 1 ≤ X2 := by omega
            have hY2_pos : 1 ≤ 2 ^ c - 1 := by
              have : 2 ≤ 2 ^ c := by calc 2 = 2 ^ 1 := by norm_num
                                       _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hc1
              omega
            have hBeq_X2 : B' = X2 + 2 ^ (q1 + g₂) * (2 ^ c - 1) := by
              dsimp only [X2, X1, q1, p1]
              rw [hBeq, mul_add, ← mul_assoc, ← pow_add, show a + g₁ + (b + g₂) = a + g₁ + b + g₂ by omega]
              ring
            have hX2_lt_q1 : X2 < 2 ^ q1 := by
              dsimp only [X2, X1, q1]
              have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
              have h2a_le_p1 : 2 ^ a ≤ 2 ^ p1 := Nat.pow_le_pow_right (by decide) (by omega)
              have h1 : 2 ^ a - 1 < 2 ^ p1 := by omega
              have h2 : 2 ^ p1 * (2 ^ b - 1) + 2 ^ p1 = 2 ^ (p1 + b) := by
                have := Nat.one_le_pow b 2 (by decide); zify [this]; rw [pow_add]; ring
              omega
            -- Tighten `g₂` using `9 * X2` if `bitRuns1 (9 * X2) ≥ 3`, else `27 * X2` if `≥ 3`, else `81 * X2`!
            by_cases hg2_big :
                (if 3 ≤ bitRuns1Aux 32 (9 * X2) then 9 * X2
                 else if 3 ≤ bitRuns1Aux 32 (27 * X2) then 27 * X2
                 else 81 * X2) < 2 ^ (q1 + g₂ - 1)
            · have hX2_lt : 27 * X2 < 2 ^ 32 := by
                have h2a_le : X1 ≤ 31 := by
                  dsimp only [X1]
                  have : 2 ^ a ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega); omega
                have h2p_le : 2 ^ p1 ≤ 2 ^ 12 := by
                  have hle2511 : 2 ^ (p1 - 1) ≤ 81 * 31 := by omega
                  have hp_le : p1 - 1 < 12 := by
                    by_contra hge
                    have : 4096 ≤ 2 ^ (p1 - 1) := by
                      calc 4096 = 2 ^ 12 := by norm_num
                        _ ≤ 2 ^ (p1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                    omega
                  exact Nat.pow_le_pow_right (by decide) (by omega)
                have hD1_le : D1 ≤ 2 ^ p1 := Nat.sub_le _ _
                have h2q_le : 2 ^ q1 ≤ 2 ^ 20 := by
                  have hbound : 2 ^ (q1 - 1) ≤ 81 * D1 := by
                    split_ifs at hb_big <;> omega
                  have hq_le : q1 - 1 < 19 := by
                    by_contra hge
                    have : 2 ^ 19 ≤ 2 ^ (q1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                    omega
                  exact Nat.pow_le_pow_right (by decide) (by omega)
                omega
              split_ifs at hg2_big with h9 h27
              · refine ⟨2, by omega, ?_⟩
                rw [hred 2, hBeq_X2, mul_add, show 3 ^ 2 * (2 ^ (q1 + g₂) * (2 ^ c - 1)) =
                    2 ^ (q1 + g₂) * (9 * (2 ^ c - 1)) by ring]
                rw [bitRuns1_add_two_pow_of_lt (by omega) (by simpa using hg2_big)]
                rw [bitRuns1Aux_eq_of_lt_two_pow (by omega : 9 * X2 < 2 ^ 32)] at h9
                have hYpos : 1 ≤ bitRuns1 (9 * (2 ^ c - 1)) := bitRuns1_pos_iff.mpr (by omega)
                have : 3 ^ 2 * X2 = 9 * X2 := by ring
                rw [this]; omega
              · refine ⟨3, by omega, ?_⟩
                rw [hred 3, hBeq_X2, mul_add, show 3 ^ 3 * (2 ^ (q1 + g₂) * (2 ^ c - 1)) =
                    2 ^ (q1 + g₂) * (27 * (2 ^ c - 1)) by ring]
                rw [bitRuns1_add_two_pow_of_lt (by omega) (by simpa using hg2_big)]
                rw [bitRuns1Aux_eq_of_lt_two_pow hX2_lt] at h27
                have hYpos : 1 ≤ bitRuns1 (27 * (2 ^ c - 1)) := bitRuns1_pos_iff.mpr (by omega)
                have : 3 ^ 3 * X2 = 27 * X2 := by ring
                rw [this]; omega
              · exact hkill_pos X2 (q1 + g₂) (2 ^ c - 1) hX2_pos hY2_pos hg2_big hBeq_X2
            · -- Finally `c`: `B' = 2^(q1 + g₂ + c) - D2` where `D2 = 2^(q1 + g₂) - X2`!
              set p2 := q1 + g₂
              set D2 := 2 ^ p2 - X2
              have hX2_lt_p2 : X2 < 2 ^ p2 :=
                lt_trans hX2_lt_q1 (Nat.pow_lt_pow_right (by decide) (by omega))
              have hD2_odd : D2 % 2 = 1 := by
                have h2p2 : 2 ∣ 2 ^ p2 := by
                  rw [show p2 = (p2 - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
                have h2p1 : 2 ∣ 2 ^ p1 := by
                  rw [show p1 = (p1 - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
                have h2a : 2 ∣ 2 ^ a := by
                  rw [show a = (a - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
                have hX2_odd : X2 % 2 = 1 := by
                  dsimp only [X2, X1]
                  rcases h2p1 with ⟨u, hu⟩; rcases h2a with ⟨v, hv⟩
                  have h2a_ge2 : 2 ≤ 2 ^ a := by
                    calc 2 = 2 ^ 1 := by norm_num
                      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
                  rw [hu, mul_assoc]; rw [hv] at h2a_ge2 ⊢
                  omega
                dsimp only [D2]
                rcases h2p2 with ⟨u, hu⟩
                rw [hu] at hX2_lt_p2 ⊢; omega
              have hD2_ge3 : 3 ≤ D2 := by
                have h1 : 2 * 2 ^ q1 ≤ 2 ^ p2 := by
                  conv_rhs => dsimp only [p2]; rw [pow_add, mul_comm (2 ^ q1)]
                  have : 2 ≤ 2 ^ g₂ := by calc 2 = 2 ^ 1 := by norm_num
                                            _ ≤ 2 ^ g₂ := Nat.pow_le_pow_right (by decide) hg2
                  exact Nat.mul_le_mul_right (2 ^ q1) this
                have h2q : 4 ≤ 2 ^ q1 := by
                  calc 4 = 2 ^ 2 := by norm_num
                    _ ≤ 2 ^ q1 := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              by_cases hc_big : 27 * D2 < 2 ^ (p2 + c - 1)
              · refine hkill_neg_last (p2 + c) D2 hD2_odd hD2_ge3 hc_big ?_
                have h2c : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
                have hleD2 : D2 ≤ 2 ^ (p2 + c) :=
                  le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (by omega))
                rw [hBeq_X2]
                change X2 + 2 ^ p2 * (2 ^ c - 1) = 2 ^ (p2 + c) - D2
                dsimp only [D2] at hleD2 ⊢
                zify [h2c, hX2_lt_p2.le, hleD2]; rw [pow_add]; ring
              · -- Finite bounded 5-tuple `(a, g₁, b, g₂, c)` verified via 5 sharded `hbox3_a{1..5}`!
                have hg1_lt : g₁ - 1 < 12 := by
                  by_contra hge
                  have h2a_le : X1 ≤ 31 := by
                    dsimp only [X1]; have : 2 ^ a ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega); omega
                  have hpow : 4096 ≤ 2 ^ (p1 - 1) := by
                    calc 4096 = 2 ^ 12 := by norm_num
                      _ ≤ 2 ^ (p1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                  omega
                have hb_lt : b - 1 < 8 := by
                  by_contra hge
                  have hpow : 128 * 2 ^ p1 ≤ 2 ^ (q1 - 1) := by
                    have h1 : 128 * 2 ^ p1 = 2 ^ (p1 + 7) := by rw [pow_add]; ring
                    rw [h1]; exact Nat.pow_le_pow_right (by decide) (by omega)
                  have hD1_le : D1 ≤ 2 ^ p1 := Nat.sub_le _ _
                  split_ifs at hb_big <;> omega
                have hg2_lt : g₂ - 1 < 8 := by
                  by_contra hge
                  have hpow : 128 * 2 ^ q1 ≤ 2 ^ (p2 - 1) := by
                    have h1 : 128 * 2 ^ q1 = 2 ^ (q1 + 7) := by rw [pow_add]; ring
                    rw [h1]; exact Nat.pow_le_pow_right (by decide) (by omega)
                  split_ifs at hg2_big <;> omega
                have hc_lt : c - 1 < 6 := by
                  by_contra hge
                  have hpow : 32 * 2 ^ p2 ≤ 2 ^ (p2 + c - 1) := by
                    have h1 : 32 * 2 ^ p2 = 2 ^ (p2 + 5) := by rw [pow_add]; ring
                    rw [h1]; exact Nat.pow_le_pow_right (by decide) (by omega)
                  have hD2_le : D2 ≤ 2 ^ p2 := Nat.sub_le _ _
                  omega
                have hbox3_a : checkBox3ForA a = true := by
                  have ha15 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
                  rcases ha15 with rfl | rfl | rfl | rfl | rfl
                  · exact hbox3_a1
                  · exact hbox3_a2
                  · exact hbox3_a3
                  · exact hbox3_a4
                  · exact hbox3_a5
                unfold checkBox3ForA at hbox3_a
                dsimp only at hbox3_a
                simp only [List.all_eq_true, List.mem_range] at hbox3_a
                have h1 := hbox3_a (g₁ - 1) hg1_lt
                rw [show g₁ - 1 + 1 = g₁ by omega] at h1
                have hng1 : ¬(81 * (2 ^ a - 1) < 2 ^ (a + g₁ - 1)) := hg1_big
                simp only [hng1, ↓reduceIte, List.all_eq_true, List.mem_range] at h1
                have h2 := h1 (b - 1) hb_lt
                rw [show b - 1 + 1 = b by omega] at h2
                have hnb : ¬((if 3 ≤ bitRuns1NegFast (27 * (2 ^ (a + g₁) - (2 ^ a - 1)))
                    then 27 * (2 ^ (a + g₁) - (2 ^ a - 1))
                    else 81 * (2 ^ (a + g₁) - (2 ^ a - 1))) < 2 ^ (a + g₁ + b - 1)) := hb_big
                simp only [hnb, ↓reduceIte, List.all_eq_true, List.mem_range] at h2
                have h3' := h2 (g₂ - 1) hg2_lt
                rw [show g₂ - 1 + 1 = g₂ by omega] at h3'
                have hng2 : ¬((if 3 ≤ bitRuns1Aux 32 (9 * ((2 ^ a - 1) + 2 ^ (a + g₁) * (2 ^ b - 1)))
                    then 9 * ((2 ^ a - 1) + 2 ^ (a + g₁) * (2 ^ b - 1))
                    else if 3 ≤ bitRuns1Aux 32 (27 * ((2 ^ a - 1) + 2 ^ (a + g₁) * (2 ^ b - 1)))
                    then 27 * ((2 ^ a - 1) + 2 ^ (a + g₁) * (2 ^ b - 1))
                    else 81 * ((2 ^ a - 1) + 2 ^ (a + g₁) * (2 ^ b - 1))) <
                    2 ^ (a + g₁ + b + g₂ - 1)) := hg2_big
                simp only [hng2, ↓reduceIte, List.all_eq_true, List.mem_range] at h3'
                have h4' := h3' (c - 1) hc_lt
                rw [show c - 1 + 1 = c by omega] at h4'
                have hnc : ¬(27 * (2 ^ (a + g₁ + b + g₂) - ((2 ^ a - 1) + 2 ^ (a + g₁) * (2 ^ b - 1))) <
                    2 ^ (a + g₁ + b + g₂ + c - 1)) := hc_big
                simp only [hnc, ↓reduceIte] at h4'
                rcases checkMul3RunsEsc_sound 3 6 _ h4' with ⟨t, ht, hge⟩
                exact ⟨t, ht, by rw [hred t, hBeq_X2]; exact hge⟩

/-! ### Unconditional Zero-Sieve All-`K` `bitRuns1 ≤ 3` Elimination (`626` Nodes!) -/

/-- Fast Syracuse escape checker for `bitRuns1 ≤ 3`: checks `x = 1` or `bitRuns1 x ≥ 4` within `K` steps. -/
private def checkSyrEscRuns3 : ℕ → ℕ → Bool
  | 0, x => decide (x = 1) || (decide (x < 4294967296) && decide (4 ≤ bitRuns1Aux 32 x))
  | K + 1, x =>
    decide (x = 1) ||
    (decide (x < 4294967296) && decide (4 ≤ bitRuns1Aux 32 x)) ||
    (let y := stripTwosFast 32 (3 * x + 1)
     decide (y % 2 = 1) && checkSyrEscRuns3 K y)

private theorem checkSyrEscRuns3_sound :
    ∀ (K x : ℕ), checkSyrEscRuns3 K x = true →
      ∃ t ≤ K, syracuseIter t x = 1 ∨ 4 ≤ bitRuns1 (syracuseIter t x) := by
  intro K
  induction K with
  | zero =>
    intro x h
    simp only [checkSyrEscRuns3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | ⟨hlt, hge⟩
    · exact ⟨0, le_rfl, Or.inl rfl⟩
    · have hlt' : x < 2 ^ 32 := by norm_num; exact hlt
      exact ⟨0, le_rfl, Or.inr (by simpa [syracuseIter_zero, bitRuns1Aux_eq_of_lt_two_pow hlt'] using hge)⟩
  | succ K ih =>
    intro x h
    simp only [checkSyrEscRuns3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (rfl | ⟨hlt, hge⟩) | ⟨hodd, hrec⟩
    · exact ⟨0, Nat.zero_le _, Or.inl rfl⟩
    · have hlt' : x < 2 ^ 32 := by norm_num; exact hlt
      exact ⟨0, Nat.zero_le _, Or.inr (by simpa [syracuseIter_zero, bitRuns1Aux_eq_of_lt_two_pow hlt'] using hge)⟩
    · have hy_eq : stripTwosFast 32 (3 * x + 1) = syracuseStep x :=
        (stripTwosFast_and_twoValFast_sound 32 (3 * x + 1) (by omega) hodd).1
      rw [hy_eq] at hrec
      rcases ih (syracuseStep x) hrec with ⟨t, ht, hor⟩
      refine ⟨t + 1, by omega, ?_⟩
      simpa [syracuseIter, Function.iterate_succ_apply] using hor

/-- Exact `bitRuns1` signed-decoupling verifier for `n = A + 2^s * B` (`B` odd `≥ 1`).
Checks up to `T` steps whether every step decouples cleanly and forces `bitRuns1 (syr^t n) ≥ 4`!
Modes:
- `mode = 0`: self-escape (`bonus(A_T) ≥ 4`),
- `mode = 1`: `T = 2` with `∀ t ≤ 2, bonus(A_t) ≥ 2` (uses `T_runs1*(1) = 2`),
- `mode = 2`: `T = 4` with `∀ t ≤ 4, bonus(A_t) ≥ 1` (uses `T_runs1*(2) = 4`),
- `mode = 3`: `T = 6` with `∀ t ≤ 6, bonus(A_t) ≥ 0` (uses `T_runs1*(3) = 6`),
- `mode = 4`: `B = 1` specifically (`A_T < 0`, `bitRuns1Neg(-A_T) + bitRuns1(3^T - 1) ≥ 4`). -/
private def runsBonusFast (A : ℤ) : ℕ :=
  if 0 ≤ A then bitRuns1Aux 32 A.toNat else bitRuns1NegFast A.natAbs - 1

private def checkDecoupleRunsAux (s : ℕ) (minBonus : ℕ) : ℕ → ℤ → ℕ → Bool
  | 0, cur, cumV =>
    decide (cur % 2 = 1) && decide (cumV + 1 ≤ s) &&
    decide (cur.natAbs < 1073741824) &&
    decide (cur.natAbs < 2 ^ (s - cumV - 1)) &&
    decide (minBonus ≤ runsBonusFast cur)
  | rem + 1, cur, cumV =>
    let step := syrIntStepFast cur
    decide (cur % 2 = 1) && decide (cumV + 1 ≤ s) &&
    decide (cur.natAbs < 1073741824) &&
    decide (cur.natAbs < 2 ^ (s - cumV - 1)) &&
    decide (minBonus ≤ runsBonusFast cur) &&
    decide (step.1 % 2 = 1) && decide (cumV + step.2 < s) &&
    checkDecoupleRunsAux s minBonus rem step.1 (cumV + step.2)

private def checkDecoupleRunsLastNeg (s : ℕ) : ℕ → ℕ → ℤ → ℕ → Bool
  | 0, tIdx, cur, cumV =>
    decide (cur % 2 = 1) && decide (cur < 0) && decide (cumV + 1 ≤ s) &&
    decide (cur.natAbs < 1073741824) &&
    decide (cur.natAbs < 2 ^ (s - cumV - 1)) &&
    decide (4 ≤ bitRuns1NegFast cur.natAbs + bitRuns1Aux 32 (3 ^ tIdx - 1))
  | rem + 1, tIdx, cur, cumV =>
    let step := syrIntStepFast cur
    decide (cur % 2 = 1) && decide (step.1 % 2 = 1) && decide (cumV + step.2 < s) &&
    checkDecoupleRunsLastNeg s rem (tIdx + 1) step.1 (cumV + step.2)

private theorem runsBonusFast_sound {n B s : ℕ} {A : ℤ}
    (hAodd : A % 2 = 1) (hBodd : B % 2 = 1) (hn : (n : ℤ) = A + (2 ^ s : ℤ) * B)
    (hs1 : 1 ≤ s) (hAlt : A.natAbs < 1073741824) (hsep : A.natAbs < 2 ^ (s - 1)) :
    runsBonusFast A + bitRuns1 B ≤ bitRuns1 n := by
  unfold runsBonusFast
  have hAlt30 : A.natAbs < 2 ^ 30 := by norm_num; exact hAlt
  have hAlt32 : A.natAbs < 2 ^ 32 := by norm_num; omega
  split_ifs with hpos
  · have hAnat : (A.toNat : ℤ) = A := Int.toNat_of_nonneg hpos
    have hAabs : A.toNat = A.natAbs := by omega
    have hn_nat : n = A.toNat + 2 ^ s * B := by
      have : (n : ℤ) = ((A.toNat + 2 ^ s * B : ℕ) : ℤ) := by push_cast; rw [hAnat]; exact hn
      exact_mod_cast this
    rw [hn_nat, bitRuns1_add_two_pow_of_lt hs1 (by rwa [hAabs]), hAabs,
        bitRuns1Aux_eq_of_lt_two_pow hAlt32]
  · have hneg : A < 0 := by omega
    have hApos : 1 ≤ A.natAbs := by omega
    have hAn : A = -(A.natAbs : ℤ) := by omega
    have hn_nat : n = 2 ^ s * B - A.natAbs := by
      have hle : A.natAbs ≤ 2 ^ s * B := by
        have h1 : 2 ^ (s - 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ s ≤ 2 ^ s * B := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have : (n : ℤ) = ((2 ^ s * B - A.natAbs : ℕ) : ℤ) := by
        rw [hn, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; linarith [hAn]
      exact_mod_cast this
    rw [bitRuns1NegFast_eq hApos hAlt30, hn_nat, bitRuns1_two_pow_mul_sub_of_lt hBodd hApos hsep]
    have hsub := bitRuns1_sub_one_ge_of_odd hBodd
    have hneg1 := bitRuns1Neg_pos hApos
    omega

private theorem checkDecoupleRunsAux_sound (s minBonus : ℕ) :
    ∀ (rem : ℕ) (cur : ℤ) (cumV : ℕ) (n B s' : ℕ),
      checkDecoupleRunsAux s minBonus rem cur cumV = true →
      s ≤ s' → cumV ≤ s → B % 2 = 1 →
      (n : ℤ) = cur + (2 ^ (s' - cumV) : ℤ) * B →
      ∀ t ≤ rem, minBonus + bitRuns1 (3 ^ t * B) ≤ bitRuns1 (syracuseIter t n) := by
  intro rem
  induction rem with
  | zero =>
    intro cur cumV n B s' hchk hsle _ hBodd hn t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp only [checkDecoupleRunsAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hodd, hcv1⟩, hlt30⟩, hsep⟩, hmin⟩
    have hsep' : cur.natAbs < 2 ^ (s' - cumV - 1) :=
      lt_of_lt_of_le hsep (Nat.pow_le_pow_right (by decide) (by omega))
    have hbon := runsBonusFast_sound hodd hBodd hn (by omega) hlt30 hsep'
    simp only [syracuseIter_zero, pow_zero, one_mul]
    omega
  | succ rem ih =>
    intro cur cumV n B s' hchk hsle _ hBodd hn t ht
    simp only [checkDecoupleRunsAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hodd, hcv1⟩, hlt30⟩, hsep⟩, hmin⟩, hA'odd⟩, hvlt⟩, hrec⟩
    cases t with
    | zero =>
      have hsep' : cur.natAbs < 2 ^ (s' - cumV - 1) :=
        lt_of_lt_of_le hsep (Nat.pow_le_pow_right (by decide) (by omega))
      have hbon := runsBonusFast_sound hodd hBodd hn (by omega) hlt30 hsep'
      simp only [syracuseIter_zero, pow_zero, one_mul]
      omega
    | succ t =>
      have hstep := syracuseStep_exact_signed_decouple hodd hBodd hn hA'odd (by omega)
      have hsub_eq : s' - cumV - (syrIntStepFast cur).2 = s' - (cumV + (syrIntStepFast cur).2) := by
        omega
      rw [hsub_eq] at hstep
      have hih := ih (syrIntStepFast cur).1 (cumV + (syrIntStepFast cur).2)
        (syracuseStep n) (3 * B) s' hrec hsle (by omega) (by omega) hstep t (by omega)
      have hmul : 3 ^ t * (3 * B) = 3 ^ (t + 1) * B := by rw [pow_succ]; ring
      rw [hmul] at hih
      simpa [syracuseIter, Function.iterate_succ_apply] using hih

private theorem checkDecoupleRunsLastNeg_sound (s : ℕ) :
    ∀ (rem tIdx : ℕ) (cur : ℤ) (cumV : ℕ) (n s' : ℕ),
      checkDecoupleRunsLastNeg s rem tIdx cur cumV = true →
      s ≤ s' → cumV ≤ s → tIdx + rem ≤ 6 →
      (n : ℤ) = cur + (2 ^ (s' - cumV) : ℤ) * (3 ^ tIdx) →
      4 ≤ bitRuns1 (syracuseIter rem n) := by
  intro rem
  induction rem with
  | zero =>
    intro tIdx cur cumV n s' hchk hsle _ ht6 hn
    simp only [checkDecoupleRunsLastNeg, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hodd, hneg⟩, hcv1⟩, hlt30⟩, hsep⟩, hge4⟩
    have hsep' : cur.natAbs < 2 ^ (s' - cumV - 1) :=
      lt_of_lt_of_le hsep (Nat.pow_le_pow_right (by decide) (by omega))
    have hApos : 1 ≤ cur.natAbs := by omega
    have hAn : cur = -(cur.natAbs : ℤ) := by omega
    have h3t_odd : 3 ^ tIdx % 2 = 1 := three_pow_mod_two tIdx
    have hle : cur.natAbs ≤ 2 ^ (s' - cumV) * 3 ^ tIdx := by
      have h1 : 2 ^ (s' - cumV - 1) ≤ 2 ^ (s' - cumV) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (s' - cumV) ≤ 2 ^ (s' - cumV) * 3 ^ tIdx :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      omega
    have hn_nat : n = 2 ^ (s' - cumV) * 3 ^ tIdx - cur.natAbs := by
      have : (n : ℤ) = ((2 ^ (s' - cumV) * 3 ^ tIdx - cur.natAbs : ℕ) : ℤ) := by
        rw [hn, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
            Nat.cast_ofNat]; linarith [hAn]
      exact_mod_cast this
    have h3t_lt : 3 ^ tIdx - 1 < 2 ^ 32 := by
      have : 3 ^ tIdx ≤ 3 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega); omega
    rw [bitRuns1NegFast_eq hApos (by norm_num; exact hlt30),
        bitRuns1Aux_eq_of_lt_two_pow h3t_lt] at hge4
    rw [syracuseIter_zero, hn_nat, bitRuns1_two_pow_mul_sub_of_lt h3t_odd hApos hsep']
    exact hge4
  | succ rem ih =>
    intro tIdx cur cumV n s' hchk hsle _ ht6 hn
    simp only [checkDecoupleRunsLastNeg, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hodd, hA'odd⟩, hvlt⟩, hrec⟩
    have h3t_odd : 3 ^ tIdx % 2 = 1 := three_pow_mod_two tIdx
    have hstep := syracuseStep_exact_signed_decouple (B := 3 ^ tIdx) hodd h3t_odd
      (by simpa using hn) hA'odd (by omega)
    have hsub_eq : s' - cumV - (syrIntStepFast cur).2 = s' - (cumV + (syrIntStepFast cur).2) := by
      omega
    rw [hsub_eq] at hstep
    have hmul : ((3 * 3 ^ tIdx : ℕ) : ℤ) = (3 : ℤ) ^ (tIdx + 1) := by
      push_cast; rw [pow_succ']
    rw [hmul] at hstep
    have hih := ih (tIdx + 1) (syrIntStepFast cur).1 (cumV + (syrIntStepFast cur).2)
      (syracuseStep n) s' hrec hsle (by omega) (by omega) hstep
    simpa [syracuseIter, Function.iterate_succ_apply] using hih

/-- Combined `bitRuns1 ≤ 3` decoupling predicate at threshold `s` (`isLastNeg` for `B = 1`!). -/
private def decouplesRuns3 (A : ℤ) (s : ℕ) (isLastNeg : Bool) : Bool :=
  if isLastNeg then
    checkDecoupleRunsLastNeg s 0 0 A 0 || checkDecoupleRunsLastNeg s 1 0 A 0 ||
    checkDecoupleRunsLastNeg s 2 0 A 0 || checkDecoupleRunsLastNeg s 3 0 A 0 ||
    checkDecoupleRunsLastNeg s 4 0 A 0 || checkDecoupleRunsLastNeg s 5 0 A 0 ||
    checkDecoupleRunsLastNeg s 6 0 A 0
  else
    checkDecoupleRunsAux s 4 0 A 0 || checkDecoupleRunsAux s 2 2 A 0 ||
    checkDecoupleRunsAux s 1 4 A 0 || checkDecoupleRunsAux s 0 6 A 0

private theorem decouplesRuns3_sound {A : ℤ} {s s' n B : ℕ} {isLastNeg : Bool}
    (hdec : decouplesRuns3 A s isLastNeg = true) (hsle : s ≤ s')
    (hBodd : B % 2 = 1) (hlast : isLastNeg = true → B = 1)
    (hn : (n : ℤ) = A + (2 ^ s' : ℤ) * B) :
    ∃ t ≤ 6, 4 ≤ bitRuns1 (syracuseIter t n) := by
  unfold decouplesRuns3 at hdec
  split_ifs at hdec with hln
  · have hB1 : B = 1 := hlast hln
    subst hB1
    have hn' : (n : ℤ) = A + (2 ^ (s' - 0) : ℤ) * (3 ^ 0) := by simpa using hn
    simp only [Bool.or_eq_true] at hdec
    rcases hdec with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
    · exact ⟨0, by omega, checkDecoupleRunsLastNeg_sound s 0 0 A 0 n s' h0 hsle (Nat.zero_le _) (by omega) hn'⟩
    · exact ⟨1, by omega, checkDecoupleRunsLastNeg_sound s 1 0 A 0 n s' h1 hsle (Nat.zero_le _) (by omega) hn'⟩
    · exact ⟨2, by omega, checkDecoupleRunsLastNeg_sound s 2 0 A 0 n s' h2 hsle (Nat.zero_le _) (by omega) hn'⟩
    · exact ⟨3, by omega, checkDecoupleRunsLastNeg_sound s 3 0 A 0 n s' h3 hsle (Nat.zero_le _) (by omega) hn'⟩
    · exact ⟨4, by omega, checkDecoupleRunsLastNeg_sound s 4 0 A 0 n s' h4 hsle (Nat.zero_le _) (by omega) hn'⟩
    · exact ⟨5, by omega, checkDecoupleRunsLastNeg_sound s 5 0 A 0 n s' h5 hsle (Nat.zero_le _) (by omega) hn'⟩
    · exact ⟨6, by omega, checkDecoupleRunsLastNeg_sound s 6 0 A 0 n s' h6 hsle (Nat.zero_le _) (by omega) hn'⟩
  · have hn' : (n : ℤ) = A + (2 ^ (s' - 0) : ℤ) * B := by simpa using hn
    simp only [Bool.or_eq_true] at hdec
    rcases hdec with ((h0 | h2) | h4) | h6
    · have h := checkDecoupleRunsAux_sound s 4 0 A 0 n B s' h0 hsle (Nat.zero_le _) hBodd hn' 0 le_rfl
      exact ⟨0, by omega, by omega⟩
    · rcases sharp_mul_three_pow_bitRuns1_ge_two (by omega : 1 ≤ B) with ⟨t, ht, hge⟩
      have h := checkDecoupleRunsAux_sound s 2 2 A 0 n B s' h2 hsle (Nat.zero_le _) hBodd hn' t ht
      exact ⟨t, by omega, by omega⟩
    · rcases sharp_mul_three_pow_bitRuns1_ge_three (by omega : 1 ≤ B) with ⟨t, ht, hge⟩
      have h := checkDecoupleRunsAux_sound s 1 4 A 0 n B s' h4 hsle (Nat.zero_le _) hBodd hn' t ht
      exact ⟨t, by omega, by omega⟩
    · rcases sharp_mul_three_pow_bitRuns1_ge_four (by omega : 1 ≤ B) with ⟨t, ht, hge⟩
      have h := checkDecoupleRunsAux_sound s 0 6 A 0 n B s' h6 hsle (Nat.zero_le _) hBodd hn' t ht
      exact ⟨t, by omega, by omega⟩

/-- Find minimal decoupling threshold `s ≥ startS` (within `20` steps) for `decouplesRuns3`. -/
private def findSRuns3 (A : ℤ) (isLastNeg : Bool) : ℕ → ℕ → ℕ
  | 0, s => s
  | fuel + 1, s => if decouplesRuns3 A s isLastNeg then s else findSRuns3 A isLastNeg fuel (s + 1)

/-- Compact `626`-node checker proving EVERY orbit-reduced `bitRuns1 ≤ 3` number escapes! -/
private def checkRuns3FromPos1 (X1 : ℕ) (p1 : ℕ) : Bool :=
  let A2 : ℤ := (X1 : ℤ) - (2 ^ p1 : ℤ)
  let s3 := findSRuns3 A2 false 20 (p1 + 1)
  decouplesRuns3 A2 s3 false &&
  (List.range (s3 - p1 - 1)).all fun i2 =>
    let a2 := i2 + 1
    let q1 := p1 + a2
    let X2 := X1 + 2 ^ p1 * (2 ^ a2 - 1)
    let s4 := findSRuns3 (X2 : ℤ) false 20 (q1 + 1)
    checkSyrEscRuns3 25 X2 &&
    decouplesRuns3 (X2 : ℤ) s4 false &&
    (List.range (s4 - q1 - 1)).all fun ig2 =>
      let g2 := ig2 + 1
      let p2 := q1 + g2
      let A3 : ℤ := (X2 : ℤ) - (2 ^ p2 : ℤ)
      let s5 := findSRuns3 A3 true 20 (p2 + 1)
      decouplesRuns3 A3 s5 true &&
      (List.range (s5 - p2 - 1)).all fun i3 =>
        let a3 := i3 + 1
        checkSyrEscRuns3 25 (X2 + 2 ^ p2 * (2 ^ a3 - 1))

private theorem checkRuns3FromPos1_sound {X1 p1 Y1 : ℕ}
    (hchk : checkRuns3FromPos1 X1 p1 = true)
    (hYodd : Y1 % 2 = 1) (hYruns : bitRuns1 Y1 ≤ 2) :
    ∃ t, syracuseIter t (X1 + 2 ^ p1 * Y1) = 1 ∨
      4 ≤ bitRuns1 (syracuseIter t (X1 + 2 ^ p1 * Y1)) := by
  unfold checkRuns3FromPos1 at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨hdecA2, hallA2⟩
  set A2 : ℤ := (X1 : ℤ) - (2 ^ p1 : ℤ)
  set s3 := findSRuns3 A2 false 20 (p1 + 1)
  have hYpos : 1 ≤ bitRuns1 Y1 := bitRuns1_pos_iff.mpr (by omega)
  have hcase : bitRuns1 Y1 = 1 ∨ bitRuns1 Y1 = 2 := by omega
  rcases hcase with hY1 | hY2
  · rcases eq_two_pow_sub_one_of_bitRuns1_eq_one hYodd hY1 with ⟨a2, ha2, rfl⟩
    by_cases ha2_big : s3 ≤ p1 + a2
    · have hn_eq : ((X1 + 2 ^ p1 * (2 ^ a2 - 1) : ℕ) : ℤ) = A2 + (2 ^ (p1 + a2) : ℤ) * (1 : ℕ) := by
        dsimp only [A2]
        have h1 : 1 ≤ 2 ^ a2 := Nat.one_le_pow a2 2 (by decide)
        zify [h1]; rw [pow_add]; ring
      rcases decouplesRuns3_sound hdecA2 ha2_big (by decide) (by simp) hn_eq with ⟨t, _, hge⟩
      exact ⟨t, Or.inr hge⟩
    · have hmem := hallA2 (a2 - 1) (by omega)
      rw [show a2 - 1 + 1 = a2 by omega] at hmem
      rcases checkSyrEscRuns3_sound 25 _ hmem.1.1 with ⟨t, _, hor⟩
      exact ⟨t, hor⟩
  · rcases eq_two_runs_of_bitRuns1_eq_two hYodd hY2 with ⟨a2, g2, a3, ha2, hg2, ha3, rfl⟩
    by_cases ha2_big : s3 ≤ p1 + a2
    · set B2 := 1 + 2 ^ g2 * (2 ^ a3 - 1)
      have hB2odd : B2 % 2 = 1 := by
        dsimp only [B2]
        have h2g : 2 ∣ 2 ^ g2 := by rw [show g2 = (g2 - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
        rcases h2g with ⟨u, hu⟩
        rw [hu, mul_assoc]; omega
      have hn_eq : ((X1 + 2 ^ p1 * ((2 ^ a2 - 1) + 2 ^ (a2 + g2) * (2 ^ a3 - 1)) : ℕ) : ℤ) =
          A2 + (2 ^ (p1 + a2) : ℤ) * B2 := by
        dsimp only [A2, B2]
        have h1 : 1 ≤ 2 ^ a2 := Nat.one_le_pow a2 2 (by decide)
        zify [h1]; rw [pow_add, pow_add]; ring
      rcases decouplesRuns3_sound hdecA2 ha2_big hB2odd (by simp) hn_eq with ⟨t, _, hge⟩
      exact ⟨t, Or.inr hge⟩
    · have hmem := hallA2 (a2 - 1) (by omega)
      rw [show a2 - 1 + 1 = a2 by omega] at hmem
      rcases hmem with ⟨⟨_, hdecX2⟩, hallX2⟩
      set q1 := p1 + a2
      set X2 := X1 + 2 ^ p1 * (2 ^ a2 - 1)
      set s4 := findSRuns3 (X2 : ℤ) false 20 (q1 + 1)
      have hn_X2 : X1 + 2 ^ p1 * ((2 ^ a2 - 1) + 2 ^ (a2 + g2) * (2 ^ a3 - 1)) =
          X2 + 2 ^ (q1 + g2) * (2 ^ a3 - 1) := by
        dsimp only [X2, q1]
        rw [mul_add, ← mul_assoc, ← pow_add, show p1 + (a2 + g2) = p1 + a2 + g2 by omega]; ring
      rw [hn_X2]
      by_cases hg2_big : s4 ≤ q1 + g2
      · have h3odd : (2 ^ a3 - 1) % 2 = 1 := by
          have h2a : 2 ∣ 2 ^ a3 := by rw [show a3 = (a3 - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
          have h2 : 2 ≤ 2 ^ a3 := by calc 2 = 2 ^ 1 := by norm_num
                                       _ ≤ 2 ^ a3 := Nat.pow_le_pow_right (by decide) ha3
          rcases h2a with ⟨u, hu⟩; omega
        have hn_eq : ((X2 + 2 ^ (q1 + g2) * (2 ^ a3 - 1) : ℕ) : ℤ) =
            (X2 : ℤ) + (2 ^ (q1 + g2) : ℤ) * ((2 ^ a3 - 1 : ℕ) : ℤ) := by push_cast; rfl
        rcases decouplesRuns3_sound hdecX2 hg2_big h3odd (by simp) hn_eq with ⟨t, _, hge⟩
        exact ⟨t, Or.inr hge⟩
      · have hmem2 := hallX2 (g2 - 1) (by omega)
        rw [show g2 - 1 + 1 = g2 by omega] at hmem2
        rcases hmem2 with ⟨hdecA3, hallA3⟩
        set p2 := q1 + g2
        set A3 : ℤ := (X2 : ℤ) - (2 ^ p2 : ℤ)
        set s5 := findSRuns3 A3 true 20 (p2 + 1)
        by_cases ha3_big : s5 ≤ p2 + a3
        · have hn_eq : ((X2 + 2 ^ p2 * (2 ^ a3 - 1) : ℕ) : ℤ) =
              A3 + (2 ^ (p2 + a3) : ℤ) * (1 : ℕ) := by
            dsimp only [A3]
            have h1 : 1 ≤ 2 ^ a3 := Nat.one_le_pow a3 2 (by decide)
            zify [h1]; rw [pow_add]; ring
          rcases decouplesRuns3_sound hdecA3 ha3_big (by decide) (fun _ => rfl) hn_eq with ⟨t, _, hge⟩
          exact ⟨t, Or.inr hge⟩
        · have hmem3 := hallA3 (a3 - 1) (by omega)
          rw [show a3 - 1 + 1 = a3 by omega] at hmem3
          rcases checkSyrEscRuns3_sound 25 _ hmem3 with ⟨t, _, hor⟩
          exact ⟨t, hor⟩

/-- **Theorem 1.9 (`every_odd_escapes_bitRuns1_le_three`) — Unconditional Zero-Sieve Escape from
`bitRuns1 ≤ 3` (Unbounded Popcount!)**:
for EVERY odd `n > 1`, there exists `t : ℕ` such that
`syracuseIter t n = 1 ∨ 4 ≤ bitRuns1 (syracuseIter t n)`! -/
theorem every_odd_escapes_bitRuns1_le_three {n : ℕ} (hodd : n % 2 = 1) (hgt : 1 < n) :
    ∃ t : ℕ, syracuseIter t n = 1 ∨ 4 ≤ bitRuns1 (syracuseIter t n) := by
  rcases orbit_reduces_to_low_bottom_gap hodd hgt with ⟨t₀, hgt₀, hodd₀, hcase⟩
  set m := syracuseIter t₀ n
  -- Suffices to show `m` escapes!
  suffices h : ∃ t₁, syracuseIter t₁ m = 1 ∨ 4 ≤ bitRuns1 (syracuseIter t₁ m) by
    rcases h with ⟨t₁, hor⟩
    refine ⟨t₀ + t₁, ?_⟩
    have hcomp : syracuseIter (t₀ + t₁) n = syracuseIter t₁ m := by
      dsimp only [m, syracuseIter]; rw [add_comm, Function.iterate_add_apply]
    rwa [hcomp]
  by_cases hm4 : 4 ≤ bitRuns1 m
  · exact ⟨0, Or.inr (by simpa [syracuseIter_zero] using hm4)⟩
  · rcases hcase with ⟨s, B, hs23, hBodd, hB1, hmeq⟩ | ⟨B, hBodd, hB1, hmeq⟩
    · -- `m = 1 + 2^s * B` (`s ∈ {2, 3}`): `bitRuns1 m = 1 + bitRuns1 B`, so `bitRuns1 B ≤ 2`!
      have hadd := bitRuns1_add_two_pow_of_lt (s := s) (A := 1) (B := B) (by omega)
        (by rcases hs23 with rfl | rfl <;> norm_num)
      rw [← hmeq, bitRuns1_one] at hadd
      have hBruns : bitRuns1 B ≤ 2 := by omega
      rw [hmeq]
      rcases hs23 with rfl | rfl
      · exact checkRuns3FromPos1_sound (by decide) hBodd hBruns
      · exact checkRuns3FromPos1_sound (by decide) hBodd hBruns
    · -- `m = 4 * B - 1`: if `B = 1` then `m = 3 → 5 → 1`; else `m = 3 + 2^(2 + g) * Y` (`bitRuns1 Y ≤ 2`)!
      by_cases hB_eq1 : B = 1
      · subst hB_eq1
        have hm3 : m = 3 := by omega
        exact ⟨2, Or.inl (by rw [hm3]; decide)⟩
      · set g := twoVal (B - 1)
        set Y := stripTwos (B - 1)
        have hYodd : Y % 2 = 1 := stripTwos_mod_two (by omega)
        have hYmul : 2 ^ g * Y = B - 1 := twoVal_mul_stripTwos (B - 1)
        have hg1 : 1 ≤ g := by dsimp only [g]; rw [twoVal_even (by omega) (by omega)]; omega
        have hm_eq : m = 3 + 2 ^ (2 + g) * Y := by
          have : 4 * B = 4 + 2 ^ (2 + g) * Y := by
            rw [show B = 1 + 2 ^ g * Y by omega, mul_add, mul_one, pow_add]; ring
          omega
        have hlt3 : 3 < 2 ^ (2 + g - 1) := by
          calc 3 < 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (2 + g - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hadd := bitRuns1_add_two_pow_of_lt (s := 2 + g) (A := 3) (B := Y) (by omega) hlt3
        rw [← hm_eq, show bitRuns1 3 = 1 by decide] at hadd
        have hYruns : bitRuns1 Y ≤ 2 := by omega
        have hdec3 : decouplesRuns3 3 11 false = true := by decide
        rw [hm_eq]
        by_cases hg_big : 11 ≤ 2 + g
        · rcases decouplesRuns3_sound hdec3 hg_big hYodd (by simp) (by rfl) with ⟨t, _, hge⟩
          exact ⟨t, Or.inr hge⟩
        · have hall3 : (List.range 8).all (fun ig => checkRuns3FromPos1 3 (2 + (ig + 1))) = true := by
            decide
          simp only [List.all_eq_true, List.mem_range] at hall3
          have hmem := hall3 (g - 1) (by omega)
          rw [show g - 1 + 1 = g by omega] at hmem
          exact checkRuns3FromPos1_sound hmem hYodd hYruns

/-- **Theorem 1.10 (`no_nontrivial_cycle_bitRuns1_le_three`) — Unconditional Zero-Sieve All-`K`
`bitRuns1 ≤ 3` Cycle Obstruction (Separating `3x + 1` from BOTH `3x - 1` Cycles!)**:
for EVERY `K ≥ 1` and EVERY nontrivial odd `3x + 1` `K`-cycle (`n₀ > 1`), there exists `j < K`
with **`4 ≤ bitRuns1 (syracuseIter j n₀)`** (`≥ 7` binary `0↔1` bit-transitions, on unbounded
popcount!) — explicitly contrasted with BOTH `3x - 1` cycles `{5, 7}` (`max bitRuns1 = 2`) AND
`{17, 25, 37, 55, 41, 61, 91}` (`max bitRuns1 = 3`)! -/
theorem no_nontrivial_cycle_bitRuns1_le_three {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 4 ≤ bitRuns1 (syracuseIter j n₀) := by
  have hn_mod : n₀ % 2 = 1 := Nat.odd_iff.mp hodd
  rcases every_odd_escapes_bitRuns1_le_three hn_mod hn with ⟨t, hor⟩
  have hper : ∀ m, syracuseIter m n₀ = syracuseIter (m % K) n₀ := by
    intro m
    have haux : ∀ q r, syracuseIter (K * q + r) n₀ = syracuseIter r n₀ := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        have hadd : K * (q + 1) + r = (K * q + r) + K := by ring
        rw [hadd]
        have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
        dsimp only [syracuseIter]
        rw [Function.iterate_add_apply, hcyc']
        exact ih
    conv_lhs => rw [← Nat.div_add_mod m K]
    exact haux (m / K) (m % K)
  rcases hor with h1 | hge
  · exfalso
    have hfix : ∀ d, syracuseIter d 1 = 1 := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih => rw [syracuseIter_succ', ih]; decide
    have hmult : syracuseIter (K * (t + 1)) n₀ = n₀ := by
      have haux : ∀ q, syracuseIter (K * q) n₀ = n₀ := by
        intro q; induction q with
        | zero => simp [syracuseIter_zero]
        | succ q ih =>
          rw [show K * (q + 1) = K * q + K by ring]
          have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
          dsimp only [syracuseIter]
          rw [Function.iterate_add_apply, hcyc']
          exact ih
      exact haux (t + 1)
    have hge_t : t ≤ K * (t + 1) := by nlinarith
    have hcomp : syracuseIter (K * (t + 1)) n₀ = syracuseIter (K * (t + 1) - t) (syracuseIter t n₀) := by
      dsimp only [syracuseIter]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge_t]
    rw [hcomp, h1, hfix] at hmult
    omega
  · refine ⟨t % K, Nat.mod_lt t (by omega), ?_⟩
    rw [← hper t]
    exact hge

/-- **Sharp `3x - 1` `bitRuns1 ≤ 3` Contrast Witness**:
BOTH nontrivial `3x - 1` cycles stay strictly inside `bitRuns1 ≤ 3`:
- `{5, 7}` has `max bitRuns1 = 2`,
- `{17, 25, 37, 55, 41, 61, 91}` has `max bitRuns1 = 3` (all 7 elements `≤ 3`, hitting `3` at `37, 41, 91`)! -/
theorem three_x_minus_one_bitRuns1_le_three_contrast :
    bitRuns1 5 ≤ 2 ∧ bitRuns1 7 ≤ 2 ∧
    bitRuns1 17 ≤ 3 ∧ bitRuns1 25 ≤ 3 ∧ bitRuns1 37 = 3 ∧
    bitRuns1 55 ≤ 3 ∧ bitRuns1 41 = 3 ∧ bitRuns1 61 ≤ 3 ∧ bitRuns1 91 = 3 := by
  decide

end BitRuns1EngineAndElimination

/-!
## §2. Exact Sharp `T_NAF*(4) = 6` & Unconditional Zero-Sieve All-`K` `nafWeight ≤ 5` Elimination
-/

section SharpTNaf4AndNafWeightFive

/-- Helper: an odd positive integer has `nafWeight B = 1` IF AND ONLY IF `B = 1`. -/
theorem eq_one_of_odd_nafWeight_eq_one {B : ℕ} (hBodd : B % 2 = 1) (hw : nafWeight B = 1) :
    B = 1 := by
  by_contra hne
  have hB3 : 3 ≤ B := by omega
  have hmod4 : B % 4 = 1 ∨ B % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · rw [nafWeight_mod4_eq1 h1] at hw
    have hpos : 1 ≤ nafWeight (B / 4) := nafWeight_pos_iff.mpr (by omega)
    omega
  · rw [nafWeight_mod4_eq3 h3] at hw
    have hpos : 1 ≤ nafWeight ((B + 1) / 4) := nafWeight_pos_iff.mpr (by omega)
    omega

/-- Signed NAF peel for odd `B ≥ 3`: write `B = ±1 + 2^g * B'` with `g ≥ 2`, `B'` odd,
and `nafWeight B = 1 + nafWeight B'`. -/
theorem odd_ge_three_naf_peel {B : ℕ} (hBodd : B % 2 = 1) (hB3 : 3 ≤ B) :
    ∃ (sgn : ℤ) (g B' : ℕ), (sgn = 1 ∨ sgn = -1) ∧ 2 ≤ g ∧ B' % 2 = 1 ∧ 1 ≤ B' ∧
      (B : ℤ) = sgn + (2 ^ g : ℤ) * B' ∧ nafWeight B = 1 + nafWeight B' := by
  have hmod4 : B % 4 = 1 ∨ B % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · set g := twoVal (B - 1)
    set B' := stripTwos (B - 1)
    have hB'odd : B' % 2 = 1 := stripTwos_mod_two (by omega)
    have hmul : 2 ^ g * B' = B - 1 := twoVal_mul_stripTwos (B - 1)
    have hg2 : 2 ≤ g := by
      dsimp only [g]
      rw [twoVal_even (by omega) (by omega), twoVal_even (by omega) (by omega)]; omega
    have hBeq : (B : ℤ) = (1 : ℤ) + (2 ^ g : ℤ) * B' := by
      have : B = 1 + 2 ^ g * B' := by omega
      exact_mod_cast this
    have h3le : 3 * (1 : ℤ).natAbs ≤ 2 ^ g := by
      calc 3 * 1 = 3 := by ring
        _ ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hg2
    have hadd := nafWeight_signed_add g 1 B' h3le
    rw [← hBeq, Int.natAbs_natCast, show (1 : ℤ).natAbs = 1 by rfl, nafWeight_one] at hadd
    exact ⟨1, g, B', Or.inl rfl, hg2, hB'odd, by omega, hBeq, hadd⟩
  · set g := twoVal (B + 1)
    set B' := stripTwos (B + 1)
    have hB'odd : B' % 2 = 1 := stripTwos_mod_two (by omega)
    have hmul : 2 ^ g * B' = B + 1 := twoVal_mul_stripTwos (B + 1)
    have hg2 : 2 ≤ g := by
      dsimp only [g]
      rw [twoVal_even (by omega) (by omega), twoVal_even (by omega) (by omega)]; omega
    have hBeq : (B : ℤ) = (-1 : ℤ) + (2 ^ g : ℤ) * B' := by
      have hcast : ((B + 1 : ℕ) : ℤ) = ((2 ^ g * B' : ℕ) : ℤ) := congrArg Nat.cast hmul.symm
      push_cast at hcast; linarith
    have h3le : 3 * (-1 : ℤ).natAbs ≤ 2 ^ g := by
      calc 3 * 1 = 3 := by ring
        _ ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hg2
    have hadd := nafWeight_signed_add g (-1) B' h3le
    rw [← hBeq, Int.natAbs_natCast, show (-1 : ℤ).natAbs = 1 by rfl, nafWeight_one] at hadd
    exact ⟨-1, g, B', Or.inr rfl, hg2, hB'odd, by omega, hBeq, hadd⟩

/-- Exact signed-NAF `×3` decoupling verifier for `T_NAF*(4) = 6` (`B = A + 2^s * C`). -/
private def checkMul3Naf4Decouple (A : ℤ) (s : ℕ) (isLast : Bool) : Bool :=
  let w0 := nafWeightAux 32 A.natAbs
  let w1 := nafWeightAux 32 (3 * A.natAbs)
  let w2 := nafWeightAux 32 (9 * A.natAbs)
  let w3 := nafWeightAux 32 (27 * A.natAbs)
  let w4 := nafWeightAux 32 (81 * A.natAbs)
  let w5 := nafWeightAux 32 (243 * A.natAbs)
  let okSize := decide (243 * A.natAbs < 4294967296)
  if isLast then
    okSize && (
      (decide (3 * A.natAbs ≤ 2 ^ s) && decide (4 ≤ w0)) ||
      (decide (9 * A.natAbs ≤ 2 ^ s) && decide (3 ≤ w1)) ||
      (decide (27 * A.natAbs ≤ 2 ^ s) && decide (3 ≤ w2)) ||
      (decide (81 * A.natAbs ≤ 2 ^ s) && decide (2 ≤ w3)) ||
      (decide (243 * A.natAbs ≤ 2 ^ s) && decide (2 ≤ w4)) ||
      (decide (729 * A.natAbs ≤ 2 ^ s) && decide (1 ≤ w5)))
  else
    okSize && (
      (decide (3 * A.natAbs ≤ 2 ^ s) && decide (5 ≤ w0)) ||
      (decide (9 * A.natAbs ≤ 2 ^ s) && (decide (5 ≤ w1) || (decide (3 ≤ w0) && decide (3 ≤ w1)))) ||
      (decide (27 * A.natAbs ≤ 2 ^ s) && decide (5 ≤ w2)) ||
      (decide (81 * A.natAbs ≤ 2 ^ s) &&
        (decide (5 ≤ w3) || (decide (2 ≤ w0) && decide (2 ≤ w1) && decide (2 ≤ w2) && decide (2 ≤ w3)))) ||
      (decide (243 * A.natAbs ≤ 2 ^ s) && decide (5 ≤ w4)) ||
      (decide (729 * A.natAbs ≤ 2 ^ s)))

private theorem checkMul3Naf4Decouple_sound {A : ℤ} {s s' B C : ℕ} {isLast : Bool}
    (hchk : checkMul3Naf4Decouple A s isLast = true)
    (hsle : s ≤ s') (hAne : A ≠ 0) (hC1 : 1 ≤ C) (hlast : isLast = true → C = 1)
    (hBeq : (B : ℤ) = A + (2 ^ s' : ℤ) * C) :
    ∃ t ≤ 6, 5 ≤ nafWeight (3 ^ t * B) := by
  have hstep : ∀ t : ℕ, 3 * (3 ^ t * A.natAbs) ≤ 2 ^ s →
      nafWeight (3 ^ t * B) = nafWeight (3 ^ t * A.natAbs) + nafWeight (3 ^ t * C) := by
    intro t hsep
    have hsep' : 3 * ((3 ^ t : ℤ) * A).natAbs ≤ 2 ^ s' := by
      have habs : ((3 ^ t : ℤ) * A).natAbs = 3 ^ t * A.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
      rw [habs]
      exact le_trans hsep (Nat.pow_le_pow_right (by decide) hsle)
    have hadd := nafWeight_signed_add s' ((3 ^ t : ℤ) * A) (3 ^ t * C) hsep'
    have hmul : ((3 ^ t : ℤ) * A + (2 ^ s' : ℤ) * (3 ^ t * C : ℕ)).natAbs = 3 ^ t * B := by
      have hz : (3 ^ t : ℤ) * A + (2 ^ s' : ℤ) * (3 ^ t * C : ℕ) = ((3 ^ t * B : ℕ) : ℤ) := by
        push_cast; rw [hBeq]; ring
      rw [hz, Int.natAbs_natCast]
    have habs : ((3 ^ t : ℤ) * A).natAbs = 3 ^ t * A.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    rw [hmul, habs] at hadd
    exact hadd
  unfold checkMul3Naf4Decouple at hchk
  dsimp only at hchk
  split_ifs at hchk with hln
  · have hCeq : C = 1 := hlast hln
    subst hCeq
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hok, (((((h0 | h1) | h2) | h3) | h4) | h5)⟩
    · refine ⟨0, by omega, ?_⟩
      have ha := hstep 0 (by simpa using h0.1)
      have hw : nafWeightAux 32 A.natAbs = nafWeight A.natAbs :=
        (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
      rw [ha, pow_zero, one_mul, one_mul, nafWeight_one]; omega
    · refine ⟨1, by omega, ?_⟩
      have ha := hstep 1 (by rw [show 3 * (3 ^ 1 * A.natAbs) = 9 * A.natAbs by ring]; exact h1.1)
      have hw : nafWeightAux 32 (3 * A.natAbs) = nafWeight (3 * A.natAbs) :=
        (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
      rw [ha, pow_one, mul_one, show nafWeight 3 = 2 by decide]; omega
    · refine ⟨2, by omega, ?_⟩
      have ha := hstep 2 (by rw [show 3 * (3 ^ 2 * A.natAbs) = 27 * A.natAbs by ring]; exact h2.1)
      have hw : nafWeightAux 32 (9 * A.natAbs) = nafWeight (9 * A.natAbs) :=
        (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
      rw [ha, show 3 ^ 2 = 9 by norm_num, mul_one, show nafWeight 9 = 2 by decide]; omega
    · refine ⟨3, by omega, ?_⟩
      have ha := hstep 3 (by rw [show 3 * (3 ^ 3 * A.natAbs) = 81 * A.natAbs by ring]; exact h3.1)
      have hw : nafWeightAux 32 (27 * A.natAbs) = nafWeight (27 * A.natAbs) :=
        (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
      rw [ha, show 3 ^ 3 = 27 by norm_num, mul_one, show nafWeight 27 = 3 by decide]; omega
    · refine ⟨4, by omega, ?_⟩
      have ha := hstep 4 (by rw [show 3 * (3 ^ 4 * A.natAbs) = 243 * A.natAbs by ring]; exact h4.1)
      have hw : nafWeightAux 32 (81 * A.natAbs) = nafWeight (81 * A.natAbs) :=
        (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
      rw [ha, show 3 ^ 4 = 81 by norm_num, mul_one, show nafWeight 81 = 3 by decide]; omega
    · refine ⟨5, by omega, ?_⟩
      have ha := hstep 5 (by rw [show 3 * (3 ^ 5 * A.natAbs) = 729 * A.natAbs by ring]; exact h5.1)
      have hw : nafWeightAux 32 (243 * A.natAbs) = nafWeight (243 * A.natAbs) :=
        (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
      rw [ha, show 3 ^ 5 = 243 by norm_num, mul_one, show nafWeight 243 = 4 by decide]; omega
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hok, (((((h0 | h1) | h2) | h3) | h4) | h5)⟩
    · refine ⟨0, by omega, ?_⟩
      have ha := hstep 0 (by simpa using h0.1)
      have hw : nafWeightAux 32 A.natAbs = nafWeight A.natAbs :=
        (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
      rw [ha, pow_zero, one_mul]; omega
    · rcases h1 with ⟨hsep, hw1 | ⟨hw0, hw1⟩⟩
      · refine ⟨1, by omega, ?_⟩
        have ha := hstep 1 (by rw [show 3 * (3 ^ 1 * A.natAbs) = 9 * A.natAbs by ring]; exact hsep)
        have hw : nafWeightAux 32 (3 * A.natAbs) = nafWeight (3 * A.natAbs) :=
          (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
        rw [ha, pow_one]; omega
      · rcases exists_mul_three_pow_nafWeight_gt 1 (by decide) C hC1 with ⟨t, ht, hgeC⟩
        have ht1 : t ≤ 1 := by simpa [nafMul3Steps] using ht
        refine ⟨t, by omega, ?_⟩
        have ht01 : t = 0 ∨ t = 1 := by omega
        rcases ht01 with rfl | rfl
        · have ha := hstep 0 (by omega)
          have hw : nafWeightAux 32 A.natAbs = nafWeight A.natAbs :=
            (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
          rw [ha]; simp only [pow_zero, one_mul] at hgeC ⊢; omega
        · have ha := hstep 1 (by rw [show 3 * (3 ^ 1 * A.natAbs) = 9 * A.natAbs by ring]; exact hsep)
          have hw : nafWeightAux 32 (3 * A.natAbs) = nafWeight (3 * A.natAbs) :=
            (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
          rw [ha]; simp only [pow_one] at hgeC ⊢; omega
    · refine ⟨2, by omega, ?_⟩
      have ha := hstep 2 (by rw [show 3 * (3 ^ 2 * A.natAbs) = 27 * A.natAbs by ring]; exact h2.1)
      have hw : nafWeightAux 32 (9 * A.natAbs) = nafWeight (9 * A.natAbs) :=
        (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
      rw [ha, show 3 ^ 2 = 9 by norm_num]; omega
    · rcases h3 with ⟨hsep, hw3 | ⟨⟨⟨hw0, hw1⟩, hw2⟩, hw3⟩⟩
      · refine ⟨3, by omega, ?_⟩
        have ha := hstep 3 (by rw [show 3 * (3 ^ 3 * A.natAbs) = 81 * A.natAbs by ring]; exact hsep)
        have hw : nafWeightAux 32 (27 * A.natAbs) = nafWeight (27 * A.natAbs) :=
          (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
        rw [ha, show 3 ^ 3 = 27 by norm_num]; omega
      · rcases sharp_mul_three_pow_nafWeight_gt_two hC1 with ⟨t, ht, hgeC⟩
        refine ⟨t, by omega, ?_⟩
        interval_cases t
        · have ha := hstep 0 (by omega)
          have hw : nafWeightAux 32 A.natAbs = nafWeight A.natAbs :=
            (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
          rw [ha]; simp only [pow_zero, one_mul] at hgeC ⊢; omega
        · have ha := hstep 1 (by omega)
          have hw : nafWeightAux 32 (3 * A.natAbs) = nafWeight (3 * A.natAbs) :=
            (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
          rw [ha]; simp only [pow_one] at hgeC ⊢; omega
        · have ha := hstep 2 (by omega)
          have hw : nafWeightAux 32 (9 * A.natAbs) = nafWeight (9 * A.natAbs) :=
            (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
          rw [ha]; simp only [show 3 ^ 2 = 9 by norm_num] at hgeC ⊢; omega
        · have ha := hstep 3 (by rw [show 3 * (3 ^ 3 * A.natAbs) = 81 * A.natAbs by ring]; exact hsep)
          have hw : nafWeightAux 32 (27 * A.natAbs) = nafWeight (27 * A.natAbs) :=
            (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
          rw [ha]; simp only [show 3 ^ 3 = 27 by norm_num] at hgeC ⊢; omega
    · refine ⟨4, by omega, ?_⟩
      have ha := hstep 4 (by rw [show 3 * (3 ^ 4 * A.natAbs) = 243 * A.natAbs by ring]; exact h4.1)
      have hw : nafWeightAux 32 (81 * A.natAbs) = nafWeight (81 * A.natAbs) :=
        (nafWeight_eq_aux_of_lt_two_pow (f := 32) (by norm_num; omega)).symm
      rw [ha, show 3 ^ 4 = 81 by norm_num]; omega
    · rcases sharp_mul_three_pow_nafWeight_gt_three hC1 with ⟨t, ht, hgeC⟩
      refine ⟨t, by omega, ?_⟩
      have h3t_le : 3 ^ t ≤ 243 := by interval_cases t <;> norm_num
      have ha := hstep t (by
        calc 3 * (3 ^ t * A.natAbs) ≤ 3 * (243 * A.natAbs) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ h3t_le)
          _ = 729 * A.natAbs := by ring
          _ ≤ 2 ^ s := h5)
      have hApos : 1 ≤ nafWeight (3 ^ t * A.natAbs) :=
        nafWeight_pos_iff.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) (Int.natAbs_pos.mpr hAne))
      omega

private def findSMul3Naf4 (A : ℤ) (isLast : Bool) : ℕ → ℕ → ℕ
  | 0, s => s
  | fuel + 1, s => if checkMul3Naf4Decouple A s isLast then s else findSMul3Naf4 A isLast fuel (s + 1)

private def checkMul3NafEscFast (M : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < 4294967296) && decide (M + 1 ≤ nafWeightAux 32 x)
  | T + 1, x =>
    (decide (x < 4294967296) && decide (M + 1 ≤ nafWeightAux 32 x)) ||
    checkMul3NafEscFast M T (3 * x)

private theorem checkMul3NafEscFast_sound (M : ℕ) :
    ∀ (T x : ℕ), checkMul3NafEscFast M T x = true →
      ∃ t ≤ T, M + 1 ≤ nafWeight (3 ^ t * x) := by
  intro T
  induction T with
  | zero =>
    intro x h
    simp only [checkMul3NafEscFast, Bool.and_eq_true, decide_eq_true_eq] at h
    have hlt' : x < 2 ^ 32 := by norm_num; exact h.1
    have hw := nafWeight_eq_aux_of_lt_two_pow (f := 32) hlt'
    exact ⟨0, le_rfl, by rw [pow_zero, one_mul, hw]; exact h.2⟩
  | succ T ih =>
    intro x h
    simp only [checkMul3NafEscFast, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hlt, hge⟩ | hrec
    · have hlt' : x < 2 ^ 32 := by norm_num; exact hlt
      have hw := nafWeight_eq_aux_of_lt_two_pow (f := 32) hlt'
      exact ⟨0, Nat.zero_le _, by rw [pow_zero, one_mul, hw]; exact hge⟩
    · rcases ih (3 * x) hrec with ⟨t, ht, hgt⟩
      exact ⟨t + 1, by omega, by rwa [pow_succ, mul_assoc]⟩

/-- Recursive `930`-node tree verifier for `T_NAF*(4) = 6`. -/
private def checkTNaf4Tree : ℕ → ℤ → ℕ → Bool
  | 0, A, _ => if 0 < A then checkMul3NafEscFast 4 6 A.toNat else true
  | rem + 1, A, lastE =>
    let isLast := (rem == 0)
    let sLim := findSMul3Naf4 A isLast 16 (lastE + 2)
    (if 0 < A then checkMul3NafEscFast 4 6 A.toNat else true) &&
    checkMul3Naf4Decouple A sLim isLast &&
    (List.range (sLim - (lastE + 2))).all fun i =>
      let e := lastE + 2 + i
      checkTNaf4Tree rem (A + (2 ^ e : ℤ)) e &&
      (if isLast then true else checkTNaf4Tree rem (A - (2 ^ e : ℤ)) e)

private theorem checkTNaf4Tree_sound :
    ∀ (rem : ℕ) (A : ℤ) (lastE B C e : ℕ),
      checkTNaf4Tree rem A lastE = true →
      A % 2 = 1 → 3 * A.natAbs < 2 ^ (lastE + 2) →
      lastE + 2 ≤ e → C % 2 = 1 → 1 ≤ C → nafWeight C ≤ rem →
      (B : ℤ) = A + (2 ^ e : ℤ) * C →
      ∃ t ≤ 6, 5 ≤ nafWeight (3 ^ t * B) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ C _ _ _ _ _ _ hC1 hw _
    have hpos : 1 ≤ nafWeight C := nafWeight_pos_iff.mpr (by omega)
    omega
  | succ rem ih =>
    intro A lastE B C e hchk hAodd hAbound he hCodd hC1 hCrem hBeq
    unfold checkTNaf4Tree at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
    rcases hchk with ⟨⟨_, hdec⟩, hall⟩
    set isLast := (rem == 0)
    set sLim := findSMul3Naf4 A isLast 16 (lastE + 2)
    have hAne : A ≠ 0 := by intro h0; subst h0; omega
    have hlast : isLast = true → C = 1 := by
      intro hl
      have hrem0 : rem = 0 := by simpa [isLast] using hl
      have hw1 : nafWeight C = 1 := by
        have := nafWeight_pos_iff.mpr (by omega : 0 < C); omega
      exact eq_one_of_odd_nafWeight_eq_one hCodd hw1
    by_cases he_big : sLim ≤ e
    · exact checkMul3Naf4Decouple_sound hdec he_big hAne hC1 hlast hBeq
    · have hpair := hall (e - (lastE + 2)) (by omega)
      rw [show lastE + 2 + (e - (lastE + 2)) = e by omega] at hpair
      have h3Ale : 3 * A.natAbs < 2 ^ e :=
        lt_of_lt_of_le hAbound (Nat.pow_le_pow_right (by decide) he)
      by_cases hC_eq1 : C = 1
      · subst hC_eq1
        have hBpos : 0 < A + (2 ^ e : ℤ) := by
          have hlt_z : (A.natAbs : ℤ) < (2 ^ e : ℤ) := by
            exact_mod_cast (show A.natAbs < 2 ^ e by omega)
          rcases Int.natAbs_eq A with h | h <;> omega
        have hchk_self : checkMul3NafEscFast 4 6 (A + (2 ^ e : ℤ)).toNat = true := by
          have h1 := hpair.1
          cases rem with
          | zero =>
            unfold checkTNaf4Tree at h1
            simp only [hBpos, ↓reduceIte] at h1
            exact h1
          | succ rem' =>
            unfold checkTNaf4Tree at h1
            simp only [Bool.and_eq_true, hBpos, ↓reduceIte] at h1
            exact h1.1.1
        have htoNat : (A + (2 ^ e : ℤ)).toNat = B := by
          have : (B : ℤ) = A + (2 ^ e : ℤ) := by simpa using hBeq
          omega
        rw [htoNat] at hchk_self
        exact checkMul3NafEscFast_sound 4 6 B hchk_self
      · have hC3 : 3 ≤ C := by omega
        have hrem_ne : rem ≠ 0 := by
          intro h0; subst h0
          have hw1 : nafWeight C = 1 := by
            have := nafWeight_pos_iff.mpr (by omega : 0 < C); omega
          exact hC_eq1 (eq_one_of_odd_nafWeight_eq_one hCodd hw1)
        have hnotLast : isLast = false := by simp [isLast, hrem_ne]
        rcases odd_ge_three_naf_peel hCodd hC3 with ⟨sgn, g, C', hsgn, hg2, hC'odd, hC'1, hCeq, hCnaf⟩
        have hC'rem : nafWeight C' ≤ rem := by omega
        have h2e_ev : (2 : ℤ) ∣ (2 : ℤ) ^ e := by
          rw [show e = (e - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
        rcases hsgn with rfl | rfl
        · have hA'_odd : (A + (2 ^ e : ℤ)) % 2 = 1 := by
            rcases h2e_ev with ⟨u, hu⟩; rw [hu]; omega
          have hA'_bd : 3 * (A + (2 ^ e : ℤ)).natAbs < 2 ^ (e + 2) := by
            have htri : (A + (2 ^ e : ℤ)).natAbs ≤ A.natAbs + 2 ^ e := by
              have := Int.natAbs_add_le A (2 ^ e : ℤ)
              simpa using this
            have h4 : 2 ^ (e + 2) = 4 * 2 ^ e := by rw [pow_add]; ring
            omega
          have hBeq' : (B : ℤ) = (A + (2 ^ e : ℤ)) + (2 ^ (e + g) : ℤ) * C' := by
            rw [hBeq, hCeq, pow_add]; ring
          exact ih (A + (2 ^ e : ℤ)) e B C' (e + g) hpair.1 hA'_odd hA'_bd
            (by omega) hC'odd hC'1 hC'rem hBeq'
        · have hchk_m : checkTNaf4Tree rem (A - (2 ^ e : ℤ)) e = true := by
            simpa [hnotLast] using hpair.2
          have hA'_odd : (A - (2 ^ e : ℤ)) % 2 = 1 := by
            rcases h2e_ev with ⟨u, hu⟩; rw [hu]; omega
          have hA'_bd : 3 * (A - (2 ^ e : ℤ)).natAbs < 2 ^ (e + 2) := by
            have htri : (A - (2 ^ e : ℤ)).natAbs ≤ A.natAbs + 2 ^ e := by
              have := Int.natAbs_sub_le A (2 ^ e : ℤ)
              simpa using this
            have h4 : 2 ^ (e + 2) = 4 * 2 ^ e := by rw [pow_add]; ring
            omega
          have hBeq' : (B : ℤ) = (A - (2 ^ e : ℤ)) + (2 ^ (e + g) : ℤ) * C' := by
            rw [hBeq, hCeq, pow_add]; ring
          exact ih (A - (2 ^ e : ℤ)) e B C' (e + g) hchk_m hA'_odd hA'_bd
            (by omega) hC'odd hC'1 hC'rem hBeq'

/-- **Theorem 2.1 (`sharp_mul_three_pow_nafWeight_gt_four`) — Exact Sharp `T_NAF*(4) = 6`**:
for EVERY `B ≥ 1`, `∃ t ≤ 6, 5 ≤ nafWeight (3 ^ t * B)` (930-node certificate; sharp at `B = 1`
since `nafWeight (3^5) = 4` and `nafWeight (3^6) = 5`!)! -/
theorem sharp_mul_three_pow_nafWeight_gt_four {B : ℕ} (hB : 1 ≤ B) :
    ∃ t ≤ 6, 5 ≤ nafWeight (3 ^ t * B) := by
  set B' := stripTwos B
  have hB_eq : 2 ^ twoVal B * B' = B := twoVal_mul_stripTwos B
  have hB'_odd : B' % 2 = 1 := stripTwos_mod_two hB
  have hred : ∀ t, nafWeight (3 ^ t * B) = nafWeight (3 ^ t * B') := fun t => by
    rw [← hB_eq, show 3 ^ t * (2 ^ twoVal B * B') = 2 ^ twoVal B * (3 ^ t * B') by ring,
        nafWeight_two_pow_mul]
  by_cases h5 : 5 ≤ nafWeight B'
  · exact ⟨0, Nat.zero_le _, by rw [hred 0, pow_zero, one_mul]; exact h5⟩
  · by_cases hB1 : B' = 1
    · exact ⟨6, le_rfl, by rw [hred 6, hB1, mul_one]; decide⟩
    · rcases odd_ge_three_naf_peel hB'_odd (by omega) with ⟨sgn, g, C, hsgn, hg2, hCodd, hC1, hBeq, hnaf⟩
      have hC3 : nafWeight C ≤ 3 := by omega
      have htree_pos : checkTNaf4Tree 3 1 0 = true := by decide
      have htree_neg : checkTNaf4Tree 3 (-1) 0 = true := by decide
      rcases hsgn with rfl | rfl
      · rcases checkTNaf4Tree_sound 3 1 0 B' C g htree_pos (by decide) (by decide)
            hg2 hCodd hC1 hC3 hBeq with ⟨t, ht, hge⟩
        exact ⟨t, ht, by rwa [hred t]⟩
      · rcases checkTNaf4Tree_sound 3 (-1) 0 B' C g htree_neg (by decide) (by decide)
            hg2 hCodd hC1 hC3 hBeq with ⟨t, ht, hge⟩
        exact ⟨t, ht, by rwa [hred t]⟩

/-! ### Unconditional Zero-Sieve All-`K` `nafWeight ≤ 5` Elimination (`3,915` Sharded Nodes!) -/

/-- Fast Syracuse escape checker for `nafWeight ≤ 5`: checks `x = 1` or `nafWeight x ≥ 6` within `K` steps. -/
private def checkSyrEscNaf5 : ℕ → ℕ → Bool
  | 0, x => decide (x = 1) || (decide (x < 4294967296) && decide (6 ≤ nafWeightAux 32 x))
  | K + 1, x =>
    decide (x = 1) ||
    (decide (x < 4294967296) && decide (6 ≤ nafWeightAux 32 x)) ||
    (let y := stripTwosFast 32 (3 * x + 1)
     decide (y % 2 = 1) && checkSyrEscNaf5 K y)

private theorem checkSyrEscNaf5_sound :
    ∀ (K x : ℕ), checkSyrEscNaf5 K x = true →
      ∃ t ≤ K, syracuseIter t x = 1 ∨ 6 ≤ nafWeight (syracuseIter t x) := by
  intro K
  induction K with
  | zero =>
    intro x h
    simp only [checkSyrEscNaf5, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | ⟨hlt, hge⟩
    · exact ⟨0, le_rfl, Or.inl rfl⟩
    · have hlt' : x < 2 ^ 32 := by norm_num; exact hlt
      have hw := nafWeight_eq_aux_of_lt_two_pow (f := 32) hlt'
      exact ⟨0, le_rfl, Or.inr (by rw [syracuseIter_zero, hw]; exact hge)⟩
  | succ K ih =>
    intro x h
    simp only [checkSyrEscNaf5, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (rfl | ⟨hlt, hge⟩) | ⟨hodd, hrec⟩
    · exact ⟨0, Nat.zero_le _, Or.inl rfl⟩
    · have hlt' : x < 2 ^ 32 := by norm_num; exact hlt
      have hw := nafWeight_eq_aux_of_lt_two_pow (f := 32) hlt'
      exact ⟨0, Nat.zero_le _, Or.inr (by rw [syracuseIter_zero, hw]; exact hge)⟩
    · have hy_eq : stripTwosFast 32 (3 * x + 1) = syracuseStep x :=
        (stripTwosFast_and_twoValFast_sound 32 (3 * x + 1) (by omega) hodd).1
      rw [hy_eq] at hrec
      rcases ih (syracuseStep x) hrec with ⟨t, ht, hor⟩
      refine ⟨t + 1, by omega, ?_⟩
      simpa [syracuseIter, Function.iterate_succ_apply] using hor

/-- Exact signed-NAF Syracuse decoupling verifier for `nafWeight ≤ 5`. -/
private def checkDecoupleNafAux (s : ℕ) (minW : ℕ) : ℕ → ℤ → ℕ → Bool
  | 0, cur, cumV =>
    decide (cur % 2 = 1) && decide (cumV ≤ s) &&
    decide (cur.natAbs < 4294967296) &&
    decide (3 * cur.natAbs ≤ 2 ^ (s - cumV)) &&
    decide (minW ≤ nafWeightAux 32 cur.natAbs)
  | rem + 1, cur, cumV =>
    let step := syrIntStepFast cur
    decide (cur % 2 = 1) && decide (cumV ≤ s) &&
    decide (cur.natAbs < 4294967296) &&
    decide (3 * cur.natAbs ≤ 2 ^ (s - cumV)) &&
    decide (minW ≤ nafWeightAux 32 cur.natAbs) &&
    decide (step.1 % 2 = 1) && decide (cumV + step.2 < s) &&
    checkDecoupleNafAux s minW rem step.1 (cumV + step.2)

private def checkDecoupleNafLast (s : ℕ) : ℕ → ℕ → ℤ → ℕ → Bool
  | 0, tIdx, cur, cumV =>
    decide (cur % 2 = 1) && decide (cumV ≤ s) &&
    decide (cur.natAbs < 4294967296) &&
    decide (3 * cur.natAbs ≤ 2 ^ (s - cumV)) &&
    decide (6 ≤ nafWeightAux 32 cur.natAbs + nafWeightAux 32 (3 ^ tIdx))
  | rem + 1, tIdx, cur, cumV =>
    let step := syrIntStepFast cur
    decide (cur % 2 = 1) && decide (step.1 % 2 = 1) && decide (cumV + step.2 < s) &&
    checkDecoupleNafLast s rem (tIdx + 1) step.1 (cumV + step.2)

private theorem checkDecoupleNafAux_sound (s minW : ℕ) :
    ∀ (rem : ℕ) (cur : ℤ) (cumV : ℕ) (n B s' : ℕ),
      checkDecoupleNafAux s minW rem cur cumV = true →
      s ≤ s' → cumV ≤ s → B % 2 = 1 →
      (n : ℤ) = cur + (2 ^ (s' - cumV) : ℤ) * B →
      ∀ t ≤ rem, minW + nafWeight (3 ^ t * B) ≤ nafWeight (syracuseIter t n) := by
  intro rem
  induction rem with
  | zero =>
    intro cur cumV n B s' hchk hsle _ hBodd hn t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp only [checkDecoupleNafAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨_, _⟩, hlt⟩, hsep⟩, hmin⟩
    have hsep' : 3 * cur.natAbs ≤ 2 ^ (s' - cumV) :=
      le_trans hsep (Nat.pow_le_pow_right (by decide) (by omega))
    have hadd := nafWeight_signed_add (s' - cumV) cur B hsep'
    rw [← hn, Int.natAbs_natCast] at hadd
    have hw : nafWeightAux 32 cur.natAbs = nafWeight cur.natAbs :=
      (nafWeight_eq_aux_of_lt_two_pow (by norm_num; exact hlt)).symm
    simp only [syracuseIter_zero, pow_zero, one_mul]
    omega
  | succ rem ih =>
    intro cur cumV n B s' hchk hsle _ hBodd hn t ht
    simp only [checkDecoupleNafAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hodd, _⟩, hlt⟩, hsep⟩, hmin⟩, hA'odd⟩, hvlt⟩, hrec⟩
    cases t with
    | zero =>
      have hsep' : 3 * cur.natAbs ≤ 2 ^ (s' - cumV) :=
        le_trans hsep (Nat.pow_le_pow_right (by decide) (by omega))
      have hadd := nafWeight_signed_add (s' - cumV) cur B hsep'
      rw [← hn, Int.natAbs_natCast] at hadd
      have hw : nafWeightAux 32 cur.natAbs = nafWeight cur.natAbs :=
        (nafWeight_eq_aux_of_lt_two_pow (by norm_num; exact hlt)).symm
      simp only [syracuseIter_zero, pow_zero, one_mul]
      omega
    | succ t =>
      have hstep := syracuseStep_exact_signed_decouple hodd hBodd hn hA'odd (by omega)
      have hsub_eq : s' - cumV - (syrIntStepFast cur).2 = s' - (cumV + (syrIntStepFast cur).2) := by
        omega
      rw [hsub_eq] at hstep
      have hih := ih (syrIntStepFast cur).1 (cumV + (syrIntStepFast cur).2)
        (syracuseStep n) (3 * B) s' hrec hsle (by omega) (by omega) hstep t (by omega)
      have hmul : 3 ^ t * (3 * B) = 3 ^ (t + 1) * B := by rw [pow_succ]; ring
      rw [hmul] at hih
      simpa [syracuseIter, Function.iterate_succ_apply] using hih

private theorem checkDecoupleNafLast_sound (s : ℕ) :
    ∀ (rem tIdx : ℕ) (cur : ℤ) (cumV : ℕ) (n s' : ℕ),
      checkDecoupleNafLast s rem tIdx cur cumV = true →
      s ≤ s' → cumV ≤ s → tIdx + rem ≤ 6 →
      (n : ℤ) = cur + (2 ^ (s' - cumV) : ℤ) * (3 ^ tIdx) →
      6 ≤ nafWeight (syracuseIter rem n) := by
  intro rem
  induction rem with
  | zero =>
    intro tIdx cur cumV n s' hchk hsle _ ht6 hn
    simp only [checkDecoupleNafLast, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨_, _⟩, hlt⟩, hsep⟩, hge6⟩
    have hsep' : 3 * cur.natAbs ≤ 2 ^ (s' - cumV) :=
      le_trans hsep (Nat.pow_le_pow_right (by decide) (by omega))
    have hadd := nafWeight_signed_add (s' - cumV) cur (3 ^ tIdx) hsep'
    have hn' : cur + (2 ^ (s' - cumV) : ℤ) * ((3 ^ tIdx : ℕ) : ℤ) = (n : ℤ) := by simpa using hn.symm
    rw [hn', Int.natAbs_natCast] at hadd
    have hwA : nafWeightAux 32 cur.natAbs = nafWeight cur.natAbs :=
      (nafWeight_eq_aux_of_lt_two_pow (by norm_num; exact hlt)).symm
    have h3t_lt : 3 ^ tIdx < 2 ^ 32 := by
      have : 3 ^ tIdx ≤ 3 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega); omega
    have hw3 : nafWeightAux 32 (3 ^ tIdx) = nafWeight (3 ^ tIdx) :=
      (nafWeight_eq_aux_of_lt_two_pow h3t_lt).symm
    rw [syracuseIter_zero, hadd]
    omega
  | succ rem ih =>
    intro tIdx cur cumV n s' hchk hsle _ ht6 hn
    simp only [checkDecoupleNafLast, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hodd, hA'odd⟩, hvlt⟩, hrec⟩
    have h3t_odd : 3 ^ tIdx % 2 = 1 := three_pow_mod_two tIdx
    have hstep := syracuseStep_exact_signed_decouple (B := 3 ^ tIdx) hodd h3t_odd
      (by simpa using hn) hA'odd (by omega)
    have hsub_eq : s' - cumV - (syrIntStepFast cur).2 = s' - (cumV + (syrIntStepFast cur).2) := by
      omega
    rw [hsub_eq] at hstep
    have hmul : ((3 * 3 ^ tIdx : ℕ) : ℤ) = (3 : ℤ) ^ (tIdx + 1) := by
      push_cast; rw [pow_succ']
    rw [hmul] at hstep
    have hih := ih (tIdx + 1) (syrIntStepFast cur).1 (cumV + (syrIntStepFast cur).2)
      (syracuseStep n) s' hrec hsle (by omega) (by omega) hstep
    simpa [syracuseIter, Function.iterate_succ_apply] using hih

private def decouplesNaf5 (A : ℤ) (s : ℕ) (isLast : Bool) : Bool :=
  if isLast then
    checkDecoupleNafLast s 0 0 A 0 || checkDecoupleNafLast s 1 0 A 0 ||
    checkDecoupleNafLast s 2 0 A 0 || checkDecoupleNafLast s 3 0 A 0 ||
    checkDecoupleNafLast s 4 0 A 0 || checkDecoupleNafLast s 5 0 A 0 ||
    checkDecoupleNafLast s 6 0 A 0
  else
    checkDecoupleNafAux s 6 0 A 0 || checkDecoupleNafAux s 4 1 A 0 ||
    checkDecoupleNafAux s 3 3 A 0 || checkDecoupleNafAux s 2 5 A 0 ||
    checkDecoupleNafAux s 1 6 A 0

private theorem decouplesNaf5_sound {A : ℤ} {s s' n B : ℕ} {isLast : Bool}
    (hdec : decouplesNaf5 A s isLast = true) (hsle : s ≤ s')
    (hBodd : B % 2 = 1) (hlast : isLast = true → B = 1)
    (hn : (n : ℤ) = A + (2 ^ s' : ℤ) * B) :
    ∃ t ≤ 6, 6 ≤ nafWeight (syracuseIter t n) := by
  unfold decouplesNaf5 at hdec
  split_ifs at hdec with hln
  · have hB1 : B = 1 := hlast hln
    subst hB1
    have hn' : (n : ℤ) = A + (2 ^ (s' - 0) : ℤ) * (3 ^ 0) := by simpa using hn
    simp only [Bool.or_eq_true] at hdec
    rcases hdec with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
    · exact ⟨0, by omega, checkDecoupleNafLast_sound s 0 0 A 0 n s' h0 hsle (Nat.zero_le _) (by omega) hn'⟩
    · exact ⟨1, by omega, checkDecoupleNafLast_sound s 1 0 A 0 n s' h1 hsle (Nat.zero_le _) (by omega) hn'⟩
    · exact ⟨2, by omega, checkDecoupleNafLast_sound s 2 0 A 0 n s' h2 hsle (Nat.zero_le _) (by omega) hn'⟩
    · exact ⟨3, by omega, checkDecoupleNafLast_sound s 3 0 A 0 n s' h3 hsle (Nat.zero_le _) (by omega) hn'⟩
    · exact ⟨4, by omega, checkDecoupleNafLast_sound s 4 0 A 0 n s' h4 hsle (Nat.zero_le _) (by omega) hn'⟩
    · exact ⟨5, by omega, checkDecoupleNafLast_sound s 5 0 A 0 n s' h5 hsle (Nat.zero_le _) (by omega) hn'⟩
    · exact ⟨6, by omega, checkDecoupleNafLast_sound s 6 0 A 0 n s' h6 hsle (Nat.zero_le _) (by omega) hn'⟩
  · have hn' : (n : ℤ) = A + (2 ^ (s' - 0) : ℤ) * B := by simpa using hn
    simp only [Bool.or_eq_true] at hdec
    rcases hdec with (((h0 | h1) | h3) | h5) | h6
    · have h := checkDecoupleNafAux_sound s 6 0 A 0 n B s' h0 hsle (Nat.zero_le _) hBodd hn' 0 le_rfl
      exact ⟨0, by omega, by omega⟩
    · rcases exists_mul_three_pow_nafWeight_gt 1 (by decide) B (by omega) with ⟨t, ht, hgeB⟩
      have ht1 : t ≤ 1 := by simpa [nafMul3Steps] using ht
      have h := checkDecoupleNafAux_sound s 4 1 A 0 n B s' h1 hsle (Nat.zero_le _) hBodd hn' t ht1
      exact ⟨t, by omega, by omega⟩
    · rcases sharp_mul_three_pow_nafWeight_gt_two (by omega : 1 ≤ B) with ⟨t, ht, hgeB⟩
      have h := checkDecoupleNafAux_sound s 3 3 A 0 n B s' h3 hsle (Nat.zero_le _) hBodd hn' t ht
      exact ⟨t, by omega, by omega⟩
    · rcases sharp_mul_three_pow_nafWeight_gt_three (by omega : 1 ≤ B) with ⟨t, ht, hgeB⟩
      have h := checkDecoupleNafAux_sound s 2 5 A 0 n B s' h5 hsle (Nat.zero_le _) hBodd hn' t ht
      exact ⟨t, by omega, by omega⟩
    · rcases sharp_mul_three_pow_nafWeight_gt_four (by omega : 1 ≤ B) with ⟨t, ht, hgeB⟩
      have h := checkDecoupleNafAux_sound s 1 6 A 0 n B s' h6 hsle (Nat.zero_le _) hBodd hn' t ht
      exact ⟨t, by omega, by omega⟩

private def findSNaf5 (A : ℤ) (isLast : Bool) : ℕ → ℕ → ℕ
  | 0, s => s
  | fuel + 1, s => if decouplesNaf5 A s isLast then s else findSNaf5 A isLast fuel (s + 1)

/-- Compact recursive tree checker for `nafWeight ≤ 5` (6 top-level shards totaling `3,915` nodes!). -/
private def checkNaf5Tree : ℕ → ℤ → ℕ → Bool
  | 0, A, _ => if 0 < A then checkSyrEscNaf5 40 A.toNat else true
  | rem + 1, A, lastE =>
    let isLast := (rem == 0)
    let sLim := findSNaf5 A isLast 20 (lastE + 2)
    (if 0 < A then checkSyrEscNaf5 40 A.toNat else true) &&
    decouplesNaf5 A sLim isLast &&
    (List.range (sLim - (lastE + 2))).all fun i =>
      let e := lastE + 2 + i
      checkNaf5Tree rem (A + (2 ^ e : ℤ)) e &&
      (if isLast then true else checkNaf5Tree rem (A - (2 ^ e : ℤ)) e)

private theorem checkNaf5Tree_sound :
    ∀ (rem : ℕ) (A : ℤ) (lastE m B e : ℕ),
      checkNaf5Tree rem A lastE = true →
      A % 2 = 1 → 3 * A.natAbs < 2 ^ (lastE + 2) →
      lastE + 2 ≤ e → B % 2 = 1 → 1 ≤ B → nafWeight B ≤ rem →
      (m : ℤ) = A + (2 ^ e : ℤ) * B →
      ∃ t, syracuseIter t m = 1 ∨ 6 ≤ nafWeight (syracuseIter t m) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ B _ _ _ _ _ _ hB1 hw _
    have hpos : 1 ≤ nafWeight B := nafWeight_pos_iff.mpr (by omega)
    omega
  | succ rem ih =>
    intro A lastE m B e hchk hAodd hAbound he hBodd hB1 hBrem hmeq
    unfold checkNaf5Tree at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
    rcases hchk with ⟨⟨_, hdec⟩, hall⟩
    set isLast := (rem == 0)
    set sLim := findSNaf5 A isLast 20 (lastE + 2)
    have hlast : isLast = true → B = 1 := by
      intro hl
      have hrem0 : rem = 0 := by simpa [isLast] using hl
      have hw1 : nafWeight B = 1 := by
        have := nafWeight_pos_iff.mpr (by omega : 0 < B); omega
      exact eq_one_of_odd_nafWeight_eq_one hBodd hw1
    by_cases he_big : sLim ≤ e
    · rcases decouplesNaf5_sound hdec he_big hBodd hlast hmeq with ⟨t, _, hge⟩
      exact ⟨t, Or.inr hge⟩
    · have hpair := hall (e - (lastE + 2)) (by omega)
      rw [show lastE + 2 + (e - (lastE + 2)) = e by omega] at hpair
      have h3Ale : 3 * A.natAbs < 2 ^ e :=
        lt_of_lt_of_le hAbound (Nat.pow_le_pow_right (by decide) he)
      by_cases hB_eq1 : B = 1
      · subst hB_eq1
        have hmpos : 0 < A + (2 ^ e : ℤ) := by
          have hlt_z : (A.natAbs : ℤ) < (2 ^ e : ℤ) := by
            exact_mod_cast (show A.natAbs < 2 ^ e by omega)
          rcases Int.natAbs_eq A with h | h <;> omega
        have hchk_self : checkSyrEscNaf5 40 (A + (2 ^ e : ℤ)).toNat = true := by
          have h1 := hpair.1
          cases rem with
          | zero =>
            unfold checkNaf5Tree at h1
            simp only [hmpos, ↓reduceIte] at h1
            exact h1
          | succ rem' =>
            unfold checkNaf5Tree at h1
            simp only [Bool.and_eq_true, hmpos, ↓reduceIte] at h1
            exact h1.1.1
        have htoNat : (A + (2 ^ e : ℤ)).toNat = m := by
          have : (m : ℤ) = A + (2 ^ e : ℤ) := by simpa using hmeq
          omega
        rw [htoNat] at hchk_self
        rcases checkSyrEscNaf5_sound 40 m hchk_self with ⟨t, _, hor⟩
        exact ⟨t, hor⟩
      · have hB3 : 3 ≤ B := by omega
        have hrem_ne : rem ≠ 0 := by
          intro h0; subst h0
          have hw1 : nafWeight B = 1 := by
            have := nafWeight_pos_iff.mpr (by omega : 0 < B); omega
          exact hB_eq1 (eq_one_of_odd_nafWeight_eq_one hBodd hw1)
        have hnotLast : isLast = false := by simp [isLast, hrem_ne]
        rcases odd_ge_three_naf_peel hBodd hB3 with ⟨sgn, g, B', hsgn, hg2, hB'odd, hB'1, hBeq, hBnaf⟩
        have hB'rem : nafWeight B' ≤ rem := by omega
        have h2e_ev : (2 : ℤ) ∣ (2 : ℤ) ^ e := by
          rw [show e = (e - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
        rcases hsgn with rfl | rfl
        · have hA'_odd : (A + (2 ^ e : ℤ)) % 2 = 1 := by
            rcases h2e_ev with ⟨u, hu⟩; rw [hu]; omega
          have hA'_bd : 3 * (A + (2 ^ e : ℤ)).natAbs < 2 ^ (e + 2) := by
            have htri : (A + (2 ^ e : ℤ)).natAbs ≤ A.natAbs + 2 ^ e := by
              have := Int.natAbs_add_le A (2 ^ e : ℤ); simpa using this
            have h4 : 2 ^ (e + 2) = 4 * 2 ^ e := by rw [pow_add]; ring
            omega
          have hmeq' : (m : ℤ) = (A + (2 ^ e : ℤ)) + (2 ^ (e + g) : ℤ) * B' := by
            rw [hmeq, hBeq, pow_add]; ring
          exact ih (A + (2 ^ e : ℤ)) e m B' (e + g) hpair.1 hA'_odd hA'_bd
            (by omega) hB'odd hB'1 hB'rem hmeq'
        · have hchk_m : checkNaf5Tree rem (A - (2 ^ e : ℤ)) e = true := by
            simpa [hnotLast] using hpair.2
          have hA'_odd : (A - (2 ^ e : ℤ)) % 2 = 1 := by
            rcases h2e_ev with ⟨u, hu⟩; rw [hu]; omega
          have hA'_bd : 3 * (A - (2 ^ e : ℤ)).natAbs < 2 ^ (e + 2) := by
            have htri : (A - (2 ^ e : ℤ)).natAbs ≤ A.natAbs + 2 ^ e := by
              have := Int.natAbs_sub_le A (2 ^ e : ℤ); simpa using this
            have h4 : 2 ^ (e + 2) = 4 * 2 ^ e := by rw [pow_add]; ring
            omega
          have hmeq' : (m : ℤ) = (A - (2 ^ e : ℤ)) + (2 ^ (e + g) : ℤ) * B' := by
            rw [hmeq, hBeq, pow_add]; ring
          exact ih (A - (2 ^ e : ℤ)) e m B' (e + g) hchk_m hA'_odd hA'_bd
            (by omega) hB'odd hB'1 hB'rem hmeq'

-- Six crisp shards covering 100% of orbit-reduced `nafWeight ≤ 5` (`3,915` nodes total!)
private theorem hnaf5_shard_p2p : checkNaf5Tree 3 5 2 = true := by decide
private theorem hnaf5_shard_p2m : checkNaf5Tree 3 (-3) 2 = true := by decide
private theorem hnaf5_shard_p3p : checkNaf5Tree 3 9 3 = true := by decide
private theorem hnaf5_shard_p3m : checkNaf5Tree 3 (-7) 3 = true := by decide
private theorem hnaf5_shard_m2p : checkNaf5Tree 3 3 2 = true := by decide
private theorem hnaf5_shard_m2m : checkNaf5Tree 3 (-5) 2 = true := by decide

/-- **Theorem 2.2 (`every_odd_escapes_nafWeight_le_five`) — Unconditional Zero-Sieve Escape from
`nafWeight ≤ 5` (Unbounded Popcount!)**:
for EVERY odd `n > 1`, there exists `t : ℕ` such that
`syracuseIter t n = 1 ∨ 6 ≤ nafWeight (syracuseIter t n)`! -/
theorem every_odd_escapes_nafWeight_le_five {n : ℕ} (hodd : n % 2 = 1) (hgt : 1 < n) :
    ∃ t : ℕ, syracuseIter t n = 1 ∨ 6 ≤ nafWeight (syracuseIter t n) := by
  rcases orbit_reduces_to_low_bottom_gap hodd hgt with ⟨t₀, hgt₀, hodd₀, hcase⟩
  set m := syracuseIter t₀ n
  suffices h : ∃ t₁, syracuseIter t₁ m = 1 ∨ 6 ≤ nafWeight (syracuseIter t₁ m) by
    rcases h with ⟨t₁, hor⟩
    refine ⟨t₀ + t₁, ?_⟩
    have hcomp : syracuseIter (t₀ + t₁) n = syracuseIter t₁ m := by
      dsimp only [m, syracuseIter]; rw [add_comm, Function.iterate_add_apply]
    rwa [hcomp]
  by_cases hm6 : 6 ≤ nafWeight m
  · exact ⟨0, Or.inr (by simpa [syracuseIter_zero] using hm6)⟩
  · rcases hcase with ⟨s, B, hs23, hBodd, hB1, hmeq⟩ | ⟨B, hBodd, hB1, hmeq⟩
    · -- `m = 1 + 2^s * B` (`s ∈ {2, 3}`): `nafWeight m = 1 + nafWeight B ≤ 5 ⇒ nafWeight B ≤ 4`!
      have h3le : 3 * (1 : ℤ).natAbs ≤ 2 ^ s := by rcases hs23 with rfl | rfl <;> norm_num
      have hadd := nafWeight_signed_add s 1 B h3le
      have hmz : (m : ℤ) = (1 : ℤ) + (2 ^ s : ℤ) * B := by exact_mod_cast hmeq
      rw [← hmz, Int.natAbs_natCast, show (1 : ℤ).natAbs = 1 by rfl, nafWeight_one] at hadd
      by_cases hB_eq1 : B = 1
      · subst hB_eq1
        rcases hs23 with rfl | rfl
        · exact ⟨1, Or.inl (by rw [hmeq]; decide)⟩
        · exact ⟨6, Or.inl (by rw [hmeq]; decide)⟩
      · rcases odd_ge_three_naf_peel hBodd (by omega) with ⟨sgn, g, B', hsgn, hg2, hB'odd, hB'1, hBeq, hBnaf⟩
        have hB'3 : nafWeight B' ≤ 3 := by omega
        rcases hs23 with rfl | rfl
        · rcases hsgn with rfl | rfl
          · exact checkNaf5Tree_sound 3 5 2 m B' (2 + g) hnaf5_shard_p2p (by decide) (by decide)
              (by omega) hB'odd hB'1 hB'3 (by rw [hmz, hBeq, pow_add]; ring)
          · exact checkNaf5Tree_sound 3 (-3) 2 m B' (2 + g) hnaf5_shard_p2m (by decide) (by decide)
              (by omega) hB'odd hB'1 hB'3 (by rw [hmz, hBeq, pow_add]; ring)
        · rcases hsgn with rfl | rfl
          · exact checkNaf5Tree_sound 3 9 3 m B' (3 + g) hnaf5_shard_p3p (by decide) (by decide)
              (by omega) hB'odd hB'1 hB'3 (by rw [hmz, hBeq, pow_add]; ring)
          · exact checkNaf5Tree_sound 3 (-7) 3 m B' (3 + g) hnaf5_shard_p3m (by decide) (by decide)
              (by omega) hB'odd hB'1 hB'3 (by rw [hmz, hBeq, pow_add]; ring)
    · -- `m = 4 * B - 1 = -1 + 2^2 * B`: `nafWeight m = 1 + nafWeight B ≤ 5 ⇒ nafWeight B ≤ 4`!
      have hmz : (m : ℤ) = (-1 : ℤ) + (2 ^ 2 : ℤ) * B := by omega
      have hadd := nafWeight_signed_add 2 (-1) B (by decide)
      rw [← hmz, Int.natAbs_natCast, show (-1 : ℤ).natAbs = 1 by rfl, nafWeight_one] at hadd
      by_cases hB_eq1 : B = 1
      · subst hB_eq1
        exact ⟨2, Or.inl (by rw [hmeq]; decide)⟩
      · rcases odd_ge_three_naf_peel hBodd (by omega) with ⟨sgn, g, B', hsgn, hg2, hB'odd, hB'1, hBeq, hBnaf⟩
        have hB'3 : nafWeight B' ≤ 3 := by omega
        rcases hsgn with rfl | rfl
        · exact checkNaf5Tree_sound 3 3 2 m B' (2 + g) hnaf5_shard_m2p (by decide) (by decide)
            (by omega) hB'odd hB'1 hB'3 (by rw [hmz, hBeq, pow_add]; ring)
        · exact checkNaf5Tree_sound 3 (-5) 2 m B' (2 + g) hnaf5_shard_m2m (by decide) (by decide)
            (by omega) hB'odd hB'1 hB'3 (by rw [hmz, hBeq, pow_add]; ring)

/-- **Theorem 2.3 (`no_nontrivial_cycle_nafWeight_le_five`) — Unconditional Zero-Sieve All-`K`
`nafWeight ≤ 5` Cycle Obstruction**:
for EVERY `K ≥ 1` and EVERY nontrivial odd `3x + 1` `K`-cycle (`n₀ > 1`), there exists `j < K`
with **`6 ≤ nafWeight (syracuseIter j n₀)`** (hence also **`6 ≤ popcount (syracuseIter j n₀)`**),
beating BOTH nontrivial `3x - 1` cycles `{5, 7}` (`max nafWeight = 2`) AND `{17..91}`
(`max nafWeight = 4`) by **2 full signed-NAF digits** on unbounded popcount! -/
theorem no_nontrivial_cycle_nafWeight_le_five {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀)
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 6 ≤ nafWeight (syracuseIter j n₀) ∧ 6 ≤ popcount (syracuseIter j n₀) := by
  have hn_mod : n₀ % 2 = 1 := Nat.odd_iff.mp hodd
  rcases every_odd_escapes_nafWeight_le_five hn_mod hn with ⟨t, hor⟩
  have hper : ∀ m, syracuseIter m n₀ = syracuseIter (m % K) n₀ := by
    intro m
    have haux : ∀ q r, syracuseIter (K * q + r) n₀ = syracuseIter r n₀ := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        have hadd : K * (q + 1) + r = (K * q + r) + K := by ring
        rw [hadd]
        have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
        dsimp only [syracuseIter]
        rw [Function.iterate_add_apply, hcyc']
        exact ih
    conv_lhs => rw [← Nat.div_add_mod m K]
    exact haux (m / K) (m % K)
  rcases hor with h1 | hge
  · exfalso
    have hfix : ∀ d, syracuseIter d 1 = 1 := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih => rw [syracuseIter_succ', ih]; decide
    have hmult : syracuseIter (K * (t + 1)) n₀ = n₀ := by
      have haux : ∀ q, syracuseIter (K * q) n₀ = n₀ := by
        intro q; induction q with
        | zero => simp [syracuseIter_zero]
        | succ q ih =>
          rw [show K * (q + 1) = K * q + K by ring]
          have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
          dsimp only [syracuseIter]
          rw [Function.iterate_add_apply, hcyc']
          exact ih
      exact haux (t + 1)
    have hge_t : t ≤ K * (t + 1) := by nlinarith
    have hcomp : syracuseIter (K * (t + 1)) n₀ = syracuseIter (K * (t + 1) - t) (syracuseIter t n₀) := by
      dsimp only [syracuseIter]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge_t]
    rw [hcomp, h1, hfix] at hmult
    omega
  · refine ⟨t % K, Nat.mod_lt t (by omega), ?_, ?_⟩
    · rw [← hper t]; exact hge
    · rw [← hper t]; exact le_trans hge (nafWeight_le_popcount _)

end SharpTNaf4AndNafWeightFive

/-!
## §3. Universal Two-Sided `(count101, isoOnesHi)` Popcount-Carry Sandwich, Dual Cycle Total-Variation,
## & Top-Bit `11 → 10` Half-Cycle Density Floor (`K ≤ 2 ∑ isoOnesHi`)
-/

section IsoOnesHiCarrySandwich

/-- Indicator of a higher isolated `1`-bit (`j ≥ 1`, `bit (j-1) = 0`, `bit j = 1`, `bit (j+1) = 0`). -/
def isIsoOneHiAt (n j : ℕ) : ℕ :=
  if 1 ≤ j ∧ n.testBit (j - 1) = false ∧ n.testBit j = true ∧ n.testBit (j + 1) = false
  then 1 else 0

/-- Number of higher isolated `1`-bits (`010` at `j ≥ 1`) in the binary expansion of `n`. -/
def isoOnesHi (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (Nat.log 2 n + 1), isIsoOneHiAt n j

private theorem testBit_eq_false_of_log_lt' {n k : ℕ} (hk : Nat.log 2 n + 1 ≤ k) :
    n.testBit k = false := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hpow : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact Nat.testBit_lt_two_pow (by omega)

theorem isIsoOneHiAt_eq_zero_of_ge {n j : ℕ} (hj : Nat.log 2 n + 1 ≤ j) : isIsoOneHiAt n j = 0 := by
  unfold isIsoOneHiAt
  have h := testBit_eq_false_of_log_lt' (n := n) (k := j) hj
  simp [h]

theorem isoOnesHi_eq_sum_range {n M : ℕ} (hM : Nat.log 2 n + 1 ≤ M) :
    isoOnesHi n = ∑ j ∈ Finset.range M, isIsoOneHiAt n j := by
  unfold isoOnesHi
  refine Finset.sum_subset (Finset.range_mono hM) fun j _ hnot => ?_
  rw [Finset.mem_range] at hnot
  exact isIsoOneHiAt_eq_zero_of_ge (by omega)

private theorem testBit_two_mul_succ'' (n j : ℕ) : (2 * n).testBit (j + 1) = n.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

/-- **Theorem 3.1 (`bit_le_addCarryAt_shift_two_add_isoOneHi`) — Universal Shifted Pointwise
Carry Lower Bound**:
for EVERY `n : ℕ` and EVERY bit position `j : ℕ`,
`(n.testBit j).toNat ≤ (addCarryAt 1 n (j + 2)).val + isIsoOneHiAt n j`! -/
theorem bit_le_addCarryAt_shift_two_add_isoOneHi (n j : ℕ) :
    (n.testBit j).toNat ≤ (addCarryAt 1 n (j + 2)).val + isIsoOneHiAt n j := by
  cases hbj : n.testBit j
  · simp
  · simp only [Bool.toNat_true]
    have h2jp1 : (2 * n).testBit (j + 1) = true := by
      rw [testBit_two_mul_succ'', hbj]
    have hrec2 : (addCarryAt 1 n (j + 2)).val =
        ((n.testBit (j + 1)).toNat + ((2 * n).testBit (j + 1)).toNat +
          (addCarryAt 1 n (j + 1)).val) / 2 := rfl
    cases hbjp1 : n.testBit (j + 1)
    · -- `n.testBit (j + 1) = false`: check whether `j = 0` or `n.testBit (j - 1) = true`!
      by_cases hj0 : j = 0
      · subst hj0
        have hc1 : (addCarryAt 1 n 1).val = 1 := by
          have hrec1 : (addCarryAt 1 n 1).val =
              ((n.testBit 0).toNat + ((2 * n).testBit 0).toNat + (addCarryAt 1 n 0).val) / 2 := rfl
          have h0 : (2 * n).testBit 0 = false := by rw [Nat.testBit_zero]; simp
          rw [hrec1, hbj, h0]
          simp [addCarryAt]
        rw [hrec2, hbjp1, h2jp1, hc1]
        simp
      · have hj1 : 1 ≤ j := by omega
        cases hbjm1 : n.testBit (j - 1)
        · -- `j ≥ 1`, `bit (j-1) = false`, `bit j = true`, `bit (j+1) = false` ⇒ `isIsoOneHiAt n j = 1`!
          have hiso : isIsoOneHiAt n j = 1 := by
            unfold isIsoOneHiAt
            simp only [hj1, hbjm1, hbj, hbjp1, and_self, ↓reduceIte]
          omega
        · -- `n.testBit (j - 1) = true` ⇒ `(2*n).testBit j = true` ⇒ `addCarryAt 1 n (j + 1) = 1`!
          have h2j : (2 * n).testBit j = true := by
            have heq : j = (j - 1) + 1 := by omega
            rw [heq, testBit_two_mul_succ'', hbjm1]
          have hc1 : (addCarryAt 1 n (j + 1)).val = 1 := by
            have hrec1 : (addCarryAt 1 n (j + 1)).val =
                ((n.testBit j).toNat + ((2 * n).testBit j).toNat + (addCarryAt 1 n j).val) / 2 := rfl
            have hlt := (addCarryAt 1 n j).isLt
            rw [hrec1, hbj, h2j]
            simp only [Bool.toNat_true]
            omega
          rw [hrec2, hbjp1, h2jp1, hc1]
          simp
    · -- `n.testBit (j + 1) = true` AND `(2*n).testBit (j + 1) = true` ⇒ carry out `= 1`!
      rw [hrec2, hbjp1, h2jp1]
      simp only [Bool.toNat_true]
      omega

/-- **Theorem 3.2 (`popcount_syracuseStep_le_add_isoOnesHi`) — Universal `isoOnesHi` Upper Bound
& Exact Two-Sided `(count101, isoOnesHi)` Popcount-Carry Sandwich**:
for EVERY odd `n : ℕ`:
1. `popcount n + 1 ≤ addCarriesFull 1 n + isoOnesHi n`,
2. `popcount (syracuseStep n) ≤ popcount n + isoOnesHi n`,
3. Exact Two-Sided Sandwich:
   `-(count101 n : ℤ) ≤ (popcount (syracuseStep n) : ℤ) - (popcount n : ℤ) ≤ (isoOnesHi n : ℤ)`! -/
theorem popcount_syracuseStep_le_add_isoOnesHi {n : ℕ} (hodd : Odd n) :
    popcount n + 1 ≤ addCarriesFull 1 n + isoOnesHi n ∧
    popcount (syracuseStep n) ≤ popcount n + isoOnesHi n ∧
    (-(count101 n : ℤ) ≤ (popcount (syracuseStep n) : ℤ) - (popcount n : ℤ) ∧
      (popcount (syracuseStep n) : ℤ) - (popcount n : ℤ) ≤ (isoOnesHi n : ℤ)) := by
  rcases hodd with ⟨m, rfl⟩
  set n := 2 * m + 1
  set K := Nat.log 2 (3 * n + 1) + 1
  have h3n_lt : 3 * n + 1 < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) (3 * n + 1)
  have hK2 : 2 ≤ K := by
    have : 4 ≤ 3 * n + 1 := by omega
    have hlog : 2 ≤ Nat.log 2 (3 * n + 1) := Nat.le_log_of_pow_le (by decide) (by omega)
    omega
  have hn_lt_Km1 : n < 2 ^ (K - 1) := by
    have hpow : 2 ^ K = 2 * 2 ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
    omega
  have hlog_le : Nat.log 2 n + 1 ≤ K - 1 :=
    Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by omega) hn_lt_Km1)
  have hadd_eq : addCarriesFull 1 n = ∑ j ∈ Finset.range K, (addCarryAt 1 n (j + 1)).val := rfl
  have hc1_eq : (addCarryAt 1 n 1).val = 1 := by
    have hrec1 : (addCarryAt 1 n 1).val =
        ((n.testBit 0).toNat + ((2 * n).testBit 0).toNat + (addCarryAt 1 n 0).val) / 2 := rfl
    have h0n : n.testBit 0 = true := by rw [Nat.testBit_zero]; simp [n]
    have h02n : (2 * n).testBit 0 = false := by rw [Nat.testBit_zero]; simp
    rw [hrec1, h0n, h02n]; simp [addCarryAt]
  have hadd_ge : popcount n + 1 ≤ addCarriesFull 1 n + isoOnesHi n := by
    rw [hadd_eq, show K = (K - 1) + 1 by omega, Finset.sum_range_succ', hc1_eq,
        popcount_eq_sum_range hn_lt_Km1, isoOnesHi_eq_sum_range hlog_le]
    have hsum_le :
        ∑ j ∈ Finset.range (K - 1), (n.testBit j).toNat ≤
          (∑ j ∈ Finset.range (K - 1), (addCarryAt 1 n (j + 2)).val) +
            (∑ j ∈ Finset.range (K - 1), isIsoOneHiAt n j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => bit_le_addCarryAt_shift_two_add_isoOneHi n j
    have hshift_eq :
        ∑ j ∈ Finset.range (K - 1), (addCarryAt 1 n (j + 1 + 1)).val =
          ∑ j ∈ Finset.range (K - 1), (addCarryAt 1 n (j + 2)).val := rfl
    rw [hshift_eq]
    omega
  have hcons := popcount_add_addCarriesFull 1 n
  dsimp only [Fin.val_one] at hcons
  have hsyr := popcount_syracuseStep n
  have hlo := (popcount_le_syracuseStep_add_count101 n).2.2.1
  exact ⟨hadd_ge, by omega, ⟨by omega, by omega⟩⟩

/-- Infinite sharpness family `spreadNum k = ∑_{j=0}^k 8^j` (`1, 9, 73, 585, ...`,
binary `100100...1001₂` with `k + 1` ones and `k` higher isolated `1`-bits). -/
def spreadNum : ℕ → ℕ
  | 0 => 1
  | k + 1 => 8 * spreadNum k + 1

private theorem spreadNum_popcount (k : ℕ) : popcount (spreadNum k) = k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    unfold spreadNum
    rw [show 8 * spreadNum k + 1 = 2 * (2 * (2 * spreadNum k)) + 1 by ring,
        popcount_two_mul_add_one, popcount_two_mul, popcount_two_mul, ih]

private theorem testBit_spreadNum (k j : ℕ) :
    (spreadNum k).testBit j = decide (j % 3 = 0 ∧ j ≤ 3 * k) := by
  induction k generalizing j with
  | zero =>
    unfold spreadNum
    cases j with
    | zero => decide
    | succ j =>
      have h1 : (1 : ℕ).testBit (j + 1) = false :=
        Nat.testBit_lt_two_pow (by calc 1 < 2 ^ 1 := by norm_num
                                     _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega))
      rw [h1]; simp
  | succ k ih =>
    unfold spreadNum
    rcases j with _ | _ | _ | j
    · simp [Nat.testBit_zero]; omega
    · rw [Nat.testBit_succ, show (8 * spreadNum k + 1) / 2 = 4 * spreadNum k by omega,
          Nat.testBit_zero]; simp; omega
    · rw [Nat.testBit_succ, Nat.testBit_succ,
          show (8 * spreadNum k + 1) / 2 / 2 = 2 * spreadNum k by omega, Nat.testBit_zero]; simp
    · rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
          show (8 * spreadNum k + 1) / 2 / 2 / 2 = spreadNum k by omega, ih j]
      simp only [decide_eq_decide]
      omega

private theorem spreadNum_syr_popcount (k : ℕ) :
    popcount (syracuseStep (spreadNum k)) = 2 * k + 1 := by
  rw [popcount_syracuseStep]
  have haux : ∀ m : ℕ, popcount (3 * spreadNum m + 1) = 2 * m + 1 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      unfold spreadNum
      -- `3 * (8 * s + 1) + 1 = 8 * (3 * s) + 4 = 4 * (2 * (3 * s) + 1)`:
      --Wait: `3 * spreadNum m` has `popcount (3 * spreadNum m) = 2 * (m + 1)`!
      -- Easier: prove `popcount (3 * spreadNum m) = 2 * m + 2` directly!
      have h3m : ∀ t : ℕ, popcount (3 * spreadNum t) = 2 * t + 2 := by
        intro t
        induction t with
        | zero => decide
        | succ t iht =>
          unfold spreadNum
          rw [show 3 * (8 * spreadNum t + 1) = 2 * (2 * (2 * (3 * spreadNum t)) + 1) + 1 by ring,
              popcount_two_mul_add_one, popcount_two_mul_add_one, popcount_two_mul, iht]
          omega
      rw [show 3 * (8 * spreadNum m + 1) + 1 = 2 * (2 * (2 * (3 * spreadNum m) + 1)) by ring,
          popcount_two_mul, popcount_two_mul, popcount_two_mul_add_one, h3m m]
      omega
  exact haux k

private theorem spreadNum_isoOnesHi (k : ℕ) : isoOnesHi (spreadNum k) = k := by
  have hlt : spreadNum k < 2 ^ (3 * k + 1) := by
    induction k with
    | zero => decide
    | succ k ih =>
      unfold spreadNum
      rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega, pow_add]
      omega
  have hlog : Nat.log 2 (spreadNum k) + 1 ≤ 3 * k + 3 := by
    have h1 : Nat.log 2 (spreadNum k) < 3 * k + 1 :=
      Nat.log_lt_of_lt_pow (by cases k <;> unfold spreadNum <;> omega) hlt
    omega
  rw [isoOnesHi_eq_sum_range hlog]
  have hsum3 : ∀ m : ℕ,
      (∑ j ∈ Finset.range (3 * m), isIsoOneHiAt (spreadNum k) j) =
        if m = 0 then 0 else min (m - 1) k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 3 * (m + 1) = (3 * m + 2) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h0 : isIsoOneHiAt (spreadNum k) (3 * m) = if 1 ≤ m ∧ m ≤ k then 1 else 0 := by
        unfold isIsoOneHiAt
        by_cases hm0 : m = 0
        · subst hm0; simp
        · rw [testBit_spreadNum, testBit_spreadNum, testBit_spreadNum]
          by_cases hmk : m ≤ k
          · have h1 : 1 ≤ 3 * m := by omega
            have h2 : ¬ ((3 * m - 1) % 3 = 0 ∧ 3 * m - 1 ≤ 3 * k) := by omega
            have h3 : (3 * m) % 3 = 0 ∧ 3 * m ≤ 3 * k := by omega
            have h4 : ¬ ((3 * m + 1) % 3 = 0 ∧ 3 * m + 1 ≤ 3 * k) := by omega
            have hc : 1 ≤ m ∧ m ≤ k := by omega
            simp only [hc, ↓reduceIte, h1, h2, h3, h4, decide_true, decide_false, and_self]
          · have h3 : ¬ ((3 * m) % 3 = 0 ∧ 3 * m ≤ 3 * k) := by omega
            have hc : ¬ (1 ≤ m ∧ m ≤ k) := by omega
            simp only [hc, ↓reduceIte, h3, decide_false, Bool.false_eq_true, and_false, false_and]
      have h1 : isIsoOneHiAt (spreadNum k) (3 * m + 1) = 0 := by
        unfold isIsoOneHiAt
        rw [testBit_spreadNum, testBit_spreadNum, testBit_spreadNum]
        have hbad : ¬ ((3 * m + 1) % 3 = 0 ∧ 3 * m + 1 ≤ 3 * k) := by omega
        simp only [hbad, decide_false, Bool.false_eq_true, false_and, and_false, ↓reduceIte]
      have h2 : isIsoOneHiAt (spreadNum k) (3 * m + 2) = 0 := by
        unfold isIsoOneHiAt
        rw [testBit_spreadNum, testBit_spreadNum, testBit_spreadNum]
        have hbad : ¬ ((3 * m + 2) % 3 = 0 ∧ 3 * m + 2 ≤ 3 * k) := by omega
        simp only [hbad, decide_false, Bool.false_eq_true, false_and, and_false, ↓reduceIte]
      rw [h0, h1, h2, add_zero, add_zero]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · simp only [hm0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        split_ifs <;> omega
  have h := hsum3 (k + 1)
  rw [show 3 * (k + 1) = 3 * k + 3 by ring] at h
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, min_self] at h
  exact h

/-- **Theorem 3.3 (`isoOnesHi_upper_bound_sharpness`) — Exact Infinite Sharpness Family**:
for EVERY `k : ℕ`, `spreadNum k = ∑_{j=0}^k 8^j` is odd and attains EXACT EQUALITY
`popcount (syracuseStep (spreadNum k)) = popcount (spreadNum k) + isoOnesHi (spreadNum k)`
(with popcount jump `+k → +∞`)! -/
theorem isoOnesHi_upper_bound_sharpness (k : ℕ) :
    Odd (spreadNum k) ∧
    popcount (spreadNum k) = k + 1 ∧
    isoOnesHi (spreadNum k) = k ∧
    popcount (syracuseStep (spreadNum k)) = popcount (spreadNum k) + isoOnesHi (spreadNum k) := by
  have hodd : Odd (spreadNum k) := by
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ k => unfold spreadNum; exact ⟨4 * spreadNum k, by ring⟩
  have hpop := spreadNum_popcount k
  have hiso := spreadNum_isoOnesHi k
  have hsyr := spreadNum_syr_popcount k
  exact ⟨hodd, hpop, hiso, by omega⟩

/-- **Theorem 3.4 (`syracuseStep_isoOnesHi_pos_of_zero`) — Universal Top-Bit `11 → 10` Flip Law**:
for EVERY odd `n > 1`, if `isoOnesHi n = 0`, then `1 ≤ isoOnesHi (syracuseStep n)`!
(Every `isoOnesHi`-free odd integer `> 1` has top two bits `11`, forcing `2^{m+2} < 3n + 1 < 3 · 2^{m+1}`,
hence an isolated top `1`-bit in `syracuseStep n` in ONE SINGLE STEP — sharply contrasted with
`3x - 1` at `n = 3 → 1` where BOTH `3` and `syrMinusStep 3 = 1` have `isoOnesHi = 0`!) -/
theorem syracuseStep_isoOnesHi_pos_of_zero {n : ℕ} (hodd : Odd n) (hgt : 1 < n)
    (hzero : isoOnesHi n = 0) :
    1 ≤ isoOnesHi (syracuseStep n) := by
  have _ := hodd
  set m := Nat.log 2 n
  have hm1 : 1 ≤ m := Nat.le_log_of_pow_le (by decide) (by omega)
  have htop1 : n.testBit m = true := testBit_log_two_self (by omega)
  have htop0 : n.testBit (m + 1) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_pow_succ_log_self (by decide) n)
  -- Since `isoOnesHi n = 0`, bit `m` CANNOT be isolated, so bit `m - 1` MUST be `true`!
  have hm_prev : n.testBit (m - 1) = true := by
    by_contra hnot
    have hfalse : n.testBit (m - 1) = false := by cases h : n.testBit (m - 1) <;> simp_all
    have hiso_m : isIsoOneHiAt n m = 1 := by
      unfold isIsoOneHiAt
      simp only [hm1, hfalse, htop1, htop0, and_self, ↓reduceIte]
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hge1 : 1 ≤ isoOnesHi n := by
      unfold isoOnesHi
      calc 1 = isIsoOneHiAt n m := hiso_m.symm
        _ ≤ ∑ j ∈ Finset.range (Nat.log 2 n + 1), isIsoOneHiAt n j :=
            Finset.single_le_sum (f := fun j => isIsoOneHiAt n j) (fun _ _ => Nat.zero_le _) hmem
    omega
  -- Therefore `3 * 2^(m - 1) ≤ n < 2^(m + 1)`!
  have hn_hi : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hn_lo : 3 * 2 ^ (m - 1) ≤ n := by
    set q := n / 2 ^ (m - 1)
    have hdiv : q = 3 := by
      have hlt4 : q < 4 := by
        dsimp only [q]
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
        have : 4 * 2 ^ (m - 1) = 2 ^ (m + 1) := by
          rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
        omega
      have hbit0 : q % 2 = 1 := by
        have h := hm_prev
        rw [Nat.testBit_eq_decide_div_mod_eq] at h
        simpa [q] using h
      have hbit1 : q / 2 % 2 = 1 := by
        have h := htop1
        rw [Nat.testBit_eq_decide_div_mod_eq, show m = (m - 1) + 1 by omega,
            pow_succ, ← Nat.div_div_eq_div_mul] at h
        simpa [q] using h
      have hq3 : ∀ x : ℕ, x < 4 → x % 2 = 1 → x / 2 % 2 = 1 → x = 3 := by intro x; omega
      exact hq3 q hlt4 hbit0 hbit1
    have := Nat.div_mul_le_self n (2 ^ (m - 1))
    change q * 2 ^ (m - 1) ≤ n at this
    rw [hdiv] at this
    exact this
  -- Hence `2^(m + 2) < 9 * 2^(m - 1) + 1 ≤ 3 * n + 1 < 6 * 2^m = 3 * 2^(m + 1)`!
  have h3n_lo : 2 ^ (m + 2) < 3 * n + 1 := by
    have hpow : 2 ^ (m + 2) = 8 * 2 ^ (m - 1) := by
      rw [show m + 2 = (m - 1) + 3 by omega, pow_add]; ring
    have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow (m - 1) 2 (by decide)
    omega
  have h3n_hi : 3 * n + 1 < 3 * 2 ^ (m + 1) := by omega
  -- Let `y = syracuseStep n`, `v = twoVal (3 * n + 1)`, so `2^v * y = 3 * n + 1`.
  set y := syracuseStep n
  set v := twoVal (3 * n + 1)
  have hv_eq : 2 ^ v * y = 3 * n + 1 := twoVal_mul_stripTwos (3 * n + 1)
  have hy_odd : y % 2 = 1 := stripTwos_mod_two (by omega)
  have hv_lt : v < m + 2 := by
    by_contra hge
    have hpow : 2 ^ (m + 2) ∣ 2 ^ v := Nat.pow_dvd_pow 2 (by omega)
    have hdvd : 2 ^ (m + 2) ∣ 3 * n + 1 := dvd_trans hpow ⟨y, hv_eq.symm⟩
    rcases hdvd with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by
      by_contra hlt
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl <;> omega
    have h2 : 2 * 2 ^ (m + 2) = 4 * 2 ^ (m + 1) := by rw [pow_succ']; ring
    have hle : 2 * 2 ^ (m + 2) ≤ 2 ^ (m + 2) * q := by
      rw [mul_comm (2 ^ (m + 2))]; exact Nat.mul_le_mul_right (2 ^ (m + 2)) hq2
    omega
  -- Set `k := m + 2 - v ≥ 1`. Then `2^k < y < 3 * 2^(k - 1)`!
  set k := m + 2 - v
  have hk1 : 1 ≤ k := by omega
  have hpow_k : 2 ^ v * 2 ^ k = 2 ^ (m + 2) := by rw [← pow_add]; congr 1; omega
  have hpow_km1 : 2 ^ v * 2 ^ (k - 1) = 2 ^ (m + 1) := by rw [← pow_add]; congr 1; omega
  have hy_lo : 2 ^ k < y := by
    have h1 : 2 ^ v * 2 ^ k < 2 ^ v * y := by rw [hpow_k, hv_eq]; exact h3n_lo
    exact Nat.lt_of_mul_lt_mul_left h1
  have hy_hi : y < 3 * 2 ^ (k - 1) := by
    have h1 : 2 ^ v * y < 2 ^ v * (3 * 2 ^ (k - 1)) := by
      rw [hv_eq, show 2 ^ v * (3 * 2 ^ (k - 1)) = 3 * (2 ^ v * 2 ^ (k - 1)) by ring, hpow_km1]
      exact h3n_hi
    exact Nat.lt_of_mul_lt_mul_left h1
  -- Therefore `Nat.log 2 y = k`, `y.testBit k = true`, `y.testBit (k + 1) = false`, AND `y.testBit (k - 1) = false`!
  have hy_lt_kp1 : y < 2 ^ (k + 1) := by
    have : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
      rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; ring
    omega
  have hy_log : Nat.log 2 y = k := by
    refine le_antisymm ?_ ?_
    · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hy_lt_kp1)
    · exact Nat.le_log_of_pow_le (by decide) hy_lo.le
  have hy_bitk : y.testBit k = true := by rw [← hy_log]; exact testBit_log_two_self (by omega)
  have hy_bitkp1 : y.testBit (k + 1) = false := Nat.testBit_lt_two_pow hy_lt_kp1
  have hy_bitkm1 : y.testBit (k - 1) = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : y / 2 ^ (k - 1) = 2 := by
      have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hge2 : 2 ≤ y / 2 ^ (k - 1) := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by omega)
      have hlt3 : y / 2 ^ (k - 1) < 3 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by omega)
      omega
    rw [hdiv]; decide
  have hiso_k : isIsoOneHiAt y k = 1 := by
    unfold isIsoOneHiAt
    simp only [hk1, hy_bitkm1, hy_bitk, hy_bitkp1, and_self, ↓reduceIte]
  unfold isoOnesHi
  calc 1 = isIsoOneHiAt y k := hiso_k.symm
    _ ≤ ∑ j ∈ Finset.range (Nat.log 2 y + 1), isIsoOneHiAt y j :=
        Finset.single_le_sum (f := fun j => isIsoOneHiAt y j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by rw [hy_log]; exact Nat.lt_succ_self k))

/-- **Theorem 3.5 (`syracuse_cycle_dual_tv_and_half_isoOnesHi_floor`) — Dual All-`K` Cycle
Total-Variation Law & Half-Cycle `isoOnesHi` Density Floor (`K ≤ 2 ∑ isoOnesHi`)**:
for EVERY odd `3x + 1` `K`-cycle (`syracuseIter K n₀ = n₀`):
1. **Dual Total-Variation Law**:
   `∑_{j < K} |(popcount n_{j+1} : ℤ) - popcount n_j| ≤ 2 * min (∑_{j < K} count101 n_j) (∑_{j < K} isoOnesHi n_j)`!
2. **Half-Cycle `isoOnesHi` Density Floor** (for EVERY nontrivial cycle `1 < n₀`, `1 ≤ K`):
   **`K ≤ 2 * ∑ j ∈ Finset.range K, isoOnesHi (syracuseIter j n₀)`**
   (at least `⌈K / 2⌉` cycle elements MUST contain a higher isolated `1`-bit `010`, contrasted
   with `3x - 1` at `3 → 1` where `isoOnesHi 3 = isoOnesHi (syrMinusStep 3) = 0`)! -/
theorem syracuse_cycle_dual_tv_and_half_isoOnesHi_floor {n₀ K : ℕ}
    (hodd : Odd n₀) (hcyc : syracuseIter K n₀ = n₀) :
    (∑ j ∈ Finset.range K,
        Int.natAbs ((popcount (syracuseIter (j + 1) n₀) : ℤ) -
          (popcount (syracuseIter j n₀) : ℤ)) ≤
      2 * min (∑ j ∈ Finset.range K, count101 (syracuseIter j n₀))
              (∑ j ∈ Finset.range K, isoOnesHi (syracuseIter j n₀))) ∧
    (1 < n₀ → 1 ≤ K →
      K ≤ 2 * ∑ j ∈ Finset.range K, isoOnesHi (syracuseIter j n₀)) ∧
    (isoOnesHi 3 = 0 ∧ syrMinusStep 3 = 1 ∧ isoOnesHi (syrMinusStep 3) = 0) := by
  have hodd_iter : ∀ j : ℕ, Odd (syracuseIter j n₀) := by
    intro j
    induction j with
    | zero => exact hodd
    | succ j ih =>
      rw [syracuseIter_succ']
      exact Nat.odd_iff.mpr (stripTwos_mod_two (by omega))
  -- 1. Dual total-variation bound via `isoOnesHi` (mirror of Wave 2's `count101` bound!)
  have htv_c101 := (syracuse_cycle_slack_conservation_and_total_variation hcyc).2.1
  have htel :
      ∑ j ∈ Finset.range K, (popcount (syracuseIter (j + 1) n₀) : ℤ) =
        ∑ j ∈ Finset.range K, (popcount (syracuseIter j n₀) : ℤ) := by
    have h1 := Finset.sum_range_succ (fun j => (popcount (syracuseIter j n₀) : ℤ)) K
    have h2 := Finset.sum_range_succ' (fun j => (popcount (syracuseIter j n₀) : ℤ)) K
    rw [hcyc] at h1
    rw [syracuseIter_zero] at h2
    linarith
  have htv_iso :
      ∑ j ∈ Finset.range K,
          Int.natAbs ((popcount (syracuseIter (j + 1) n₀) : ℤ) -
            (popcount (syracuseIter j n₀) : ℤ)) ≤
        2 * ∑ j ∈ Finset.range K, isoOnesHi (syracuseIter j n₀) := by
    have hstep_z : ∀ j : ℕ,
        ((Int.natAbs ((popcount (syracuseIter (j + 1) n₀) : ℤ) -
          (popcount (syracuseIter j n₀) : ℤ)) : ℕ) : ℤ) ≤
        2 * (isoOnesHi (syracuseIter j n₀) : ℤ) -
          ((popcount (syracuseIter (j + 1) n₀) : ℤ) - (popcount (syracuseIter j n₀) : ℤ)) := by
      intro j
      have hup := (popcount_syracuseStep_le_add_isoOnesHi (hodd_iter j)).2.1
      rw [← syracuseIter_succ'] at hup
      set x : ℤ := (popcount (syracuseIter (j + 1) n₀) : ℤ) - (popcount (syracuseIter j n₀) : ℤ)
      have hx_le : x ≤ (isoOnesHi (syracuseIter j n₀) : ℤ) := by omega
      rcases Int.natAbs_eq x with h | h <;> omega
    have hsum_z :
        ((∑ j ∈ Finset.range K,
            Int.natAbs ((popcount (syracuseIter (j + 1) n₀) : ℤ) -
              (popcount (syracuseIter j n₀) : ℤ)) : ℕ) : ℤ) ≤
          2 * ((∑ j ∈ Finset.range K, isoOnesHi (syracuseIter j n₀) : ℕ) : ℤ) := by
      simp only [Nat.cast_sum]
      calc ∑ j ∈ Finset.range K,
              ((Int.natAbs ((popcount (syracuseIter (j + 1) n₀) : ℤ) -
                (popcount (syracuseIter j n₀) : ℤ)) : ℕ) : ℤ)
          ≤ ∑ j ∈ Finset.range K,
              (2 * (isoOnesHi (syracuseIter j n₀) : ℤ) -
                ((popcount (syracuseIter (j + 1) n₀) : ℤ) - (popcount (syracuseIter j n₀) : ℤ))) :=
            Finset.sum_le_sum fun j _ => hstep_z j
        _ = 2 * (∑ j ∈ Finset.range K, (isoOnesHi (syracuseIter j n₀) : ℤ)) -
              ((∑ j ∈ Finset.range K, (popcount (syracuseIter (j + 1) n₀) : ℤ)) -
                (∑ j ∈ Finset.range K, (popcount (syracuseIter j n₀) : ℤ))) := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 2 * ∑ j ∈ Finset.range K, (isoOnesHi (syracuseIter j n₀) : ℤ) := by rw [htel]; ring
    exact_mod_cast hsum_z
  have htv_min :
      ∑ j ∈ Finset.range K,
          Int.natAbs ((popcount (syracuseIter (j + 1) n₀) : ℤ) -
            (popcount (syracuseIter j n₀) : ℤ)) ≤
        2 * min (∑ j ∈ Finset.range K, count101 (syracuseIter j n₀))
                (∑ j ∈ Finset.range K, isoOnesHi (syracuseIter j n₀)) := by
    rcases le_total (∑ j ∈ Finset.range K, count101 (syracuseIter j n₀))
        (∑ j ∈ Finset.range K, isoOnesHi (syracuseIter j n₀)) with hle | hle
    · rw [min_eq_left hle]; exact htv_c101
    · rw [min_eq_right hle]; exact htv_iso
  -- 2. Half-cycle density floor: for EVERY `j < K`, `1 ≤ isoOnesHi n_j + isoOnesHi n_{j+1}`!
  have hhalf : 1 < n₀ → 1 ≤ K → K ≤ 2 * ∑ j ∈ Finset.range K, isoOnesHi (syracuseIter j n₀) := by
    intro hgt hK1
    have hgt_iter : ∀ j : ℕ, 1 < syracuseIter j n₀ := by
      intro j
      rcases hodd_iter j with ⟨t, ht⟩
      by_contra hle
      have heq1 : syracuseIter j n₀ = 1 := by omega
      have hfix : ∀ d, syracuseIter d 1 = 1 := by
        intro d; induction d with
        | zero => rfl
        | succ d ih => rw [syracuseIter_succ', ih]; decide
      have hmult : syracuseIter (K * (j + 1)) n₀ = n₀ := by
        have haux : ∀ q, syracuseIter (K * q) n₀ = n₀ := by
          intro q; induction q with
          | zero => simp [syracuseIter_zero]
          | succ q ih =>
            rw [show K * (q + 1) = K * q + K by ring]
            have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
            dsimp only [syracuseIter]
            rw [Function.iterate_add_apply, hcyc']
            exact ih
        exact haux (j + 1)
      have hge_j : j ≤ K * (j + 1) := by nlinarith
      have hcomp : syracuseIter (K * (j + 1)) n₀ =
          syracuseIter (K * (j + 1) - j) (syracuseIter j n₀) := by
        dsimp only [syracuseIter]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge_j]
      rw [hcomp, heq1, hfix] at hmult
      omega
    have hpair : ∀ j : ℕ, 1 ≤ isoOnesHi (syracuseIter j n₀) + isoOnesHi (syracuseIter (j + 1) n₀) := by
      intro j
      by_cases h0 : isoOnesHi (syracuseIter j n₀) = 0
      · rw [syracuseIter_succ']
        have hpos := syracuseStep_isoOnesHi_pos_of_zero (hodd_iter j) (hgt_iter j) h0
        omega
      · omega
    have htel_iso :
        ∑ j ∈ Finset.range K, isoOnesHi (syracuseIter (j + 1) n₀) =
          ∑ j ∈ Finset.range K, isoOnesHi (syracuseIter j n₀) := by
      have h1 := Finset.sum_range_succ (fun j => isoOnesHi (syracuseIter j n₀)) K
      have h2 := Finset.sum_range_succ' (fun j => isoOnesHi (syracuseIter j n₀)) K
      rw [hcyc] at h1; rw [syracuseIter_zero] at h2; omega
    calc K = ∑ _j ∈ Finset.range K, 1 := by simp
      _ ≤ ∑ j ∈ Finset.range K,
            (isoOnesHi (syracuseIter j n₀) + isoOnesHi (syracuseIter (j + 1) n₀)) :=
          Finset.sum_le_sum fun j _ => hpair j
      _ = (∑ j ∈ Finset.range K, isoOnesHi (syracuseIter j n₀)) +
            (∑ j ∈ Finset.range K, isoOnesHi (syracuseIter (j + 1) n₀)) := Finset.sum_add_distrib
      _ = 2 * ∑ j ∈ Finset.range K, isoOnesHi (syracuseIter j n₀) := by rw [htel_iso]; ring
  exact ⟨htv_min, hhalf, by decide⟩

end IsoOnesHiCarrySandwich

/-!
## §4. Master Capstone
-/

/-- **Master Capstone (`bitRuns3_naf5_and_isoOnes_sandwich_master`)**:
bundles all three zero-sieve, zero-Baker, zero-PNT, all-`K` Phase 25 Pillar 2 Wave 3 theorems
and their explicit `3x - 1` falsification contrasts. -/
theorem bitRuns3_naf5_and_isoOnes_sandwich_master :
    -- 1. Sharp `T_runs1*(1,2,3) = (2,4,6)` & unconditional ALL-`K` `bitRuns1 ≤ 3` elimination
    (∀ B ≥ 1, (∃ t ≤ 2, 2 ≤ bitRuns1 (3 ^ t * B)) ∧
              (∃ t ≤ 4, 3 ≤ bitRuns1 (3 ^ t * B)) ∧
              (∃ t ≤ 6, 4 ≤ bitRuns1 (3 ^ t * B))) ∧
    (∀ n₀ K, 1 < n₀ → Odd n₀ → 1 ≤ K → syracuseIter K n₀ = n₀ →
      ∃ j < K, 4 ≤ bitRuns1 (syracuseIter j n₀)) ∧
    -- 2. Sharp `T_NAF*(4) = 6` & unconditional ALL-`K` `nafWeight ≤ 5` elimination
    (∀ B ≥ 1, ∃ t ≤ 6, 5 ≤ nafWeight (3 ^ t * B)) ∧
    (∀ n₀ K, 1 < n₀ → Odd n₀ → 1 ≤ K → syracuseIter K n₀ = n₀ →
      ∃ j < K, 6 ≤ nafWeight (syracuseIter j n₀) ∧ 6 ≤ popcount (syracuseIter j n₀)) ∧
    -- 3. Universal two-sided `(count101, isoOnesHi)` popcount sandwich, dual TV, & `K ≤ 2 ∑ isoOnesHi`
    (∀ n, Odd n → -(count101 n : ℤ) ≤ (popcount (syracuseStep n) : ℤ) - (popcount n : ℤ) ∧
      (popcount (syracuseStep n) : ℤ) - (popcount n : ℤ) ≤ (isoOnesHi n : ℤ)) ∧
    (∀ n₀ K, 1 < n₀ → Odd n₀ → 1 ≤ K → syracuseIter K n₀ = n₀ →
      K ≤ 2 * ∑ j ∈ Finset.range K, isoOnesHi (syracuseIter j n₀)) := by
  refine ⟨fun B hB => ⟨sharp_mul_three_pow_bitRuns1_ge_two hB,
      sharp_mul_three_pow_bitRuns1_ge_three hB, sharp_mul_three_pow_bitRuns1_ge_four hB⟩,
    fun _ _ hn hodd hK hcyc => no_nontrivial_cycle_bitRuns1_le_three hn hodd hK hcyc,
    fun _ hB => sharp_mul_three_pow_nafWeight_gt_four hB,
    fun _ _ hn hodd hK hcyc => no_nontrivial_cycle_nafWeight_le_five hn hodd hK hcyc,
    fun _ hodd => (popcount_syracuseStep_le_add_isoOnesHi hodd).2.2,
    fun _ _ hn hodd hK hcyc => (syracuse_cycle_dual_tv_and_half_isoOnesHi_floor hodd hcyc).2.1 hn hK⟩

end BitRunsThreeNafFiveAndIsoOnesCarrySandwichAllKZeroPNT

end
