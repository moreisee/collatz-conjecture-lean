module

public import Collatz.Basic
public import Collatz.Core
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify
import Mathlib.Tactic.IntervalCases

/-!
# Phase 25 Pillar 2 Wave 8: Mod-48/24 Peak-Exit & Mod-12 Valley Locks, Complete `{2, 3}`-Smooth
# Forced-Residue Classification (`∀ a, b`), Exact Closed-Form `no-(1, 1)` Block Weight Sandwich,
# and Universal ALL-`d` / Balanced-Half Annihilations Through `K = 42` (ZERO Sieves, ZERO Baker, ZERO PNT!)

This standalone pure-theory module establishes four unified Pillar 2 breakthroughs generalizing
Report JD (`[JD2A]` and `[JD2B]`):

1. **§1. ALL-`K` Peak-Exit Mod-`48`/`24` Lock, Valley Mod-`12` Lock, & Complete `{2, 3}`-Smooth
   Forced-Residue Classification (`∀ a, b ∈ ℕ`, `M = 2^a · 3^b`)**:
   - `all_K_peak_exit_mod48_mod24_lock`: on EVERY nontrivial odd `3x + 1` cycle (`∀ K ≥ 1`,
     arbitrary unbounded valuations `v_j ≥ 1`), every local peak `(v_p = 1, v_{p+1} ≥ 2)` satisfies
     `x_p % 8 = 3 ∧ x_{p+1} % 12 = 5`, splitting cleanly into EXACTLY two branches:
     * `v_{p+1} = 2`: `x_p % 16 = 11 ∧ (x_p % 48 = 11 ∨ x_p % 48 = 43) ∧ x_{p+1} % 24 = 17`,
     * `3 ≤ v_{p+1}`: `x_p % 16 = 3 ∧ (x_p % 48 = 19 ∨ x_p % 48 = 35) ∧ x_{p+1} % 24 = 5`.
   - `all_K_valley_mod12_lock`: at EVERY local valley `(v_q ≥ 2, v_{q+1} = 1)`,
     `2 ∣ v_q → x_{q+1} % 12 = 7` and `¬ (2 ∣ v_q) → x_{q+1} % 12 = 11`.
   - `one_two_cycle_forced_mod16_mod24_mod12`: EVERY nontrivial `{1, 2}`-cycle (in particular
     whenever `3 * x_max + 1 < 8 * x_min`) is locked onto THREE singleton residues simultaneously:
     `11 mod 16` (`{11, 43} mod 48`), `17 mod 24`, AND `7 mod 12`.
   - `complete_two_three_smooth_forced_residue_classification`: upgrades the finite `mod 4..48`
     forced-residue probe to ALL infinitely many `{2, 3}`-smooth moduli `M = 2^a · 3^b` (`∀ a, b`)!
     Using just THREE primitive positive `ℤ_{(2)}` rational `3x + 1` cycles (`5/7 ↔ 11/7`,
     `23/5 → 37/5 → 29/5`, and `1/11 ↔ 7/11`), the exact nonempty forced sets at
     `{3 → {2}, 4 → {1, 3}, 6 → {5}, 8 → {3}, 12 → {5}}` are sharp, AND for EVERY other
     `M = 2^a · 3^b` (`2 ≤ b ∨ 4 ≤ a ∨ (3 ≤ a ∧ 1 ≤ b)`, covering `9, 16, 18, 24, 27, 32, 36, 48, ...`),
     ZERO individual residues are locally forced!

2. **§2. Exact Closed-Form `no-(1, 1)` `{1, 2}` Block Weight Sandwich, Universal Entry+Exit ALL-`d`
   Spread Floor, & Unconditional Annihilations Through `m ≤ 21` (`K ≤ 42`)**:
   - `amp_lt_nine_fourths_implies_no_one_one`: `4 * x_max + 5 < 9 * x_min` forces both `v_j ∈ {1, 2}`
     and `no-(1, 1)` (`v_j = 1 → v_{j+1} = 2`) at every step.
   - `noOneOne_blockWeight_exact_sandwich` & `noOneOne_blockWeight_spread`: direct strong-induction
     proof (ZERO dynamic programming, ZERO necklaces) of the exact closed forms
     `W_min = 5 · 3^{a+b} + 2^{a+2b} - 6 · 8^a · 3^c`,
     `W_max = 8 · 9^a · 4^c - 3^{a+b} - 7 · 2^{a+2b}`, exact attainment by `(1, 2)^a · 2^c` and
     `2^c · (2, 1)^a`, unique alternating word when `a = b + 1`, exact spread
     `2 · (9^a - 8^a) · (4^{c+1} - 3^{c+1})` (`c = b - a`), and sharp peeled end-locked bounds.
   - `all_d_balanced_block_entry_exit_spread_floor`: for EVERY `d ≥ 2`, `m ≥ 1`, `r ≥ 1`, and
     ARBITRARY unbounded `v_j ≥ 1`, any non-`m`-periodic balanced `d`-block cycle satisfies the
     universal entry+exit spread floor `2 · (2^r + 3^m) + W_b ≤ W_a`.
   - `all_d_no_one_one_hyperbolic_and_infinite_families`: for EVERY `d ≥ 2` and EVERY `r`,
     `8^a · 4^c + 9^a · 3^c ≤ (9^a - 8^a) · (4^{c+1} - 3^{c+1})`, unconditionally forcing `2 ≤ a`,
     `1 ≤ b - a`, `b - a = 1 → 9 ≤ a`, `a = 2 → 13 ≤ b - a`, and killing ALL `m ∈ {1..10}`.
   - `all_d_no_one_one_unconditional_kills_through_m30`: combined with our self-contained
     zero-sieve `5 * S < 8 * K` (from `{3..31}` alone!) and `3^m < 2^r`, kills 100% of ALL
     `m ∈ {1..16}` (`17 * d ≤ K`) AND `26 / 30` block lengths up to `m = 30` for EVERY `d ≥ 2`!
   - `balanced_half_no_one_one_unconditional_kills_m_le_21_and_27_of_30`: fusing Part A's Mod-`12`
     Peak/Valley Lock (`x_0 % 12 = 7, x_m % 12 = 5 ⇒ x_m - x_0 ≡ 10 mod 12`) with Part B's peeled
     boundary-locked weight sandwich annihilates `m = 17` (`K = 34`) too, killing **100% of ALL
     `no-(1, 1)` balanced-half cycles for `m ∈ {1..21}` (`K ∈ {2, 4, ..., 42}`, ZERO exceptions!)**
     plus `27 / 30` block lengths up to `m = 30` (`K ≤ 60`)!

3. **§3. Mandatory Double Brutal Falsification**:
   - `3x - 1` sign-flipped peaks `{5, 7}` and `{17..91}` (`5 mod 8 → 7 mod 12`, avoiding `3 mod 8`
     and `5 mod 12`).
   - Primitive positive `ℤ_{(2)}` rational `3x + 1` cycles: `(19/5, 31/5, 49/5)` verifying the exact
     mod-`48`/`24`/`12` peak/valley congruences, PLUS FOUR explicit primitive positive `ℤ_{(2)}`
     `no-(1, 1)` balanced-half cycles at `m = 5, 8, 11, 17` (`K = 10, 16, 22, 34`, where `ℕ` cycles
     are 100% annihilated!).

4. **§4. Master Capstone Theorem**.
-/

@[expose] public section

namespace ModFortyEightNoOneOneBalanced

/-!
## §0. Self-Contained Odd-Orbit, Valuation, and Cyclic Transition Primitives
-/

section OrbitPrimitives

theorem m48_iter_periodic {K n₀ : ℕ} (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    syracuseIter (j + K) n₀ = syracuseIter j n₀ := by
  rw [syracuseIter_add, hcyc]

theorem m48_iter_mul_periodic {K n₀ : ℕ} (hcyc : syracuseIter K n₀ = n₀) (t : ℕ) :
    syracuseIter (t * K) n₀ = n₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, syracuseIter_add, hcyc, ih]

theorem m48_val_ge_one {n₀ : ℕ} (hodd : n₀ % 2 = 1) (j : ℕ) :
    1 ≤ syracuseVal (syracuseIter j n₀) := by
  have hjo : syracuseIter j n₀ % 2 = 1 := syracuseIter_mod_two hodd j
  have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
  by_contra h0
  have hv0 : syracuseVal (syracuseIter j n₀) = 0 := by omega
  rw [hv0, pow_zero, one_mul] at hmul
  have hs := syracuseStep_mod_two (syracuseIter j n₀)
  omega

theorem m48_val_eq_one_iff {n₀ : ℕ} (hodd : n₀ % 2 = 1) (j : ℕ) :
    syracuseVal (syracuseIter j n₀) = 1 ↔ syracuseIter j n₀ % 4 = 3 := by
  set x := syracuseIter j n₀
  have hx : x % 2 = 1 := syracuseIter_mod_two hodd j
  have hmul : 2 ^ syracuseVal x * syracuseStep x = 3 * x + 1 := syracuseVal_mul_syracuseStep x
  have hs : syracuseStep x % 2 = 1 := syracuseStep_mod_two x
  have hv1 : 1 ≤ syracuseVal x := m48_val_ge_one hodd j
  constructor
  · intro hv
    rw [hv, pow_one] at hmul
    omega
  · intro h4
    by_contra hne
    have hv2 : 2 ≤ syracuseVal x := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hv2
    rw [ht, pow_add] at hmul
    have : 4 ∣ 3 * x + 1 := ⟨2 ^ t * syracuseStep x, by linarith⟩
    omega

theorem m48_val_ge_two_iff {n₀ : ℕ} (hodd : n₀ % 2 = 1) (j : ℕ) :
    2 ≤ syracuseVal (syracuseIter j n₀) ↔ syracuseIter j n₀ % 4 = 1 := by
  have hjo : syracuseIter j n₀ % 2 = 1 := syracuseIter_mod_two hodd j
  have hv1 : 1 ≤ syracuseVal (syracuseIter j n₀) := m48_val_ge_one hodd j
  have h1 := m48_val_eq_one_iff hodd j
  omega

theorem m48_val_eq_two_iff {n₀ : ℕ} (hodd : n₀ % 2 = 1) (j : ℕ) :
    syracuseVal (syracuseIter j n₀) = 2 ↔ syracuseIter j n₀ % 8 = 1 := by
  set x := syracuseIter j n₀
  have hx : x % 2 = 1 := syracuseIter_mod_two hodd j
  have hmul : 2 ^ syracuseVal x * syracuseStep x = 3 * x + 1 := syracuseVal_mul_syracuseStep x
  have hs : syracuseStep x % 2 = 1 := syracuseStep_mod_two x
  constructor
  · intro hv
    rw [hv] at hmul
    omega
  · intro h8
    have h4 : x % 4 = 1 := by omega
    have hv2 : 2 ≤ syracuseVal x := (m48_val_ge_two_iff hodd j).mpr h4
    by_contra hne
    have hv3 : 3 ≤ syracuseVal x := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hv3
    rw [ht, pow_add] at hmul
    have : 8 ∣ 3 * x + 1 := ⟨2 ^ t * syracuseStep x, by linarith⟩
    omega

theorem m48_val_ge_three_iff {n₀ : ℕ} (hodd : n₀ % 2 = 1) (j : ℕ) :
    3 ≤ syracuseVal (syracuseIter j n₀) ↔ syracuseIter j n₀ % 8 = 5 := by
  have hjo : syracuseIter j n₀ % 2 = 1 := syracuseIter_mod_two hodd j
  have h2 := m48_val_ge_two_iff hodd j
  have h2eq := m48_val_eq_two_iff hodd j
  omega

theorem m48_two_pow_mod_three (v : ℕ) :
    2 ^ v % 3 = if v % 2 = 0 then 1 else 2 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

theorem m48_cycle_not_div_three {K n₀ : ℕ} (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    syracuseIter j n₀ % 3 ≠ 0 := by
  have hper : syracuseIter (j + K) n₀ = syracuseIter j n₀ := m48_iter_periodic hcyc j
  have hprev : j + K = (j + K - 1) + 1 := by omega
  rw [hprev, syracuseIter_succ'] at hper
  have hmul := syracuseVal_mul_syracuseStep (syracuseIter (j + K - 1) n₀)
  rw [hper] at hmul
  intro h3
  have hd : 3 ∣ 2 ^ syracuseVal (syracuseIter (j + K - 1) n₀) * syracuseIter j n₀ :=
    dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3) _
  rw [hmul] at hd
  omega

theorem m48_syracuseStep_one : syracuseStep 1 = 1 := by
  have h := syracuseVal_mul_syracuseStep 1
  have ho := syracuseStep_mod_two 1
  have hpos := syracuseStep_pos 1
  have hle : syracuseStep 1 ≤ 4 := by
    have : 1 ≤ 2 ^ syracuseVal 1 := Nat.one_le_two_pow
    nlinarith
  have h3 : syracuseStep 1 ≠ 3 := by
    intro h3
    rw [h3] at h
    omega
  omega

theorem m48_syracuseIter_one (t : ℕ) : syracuseIter t 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [syracuseIter_succ', ih, m48_syracuseStep_one]

theorem m48_cycle_gt_one {K n₀ : ℕ} (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    1 < syracuseIter j n₀ := by
  have hjo : syracuseIter j n₀ % 2 = 1 := syracuseIter_mod_two hodd j
  by_contra hle
  have heq : syracuseIter j n₀ = 1 := by omega
  have hbig : syracuseIter ((j + 1) * K) n₀ = n₀ := m48_iter_mul_periodic hcyc (j + 1)
  have hleK : j ≤ (j + 1) * K := by nlinarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hleK
  rw [hr, Nat.add_comm, syracuseIter_add, heq, m48_syracuseIter_one] at hbig
  omega

/-- Discrete intermediate value theorem on `ℤ / K ℤ`: any periodic predicate attaining both
`True` and `False` has both a `True → False` transition and a `False → True` transition
inside `[0, K)`. -/
theorem m48_periodic_transitions {K : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hK : 0 < K) (hper : ∀ t, P (t + K) ↔ P t)
    (hT : ∃ i < K, P i) (hF : ∃ j < K, ¬ P j) :
    (∃ p < K, P p ∧ ¬ P (p + 1)) ∧ (∃ q < K, ¬ P q ∧ P (q + 1)) := by
  have hfind : ∀ (Q : ℕ → Prop) [DecidablePred Q],
      (∀ t, Q (t + K) ↔ Q t) → (∃ i < K, Q i) → (∃ j < K, ¬ Q j) →
      ∃ p < K, Q p ∧ ¬ Q (p + 1) := by
    intro Q _ hQper ⟨i, hiK, hi⟩ ⟨j, hjK, hj⟩
    by_contra hnone
    push Not at hnone
    have hstep : ∀ t, Q t → Q (t + 1) := by
      intro t ht
      have hmod : Q (t % K) := by
        have hq : ∀ q, Q (t % K + q * K) ↔ Q (t % K) := by
          intro q
          induction q with
          | zero => simp
          | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hQper, ih]
        have hdiv : t % K + (t / K) * K = t := by
          rw [mul_comm]; exact Nat.mod_add_div t K
        exact (hq (t / K)).mp (hdiv.symm ▸ ht)
      have hnext : Q (t % K + 1) := hnone (t % K) (Nat.mod_lt t hK) hmod
      have hq' : ∀ q, Q ((t % K + 1) + q * K) ↔ Q (t % K + 1) := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hQper, ih]
      have hdiv' : (t % K + 1) + (t / K) * K = t + 1 := by
        have := Nat.mod_add_div t K
        linarith
      exact hdiv' ▸ (hq' (t / K)).mpr hnext
    have hall : ∀ d, Q (i + d) := by
      intro d
      induction d with
      | zero => simpa
      | succ d ih => exact hstep (i + d) ih
    have hj_reach : Q (j + K) := by
      have hle : i ≤ j + K := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      exact hd ▸ hall d
    exact hj ((hQper j).mp hj_reach)
  refine ⟨hfind P hper hT hF, ?_⟩
  rcases hT with ⟨i₀, hi₀K, hi₀⟩
  have hneg := hfind (fun t => ¬ P t) (fun t => not_congr (hper t)) hF ⟨i₀, hi₀K, fun hn => hn hi₀⟩
  rcases hneg with ⟨q, hqK, hqF, hqT⟩
  exact ⟨q, hqK, hqF, Decidable.of_not_not hqT⟩

theorem m48_cycle_exists_peak_and_valley {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀) :
    (∃ p < K, syracuseVal (syracuseIter p n₀) = 1 ∧ 2 ≤ syracuseVal (syracuseIter (p + 1) n₀)) ∧
    (∃ q < K, 2 ≤ syracuseVal (syracuseIter q n₀) ∧ syracuseVal (syracuseIter (q + 1) n₀) = 1) := by
  have hT : ∃ i < K, syracuseVal (syracuseIter i n₀) = 1 := by
    by_contra hall
    push Not at hall
    have hdec : ∀ t ≤ K, 0 < t → syracuseIter t n₀ < n₀ := by
      intro t htK ht0
      induction t with
      | zero => omega
      | succ t ih =>
        have hv1 : 1 ≤ syracuseVal (syracuseIter t n₀) := m48_val_ge_one hodd t
        have hne : syracuseVal (syracuseIter t n₀) ≠ 1 := hall t (by omega)
        have hv2 : 2 ≤ syracuseVal (syracuseIter t n₀) := by omega
        have hmul := syracuseVal_mul_syracuseStep (syracuseIter t n₀)
        rw [← syracuseIter_succ'] at hmul
        have h4 : 4 ≤ 2 ^ syracuseVal (syracuseIter t n₀) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) hv2
        have hgt_t : 1 < syracuseIter t n₀ := m48_cycle_gt_one hodd hgt hK hcyc t
        have hlt_step : syracuseIter (t + 1) n₀ < syracuseIter t n₀ := by
          have : 4 * syracuseIter (t + 1) n₀ ≤ 3 * syracuseIter t n₀ + 1 := by nlinarith
          omega
        rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | htpos
        · simpa using hlt_step
        · exact lt_trans hlt_step (ih (by omega) htpos)
    have hKlt := hdec K le_rfl hK
    rw [hcyc] at hKlt
    omega
  have hF : ∃ j < K, ¬ (syracuseVal (syracuseIter j n₀) = 1) := by
    by_contra hall
    push Not at hall
    have hinc : ∀ t ≤ K, 0 < t → n₀ < syracuseIter t n₀ := by
      intro t htK ht0
      induction t with
      | zero => omega
      | succ t ih =>
        have hv1 : syracuseVal (syracuseIter t n₀) = 1 := hall t (by omega)
        have hmul := syracuseVal_mul_syracuseStep (syracuseIter t n₀)
        rw [← syracuseIter_succ', hv1, pow_one] at hmul
        have hgt_step : syracuseIter t n₀ < syracuseIter (t + 1) n₀ := by omega
        rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | htpos
        · simpa using hgt_step
        · exact lt_trans (ih (by omega) htpos) hgt_step
    have hKgt := hinc K le_rfl hK
    rw [hcyc] at hKgt
    omega
  have hper : ∀ t, syracuseVal (syracuseIter (t + K) n₀) = 1 ↔
      syracuseVal (syracuseIter t n₀) = 1 := by
    intro t
    rw [m48_iter_periodic hcyc t]
  obtain ⟨⟨p, hpK, hp1, hp2⟩, ⟨q, hqK, hq1, hq2⟩⟩ :=
    m48_periodic_transitions (fun t => syracuseVal (syracuseIter t n₀) = 1) hK hper hT hF
  have hp_ge2 : 2 ≤ syracuseVal (syracuseIter (p + 1) n₀) := by
    have := m48_val_ge_one hodd (p + 1); omega
  have hq_ge2 : 2 ≤ syracuseVal (syracuseIter q n₀) := by
    have := m48_val_ge_one hodd q; omega
  exact ⟨⟨p, hpK, hp1, hp_ge2⟩, ⟨q, hqK, hq_ge2, hq2⟩⟩

end OrbitPrimitives

/-!
## §1. ALL-`K` Peak-Exit Mod-`48`/`24` Lock, Valley Mod-`12` Lock, & Complete `{2, 3}`-Smooth
## Forced-Residue Classification (`∀ a, b ∈ ℕ`, `M = 2^a · 3^b`)
-/

section ForcedResiduesAndPeakValleyLocks

/-- **Exact 2-Branch Peak-Exit Mod-`48` / Mod-`24` Lock (`∀ K ≥ 1`, arbitrary valuations)**:
at EVERY local peak `(v_p = 1, v_{p+1} ≥ 2)` on any nontrivial odd `3x + 1` cycle:
1. `x_p % 8 = 3` and `x_{p+1} % 12 = 5`,
2. if `v_{p+1} = 2`, then `x_p % 16 = 11`, `x_p % 48 ∈ {11, 43}`, and `x_{p+1} % 24 = 17`,
3. if `3 ≤ v_{p+1}`, then `x_p % 16 = 3`, `x_p % 48 ∈ {19, 35}`, and `x_{p+1} % 24 = 5`,
4. unconditionally `x_p % 48 ∈ {11, 19, 35, 43}` and `x_{p+1} % 24 ∈ {5, 17}`. -/
theorem all_K_peak_exit_mod48_mod24_lock {K n₀ p : ℕ}
    (hodd : n₀ % 2 = 1) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀)
    (hp1 : syracuseVal (syracuseIter p n₀) = 1)
    (hp2 : 2 ≤ syracuseVal (syracuseIter (p + 1) n₀)) :
    let x := syracuseIter p n₀
    let y := syracuseIter (p + 1) n₀
    (x % 8 = 3 ∧ y % 12 = 5) ∧
    (syracuseVal y = 2 → x % 16 = 11 ∧ (x % 48 = 11 ∨ x % 48 = 43) ∧ y % 24 = 17) ∧
    (3 ≤ syracuseVal y → x % 16 = 3 ∧ (x % 48 = 19 ∨ x % 48 = 35) ∧ y % 24 = 5) ∧
    ((x % 48 = 11 ∨ x % 48 = 43 ∨ x % 48 = 19 ∨ x % 48 = 35) ∧
      (y % 24 = 17 ∨ y % 24 = 5)) := by
  dsimp only
  set x := syracuseIter p n₀
  set y := syracuseIter (p + 1) n₀
  have hstep : 2 * y = 3 * x + 1 := by
    have hmul := syracuseVal_mul_syracuseStep x
    rw [← syracuseIter_succ', hp1, pow_one] at hmul
    exact hmul
  have hx3 : x % 3 ≠ 0 := m48_cycle_not_div_three hK hcyc p
  have hy4 : y % 4 = 1 := (m48_val_ge_two_iff hodd (p + 1)).mp hp2
  have hbase : x % 8 = 3 ∧ y % 12 = 5 := by omega
  have hbr1 : syracuseVal y = 2 → x % 16 = 11 ∧ (x % 48 = 11 ∨ x % 48 = 43) ∧ y % 24 = 17 := by
    intro hv2
    have hy8 : y % 8 = 1 := (m48_val_eq_two_iff hodd (p + 1)).mp hv2
    omega
  have hbr2 : 3 ≤ syracuseVal y → x % 16 = 3 ∧ (x % 48 = 19 ∨ x % 48 = 35) ∧ y % 24 = 5 := by
    intro hv3
    have hy8 : y % 8 = 5 := (m48_val_ge_three_iff hodd (p + 1)).mp hv3
    omega
  refine ⟨hbase, hbr1, hbr2, ?_⟩
  rcases eq_or_lt_of_le hp2 with heq | hlt
  · obtain ⟨_, h48, h24⟩ := hbr1 heq.symm
    exact ⟨by rcases h48 with h | h <;> simp [h], Or.inl h24⟩
  · obtain ⟨_, h48, h24⟩ := hbr2 hlt
    exact ⟨by rcases h48 with h | h <;> simp [h], Or.inr h24⟩

/-- **Exact Mod-`12` Valley Drop-Parity Lock (`∀ K ≥ 1`, arbitrary valuations)**:
at EVERY local valley `(v_q ≥ 2, v_{q+1} = 1)` on any odd `3x + 1` cycle, `x_{q+1} % 4 = 3`,
even drop (`2 ∣ v_q`) locks `x_{q+1} % 12 = 7`, and odd drop (`¬ 2 ∣ v_q`) locks `x_{q+1} % 12 = 11`. -/
theorem all_K_valley_mod12_lock {n₀ q : ℕ}
    (hodd : n₀ % 2 = 1)
    (hq1 : syracuseVal (syracuseIter (q + 1) n₀) = 1) :
    let v := syracuseVal (syracuseIter q n₀)
    let y := syracuseIter (q + 1) n₀
    y % 4 = 3 ∧
    (v % 2 = 0 → y % 12 = 7) ∧
    (v % 2 = 1 → y % 12 = 11) ∧
    (y % 12 = 7 ∨ y % 12 = 11) := by
  dsimp only
  set x := syracuseIter q n₀
  set v := syracuseVal x
  set y := syracuseIter (q + 1) n₀
  have hmul : 2 ^ v * y = 3 * x + 1 := by
    have h := syracuseVal_mul_syracuseStep x
    rw [← syracuseIter_succ'] at h
    exact h
  have hy4 : y % 4 = 3 := (m48_val_eq_one_iff hodd (q + 1)).mp hq1
  have hmod3 : (2 ^ v % 3) * (y % 3) % 3 = 1 := by
    have : (2 ^ v * y) % 3 = (3 * x + 1) % 3 := congrArg (· % 3) hmul
    rw [Nat.mul_mod] at this
    omega
  have hpow3 := m48_two_pow_mod_three v
  have heven : v % 2 = 0 → y % 12 = 7 := by
    intro hv
    simp only [hv, ↓reduceIte] at hpow3
    rw [hpow3] at hmod3
    omega
  have hoddv : v % 2 = 1 → y % 12 = 11 := by
    intro hv
    have hne : v % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hpow3
    rw [hpow3] at hmod3
    omega
  refine ⟨hy4, heven, hoddv, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one v with hv | hv
  · exact Or.inl (heven hv)
  · exact Or.inr (hoddv hv)

/-- **Universal ALL-`K` Forced Residues & Minimal Forced Sets (`mod 3, 4, 6, 8, 12, 16, 24, 48`)**:
every nontrivial odd `3x + 1` cycle (`∀ K ≥ 1`, arbitrary valuations) MUST visit:
`2 mod 3`, `1 mod 4`, `3 mod 4`, `5 mod 6`, `3 mod 8`, `5 mod 12`, `{7, 11} mod 12`,
`{3, 11} mod 16`, `{5, 17} mod 24`, AND `{11, 19, 35, 43} mod 48`. -/
theorem all_K_forced_residues_mod_3_4_6_8_12_and_sets {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀) :
    (∃ j < K, syracuseIter j n₀ % 3 = 2) ∧
    (∃ j < K, syracuseIter j n₀ % 4 = 1) ∧
    (∃ j < K, syracuseIter j n₀ % 4 = 3) ∧
    (∃ j < K, syracuseIter j n₀ % 6 = 5) ∧
    (∃ j < K, syracuseIter j n₀ % 8 = 3) ∧
    (∃ j < K, syracuseIter j n₀ % 12 = 5) ∧
    (∃ j < K, syracuseIter j n₀ % 12 = 7 ∨ syracuseIter j n₀ % 12 = 11) ∧
    (∃ j < K, syracuseIter j n₀ % 16 = 3 ∨ syracuseIter j n₀ % 16 = 11) ∧
    (∃ j < K, syracuseIter j n₀ % 24 = 5 ∨ syracuseIter j n₀ % 24 = 17) ∧
    (∃ j < K, syracuseIter j n₀ % 48 = 11 ∨ syracuseIter j n₀ % 48 = 19 ∨
              syracuseIter j n₀ % 48 = 35 ∨ syracuseIter j n₀ % 48 = 43) := by
  obtain ⟨⟨p, hpK, hp1, hp2⟩, ⟨q, hqK, _, hq2⟩⟩ :=
    m48_cycle_exists_peak_and_valley hodd hgt hK hcyc
  have hpk := all_K_peak_exit_mod48_mod24_lock hodd hK hcyc hp1 hp2
  have hvl := all_K_valley_mod12_lock hodd hq2
  have hmod_step : ∀ t, syracuseIter ((t + 1) % K) n₀ = syracuseIter (t + 1) n₀ := by
    intro t
    have hdiv : (t + 1) % K + ((t + 1) / K) * K = t + 1 := by
      have h := Nat.mod_add_div (t + 1) K
      linarith
    have hmul : ∀ m, syracuseIter ((t + 1) % K + m * K) n₀ = syracuseIter ((t + 1) % K) n₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, m48_iter_periodic hcyc, ih]
    conv_rhs => rw [← hdiv]
    exact (hmul ((t + 1) / K)).symm
  set p1 := (p + 1) % K
  set q1 := (q + 1) % K
  have hp1K : p1 < K := Nat.mod_lt _ hK
  have hq1K : q1 < K := Nat.mod_lt _ hK
  have hp1eq : syracuseIter p1 n₀ = syracuseIter (p + 1) n₀ := hmod_step p
  have hq1eq : syracuseIter q1 n₀ = syracuseIter (q + 1) n₀ := hmod_step q
  have hx8 : syracuseIter p n₀ % 8 = 3 := hpk.1.1
  have hy12 : syracuseIter p1 n₀ % 12 = 5 := hp1eq ▸ hpk.1.2
  have hx48 : syracuseIter p n₀ % 48 = 11 ∨ syracuseIter p n₀ % 48 = 43 ∨
              syracuseIter p n₀ % 48 = 19 ∨ syracuseIter p n₀ % 48 = 35 := hpk.2.2.2.1
  have hy24 : syracuseIter p1 n₀ % 24 = 17 ∨ syracuseIter p1 n₀ % 24 = 5 := hp1eq ▸ hpk.2.2.2.2
  have hv12 : syracuseIter q1 n₀ % 12 = 7 ∨ syracuseIter q1 n₀ % 12 = 11 := hq1eq ▸ hvl.2.2.2
  refine ⟨⟨p1, hp1K, by omega⟩, ⟨p1, hp1K, by omega⟩, ⟨p, hpK, by omega⟩,
    ⟨p1, hp1K, by omega⟩, ⟨p, hpK, hx8⟩, ⟨p1, hp1K, hy12⟩, ⟨q1, hq1K, hv12⟩,
    ⟨p, hpK, by omega⟩, ⟨p1, hp1K, by omega⟩, ⟨p, hpK, by omega⟩⟩

/-- **Triple Singleton Forcing for `{1, 2}`-Cycles (`∀ K ≥ 1`)**:
every nontrivial `{1, 2}`-cycle (and automatically every cycle with `3 * x_max + 1 < 8 * x_min`)
MUST visit the THREE singleton residues `11 mod 16`, `17 mod 24`, AND `7 mod 12` (with peak exit
locked to `{11, 43} mod 48 → 17 mod 24`). -/
theorem one_two_cycle_forced_mod16_mod24_mod12 {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2) :
    (∃ p < K, syracuseIter p n₀ % 16 = 11 ∧
      (syracuseIter p n₀ % 48 = 11 ∨ syracuseIter p n₀ % 48 = 43) ∧
      syracuseIter (p + 1) n₀ % 24 = 17) ∧
    (∃ q < K, syracuseIter (q + 1) n₀ % 12 = 7) := by
  obtain ⟨⟨p, hpK, hp1, hp2⟩, ⟨q, hqK, hq1, hq2⟩⟩ :=
    m48_cycle_exists_peak_and_valley hodd hgt hK hcyc
  have hp_eq2 : syracuseVal (syracuseIter (p + 1) n₀) = 2 := by
    have := h12 (p + 1); omega
  have hq_eq2 : syracuseVal (syracuseIter q n₀) = 2 := by
    have := h12 q; omega
  have hpk := (all_K_peak_exit_mod48_mod24_lock hodd hK hcyc hp1 hp2).2.1 hp_eq2
  have hvl := (all_K_valley_mod12_lock hodd hq2).2.1 (by omega)
  exact ⟨⟨p, hpK, hpk⟩, ⟨q, hqK, hvl⟩⟩

/-- Exact amplitude bridge to `{1, 2}`-cycles: `3 * x_max + 1 < 8 * x_min` forces `v_j ≤ 2`
at every step. -/
theorem m48_amp_lt_eight_thirds_implies_val_le_two {n₀ x_min x_max : ℕ}
    (hmin : ∀ j, x_min ≤ syracuseIter j n₀)
    (hmax : ∀ j, syracuseIter j n₀ ≤ x_max)
    (hamp : 3 * x_max + 1 < 8 * x_min) (j : ℕ) :
    syracuseVal (syracuseIter j n₀) ≤ 2 := by
  by_contra hgt
  have hv3 : 3 ≤ syracuseVal (syracuseIter j n₀) := by omega
  have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
  rw [← syracuseIter_succ'] at hmul
  have h8 : 8 ≤ 2 ^ syracuseVal (syracuseIter j n₀) := Nat.pow_le_pow_right (by decide : 0 < 2) hv3
  have h1 := hmin (j + 1)
  have h2 := hmax j
  nlinarith

/-!
### Complete `{2, 3}`-Smooth Forced-Residue Classification (`∀ a, b ∈ ℕ`, `M = 2^a · 3^b`)

A primitive positive `ℤ_{(2)}` rational `3x + 1` cycle `(D, xs, vs)` with `gcd(D, 6) = 1` satisfies
`2^{v_i} * x_{i+1} = 3 * x_i + D` and projects to a valid mixed directed cycle in the exact
Syracuse transition graph `mod M` for EVERY `M = 2^a · 3^b`. Because `Nat.Coprime D M`, the
rational `x_i / D` avoids residue `u mod M` if and only if `x_i % M ≠ (D * u) % M`.
-/

/-- Exact certificate for a positive rational `ℤ_{(2)}` `3x + 1` cycle `(xs[i] / D)` with odd
coprime-to-`3` denominator `D`, mixed valuations (`v = 1` and `v ≥ 2`), and exact step law
`2^{v_i} * xs[i + 1] = 3 * xs[i] + D`. -/
def IsValidRatCycle (D : ℕ) (xs vs : List ℕ) : Prop :=
  0 < D ∧ D % 2 = 1 ∧ D % 3 ≠ 0 ∧
  2 ≤ xs.length ∧ vs.length = xs.length ∧
  (∀ i < xs.length,
    0 < xs.getD i 0 ∧ xs.getD i 0 % 2 = 1 ∧ xs.getD i 0 % 3 ≠ 0 ∧ 1 ≤ vs.getD i 0 ∧
    2 ^ (vs.getD i 0) * xs.getD ((i + 1) % xs.length) 0 = 3 * xs.getD i 0 + D) ∧
  (∃ i < vs.length, vs.getD i 0 = 1) ∧
  (∃ i < vs.length, 2 ≤ vs.getD i 0)

/-- Rational cycle `(xs / D)` avoids residue `u mod M` (equivalently, `x / D ≢ u (mod M)` for
every element `x ∈ xs`, when `Nat.Coprime D M`). -/
def RatCycleAvoidsMod (M u D : ℕ) (xs : List ℕ) : Prop :=
  ∀ x ∈ xs, x % M ≠ (D * u) % M

/-- Witness `C₁`: `5/7 ↔ 11/7` (`K = 2, S = 4, D = 7, v = [1, 3]`). -/
def ratC1_D : ℕ := 7
def ratC1_xs : List ℕ := [5, 11]
def ratC1_vs : List ℕ := [1, 3]

/-- Witness `C₂`: `23/5 → 37/5 → 29/5 → 23/5` (`K = 3, S = 5, D = 5, v = [1, 2, 2]`). -/
def ratC2_D : ℕ := 5
def ratC2_xs : List ℕ := [23, 37, 29]
def ratC2_vs : List ℕ := [1, 2, 2]

/-- Witness `C₃`: `1/11 ↔ 7/11` (`K = 2, S = 6, D = 11, v = [1, 5]`). -/
def ratC3_D : ℕ := 11
def ratC3_xs : List ℕ := [1, 7]
def ratC3_vs : List ℕ := [1, 5]

theorem ratC1_valid : IsValidRatCycle ratC1_D ratC1_xs ratC1_vs := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ⟨0, by decide, rfl⟩,
    ⟨1, by decide, by decide⟩⟩
  intro i hi
  simp only [ratC1_xs, List.length_cons, List.length_nil] at hi
  interval_cases i <;> decide

theorem ratC2_valid : IsValidRatCycle ratC2_D ratC2_xs ratC2_vs := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ⟨0, by decide, rfl⟩,
    ⟨1, by decide, by decide⟩⟩
  intro i hi
  simp only [ratC2_xs, List.length_cons, List.length_nil] at hi
  interval_cases i <;> decide

theorem ratC3_valid : IsValidRatCycle ratC3_D ratC3_xs ratC3_vs := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ⟨0, by decide, rfl⟩,
    ⟨1, by decide, by decide⟩⟩
  intro i hi
  simp only [ratC3_xs, List.length_cons, List.length_nil] at hi
  interval_cases i <;> decide

theorem ratCycleAvoids_of_dvd {d M u D : ℕ} {xs : List ℕ}
    (hd : d ∣ M) (hav : RatCycleAvoidsMod d (u % d) D xs) :
    RatCycleAvoidsMod M u D xs := by
  intro x hx heq
  apply hav x hx
  have h1 : x % M % d = (D * u) % M % d := congrArg (· % d) heq
  rw [Nat.mod_mod_of_dvd x hd, Nat.mod_mod_of_dvd (D * u) hd] at h1
  rw [h1]
  rw [Nat.mul_mod D (u % d), Nat.mod_mod, ← Nat.mul_mod]

private def checkPairDisjointMod (d D1 : ℕ) (xs1 : List ℕ) (D2 : ℕ) (xs2 : List ℕ) : Bool :=
  (List.range d).all fun u =>
    xs1.all (fun x => x % d != (D1 * u) % d) || xs2.all (fun x => x % d != (D2 * u) % d)

private theorem checkPairDisjointMod_sound {d D1 : ℕ} {xs1 : List ℕ} {D2 : ℕ} {xs2 : List ℕ}
    (h : checkPairDisjointMod d D1 xs1 D2 xs2 = true) (u : ℕ) (hu : u < d) :
    RatCycleAvoidsMod d u D1 xs1 ∨ RatCycleAvoidsMod d u D2 xs2 := by
  rw [checkPairDisjointMod, List.all_eq_true] at h
  have h1 := h u (List.mem_range.mpr hu)
  rw [Bool.or_eq_true] at h1
  rcases h1 with hL | hR
  · left
    rw [List.all_eq_true] at hL
    intro x hx
    have hx' := hL x hx
    simpa [bne_iff_ne] using hx'
  · right
    rw [List.all_eq_true] at hR
    intro x hx
    have hx' := hR x hx
    simpa [bne_iff_ne] using hx'

theorem ratC1_C2_disjoint_mod16 :
    ∀ u < 16, RatCycleAvoidsMod 16 u ratC1_D ratC1_xs ∨ RatCycleAvoidsMod 16 u ratC2_D ratC2_xs :=
  checkPairDisjointMod_sound (by decide)

theorem ratC1_C2_disjoint_mod24 :
    ∀ u < 24, RatCycleAvoidsMod 24 u ratC1_D ratC1_xs ∨ RatCycleAvoidsMod 24 u ratC2_D ratC2_xs :=
  checkPairDisjointMod_sound (by decide)

theorem ratC2_C3_disjoint_mod9 :
    ∀ u < 9, RatCycleAvoidsMod 9 u ratC2_D ratC2_xs ∨ RatCycleAvoidsMod 9 u ratC3_D ratC3_xs :=
  checkPairDisjointMod_sound (by decide)

theorem coprime_two_pow_mul_three_pow {D : ℕ} (h2 : Nat.Coprime D 2) (h3 : Nat.Coprime D 3)
    (a b : ℕ) : Nat.Coprime D (2 ^ a * 3 ^ b) :=
  Nat.Coprime.mul_right (Nat.Coprime.pow_right a h2) (Nat.Coprime.pow_right b h3)

/-- **COMPLETE ALL-`(a, b)` `{2, 3}`-Smooth Forced-Residue Classification (`∀ a, b ∈ ℕ`, `M = 2^a · 3^b`)**:
1. **Exact sharpness at `{3, 6, 8, 12}`**: every non-forced odd coprime-to-`3` residue at
   `M = 3` (`1`), `M = 6` (`1`), `M = 8` (`1, 5, 7`), and `M = 12` (`1, 7, 11`) is avoided by
   `C₁ = (5/7 ↔ 11/7)` or `C₂ = (23/5 → 37/5 → 29/5)`.
2. **ZERO individually forced residues for EVERY OTHER `{2, 3}`-smooth modulus `M = 2^a · 3^b`**
   (`2 ≤ b ∨ 4 ≤ a ∨ (3 ≤ a ∧ 1 ≤ b)`, covering ALL infinitely many moduli
   `9, 16, 18, 24, 27, 32, 36, 48, 54, 64, 72, 96, ...` simultaneously!): for EVERY residue `u`,
   at least one of the THREE explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles
   `{C₁, C₂, C₃}` has denominator coprime to `M` and avoids `u mod M`! -/
theorem complete_two_three_smooth_forced_residue_classification :
    -- (1) Exact sharpness at M ∈ {3, 6, 8, 12}:
    (RatCycleAvoidsMod 3 1 ratC1_D ratC1_xs ∧
     RatCycleAvoidsMod 6 1 ratC1_D ratC1_xs ∧
     RatCycleAvoidsMod 8 1 ratC1_D ratC1_xs ∧
     RatCycleAvoidsMod 8 7 ratC1_D ratC1_xs ∧
     RatCycleAvoidsMod 8 5 ratC2_D ratC2_xs ∧
     RatCycleAvoidsMod 12 1 ratC1_D ratC1_xs ∧
     RatCycleAvoidsMod 12 7 ratC1_D ratC1_xs ∧
     RatCycleAvoidsMod 12 11 ratC2_D ratC2_xs) ∧
    -- (2) ZERO individually forced residues for EVERY M = 2^a · 3^b ∉ {1, 2, 3, 4, 6, 8, 12}:
    (∀ a b u : ℕ, (2 ≤ b ∨ 4 ≤ a ∨ (3 ≤ a ∧ 1 ≤ b)) →
      let M := 2 ^ a * 3 ^ b
      (Nat.Coprime ratC1_D M ∧ RatCycleAvoidsMod M u ratC1_D ratC1_xs) ∨
      (Nat.Coprime ratC2_D M ∧ RatCycleAvoidsMod M u ratC2_D ratC2_xs) ∨
      (Nat.Coprime ratC3_D M ∧ RatCycleAvoidsMod M u ratC3_D ratC3_xs)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> [decide; simp_all [ratC1_xs, ratC1_D]]
  · intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> [decide; simp_all [ratC1_xs, ratC1_D]]
  · intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> [decide; simp_all [ratC1_xs, ratC1_D]]
  · intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> [decide; simp_all [ratC1_xs, ratC1_D]]
  · intro x hx
    simp only [ratC2_xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> [decide; simp_all [ratC1_xs, ratC1_D]]
  · intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> [decide; simp_all [ratC1_xs, ratC1_D]]
  · intro x hx
    simp only [ratC2_xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro a b u hcond
    dsimp only
    have hc1 : Nat.Coprime ratC1_D (2 ^ a * 3 ^ b) :=
      coprime_two_pow_mul_three_pow (by decide) (by decide) a b
    have hc2 : Nat.Coprime ratC2_D (2 ^ a * 3 ^ b) :=
      coprime_two_pow_mul_three_pow (by decide) (by decide) a b
    have hc3 : Nat.Coprime ratC3_D (2 ^ a * 3 ^ b) :=
      coprime_two_pow_mul_three_pow (by decide) (by decide) a b
    rcases hcond with hb2 | ha4 | ⟨ha3, hb1⟩
    · have hdvd : 9 ∣ 2 ^ a * 3 ^ b := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hb2
        rw [hk, pow_add]
        exact ⟨2 ^ a * 3 ^ k, by ring⟩
      rcases ratC2_C3_disjoint_mod9 (u % 9) (Nat.mod_lt u (by decide)) with h2 | h3
      · exact Or.inr (Or.inl ⟨hc2, ratCycleAvoids_of_dvd hdvd h2⟩)
      · exact Or.inr (Or.inr ⟨hc3, ratCycleAvoids_of_dvd hdvd h3⟩)
    · have hdvd : 16 ∣ 2 ^ a * 3 ^ b := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha4
        rw [hk, pow_add]
        exact ⟨2 ^ k * 3 ^ b, by ring⟩
      rcases ratC1_C2_disjoint_mod16 (u % 16) (Nat.mod_lt u (by decide)) with h1 | h2
      · exact Or.inl ⟨hc1, ratCycleAvoids_of_dvd hdvd h1⟩
      · exact Or.inr (Or.inl ⟨hc2, ratCycleAvoids_of_dvd hdvd h2⟩)
    · have hdvd : 24 ∣ 2 ^ a * 3 ^ b := by
        obtain ⟨k1, hk1⟩ := Nat.exists_eq_add_of_le ha3
        obtain ⟨k2, hk2⟩ := Nat.exists_eq_add_of_le hb1
        rw [hk1, hk2, pow_add, pow_add]
        exact ⟨2 ^ k1 * 3 ^ k2, by ring⟩
      rcases ratC1_C2_disjoint_mod24 (u % 24) (Nat.mod_lt u (by decide)) with h1 | h2
      · exact Or.inl ⟨hc1, ratCycleAvoids_of_dvd hdvd h1⟩
      · exact Or.inr (Or.inl ⟨hc2, ratCycleAvoids_of_dvd hdvd h2⟩)

end ForcedResiduesAndPeakValleyLocks

/-!
## §2. Exact Closed-Form `no-(1, 1)` `{1, 2}` Block Weight Sandwich, Universal Entry+Exit ALL-`d`
## Spread Floor, and Unconditional Annihilations Through `m ≤ 21` (`K ≤ 42`)
-/

section NoOneOneExactWeightSandwich

/-- Automatic amplitude bridge to `no-(1, 1)` `{1, 2}`-cycles: `4 * x_max + 5 < 9 * x_min`
forces both `v_j ∈ {1, 2}` AND no consecutive `(1, 1)` (`v_j = 1 → v_{j+1} = 2`) at every step. -/
theorem amp_lt_nine_fourths_implies_no_one_one {n₀ x_min x_max : ℕ}
    (hodd : n₀ % 2 = 1)
    (hmin : ∀ j, x_min ≤ syracuseIter j n₀)
    (hmax : ∀ j, syracuseIter j n₀ ≤ x_max)
    (hamp : 4 * x_max + 5 < 9 * x_min) :
    (∀ j, syracuseVal (syracuseIter j n₀) ≤ 2) ∧
    (∀ j, syracuseVal (syracuseIter j n₀) = 1 → syracuseVal (syracuseIter (j + 1) n₀) = 2) := by
  have hle2 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2 :=
    m48_amp_lt_eight_thirds_implies_val_le_two hmin hmax (by omega)
  refine ⟨hle2, fun j hj1 => ?_⟩
  have h1 : 1 ≤ syracuseVal (syracuseIter (j + 1) n₀) := m48_val_ge_one hodd (j + 1)
  have h2 : syracuseVal (syracuseIter (j + 1) n₀) ≤ 2 := hle2 (j + 1)
  by_contra hne
  have hj2 : syracuseVal (syracuseIter (j + 1) n₀) = 1 := by omega
  have hm1 := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
  rw [← syracuseIter_succ', hj1, pow_one] at hm1
  have hm2 := syracuseVal_mul_syracuseStep (syracuseIter (j + 1) n₀)
  rw [← syracuseIter_succ', hj2, pow_one, show j + 1 + 1 = j + 2 by rfl] at hm2
  have hxmin := hmin j
  have hxmax := hmax (j + 2)
  omega

/-- Pure `List ℕ` Syracuse block weight `W(v_0 :: tail) = 3^{|tail|} + 2^{v_0} · W(tail)`. -/
def m48BlockWeight : List ℕ → ℕ
  | [] => 0
  | v :: tail => 3 ^ tail.length + 2 ^ v * m48BlockWeight tail

theorem m48BlockWeight_append (us vs : List ℕ) :
    m48BlockWeight (us ++ vs) =
      3 ^ vs.length * m48BlockWeight us + 2 ^ us.sum * m48BlockWeight vs := by
  induction us with
  | nil => simp [m48BlockWeight]
  | cons u us ih =>
    simp only [List.cons_append, m48BlockWeight, List.length_append, List.sum_cons, ih, pow_add]
    ring

theorem m48BlockWeight_concat (pref : List ℕ) (v : ℕ) :
    m48BlockWeight (pref ++ [v]) = 3 * m48BlockWeight pref + 2 ^ pref.sum := by
  rw [m48BlockWeight_append]
  simp [m48BlockWeight]

/-- The list of `m` consecutive Syracuse valuations starting at `syracuseIter start n₀`. -/
def m48OrbitVals (n₀ start : ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => syracuseVal (syracuseIter start n₀) :: m48OrbitVals n₀ (start + 1) m

theorem m48OrbitVals_length (n₀ start m : ℕ) : (m48OrbitVals n₀ start m).length = m := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih => simp [m48OrbitVals, ih]

theorem m48OrbitVals_snoc (n₀ start m : ℕ) :
    m48OrbitVals n₀ start (m + 1) =
      m48OrbitVals n₀ start m ++ [syracuseVal (syracuseIter (start + m) n₀)] := by
  induction m generalizing start with
  | zero => simp [m48OrbitVals]
  | succ m ih =>
    conv_lhs => rw [m48OrbitVals]
    conv_rhs => rw [m48OrbitVals]
    rw [List.cons_append]
    congr 1
    rw [ih (start + 1)]
    congr 2
    ring_nf

theorem m48OrbitVals_sum_eq (n₀ start m : ℕ) :
    (m48OrbitVals n₀ start m).sum = syracuseExpSum m (syracuseIter start n₀) := by
  induction m with
  | zero => simp [m48OrbitVals, syracuseExpSum]
  | succ m ih =>
    rw [m48OrbitVals_snoc, List.sum_append, List.sum_singleton, ih, syracuseExpSum,
      ← syracuseIter_add, Nat.add_comm m start]

theorem m48BlockWeight_orbitVals_eq (n₀ start m : ℕ) :
    m48BlockWeight (m48OrbitVals n₀ start m) = syracuseNum m (syracuseIter start n₀) := by
  induction m with
  | zero => simp [m48OrbitVals, m48BlockWeight, syracuseNum]
  | succ m ih =>
    rw [m48OrbitVals_snoc, m48BlockWeight_concat, ih, m48OrbitVals_sum_eq, syracuseNum]

theorem m48_orbit_block_affine (n₀ start m : ℕ) :
    2 ^ (m48OrbitVals n₀ start m).sum * syracuseIter (start + m) n₀ =
      3 ^ m * syracuseIter start n₀ + m48BlockWeight (m48OrbitVals n₀ start m) := by
  rw [m48OrbitVals_sum_eq, m48BlockWeight_orbitVals_eq, Nat.add_comm start m, syracuseIter_add]
  exact syracuse_affine m (syracuseIter start n₀)

/-- Predicate asserting that every entry of `vs` is `1` or `2`. -/
def IsOneTwo (vs : List ℕ) : Prop := ∀ v ∈ vs, v = 1 ∨ v = 2

/-- Predicate asserting that `vs` has no two adjacent `1`s. -/
def NoOneOne : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ¬ (a = 1 ∧ b = 1) ∧ NoOneOne (b :: rest)

theorem noOneOne_tail {v : ℕ} {vs : List ℕ} (h : NoOneOne (v :: vs)) : NoOneOne vs := by
  cases vs with
  | nil => trivial
  | cons w ws => exact h.2

theorem noOneOne_of_append_left {us vs : List ℕ} (h : NoOneOne (us ++ vs)) : NoOneOne us := by
  induction us with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b tail =>
      simp only [List.cons_append, NoOneOne] at h ⊢
      exact ⟨h.1, ih h.2⟩

theorem isOneTwo_counts {vs : List ℕ} (h12 : IsOneTwo vs) :
    vs.length = vs.count 1 + vs.count 2 ∧ vs.sum = vs.count 1 + 2 * vs.count 2 := by
  induction vs with
  | nil => simp
  | cons v rest ih =>
    have hv := h12 v (List.mem_cons_self ..)
    have hrest : IsOneTwo rest := fun w hw => h12 w (List.mem_cons_of_mem v hw)
    obtain ⟨hlen, hsum⟩ := ih hrest
    rcases hv with rfl | rfl
    · simp only [List.length_cons, List.sum_cons, List.count_cons_self,
        List.count_cons_of_ne (by decide : (1 : ℕ) ≠ 2)]
      omega
    · simp only [List.length_cons, List.sum_cons, List.count_cons_self,
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1)]
      omega

theorem noOneOne_count_one_le {vs : List ℕ} (h12 : IsOneTwo vs) (hno : NoOneOne vs) :
    vs.count 1 ≤ vs.count 2 + 1 := by
  generalize hn : vs.length = n
  induction n using Nat.strongRecOn generalizing vs with
  | ind n ih =>
    cases vs with
    | nil => simp
    | cons v rest =>
      have hv := h12 v (List.mem_cons_self ..)
      have hrest : IsOneTwo rest := fun w hw => h12 w (List.mem_cons_of_mem v hw)
      rcases hv with rfl | rfl
      · cases rest with
        | nil => simp
        | cons w tail =>
          have hw := h12 w (List.mem_cons_of_mem 1 (List.mem_cons_self ..))
          have hne : ¬ (1 = 1 ∧ w = 1) := hno.1
          have hw2 : w = 2 := by rcases hw with rfl | rfl <;> omega
          subst hw2
          have htail12 : IsOneTwo tail :=
            fun z hz => h12 z (List.mem_cons_of_mem 1 (List.mem_cons_of_mem 2 hz))
          have htailno : NoOneOne tail := noOneOne_tail hno.2
          have hle := ih tail.length (by simp at hn; omega) htail12 htailno rfl
          simp only [List.count_cons_self,
            List.count_cons_of_ne (by decide : (1 : ℕ) ≠ 2),
            List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1)]
          omega
      · have hle := ih rest.length (by simp at hn; omega) hrest (noOneOne_tail hno) rfl
        simp only [List.count_cons_self,
          List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1)]
        omega

/-- Unique alternating word theorem (`a = b + 1`): every `no-(1, 1)` `{1, 2}`-word with
`a = b + 1` has the exact locked weight `W + 7 · 2^{3b + 1} = 5 · 3^{2b + 1}` (ZERO spread!). -/
theorem noOneOne_unique_alt_weight {vs : List ℕ} (h12 : IsOneTwo vs) (hno : NoOneOne vs)
    (heq : vs.count 1 = vs.count 2 + 1) :
    m48BlockWeight vs + 7 * 2 ^ (3 * vs.count 2 + 1) = 5 * 3 ^ (2 * vs.count 2 + 1) := by
  generalize hn : vs.length = n
  induction n using Nat.strongRecOn generalizing vs with
  | ind n ih =>
    cases vs with
    | nil => simp at heq
    | cons v rest =>
      have hv := h12 v (List.mem_cons_self ..)
      have hrest : IsOneTwo rest := fun w hw => h12 w (List.mem_cons_of_mem v hw)
      rcases hv with rfl | rfl
      · cases rest with
        | nil => simp [m48BlockWeight]
        | cons w tail =>
          have hw := h12 w (List.mem_cons_of_mem 1 (List.mem_cons_self ..))
          have hw2 : w = 2 := by rcases hw with rfl | rfl; exact False.elim (hno.1 ⟨rfl, rfl⟩); rfl
          subst hw2
          have htail12 : IsOneTwo tail :=
            fun z hz => h12 z (List.mem_cons_of_mem 1 (List.mem_cons_of_mem 2 hz))
          have htailno : NoOneOne tail := noOneOne_tail hno.2
          have htc : tail.count 1 = tail.count 2 + 1 := by
            simp only [List.count_cons_self,
              List.count_cons_of_ne (by decide : (1 : ℕ) ≠ 2),
              List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1)] at heq
            omega
          have hih := ih tail.length (by simp at hn; omega) htail12 htailno htc rfl
          obtain ⟨htlen, _⟩ := isOneTwo_counts htail12
          set b' := tail.count 2
          have hlen_eq : tail.length = 2 * b' + 1 := by omega
          have hcnt2 : (1 :: 2 :: tail).count 2 = b' + 1 := by
            simp [List.count_cons_of_ne (by decide : (1 : ℕ) ≠ 2), b']
          rw [hcnt2]
          simp only [m48BlockWeight, List.length_cons, hlen_eq]
          have hp3 : 3 ^ (2 * (b' + 1) + 1) = 9 * 3 ^ (2 * b' + 1) := by
            rw [show 2 * (b' + 1) + 1 = (2 * b' + 1) + 2 by omega, pow_add]; ring
          have hp3' : 3 ^ (2 * b' + 1 + 1) = 3 * 3 ^ (2 * b' + 1) := by
            rw [pow_succ']
          have hp2 : 2 ^ (3 * (b' + 1) + 1) = 8 * 2 ^ (3 * b' + 1) := by
            rw [show 3 * (b' + 1) + 1 = (3 * b' + 1) + 3 by omega, pow_add]; ring
          rw [hp3, hp3', hp2]
          linarith
      · have hle := noOneOne_count_one_le hrest (noOneOne_tail hno)
        simp only [List.count_cons_self,
          List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1)] at heq
        omega

/-- **Exact Closed-Form `no-(1, 1)` `{1, 2}` Block Weight Sandwich (ZERO DP, ZERO Necklaces!)**:
for EVERY `no-(1, 1)` `{1, 2}`-word `vs` with `a = count 1 vs ≤ b = count 2 vs` and `c = b - a`:
- **Lower bound**: `5 · 3^{a+b} + 2^{a+2b} ≤ W(vs) + 6 · 8^a · 3^c`,
- **Upper bound**: `W(vs) + 3^{a+b} + 7 · 2^{a+2b} ≤ 8 · 9^a · 4^c`. -/
theorem noOneOne_blockWeight_exact_sandwich {vs : List ℕ}
    (h12 : IsOneTwo vs) (hno : NoOneOne vs) (hab : vs.count 1 ≤ vs.count 2) :
    let a := vs.count 1
    let b := vs.count 2
    let c := b - a
    5 * 3 ^ (a + b) + 2 ^ (a + 2 * b) ≤ m48BlockWeight vs + 6 * 8 ^ a * 3 ^ c ∧
    m48BlockWeight vs + 3 ^ (a + b) + 7 * 2 ^ (a + 2 * b) ≤ 8 * 9 ^ a * 4 ^ c := by
  generalize hn : vs.length = n
  induction n using Nat.strongRecOn generalizing vs with
  | ind n ih =>
    dsimp only
    cases vs with
    | nil => simp [m48BlockWeight]
    | cons v rest =>
      have hv := h12 v (List.mem_cons_self ..)
      have hrest : IsOneTwo rest := fun w hw => h12 w (List.mem_cons_of_mem v hw)
      rcases hv with rfl | rfl
      · cases rest with
        | nil => simp at hab
        | cons w tail =>
          have hw := h12 w (List.mem_cons_of_mem 1 (List.mem_cons_self ..))
          have hw2 : w = 2 := by rcases hw with rfl | rfl; exact False.elim (hno.1 ⟨rfl, rfl⟩); rfl
          subst hw2
          have htail12 : IsOneTwo tail :=
            fun z hz => h12 z (List.mem_cons_of_mem 1 (List.mem_cons_of_mem 2 hz))
          have htailno : NoOneOne tail := noOneOne_tail hno.2
          set a' := tail.count 1
          set b' := tail.count 2
          have ha_eq : (1 :: 2 :: tail).count 1 = a' + 1 := by
            simp [List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1), a']
          have hb_eq : (1 :: 2 :: tail).count 2 = b' + 1 := by
            simp [List.count_cons_of_ne (by decide : (1 : ℕ) ≠ 2), b']
          have hab' : a' ≤ b' := by rw [ha_eq, hb_eq] at hab; omega
          obtain ⟨hlo, hhi⟩ := ih tail.length (by simp at hn; omega) htail12 htailno hab' rfl
          obtain ⟨htlen, _⟩ := isOneTwo_counts htail12
          set c := b' - a'
          have hc_eq : (b' + 1) - (a' + 1) = c := by omega
          rw [ha_eq, hb_eq, hc_eq]
          simp only [m48BlockWeight, List.length_cons, htlen]
          have h3_ab : 3 ^ (a' + 1 + (b' + 1)) = 9 * 3 ^ (a' + b') := by
            rw [show a' + 1 + (b' + 1) = (a' + b') + 2 by omega, pow_add]; ring
          have h3_s : 3 ^ (a' + b' + 1) = 3 * 3 ^ (a' + b') := by rw [pow_succ']
          have h2_ab : 2 ^ (a' + 1 + 2 * (b' + 1)) = 8 * 2 ^ (a' + 2 * b') := by
            rw [show a' + 1 + 2 * (b' + 1) = (a' + 2 * b') + 3 by omega, pow_add]; ring
          have h8_s : 8 ^ (a' + 1) = 8 * 8 ^ a' := by rw [pow_succ']
          have h9_s : 9 ^ (a' + 1) = 9 * 9 ^ a' := by rw [pow_succ']
          have h3_fact : 3 ^ (a' + b') = 9 ^ a' * 3 ^ c := by
            have habc : a' + b' = 2 * a' + c := by omega
            rw [habc, pow_add, pow_mul]
            norm_num
          have h34 : 3 ^ c ≤ 4 ^ c := Nat.pow_le_pow_left (by decide) c
          rw [h3_ab, h3_s, h2_ab, h8_s, h9_s]
          constructor
          · linarith
          · have hres : 6 * 3 ^ (a' + b') ≤ 8 * 9 ^ a' * 4 ^ c := by
              rw [h3_fact]
              have hle1 : 6 * 9 ^ a' * 3 ^ c ≤ 6 * 9 ^ a' * 4 ^ c := Nat.mul_le_mul_left _ h34
              have hle2 : 6 * 9 ^ a' * 4 ^ c ≤ 8 * 9 ^ a' * 4 ^ c :=
                Nat.mul_le_mul_right _ (by omega)
              linarith
            linarith
      · set a := rest.count 1
        set b' := rest.count 2
        have ha_eq : (2 :: rest).count 1 = a := by
          simp [List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1), a]
        have hb_eq : (2 :: rest).count 2 = b' + 1 := by
          simp [b']
        have hrno : NoOneOne rest := noOneOne_tail hno
        obtain ⟨hrlen, _⟩ := isOneTwo_counts hrest
        rw [ha_eq, hb_eq]
        have hab' : a ≤ b' + 1 := by rw [ha_eq, hb_eq] at hab; exact hab
        rcases eq_or_lt_of_le hab' with heq | hlt
        · -- Subcase a = b' + 1 (c = 0): unique alternating tail!
          have halt := noOneOne_unique_alt_weight hrest hrno heq
          have hc0 : (b' + 1) - a = 0 := by omega
          simp only [hc0, pow_zero, mul_one]
          simp only [m48BlockWeight, hrlen]
          have hlen_eq : a + b' = 2 * b' + 1 := by omega
          have h3_ab : 3 ^ (a + (b' + 1)) = 9 ^ a := by
            have : a + (b' + 1) = 2 * a := by omega
            rw [this, pow_mul]; norm_num
          have h3_tail : 3 ^ (2 * b' + 1) * 3 = 9 ^ a := by
            rw [← pow_succ, show 2 * b' + 1 + 1 = 2 * a by omega, pow_mul]; norm_num
          have h2_ab : 2 ^ (a + 2 * (b' + 1)) = 8 ^ a := by
            have : a + 2 * (b' + 1) = 3 * a := by omega
            rw [this, pow_mul]; norm_num
          have h2_tail : 4 * 2 ^ (3 * b' + 1) = 8 ^ a := by
            have : 4 * 2 ^ (3 * b' + 1) = 2 ^ (3 * b' + 3) := by rw [pow_add]; ring
            rw [this, show 3 * b' + 3 = 3 * a by omega, pow_mul]; norm_num
          have h89 : 8 ^ a ≤ 9 ^ a := Nat.pow_le_pow_left (by decide) a
          rw [hlen_eq, h3_ab, h2_ab]
          constructor <;> nlinarith
        · -- Subcase a ≤ b' (c ≥ 1): direct IH on rest!
          have hab_le : a ≤ b' := by omega
          obtain ⟨hlo, hhi⟩ := ih rest.length (by simp at hn; omega) hrest hrno hab_le rfl
          set c' := b' - a
          have hc_eq : (b' + 1) - a = c' + 1 := by omega
          rw [hc_eq]
          simp only [m48BlockWeight, hrlen]
          have h3_s : 3 ^ (a + (b' + 1)) = 3 * 3 ^ (a + b') := by
            rw [show a + (b' + 1) = (a + b') + 1 by omega, pow_succ']
          have h2_s : 2 ^ (a + 2 * (b' + 1)) = 4 * 2 ^ (a + 2 * b') := by
            rw [show a + 2 * (b' + 1) = (a + 2 * b') + 2 by omega, pow_add]; ring
          have h3c : 3 ^ (c' + 1) = 3 * 3 ^ c' := by rw [pow_succ']
          have h4c : 4 ^ (c' + 1) = 4 * 4 ^ c' := by rw [pow_succ']
          have h3_fact : 3 ^ (a + b') = 9 ^ a * 3 ^ c' := by
            have : a + b' = 2 * a + c' := by omega
            rw [this, pow_add, pow_mul]; norm_num
          have h89 : 8 ^ a ≤ 9 ^ a := Nat.pow_le_pow_left (by decide) a
          rw [h3_s, h2_s, h3c, h4c]
          constructor
          · have hge : 6 * 8 ^ a * 3 ^ c' ≤ 6 * 3 ^ (a + b') := by
              rw [h3_fact]
              have hle' : 6 * 8 ^ a * 3 ^ c' ≤ 6 * 9 ^ a * 3 ^ c' :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h89)
              linarith
            linarith
          · linarith

/-- Explicit extremal minimum `no-(1, 1)` word `(1, 2)^a ++ 2^c`. -/
def minNoOneOneWord : ℕ → ℕ → List ℕ
  | 0, c => List.replicate c 2
  | a + 1, c => 1 :: 2 :: minNoOneOneWord a c

/-- Explicit extremal maximum `no-(1, 1)` word `2^c ++ (2, 1)^a`. -/
def maxNoOneOneWord : ℕ → ℕ → List ℕ
  | a, 0 =>
    match a with
    | 0 => []
    | a' + 1 => 2 :: 1 :: maxNoOneOneWord a' 0
  | a, c + 1 => 2 :: maxNoOneOneWord a c

theorem minNoOneOneWord_exact (a c : ℕ) :
    IsOneTwo (minNoOneOneWord a c) ∧ NoOneOne (minNoOneOneWord a c) ∧
    (minNoOneOneWord a c).count 1 = a ∧ (minNoOneOneWord a c).count 2 = a + c ∧
    m48BlockWeight (minNoOneOneWord a c) + 6 * 8 ^ a * 3 ^ c =
      5 * 3 ^ (2 * a + c) + 2 ^ (3 * a + 2 * c) := by
  induction a with
  | zero =>
    induction c with
    | zero => simp [minNoOneOneWord, IsOneTwo, NoOneOne, m48BlockWeight]
    | succ c ihc =>
      obtain ⟨h12, hno, h1, h2, hW⟩ := ihc
      simp only [minNoOneOneWord, List.replicate_succ] at h12 hno h1 h2 hW ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro v hv; rcases List.mem_cons.mp hv with rfl | hv; exact Or.inr rfl; exact h12 v hv
      · cases c with
        | zero => trivial
        | succ c' => exact ⟨by decide, hno⟩
      · simp [List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1), h1]
      · simp [h2]
      · simp only [m48BlockWeight, List.length_replicate, pow_zero, mul_one, mul_zero,
          Nat.zero_add] at hW ⊢
        rw [show 3 ^ (c + 1) = 3 * 3 ^ c by rw [pow_succ'],
            show 2 ^ (2 * (c + 1)) = 4 * 2 ^ (2 * c) by rw [show 2 * (c + 1) = 2 * c + 2 by omega, pow_add]; ring]
        linarith
  | succ a iha =>
    obtain ⟨h12, hno, h1, h2, hW⟩ := iha
    have hlen : (minNoOneOneWord a c).length = 2 * a + c := by
      have := (isOneTwo_counts h12).1; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl rfl
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inr rfl
        · exact h12 v hv
    · refine ⟨by decide, ?_⟩
      cases h : minNoOneOneWord a c with
      | nil => trivial
      | cons w ws => exact ⟨fun ⟨h1, _⟩ => by omega, h ▸ hno⟩
    · simp [minNoOneOneWord, List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1), h1]
    · simp [minNoOneOneWord, List.count_cons_of_ne (by decide : (1 : ℕ) ≠ 2), h2]; omega
    · simp only [minNoOneOneWord, m48BlockWeight, List.length_cons, hlen]
      have hp3 : 3 ^ (2 * (a + 1) + c) = 9 * 3 ^ (2 * a + c) := by
        rw [show 2 * (a + 1) + c = (2 * a + c) + 2 by omega, pow_add]; ring
      have hp3' : 3 ^ (2 * a + c + 1) = 3 * 3 ^ (2 * a + c) := by rw [pow_succ']
      have hp2 : 2 ^ (3 * (a + 1) + 2 * c) = 8 * 2 ^ (3 * a + 2 * c) := by
        rw [show 3 * (a + 1) + 2 * c = (3 * a + 2 * c) + 3 by omega, pow_add]; ring
      have hp8 : 8 ^ (a + 1) = 8 * 8 ^ a := by rw [pow_succ']
      rw [hp3, hp3', hp2, hp8]
      linarith

theorem maxNoOneOneWord_exact (a c : ℕ) :
    IsOneTwo (maxNoOneOneWord a c) ∧ NoOneOne (maxNoOneOneWord a c) ∧
    (maxNoOneOneWord a c).count 1 = a ∧ (maxNoOneOneWord a c).count 2 = a + c ∧
    m48BlockWeight (maxNoOneOneWord a c) + 3 ^ (2 * a + c) + 7 * 2 ^ (3 * a + 2 * c) =
      8 * 9 ^ a * 4 ^ c := by
  induction c with
  | zero =>
    induction a with
    | zero => simp [maxNoOneOneWord, IsOneTwo, NoOneOne, m48BlockWeight]
    | succ a iha =>
      obtain ⟨h12, hno, h1, h2, hW⟩ := iha
      have hlen : (maxNoOneOneWord a 0).length = 2 * a := by
        have := (isOneTwo_counts h12).1; omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro v hv
        simp only [maxNoOneOneWord] at hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inr rfl
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact Or.inl rfl
          · exact h12 v hv
      · simp only [maxNoOneOneWord]
        refine ⟨by decide, ?_⟩
        cases a with
        | zero => simp [maxNoOneOneWord, NoOneOne]
        | succ a' =>
          simp only [maxNoOneOneWord, NoOneOne] at hno ⊢
          exact ⟨by decide, hno⟩
      · simp [maxNoOneOneWord, List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1), h1]
      · simp [maxNoOneOneWord, List.count_cons_of_ne (by decide : (1 : ℕ) ≠ 2), h2]
      · simp only [maxNoOneOneWord, m48BlockWeight, List.length_cons, hlen, mul_zero, add_zero,
          pow_zero, mul_one] at hW ⊢
        have hp3 : 3 ^ (2 * (a + 1)) = 9 * 3 ^ (2 * a) := by
          rw [show 2 * (a + 1) = 2 * a + 2 by omega, pow_add]; ring
        have hp3' : 3 ^ (2 * a + 1) = 3 * 3 ^ (2 * a) := by rw [pow_succ']
        have hp2 : 2 ^ (3 * (a + 1)) = 8 * 2 ^ (3 * a) := by
          rw [show 3 * (a + 1) = 3 * a + 3 by omega, pow_add]; ring
        have hp9 : 9 ^ (a + 1) = 9 * 9 ^ a := by rw [pow_succ']
        have h39 : 3 ^ (2 * a) = 9 ^ a := by rw [pow_mul]; norm_num
        rw [hp3, hp3', hp2, hp9]
        linarith
  | succ c ihc =>
    obtain ⟨h12, hno, h1, h2, hW⟩ := ihc
    have hlen : (maxNoOneOneWord a c).length = 2 * a + c := by
      have := (isOneTwo_counts h12).1; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      simp only [maxNoOneOneWord] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inr rfl
      · exact h12 v hv
    · simp only [maxNoOneOneWord]
      cases h : maxNoOneOneWord a c with
      | nil => trivial
      | cons w ws => exact ⟨fun ⟨h1, _⟩ => by omega, h ▸ hno⟩
    · simp [maxNoOneOneWord, List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1), h1]
    · simp [maxNoOneOneWord, h2]; omega
    · simp only [maxNoOneOneWord, m48BlockWeight, hlen]
      have hp3 : 3 ^ (2 * a + (c + 1)) = 3 * 3 ^ (2 * a + c) := by
        rw [show 2 * a + (c + 1) = (2 * a + c) + 1 by omega, pow_succ']
      have hp2 : 2 ^ (3 * a + 2 * (c + 1)) = 4 * 2 ^ (3 * a + 2 * c) := by
        rw [show 3 * a + 2 * (c + 1) = (3 * a + 2 * c) + 2 by omega, pow_add]; ring
      have hp4 : 4 ^ (c + 1) = 4 * 4 ^ c := by rw [pow_succ']
      rw [hp3, hp2, hp4]
      linarith

/-- **Exact Closed-Form `no-(1, 1)` Weight Spread**:
for ANY two `no-(1, 1)` `{1, 2}`-words `vs₁, vs₂` with `a` ones and `b` twos (`a ≤ b, c = b - a`):
`W(vs₁) ≤ W(vs₂) + 2 · (9^a - 8^a) · (4^{c + 1} - 3^{c + 1})`. -/
theorem noOneOne_blockWeight_spread {vs₁ vs₂ : List ℕ} {a b : ℕ}
    (h12_1 : IsOneTwo vs₁) (hno_1 : NoOneOne vs₁) (ha1 : vs₁.count 1 = a) (hb1 : vs₁.count 2 = b)
    (h12_2 : IsOneTwo vs₂) (hno_2 : NoOneOne vs₂) (ha2 : vs₂.count 1 = a) (hb2 : vs₂.count 2 = b)
    (hab : a ≤ b) :
    m48BlockWeight vs₁ ≤
      m48BlockWeight vs₂ + 2 * (9 ^ a - 8 ^ a) * (4 ^ (b - a + 1) - 3 ^ (b - a + 1)) := by
  have hs1 := (noOneOne_blockWeight_exact_sandwich h12_1 hno_1 (by omega)).2
  have hs2 := (noOneOne_blockWeight_exact_sandwich h12_2 hno_2 (by omega)).1
  rw [ha1, hb1] at hs1
  rw [ha2, hb2] at hs2
  set c := b - a
  have h3f : 3 ^ (a + b) = 9 ^ a * 3 ^ c := by
    have : a + b = 2 * a + c := by omega
    rw [this, pow_add, pow_mul]; norm_num
  have h2f : 2 ^ (a + 2 * b) = 8 ^ a * 4 ^ c := by
    have : a + 2 * b = 3 * a + 2 * c := by omega
    rw [this, pow_add, pow_mul, pow_mul]; norm_num
  have h89 : 8 ^ a ≤ 9 ^ a := Nat.pow_le_pow_left (by decide) a
  have h34 : 3 ^ (c + 1) ≤ 4 ^ (c + 1) := Nat.pow_le_pow_left (by decide) (c + 1)
  rw [h3f, h2f] at hs1 hs2
  zify [h89, h34]
  have h4s : (4 : ℤ) ^ (c + 1) = 4 * 4 ^ c := by rw [pow_succ']
  have h3s : (3 : ℤ) ^ (c + 1) = 3 * 3 ^ c := by rw [pow_succ']
  rw [h4s, h3s]
  have hz1 : (m48BlockWeight vs₁ : ℤ) + (9 ^ a : ℤ) * (3 ^ c : ℤ) +
      7 * ((8 ^ a : ℤ) * (4 ^ c : ℤ)) ≤ 8 * (9 ^ a : ℤ) * (4 ^ c : ℤ) := by exact_mod_cast hs1
  have hz2 : 5 * ((9 ^ a : ℤ) * (3 ^ c : ℤ)) + (8 ^ a : ℤ) * (4 ^ c : ℤ) ≤
      (m48BlockWeight vs₂ : ℤ) + 6 * (8 ^ a : ℤ) * (3 ^ c : ℤ) := by exact_mod_cast hs2
  linarith

/-- **1-Line Peeled Boundary-Locked Spread Inequality**:
if `vs₁ = p₁ ++ [2]` (ends in `2`) and `vs₂ = p₂ ++ [1]` (ends in `1`) are both `no-(1, 1)`
`{1, 2}`-words of type `(a, b)` with `1 ≤ a` and `a + 1 ≤ b` (`c = b - a ≥ 1`), then
`4 · W(vs₁) + 28 · 8^a · 4^c + 24 · 9^a · 3^c ≤ 4 · W(vs₂) + 24 · 9^a · 4^c + 27 · 8^a · 3^c`. -/
theorem noOneOne_boundary_locked_spread_four {p₁ p₂ : List ℕ} {a b : ℕ}
    (h12_1 : IsOneTwo (p₁ ++ [2])) (hno_1 : NoOneOne (p₁ ++ [2]))
    (ha1 : (p₁ ++ [2]).count 1 = a) (hb1 : (p₁ ++ [2]).count 2 = b)
    (h12_2 : IsOneTwo (p₂ ++ [1])) (hno_2 : NoOneOne (p₂ ++ [1]))
    (ha2 : (p₂ ++ [1]).count 1 = a) (hb2 : (p₂ ++ [1]).count 2 = b)
    (ha_pos : 1 ≤ a) (hc_pos : a + 1 ≤ b) :
    let c := b - a
    4 * m48BlockWeight (p₁ ++ [2]) + 28 * 8 ^ a * 4 ^ c + 24 * 9 ^ a * 3 ^ c ≤
      4 * m48BlockWeight (p₂ ++ [1]) + 24 * 9 ^ a * 4 ^ c + 27 * 8 ^ a * 3 ^ c := by
  dsimp only
  set c := b - a
  have hp1_12 : IsOneTwo p₁ := fun v hv => h12_1 v (List.mem_append_left [2] hv)
  have hp2_12 : IsOneTwo p₂ := fun v hv => h12_2 v (List.mem_append_left [1] hv)
  have hp1_no : NoOneOne p₁ := noOneOne_of_append_left hno_1
  have hp2_no : NoOneOne p₂ := noOneOne_of_append_left hno_2
  have hp1_a : p₁.count 1 = a := by
    rw [List.count_append] at ha1
    simpa [List.count_singleton] using ha1
  have hp1_b : p₁.count 2 = b - 1 := by
    rw [List.count_append] at hb1
    simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte] at hb1
    omega
  have hp2_a : p₂.count 1 = a - 1 := by
    rw [List.count_append] at ha2
    simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte] at ha2
    omega
  have hp2_b : p₂.count 2 = b := by
    rw [List.count_append] at hb2
    simpa [List.count_singleton] using hb2
  have hhi1 := (noOneOne_blockWeight_exact_sandwich hp1_12 hp1_no (by omega)).2
  have hlo2 := (noOneOne_blockWeight_exact_sandwich hp2_12 hp2_no (by omega)).1
  rw [hp1_a, hp1_b] at hhi1
  rw [hp2_a, hp2_b] at hlo2
  have hsum1 : p₁.sum = a + 2 * (b - 1) := by
    have := (isOneTwo_counts hp1_12).2; omega
  have hsum2 : p₂.sum = (a - 1) + 2 * b := by
    have := (isOneTwo_counts hp2_12).2; omega
  rw [m48BlockWeight_concat, m48BlockWeight_concat, hsum1, hsum2]
  have h4c : 4 ^ c = 4 * 4 ^ (b - 1 - a) := by
    rw [show c = (b - 1 - a) + 1 by omega, pow_succ']
  have h3c : 3 ^ (b - (a - 1)) = 3 * 3 ^ c := by
    rw [show b - (a - 1) = c + 1 by omega, pow_succ']
  have h8a : 8 ^ a = 8 * 8 ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega]
    rw [pow_succ']
  have h3_1 : 3 * 3 ^ (a + (b - 1)) = 9 ^ a * 3 ^ c := by
    rw [← pow_succ', show a + (b - 1) + 1 = 2 * a + c by omega, pow_add, pow_mul]; norm_num
  have h3_2 : 3 * 3 ^ (a - 1 + b) = 9 ^ a * 3 ^ c := by
    rw [← pow_succ', show a - 1 + b + 1 = 2 * a + c by omega, pow_add, pow_mul]; norm_num
  have h2_1 : 4 * 2 ^ (a + 2 * (b - 1)) = 8 ^ a * 4 ^ c := by
    have : 4 * 2 ^ (a + 2 * (b - 1)) = 2 ^ (a + 2 * (b - 1) + 2) := by rw [pow_add]; ring
    rw [this, show a + 2 * (b - 1) + 2 = 3 * a + 2 * c by omega, pow_add, pow_mul, pow_mul]
    norm_num
  have h2_2 : 2 * 2 ^ (a - 1 + 2 * b) = 8 ^ a * 4 ^ c := by
    rw [← pow_succ', show a - 1 + 2 * b + 1 = 3 * a + 2 * c by omega, pow_add, pow_mul, pow_mul]
    norm_num
  have hhi12 : 12 * (m48BlockWeight p₁ + 3 ^ (a + (b - 1)) + 7 * 2 ^ (a + 2 * (b - 1))) ≤
      12 * (8 * 9 ^ a * 4 ^ (b - 1 - a)) := Nat.mul_le_mul_left 12 hhi1
  have hlo12 : 12 * (5 * 3 ^ (a - 1 + b) + 2 ^ (a - 1 + 2 * b)) ≤
      12 * (m48BlockWeight p₂ + 6 * 8 ^ (a - 1) * 3 ^ (b - (a - 1))) := Nat.mul_le_mul_left 12 hlo2
  have h4c' : 12 * (8 * 9 ^ a * 4 ^ (b - 1 - a)) = 24 * 9 ^ a * 4 ^ c := by rw [h4c]; ring
  have h3_1' : 12 * 3 ^ (a + (b - 1)) = 4 * (9 ^ a * 3 ^ c) := by rw [← h3_1]; ring
  have h2_1' : 12 * (7 * 2 ^ (a + 2 * (b - 1))) = 21 * (8 ^ a * 4 ^ c) := by rw [← h2_1]; ring
  have h3c8 : 12 * (6 * 8 ^ (a - 1) * 3 ^ (b - (a - 1))) = 27 * 8 ^ a * 3 ^ c := by
    rw [h3c, h8a]; ring
  have h3_2' : 12 * (5 * 3 ^ (a - 1 + b)) = 20 * (9 ^ a * 3 ^ c) := by rw [← h3_2]; ring
  have h2_2' : 12 * 2 ^ (a - 1 + 2 * b) = 6 * (8 ^ a * 4 ^ c) := by rw [← h2_2]; ring
  have h2_2_4 : 4 * 2 ^ (a - 1 + 2 * b) = 2 * (8 ^ a * 4 ^ c) := by rw [← h2_2]; ring
  have hhi_scaled : 4 * (3 * m48BlockWeight p₁ + 2 ^ (a + 2 * (b - 1))) +
      4 * (9 ^ a * 3 ^ c) + 20 * (8 ^ a * 4 ^ c) ≤ 24 * 9 ^ a * 4 ^ c := by
    linarith [hhi12, h4c', h3_1', h2_1', h2_1]
  have hlo_scaled : 20 * (9 ^ a * 3 ^ c) + 8 * (8 ^ a * 4 ^ c) ≤
      4 * (3 * m48BlockWeight p₂ + 2 ^ (a - 1 + 2 * b)) + 27 * 8 ^ a * 3 ^ c := by
    linarith [hlo12, h3c8, h3_2', h2_2', h2_2_4]
  linarith

end NoOneOneExactWeightSandwich

/-!
## §2B. Universal Entry+Exit ALL-`d` Spread Floor & Self-Contained Zero-Sieve `5 * S < 8 * K`
-/

section UniversalEntryExitAndZeroSieve

/-- **Universal Entry+Exit ALL-`d` Spread Floor (`∀ d ≥ 2, m ≥ 1, r ≥ 1`, ARBITRARY `v_j ≥ 1`!)**:
on ANY odd cycle of length `d * m` partitioned into `d ≥ 2` equal-slope `(m, r)` blocks that is
NOT already `m`-periodic (`∃ j < d, syracuseIter (j * m) n₀ ≠ n₀`), taking an exit block `a`
leaving `y_min` and an entry block `b` entering `y_min` cancels `(2^r - 3^m) * y_min` identically
and forces **`2 · (2^r + 3^m) + W_b ≤ W_a`**! -/
theorem all_d_balanced_block_entry_exit_spread_floor {d m r n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hd : 2 ≤ d)
    (hcyc : syracuseIter (d * m) n₀ = n₀)
    (hbal : ∀ j < d, (m48OrbitVals n₀ (j * m) m).sum = r)
    (hnp : ∃ j < d, syracuseIter (j * m) n₀ ≠ n₀) :
    ∃ a < d, ∃ b < d,
      2 * (2 ^ r + 3 ^ m) + m48BlockWeight (m48OrbitVals n₀ (b * m) m) ≤
        m48BlockWeight (m48OrbitVals n₀ (a * m) m) := by
  let y : ℕ → ℕ := fun j => syracuseIter (j * m) n₀
  have hd_pos : 0 < d := by omega
  have hy_per : ∀ j, y (j + d) = y j := by
    intro j
    show syracuseIter ((j + d) * m) n₀ = syracuseIter (j * m) n₀
    rw [Nat.add_mul, m48_iter_periodic hcyc]
  have hy_odd : ∀ j, y j % 2 = 1 := fun j => syracuseIter_mod_two hodd (j * m)
  obtain ⟨jmin, hjmin_mem, hjmin_le⟩ :=
    Finset.exists_min_image (Finset.range d) y ⟨0, Finset.mem_range.mpr hd_pos⟩
  have hjmin : jmin < d := Finset.mem_range.mp hjmin_mem
  set ymin := y jmin
  have hy_ge : ∀ j, ymin ≤ y j := by
    intro j
    have hmod : y (j % d) = y j := by
      have hdiv : j % d + (j / d) * d = j := by have := Nat.mod_add_div j d; linarith
      have hmul : ∀ q, y (j % d + q * d) = y (j % d) := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hy_per, ih]
      conv_rhs => rw [← hdiv]
      exact (hmul (j / d)).symm
    rw [← hmod]
    exact hjmin_le (j % d) (Finset.mem_range.mpr (Nat.mod_lt j hd_pos))
  have hT : ∃ i < d, y i = ymin := ⟨jmin, hjmin, rfl⟩
  have hF : ∃ j < d, ¬ (y j = ymin) := by
    rcases hnp with ⟨j, hj, hne⟩
    by_cases h0 : y 0 = ymin
    · refine ⟨j, hj, fun h => hne ?_⟩
      have h0' : n₀ = ymin := by simpa [y] using h0
      exact h.trans h0'.symm
    · exact ⟨0, hd_pos, h0⟩
  obtain ⟨⟨a, ha, ha_eq, ha_ne⟩, ⟨b, hb, hb_ne, hb_eq⟩⟩ :=
    m48_periodic_transitions (fun j => y j = ymin) hd_pos (fun t => by rw [hy_per]) hT hF
  have ha_ge : ymin + 2 ≤ y (a + 1) := by
    have h1 := hy_ge (a + 1)
    have h2 := hy_odd (a + 1)
    have h3 := hy_odd jmin
    omega
  have hb_ge : ymin + 2 ≤ y b := by
    have h1 := hy_ge b
    have h2 := hy_odd b
    have h3 := hy_odd jmin
    omega
  have haff_a := m48_orbit_block_affine n₀ (a * m) m
  rw [hbal a ha, show a * m + m = (a + 1) * m by ring] at haff_a
  have haff_b := m48_orbit_block_affine n₀ (b * m) m
  rw [hbal b hb, show b * m + m = (b + 1) * m by ring] at haff_b
  have hWa : 2 ^ r * (ymin + 2) ≤ 3 ^ m * ymin + m48BlockWeight (m48OrbitVals n₀ (a * m) m) := by
    have : 2 ^ r * (ymin + 2) ≤ 2 ^ r * y (a + 1) := Nat.mul_le_mul_left _ ha_ge
    change 2 ^ r * y (a + 1) = 3 ^ m * y a + m48BlockWeight (m48OrbitVals n₀ (a * m) m) at haff_a
    rw [ha_eq] at haff_a
    omega
  have hWb : 3 ^ m * (ymin + 2) + m48BlockWeight (m48OrbitVals n₀ (b * m) m) ≤ 2 ^ r * ymin := by
    have : 3 ^ m * (ymin + 2) ≤ 3 ^ m * y b := Nat.mul_le_mul_left _ hb_ge
    change 2 ^ r * y (b + 1) = 3 ^ m * y b + m48BlockWeight (m48OrbitVals n₀ (b * m) m) at haff_b
    rw [hb_eq] at haff_b
    omega
  exact ⟨a, ha, b, hb, by nlinarith⟩

/-- Exact balanced-half (`d = 2`) conservation equation:
`(2^r + 3^m) * x_m + W_1 = (2^r + 3^m) * x_0 + W_0`. -/
theorem balanced_half_weight_diff_eq {m r n₀ : ℕ}
    (hcyc : syracuseIter (2 * m) n₀ = n₀)
    (hbal0 : (m48OrbitVals n₀ 0 m).sum = r)
    (hbal1 : (m48OrbitVals n₀ m m).sum = r) :
    (2 ^ r + 3 ^ m) * syracuseIter m n₀ + m48BlockWeight (m48OrbitVals n₀ m m) =
      (2 ^ r + 3 ^ m) * n₀ + m48BlockWeight (m48OrbitVals n₀ 0 m) := by
  have h0 := m48_orbit_block_affine n₀ 0 m
  rw [hbal0, zero_add, syracuseIter_zero] at h0
  have h1 := m48_orbit_block_affine n₀ m m
  rw [hbal1, show m + m = 2 * m by ring, hcyc] at h1
  linarith

/-!
### Self-Contained Zero-Sieve `5 * S < 8 * K` (From Odd `{3..31}` Alone!)
-/

/-- Fast certificate checking an explicit Syracuse drop trace `(v, y)` with `2^v * y = 3 * x + 1`
and `y` odd, avoiding any kernel recursion on `twoValAux`. -/
def checkSyrTrace : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | x, [], target => x == target
  | x, (v, y) :: rest, target =>
      (2 ^ v * y == 3 * x + 1) && (y % 2 == 1) && checkSyrTrace y rest target

theorem syracuseStep_eq_of_mul {x v y : ℕ} (hmul : 2 ^ v * y = 3 * x + 1) (hy : y % 2 = 1) :
    syracuseStep x = y := by
  have hs := syracuseVal_mul_syracuseStep x
  have hso := syracuseStep_mod_two x
  have heq : 2 ^ v * y = 2 ^ syracuseVal x * syracuseStep x := by omega
  rcases lt_trichotomy v (syracuseVal x) with hlt | hveq | hgt
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    rw [hk, Nat.succ_add, pow_succ', pow_add] at heq
    have heq' : 2 ^ v * y = 2 ^ v * (2 * 2 ^ k * syracuseStep x) := by linarith
    have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) heq'
    rw [mul_assoc] at hcancel
    omega
  · rw [hveq] at heq
    exact (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) heq).symm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
    rw [hk, Nat.succ_add, pow_succ', pow_add] at heq
    have heq' : 2 ^ syracuseVal x * (2 * 2 ^ k * y) = 2 ^ syracuseVal x * syracuseStep x := by
      linarith
    have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (syracuseVal x)) heq'
    rw [mul_assoc] at hcancel
    omega

theorem checkSyrTrace_sound (x : ℕ) (tr : List (ℕ × ℕ)) (target : ℕ)
    (h : checkSyrTrace x tr target = true) :
    syracuseIter tr.length x = target := by
  induction tr generalizing x with
  | nil =>
    simp only [checkSyrTrace, beq_iff_eq] at h
    simpa using h
  | cons p rest ih =>
    rcases p with ⟨v, y⟩
    simp only [checkSyrTrace, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hmul, hy⟩, hrest⟩
    have hstep : syracuseStep x = y := syracuseStep_eq_of_mul hmul hy
    simp only [List.length_cons, syracuseIter_succ, hstep]
    exact ih y hrest

private def trace31to23 : List (ℕ × ℕ) :=
  [(1, 47), (1, 71), (1, 107), (1, 161), (2, 121), (2, 91), (1, 137), (2, 103),
   (1, 155), (1, 233), (2, 175), (1, 263), (1, 395), (1, 593), (2, 445), (3, 167),
   (1, 251), (1, 377), (2, 283), (1, 425), (2, 319), (1, 479), (1, 719), (1, 1079),
   (1, 1619), (1, 2429), (3, 911), (1, 1367), (1, 2051), (1, 3077), (4, 577),
   (2, 433), (2, 325), (4, 61), (3, 23)]

theorem syracuseReachesOne_of_odd_le_31 {n : ℕ} (hodd : n % 2 = 1) (hle : n ≤ 31) :
    SyracuseReachesOne n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; exact syracuseReachesOne_one
    · by_cases h4 : n % 4 = 1
      · have hv2 : 2 ≤ syracuseVal n := by
          have := (m48_val_ge_two_iff hodd 0).mpr (by simpa using h4)
          simpa using this
        have hmul := syracuseVal_mul_syracuseStep n
        have hpow : 4 ≤ 2 ^ syracuseVal n := Nat.pow_le_pow_right (by decide : 0 < 2) hv2
        have hlt : syracuseStep n < n := by
          have : 4 * syracuseStep n ≤ 3 * n + 1 := by nlinarith
          omega
        exact syracuseReachesOne_of_syracuseIter (k := 1)
          (ih (syracuseStep n) hlt (syracuseStep_mod_two n) (by omega))
      · have hcases : n = 3 ∨ n = 7 ∨ n = 11 ∨ n = 15 ∨ n = 19 ∨ n = 23 ∨ n = 27 ∨ n = 31 := by
          omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, checkSyrTrace_sound 3 [(1, 5), (4, 1)] 1 (by decide)⟩
        · have h := checkSyrTrace_sound 7 [(1, 11), (1, 17), (2, 13), (3, 5)] 5 (by decide)
          exact syracuseReachesOne_of_syracuseIter (k := 4)
            (h.symm ▸ ih 5 (by decide) (by decide) (by decide))
        · have h := checkSyrTrace_sound 11 [(1, 17), (2, 13), (3, 5)] 5 (by decide)
          exact syracuseReachesOne_of_syracuseIter (k := 3)
            (h.symm ▸ ih 5 (by decide) (by decide) (by decide))
        · have h := checkSyrTrace_sound 15 [(1, 23), (1, 35), (1, 53), (5, 5)] 5 (by decide)
          exact syracuseReachesOne_of_syracuseIter (k := 4)
            (h.symm ▸ ih 5 (by decide) (by decide) (by decide))
        · have h := checkSyrTrace_sound 19 [(1, 29), (3, 11)] 11 (by decide)
          exact syracuseReachesOne_of_syracuseIter (k := 2)
            (h.symm ▸ ih 11 (by decide) (by decide) (by decide))
        · have h := checkSyrTrace_sound 23 [(1, 35), (1, 53), (5, 5)] 5 (by decide)
          exact syracuseReachesOne_of_syracuseIter (k := 3)
            (h.symm ▸ ih 5 (by decide) (by decide) (by decide))
        · have h := checkSyrTrace_sound 27 ((1, 41) :: (2, 31) :: trace31to23) 23 (by decide)
          exact syracuseReachesOne_of_syracuseIter (k := 37)
            (h.symm ▸ ih 23 (by decide) (by decide) (by decide))
        · have h := checkSyrTrace_sound 31 trace31to23 23 (by decide)
          exact syracuseReachesOne_of_syracuseIter (k := 35)
            (h.symm ▸ ih 23 (by decide) (by decide) (by decide))

theorem m48_cycle_ge_33 {K n₀ : ℕ} (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    33 ≤ syracuseIter j n₀ := by
  have hjo : syracuseIter j n₀ % 2 = 1 := syracuseIter_mod_two hodd j
  by_contra hlt
  have hle : syracuseIter j n₀ ≤ 31 := by omega
  obtain ⟨t, ht⟩ := syracuseReachesOne_of_odd_le_31 hjo hle
  rw [← syracuseIter_add] at ht
  have hgt1 := m48_cycle_gt_one hodd hgt hK hcyc (t + j)
  omega

/-- **Self-Contained Zero-Sieve Slope Cap `5 * S < 8 * K` (`∀ K ≥ 1`, ONLY `{3..31}` checked!)**:
every nontrivial odd `3x + 1` cycle satisfies `5 * syracuseExpSum K n₀ < 8 * K` (since every odd
orbit element is `≥ 33` and `100^5 = 10,000,000,000 < 10,018,660,608 = 33^5 * 2^8`). -/
theorem cycle_five_S_lt_eight_K_zero_sieve {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀) :
    5 * syracuseExpSum K n₀ < 8 * K := by
  set S := syracuseExpSum K n₀
  have hprod_pow : ∀ k, 2 ^ (∑ j ∈ Finset.range k, syracuseVal (syracuseIter j n₀)) =
      ∏ j ∈ Finset.range k, 2 ^ syracuseVal (syracuseIter j n₀) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Finset.prod_range_succ, pow_add, ih]
  have hprod_eq : 2 ^ S * (∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀) =
      ∏ j ∈ Finset.range K, (3 * syracuseIter j n₀ + 1) := by
    have hsum : S = ∑ j ∈ Finset.range K, syracuseVal (syracuseIter j n₀) :=
      syracuseExpSum_eq_sum K n₀
    rw [hsum, hprod_pow K, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [syracuseIter_succ', syracuseVal_mul_syracuseStep]
  have hprod_shift : ∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀ =
      ∏ j ∈ Finset.range K, syracuseIter j n₀ := by
    have h1 : (∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀) * syracuseIter 0 n₀ =
        (∏ j ∈ Finset.range K, syracuseIter j n₀) * syracuseIter K n₀ := by
      have hsucc := Finset.prod_range_succ (fun j => syracuseIter j n₀) K
      have hsucc' := Finset.prod_range_succ' (fun j => syracuseIter j n₀) K
      linarith
    rw [syracuseIter_zero, hcyc] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  rw [hprod_shift] at hprod_eq
  set P := ∏ j ∈ Finset.range K, syracuseIter j n₀
  have hP_pos : 0 < P := by
    have : ∀ k, 0 < ∏ j ∈ Finset.range k, syracuseIter j n₀ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ]
        have h33 := m48_cycle_ge_33 hodd hgt hK hcyc k
        exact Nat.mul_pos ih (by omega)
    exact this K
  have hprod_const : ∀ (c k : ℕ), ∏ _j ∈ Finset.range k, c = c ^ k := by
    intro c k; simp
  have h33_le : 33 ^ K * (2 ^ S * P) ≤ 100 ^ K * P := by
    rw [hprod_eq, ← hprod_const 33 K, ← hprod_const 100 K,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro j _
    have h33 := m48_cycle_ge_33 hodd hgt hK hcyc j
    omega
  have h33_2 : 33 ^ K * 2 ^ S ≤ 100 ^ K := by
    have : (33 ^ K * 2 ^ S) * P ≤ 100 ^ K * P := by linarith
    exact Nat.le_of_mul_le_mul_right this hP_pos
  have hpow5 : (33 ^ K * 2 ^ S) ^ 5 ≤ (100 ^ K) ^ 5 := Nat.pow_le_pow_left h33_2 5
  have hcmp : (100 ^ 5 : ℕ) < 33 ^ 5 * 2 ^ 8 := by decide
  have hpow_lt : (100 ^ 5) ^ K < (33 ^ 5 * 2 ^ 8) ^ K := Nat.pow_lt_pow_left hcmp (by omega)
  have h1 : (33 ^ K * 2 ^ S) ^ 5 = (33 ^ 5) ^ K * 2 ^ (5 * S) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm K 5, mul_comm S 5]
  have h2 : (100 ^ K) ^ 5 = (100 ^ 5) ^ K := by rw [← pow_mul, ← pow_mul, mul_comm K 5]
  have h3 : (33 ^ 5 * 2 ^ 8) ^ K = (33 ^ 5) ^ K * 2 ^ (8 * K) := by
    rw [mul_pow, ← pow_mul]
    rw [← pow_mul]
  rw [h1, h2] at hpow5
  rw [h3] at hpow_lt
  have hlt : (33 ^ 5) ^ K * 2 ^ (5 * S) < (33 ^ 5) ^ K * 2 ^ (8 * K) := lt_of_le_of_lt hpow5 hpow_lt
  have h2lt : 2 ^ (5 * S) < 2 ^ (8 * K) := Nat.lt_of_mul_lt_mul_left hlt
  by_contra hge
  have hle' : 8 * K ≤ 5 * S := by omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hle'
  omega

theorem m48_syracuseExpSum_add (a b n : ℕ) :
    syracuseExpSum (a + b) n = syracuseExpSum a n + syracuseExpSum b (syracuseIter a n) := by
  induction b with
  | zero => simp [syracuseExpSum]
  | succ b ih =>
    rw [Nat.add_succ, syracuseExpSum, syracuseExpSum, ih, ← syracuseIter_add, Nat.add_comm b a]
    ring

theorem balanced_block_slope_and_pow_bounds {d m r n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hcyc : syracuseIter (d * m) n₀ = n₀)
    (hbal : ∀ j < d, (m48OrbitVals n₀ (j * m) m).sum = r) :
    3 ^ m < 2 ^ r ∧ 5 * r < 8 * m := by
  have hS : syracuseExpSum (d * m) n₀ = d * r := by
    have hsplit : ∀ k ≤ d, syracuseExpSum (k * m) n₀ = k * r := by
      intro k hk
      induction k with
      | zero => simp [syracuseExpSum]
      | succ k ih =>
        rw [Nat.succ_mul, m48_syracuseExpSum_add, ih (by omega), ← m48OrbitVals_sum_eq,
          hbal k (by omega)]
        ring
    exact hsplit d le_rfl
  have hpow_d := syracuse_cycle_pow_lt (by nlinarith : 0 < d * m) hcyc
  rw [hS] at hpow_d
  have hpow : 3 ^ m < 2 ^ r := by
    by_contra hle
    have h2le : 2 ^ r ≤ 3 ^ m := by omega
    have h2d : (2 ^ r) ^ d ≤ (3 ^ m) ^ d := Nat.pow_le_pow_left h2le d
    rw [← pow_mul, ← pow_mul, mul_comm r d, mul_comm m d] at h2d
    omega
  have h58_d := cycle_five_S_lt_eight_K_zero_sieve hodd hgt (by nlinarith) hcyc
  rw [hS] at h58_d
  have h58 : 5 * r < 8 * m := by nlinarith
  exact ⟨hpow, h58⟩

end UniversalEntryExitAndZeroSieve

/-!
## §2C. ALL-`d` (`∀ d ≥ 2`) & Balanced-Half (`d = 2`) `no-(1, 1)` Annihilation Theorems
-/

section NoOneOneBalancedAnnihilations

/-- **ALL-`d` (`∀ d ≥ 2`) `no-(1, 1)` Hyperbolic Law (ZERO assumptions on `d` or `r`!)**:
any non-`m`-periodic balanced `d`-block `no-(1, 1)` `{1, 2}`-cycle with block length `m`, block
valuation sum `r`, and `(a, b) = (2m - r, r - m)` satisfies:
`a ≤ b` AND `8^a · 4^{b-a} + 9^a · 3^{b-a} ≤ (9^a - 8^a) · (4^{b-a+1} - 3^{b-a+1})`. -/
theorem all_d_no_one_one_hyperbolic_law {d m r n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hd : 2 ≤ d)
    (hcyc : syracuseIter (d * m) n₀ = n₀)
    (hbal : ∀ j < d, (m48OrbitVals n₀ (j * m) m).sum = r)
    (hnp : ∃ j < d, syracuseIter (j * m) n₀ ≠ n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hno : ∀ j, syracuseVal (syracuseIter j n₀) = 1 → syracuseVal (syracuseIter (j + 1) n₀) = 2) :
    let a := 2 * m - r
    let b := r - m
    a + b = m ∧ a + 2 * b = r ∧ a ≤ b ∧
    8 ^ a * 4 ^ (b - a) + 9 ^ a * 3 ^ (b - a) ≤
      (9 ^ a - 8 ^ a) * (4 ^ (b - a + 1) - 3 ^ (b - a + 1)) := by
  obtain ⟨ia, hia, ib, hib, hspread⟩ :=
    all_d_balanced_block_entry_exit_spread_floor hodd hd hcyc hbal hnp
  have mk_block : ∀ j < d,
      IsOneTwo (m48OrbitVals n₀ (j * m) m) ∧ NoOneOne (m48OrbitVals n₀ (j * m) m) ∧
      (m48OrbitVals n₀ (j * m) m).count 1 = 2 * m - r ∧
      (m48OrbitVals n₀ (j * m) m).count 2 = r - m := by
    intro j hj
    have h12_j : IsOneTwo (m48OrbitVals n₀ (j * m) m) := by
      have : ∀ s k, IsOneTwo (m48OrbitVals n₀ s k) := by
        intro s k
        induction k generalizing s with
        | zero => intro v hv; simp [m48OrbitVals] at hv
        | succ k ih =>
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · have hge := m48_val_ge_one hodd s
            have hle := h12 s
            omega
          · exact ih (s + 1) v hv
      exact this (j * m) m
    have hno_j : NoOneOne (m48OrbitVals n₀ (j * m) m) := by
      have : ∀ s k, NoOneOne (m48OrbitVals n₀ s k) := by
        intro s k
        induction k generalizing s with
        | zero => trivial
        | succ k ih =>
          cases k with
          | zero => trivial
          | succ k' =>
            refine ⟨?_, ih (s + 1)⟩
            intro ⟨h1, h2⟩
            have := hno s h1
            omega
      exact this (j * m) m
    obtain ⟨hlen, hsum⟩ := isOneTwo_counts h12_j
    rw [m48OrbitVals_length] at hlen
    rw [hbal j hj] at hsum
    exact ⟨h12_j, hno_j, by omega, by omega⟩
  obtain ⟨h12a, hnoa, ha1, hb1⟩ := mk_block ia hia
  obtain ⟨h12b, hnob, ha2, hb2⟩ := mk_block ib hib
  set a := 2 * m - r
  set b := r - m
  have hab_m : a + b = m := by
    have := (isOneTwo_counts h12a).1; rw [m48OrbitVals_length, ha1, hb1] at this; omega
  have hab_r : a + 2 * b = r := by
    have := (isOneTwo_counts h12a).2; rw [hbal ia hia, ha1, hb1] at this; omega
  have hle_plus1 : a ≤ b + 1 := by
    have := noOneOne_count_one_le h12a hnoa; omega
  have hab : a ≤ b := by
    by_contra hgt
    have heq : a = b + 1 := by omega
    have hwa := noOneOne_unique_alt_weight h12a hnoa (by omega)
    have hwb := noOneOne_unique_alt_weight h12b hnob (by omega)
    rw [hb1] at hwa
    rw [hb2] at hwb
    have hweq : m48BlockWeight (m48OrbitVals n₀ (ia * m) m) =
        m48BlockWeight (m48OrbitVals n₀ (ib * m) m) := by omega
    have hpos : 0 < 2 * (2 ^ r + 3 ^ m) :=
      Nat.mul_pos (by decide) (Nat.add_pos_left (Nat.two_pow_pos r) _)
    omega
  have hsp := noOneOne_blockWeight_spread h12a hnoa ha1 hb1 h12b hnob ha2 hb2 hab
  have hcomb : 2 * (2 ^ r + 3 ^ m) ≤ 2 * (9 ^ a - 8 ^ a) * (4 ^ (b - a + 1) - 3 ^ (b - a + 1)) := by
    omega
  have h2r : 2 ^ r = 8 ^ a * 4 ^ (b - a) := by
    rw [← hab_r, show a + 2 * b = 3 * a + 2 * (b - a) by omega, pow_add, pow_mul, pow_mul]
    norm_num
  have h3m : 3 ^ m = 9 ^ a * 3 ^ (b - a) := by
    rw [← hab_m, show a + b = 2 * a + (b - a) by omega, pow_add, pow_mul]
    norm_num
  rw [h2r, h3m, mul_assoc 2] at hcomb
  exact ⟨hab_m, hab_r, hab, Nat.le_of_mul_le_mul_left hcomb (by decide)⟩

/-- **ALL-`d` (`∀ d ≥ 2`) Infinite-Family Kills & `m ≤ 10` Annihilation (ANY `r`, ZERO `5r < 8m`!)**:
the pure hyperbolic law `8^a · 4^c + 9^a · 3^c ≤ (9^a - 8^a) · (4^{c+1} - 3^{c+1})` forces:
1. `2 ≤ a` (kills `a ≤ 1` for EVERY `d ≥ 2, m ≥ 1`),
2. `1 ≤ b - a` (kills `a = b` for EVERY `d ≥ 2, m ≥ 1`),
3. `b - a = 1 → 9 ≤ a` (`19 ≤ m`),
4. `a = 2 → 13 ≤ b - a` (`17 ≤ m`),
5. `11 ≤ m` (kills ALL TEN block lengths `m ∈ {1..10}` for EVERY `d ≥ 2` and EVERY `r`!). -/
theorem all_d_no_one_one_infinite_families_and_m_le_10 {a b : ℕ}
    (hab : a ≤ b)
    (hhyp : 8 ^ a * 4 ^ (b - a) + 9 ^ a * 3 ^ (b - a) ≤
      (9 ^ a - 8 ^ a) * (4 ^ (b - a + 1) - 3 ^ (b - a + 1))) :
    2 ≤ a ∧ 1 ≤ b - a ∧ (b - a = 1 → 9 ≤ a) ∧ (a = 2 → 13 ≤ b - a) ∧ 11 ≤ a + b := by
  set c := b - a
  have h89 : 8 ^ a ≤ 9 ^ a := Nat.pow_le_pow_left (by decide) a
  have h34 : 3 ^ (c + 1) ≤ 4 ^ (c + 1) := Nat.pow_le_pow_left (by decide) (c + 1)
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha01 : a = 0 ∨ a = 1 := by omega
    rcases ha01 with rfl | rfl
    · simp at hhyp
    · have h4s : 4 ^ (c + 1) = 4 * 4 ^ c := by rw [pow_succ']
      have h3s : 3 ^ (c + 1) = 3 * 3 ^ c := by rw [pow_succ']
      have hpos : 0 < 4 ^ c := Nat.pow_pos (by decide)
      simp only [pow_one] at hhyp
      omega
  have hc1 : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0] at hhyp
    have hpos : 0 < 8 ^ a := Nat.pow_pos (by decide)
    simp only [zero_add, pow_zero, pow_one, mul_one] at hhyp
    omega
  have hlin : (8 ^ a : ℤ) * 4 ^ c + (9 ^ a : ℤ) * 3 ^ c ≤
      ((9 ^ a : ℤ) - 8 ^ a) * (4 * (4 ^ c : ℤ) - 3 * (3 ^ c : ℤ)) := by
    have hz : ((8 ^ a * 4 ^ c + 9 ^ a * 3 ^ c : ℕ) : ℤ) ≤
        (((9 ^ a - 8 ^ a) * (4 ^ (c + 1) - 3 ^ (c + 1)) : ℕ) : ℤ) := by exact_mod_cast hhyp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h89,
      Nat.cast_sub h34] at hz
    rw [show 4 ^ (c + 1) = 4 * 4 ^ c by rw [pow_succ'],
        show 3 ^ (c + 1) = 3 * 3 ^ c by rw [pow_succ']] at hz
    push_cast at hz
    linarith
  have hc_eq1 : c = 1 → 9 ≤ a := by
    intro h1
    rw [h1] at hlin
    simp only [pow_one] at hlin
    have h11 : 11 * (8 ^ a : ℤ) ≤ 4 * (9 ^ a : ℤ) := by linarith
    by_contra hlt
    have ha_le : a ≤ 8 := by omega
    have hmono : ∀ k ≤ 8, (4 * 9 ^ k : ℤ) < 11 * 8 ^ k := by
      intro k hk; interval_cases k <;> norm_num
    linarith [hmono a ha_le]
  have ha_eq2 : a = 2 → 13 ≤ c := by
    intro h2
    rw [h2] at hlin
    norm_num at hlin
    have h33 : 33 * (3 ^ c : ℤ) ≤ (4 ^ c : ℤ) := by linarith
    by_contra hlt
    have hc_le : c ≤ 12 := by omega
    have hmono : ∀ k ≤ 12, (4 ^ k : ℤ) < 33 * 3 ^ k := by
      intro k hk; interval_cases k <;> norm_num
    linarith [hmono c hc_le]
  have hm11 : 11 ≤ a + b := by
    by_contra hlt
    have hm_le : a + b ≤ 10 := by omega
    have hchk : ∀ a' ≤ 5, ∀ c' ≤ 10, a' + (a' + c') ≤ 10 → 2 ≤ a' → 1 ≤ c' →
        (9 ^ a' - 8 ^ a') * (4 ^ (c' + 1) - 3 ^ (c' + 1)) <
          8 ^ a' * 4 ^ c' + 9 ^ a' * 3 ^ c' := by
      decide
    have hbad := hchk a (by omega) c (by omega) (by omega) ha2 hc1
    omega
  exact ⟨ha2, hc1, hc_eq1, ha_eq2, hm11⟩

/-- Decidable arithmetic verifier showing that for `m ≤ 30` and `m ∉ {17, 22, 27, 29}`, NO pair
`(a, b)` with `a + b = m, a ≤ b, 3^m < 2^(a + 2b), 5*(a + 2b) < 8*m` satisfies the ALL-`d`
`no-(1, 1)` hyperbolic inequality. -/
private def checkAllDNoOneOneThrough30 : Bool :=
  (List.range 31).all fun m =>
    (m == 17 || m == 22 || m == 27 || m == 29) ||
    (List.range (m + 1)).all fun a =>
      let b := m - a
      let r := a + 2 * b
      !(a ≤ b && 3 ^ m < 2 ^ r && 5 * r < 8 * m &&
        8 ^ a * 4 ^ (b - a) + 9 ^ a * 3 ^ (b - a) ≤
          (9 ^ a - 8 ^ a) * (4 ^ (b - a + 1) - 3 ^ (b - a + 1)))

private theorem checkAllDNoOneOneThrough30_ok : checkAllDNoOneOneThrough30 = true := by decide

/-- **ALL-`d` (`∀ d ≥ 2`) Unconditional `no-(1, 1)` Annihilation Through `m = 30` (`26 / 30` Block
Lengths, 100% of `m ≤ 16`, ZERO Extra Hypothesis on `r`!)**:
combining our universal ALL-`d` entry+exit spread floor, exact `no-(1, 1)` weight sandwich,
and self-contained zero-sieve `5 * S < 8 * K` kills EVERY `m ∈ {1..16}` (`17 * d ≤ K`) AND
`m ∈ {18, 19, 20, 21, 23, 24, 25, 26, 28, 30}` for EVERY `d ≥ 2`! -/
theorem all_d_no_one_one_unconditional_kills_through_m30 {d m r n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hcyc : syracuseIter (d * m) n₀ = n₀)
    (hbal : ∀ j < d, (m48OrbitVals n₀ (j * m) m).sum = r)
    (hnp : ∃ j < d, syracuseIter (j * m) n₀ ≠ n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hno : ∀ j, syracuseVal (syracuseIter j n₀) = 1 → syracuseVal (syracuseIter (j + 1) n₀) = 2) :
    17 ≤ m ∧ (m ≤ 30 → m = 17 ∨ m = 22 ∨ m = 27 ∨ m = 29) := by
  obtain ⟨hab_m, hab_r, hab, hhyp⟩ :=
    all_d_no_one_one_hyperbolic_law hodd hd hcyc hbal hnp h12 hno
  obtain ⟨hpow, h58⟩ :=
    balanced_block_slope_and_pow_bounds hodd hgt (by omega) hm hcyc hbal
  have hmem : m ≤ 30 → m = 17 ∨ m = 22 ∨ m = 27 ∨ m = 29 := by
    intro hm30
    have hck := checkAllDNoOneOneThrough30_ok
    rw [checkAllDNoOneOneThrough30, List.all_eq_true] at hck
    have hm' := hck m (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true] at hm'
    rcases hm' with hex | hall
    · simp only [Bool.or_eq_true, beq_iff_eq] at hex
      omega
    · rw [List.all_eq_true] at hall
      have ha' := hall (2 * m - r) (List.mem_range.mpr (by omega))
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha'
      have hb_eq : m - (2 * m - r) = r - m := by omega
      rw [hb_eq, hab_r] at ha'
      omega
  refine ⟨?_, hmem⟩
  by_contra hlt
  have hcases := hmem (by omega)
  omega

/-- **Explicit `4 ∣` (`v_0 = v_m`) and `6 ∣` (`v_{m-1} = v_{2m-1}`) Balanced-Half Kills (ANY `r`!)**:
without even invoking `5 * r < 8 * m`, `4 ∣ (x_m - x_0)` kills ALL `no-(1, 1)` balanced halves
with `m ≤ 15` (`K ≤ 30`), and `6 ∣ (x_m - x_0)` kills ALL `m ≤ 19` (`K ≤ 38`)! -/
theorem balanced_half_no_one_one_mod4_and_mod6_kills {m r n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hm : 1 ≤ m)
    (hcyc : syracuseIter (2 * m) n₀ = n₀)
    (hbal0 : (m48OrbitVals n₀ 0 m).sum = r)
    (hbal1 : (m48OrbitVals n₀ m m).sum = r)
    (hne : syracuseIter m n₀ ≠ n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hno : ∀ j, syracuseVal (syracuseIter j n₀) = 1 → syracuseVal (syracuseIter (j + 1) n₀) = 2) :
    (syracuseVal n₀ = syracuseVal (syracuseIter m n₀) → 16 ≤ m) ∧
    (syracuseVal (syracuseIter (m - 1) n₀) = syracuseVal (syracuseIter (2 * m - 1) n₀) → 20 ≤ m) := by
  have hbal : ∀ j < 2, (m48OrbitVals n₀ (j * m) m).sum = r := by
    intro j hj; interval_cases j <;> simpa using ‹_›
  have mk_w : ∀ start, (m48OrbitVals n₀ start m).sum = r →
      IsOneTwo (m48OrbitVals n₀ start m) ∧ NoOneOne (m48OrbitVals n₀ start m) ∧
      (m48OrbitVals n₀ start m).count 1 = 2 * m - r ∧
      (m48OrbitVals n₀ start m).count 2 = r - m := by
    intro start hs
    have h12s : IsOneTwo (m48OrbitVals n₀ start m) := by
      have : ∀ s k, IsOneTwo (m48OrbitVals n₀ s k) := by
        intro s k; induction k generalizing s with
        | zero => intro v hv; simp [m48OrbitVals] at hv
        | succ k ih =>
          intro v hv; rcases List.mem_cons.mp hv with rfl | hv
          · have := m48_val_ge_one hodd s; have := h12 s; omega
          · exact ih (s + 1) v hv
      exact this start m
    have hnos : NoOneOne (m48OrbitVals n₀ start m) := by
      have : ∀ s k, NoOneOne (m48OrbitVals n₀ s k) := by
        intro s k; induction k generalizing s with
        | zero => trivial
        | succ k ih =>
          cases k with
          | zero => trivial
          | succ k' => exact ⟨fun ⟨h1, h2⟩ => by have := hno s h1; omega, ih (s + 1)⟩
      exact this start m
    obtain ⟨hlen, hsum⟩ := isOneTwo_counts h12s
    rw [m48OrbitVals_length] at hlen; rw [hs] at hsum
    exact ⟨h12s, hnos, by omega, by omega⟩
  obtain ⟨h12_0, hno_0, ha0, hb0⟩ := mk_w 0 hbal0
  obtain ⟨h12_1, hno_1, ha1, hb1⟩ := mk_w m hbal1
  obtain ⟨hab_m, hab_r, hab, _⟩ :=
    all_d_no_one_one_hyperbolic_law hodd (by decide : 2 ≤ 2) hcyc hbal ⟨1, by decide, by simpa⟩ h12 hno
  set a := 2 * m - r
  set b := r - m
  have hdiff := balanced_half_weight_diff_eq hcyc hbal0 hbal1
  have hsp01 := noOneOne_blockWeight_spread h12_0 hno_0 ha0 hb0 h12_1 hno_1 ha1 hb1 hab
  have hsp10 := noOneOne_blockWeight_spread h12_1 hno_1 ha1 hb1 h12_0 hno_0 ha0 hb0 hab
  have h2r : 2 ^ r = 8 ^ a * 4 ^ (b - a) := by
    rw [← hab_r, show a + 2 * b = 3 * a + 2 * (b - a) by omega, pow_add, pow_mul, pow_mul]; norm_num
  have h3m : 3 ^ m = 9 ^ a * 3 ^ (b - a) := by
    rw [← hab_m, show a + b = 2 * a + (b - a) by omega, pow_add, pow_mul]; norm_num
  have hscale : ∀ mult : ℕ, (mult * (2 ^ r + 3 ^ m) ≤
        2 * (9 ^ a - 8 ^ a) * (4 ^ (b - a + 1) - 3 ^ (b - a + 1))) →
      mult * (8 ^ a * 4 ^ (b - a) + 9 ^ a * 3 ^ (b - a)) ≤
        2 * (9 ^ a - 8 ^ a) * (4 ^ (b - a + 1) - 3 ^ (b - a + 1)) := by
    intro mult h; rwa [h2r, h3m] at h
  have hmult_of_mod : ∀ d : ℕ, n₀ % d = syracuseIter m n₀ % d →
      d * (2 ^ r + 3 ^ m) ≤ 2 * (9 ^ a - 8 ^ a) * (4 ^ (b - a + 1) - 3 ^ (b - a + 1)) := by
    intro d hmod
    have hdiv0 := Nat.div_add_mod n₀ d
    have hdivm := Nat.div_add_mod (syracuseIter m n₀) d
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hq : syracuseIter m n₀ / d + 1 ≤ n₀ / d := by
        by_contra hle
        have : n₀ / d ≤ syracuseIter m n₀ / d := by omega
        have : d * (n₀ / d) ≤ d * (syracuseIter m n₀ / d) := Nat.mul_le_mul_left d this
        omega
      have hd : d ≤ n₀ - syracuseIter m n₀ := by
        have : d * (syracuseIter m n₀ / d + 1) ≤ d * (n₀ / d) := Nat.mul_le_mul_left d hq
        rw [mul_add, mul_one] at this
        omega
      have hge : d * (2 ^ r + 3 ^ m) ≤ (n₀ - syracuseIter m n₀) * (2 ^ r + 3 ^ m) :=
        Nat.mul_le_mul_right _ hd
      have hsub : (n₀ - syracuseIter m n₀) * (2 ^ r + 3 ^ m) +
          m48BlockWeight (m48OrbitVals n₀ 0 m) = m48BlockWeight (m48OrbitVals n₀ m m) := by
        zify [le_of_lt hlt]
        have hz : ((2 ^ r + 3 ^ m : ℕ) : ℤ) * (syracuseIter m n₀ : ℤ) +
            (m48BlockWeight (m48OrbitVals n₀ m m) : ℤ) =
            ((2 ^ r + 3 ^ m : ℕ) : ℤ) * (n₀ : ℤ) +
            (m48BlockWeight (m48OrbitVals n₀ 0 m) : ℤ) := by exact_mod_cast hdiff
        linarith
      omega
    · have hq : n₀ / d + 1 ≤ syracuseIter m n₀ / d := by
        by_contra hle
        have : syracuseIter m n₀ / d ≤ n₀ / d := by omega
        have : d * (syracuseIter m n₀ / d) ≤ d * (n₀ / d) := Nat.mul_le_mul_left d this
        omega
      have hd : d ≤ syracuseIter m n₀ - n₀ := by
        have : d * (n₀ / d + 1) ≤ d * (syracuseIter m n₀ / d) := Nat.mul_le_mul_left d hq
        rw [mul_add, mul_one] at this
        omega
      have hge : d * (2 ^ r + 3 ^ m) ≤ (syracuseIter m n₀ - n₀) * (2 ^ r + 3 ^ m) :=
        Nat.mul_le_mul_right _ hd
      have hsub : (syracuseIter m n₀ - n₀) * (2 ^ r + 3 ^ m) +
          m48BlockWeight (m48OrbitVals n₀ m m) = m48BlockWeight (m48OrbitVals n₀ 0 m) := by
        zify [le_of_lt hgt]
        have hz : ((2 ^ r + 3 ^ m : ℕ) : ℤ) * (syracuseIter m n₀ : ℤ) +
            (m48BlockWeight (m48OrbitVals n₀ m m) : ℤ) =
            ((2 ^ r + 3 ^ m : ℕ) : ℤ) * (n₀ : ℤ) +
            (m48BlockWeight (m48OrbitVals n₀ 0 m) : ℤ) := by exact_mod_cast hdiff
        linarith
      omega
  constructor
  · intro hv0
    have hmod4 : n₀ % 4 = syracuseIter m n₀ % 4 := by
      have h0_1 := m48_val_eq_one_iff hodd 0
      have hm_1 := m48_val_eq_one_iff hodd m
      have h0_2 := m48_val_ge_two_iff hodd 0
      have hm_2 := m48_val_ge_two_iff hodd m
      simp only [syracuseIter_zero] at h0_1 h0_2
      have hv_ge := m48_val_ge_one hodd 0
      simp only [syracuseIter_zero] at hv_ge
      by_cases h1 : syracuseVal n₀ = 1
      · rw [h0_1.mp h1, hm_1.mp (hv0.symm.trans h1)]
      · rw [h0_2.mp (by omega), hm_2.mp (by omega)]
    have h4ineq := hscale 4 (hmult_of_mod 4 hmod4)
    by_contra hlt
    have hchk : ∀ a' ≤ 15, ∀ b' ≤ 15, a' + b' ≤ 15 → a' ≤ b' →
        2 * (9 ^ a' - 8 ^ a') * (4 ^ (b' - a' + 1) - 3 ^ (b' - a' + 1)) <
          4 * (8 ^ a' * 4 ^ (b' - a') + 9 ^ a' * 3 ^ (b' - a')) := by decide
    have hbad := hchk a (by omega) b (by omega) (by omega) hab
    omega
  · intro hvend
    have hstep0 : 2 ^ syracuseVal (syracuseIter (2 * m - 1) n₀) * n₀ =
        3 * syracuseIter (2 * m - 1) n₀ + 1 := by
      have h := syracuseVal_mul_syracuseStep (syracuseIter (2 * m - 1) n₀)
      rw [← syracuseIter_succ', show 2 * m - 1 + 1 = 2 * m by omega, hcyc] at h
      exact h
    have hstepm : 2 ^ syracuseVal (syracuseIter (m - 1) n₀) * syracuseIter m n₀ =
        3 * syracuseIter (m - 1) n₀ + 1 := by
      have h := syracuseVal_mul_syracuseStep (syracuseIter (m - 1) n₀)
      rw [← syracuseIter_succ', show m - 1 + 1 = m by omega] at h
      exact h
    have hm_odd := syracuseIter_mod_two hodd m
    have hmod6 : n₀ % 6 = syracuseIter m n₀ % 6 := by
      have h3_0 : (2 ^ syracuseVal (syracuseIter (2 * m - 1) n₀) % 3) * (n₀ % 3) % 3 = 1 := by
        have := congrArg (· % 3) hstep0; rw [Nat.mul_mod] at this; omega
      have h3_m : (2 ^ syracuseVal (syracuseIter (m - 1) n₀) % 3) * (syracuseIter m n₀ % 3) % 3 = 1 := by
        have := congrArg (· % 3) hstepm; rw [Nat.mul_mod] at this; omega
      rw [← hvend] at h3_0
      have hp3 := m48_two_pow_mod_three (syracuseVal (syracuseIter (m - 1) n₀))
      rw [hp3] at h3_0 h3_m
      split_ifs at h3_0 h3_m <;> omega
    have h6ineq := hscale 6 (hmult_of_mod 6 hmod6)
    by_contra hlt
    have hchk : ∀ a' ≤ 19, ∀ b' ≤ 19, a' + b' ≤ 19 → a' ≤ b' →
        2 * (9 ^ a' - 8 ^ a') * (4 ^ (b' - a' + 1) - 3 ^ (b' - a' + 1)) <
          6 * (8 ^ a' * 4 ^ (b' - a') + 9 ^ a' * 3 ^ (b' - a')) := by decide
    have hbad := hchk a (by omega) b (by omega) (by omega) hab
    omega

/-- **FUSED PART-A × PART-B CROWN JEWEL — Balanced-Half (`d = 2`) `no-(1, 1)` 100% Annihilation
Through `m ≤ 21` (`K ≤ 42`, ZERO Exceptions!) & `27 / 30` Block Lengths Through `m = 30` (`K ≤ 60`)**:
annihilates the lone `m = 17` (`K = 34`, `(a = 7, b = 10, r = 27)`) survivor of the ALL-`d` bound by
fusing:
- `v_0 = v_m ⇒ 4 ∣ (x_m - x_0)` (killed by `4 (2^{27} + 3^{17}) > W_max - W_min`),
- `v_{m-1} = v_{2m-1} ⇒ 6 ∣ (x_m - x_0)` (killed by `6 (2^{27} + 3^{17}) > W_max - W_min`),
- `v_0 ≠ v_m ∧ v_{m-1} ≠ v_{2m-1}`: cyclic `no-(1, 1)` + Part-A's Mod-`12` Peak/Valley Lock
  (`x_0 % 12 = 7, x_m % 12 = 5` WLOG) forces EITHER `10 ≤ x_m - x_0` (killed by `10 (2^{27} + 3^{17})`)
  OR `2 ≤ x_0 - x_m` with `W_1` ending in `2` and `W_0` ending in `1` (killed by our exact 1-line
  peeled boundary-locked spread bound `noOneOne_boundary_locked_spread_four`:
  `2,018,003,896 < 2,106,863,128`!). -/
theorem balanced_half_no_one_one_unconditional_kills_m_le_21_and_27_of_30 {m r n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hm : 1 ≤ m)
    (hcyc : syracuseIter (2 * m) n₀ = n₀)
    (hbal0 : (m48OrbitVals n₀ 0 m).sum = r)
    (hbal1 : (m48OrbitVals n₀ m m).sum = r)
    (hne : syracuseIter m n₀ ≠ n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hno : ∀ j, syracuseVal (syracuseIter j n₀) = 1 → syracuseVal (syracuseIter (j + 1) n₀) = 2) :
    22 ≤ m ∧ (m ≤ 30 → m = 22 ∨ m = 27 ∨ m = 29) := by
  have hbal : ∀ j < 2, (m48OrbitVals n₀ (j * m) m).sum = r := by
    intro j hj; interval_cases j <;> simpa using ‹_›
  obtain ⟨hm17, hm_cases⟩ :=
    all_d_no_one_one_unconditional_kills_through_m30 hodd hgt (by decide) hm hcyc hbal
      ⟨1, by decide, by simpa using hne⟩ h12 hno
  -- Kill m = 17 (K = 34) completely via the Part-A Mod-12 × Part-B Peeled-Boundary Synthesis!
  have hne17 : m ≠ 17 := by
    intro hm17_eq
    subst hm17_eq
    obtain ⟨hpow, h58⟩ :=
      balanced_block_slope_and_pow_bounds hodd hgt (by decide) (by decide) hcyc hbal
    -- 3^17 = 129140163 < 2^r and 5*r < 136 force r = 27 UNIQUELY!
    have hr27 : r = 27 := by
      have hr_le : r ≤ 27 := by omega
      have hr_ge : 27 ≤ r := by
        by_contra hlt
        have : 2 ^ r ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ 26 < 3 ^ 17 := by decide
        omega
      omega
    subst hr27
    -- Helper: kill the WLOG-oriented case where v_0 = 1, v_17 = 2, v_16 = 1, v_33 = 2!
    have kill_oriented : ∀ (x₀ : ℕ),
        x₀ % 2 = 1 → 1 < x₀ →
        syracuseIter 34 x₀ = x₀ →
        (m48OrbitVals x₀ 0 17).sum = 27 →
        (m48OrbitVals x₀ 17 17).sum = 27 →
        syracuseIter 17 x₀ ≠ x₀ →
        (∀ j, syracuseVal (syracuseIter j x₀) ≤ 2) →
        (∀ j, syracuseVal (syracuseIter j x₀) = 1 →
          syracuseVal (syracuseIter (j + 1) x₀) = 2) →
        syracuseVal x₀ = 1 →
        syracuseVal (syracuseIter 17 x₀) = 2 →
        syracuseVal (syracuseIter 16 x₀) = 1 →
        syracuseVal (syracuseIter 33 x₀) = 2 → False := by
      intro x₀ hxo hxg hxc hb0 hb1 hxne hx12 hxno hv0 hv17 hv16 hv33
      have hxc' : syracuseIter (2 * 17) x₀ = x₀ := by simpa only [show 2 * 17 = 34 by rfl] using hxc
      have hdiff := balanced_half_weight_diff_eq hxc' hb0 hb1
      -- Part A Mod-12 Peak/Valley Lock: x₀ % 12 = 7 and x_17 % 12 = 5!
      have hx0_12 : x₀ % 12 = 7 := by
        have hvl := (all_K_valley_mod12_lock hxo (q := 33) (by simpa [hxc] using hv0)).2.1
          (by rw [hv33])
        simpa [hxc] using hvl
      have hx17_12 : syracuseIter 17 x₀ % 12 = 5 := by
        have hpk := (all_K_peak_exit_mod48_mod24_lock hxo (by decide : 0 < 34) hxc
          hv16 (by omega : 2 ≤ syracuseVal (syracuseIter 17 x₀))).1.2
        exact hpk
      have hmk : ∀ start, (m48OrbitVals x₀ start 17).sum = 27 →
          IsOneTwo (m48OrbitVals x₀ start 17) ∧ NoOneOne (m48OrbitVals x₀ start 17) ∧
          (m48OrbitVals x₀ start 17).count 1 = 7 ∧
          (m48OrbitVals x₀ start 17).count 2 = 10 := by
        intro start hs
        have h12s : IsOneTwo (m48OrbitVals x₀ start 17) := by
          have : ∀ s k, IsOneTwo (m48OrbitVals x₀ s k) := by
            intro s k; induction k generalizing s with
            | zero => intro v hv; simp [m48OrbitVals] at hv
            | succ k ih =>
              intro v hv; rcases List.mem_cons.mp hv with rfl | hv
              · have := m48_val_ge_one hxo s; have := hx12 s; omega
              · exact ih (s + 1) v hv
          exact this start 17
        have hnos : NoOneOne (m48OrbitVals x₀ start 17) := by
          have : ∀ s k, NoOneOne (m48OrbitVals x₀ s k) := by
            intro s k; induction k generalizing s with
            | zero => trivial
            | succ k ih =>
              cases k with
              | zero => trivial
              | succ k' => exact ⟨fun ⟨h1, h2⟩ => by have := hxno s h1; omega, ih (s + 1)⟩
          exact this start 17
        obtain ⟨hlen, hsum⟩ := isOneTwo_counts h12s
        rw [m48OrbitVals_length] at hlen; rw [hs] at hsum
        exact ⟨h12s, hnos, by omega, by omega⟩
      obtain ⟨h12_0, hno_0, ha0, hb0'⟩ := hmk 0 hb0
      obtain ⟨h12_1, hno_1, ha1, hb1'⟩ := hmk 17 hb1
      rcases lt_or_gt_of_ne hxne with hlt | hgt'
      · -- Direction B (x_17 < x_0): 2 ≤ x_0 - x_17, Block 1 ends in 2, Block 0 ends in 1!
        have h2le : 2 ≤ x₀ - syracuseIter 17 x₀ := by omega
        have heq0 : m48OrbitVals x₀ 0 17 = m48OrbitVals x₀ 0 16 ++ [1] := by
          rw [show (17 : ℕ) = 16 + 1 by rfl, m48OrbitVals_snoc]; simp [hv16]
        have heq1 : m48OrbitVals x₀ 17 17 = m48OrbitVals x₀ 17 16 ++ [2] := by
          rw [show (17 : ℕ) = 16 + 1 by rfl, m48OrbitVals_snoc]; simp [hv33]
        have hbd := noOneOne_boundary_locked_spread_four
          (heq1 ▸ h12_1) (heq1 ▸ hno_1) (heq1 ▸ ha1) (heq1 ▸ hb1')
          (heq0 ▸ h12_0) (heq0 ▸ hno_0) (heq0 ▸ ha0) (heq0 ▸ hb0')
          (by decide : 1 ≤ 7) (by decide : 7 + 1 ≤ 10)
        rw [← heq1, ← heq0] at hbd
        have hsub : 2 * (2 ^ 27 + 3 ^ 17) + m48BlockWeight (m48OrbitVals x₀ 0 17) ≤
            m48BlockWeight (m48OrbitVals x₀ 17 17) := by
          have : (2 ^ 27 + 3 ^ 17) * 2 ≤ (2 ^ 27 + 3 ^ 17) * (x₀ - syracuseIter 17 x₀) :=
            Nat.mul_le_mul_left _ h2le
          zify [le_of_lt hlt] at this ⊢
          have hz : ((2 ^ 27 + 3 ^ 17 : ℕ) : ℤ) * (syracuseIter 17 x₀ : ℤ) +
              (m48BlockWeight (m48OrbitVals x₀ 17 17) : ℤ) =
              ((2 ^ 27 + 3 ^ 17 : ℕ) : ℤ) * (x₀ : ℤ) +
              (m48BlockWeight (m48OrbitVals x₀ 0 17) : ℤ) := by exact_mod_cast hdiff
          linarith
        -- 4 * 2 * (2^27 + 3^17) = 2,106,863,128 > 2,018,003,896!
        have hnum : 24 * 9 ^ 7 * 4 ^ 3 + 27 * 8 ^ 7 * 3 ^ 3 <
            8 * (2 ^ 27 + 3 ^ 17) + 28 * 8 ^ 7 * 4 ^ 3 + 24 * 9 ^ 7 * 3 ^ 3 := by decide
        omega
      · -- Direction A (x_0 < x_17): x_17 % 12 = 5 and x_0 % 12 = 7 force 10 ≤ x_17 - x_0!
        have h10le : 10 ≤ syracuseIter 17 x₀ - x₀ := by omega
        have hsp := noOneOne_blockWeight_spread h12_0 hno_0 ha0 hb0' h12_1 hno_1 ha1 hb1' (by decide)
        have hsub : 10 * (2 ^ 27 + 3 ^ 17) + m48BlockWeight (m48OrbitVals x₀ 17 17) ≤
            m48BlockWeight (m48OrbitVals x₀ 0 17) := by
          have : (2 ^ 27 + 3 ^ 17) * 10 ≤ (2 ^ 27 + 3 ^ 17) * (syracuseIter 17 x₀ - x₀) :=
            Nat.mul_le_mul_left _ h10le
          zify [le_of_lt hgt'] at this ⊢
          have hz : ((2 ^ 27 + 3 ^ 17 : ℕ) : ℤ) * (syracuseIter 17 x₀ : ℤ) +
              (m48BlockWeight (m48OrbitVals x₀ 17 17) : ℤ) =
              ((2 ^ 27 + 3 ^ 17 : ℕ) : ℤ) * (x₀ : ℤ) +
              (m48BlockWeight (m48OrbitVals x₀ 0 17) : ℤ) := by exact_mod_cast hdiff
          linarith
        have hnum : 2 * (9 ^ 7 - 8 ^ 7) * (4 ^ 4 - 3 ^ 4) < 10 * (2 ^ 27 + 3 ^ 17) := by decide
        omega
    -- Now dispose of ALL cases for (v_0, v_17) and (v_16, v_33)!
    have h46 := balanced_half_no_one_one_mod4_and_mod6_kills hodd (by decide : 1 ≤ 17) hcyc hbal0
      hbal1 hne h12 hno
    by_cases hv_start : syracuseVal n₀ = syracuseVal (syracuseIter 17 n₀)
    · have h16_17 : 16 ≤ 17 := h46.1 hv_start
      -- Note: 4*(2^27 + 3^17) = 1,053,431,564 > 940,035,950 = W_max(7,10) - W_min(7,10)!
      have hmod4 : n₀ % 4 = syracuseIter 17 n₀ % 4 := by
        have h0_1 := m48_val_eq_one_iff hodd 0
        have hm_1 := m48_val_eq_one_iff hodd 17
        have h0_2 := m48_val_ge_two_iff hodd 0
        have hm_2 := m48_val_ge_two_iff hodd 17
        simp only [syracuseIter_zero] at h0_1 h0_2
        have hv_ge := m48_val_ge_one hodd 0
        simp only [syracuseIter_zero] at hv_ge
        by_cases h1 : syracuseVal n₀ = 1
        · rw [h0_1.mp h1, hm_1.mp (hv_start.symm.trans h1)]
        · rw [h0_2.mp (by omega), hm_2.mp (by omega)]
      have hdiff := balanced_half_weight_diff_eq hcyc hbal0 hbal1
      have hmk : ∀ start, (m48OrbitVals n₀ start 17).sum = 27 →
          IsOneTwo (m48OrbitVals n₀ start 17) ∧ NoOneOne (m48OrbitVals n₀ start 17) ∧
          (m48OrbitVals n₀ start 17).count 1 = 7 ∧ (m48OrbitVals n₀ start 17).count 2 = 10 := by
        intro start hs
        have h12s : IsOneTwo (m48OrbitVals n₀ start 17) := by
          have : ∀ s k, IsOneTwo (m48OrbitVals n₀ s k) := by
            intro s k; induction k generalizing s with
            | zero => intro v hv; simp [m48OrbitVals] at hv
            | succ k ih =>
              intro v hv; rcases List.mem_cons.mp hv with rfl | hv
              · have := m48_val_ge_one hodd s; have := h12 s; omega
              · exact ih (s + 1) v hv
          exact this start 17
        have hnos : NoOneOne (m48OrbitVals n₀ start 17) := by
          have : ∀ s k, NoOneOne (m48OrbitVals n₀ s k) := by
            intro s k; induction k generalizing s with
            | zero => trivial
            | succ k ih =>
              cases k with
              | zero => trivial
              | succ k' => exact ⟨fun ⟨h1, h2⟩ => by have := hno s h1; omega, ih (s + 1)⟩
          exact this start 17
        obtain ⟨hlen, hsum⟩ := isOneTwo_counts h12s
        rw [m48OrbitVals_length] at hlen; rw [hs] at hsum
        exact ⟨h12s, hnos, by omega, by omega⟩
      obtain ⟨h12_0, hno_0, ha0, hb0'⟩ := hmk 0 hbal0
      obtain ⟨h12_1, hno_1, ha1, hb1'⟩ := hmk 17 hbal1
      have hsp01 := noOneOne_blockWeight_spread h12_0 hno_0 ha0 hb0' h12_1 hno_1 ha1 hb1' (by decide)
      have hsp10 := noOneOne_blockWeight_spread h12_1 hno_1 ha1 hb1' h12_0 hno_0 ha0 hb0' (by decide)
      have hnum4 : 2 * (9 ^ 7 - 8 ^ 7) * (4 ^ 4 - 3 ^ 4) < 4 * (2 ^ 27 + 3 ^ 17) := by decide
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · have h4 : 4 ≤ n₀ - syracuseIter 17 n₀ := by omega
        have : (2 ^ 27 + 3 ^ 17) * 4 ≤ (2 ^ 27 + 3 ^ 17) * (n₀ - syracuseIter 17 n₀) :=
          Nat.mul_le_mul_left _ h4
        zify [le_of_lt hlt] at this
        have hz : ((2 ^ 27 + 3 ^ 17 : ℕ) : ℤ) * (syracuseIter 17 n₀ : ℤ) +
            (m48BlockWeight (m48OrbitVals n₀ 17 17) : ℤ) =
            ((2 ^ 27 + 3 ^ 17 : ℕ) : ℤ) * (n₀ : ℤ) +
            (m48BlockWeight (m48OrbitVals n₀ 0 17) : ℤ) := by exact_mod_cast hdiff
        omega
      · have h4 : 4 ≤ syracuseIter 17 n₀ - n₀ := by omega
        have : (2 ^ 27 + 3 ^ 17) * 4 ≤ (2 ^ 27 + 3 ^ 17) * (syracuseIter 17 n₀ - n₀) :=
          Nat.mul_le_mul_left _ h4
        zify [le_of_lt hgt'] at this
        have hz : ((2 ^ 27 + 3 ^ 17 : ℕ) : ℤ) * (syracuseIter 17 n₀ : ℤ) +
            (m48BlockWeight (m48OrbitVals n₀ 17 17) : ℤ) =
            ((2 ^ 27 + 3 ^ 17 : ℕ) : ℤ) * (n₀ : ℤ) +
            (m48BlockWeight (m48OrbitVals n₀ 0 17) : ℤ) := by exact_mod_cast hdiff
        omega
    · by_cases hv_end : syracuseVal (syracuseIter 16 n₀) = syracuseVal (syracuseIter 33 n₀)
      · have := h46.2 hv_end; omega
      · -- Both v_0 ≠ v_17 AND v_16 ≠ v_33!
        have hv0_ge := m48_val_ge_one hodd 0
        have hv0_le := h12 0
        have hv17_ge := m48_val_ge_one hodd 17
        have hv17_le := h12 17
        have hv16_ge := m48_val_ge_one hodd 16
        have hv16_le := h12 16
        have hv33_ge := m48_val_ge_one hodd 33
        have hv33_le := h12 33
        simp only [syracuseIter_zero] at hv0_ge hv0_le
        by_cases h01 : syracuseVal n₀ = 1
        · have h172 : syracuseVal (syracuseIter 17 n₀) = 2 := by omega
          have h33_2 : syracuseVal (syracuseIter 33 n₀) = 2 := by
            by_contra hne2
            have h33_1 : syracuseVal (syracuseIter 33 n₀) = 1 := by omega
            have h34_2 := hno 33 h33_1
            rw [show (33 : ℕ) + 1 = 34 by rfl, hcyc] at h34_2
            omega
          have h16_1 : syracuseVal (syracuseIter 16 n₀) = 1 := by omega
          exact kill_oriented n₀ hodd hgt hcyc hbal0 hbal1 hne h12 hno h01 h172 h16_1 h33_2
        · -- Swap halves: start at x₁ = syracuseIter 17 n₀!
          have h02 : syracuseVal n₀ = 2 := by omega
          have h171 : syracuseVal (syracuseIter 17 n₀) = 1 := by omega
          have h16_2 : syracuseVal (syracuseIter 16 n₀) = 2 := by
            by_contra hne2
            have h16_1 : syracuseVal (syracuseIter 16 n₀) = 1 := by omega
            have h17_2 := hno 16 h16_1
            rw [show (16 : ℕ) + 1 = 17 by rfl] at h17_2
            omega
          have h33_1 : syracuseVal (syracuseIter 33 n₀) = 1 := by omega
          set x₁ := syracuseIter 17 n₀
          have hx1_odd : x₁ % 2 = 1 := syracuseIter_mod_two hodd 17
          have hx1_gt : 1 < x₁ := m48_cycle_gt_one hodd hgt (by decide) hcyc 17
          have hx1_shift : ∀ j, syracuseIter j x₁ = syracuseIter (j + 17) n₀ := fun j => by
            rw [← syracuseIter_add]
          have hx1_cyc : syracuseIter 34 x₁ = x₁ := by
            rw [hx1_shift, show 34 + 17 = 17 + 34 by rfl, m48_iter_periodic hcyc]
          have hx1_b0 : (m48OrbitVals x₁ 0 17).sum = 27 := by
            rw [m48OrbitVals_sum_eq, syracuseIter_zero, ← m48OrbitVals_sum_eq, hbal1]
          have hx1_b1 : (m48OrbitVals x₁ 17 17).sum = 27 := by
            rw [m48OrbitVals_sum_eq, hx1_shift, show (17 : ℕ) + 17 = 34 by rfl, hcyc,
              ← syracuseIter_zero n₀, ← m48OrbitVals_sum_eq, hbal0]
          have hx1_ne : syracuseIter 17 x₁ ≠ x₁ := by
            rw [hx1_shift, show (17 : ℕ) + 17 = 34 by rfl, hcyc]
            exact hne.symm
          have hx1_12 : ∀ j, syracuseVal (syracuseIter j x₁) ≤ 2 := fun j => by
            rw [hx1_shift]; exact h12 (j + 17)
          have hx1_no : ∀ j, syracuseVal (syracuseIter j x₁) = 1 →
              syracuseVal (syracuseIter (j + 1) x₁) = 2 := fun j hj => by
            rw [hx1_shift] at hj ⊢
            rw [show j + 1 + 17 = (j + 17) + 1 by omega]
            exact hno (j + 17) hj
          have hx1_v17 : syracuseVal (syracuseIter 17 x₁) = 2 := by
            rw [hx1_shift, show (17 : ℕ) + 17 = 34 by rfl, hcyc]; exact h02
          have hx1_v16 : syracuseVal (syracuseIter 16 x₁) = 1 := by
            rw [hx1_shift, show (16 : ℕ) + 17 = 33 by rfl]; exact h33_1
          have hx1_v33 : syracuseVal (syracuseIter 33 x₁) = 2 := by
            rw [hx1_shift, show (33 : ℕ) + 17 = 16 + 34 by rfl, m48_iter_periodic hcyc]; exact h16_2
          exact kill_oriented x₁ hx1_odd hx1_gt hx1_cyc hx1_b0 hx1_b1 hx1_ne hx1_12 hx1_no
            h171 hx1_v17 hx1_v16 hx1_v33
  have hm_cases' : m ≤ 30 → m = 22 ∨ m = 27 ∨ m = 29 := by
    intro hm30
    rcases hm_cases hm30 with rfl | h | h | h
    · exact False.elim (hne17 rfl)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  refine ⟨?_, hm_cases'⟩
  by_contra hlt
  have := hm_cases' (by omega)
  omega

/-- Direct amplitude corollary: ANY nontrivial balanced-half odd `3x + 1` cycle (`K = 2 * m`)
with `4 * x_max + 5 < 9 * x_min` satisfies `22 ≤ m` (`44 ≤ K`) AND
`m ≤ 30 → m ∈ {22, 27, 29}`! -/
theorem balanced_half_amp_lt_nine_fourths_kills_K_le_42 {m r n₀ x_min x_max : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hm : 1 ≤ m)
    (hcyc : syracuseIter (2 * m) n₀ = n₀)
    (hbal0 : (m48OrbitVals n₀ 0 m).sum = r)
    (hbal1 : (m48OrbitVals n₀ m m).sum = r)
    (hne : syracuseIter m n₀ ≠ n₀)
    (hmin : ∀ j, x_min ≤ syracuseIter j n₀)
    (hmax : ∀ j, syracuseIter j n₀ ≤ x_max)
    (hamp : 4 * x_max + 5 < 9 * x_min) :
    22 ≤ m ∧ (m ≤ 30 → m = 22 ∨ m = 27 ∨ m = 29) := by
  obtain ⟨h12, hno⟩ := amp_lt_nine_fourths_implies_no_one_one hodd hmin hmax hamp
  exact balanced_half_no_one_one_unconditional_kills_m_le_21_and_27_of_30
    hodd hgt hm hcyc hbal0 hbal1 hne h12 hno

end NoOneOneBalancedAnnihilations

/-!
## §3. Mandatory Double Brutal Falsification (`3x - 1` AND Primitive Positive `ℤ_{(2)}` Cycles)
-/

section DoubleFalsification

/-- **Brutal Falsification #1 (`3x - 1` Sign-Flipped Peak Obstruction)**:
both primitive `3x - 1` cycles `{5, 7}` (`K = 2`) and `{17, 25, 37, 55, 41, 61, 91}` (`K = 7`)
violate `3x + 1`'s forced residues and sign-flip every local peak to `5 mod 8 → 7 mod 12`
(instead of `3 mod 8 → 5 mod 12`):
- `{5, 7}` completely avoids `3 mod 8` and `5 mod 12`!
- All three peaks `{5 → 7, 37 → 55, 61 → 91}` satisfy `x % 8 = 5 ∧ y % 12 = 7`! -/
theorem falsification_three_x_minus_one_sign_flipped_peaks :
    -- 3x - 1 cycle {5, 7} (K = 2, v = [1, 2]):
    (2 ^ 1 * 7 = 3 * 5 - 1 ∧ 2 ^ 2 * 5 = 3 * 7 - 1 ∧
     5 % 8 = 5 ∧ 7 % 8 = 7 ∧ 5 % 12 = 5 ∧ 7 % 12 = 7 ∧
     (∀ x ∈ ([5, 7] : List ℕ), x % 8 ≠ 3)) ∧
    -- 3x - 1 cycle {17, 25, 37, 55, 41, 61, 91} (K = 7): peaks 37→55 and 61→91 sign-flip!
    (2 ^ 1 * 25 = 3 * 17 - 1 ∧ 2 ^ 1 * 37 = 3 * 25 - 1 ∧
     2 ^ 1 * 55 = 3 * 37 - 1 ∧ 2 ^ 2 * 41 = 3 * 55 - 1 ∧
     2 ^ 1 * 61 = 3 * 41 - 1 ∧ 2 ^ 1 * 91 = 3 * 61 - 1 ∧
     2 ^ 4 * 17 = 3 * 91 - 1 ∧
     37 % 8 = 5 ∧ 55 % 12 = 7 ∧ 61 % 8 = 5 ∧ 91 % 12 = 7) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide⟩⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> decide

/-- **Brutal Falsification #2 (Primitive Positive `ℤ_{(2)}` `3x + 1` Peak/Valley Witness)**:
the `K = 3, v = (1, 1, 3)` rational cycle `(19/5, 31/5, 49/5)` (`D = 5`, `5^{-1} ≡ 29 mod 48`)
obeys the EXACT Branch-2 Mod-`48`/`24` Peak Lock (`31/5 ≡ 35 mod 48 → 49/5 ≡ 5 mod 24`) and
Odd-Drop Mod-`12` Valley Lock (`19/5 ≡ 11 mod 12`) while escaping `ℕ`! -/
theorem falsification_z2_mod48_peak_valley_witness :
    IsValidRatCycle 5 [19, 31, 49] [1, 1, 3] ∧
    (31 * 29) % 48 = 35 ∧ (49 * 29) % 24 = 5 ∧ (19 * 29) % 12 = 11 ∧ (5 * 29) % 48 = 1 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, ?_,
    ⟨0, by decide, rfl⟩, ⟨2, by decide, by decide⟩⟩,
    by decide, by decide, by decide, by decide⟩
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i <;> decide

/-- Executable verifier for a primitive positive `ℤ_{(2)}` `no-(1, 1)` balanced-half `3x + 1` cycle
defined by two `m`-step valuation halves `v1, v2`, denominator `D_red`, and reduced half-endpoints
`num0, numm`. -/
def checkZ2NoOneOneBalancedHalf (v1 v2 : List ℕ) (D_red num0 numm : ℕ) : Bool :=
  let v := v1 ++ v2
  let m := v1.length
  let r := v1.sum
  let K := v.length
  (1 ≤ m) && (v2.length == m) && (v2.sum == r) &&
  (0 < D_red) && (D_red % 2 == 1) && (D_red % 3 != 0) &&
  (num0 != numm) && (Nat.gcd num0 D_red == 1) &&
  -- Cyclic {1, 2} and no-(1, 1):
  ((List.range K).all fun i =>
    let vi := v.getD i 0
    let vn := v.getD ((i + 1) % K) 0
    (vi == 1 || vi == 2) && !(vi == 1 && vn == 1)) &&
  -- Exact rational 3x + 1 step recurrence returning to num0 after K steps and hitting numm at m:
  let stepAll := v.foldl (fun (acc : Bool × ℕ) vi =>
    let (ok, cur) := acc
    let rhs := 3 * cur + D_red
    let d := 2 ^ vi
    let nxt := rhs / d
    (ok && (rhs % d == 0) && (nxt % 2 == 1), nxt)) (true, num0)
  let stepHalf := v1.foldl (fun (acc : Bool × ℕ) vi =>
    let (ok, cur) := acc
    let rhs := 3 * cur + D_red
    let d := 2 ^ vi
    let nxt := rhs / d
    (ok && (rhs % d == 0) && (nxt % 2 == 1), nxt)) (true, num0)
  stepAll.1 && (stepAll.2 == num0) && stepHalf.1 && (stepHalf.2 == numm)

/-- **Brutal Falsification #3 (FOUR Explicit Primitive Positive `ℤ_{(2)}` `no-(1, 1)` Balanced-Half
`3x + 1` Cycles at `m ∈ {5, 8, 11, 17}`, i.e., `K ∈ {10, 16, 22, 34}`!)**:
all four lie strictly INSIDE the annihilated `ℕ` regime `m ≤ 21` (`K ≤ 42`) — proving that our
Part-A × Part-B annihilations genuinely capture global `ℕ`-integrality (archimedean + `2`-adic +
`3`-adic combined) and NEVER over-claim against `ℤ_{(2)}` rational cycles! -/
theorem falsification_four_z2_no_one_one_balanced_half_cycles :
    -- (1) m = 5, r = 8, K = 10, S = 16, D = 6,487:
    checkZ2NoOneOneBalancedHalf [1, 2, 1, 2, 2] [2, 1, 2, 1, 2] 6487 185293 183967 = true ∧
    -- (2) m = 8, r = 13, K = 16, S = 26, D_red = 3,437,449 (2^26 - 3^16 = 7 * 3,437,449):
    checkZ2NoOneOneBalancedHalf
      [1, 2, 1, 2, 1, 2, 2, 2] [2, 2, 1, 2, 1, 2, 1, 2] 3437449 38799955 36676393 = true ∧
    -- (3) m = 11, r = 18, K = 22, S = 36, D = 37,338,417,127:
    checkZ2NoOneOneBalancedHalf
      [1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2] [2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2]
      37338417127 356213553277 309700644967 = true ∧
    -- (4) m = 17, r = 27, K = 34, S = 54, D = 1,337,216,809,815,415 (EXACT m = 17 threshold!):
    checkZ2NoOneOneBalancedHalf
      [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2]
      [2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2]
      1337216809815415 195952359863549101 192924854755724791 = true := by
  exact ⟨by decide, by decide, by decide, by decide⟩

end DoubleFalsification

/-!
## §4. Master Capstone Theorem
-/

/-- **Phase 25 Pillar 2 Wave 8 Master Capstone**:
bundles (1) the ALL-`K` 2-branch Mod-`48`/`24` Peak-Exit Lock, Mod-`12` Valley Parity Lock, and
Complete ALL-`(a, b)` `{2, 3}`-Smooth Forced-Residue Classification (`∀ M = 2^a · 3^b`);
(2) the exact closed-form `no-(1, 1)` `{1, 2}` block weight sandwich (`W_min`, `W_max`, spread
`2 (9^a - 8^a)(4^{c+1} - 3^{c+1})`), universal ALL-`d` entry+exit spread floor, ALL-`d`
annihilations through `m ≤ 16` (`26 / 30` through `m = 30`), AND the fused Part-A × Part-B
balanced-half annihilation of 100% of `m ≤ 21` (`K ≤ 42`, ZERO exceptions!) and `27 / 30` through
`m = 30` (`K ≤ 60`); and (3) full `3x - 1` + `ℤ_{(2)}` double falsification! -/
theorem mod48_peak_valley_two_three_smooth_classification_and_exact_no_one_one_all_d_master :
    -- (1) Complete ALL-(a, b) {2, 3}-smooth forced-residue classification + valid witness cycles:
    (IsValidRatCycle ratC1_D ratC1_xs ratC1_vs ∧
     IsValidRatCycle ratC2_D ratC2_xs ratC2_vs ∧
     IsValidRatCycle ratC3_D ratC3_xs ratC3_vs ∧
     (∀ a b u : ℕ, (2 ≤ b ∨ 4 ≤ a ∨ (3 ≤ a ∧ 1 ≤ b)) →
       let M := 2 ^ a * 3 ^ b
       (Nat.Coprime ratC1_D M ∧ RatCycleAvoidsMod M u ratC1_D ratC1_xs) ∨
       (Nat.Coprime ratC2_D M ∧ RatCycleAvoidsMod M u ratC2_D ratC2_xs) ∨
       (Nat.Coprime ratC3_D M ∧ RatCycleAvoidsMod M u ratC3_D ratC3_xs))) ∧
    -- (2) Exact ALL-K forced residues & peak/valley locks on every nontrivial odd 3x + 1 cycle:
    (∀ K n₀ : ℕ, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∃ j < K, syracuseIter j n₀ % 8 = 3) ∧
      (∃ j < K, syracuseIter j n₀ % 12 = 5) ∧
      (∃ j < K, syracuseIter j n₀ % 12 = 7 ∨ syracuseIter j n₀ % 12 = 11) ∧
      (∃ j < K, syracuseIter j n₀ % 48 = 11 ∨ syracuseIter j n₀ % 48 = 19 ∨
                syracuseIter j n₀ % 48 = 35 ∨ syracuseIter j n₀ % 48 = 43) ∧
      5 * syracuseExpSum K n₀ < 8 * K) ∧
    -- (3) ALL-d (∀ d ≥ 2) unconditional no-(1, 1) kills through m ≤ 16 & 26/30 through m = 30:
    (∀ d m r n₀ : ℕ, n₀ % 2 = 1 → 1 < n₀ → 2 ≤ d → 1 ≤ m →
      syracuseIter (d * m) n₀ = n₀ →
      (∀ j < d, (m48OrbitVals n₀ (j * m) m).sum = r) →
      (∃ j < d, syracuseIter (j * m) n₀ ≠ n₀) →
      (∀ j, syracuseVal (syracuseIter j n₀) ≤ 2) →
      (∀ j, syracuseVal (syracuseIter j n₀) = 1 → syracuseVal (syracuseIter (j + 1) n₀) = 2) →
      17 ≤ m ∧ (m ≤ 30 → m = 17 ∨ m = 22 ∨ m = 27 ∨ m = 29)) ∧
    -- (4) Balanced-half (d = 2) fused Part-A × Part-B 100% kill of m ≤ 21 (K ≤ 42) & 27/30 through m = 30:
    (∀ m r n₀ x_min x_max : ℕ, n₀ % 2 = 1 → 1 < n₀ → 1 ≤ m →
      syracuseIter (2 * m) n₀ = n₀ →
      (m48OrbitVals n₀ 0 m).sum = r →
      (m48OrbitVals n₀ m m).sum = r →
      syracuseIter m n₀ ≠ n₀ →
      (∀ j, x_min ≤ syracuseIter j n₀) →
      (∀ j, syracuseIter j n₀ ≤ x_max) →
      4 * x_max + 5 < 9 * x_min →
      22 ≤ m ∧ (m ≤ 30 → m = 22 ∨ m = 27 ∨ m = 29)) ∧
    -- (5) Full 3x - 1 + Z_(2) double falsification (including m = 5, 8, 11, 17 balanced halves!):
    (checkZ2NoOneOneBalancedHalf [1, 2, 1, 2, 2] [2, 1, 2, 1, 2] 6487 185293 183967 = true ∧
     checkZ2NoOneOneBalancedHalf
       [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2]
       [2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2]
       1337216809815415 195952359863549101 192924854755724791 = true ∧
     IsValidRatCycle 5 [19, 31, 49] [1, 1, 3]) := by
  refine ⟨⟨ratC1_valid, ratC2_valid, ratC3_valid,
      complete_two_three_smooth_forced_residue_classification.2⟩,
    ?_, ?_, ?_, ?_⟩
  · intro K n₀ hodd hgt hK hcyc
    have hf := all_K_forced_residues_mod_3_4_6_8_12_and_sets hodd hgt hK hcyc
    exact ⟨hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2,
      cycle_five_S_lt_eight_K_zero_sieve hodd hgt hK hcyc⟩
  · intro d m r n₀ hodd hgt hd hm hcyc hbal hnp h12 hno
    exact all_d_no_one_one_unconditional_kills_through_m30 hodd hgt hd hm hcyc hbal hnp h12 hno
  · intro m r n₀ x_min x_max hodd hgt hm hcyc hb0 hb1 hne hmin hmax hamp
    exact balanced_half_amp_lt_nine_fourths_kills_K_le_42
      hodd hgt hm hcyc hb0 hb1 hne hmin hmax hamp
  · exact ⟨falsification_four_z2_no_one_one_balanced_half_cycles.1,
      falsification_four_z2_no_one_one_balanced_half_cycles.2.2.2,
      falsification_z2_mod48_peak_valley_witness.1⟩

end ModFortyEightNoOneOneBalanced

end
