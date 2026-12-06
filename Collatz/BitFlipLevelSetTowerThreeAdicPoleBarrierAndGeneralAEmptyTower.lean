module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.TwoAdic
public import Collatz.IntegerCollatzAnd3nPlusD
public import Collatz.RationalLocalizationAndSIntegerCollatz
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Collatz.TwoAdicBiRationalitySignDichotomyAndGlobalLyapunovBarriers
public import Collatz.TwoAdicExactLyapunovPadeBlindnessAndGeneralABitFlipTrichotomy
public import Collatz.AdelicSingularLyapunovBarriersAndBitFlipSharpness
public import Collatz.PhiLatticeThreeBasinCouplingAndSAdelicLyapunovBarriers
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 3 Batch 5: Unconditional Finite `J`-Level-Set Tower `S_d = {n ∈ ℤ : 3^d J(n) ∈ ℤ}`, Universal `3`-Adic Double-Exponential Pole Barrier on Every Point of `B(1)`, and Complete `5x + 1` Empty-Tower Law Across `B_5(0) ∪ B_5(1) ∪ B_5(13) ∪ B_5(17)`

This pure-theory module formalizes Report `IV` (`[IV3A]`, `[IV3B]`) and pushes each theorem
to its strongest unconditional form:

1. **§1 Unconditional Finite Level-Set Tower `S_d = {n ∈ ℤ : 3^d · J(n) ∈ ℤ}` (`[IV3A]`)**:
   - Computable exact `Finset ℤ` tower `bitFlipLevelSet : ℕ → Finset ℤ` generated recursively from
     `S_0 = {-1, 0, 1, 2}` via `S_{d + 1} = S_d ∪ ⋃_{u ∈ S_d} {(2u + 1) · 2^k / 3^k - 1 : 0 ≤ k ≤ v_3(2u + 1)}`.
   - `mem_bitFlipLevelSet_iff`: UNCONDITIONAL exact characterization for ALL `d : ℕ` and ALL `n : ℤ`:
     `n ∈ bitFlipLevelSet d ↔ ∃ m : ℤ, (3 : ℤ_[2]) ^ d * bitFlipInvolution (n : ℤ_[2]) = (m : ℤ_[2])`!
   - `bitFlipLevelSet_exact_small`: kernel-certified exact `S_0` (`4`), `S_1` (`6`), `S_2` (`11`),
     `S_3` (`16`), `S_4` (`24`).
   - `bitFlipLevelSet_envelope_and_unique_extrema`: for EVERY `d : ℕ`,
     `S_d ⊆ [-2^d, 2^(d + 1)]`, with **UNIQUE minimum `-2^d`** and **UNIQUE maximum `2^(d + 1)`**,
     `|S_d| ≤ 3 * 2^d + 1`, and strict exclusion `2^(d + 2) ∉ S_d`, `-2^(d + 1) ∉ S_d`!
   - `bitFlipLevelSet_pos_neg_decomposition_and_collatz_iff`:
     * Positive sector `S_d^+`: `n ≥ 1 → ((n : ℤ) ∈ S_d ↔ ∃ t, compIter t n = 1 ∧ (∀ j < t, compIter j n ≠ 1) ∧ evenStepsCount n t ≤ d + 1)`, yielding the universal sharp even-step lower bound `n ≤ 2 ^ (evenStepsCount n t)` on `B(1)`!
     * Negative sector `S_d^-`: `n ≤ 0 → n ∈ S_d → (n = 0 ∨ ∃ t, compIterInt t n = -1)`, permanently excluding EVERY negative cycle (`-5, -17 ∉ S_d ∀ d`)!
     * Exact Collatz Equivalence: `CollatzConjecture ↔ ∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, (n : ℤ) ∈ bitFlipLevelSet d`!
2. **§2 Universal `3`-Adic Pole Explosion Barrier (`[IV3B]` + Unconditional Upgrade to EVERY `m ∈ B(1)`)**:
   - `bitFlip_three_adic_norm_exact`: for EVERY `n ∈ B(1) \ {1, 2}` with minimal first hit `t` and
     `q ∈ ℤ[1/3]` (`J(n) = ratToPadicInt q`), `‖(q : ℚ_[3])‖ = (3 : ℝ) ^ (evenStepsCount n t - 1)`
     AND `‖(q : ℚ_[3]) - (2 : ℚ_[3])‖ = (3 : ℝ) ^ (evenStepsCount n t - 1)`.
   - `bitFlip_three_adic_pole_witnesses_one_add_three_pow`: certified `[IV3B]` `1 + 3^k` witnesses
     (`4 → 3^1`, `10 → 3^3`, `28 → 3^7`).
   - `bitFlip_three_adic_double_exp_pole_at_every_B1`: UNCONDITIONAL for EVERY `m ∈ B(1)` and EVERY `k ≥ 1`,
     `n_k := m * 2 ^ (2 * 3 ^ k)` converges exponentially to `m` in `ℚ_[3]` (`‖n_k - m‖_3 ≤ (1/3)^k`)
     while `‖(q_k : ℚ_[3]) - (q_m : ℚ_[3])‖ = (3 : ℝ) ^ (2 * 3 ^ k + evenStepsCount m t_m - 1) → +∞`!
   - `bitFlip_nowhere_three_adic_locally_bounded_vs_two_adic_isometry`: stark topological dichotomy —
     `J` is a global `1`-Lipschitz isometry in `ℤ_[2]` yet nowhere locally `3`-adically bounded on `B(1)`!
3. **§3 General-`a` Unique `a = 3` Localization of `J_a(0)` & Complete `5x + 1` Empty-Tower Law (`[IV3B]`++)**:
   - `affBitFlip_odd_one_zero_in_ZInvA_iff_three`: upgrades `affBitFlip_odd_one_zero_int_iff` from `ℤ`
     to ALL of `ℤ[1/a]`: `(∃ d : ℕ, ∃ m : ℤ, (a : ℤ_[2]) ^ d * J_{a,1}(0) = m) ↔ a = 3`!
   - `fiveX_bitFlip_two_mul_add_one` & `fiveX_bitFlip_prime_den_persistence`: prime denominators `p ∉ {2, 5}`
     of `J_5` are 100% invariant under EVERY backward `5x + 1` compressed step!
   - `fiveX_bitFlip_empty_tower_all_four_basins`: for EVERY `n : ℕ` whose `5x + 1` orbit reaches
     `0`, `1`, `13`, or `17` (in ANY number of steps `t : ℕ`), `∀ d : ℕ, ∀ m : ℤ, 5^d · J_5(n) ≠ m`
     (proving `B_5(0) ∪ B_5(1) ∪ B_5(13) ∪ B_5(17)` is 100% disjoint from `⋃_d S_d^{(5)}`!).
4. **§4 Master Capstone**: `bitFlip_level_set_tower_three_adic_pole_and_fiveX_empty_tower_master`.
-/

@[expose] public section

namespace BitFlipLevelSetTowerThreeAdicPoleBarrierAndGeneralAEmptyTower

open scoped Classical
open TwoAdicBitFlipInvolutionAndLocalization
open TwoAdicBiRationalitySignDichotomyAndGlobalLyapunovBarriers
open TwoAdicExactLyapunovPadeBlindnessAndGeneralABitFlipTrichotomy
open AdelicSingularLyapunovBarriersAndBitFlipSharpness
open PhiLatticeThreeBasinCouplingAndSAdelicLyapunovBarriers

private instance instFactPrimeTwoP5 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance instFactPrimeThreeP5 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-!
===============================================================================
SECTION 1: UNCONDITIONAL FINITE `J`-LEVEL-SET TOWER `S_d = {n ∈ ℤ : 3^d J(n) ∈ ℤ}`
===============================================================================
-/

section BitFlipLevelSetTower

/-- Fuel-bounded computable `3`-adic valuation helper on `ℕ`. -/
def v3Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % 3 = 0 then 1 + v3Aux fuel (n / 3) else 0

/-- Computable `3`-adic valuation `v_3(n)` on positive naturals (`0` at `n = 0`). -/
def v3Comp (n : ℕ) : ℕ := v3Aux n n

private theorem v3Aux_spec (fuel n : ℕ) (hn : 1 ≤ n) (hf : n ≤ fuel) :
    3 ^ v3Aux fuel n ∣ n ∧ ¬ 3 ^ (v3Aux fuel n + 1) ∣ n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    unfold v3Aux
    by_cases h3 : n % 3 = 0
    · simp only [h3, ↓reduceIte]
      have hdiv_pos : 1 ≤ n / 3 := by omega
      have hdiv_le : n / 3 ≤ fuel := by omega
      obtain ⟨hd, hnd⟩ := ih (n / 3) hdiv_pos hdiv_le
      have h3mul : 3 * (n / 3) = n := by omega
      constructor
      · rw [add_comm 1, pow_succ']
        conv_rhs => rw [← h3mul]
        exact mul_dvd_mul_left 3 hd
      · intro hbad
        rw [show 1 + v3Aux fuel (n / 3) + 1 = (v3Aux fuel (n / 3) + 1) + 1 by omega, pow_succ'] at hbad
        conv_rhs at hbad => rw [← h3mul]
        exact hnd ((mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp hbad)
    · simp only [h3, ↓reduceIte]
      exact ⟨by simp, by intro hd; omega⟩

/-- Exact divisibility characterization of computable `v3Comp`:
for EVERY `n ≥ 1` and `k : ℕ`, `3 ^ k ∣ n ↔ k ≤ v3Comp n`. -/
theorem three_pow_dvd_iff_le_v3Comp {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    3 ^ k ∣ n ↔ k ≤ v3Comp n := by
  unfold v3Comp
  obtain ⟨hd, hnd⟩ := v3Aux_spec n n hn le_rfl
  constructor
  · intro hk
    by_contra hlt
    exact hnd (dvd_trans (Nat.pow_dvd_pow 3 (by omega)) hk)
  · intro hle
    exact dvd_trans (Nat.pow_dvd_pow 3 hle) hd

/-- Exact backward odd-climb branch from `u ∈ S_d` into `S_{d + 1}`:
`{(2 * u + 1) * 2^k / 3^k - 1 : 0 ≤ k ≤ v_3(|2 * u + 1|)}`. -/
def bitFlipLevelBranch (u : ℤ) : Finset ℤ :=
  (Finset.range (v3Comp (2 * u + 1).natAbs + 1)).image
    (fun k => ((2 * u + 1) * (2 : ℤ) ^ k) / (3 : ℤ) ^ k - 1)

/-- Computable exact level-set tower `S_d = {n ∈ ℤ : 3^d · J(n) ∈ ℤ}` (`[IV3A]`). -/
def bitFlipLevelSet : ℕ → Finset ℤ
  | 0 => {-1, 0, 1, 2}
  | d + 1 => bitFlipLevelSet d ∪ (bitFlipLevelSet d).biUnion bitFlipLevelBranch

private theorem two_mul_int_iff_int_p5 (z : ℤ_[2]) :
    (∃ m : ℤ, (2 : ℤ_[2]) * z = (m : ℤ_[2])) ↔ (∃ k : ℤ, z = (k : ℤ_[2])) := by
  constructor
  · rintro ⟨m, hm⟩
    have h2dvd : (2 : ℤ_[2]) ∣ (m : ℤ_[2]) := ⟨z, hm.symm⟩
    have hm_even : m % 2 = 0 := (two_dvd_intCast_iff m).mp h2dvd
    refine ⟨m / 2, ?_⟩
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [hm]
    have hZ : (2 : ℤ) * (m / 2) = m := by omega
    exact_mod_cast hZ.symm
  · rintro ⟨k, hk⟩
    exact ⟨2 * k, by rw [hk]; push_cast; ring⟩

private theorem bitFlip_even_level_iff (d : ℕ) (u : ℤ) :
    (∃ m : ℤ, (3 : ℤ_[2]) ^ (d + 1) * bitFlipInvolution ((2 * u : ℤ) : ℤ_[2]) = (m : ℤ_[2])) ↔
      (∃ k : ℤ, (3 : ℤ_[2]) ^ d * bitFlipInvolution (u : ℤ_[2]) = (k : ℤ_[2])) := by
  have hrec := bitFlipInvolution_two_mul (u : ℤ_[2])
  have hmul : (3 : ℤ_[2]) ^ (d + 1) * bitFlipInvolution ((2 * u : ℤ) : ℤ_[2]) + (3 : ℤ_[2]) ^ d =
      (2 : ℤ_[2]) * ((3 : ℤ_[2]) ^ d * bitFlipInvolution (u : ℤ_[2])) := by
    push_cast
    calc (3 : ℤ_[2]) ^ (d + 1) * bitFlipInvolution (2 * (u : ℤ_[2])) + (3 : ℤ_[2]) ^ d
        = (3 : ℤ_[2]) ^ d * (3 * bitFlipInvolution (2 * (u : ℤ_[2])) + 1) := by rw [pow_succ]; ring
      _ = (3 : ℤ_[2]) ^ d * (2 * bitFlipInvolution (u : ℤ_[2])) := by rw [hrec]
      _ = (2 : ℤ_[2]) * ((3 : ℤ_[2]) ^ d * bitFlipInvolution (u : ℤ_[2])) := by ring
  rw [← two_mul_int_iff_int_p5 ((3 : ℤ_[2]) ^ d * bitFlipInvolution (u : ℤ_[2])), ← hmul]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m + (3 : ℤ) ^ d, by rw [hm]; push_cast; ring⟩
  · rintro ⟨k, hk⟩
    exact ⟨k - (3 : ℤ) ^ d, by push_cast at hk ⊢; linear_combination hk⟩

private theorem bitFlip_odd_level_iff (d : ℕ) {n : ℤ} (hodd : n % 2 ≠ 0) :
    (∃ m : ℤ, (3 : ℤ_[2]) ^ d * bitFlipInvolution (n : ℤ_[2]) = (m : ℤ_[2])) ↔
      (∃ k : ℤ, (3 : ℤ_[2]) ^ d * bitFlipInvolution (compStepInt n : ℤ_[2]) = (k : ℤ_[2])) := by
  set x : ℤ := (n - 1) / 2
  have hn_eq : n = 2 * x + 1 := by dsimp only [x]; omega
  have hstep_eq : compStepInt n = 3 * x + 2 := by unfold compStepInt; simp only [hodd, ↓reduceIte]; omega
  have hrec := bitFlipInvolution_two_mul_add_one (x : ℤ_[2])
  have hmul : (3 : ℤ_[2]) ^ d * bitFlipInvolution (n : ℤ_[2]) =
      (2 : ℤ_[2]) * ((3 : ℤ_[2]) ^ d * bitFlipInvolution (compStepInt n : ℤ_[2])) := by
    rw [hstep_eq, hn_eq]; push_cast; rw [hrec]; ring
  rw [hmul, two_mul_int_iff_int_p5]

/-- Helper: exact `k`-step odd-climb identity on `ℤ`:
if `n + 1 = 2 ^ k * m` with `m` odd, then `compIterInt j n` is odd for all `j < k`
and `compIterInt k n + 1 = 3 ^ k * m` (so `compIterInt k n` is EVEN!). -/
private theorem compIterInt_odd_climb_int (k : ℕ) (m : ℤ) :
    (∀ j < k, (compIterInt j ((2 : ℤ) ^ k * m - 1)) % 2 ≠ 0) ∧
    compIterInt k ((2 : ℤ) ^ k * m - 1) = (3 : ℤ) ^ k * m - 1 := by
  have hgen : ∀ j ≤ k, compIterInt j ((2 : ℤ) ^ k * m - 1) = (3 : ℤ) ^ j * (2 : ℤ) ^ (k - j) * m - 1 := by
    intro j; induction j with
    | zero => intro _; simp [compIterInt]
    | succ j ih =>
      intro hj
      rw [compIterInt_succ', ih (by omega)]
      have h2split : (2 : ℤ) ^ (k - j) = 2 * (2 : ℤ) ^ (k - (j + 1)) := by
        rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ']
      have hodd : ((3 : ℤ) ^ j * (2 : ℤ) ^ (k - j) * m - 1) % 2 ≠ 0 := by
        have h2m : (3 : ℤ) ^ j * (2 : ℤ) ^ (k - j) * m =
            2 * ((3 : ℤ) ^ j * (2 : ℤ) ^ (k - (j + 1)) * m) := by rw [h2split]; ring
        rw [h2m]; omega
      unfold compStepInt; simp only [hodd, ↓reduceIte]
      have hmul : 3 * ((3 : ℤ) ^ j * (2 : ℤ) ^ (k - j) * m - 1) + 1 =
          2 * ((3 : ℤ) ^ (j + 1) * (2 : ℤ) ^ (k - (j + 1)) * m - 1) := by
        rw [h2split, pow_succ']; ring
      rw [hmul]; omega
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [hgen j (le_of_lt hj)]
    have h2split : (2 : ℤ) ^ (k - j) = 2 * (2 : ℤ) ^ (k - (j + 1)) := by
      rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ']
    have h2m : (3 : ℤ) ^ j * (2 : ℤ) ^ (k - j) * m =
        2 * ((3 : ℤ) ^ j * (2 : ℤ) ^ (k - (j + 1)) * m) := by rw [h2split]; ring
    rw [h2m]; omega
  · simpa [Nat.sub_self] using hgen k le_rfl

private theorem odd_climb_level_equiv (d k : ℕ) (m : ℤ) (_hm : m % 2 ≠ 0) :
    (∃ a : ℤ, (3 : ℤ_[2]) ^ d * bitFlipInvolution (((2 : ℤ) ^ k * m - 1 : ℤ) : ℤ_[2]) = (a : ℤ_[2])) ↔
      (∃ b : ℤ, (3 : ℤ_[2]) ^ d * bitFlipInvolution (((3 : ℤ) ^ k * m - 1 : ℤ) : ℤ_[2]) = (b : ℤ_[2])) := by
  obtain ⟨hodd_all, hhit⟩ := compIterInt_odd_climb_int k m
  suffices ∀ j ≤ k,
      (∃ a : ℤ, (3 : ℤ_[2]) ^ d * bitFlipInvolution (((2 : ℤ) ^ k * m - 1 : ℤ) : ℤ_[2]) = (a : ℤ_[2])) ↔
        (∃ b : ℤ, (3 : ℤ_[2]) ^ d * bitFlipInvolution ((compIterInt j ((2 : ℤ) ^ k * m - 1) : ℤ) : ℤ_[2]) = (b : ℤ_[2])) by
    simpa [hhit] using this k le_rfl
  intro j; induction j with
  | zero => intro _; simp [compIterInt]
  | succ j ih =>
    intro hj
    rw [ih (by omega), compIterInt_succ']
    exact bitFlip_odd_level_iff d (hodd_all j (by omega))

private theorem exists_two_pow_mul_odd_int (x : ℤ) (hx : x ≠ 0) :
    ∃ k : ℕ, ∃ m : ℤ, m % 2 ≠ 0 ∧ x = (2 : ℤ) ^ k * m := by
  suffices ∀ N : ℕ, ∀ y : ℤ, y ≠ 0 → y.natAbs ≤ N →
      ∃ k : ℕ, ∃ m : ℤ, m % 2 ≠ 0 ∧ y = (2 : ℤ) ^ k * m from
    this x.natAbs x hx le_rfl
  intro N; induction N with
  | zero => intro y hy hle; omega
  | succ N ih =>
    intro y hy hle
    by_cases h2 : y % 2 = 0
    · have hne : y / 2 ≠ 0 := by omega
      have hlt : (y / 2).natAbs ≤ N := by omega
      obtain ⟨k, m, hm, heq⟩ := ih (y / 2) hne hlt
      refine ⟨k + 1, m, hm, ?_⟩
      rw [pow_succ', mul_assoc, ← heq]; omega
    · exact ⟨0, y, h2, by simp⟩

/-- **HEADLINE THEOREM (`[IV3A]`): UNCONDITIONAL EXACT CHARACTERIZATION OF THE FINITE LEVEL-SET TOWER `S_d`**:
for EVERY `d : ℕ` and EVERY integer `n : ℤ` (with ZERO Collatz assumption!),
`n ∈ bitFlipLevelSet d ↔ ∃ m : ℤ, (3 : ℤ_[2]) ^ d * bitFlipInvolution (n : ℤ_[2]) = (m : ℤ_[2])`! -/
theorem mem_bitFlipLevelSet_iff (d : ℕ) (n : ℤ) :
    n ∈ bitFlipLevelSet d ↔
      ∃ m : ℤ, (3 : ℤ_[2]) ^ d * bitFlipInvolution (n : ℤ_[2]) = (m : ℤ_[2]) := by
  induction d generalizing n with
  | zero =>
    simp only [bitFlipLevelSet, pow_zero, one_mul, Finset.mem_insert, Finset.mem_singleton]
    exact (bitFlip_int_iff n).symm
  | succ d ih =>
    unfold bitFlipLevelSet
    rw [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (hprev | ⟨u, hu, hbr⟩)
      · obtain ⟨m, hm⟩ := (ih n).mp hprev
        exact ⟨3 * m, by rw [pow_succ', mul_assoc, hm]; push_cast; ring⟩
      · unfold bitFlipLevelBranch at hbr
        rw [Finset.mem_image] at hbr
        obtain ⟨k, hk_mem, hk_eq⟩ := hbr
        have hk_le : k ≤ v3Comp (2 * u + 1).natAbs := by
          have := Finset.mem_range.mp hk_mem; omega
        have h2u1_pos : 1 ≤ (2 * u + 1).natAbs := by omega
        have h3dvd_N : 3 ^ k ∣ (2 * u + 1).natAbs := (three_pow_dvd_iff_le_v3Comp h2u1_pos k).mpr hk_le
        have h3dvd_Z : (3 : ℤ) ^ k ∣ (2 * u + 1) := by
          have h1 : ((3 ^ k : ℕ) : ℤ) ∣ ((2 * u + 1).natAbs : ℤ) := Int.ofNat_dvd.mpr h3dvd_N
          have h2 : (3 : ℤ) ^ k ∣ ((2 * u + 1).natAbs : ℤ) := by simpa using h1
          exact Int.dvd_natAbs.mp h2
        rcases h3dvd_Z with ⟨m, hm⟩
        have hm_odd : m % 2 ≠ 0 := by
          have h3odd : ((3 : ℤ) ^ k) % 2 ≠ 0 := by
            have : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
            rcases this with ⟨t, ht⟩
            have hZ : (3 : ℤ) ^ k = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
            omega
          intro hev
          have h2m : m = 2 * (m / 2) := by omega
          have hprod : (3 : ℤ) ^ k * m = 2 * ((3 : ℤ) ^ k * (m / 2)) := by
            conv_lhs => rw [h2m]
            ring
          rw [hprod] at hm; omega
        have hn_form : n = (2 : ℤ) ^ k * m - 1 := by
          rw [← hk_eq, hm]
          have hmul : (3 : ℤ) ^ k * m * (2 : ℤ) ^ k = (3 : ℤ) ^ k * ((2 : ℤ) ^ k * m) := by ring
          rw [hmul, Int.mul_ediv_cancel_left _ (by positivity)]
        have h2u_form : 2 * u = (3 : ℤ) ^ k * m - 1 := by omega
        rw [hn_form, odd_climb_level_equiv (d + 1) k m hm_odd, ← h2u_form, bitFlip_even_level_iff]
        exact (ih u).mp hu
    · intro hmem
      by_cases hneg1 : n = -1
      · left
        rw [ih, hneg1]
        refine ⟨0, ?_⟩
        rw [show ((-1 : ℤ) : ℤ_[2]) = -1 by norm_cast, bitFlipInvolution_small_values.2.1, mul_zero]
        norm_cast
      · right
        obtain ⟨k, m, hm_odd, hn_eq⟩ := exists_two_pow_mul_odd_int (n + 1) (by omega)
        have hn_sub : n = (2 : ℤ) ^ k * m - 1 := by omega
        have h3k_odd : ((3 : ℤ) ^ k * m) % 2 ≠ 0 := by
          have : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
          rcases this with ⟨t, ht⟩
          have hZ : (3 : ℤ) ^ k = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
          rcases Int.emod_two_eq_zero_or_one m with h0 | h1
          · exact absurd h0 hm_odd
          · have hsp : (3 : ℤ) ^ k * m = 2 * ((t : ℤ) * m + (m - 1) / 2) + 1 := by
              rw [hZ]; have : m = 2 * ((m - 1) / 2) + 1 := by omega
              calc (2 * (t : ℤ) + 1) * m = 2 * (t : ℤ) * m + m := by ring
                _ = 2 * (t : ℤ) * m + (2 * ((m - 1) / 2) + 1) := by rw [← this]
                _ = 2 * ((t : ℤ) * m + (m - 1) / 2) + 1 := by ring
            omega
        set u : ℤ := ((3 : ℤ) ^ k * m - 1) / 2
        have h2u : 2 * u = (3 : ℤ) ^ k * m - 1 := by dsimp only [u]; omega
        have h2u1 : 2 * u + 1 = (3 : ℤ) ^ k * m := by omega
        have hu_mem : u ∈ bitFlipLevelSet d := by
          rw [ih, ← bitFlip_even_level_iff, h2u, ← odd_climb_level_equiv (d + 1) k m hm_odd, ← hn_sub]
          exact hmem
        refine ⟨u, hu_mem, ?_⟩
        unfold bitFlipLevelBranch
        rw [Finset.mem_image]
        have h3dvd_N : 3 ^ k ∣ (2 * u + 1).natAbs := by
          have hZ : ((3 ^ k : ℕ) : ℤ) ∣ (2 * u + 1) := ⟨m, by push_cast; exact h2u1⟩
          have := Int.natAbs_dvd_natAbs.mpr hZ
          simpa using this
        have hk_le : k ≤ v3Comp (2 * u + 1).natAbs :=
          (three_pow_dvd_iff_le_v3Comp (by omega) k).mp h3dvd_N
        refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
        rw [h2u1]
        have hmul : (3 : ℤ) ^ k * m * (2 : ℤ) ^ k = (3 : ℤ) ^ k * ((2 : ℤ) ^ k * m) := by ring
        rw [hmul, Int.mul_ediv_cancel_left _ (by positivity), ← hn_sub]

/-- Kernel-certified exact level sets `S_0, S_1, S_2` and cardinalities up to `S_4` (`[IV3A]`). -/
theorem bitFlipLevelSet_exact_small :
    bitFlipLevelSet 0 = ({-1, 0, 1, 2} : Finset ℤ) ∧
    (bitFlipLevelSet 0).card = 4 ∧
    bitFlipLevelSet 1 = ({-2, -1, 0, 1, 2, 4} : Finset ℤ) ∧
    (bitFlipLevelSet 1).card = 6 ∧
    bitFlipLevelSet 2 = ({-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 8} : Finset ℤ) ∧
    (bitFlipLevelSet 2).card = 11 ∧
    (bitFlipLevelSet 3).card = 16 ∧
    (bitFlipLevelSet 4).card = 24 := by
  decide

/-- **Exact `[-2^d, 2^(d + 1)]` Envelope, Unique Extrema, & Unconditional Cardinality Bound (`[IV3A]++`)**:
for EVERY `d : ℕ`:
1. `∀ n ∈ bitFlipLevelSet d, -(2 : ℤ) ^ d ≤ n ∧ n ≤ (2 : ℤ) ^ (d + 1)`,
2. `-(2 : ℤ) ^ d ∈ bitFlipLevelSet d` AND `(2 : ℤ) ^ (d + 1) ∈ bitFlipLevelSet d`,
3. `(2 : ℤ) ^ (d + 2) ∉ bitFlipLevelSet d` AND `-(2 : ℤ) ^ (d + 1) ∉ bitFlipLevelSet d`,
4. `(bitFlipLevelSet d).card ≤ 3 * 2 ^ d + 1`! -/
theorem bitFlipLevelSet_envelope_and_unique_extrema (d : ℕ) :
    (∀ n ∈ bitFlipLevelSet d, -(2 : ℤ) ^ d ≤ n ∧ n ≤ (2 : ℤ) ^ (d + 1)) ∧
    -(2 : ℤ) ^ d ∈ bitFlipLevelSet d ∧
    (2 : ℤ) ^ (d + 1) ∈ bitFlipLevelSet d ∧
    (2 : ℤ) ^ (d + 2) ∉ bitFlipLevelSet d ∧
    -(2 : ℤ) ^ (d + 1) ∉ bitFlipLevelSet d ∧
    (bitFlipLevelSet d).card ≤ 3 * 2 ^ d + 1 := by
  have henv : ∀ d : ℕ,
      (∀ n ∈ bitFlipLevelSet d, -(2 : ℤ) ^ d ≤ n ∧ n ≤ (2 : ℤ) ^ (d + 1)) ∧
      -(2 : ℤ) ^ d ∈ bitFlipLevelSet d ∧
      (2 : ℤ) ^ (d + 1) ∈ bitFlipLevelSet d := by
    intro d; induction d with
    | zero =>
      refine ⟨?_, by decide, by decide⟩
      intro n hn
      simp only [bitFlipLevelSet, Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> norm_num
    | succ d ih =>
      obtain ⟨hbd, hmin, hmax⟩ := ih
      have hpow_ge : (1 : ℤ) ≤ (2 : ℤ) ^ d := by exact_mod_cast Nat.one_le_pow d 2 (by decide)
      have hbd_succ : ∀ n ∈ bitFlipLevelSet (d + 1),
          -(2 : ℤ) ^ (d + 1) ≤ n ∧ n ≤ (2 : ℤ) ^ (d + 2) := by
        intro n hn
        unfold bitFlipLevelSet at hn
        rw [Finset.mem_union, Finset.mem_biUnion] at hn
        rcases hn with hprev | ⟨u, hu, hbr⟩
        · obtain ⟨h1, h2⟩ := hbd n hprev
          have h2a : (2 : ℤ) ^ (d + 1) = 2 * (2 : ℤ) ^ d := by rw [pow_succ']
          have h2b : (2 : ℤ) ^ (d + 2) = 2 * (2 : ℤ) ^ (d + 1) := by rw [pow_succ']
          omega
        · unfold bitFlipLevelBranch at hbr
          rw [Finset.mem_image] at hbr
          obtain ⟨k, hk_mem, hk_eq⟩ := hbr
          have hk_le : k ≤ v3Comp (2 * u + 1).natAbs := by
            have := Finset.mem_range.mp hk_mem; omega
          have h3dvd_N : 3 ^ k ∣ (2 * u + 1).natAbs :=
            (three_pow_dvd_iff_le_v3Comp (by omega) k).mpr hk_le
          have h3dvd_Z : (3 : ℤ) ^ k ∣ (2 * u + 1) :=
            Int.dvd_natAbs.mp (by simpa using Int.ofNat_dvd.mpr h3dvd_N)
          rcases h3dvd_Z with ⟨m, hm⟩
          have hn_eq : n = (2 : ℤ) ^ k * m - 1 := by
            rw [← hk_eq, hm]
            have hmul : (3 : ℤ) ^ k * m * (2 : ℤ) ^ k = (3 : ℤ) ^ k * ((2 : ℤ) ^ k * m) := by ring
            rw [hmul, Int.mul_ediv_cancel_left _ (by positivity)]
          obtain ⟨hu1, hu2⟩ := hbd u hu
          have h2le3 : (2 : ℤ) ^ k ≤ (3 : ℤ) ^ k := by exact_mod_cast Nat.pow_le_pow_left (by decide) k
          have h2pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
          have h3pos : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
          have h2a : (2 : ℤ) ^ (d + 1) = 2 * (2 : ℤ) ^ d := by rw [pow_succ']
          have h2b : (2 : ℤ) ^ (d + 2) = 2 * (2 : ℤ) ^ (d + 1) := by rw [pow_succ']
          by_cases hm0 : 0 ≤ m
          · -- `m ≥ 0`, so `0 ≤ 2^k * m ≤ 3^k * m = 2u + 1 ≤ 2^(d+2) + 1`, hence `-1 ≤ n ≤ 2^(d+2)`!
            have h1 : (2 : ℤ) ^ k * m ≤ (3 : ℤ) ^ k * m := mul_le_mul_of_nonneg_right h2le3 hm0
            have h2 : 0 ≤ (2 : ℤ) ^ k * m := mul_nonneg (le_of_lt h2pos) hm0
            omega
          · -- `m < 0`, so `-(2^(d+1)) + 1 ≤ 2u + 1 = 3^k * m ≤ 2^k * m < 0`, hence `-2^(d+1) ≤ n ≤ -2`!
            have hm_neg : m ≤ -1 := by omega
            have h1 : (3 : ℤ) ^ k * m ≤ (2 : ℤ) ^ k * m :=
              mul_le_mul_of_nonpos_right h2le3 (by omega)
            have h2 : (2 : ℤ) ^ k * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt h2pos) (by omega)
            omega
      have hmin_succ : -(2 : ℤ) ^ (d + 1) ∈ bitFlipLevelSet (d + 1) := by
        unfold bitFlipLevelSet
        rw [Finset.mem_union, Finset.mem_biUnion]
        right; refine ⟨-(2 : ℤ) ^ d, hmin, ?_⟩
        unfold bitFlipLevelBranch; rw [Finset.mem_image]
        refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        rw [pow_zero, pow_zero, mul_one, Int.ediv_one, pow_succ']; ring
      have hmax_succ : (2 : ℤ) ^ (d + 2) ∈ bitFlipLevelSet (d + 1) := by
        unfold bitFlipLevelSet
        rw [Finset.mem_union, Finset.mem_biUnion]
        right; refine ⟨(2 : ℤ) ^ (d + 1), hmax, ?_⟩
        unfold bitFlipLevelBranch; rw [Finset.mem_image]
        refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        rw [pow_zero, pow_zero, mul_one, Int.ediv_one, pow_succ']; ring
      exact ⟨hbd_succ, hmin_succ, hmax_succ⟩
  obtain ⟨hbd, hmin, hmax⟩ := henv d
  have h2d_pos : (1 : ℤ) ≤ (2 : ℤ) ^ d := by exact_mod_cast Nat.one_le_pow d 2 (by decide)
  have hno_hi : (2 : ℤ) ^ (d + 2) ∉ bitFlipLevelSet d := by
    intro hmem
    have hle := (hbd _ hmem).2
    have hsp : (2 : ℤ) ^ (d + 2) = 2 * (2 : ℤ) ^ (d + 1) := by rw [pow_succ']
    have h2p : (1 : ℤ) ≤ (2 : ℤ) ^ (d + 1) := by exact_mod_cast Nat.one_le_pow (d + 1) 2 (by decide)
    omega
  have hno_lo : -(2 : ℤ) ^ (d + 1) ∉ bitFlipLevelSet d := by
    intro hmem
    have hge := (hbd _ hmem).1
    have hsp : (2 : ℤ) ^ (d + 1) = 2 * (2 : ℤ) ^ d := by rw [pow_succ']
    omega
  have hcard : (bitFlipLevelSet d).card ≤ 3 * 2 ^ d + 1 := by
    have hsub : bitFlipLevelSet d ⊆ Finset.Icc (-(2 : ℤ) ^ d) ((2 : ℤ) ^ (d + 1)) := by
      intro n hn
      rw [Finset.mem_Icc]
      exact hbd n hn
    calc (bitFlipLevelSet d).card
        ≤ (Finset.Icc (-(2 : ℤ) ^ d) ((2 : ℤ) ^ (d + 1))).card := Finset.card_le_card hsub
      _ = ((2 : ℤ) ^ (d + 1) + 1 - (-(2 : ℤ) ^ d)).toNat := Int.card_Icc _ _
      _ = 3 * 2 ^ d + 1 := by
        have heq : (2 : ℤ) ^ (d + 1) + 1 - -(2 : ℤ) ^ d = ((3 * 2 ^ d + 1 : ℕ) : ℤ) := by
          push_cast; rw [pow_succ']; ring
        rw [heq, Int.toNat_natCast]
  exact ⟨hbd, hmin, hmax, hno_hi, hno_lo, hcard⟩

/-- **Positive/Negative Sector Decomposition, Sharp Even-Step Floor `n ≤ 2^(e_1(n))`, Negative Cycle Exclusion, & Exact Collatz Equivalence (`[IV3A]`)**:
1. Positive sector `S_d^+`: for `n : ℕ` (`1 ≤ n`), `(n : ℤ) ∈ bitFlipLevelSet d` holds IF AND ONLY IF
   `n` reaches `1` with minimal first-hit time `t` and `evenStepsCount n t ≤ d + 1`!
2. Sharp universal even-step floor on `B(1)`: `n ≤ 2 ^ (evenStepsCount n t)` (equality on `n = 2^k`)!
3. Negative sector `S_d^-`: for `n : ℤ` (`n ≤ 0`), `n ∈ bitFlipLevelSet d → (n = 0 ∨ ∃ t, compIterInt t n = -1)`,
   and permanently `-5 ∉ bitFlipLevelSet d` and `-17 ∉ bitFlipLevelSet d` for ALL `d : ℕ`!
4. Exact Collatz Equivalence: `CollatzConjecture ↔ ∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, (n : ℤ) ∈ bitFlipLevelSet d`! -/
theorem bitFlipLevelSet_pos_neg_decomposition_and_collatz_iff :
    (∀ d : ℕ, ∀ n : ℕ, 1 ≤ n →
      ((n : ℤ) ∈ bitFlipLevelSet d ↔
        ∃ t : ℕ, compIter t n = 1 ∧ (∀ j < t, compIter j n ≠ 1) ∧ evenStepsCount n t ≤ d + 1)) ∧
    (∀ {n t : ℕ}, 1 ≤ n → compIter t n = 1 → (∀ j < t, compIter j n ≠ 1) →
      n ≤ 2 ^ (evenStepsCount n t)) ∧
    (∀ d : ℕ, ∀ n : ℤ, n ≤ 0 → n ∈ bitFlipLevelSet d →
      n = 0 ∨ ∃ t : ℕ, compIterInt t n = -1) ∧
    (∀ d : ℕ, (-5 : ℤ) ∉ bitFlipLevelSet d ∧ (-17 : ℤ) ∉ bitFlipLevelSet d) ∧
    (CollatzConjecture ↔ ∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, (n : ℤ) ∈ bitFlipLevelSet d) := by
  have hpos_iff : ∀ d : ℕ, ∀ n : ℕ, 1 ≤ n →
      ((n : ℤ) ∈ bitFlipLevelSet d ↔
        ∃ t : ℕ, compIter t n = 1 ∧ (∀ j < t, compIter j n ≠ 1) ∧ evenStepsCount n t ≤ d + 1) := by
    intro d n hn
    rw [mem_bitFlipLevelSet_iff]
    constructor
    · rintro ⟨m, hm⟩
      -- `J(n) ∈ ℤ[1/3]` implies `ReachesOne n`!
      have hreach : ReachesOne n :=
        (reachesOne_iff_bitFlip_in_ZInv3 hn).mpr ⟨m, d, by simpa using hm⟩
      obtain ⟨t_any, ht_any⟩ := (reachesOne_iff_compReachesOne hn).mp hreach
      have hex : ∃ s, compIter s n = 1 := ⟨t_any, ht_any⟩
      let t := Nat.find hex
      have ht : compIter t n = 1 := Nat.find_spec hex
      have hmin : ∀ j < t, compIter j n ≠ 1 := fun j hj => Nat.find_min hex hj
      refine ⟨t, ht, hmin, ?_⟩
      by_cases h1 : n = 1
      · subst h1
        have ht0 : t = 0 := by
          by_contra hne; exact hmin 0 (by omega) rfl
        rw [ht0]; unfold evenStepsCount; simp
      · by_cases h2 : n = 2
        · subst h2
          have ht1 : t = 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have ht0 : t = 0 := by omega
              rw [ht0] at ht; simp at ht
            · exact hmin 1 hgt (by decide)
          rw [ht1]
          have he1 : evenStepsCount 2 1 = 1 := by decide
          omega
        · by_cases h4 : n = 4
          · subst h4
            have ht2 : t = 2 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · interval_cases htc : t <;> (revert ht; decide)
              · exact hmin 2 hgt (by decide)
            rw [ht2]
            have he4 : evenStepsCount 4 2 = 2 := by decide
            -- Need `d ≥ 1` because `4 ∉ S_0`!
            have hd1 : 1 ≤ d := by
              by_contra hd0
              have hd' : d = 0 := by omega
              subst hd'
              have hmem0 : (4 : ℤ) ∈ bitFlipLevelSet 0 := (mem_bitFlipLevelSet_iff 0 4).mpr ⟨m, hm⟩
              revert hmem0; decide
            omega
          · obtain ⟨q, h3q, hJq, he1, hden, _, _, _⟩ :=
              bitFlip_num_exact_one_step_halving_lyapunov hn ht hmin h1 h2 h4
            -- `3^d * q = m` in `ℚ`, so `q.den ∣ 3^d`, hence `3^(e_1 - 1) ∣ 3^d`, i.e., `e_1 ≤ d + 1`!
            have hq_mul : (3 : ℚ) ^ d * q = (m : ℚ) := by
              have hloc1 : IsTwoLocal ((3 : ℚ) ^ d * q) := by
                have hloc_q := isTwoLocal_of_isThreeLocalInt h3q
                rw [isTwoLocal_iff_odd_den] at hloc_q ⊢
                have h3d : IsTwoLocal ((3 : ℚ) ^ d) := by rw [isTwoLocal_iff_odd_den]; norm_num
                rw [isTwoLocal_iff_odd_den] at h3d
                exact Odd.of_dvd_nat (h3d.mul hloc_q) (Rat.mul_den_dvd _ _)
              have hloc2 : IsTwoLocal (m : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
              apply ratToPadicInt_injective hloc1 hloc2
              apply PadicInt.coe_inj.mp
              rw [ratToPadicInt_coe_padic hloc1, ratToPadicInt_coe_padic hloc2]
              push_cast
              have hcoe_q := ratToPadicInt_coe_padic (isTwoLocal_of_isThreeLocalInt h3q)
              have hJn' : bitFlipInvolution ((n : ℤ) : ℤ_[2]) = ratToPadicInt q := by simpa using hJq
              rw [hJn'] at hm
              have hmQ' := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hm
              push_cast at hmQ'
              rw [hcoe_q] at hmQ'
              have h3c : ((3 : ℤ_[2]) : ℚ_[2]) = 3 := by norm_cast
              simpa [h3c] using hmQ'
            have hdvd : q.den ∣ 3 ^ d := by
              have h1q := Rat.num_div_den q
              have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
              have h2q : (3 : ℚ) ^ d * (q.num : ℚ) = (m : ℚ) * (q.den : ℚ) := by
                rw [← h1q] at hq_mul
                field_simp [hden_ne] at hq_mul; linarith
              have hZ : (3 : ℤ) ^ d * q.num = m * (q.den : ℤ) := by exact_mod_cast h2q
              have hdZ : (q.den : ℤ) ∣ q.num * (3 : ℤ) ^ d := ⟨m, by linarith⟩
              have hdN : q.den ∣ q.num.natAbs * 3 ^ d := by
                have := Int.natAbs_dvd_natAbs.mpr hdZ; simpa [Int.natAbs_mul] using this
              exact q.reduced.symm.dvd_of_dvd_mul_left hdN
            rw [hden] at hdvd
            have hle_exp : evenStepsCount n t - 1 ≤ d :=
              (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hdvd
            omega
    · rintro ⟨t, ht, hmin, he_le⟩
      by_cases h1 : n = 1
      · subst h1; refine ⟨2 * (3 : ℤ) ^ d, ?_⟩
        simp only [Nat.cast_one, Int.cast_one]
        rw [bitFlipInvolution_small_values.2.2.1]; push_cast; ring
      · by_cases h2 : n = 2
        · subst h2; refine ⟨(3 : ℤ) ^ d, ?_⟩
          simp only [Nat.cast_ofNat, Int.cast_ofNat]
          rw [bitFlipInvolution_small_values.2.2.2.1]; push_cast; ring
        · by_cases h4 : n = 4
          · subst h4
            have ht2 : t = 2 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · interval_cases t <;> (revert ht; decide)
              · exact hmin 2 hgt (by decide)
            subst ht2
            have he4 : evenStepsCount 4 2 = 2 := by decide
            have hd1 : 1 ≤ d := by omega
            have hJ4 : (3 : ℤ_[2]) * bitFlipInvolution (4 : ℤ_[2]) = 1 :=
              bitFlipInvolution_small_values.2.2.2.2.2.1
            refine ⟨(3 : ℤ) ^ (d - 1), ?_⟩
            simp only [Nat.cast_ofNat, Int.cast_ofNat]
            have hsp : (3 : ℤ_[2]) ^ d = (3 : ℤ_[2]) ^ (d - 1) * 3 := by
              rw [← pow_succ, Nat.sub_add_cancel hd1]
            rw [hsp, mul_assoc, hJ4, mul_one]; simp
          · obtain ⟨q, h3q, hJq, he1, hden, _, _, _⟩ :=
              bitFlip_num_exact_one_step_halving_lyapunov hn ht hmin h1 h2 h4
            refine ⟨q.num * (3 : ℤ) ^ (d - (evenStepsCount n t - 1)), ?_⟩
            have hJn' : bitFlipInvolution ((n : ℤ) : ℤ_[2]) = ratToPadicInt q := by simpa using hJq
            rw [hJn']
            apply PadicInt.coe_inj.mp; push_cast
            rw [ratToPadicInt_coe_padic (isTwoLocal_of_isThreeLocalInt h3q)]
            have h1q := (Rat.num_div_den q).symm
            conv_lhs => rw [h1q, hden]
            push_cast
            have h3c : ((3 : ℤ_[2]) : ℚ_[2]) = 3 := by norm_cast
            rw [h3c]
            have h3ne : (3 : ℚ_[2]) ^ (evenStepsCount n t - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
            have hsp : (3 : ℚ_[2]) ^ d = (3 : ℚ_[2]) ^ (evenStepsCount n t - 1) *
                (3 : ℚ_[2]) ^ (d - (evenStepsCount n t - 1)) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            rw [hsp]; field_simp [h3ne]
  have heven_floor : ∀ {n t : ℕ}, 1 ≤ n → compIter t n = 1 → (∀ j < t, compIter j n ≠ 1) →
      n ≤ 2 ^ (evenStepsCount n t) := by
    intro n t hn ht hmin
    by_cases he0 : evenStepsCount n t = 0
    · have hmem0 : (n : ℤ) ∈ bitFlipLevelSet 0 :=
        (hpos_iff 0 n hn).mpr ⟨t, ht, hmin, by omega⟩
      have hcases : n = 1 ∨ n = 2 := by
        simp only [bitFlipLevelSet, Finset.mem_insert, Finset.mem_singleton] at hmem0
        omega
      rcases hcases with rfl | rfl
      · exact Nat.one_le_pow _ 2 (by decide)
      · have ht1 : t = 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have ht0 : t = 0 := by omega
            subst ht0; simp at ht
          · exact hmin 1 hgt (by decide)
        subst ht1
        have he2 : evenStepsCount 2 1 = 1 := by decide
        omega
    · have hmem : (n : ℤ) ∈ bitFlipLevelSet (evenStepsCount n t - 1) :=
        (hpos_iff (evenStepsCount n t - 1) n hn).mpr ⟨t, ht, hmin, by omega⟩
      have hle := ((bitFlipLevelSet_envelope_and_unique_extrema (evenStepsCount n t - 1)).1 (n : ℤ) hmem).2
      rw [Nat.sub_add_cancel (by omega)] at hle
      exact_mod_cast hle
  have hneg_sec : ∀ d : ℕ, ∀ n : ℤ, n ≤ 0 → n ∈ bitFlipLevelSet d →
      n = 0 ∨ ∃ t : ℕ, compIterInt t n = -1 := by
    intro d n hn hmem
    obtain ⟨m, hm⟩ := (mem_bitFlipLevelSet_iff d n).mp hmem
    obtain ⟨t, ht⟩ := (bitFlip_in_ZInv3_iff_reaches_small_int n).mp ⟨m, d, hm⟩
    have hnonpos : ∀ k : ℕ, compIterInt k n ≤ 0 := by
      intro k; induction k with
      | zero => exact hn
      | succ k ih => rw [compIterInt_succ']; unfold compStepInt; split_ifs <;> omega
    have hle0 := hnonpos t
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with hm1 | h0 | h1 | h2
    · exact Or.inr ⟨t, hm1⟩
    · left
      have hzero_iff : ∀ k : ℕ, compIterInt k n = 0 ↔ n = 0 := by
        intro k; induction k with
        | zero => simp [compIterInt]
        | succ k ih =>
          rw [compIterInt_succ']
          have hst : ∀ x : ℤ, compStepInt x = 0 ↔ x = 0 := fun x => by unfold compStepInt; split_ifs <;> omega
          rw [hst, ih]
      exact (hzero_iff t).mp h0
    · omega
    · omega
  have hneg_excl : ∀ d : ℕ, (-5 : ℤ) ∉ bitFlipLevelSet d ∧ (-17 : ℤ) ∉ bitFlipLevelSet d := by
    intro d
    obtain ⟨⟨_, h5, _⟩, ⟨_, h17, _⟩⟩ := bitFlip_neg_five_and_seventeen_not_in_ZInv3
    constructor
    · intro hmem; obtain ⟨m, hm⟩ := (mem_bitFlipLevelSet_iff d (-5)).mp hmem; exact h5 ⟨m, d, hm⟩
    · intro hmem; obtain ⟨m, hm⟩ := (mem_bitFlipLevelSet_iff d (-17)).mp hmem; exact h17 ⟨m, d, hm⟩
  have hcol : CollatzConjecture ↔ ∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, (n : ℤ) ∈ bitFlipLevelSet d := by
    rw [collatzConjecture_iff_forall_bitFlip_in_ZInv3]
    constructor
    · intro h n hn
      obtain ⟨m, d, hm⟩ := h n hn
      exact ⟨d, (mem_bitFlipLevelSet_iff d (n : ℤ)).mpr ⟨m, by simpa using hm⟩⟩
    · intro h n hn
      obtain ⟨d, hd⟩ := h n hn
      obtain ⟨m, hm⟩ := (mem_bitFlipLevelSet_iff d (n : ℤ)).mp hd
      exact ⟨m, d, by simpa using hm⟩
  exact ⟨hpos_iff, heven_floor, hneg_sec, hneg_excl, hcol⟩

end BitFlipLevelSetTower

/-!
===============================================================================
SECTION 2: UNIVERSAL `3`-ADIC POLE EXPLOSION BARRIER (`[IV3B]` + UNCONDITIONAL
DOUBLE-EXPONENTIAL EXPLOSION AT EVERY SINGLE `m ∈ B(1)`)
===============================================================================
-/

section ThreeAdicPoleBarrier

/-- Exact `3`-adic norm of a reduced rational `q` with `q.den = 3 ^ e` (`e ≥ 1`):
`‖(q : ℚ_[3])‖ = (3 : ℝ) ^ e`. -/
private theorem padic3_norm_of_den_eq_three_pow {q : ℚ} {e : ℕ} (he : 1 ≤ e) (hden : q.den = 3 ^ e) :
    ‖(q : ℚ_[3])‖ = (3 : ℝ) ^ e := by
  have h1 := (Rat.num_div_den q).symm
  rw [hden] at h1
  have hcast : (q : ℚ_[3]) = ((q.num : ℚ_[3])) / ((3 : ℚ_[3]) ^ e) := by
    have h1' : q = (q.num : ℚ) / (3 : ℚ) ^ e := by simpa using h1
    conv_lhs => rw [h1']
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  rw [hcast, norm_div, norm_pow]
  -- `‖(q.num : ℚ_[3])‖ = 1` since `gcd(|q.num|, 3^e) = 1` and `e ≥ 1`!
  have hcop3 : Nat.Coprime 3 q.num.natAbs := by
    have hred := q.reduced
    rw [hden] at hred
    exact (Nat.Coprime.coprime_dvd_right (dvd_pow_self 3 (by omega)) hred).symm
  have hnum_norm : ‖(q.num : ℚ_[3])‖ = 1 := by
    have habs : ‖(q.num : ℚ_[3])‖ = ‖((q.num.natAbs : ℕ) : ℚ_[3])‖ := by
      rcases Int.natAbs_eq q.num with hpos | hneg
      · conv_lhs => rw [hpos]
        simp only [Int.cast_natCast]
      · conv_lhs => rw [hneg]
        simp only [Int.cast_neg, Int.cast_natCast, norm_neg]
    rw [habs]
    have hpadInt : ‖((q.num.natAbs : ℕ) : ℤ_[3])‖ = 1 :=
      (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := q.num.natAbs)).mpr hcop3
    simpa using hpadInt
  have h3norm : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
    change ‖((3 : ℕ) : ℚ_[3])‖ = (3 : ℝ)⁻¹
    simpa using (Padic.norm_p (p := 3))
  rw [hnum_norm, h3norm, inv_pow, div_inv_eq_mul, one_mul]

/-- **Exact `3`-Adic Norm Law on `B(1) \ {1, 2}` (`[IV3B]`)**:
for EVERY `n ∈ B(1) \ {1, 2}` with minimal first-hit time `t` (`compIter t n = 1`) and
reduced `q ∈ ℤ[1/3]` (`J(n) = ratToPadicInt q`):
`‖(q : ℚ_[3])‖ = (3 : ℝ) ^ (evenStepsCount n t - 1)` AND
`‖(q : ℚ_[3]) - (2 : ℚ_[3])‖ = (3 : ℝ) ^ (evenStepsCount n t - 1)`! -/
theorem bitFlip_three_adic_norm_exact {n t : ℕ} (hn : 1 ≤ n)
    (ht : compIter t n = 1) (hmin : ∀ j < t, compIter j n ≠ 1)
    (hne1 : n ≠ 1) (hne2 : n ≠ 2)
    {q : ℚ} (h3q : IsThreeLocalInt q) (hJq : bitFlipInvolution (n : ℤ_[2]) = ratToPadicInt q) :
    2 ≤ evenStepsCount n t ∧
    ‖(q : ℚ_[3])‖ = (3 : ℝ) ^ (evenStepsCount n t - 1) ∧
    ‖(q : ℚ_[3]) - (2 : ℚ_[3])‖ = (3 : ℝ) ^ (evenStepsCount n t - 1) := by
  have hden_ge : 2 ≤ evenStepsCount n t ∧ q.den = 3 ^ (evenStepsCount n t - 1) := by
    by_cases h4 : n = 4
    · subst h4
      have ht2 : t = 2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · interval_cases t <;> (revert ht; decide)
        · exact hmin 2 hgt (by decide)
      subst ht2
      have he4 : evenStepsCount 4 2 = 2 := by decide
      have hq4 : q = (1 : ℚ) / 3 := by
        have h3r : IsThreeLocalInt ((1 : ℚ) / 3) := ⟨1, by norm_num⟩
        have hJr : bitFlipInvolution ((4 : ℕ) : ℤ_[2]) = ratToPadicInt ((1 : ℚ) / 3) := by
          apply isUnit_three_padic.mul_left_cancel
          have hJ4 : (3 : ℤ_[2]) * bitFlipInvolution ((4 : ℕ) : ℤ_[2]) = 1 := by
            simpa using bitFlipInvolution_small_values.2.2.2.2.2.1
          rw [hJ4]
          apply PadicInt.coe_inj.mp; push_cast
          rw [ratToPadicInt_coe_padic (isTwoLocal_of_isThreeLocalInt h3r)]
          push_cast
          have h3c : ((3 : ℤ_[2]) : ℚ_[2]) = 3 := by norm_cast
          rw [h3c]; norm_num
        exact ratToPadicInt_injective (isTwoLocal_of_isThreeLocalInt h3q)
          (isTwoLocal_of_isThreeLocalInt h3r) (hJq.symm.trans hJr)
      rw [he4, hq4]; exact ⟨by decide, by norm_num⟩
    · obtain ⟨q₀, h3q₀, hJq₀, he1, hden, _, _, _⟩ :=
        bitFlip_num_exact_one_step_halving_lyapunov hn ht hmin hne1 hne2 h4
      have hqq₀ : q = q₀ := ratToPadicInt_injective (isTwoLocal_of_isThreeLocalInt h3q)
        (isTwoLocal_of_isThreeLocalInt h3q₀) (hJq.symm.trans hJq₀)
      subst hqq₀
      -- Since `n ∉ {1, 2, 4}`, `n ∉ S_1`, so `evenStepsCount n t ≥ 3`!
      have he3 : 3 ≤ evenStepsCount n t := by
        by_contra hlt
        have hmem1 : (n : ℤ) ∈ bitFlipLevelSet 1 :=
          (bitFlipLevelSet_pos_neg_decomposition_and_collatz_iff.1 1 n hn).mpr ⟨t, ht, hmin, by omega⟩
        rw [bitFlipLevelSet_exact_small.2.2.1] at hmem1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
        rcases hmem1 with h | h | h | h | h | h <;> omega
      exact ⟨by omega, hden⟩
  obtain ⟨he2, hden⟩ := hden_ge
  have hnorm_q : ‖(q : ℚ_[3])‖ = (3 : ℝ) ^ (evenStepsCount n t - 1) :=
    padic3_norm_of_den_eq_three_pow (by omega) hden
  have hnorm_2 : ‖(2 : ℚ_[3])‖ = 1 := by
    have h2u : ‖(2 : ℤ_[3])‖ = 1 := PadicInt.isUnit_iff.mp isUnit_two_padic3
    have h2c : ((2 : ℤ_[3]) : ℚ_[3]) = (2 : ℚ_[3]) := by norm_cast
    rw [← h2c]; exact h2u
  have hne_norm : ‖(q : ℚ_[3])‖ ≠ ‖-(2 : ℚ_[3])‖ := by
    rw [norm_neg, hnorm_q, hnorm_2]
    have h3ge : (3 : ℝ) ≤ (3 : ℝ) ^ (evenStepsCount n t - 1) := by
      calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (3 : ℝ) ^ (evenStepsCount n t - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hnorm_sub : ‖(q : ℚ_[3]) - (2 : ℚ_[3])‖ = (3 : ℝ) ^ (evenStepsCount n t - 1) := by
    rw [sub_eq_add_neg, Padic.add_eq_max_of_ne hne_norm, norm_neg, hnorm_q, hnorm_2]
    have h1le : (1 : ℝ) ≤ (3 : ℝ) ^ (evenStepsCount n t - 1) :=
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
    exact max_eq_left h1le
  exact ⟨he2, hnorm_q, hnorm_sub⟩

/-- Certified `[IV3B]` `1 + 3^k` `3`-adic pole witnesses (`k = 1, 2, 3`):
- `1 + 3^1 = 4`: `‖J(4) - 2‖_3 = 3^1`,
- `1 + 3^2 = 10`: `‖J(10) - 2‖_3 = 3^3`,
- `1 + 3^3 = 28`: `‖J(28) - 2‖_3 = 3^7`! -/
theorem bitFlip_three_adic_pole_witnesses_one_add_three_pow :
    (∀ q : ℚ, IsThreeLocalInt q → bitFlipInvolution ((4 : ℕ) : ℤ_[2]) = ratToPadicInt q →
      ‖(q : ℚ_[3]) - (2 : ℚ_[3])‖ = (3 : ℝ) ^ 1) ∧
    (∀ q : ℚ, IsThreeLocalInt q → bitFlipInvolution ((10 : ℕ) : ℤ_[2]) = ratToPadicInt q →
      ‖(q : ℚ_[3]) - (2 : ℚ_[3])‖ = (3 : ℝ) ^ 3) ∧
    (∀ q : ℚ, IsThreeLocalInt q → bitFlipInvolution ((28 : ℕ) : ℤ_[2]) = ratToPadicInt q →
      ‖(q : ℚ_[3]) - (2 : ℚ_[3])‖ = (3 : ℝ) ^ 7) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q h3q hJq
    have h := (bitFlip_three_adic_norm_exact (n := 4) (t := 2) (by decide) (by decide)
      (fun j hj => by interval_cases j <;> decide) (by decide) (by decide) h3q hJq).2.2
    have he : evenStepsCount 4 2 = 2 := by decide
    simpa [he] using h
  · intro q h3q hJq
    have h := (bitFlip_three_adic_norm_exact (n := 10) (t := 5) (by decide) (by decide)
      (fun j hj => by interval_cases j <;> decide) (by decide) (by decide) h3q hJq).2.2
    have he : evenStepsCount 10 5 = 4 := by decide
    simpa [he] using h
  · intro q h3q hJq
    have h := (bitFlip_three_adic_norm_exact (n := 28) (t := 13) (by decide) (by decide)
      (fun j hj => by interval_cases j <;> decide) (by decide) (by decide) h3q hJq).2.2
    have he : evenStepsCount 28 13 = 8 := by decide
    simpa [he] using h

private theorem compIter_mul_two_pow_p5 (a m : ℕ) :
    compIter a (m * 2 ^ a) = m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [compIter_succ]
    have hsp : m * 2 ^ (a + 1) = 2 * (m * 2 ^ a) := by rw [pow_succ']; ring
    rw [hsp, compStep_even (by omega), Nat.mul_div_right _ (by decide), ih]

private theorem evenStepsCount_mul_two_pow_p5 (a t m : ℕ) :
    evenStepsCount (m * 2 ^ a) (a + t) = a + evenStepsCount m t := by
  induction a with
  | zero => simp
  | succ a ih =>
    unfold evenStepsCount
    have hsplit : a + 1 + t = (a + t) + 1 := by omega
    -- Peel off the first step (`i = 0`) cleanly via `Finset.card_filter` / range shift!
    have hstep : ∀ k x : ℕ, evenStepsCount x (k + 1) =
        (if x % 2 = 0 then 1 else 0) + evenStepsCount (compStep x) k := by
      intro k x
      unfold evenStepsCount
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
      simp only [compIter_zero, compIter_succ]
      exact add_comm _ _
    have hsp : m * 2 ^ (a + 1) = 2 * (m * 2 ^ a) := by rw [pow_succ']; ring
    have hev : (m * 2 ^ (a + 1)) % 2 = 0 := by rw [hsp]; omega
    have hcs : compStep (m * 2 ^ (a + 1)) = m * 2 ^ a := by
      rw [hsp, compStep_even (by omega), Nat.mul_div_right _ (by decide)]
    rw [show a + 1 + t = (a + t) + 1 by omega]
    have h1 := hstep (a + t) (m * 2 ^ (a + 1))
    rw [hev, hcs] at h1
    simp only [↓reduceIte] at h1
    change evenStepsCount (m * 2 ^ (a + 1)) (a + t + 1) = a + 1 + evenStepsCount m t
    rw [h1, ih]; omega

/-- **UNCONDITIONAL DOUBLE-EXPONENTIAL `3`-ADIC POLE EXPLOSION AT EVERY SINGLE `m ∈ B(1)`**:
for EVERY `m ≥ 1` with `ReachesOne m` (minimal first-hit time `t_m`) and EVERY `k ≥ 1`,
the explicit sequence `n_k := m * 2 ^ (2 * 3 ^ k)` satisfies:
1. `n_k → m` exponentially fast in `ℚ_[3]`: `‖((n_k : ℚ) : ℚ_[3]) - ((m : ℚ) : ℚ_[3])‖ ≤ (1 / 3 : ℝ) ^ k`,
2. `ReachesOne n_k` holds UNCONDITIONALLY, with unique `q_k, q_m ∈ ℤ[1/3]` (`J(n_k) = ratToPadicInt q_k`,
   `J(m) = ratToPadicInt q_m`), AND
3. `‖(q_k : ℚ_[3]) - (q_m : ℚ_[3])‖ = (3 : ℝ) ^ (2 * 3 ^ k + evenStepsCount m t_m - 1) ≥ (3 : ℝ) ^ (2 * 3 ^ k - 1)`! -/
theorem bitFlip_three_adic_double_exp_pole_at_every_B1 {m t_m : ℕ} (hm : 1 ≤ m)
    (ht : compIter t_m m = 1) (hmin : ∀ j < t_m, compIter j m ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    let n_k : ℕ := m * 2 ^ (2 * 3 ^ k)
    ‖((n_k : ℚ) : ℚ_[3]) - ((m : ℚ) : ℚ_[3])‖ ≤ (1 / 3 : ℝ) ^ k ∧
    ReachesOne n_k ∧
    ∃ q_k q_m : ℚ, IsThreeLocalInt q_k ∧ IsThreeLocalInt q_m ∧
      bitFlipInvolution (n_k : ℤ_[2]) = ratToPadicInt q_k ∧
      bitFlipInvolution (m : ℤ_[2]) = ratToPadicInt q_m ∧
      ‖(q_k : ℚ_[3]) - (q_m : ℚ_[3])‖ = (3 : ℝ) ^ (2 * 3 ^ k + evenStepsCount m t_m - 1) := by
  dsimp only
  set a : ℕ := 2 * 3 ^ k
  set n_k : ℕ := m * 2 ^ a
  have ha6 : 6 ≤ a := by
    have : 3 ≤ 3 ^ k := by calc 3 = 3 ^ 1 := by decide
                              _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    dsimp only [a]; omega
  -- 1. `3 ^ k ∣ (n_k - m)`, so `‖n_k - m‖_3 ≤ (1 / 3) ^ k`!
  have hdist3 : ‖((n_k : ℚ) : ℚ_[3]) - ((m : ℚ) : ℚ_[3])‖ ≤ (1 / 3 : ℝ) ^ k := by
    have hdvd : 3 ^ k ∣ 2 ^ a - 1 := three_pow_dvd_two_pow_sub_one k
    rcases hdvd with ⟨u, hu⟩
    have hge : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    have hsub_N : n_k - m = m * (3 ^ k * u) := by
      dsimp only [n_k]
      rw [← hu, Nat.mul_sub_left_distrib, mul_one]
    have hsub_Q3 : ((n_k : ℚ) : ℚ_[3]) - ((m : ℚ) : ℚ_[3]) =
        ((m : ℚ_[3]) * ((3 : ℚ_[3]) ^ k * (u : ℚ_[3]))) := by
      have hnat : n_k = m + m * (3 ^ k * u) := by
        have hle : m ≤ n_k := Nat.le_mul_of_pos_right m (by positivity)
        omega
      have hc := congrArg (fun x : ℕ => (x : ℚ_[3])) hnat
      push_cast at hc ⊢; linear_combination hc
    rw [hsub_Q3, norm_mul, norm_mul, norm_pow]
    have hm1 : ‖(m : ℚ_[3])‖ ≤ 1 := by
      have hmc : (((m : ℕ) : ℤ_[3]) : ℚ_[3]) = (m : ℚ_[3]) := by norm_cast
      rw [← hmc]; exact PadicInt.norm_le_one _
    have hu1 : ‖(u : ℚ_[3])‖ ≤ 1 := by
      have huc : (((u : ℕ) : ℤ_[3]) : ℚ_[3]) = (u : ℚ_[3]) := by norm_cast
      rw [← huc]; exact PadicInt.norm_le_one _
    have h3n : ‖(3 : ℚ_[3])‖ = 1 / 3 := by
      change ‖((3 : ℕ) : ℚ_[3])‖ = 1 / 3
      simpa [one_div] using (Padic.norm_p (p := 3))
    rw [h3n]
    calc ‖(m : ℚ_[3])‖ * ((1 / 3 : ℝ) ^ k * ‖(u : ℚ_[3])‖)
        ≤ 1 * ((1 / 3 : ℝ) ^ k * 1) := by
          apply mul_le_mul hm1
          · exact mul_le_mul_of_nonneg_left hu1 (by positivity)
          · positivity
          · norm_num
      _ = (1 / 3 : ℝ) ^ k := by ring
  -- 2. Exact first-hit time `a + t_m` for `n_k`!
  have hhit_nk : compIter (a + t_m) n_k = 1 := by
    rw [add_comm a t_m, compIter_add, compIter_mul_two_pow_p5, ht]
  have hmin_nk : ∀ j < a + t_m, compIter j n_k ≠ 1 := by
    intro j hj
    by_cases hja : j < a
    · have hval : compIter j n_k = m * 2 ^ (a - j) := by
        have hsp : n_k = (m * 2 ^ (a - j)) * 2 ^ j := by
          dsimp only [n_k]; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt hja)]
        rw [hsp, compIter_mul_two_pow_p5]
      rw [hval]
      have h2 : 2 ≤ 2 ^ (a - j) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (a - j) := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    · have hsp : j = (j - a) + a := by omega
      rw [hsp, compIter_add, compIter_mul_two_pow_p5]
      exact hmin (j - a) (by omega)
  have hreach_nk : ReachesOne n_k :=
    (reachesOne_iff_compReachesOne (by positivity : 0 < n_k)).mpr ⟨a + t_m, hhit_nk⟩
  have hreach_m : ReachesOne m :=
    (reachesOne_iff_compReachesOne (by omega : 0 < m)).mpr ⟨t_m, ht⟩
  -- 3. Extract unique `q_k, q_m ∈ ℤ[1/3]` and compare their `3`-adic norms!
  have hex_rat : ∀ x : ℕ, 1 ≤ x → ReachesOne x →
      ∃ q : ℚ, IsThreeLocalInt q ∧ bitFlipInvolution (x : ℤ_[2]) = ratToPadicInt q := by
    intro x hx hrx
    obtain ⟨num, e, hnum⟩ := (reachesOne_iff_bitFlip_in_ZInv3 hx).mp hrx
    set q : ℚ := (num : ℚ) / (3 : ℚ) ^ e
    have h3q : IsThreeLocalInt q := by
      have hdvd : q.den ∣ 3 ^ e := by
        have h1 := Rat.num_div_den q
        have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have h3ne : ((3 : ℚ) ^ e) ≠ 0 := by positivity
        have h2 : (q.num : ℚ) * (3 : ℚ) ^ e = (num : ℚ) * (q.den : ℚ) := by
          dsimp only [q] at h1; field_simp [hden_ne, h3ne] at h1; linarith
        have hZ : q.num * (3 : ℤ) ^ e = num * (q.den : ℤ) := by exact_mod_cast h2
        have hdZ : (q.den : ℤ) ∣ q.num * (3 : ℤ) ^ e := ⟨num, by linarith⟩
        have hdN : q.den ∣ q.num.natAbs * 3 ^ e := by
          have := Int.natAbs_dvd_natAbs.mpr hdZ; simpa [Int.natAbs_mul] using this
        exact q.reduced.symm.dvd_of_dvd_mul_left hdN
      obtain ⟨k', _, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
      exact ⟨k', hk'⟩
    have hJq : bitFlipInvolution (x : ℤ_[2]) = ratToPadicInt q := by
      apply (isUnit_three_padic.pow e).mul_left_cancel
      rw [hnum]
      apply PadicInt.coe_inj.mp; push_cast
      rw [ratToPadicInt_coe_padic (isTwoLocal_of_isThreeLocalInt h3q)]
      dsimp only [q]; push_cast
      have h3c : ((3 : ℤ_[2]) : ℚ_[2]) = 3 := by norm_cast
      have h3ne : (3 : ℚ_[2]) ^ e ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [h3c]; field_simp [h3ne]
    exact ⟨q, h3q, hJq⟩
  have hnk_ge1 : 1 ≤ n_k := Nat.mul_pos hm (Nat.pow_pos (by decide))
  obtain ⟨q_k, h3qk, hJqk⟩ := hex_rat n_k hnk_ge1 hreach_nk
  obtain ⟨q_m, h3qm, hJqm⟩ := hex_rat m hm hreach_m
  have hnk_gt4 : 4 < n_k := by
    have : 64 ≤ 2 ^ a := by calc 64 = 2 ^ 6 := by decide
                              _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha6
    dsimp only [n_k]; nlinarith
  have hnorm_qk : ‖(q_k : ℚ_[3])‖ = (3 : ℝ) ^ (a + evenStepsCount m t_m - 1) := by
    have h := (bitFlip_three_adic_norm_exact hnk_ge1 hhit_nk hmin_nk
      (by omega) (by omega) h3qk hJqk).2.1
    rwa [evenStepsCount_mul_two_pow_p5] at h
  have hnorm_qm_lt : ‖(q_m : ℚ_[3])‖ < ‖(q_k : ℚ_[3])‖ := by
    rw [hnorm_qk]
    by_cases hm1 : m = 1
    · subst hm1
      have hqm2 : q_m = 2 := by
        have hloc2 : IsTwoLocal (2 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
        apply ratToPadicInt_injective (isTwoLocal_of_isThreeLocalInt h3qm) hloc2
        rw [← hJqm]
        have hJ1 : bitFlipInvolution ((1 : ℕ) : ℤ_[2]) = 2 := by simpa using bitFlipInvolution_small_values.2.2.1
        rw [hJ1]
        apply PadicInt.coe_inj.mp
        rw [ratToPadicInt_coe_padic hloc2]; norm_cast
      rw [hqm2]
      have h2n : ‖((2 : ℚ) : ℚ_[3])‖ = 1 := by
        have h2u : ‖(2 : ℤ_[3])‖ = 1 := PadicInt.isUnit_iff.mp isUnit_two_padic3
        have h2c : ((2 : ℤ_[3]) : ℚ_[3]) = ((2 : ℚ) : ℚ_[3]) := by norm_cast
        rw [← h2c]; exact h2u
      rw [h2n]
      calc (1 : ℝ) < 3 := by norm_num
        _ = (3 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (3 : ℝ) ^ (a + evenStepsCount 1 t_m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    · by_cases hm2 : m = 2
      · subst hm2
        have hqm1 : q_m = 1 := by
          have hloc1 : IsTwoLocal (1 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
          apply ratToPadicInt_injective (isTwoLocal_of_isThreeLocalInt h3qm) hloc1
          rw [← hJqm]
          have hJ2 : bitFlipInvolution ((2 : ℕ) : ℤ_[2]) = 1 := by simpa using bitFlipInvolution_small_values.2.2.2.1
          rw [hJ2]
          apply PadicInt.coe_inj.mp
          rw [ratToPadicInt_coe_padic hloc1]; norm_cast
        rw [hqm1]; simp
        calc (1 : ℝ) < 3 := by norm_num
          _ = (3 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (3 : ℝ) ^ (a + evenStepsCount 2 t_m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      · have hnm := (bitFlip_three_adic_norm_exact hm ht hmin hm1 hm2 h3qm hJqm).2.1
        rw [hnm]
        exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) (by omega)
  have hnorm_diff : ‖(q_k : ℚ_[3]) - (q_m : ℚ_[3])‖ = (3 : ℝ) ^ (a + evenStepsCount m t_m - 1) := by
    have hne : ‖(q_k : ℚ_[3])‖ ≠ ‖-(q_m : ℚ_[3])‖ := by rw [norm_neg]; exact ne_of_gt hnorm_qm_lt
    rw [sub_eq_add_neg, Padic.add_eq_max_of_ne hne, norm_neg, max_eq_left (le_of_lt hnorm_qm_lt), hnorm_qk]
  exact ⟨hdist3, hreach_nk, q_k, q_m, h3qk, h3qm, hJqk, hJqm, hnorm_diff⟩

/-- **Stark `2`-Adic Isometry vs Nowhere `3`-Adically Locally Bounded Dichotomy (`[IV3B]++`)**:
1. Globally in `ℤ_[2]`: `‖J(x) - J(y)‖ = ‖x - y‖` for ALL `x, y : ℤ_[2]` (`1`-Lipschitz isometry!),
2. Yet in `ℚ_[3]`, at **EVERY SINGLE `m ∈ B(1)`**, for EVERY `ε > 0` and EVERY bound `B : ℝ`,
   there exists `n ∈ B(1)` within `3`-adic distance `< ε` of `m` whose `J`-value jumps by `> B`! -/
theorem bitFlip_nowhere_three_adic_locally_bounded_vs_two_adic_isometry :
    (∀ x y : ℤ_[2], ‖bitFlipInvolution x - bitFlipInvolution y‖ = ‖x - y‖) ∧
    (∀ m : ℕ, 1 ≤ m → ReachesOne m → ∀ ε : ℝ, 0 < ε → ∀ B : ℝ,
      ∃ n : ℕ, 1 ≤ n ∧ ReachesOne n ∧
        ‖((n : ℚ) : ℚ_[3]) - ((m : ℚ) : ℚ_[3])‖ < ε ∧
        ∃ q_n q_m : ℚ, IsThreeLocalInt q_n ∧ IsThreeLocalInt q_m ∧
          bitFlipInvolution (n : ℤ_[2]) = ratToPadicInt q_n ∧
          bitFlipInvolution (m : ℤ_[2]) = ratToPadicInt q_m ∧
          B < ‖(q_n : ℚ_[3]) - (q_m : ℚ_[3])‖) := by
  refine ⟨norm_bitFlipInvolution_sub, ?_⟩
  intro m hm hreach ε hε B
  obtain ⟨t_any, ht_any⟩ := (reachesOne_iff_compReachesOne hm).mp hreach
  have hex : ∃ s, compIter s m = 1 := ⟨t_any, ht_any⟩
  let t_m := Nat.find hex
  have ht : compIter t_m m = 1 := Nat.find_spec hex
  have hmin : ∀ j < t_m, compIter j m ≠ 1 := fun j hj => Nat.find_min hex hj
  obtain ⟨K1, hK1⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
  obtain ⟨K2, hK2⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 3)
  set k : ℕ := max (max K1 K2) 1
  obtain ⟨hd, hreach_nk, q_k, q_m, h3qk, h3qm, hJqk, hJqm, hjump⟩ :=
    bitFlip_three_adic_double_exp_pole_at_every_B1 hm ht hmin (le_max_right _ 1 : 1 ≤ k)
  refine ⟨m * 2 ^ (2 * 3 ^ k), Nat.mul_pos hm (Nat.pow_pos (by decide)), hreach_nk, ?_, q_k, q_m, h3qk, h3qm, hJqk, hJqm, ?_⟩
  · calc ‖(((m * 2 ^ (2 * 3 ^ k) : ℕ) : ℚ) : ℚ_[3]) - ((m : ℚ) : ℚ_[3])‖
        ≤ (1 / 3 : ℝ) ^ k := hd
      _ ≤ (1 / 3 : ℝ) ^ K1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (le_trans (le_max_left K1 K2) (le_max_left _ 1))
      _ < ε := hK1
  · rw [hjump]
    have hexp : K2 ≤ 2 * 3 ^ k + evenStepsCount m t_m - 1 := by
      have hk2 : K2 ≤ k := le_trans (le_max_right K1 K2) (le_max_left _ 1)
      have h3k : k < 3 ^ k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) k)
      omega
    calc B < (3 : ℝ) ^ K2 := hK2
      _ ≤ (3 : ℝ) ^ (2 * 3 ^ k + evenStepsCount m t_m - 1) := pow_le_pow_right₀ (by norm_num) hexp

end ThreeAdicPoleBarrier

/-!
===============================================================================
SECTION 3: GENERAL-`a` UNIQUE `a = 3` LOCALIZATION OF `J_a(0)` & COMPLETE
`5x + 1` EMPTY-TOWER LAW ACROSS `B_5(0) ∪ B_5(1) ∪ B_5(13) ∪ B_5(17)` (`[IV3B]`++)
===============================================================================
-/

section GeneralAAndFiveXEmptyTower

/-- **Unique `a = 3` `ℤ[1/a]`-Localization of `J_{a, 1}(0)` (`∀` odd `a ≥ 3`)**:
Upgrades `affBitFlip_odd_one_zero_int_iff` from `ℤ` to ALL of `ℤ[1/a]` (`⋃_d S_d^{(a)}`)!
For EVERY odd integer `a ≥ 3`:
`(∃ d : ℕ, ∃ m : ℤ, (a : ℤ_[2]) ^ d * affBitFlip a 1 ha (by decide) 0 = (m : ℤ_[2])) ↔ a = 3`! -/
theorem affBitFlip_odd_one_zero_in_ZInvA_iff_three {a : ℤ} (ha : Odd a) (ha3 : 3 ≤ a) :
    (∃ d : ℕ, ∃ m : ℤ, (a : ℤ_[2]) ^ d * affBitFlip a 1 ha (by decide) 0 = (m : ℤ_[2])) ↔ a = 3 := by
  have heq := (affBitFlip_odd_one_zero_int_iff ha ha3).1
  constructor
  · rintro ⟨d, m, hm⟩
    -- Multiply `hm` by `(a - 2)`: `(a - 2) * m = -a^d` in `ℤ`, so `(a - 2) ∣ a^d`!
    -- Since `a` is odd, `gcd(a, a - 2) = gcd(a, 2) = 1`, forcing `a - 2 = 1`, i.e., `a = 3`!
    have hpadic : ((((a - 2) * m : ℤ) : ℤ_[2])) = ((-(a ^ d) : ℤ) : ℤ_[2]) := by
      push_cast
      calc ((a : ℤ_[2]) - 2) * (m : ℤ_[2])
          = ((a : ℤ_[2]) - 2) * ((a : ℤ_[2]) ^ d * affBitFlip a 1 ha (by decide) 0) := by rw [hm]
        _ = (a : ℤ_[2]) ^ d * (((a - 2 : ℤ) : ℤ_[2]) * affBitFlip a 1 ha (by decide) 0) := by
            push_cast; ring
        _ = (a : ℤ_[2]) ^ d * (-1) := by rw [heq]
        _ = -((a : ℤ_[2]) ^ d) := by ring
    have hZ : (a - 2) * m = -(a ^ d) := Int.cast_injective hpadic
    have hdvd_Z : (a - 2) ∣ a ^ d := ⟨-m, by linarith⟩
    have hdvd_N : (a - 2).natAbs ∣ a.natAbs ^ d := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd_Z
      simpa [Int.natAbs_pow] using this
    have hcop : Nat.Coprime (a - 2).natAbs a.natAbs := by
      -- `a.natAbs = (a - 2).natAbs + 2`, and `a` is odd!
      have ha_nat : a.natAbs = (a - 2).natAbs + 2 := by omega
      have hodd_sub : Odd (a - 2).natAbs := by
        rcases ha with ⟨t, ht⟩
        refine ⟨(t - 1).toNat, ?_⟩; omega
      rw [ha_nat]
      have hcop2 : Nat.Coprime (a - 2).natAbs 2 := Nat.coprime_two_right.mpr hodd_sub
      simpa [Nat.gcd_add_self_right] using hcop2
    have hcop_pow : Nat.Coprime (a - 2).natAbs (a.natAbs ^ d) := hcop.pow_right d
    have h1 : (a - 2).natAbs = 1 := by
      rw [← Nat.gcd_eq_left hdvd_N]
      exact hcop_pow.gcd_eq_one
    omega
  · rintro rfl
    refine ⟨0, -1, ?_⟩
    rw [pow_zero, one_mul, affBitFlip_three_one_eq, bitFlipInvolution_small_values.1]
    norm_cast

/-- Exact odd-branch functional equation for `5x + 1` bit-flip involution:
`J_5(2 * x + 1) = 2 * J_5(5 * x + 3)`. -/
theorem fiveX_bitFlip_two_mul_add_one (x : ℤ_[2]) :
    affBitFlip 5 1 (by decide) (by decide) (2 * x + 1) =
      2 * affBitFlip 5 1 (by decide) (by decide) (5 * x + 3) := by
  have h1 := affBitFlip_affStep2 (a := 5) (b := 1) (by decide) (by decide) (2 * x + 1)
  have hodd : ¬ (2 : ℤ_[2]) ∣ (2 * x + 1) := by
    intro h
    have h21 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
      have : (1 : ℤ_[2]) = (2 * x + 1) - 2 * x := by ring
      rw [this]; exact dvd_sub h (dvd_mul_right 2 x)
    have h2Z := (two_dvd_intCast_iff 1).mp (by simpa using h21)
    omega
  have hstepL : affStep2 5 1 (by decide) (by decide) (2 * x + 1) = 5 * x + 3 := by
    apply mul_left_cancel₀ two_ne_zero_padic
    have h := affStep2_odd (a := 5) (b := 1) (by decide) (by decide) hodd
    push_cast at h
    linear_combination h
  -- Also `2 ∣ affBitFlip 5 1 _ _ (2 * x + 1)` since `2 ∤ (2 * x + 1)`!
  have hJev : (2 : ℤ_[2]) ∣ affBitFlip 5 1 (by decide) (by decide) (2 * x + 1) := by
    have hphi : (2 : ℤ_[2]) ∣ affPhi 5 1 (by decide) (by decide) (affBitFlip 5 1 (by decide) (by decide) (2 * x + 1)) := by
      unfold affBitFlip affPhi affPsi
      rw [mwPadicConj_comp_inv (affTwoMW 5 1 (by decide) (by decide)) (p := 2) rfl
        (affTwoMW_isCoprime (by decide) (by decide))]
      change (2 : ℤ_[2]) ∣ (-1 - affPhi 5 1 (by decide) (by decide) (2 * x + 1))
      -- `-1 - affPhi 5 1 (2*x + 1)` is even since `affPhi 5 1 (2*x + 1)` is odd!
      have hphi_odd : ¬ (2 : ℤ_[2]) ∣ affPhi 5 1 (by decide) (by decide) (2 * x + 1) := by
        intro h2p
        exact hodd ((affPhi_two_dvd_iff (a := 5) (b := 1) (by decide) (by decide) (2 * x + 1)).mp h2p)
      have hsub := two_dvd_sub_one_of_not_dvd hphi_odd
      have : (-1 : ℤ_[2]) - affPhi 5 1 (by decide) (by decide) (2 * x + 1) =
          -(affPhi 5 1 (by decide) (by decide) (2 * x + 1) - 1) - 2 := by ring
      rw [this]; exact dvd_sub (dvd_neg.mpr hsub) (dvd_refl 2)
    exact (affPhi_two_dvd_iff (a := 5) (b := 1) (by decide) (by decide) _).mp hphi
  have hstepR := affStep2_even (a := 5) (b := 1) (by decide) (by decide) hJev
  rw [hstepL] at h1
  rw [← h1] at hstepR
  exact hstepR.symm

/-- **Prime-Denominator Persistence & Non-`ℤ[1/5]` Theorem for `5x + 1`**:
For ANY prime `p` (`p ≠ 2 ∧ p ≠ 5`), if `J_5(y) = ratToPadicInt q` with `IsTwoLocal q` and `p ∣ q.den`:
1. `J_5(y)` NEVER lies in `ℤ[1/5]` (`∀ d m, 5^d * J_5(y) ≠ m`), AND
2. For EVERY `n : ℕ` with `fiveXCompStep n = y`, there exists `q'` (`IsTwoLocal q'`, `p ∣ q'.den`)
   such that `J_5(n) = ratToPadicInt q'`! -/
theorem fiveX_bitFlip_prime_den_persistence {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (∀ (z : ℤ_[2]) (q : ℚ), IsTwoLocal q → p ∣ q.den → z = ratToPadicInt q →
      ∀ d : ℕ, ∀ m : ℤ, (5 : ℤ_[2]) ^ d * z ≠ (m : ℤ_[2])) ∧
    (∀ (n : ℕ) (q : ℚ), IsTwoLocal q → p ∣ q.den →
      affBitFlip 5 1 (by decide) (by decide) ((fiveXCompStep n : ℕ) : ℤ_[2]) = ratToPadicInt q →
      ∃ q' : ℚ, IsTwoLocal q' ∧ p ∣ q'.den ∧
        affBitFlip 5 1 (by decide) (by decide) (n : ℤ_[2]) = ratToPadicInt q') := by
  have hp_not_dvd_2 : ¬ p ∣ 2 := fun hd => by
    have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega
  have hp_not_dvd_5 : ¬ p ∣ 5 := fun hd => by
    have hle := Nat.le_of_dvd (by decide) hd; have hge := hp.two_le
    interval_cases p <;> contradiction
  constructor
  · intro z q hloc hpdvd hz d m hm
    rw [hz] at hm
    have h5q : (5 : ℚ) ^ d * q = (m : ℚ) := by
      have hloc1 : IsTwoLocal ((5 : ℚ) ^ d * q) := by
        rw [isTwoLocal_iff_odd_den] at hloc ⊢
        have h5 : IsTwoLocal ((5 : ℚ) ^ d) := by rw [isTwoLocal_iff_odd_den]; norm_num
        rw [isTwoLocal_iff_odd_den] at h5
        exact Odd.of_dvd_nat (h5.mul hloc) (Rat.mul_den_dvd _ _)
      have hloc2 : IsTwoLocal (m : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
      apply ratToPadicInt_injective hloc1 hloc2
      apply PadicInt.coe_inj.mp
      rw [ratToPadicInt_coe_padic hloc1, ratToPadicInt_coe_padic hloc2]
      push_cast
      have hmQ := congrArg (fun w : ℤ_[2] => (w : ℚ_[2])) hm
      push_cast at hmQ
      rw [ratToPadicInt_coe_padic hloc] at hmQ
      have h5c : ((5 : ℤ_[2]) : ℚ_[2]) = 5 := by norm_cast
      simpa [h5c] using hmQ
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 := Rat.num_div_den q
    have h2 : (5 : ℚ) ^ d * (q.num : ℚ) = (m : ℚ) * (q.den : ℚ) := by
      rw [← h1] at h5q; field_simp [hden_ne] at h5q; linarith
    have hZ : (5 : ℤ) ^ d * q.num = m * (q.den : ℤ) := by exact_mod_cast h2
    have hdN : q.den ∣ q.num.natAbs * 5 ^ d := by
      have hdZ : (q.den : ℤ) ∣ q.num * (5 : ℤ) ^ d := ⟨m, by linarith⟩
      have := Int.natAbs_dvd_natAbs.mpr hdZ; simpa [Int.natAbs_mul] using this
    have hp5d : p ∣ 5 ^ d := dvd_trans hpdvd (q.reduced.symm.dvd_of_dvd_mul_left hdN)
    exact hp_not_dvd_5 (hp.dvd_of_dvd_pow hp5d)
  · intro n q hloc hpdvd hJq
    have h2loc : IsTwoLocal (2 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
    have h5loc : IsTwoLocal ((5 : ℚ)⁻¹) := by rw [isTwoLocal_iff_odd_den]; norm_num
    have h1loc : IsTwoLocal (1 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
    have hloc_mul : ∀ a b : ℚ, IsTwoLocal a → IsTwoLocal b → IsTwoLocal (a * b) := by
      intro a b ha hb; rw [isTwoLocal_iff_odd_den] at ha hb ⊢
      exact Odd.of_dvd_nat (ha.mul hb) (Rat.mul_den_dvd _ _)
    have hloc_sub : ∀ a b : ℚ, IsTwoLocal a → IsTwoLocal b → IsTwoLocal (a - b) := by
      intro a b ha hb; rw [isTwoLocal_iff_odd_den] at ha hb ⊢
      exact Odd.of_dvd_nat (ha.mul hb) (Rat.sub_den_dvd _ _)
    by_cases hev : n % 2 = 0
    · -- Even step: `fiveXCompStep n = n / 2`, `5 * J_5(n) + 1 = 2 * J_5(n / 2)`, so `q' = (2 * q - 1) / 5`!
      have hcs : fiveXCompStep n = n / 2 := by unfold fiveXCompStep; simp only [hev, ↓reduceIte]
      rw [hcs] at hJq
      set q' : ℚ := (2 * q - 1) * (5 : ℚ)⁻¹
      have hloc' : IsTwoLocal q' := hloc_mul _ _ (hloc_sub _ _ (hloc_mul _ _ h2loc hloc) h1loc) h5loc
      have hJq' : affBitFlip 5 1 (by decide) (by decide) (n : ℤ_[2]) = ratToPadicInt q' := by
        have hrec := affBitFlip_two_mul (a := 5) (b := 1) (by decide) (by decide) ((n / 2 : ℕ) : ℤ_[2])
        have hn2 : (n : ℤ_[2]) = 2 * ((n / 2 : ℕ) : ℤ_[2]) := by
          have : n = 2 * (n / 2) := by omega
          have hc := congrArg (Nat.cast : ℕ → ℤ_[2]) this; push_cast at hc; exact hc
        rw [← hn2, hJq] at hrec
        have h5u : IsUnit (5 : ℤ_[2]) := by
          rw [PadicInt.isUnit_iff]
          simpa using (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 5)).mpr (by decide : Nat.Coprime 2 5)
        apply h5u.mul_left_cancel
        apply PadicInt.coe_inj.mp; push_cast
        rw [ratToPadicInt_coe_padic hloc']
        have hrecQ := congrArg (fun w : ℤ_[2] => (w : ℚ_[2])) hrec
        push_cast at hrecQ
        rw [ratToPadicInt_coe_padic hloc] at hrecQ
        dsimp only [q']; push_cast
        have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
        have h5c : ((5 : ℤ_[2]) : ℚ_[2]) = 5 := by norm_cast
        have hrecQ' : (5 : ℚ_[2]) * (affBitFlip 5 1 (by decide) (by decide) (n : ℤ_[2]) : ℚ_[2]) + 1 =
            2 * (q : ℚ_[2]) := by simpa [h5c, h2c] using hrecQ
        have h5ne : (5 : ℚ_[2]) ≠ 0 := by norm_num
        rw [h5c]; field_simp [h5ne]
        linear_combination hrecQ'
      -- Prove `p ∣ q'.den` from `5 * q' + 1 = 2 * q`!
      have hp_den' : p ∣ q'.den := by
        have hrel : 5 * q' + 1 = 2 * q := by dsimp only [q']; ring
        have h1 := Rat.num_div_den q; have h2 := Rat.num_div_den q'
        have hd1 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hd2 : (q'.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q'.den_nz
        rw [← h1, ← h2] at hrel
        field_simp [hd1, hd2] at hrel
        have hZ : (5 * q'.num + (q'.den : ℤ)) * (q.den : ℤ) = 2 * q.num * (q'.den : ℤ) := by
          have : (5 * (q'.num : ℚ) + (q'.den : ℚ)) * (q.den : ℚ) = 2 * (q.num : ℚ) * (q'.den : ℚ) := by
            linarith
          exact_mod_cast this
        have hdZ : (q.den : ℤ) ∣ q.num * (2 * (q'.den : ℤ)) := ⟨5 * q'.num + (q'.den : ℤ), by linarith⟩
        have hdN : q.den ∣ q.num.natAbs * (2 * q'.den) := by
          have := Int.natAbs_dvd_natAbs.mpr hdZ; simpa [Int.natAbs_mul] using this
        have hp2d : p ∣ 2 * q'.den := dvd_trans hpdvd (q.reduced.symm.dvd_of_dvd_mul_left hdN)
        exact (hp.dvd_mul.mp hp2d).resolve_left hp_not_dvd_2
      exact ⟨q', hloc', hp_den', hJq'⟩
    · -- Odd step: `fiveXCompStep n = (5 * n + 1) / 2 = 5 * (n / 2) + 3`, `J_5(n) = 2 * J_5(fiveXCompStep n)`, so `q' = 2 * q`!
      set q' : ℚ := 2 * q
      have hloc' : IsTwoLocal q' := hloc_mul _ _ h2loc hloc
      have hJq' : affBitFlip 5 1 (by decide) (by decide) (n : ℤ_[2]) = ratToPadicInt q' := by
        have hrec := fiveX_bitFlip_two_mul_add_one ((n / 2 : ℕ) : ℤ_[2])
        have hn_eq : (n : ℤ_[2]) = 2 * ((n / 2 : ℕ) : ℤ_[2]) + 1 := by
          have : n = 2 * (n / 2) + 1 := by omega
          have hc := congrArg (Nat.cast : ℕ → ℤ_[2]) this; push_cast at hc; exact hc
        have hst_eq : ((fiveXCompStep n : ℕ) : ℤ_[2]) = 5 * ((n / 2 : ℕ) : ℤ_[2]) + 3 := by
          have : fiveXCompStep n = 5 * (n / 2) + 3 := by unfold fiveXCompStep; simp only [hev, ↓reduceIte]; omega
          have hc := congrArg (Nat.cast : ℕ → ℤ_[2]) this; push_cast at hc; exact hc
        rw [← hn_eq, ← hst_eq, hJq] at hrec
        rw [hrec]
        apply PadicInt.coe_inj.mp; push_cast
        rw [ratToPadicInt_coe_padic hloc, ratToPadicInt_coe_padic hloc']
        dsimp only [q']; push_cast
        have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
        rw [h2c]
      have hp_den' : p ∣ q'.den := by
        have h1 := Rat.num_div_den q; have h2 := Rat.num_div_den q'
        have hd1 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hd2 : (q'.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q'.den_nz
        have hrel : q' = 2 * q := rfl
        rw [← h1, ← h2] at hrel
        field_simp [hd1, hd2] at hrel
        have hZ : q'.num * (q.den : ℤ) = 2 * q.num * (q'.den : ℤ) := by
          have : (q'.num : ℚ) * (q.den : ℚ) = 2 * (q.num : ℚ) * (q'.den : ℚ) := by linarith
          exact_mod_cast this
        have hdZ : (q.den : ℤ) ∣ q.num * (2 * (q'.den : ℤ)) := ⟨q'.num, by linarith⟩
        have hdN : q.den ∣ q.num.natAbs * (2 * q'.den) := by
          have := Int.natAbs_dvd_natAbs.mpr hdZ; simpa [Int.natAbs_mul] using this
        have hp2d : p ∣ 2 * q'.den := dvd_trans hpdvd (q.reduced.symm.dvd_of_dvd_mul_left hdN)
        exact (hp.dvd_mul.mp hp2d).resolve_left hp_not_dvd_2
      exact ⟨q', hloc', hp_den', hJq'⟩

/-- **COMPLETE `5x + 1` EMPTY-TOWER LAW ACROSS ALL FOUR KNOWN BASINS `B_5(0) ∪ B_5(1) ∪ B_5(13) ∪ B_5(17)` (`[IV3B]`++)**:
For EVERY `n : ℕ` whose `5x + 1` compressed orbit hits ANY of `{0, 1, 13, 17}` (in ANY number of steps `t : ℕ`),
**`∀ d : ℕ, ∀ m : ℤ, (5 : ℤ_[2]) ^ d * affBitFlip 5 1 (by decide) (by decide) (n : ℤ_[2]) ≠ (m : ℤ_[2])`**!
(Standing in stark contrast to `3x + 1`, where `CollatzConjecture ↔ ℕ_{>0} = ⋃_d S_d^+`!) -/
theorem fiveX_bitFlip_empty_tower_all_four_basins (n t : ℕ)
    (hhit : (fiveXCompStep^[t]) n = 0 ∨ (fiveXCompStep^[t]) n = 1 ∨
            (fiveXCompStep^[t]) n = 13 ∨ (fiveXCompStep^[t]) n = 17) :
    ∀ d : ℕ, ∀ m : ℤ, (5 : ℤ_[2]) ^ d * affBitFlip 5 1 (by decide) (by decide) (n : ℤ_[2]) ≠ (m : ℤ_[2]) := by
  -- Helper: pull back rational `p`-denominator witness through `t` steps of `fiveXCompStep`!
  have hpull : ∀ {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
      (k : ℕ) (x : ℕ) (q : ℚ), IsTwoLocal q → p ∣ q.den →
      affBitFlip 5 1 (by decide) (by decide) (((fiveXCompStep^[k]) x : ℕ) : ℤ_[2]) = ratToPadicInt q →
      ∀ d : ℕ, ∀ m : ℤ, (5 : ℤ_[2]) ^ d * affBitFlip 5 1 (by decide) (by decide) (x : ℤ_[2]) ≠ (m : ℤ_[2]) := by
    intro p hp hp2 hp5 k
    induction k with
    | zero =>
      intro x q hloc hpdvd hJq
      exact (fiveX_bitFlip_prime_den_persistence hp hp2 hp5).1 _ q hloc hpdvd (by simpa using hJq)
    | succ k ih =>
      intro x q hloc hpdvd hJq
      rw [Function.iterate_succ_apply'] at hJq
      obtain ⟨q', hloc', hpdvd', hJq'⟩ :=
        (fiveX_bitFlip_prime_den_persistence hp hp2 hp5).2 ((fiveXCompStep^[k]) x) q hloc hpdvd hJq
      exact ih x q' hloc' hpdvd' hJq'
  obtain ⟨hw1, hw13, hw17⟩ := fiveX_three_positive_cycles_bitFlip_neg_witnesses
  rcases hhit with h0 | h1 | h13 | h17
  · -- Basin of `0`: `J_5(0) = -1 / 3` (`p = 3`)!
    have hJ0 : affBitFlip 5 1 (by decide) (by decide) ((0 : ℕ) : ℤ_[2]) = ratToPadicInt (-(1 : ℚ) / 3) := by
      have hloc : IsTwoLocal (-(1 : ℚ) / 3) := by rw [isTwoLocal_iff_odd_den]; norm_num
      have h0eq := (affBitFlip_odd_one_zero_int_iff (a := 5) (by decide) (by decide)).1
      apply isUnit_three_padic.mul_left_cancel
      have h3J0 : (3 : ℤ_[2]) * affBitFlip 5 1 (by decide) (by decide) ((0 : ℕ) : ℤ_[2]) = -1 := by
        simpa using h0eq
      rw [h3J0]
      apply PadicInt.coe_inj.mp; push_cast
      rw [ratToPadicInt_coe_padic hloc]; push_cast
      have h3c : ((3 : ℤ_[2]) : ℚ_[2]) = 3 := by norm_cast
      rw [h3c]; norm_num
    exact hpull Nat.prime_three (by decide) (by decide) t n (-(1 : ℚ) / 3)
      (by rw [isTwoLocal_iff_odd_den]; norm_num) (by norm_num) (by rw [h0]; exact hJ0)
  · -- Basin of `1`: `J_5(1) = -52 / 31` (`p = 31` prime)!
    set w1 : Fin 5 → Bool := ![true, true, false, false, false]
    have hJ1 : affBitFlip 5 1 (by decide) (by decide) ((1 : ℕ) : ℤ_[2]) = ratToPadicInt (-(52 : ℚ) / 31) := by
      have h := (affBitFlip_bsRatA_odd (a := 5) (p := 5) (by decide) (by decide) w1).2
      rw [hw1.1, hw1.2] at h
      have h1c : ratToPadicInt (1 : ℚ) = ((1 : ℕ) : ℤ_[2]) := by
        apply PadicInt.coe_inj.mp
        rw [ratToPadicInt_coe_padic (by rw [isTwoLocal_iff_odd_den]; norm_num)]; norm_cast
      simpa [h1c] using h
    exact hpull (by decide : Nat.Prime 31) (by decide) (by decide) t n (-(52 : ℚ) / 31)
      (by rw [isTwoLocal_iff_odd_den]; norm_num) (by norm_num) (by rw [h1]; exact hJ1)
  · -- Basin of `13`: `J_5(13) = -232 / 71` (`p = 71` prime)!
    set w13 : Fin 7 → Bool := ![true, true, true, false, false, false, false]
    have hJ13 : affBitFlip 5 1 (by decide) (by decide) ((13 : ℕ) : ℤ_[2]) = ratToPadicInt (-(232 : ℚ) / 71) := by
      have h := (affBitFlip_bsRatA_odd (a := 5) (p := 7) (by decide) (by decide) w13).2
      rw [hw13.1, hw13.2] at h
      have h13c : ratToPadicInt (13 : ℚ) = ((13 : ℕ) : ℤ_[2]) := by
        apply PadicInt.coe_inj.mp
        rw [ratToPadicInt_coe_padic (by rw [isTwoLocal_iff_odd_den]; norm_num)]; norm_cast
      simpa [h13c] using h
    exact hpull (by decide : Nat.Prime 71) (by decide) (by decide) t n (-(232 : ℚ) / 71)
      (by rw [isTwoLocal_iff_odd_den]; norm_num) (by norm_num) (by rw [h13]; exact hJ13)
  · -- Basin of `17`: `J_5(17) = -132 / 71` (`p = 71` prime)!
    set w17 : Fin 7 → Bool := ![true, true, false, false, true, false, false]
    have hJ17 : affBitFlip 5 1 (by decide) (by decide) ((17 : ℕ) : ℤ_[2]) = ratToPadicInt (-(132 : ℚ) / 71) := by
      have h := (affBitFlip_bsRatA_odd (a := 5) (p := 7) (by decide) (by decide) w17).2
      rw [hw17.1, hw17.2] at h
      have h17c : ratToPadicInt (17 : ℚ) = ((17 : ℕ) : ℤ_[2]) := by
        apply PadicInt.coe_inj.mp
        rw [ratToPadicInt_coe_padic (by rw [isTwoLocal_iff_odd_den]; norm_num)]; norm_cast
      simpa [h17c] using h
    exact hpull (by decide : Nat.Prime 71) (by decide) (by decide) t n (-(132 : ℚ) / 71)
      (by rw [isTwoLocal_iff_odd_den]; norm_num) (by norm_num) (by rw [h17]; exact hJ17)

end GeneralAAndFiveXEmptyTower

/-!
===============================================================================
SECTION 4: MASTER CAPSTONE
===============================================================================
-/

section MasterCapstone

/-- **Phase 25 Pillar 3 Batch 5 Master Capstone**:
packages all three unconditional pure-theory breakthroughs:
1. Unconditional finite level-set tower `bitFlipLevelSet d = {n ∈ ℤ : 3^d J(n) ∈ ℤ}` (`S_d ⊆ [-2^d, 2^(d+1)]`,
   exact extrema `-2^d` and `2^(d+1)`, `|S_d| ≤ 3·2^d + 1`, sharp even-step floor `n ≤ 2^(e_1(n))`,
   permanent exclusion of `-5, -17`, and `CollatzConjecture ↔ ∀ n ≥ 1, ∃ d, (n : ℤ) ∈ bitFlipLevelSet d`),
2. Universal `3`-adic double-exponential pole explosion on EVERY `m ∈ B(1)` (contrasting global
   `2`-adic isometry `‖J x - J y‖ = ‖x - y‖` with nowhere `3`-adic local boundedness!),
3. Unique `a = 3` `ℤ[1/a]`-localization of `J_{a,1}(0)` AND complete `5x + 1` empty-tower law
   across `B_5(0) ∪ B_5(1) ∪ B_5(13) ∪ B_5(17)`! -/
theorem bitFlip_level_set_tower_three_adic_pole_and_fiveX_empty_tower_master :
    (∀ d : ℕ, ∀ n : ℤ,
      n ∈ bitFlipLevelSet d ↔ ∃ m : ℤ, (3 : ℤ_[2]) ^ d * bitFlipInvolution (n : ℤ_[2]) = (m : ℤ_[2])) ∧
    (∀ d : ℕ,
      (∀ n ∈ bitFlipLevelSet d, -(2 : ℤ) ^ d ≤ n ∧ n ≤ (2 : ℤ) ^ (d + 1)) ∧
      -(2 : ℤ) ^ d ∈ bitFlipLevelSet d ∧ (2 : ℤ) ^ (d + 1) ∈ bitFlipLevelSet d ∧
      (bitFlipLevelSet d).card ≤ 3 * 2 ^ d + 1) ∧
    (CollatzConjecture ↔ ∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, (n : ℤ) ∈ bitFlipLevelSet d) ∧
    (∀ m : ℕ, 1 ≤ m → ReachesOne m → ∀ ε : ℝ, 0 < ε → ∀ B : ℝ,
      ∃ n : ℕ, 1 ≤ n ∧ ReachesOne n ∧
        ‖((n : ℚ) : ℚ_[3]) - ((m : ℚ) : ℚ_[3])‖ < ε ∧
        ∃ q_n q_m : ℚ, IsThreeLocalInt q_n ∧ IsThreeLocalInt q_m ∧
          bitFlipInvolution (n : ℤ_[2]) = ratToPadicInt q_n ∧
          bitFlipInvolution (m : ℤ_[2]) = ratToPadicInt q_m ∧
          B < ‖(q_n : ℚ_[3]) - (q_m : ℚ_[3])‖) ∧
    (∀ (a : ℤ) (ha : Odd a), 3 ≤ a →
      ((∃ d : ℕ, ∃ m : ℤ, (a : ℤ_[2]) ^ d * affBitFlip a 1 ha (by decide) 0 = (m : ℤ_[2])) ↔ a = 3)) ∧
    (∀ n t : ℕ,
      ((fiveXCompStep^[t]) n = 0 ∨ (fiveXCompStep^[t]) n = 1 ∨
       (fiveXCompStep^[t]) n = 13 ∨ (fiveXCompStep^[t]) n = 17) →
      ∀ d : ℕ, ∀ m : ℤ, (5 : ℤ_[2]) ^ d * affBitFlip 5 1 (by decide) (by decide) (n : ℤ_[2]) ≠ (m : ℤ_[2])) := by
  refine ⟨mem_bitFlipLevelSet_iff,
    fun d => let h := bitFlipLevelSet_envelope_and_unique_extrema d; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩,
    bitFlipLevelSet_pos_neg_decomposition_and_collatz_iff.2.2.2.2,
    bitFlip_nowhere_three_adic_locally_bounded_vs_two_adic_isometry.2,
    fun _ ha ha3 => affBitFlip_odd_one_zero_in_ZInvA_iff_three ha ha3,
    fiveX_bitFlip_empty_tower_all_four_basins⟩

end MasterCapstone

end BitFlipLevelSetTowerThreeAdicPoleBarrierAndGeneralAEmptyTower

end
