module

public import Collatz.Core
public import Collatz.Terras
public import Collatz.Coalescence

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Data.List.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite Binary Diamonds (`d = 1..5`), Preimage Merge Dichotomy, & Global `S_K` Injectivity

This module formalizes the structural coalescence and survivor-injectivity theorems across pure
compressed Collatz (`compStep`, `compIter`, `compOddCount`, `compConst`), standard Collatz
(`collatzIter`), and asymptotic density (`lowerNatDensity`) using only standard Lean foundations
(`propext`, `Classical.choice`, `Quot.sound`):

1. **§1 All-`k ≥ 3` Infinite Binary Diamond Coalescence (`d = 1..5`) & Density `≥ 1/4 - 2^{-K}`**:
   - Symbolic all-`k ≥ 3, ∀ r : ℕ` coalescence proofs for consecutive differences `d = 1`
     (`2^(k-2)(4r + m(k)) - 2` vs `- 1` onto `(3^(k-2)(4r + m(k)) - 1)/4` via
     `'E' + 'O'^(k-3) + 'EO'` vs `'O'^(k-2) + 'EE'`), together with infinite congruence families
     for `d = 2` (`k ≥ 4`), `d = 3` (`k ≥ 6`), `d = 4` (`k ≥ 5`), and `d = 5` (`k = 5` & `k ≥ 6`).
   - Exact pairwise-disjoint cumulative finite-horizon lower bound `lowerNatDensity ≥ 1/4 - 2^{-K}`
     on consecutive `(n, n + 1)` coalescence (including `collatzIter` tail and `totalStoppingTime`),
     plus kernel-certified finite densities on `Fin (2^{12})` (`2443 / 4096 > 59 / 100` for
     `1 ≤ d ≤ 15`) and Joint `Terras ∪ Coal` on `Fin (2^{16})` (`63816 / 65536 > 97 / 100`).
2. **§2 Preimage Merge Dichotomy & Global `S_K` Injectivity (`1 ≤ K ≤ 16`) vs `K_min = 34`**:
   - Symbolic `compStep_merge_dichotomy`: two distinct preimages of one state split into an even
     dropping step `a = 2z` (`a / 2 < a`) and an odd ascending step `b = (a - 1) / 3`.
   - Exact `O(N)` binary-tree + path-compressed radix-trie certificate proving global injectivity
     of `r ↦ compIter K (2^K * q + r)` across ALL `1 ≤ K ≤ 16` (`|S_{16}| = 2,114`) and ALL
     `q ≥ 1` (including `q = 4`, i.e., `2^(K+2) + r`).
   - Kernel-certified minimal survivor collision witness at `K_min = 34`: `(5348744187, 5348744191)`
     (`r ≡ 59 (mod 64)`, `d = +4`, `o = 22`, both non-dropping through `t ≤ 34`), and `[1..1M]`'s
     unique `Δo = 0` non-dropping collision `(311291, 311295)` at `t = 56` (`o = 36`, val `648425`).
3. **§3 Non-Drop Prefix Exponential Dominance (`2^(t+1) < 3^m`) & `s* = v_2(d)` Unlock Witnesses**:
   - Exact forward recurrence for `compConst`, symbolic `2^(t+1) < 3^m` prefix dominance and
     linear constant bound `2 * compConst K r ≤ compOddCount K r * 3 ^ compOddCount K r`
     preventing steep negative `c_r / 3^o` drift, integer affine collision identity, and verified
     witnesses for `s* = 1` (`K = 18`), `s* = 2` (`K = 19`), `s* = 3` (`K = 25`), `s* = 4` triple
     (`K = 29`), and first `+d = +2` coalescence (`K = 29`).
4. **§4 Master Capstone**: `infinite_binary_diamonds_and_survivor_injectivity_master`.
-/

@[expose] public section

namespace InfiniteBinaryDiamondsAndSurvivorInjectivity

open scoped BigOperators Classical

/-!
## §1. All-`k ≥ 3` Infinite Binary Diamonds (`d = 1..5`) & `1/4 - 2^{-K}` Lower Density
-/

section InfiniteBinaryDiamonds

/-- Parity selector `m(k) ∈ {1, 3}` ensuring `3^(k - 2) * m(k) ≡ 1 [MOD 4]` for all `k ≥ 2`. -/
def diamondM (k : ℕ) : ℕ :=
  if k % 2 = 0 then 1 else 3

private theorem pow_three_mod_four (m : ℕ) :
    3 ^ m % 4 = if m % 2 = 0 then 1 else 3 := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hm : m % 2 = 0
      · have h1 : (m + 1) % 2 ≠ 0 := by omega
        simp only [hm, h1, ↓reduceIte]
      · have h1 : (m + 1) % 2 = 0 := by omega
        simp only [hm, h1, ↓reduceIte]

theorem three_pow_mul_diamondM_mod_four (k r : ℕ) (hk : 2 ≤ k) :
    (3 ^ (k - 2) * (4 * r + diamondM k)) % 4 = 1 := by
  rw [Nat.mul_mod, pow_three_mod_four (k - 2)]
  unfold diamondM
  by_cases hk2 : k % 2 = 0
  · have hm : (k - 2) % 2 = 0 := by omega
    simp only [hk2, hm, ↓reduceIte]
    omega
  · have hm : (k - 2) % 2 ≠ 0 := by omega
    simp only [hk2, hm, ↓reduceIte]
    omega

private theorem oddCount_step_even {k n : ℕ} (h : n % 2 = 0) :
    compOddCount (k + 1) n = compOddCount k (compStep n) := by
  simp [compOddCount, h]

private theorem oddCount_step_odd {k n : ℕ} (h : n % 2 ≠ 0) :
    compOddCount (k + 1) n = 1 + compOddCount k (compStep n) := by
  simp [compOddCount, h]

/-- Forward recurrence for `compOddCount` along a trajectory. -/
theorem compOddCount_succ_forward (k n : ℕ) :
    compOddCount (k + 1) n = compOddCount k n + (if compIter k n % 2 = 0 then 0 else 1) := by
  induction k generalizing n with
  | zero =>
      by_cases hn : n % 2 = 0
      · simp [compOddCount, compIter_zero, hn]
      · simp [compOddCount, compIter_zero, hn]
  | succ k ih =>
      by_cases hn : n % 2 = 0
      · rw [oddCount_step_even hn, oddCount_step_even hn, ih (compStep n), compIter_succ]
      · rw [oddCount_step_odd hn, oddCount_step_odd hn, ih (compStep n), compIter_succ]; omega

/-- All-`'O'` prefix trajectory identity: for every `u ≥ 0` and `X ≥ 1`, `2^u * X - 1` takes `u`
strictly odd `compStep`s directly to `3^u * X - 1`. -/
theorem compIter_odd_block (u X : ℕ) (hX : 1 ≤ X) :
    compIter u (2 ^ u * X - 1) = 3 ^ u * X - 1 ∧
      compOddCount u (2 ^ u * X - 1) = u := by
  induction u generalizing X with
  | zero => simp [compIter_zero, compOddCount]
  | succ u ih =>
      have h2u : 1 ≤ 2 ^ u := Nat.one_le_two_pow
      have hux : 1 ≤ 2 ^ u * X := by nlinarith
      have hpow : 2 ^ (u + 1) * X = 2 * (2 ^ u * X) := by rw [pow_succ']; ring
      have hodd : (2 ^ (u + 1) * X - 1) % 2 = 1 := by rw [hpow]; omega
      have hstep : compStep (2 ^ (u + 1) * X - 1) = 2 ^ u * (3 * X) - 1 := by
        rw [compStep_odd hodd, hpow]
        have h1 : 3 * (2 * (2 ^ u * X) - 1) + 1 = 2 * (2 ^ u * (3 * X) - 1) := by
          have : 1 ≤ 2 ^ u * (3 * X) := by nlinarith
          have hmul : 2 ^ u * (3 * X) = 3 * (2 ^ u * X) := by ring
          rw [hmul]; omega
        rw [h1, Nat.mul_div_right _ (by decide)]
      obtain ⟨ihv, iho⟩ := ih (3 * X) (by omega)
      refine ⟨?_, ?_⟩
      · rw [compIter_succ, hstep, ihv]; ring_nf
      · rw [oddCount_step_odd (by omega), hstep, iho]; omega

/-- **All-`k ≥ 3` Infinite Binary Diamond Theorem (`d = 1`)**:
For EVERY `k ≥ 3` and EVERY `r : ℕ`, the consecutive pair
`(lo, hi) = (2^(k-2)*(4r + m(k)) - 2, 2^(k-2)*(4r + m(k)) - 1)` coalesces at exact compressed step
`k` onto `(3^(k-2)*(4r + m(k)) - 1) / 4` with identical odd-step count `k - 2`. -/
theorem binary_diamond_d1_all_k {k r : ℕ} (hk : 3 ≤ k) :
    let A := 4 * r + diamondM k
    let lo := 2 ^ (k - 2) * A - 2
    let hi := lo + 1
    let target := (3 ^ (k - 2) * A - 1) / 4
    compIter k lo = target ∧ compIter k hi = target ∧
      compOddCount k lo = k - 2 ∧ compOddCount k hi = k - 2 ∧
      4 * target + 1 = 3 ^ (k - 2) * A := by
  intro A lo hi target
  have hA : 1 ≤ A := by dsimp only [A, diamondM]; split_ifs <;> omega
  have h3pow : 1 ≤ 3 ^ (k - 2) := Nat.one_le_pow _ _ (by decide)
  have h2km3 : 1 ≤ 2 ^ (k - 3) := Nat.one_le_two_pow
  have h2km2 : 2 ≤ 2 ^ (k - 2) := by
    rw [show k - 2 = (k - 3) + 1 by omega, pow_succ]
    omega
  have hlo_pos : 2 ≤ 2 ^ (k - 2) * A := by nlinarith
  have hhi_eq : hi = 2 ^ (k - 2) * A - 1 := by dsimp only [hi, lo]; omega
  have hmod4 : (3 ^ (k - 2) * A) % 4 = 1 :=
    three_pow_mul_diamondM_mod_four k r (by omega)
  have htarget : 4 * target + 1 = 3 ^ (k - 2) * A := by
    dsimp only [target]
    have hprod : 1 ≤ 3 ^ (k - 2) * A := by nlinarith
    omega
  -- High branch hi: 'O'^(k-2) followed by 'EE'
  have hhi_mid := compIter_odd_block (k - 2) A hA
  have hhi_iter : compIter k hi = target := by
    rw [show k = 2 + (k - 2) by omega, compIter_add, hhi_eq, hhi_mid.1]
    have h4q : 3 ^ (k - 2) * A - 1 = 4 * target := by omega
    rw [h4q]
    have h1 : compStep (4 * target) = 2 * target := by
      rw [compStep_even (by omega)]; omega
    have h2 : compStep (2 * target) = target := by
      rw [compStep_even (by omega)]; omega
    rw [compIter_succ, h1, compIter_succ, h2, compIter_zero]
  have hhi_odd : compOddCount k hi = k - 2 := by
    have hsplit : k = (k - 2) + 2 := by omega
    conv_lhs => rw [hsplit]
    rw [compOddCount_add_right, hhi_eq, hhi_mid.1, hhi_mid.2]
    have h4q : 3 ^ (k - 2) * A - 1 = 4 * target := by omega
    rw [h4q]
    have h1 : compStep (4 * target) = 2 * target := by
      rw [compStep_even (by omega)]; omega
    rw [show (2 : ℕ) = 1 + 1 by rfl, oddCount_step_even (by omega), h1,
      oddCount_step_even (by omega), compOddCount]
    omega
  -- Low branch lo: 'E' + 'O'^(k-3) + 'EO'
  have hlo_div2 : 2 ^ (k - 2) * A - 2 = 2 * (2 ^ (k - 3) * A - 1) := by
    have hpow : 2 ^ (k - 2) * A = 2 * (2 ^ (k - 3) * A) := by
      rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']; ring
    have : 1 ≤ 2 ^ (k - 3) * A := by nlinarith
    rw [hpow]; omega
  have hlo_eq : lo = 2 ^ (k - 2) * A - 2 := rfl
  have hlo_even : lo % 2 = 0 := by rw [hlo_eq, hlo_div2]; omega
  have hlo_step1 : compStep lo = 2 ^ (k - 3) * A - 1 := by
    rw [compStep_even hlo_even, hlo_eq, hlo_div2]; omega
  have hlo_mid := compIter_odd_block (k - 3) A hA
  have hprev_eq : 3 ^ (k - 3) * A - 1 = 4 * ((3 ^ (k - 3) * A - 3) / 4) + 2 := by
    have h3m3 : 3 * (3 ^ (k - 3) * A) = 3 ^ (k - 2) * A := by
      rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']; ring
    have h1 : 3 ^ (k - 3) * A ≥ 3 := by
      have : 3 * (3 ^ (k - 3) * A) = 4 * target + 1 := by rw [h3m3, htarget]
      omega
    have hmod_prev : (3 ^ (k - 3) * A) % 4 = 3 := by omega
    omega
  let u := (3 ^ (k - 3) * A - 3) / 4
  have hu_eq : 3 ^ (k - 3) * A = 4 * u + 3 := by
    have h3m3 : 3 * (3 ^ (k - 3) * A) = 3 ^ (k - 2) * A := by
      rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']; ring
    have : 3 * (3 ^ (k - 3) * A) = 4 * target + 1 := by rw [h3m3, htarget]
    dsimp only [u]; omega
  have hq_u : target = 3 * u + 2 := by
    have h3m3 : 3 * (3 ^ (k - 3) * A) = 3 ^ (k - 2) * A := by
      rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']; ring
    rw [hu_eq] at h3m3
    omega
  have hlo_eo_step : compIter 2 (4 * u + 2) = 3 * u + 2 ∧
      compOddCount 2 (4 * u + 2) = 1 := by
    have h1 : compStep (4 * u + 2) = 2 * u + 1 := by
      rw [compStep_even (by omega)]; omega
    have h2 : compStep (2 * u + 1) = 3 * u + 2 := by
      rw [compStep_odd (by omega)]; omega
    refine ⟨?_, ?_⟩
    · rw [compIter_succ, h1, compIter_succ, h2, compIter_zero]
    · rw [show (2 : ℕ) = 1 + 1 by rfl, oddCount_step_even (by omega), h1,
        oddCount_step_odd (by omega), compOddCount]
  have hlo_iter : compIter k lo = target := by
    rw [show k = 2 + ((k - 3) + 1) by omega, compIter_add, compIter_add,
      show compIter 1 lo = compStep lo from rfl, hlo_step1, hlo_mid.1,
      show 3 ^ (k - 3) * A - 1 = 4 * u + 2 by omega, hlo_eo_step.1, ← hq_u]
  have hlo_odd : compOddCount k lo = k - 2 := by
    rw [show k = (1 + (k - 3)) + 2 by omega, compOddCount_add_right]
    have hfirst : compOddCount (1 + (k - 3)) lo = k - 3 := by
      rw [show 1 + (k - 3) = (k - 3) + 1 by omega, oddCount_step_even hlo_even, hlo_step1, hlo_mid.2]
    have hmid_val : compIter (1 + (k - 3)) lo = 4 * u + 2 := by
      rw [show 1 + (k - 3) = (k - 3) + 1 by omega, compIter_add,
        show compIter 1 lo = compStep lo from rfl, hlo_step1, hlo_mid.1, hu_eq]; omega
    rw [hfirst, hmid_val, hlo_eo_step.2]
    omega
  exact ⟨hlo_iter, hhi_iter, hlo_odd, hhi_odd, htarget⟩

/-- Standard Collatz and `totalStoppingTime` equality for the all-`k ≥ 3` `d = 1` binary diamond
whenever `2 ^ (2 * k - 2) ≤ lo`. -/
theorem binary_diamond_d1_collatz_eq {k r : ℕ} (hk : 3 ≤ k)
    (hbig : 2 ^ (2 * k - 2) ≤ 2 ^ (k - 2) * (4 * r + diamondM k) - 2) :
    let lo := 2 ^ (k - 2) * (4 * r + diamondM k) - 2
    let hi := lo + 1
    collatzIter (2 * k - 2) lo = collatzIter (2 * k - 2) hi ∧
      (ReachesOne lo ↔ ReachesOne hi) ∧
      totalStoppingTime lo = totalStoppingTime hi := by
  intro lo hi
  obtain ⟨hlo, hhi, holo, hohi, _⟩ := binary_diamond_d1_all_k (r := r) hk
  have hT : k + compOddCount k lo = 2 * k - 2 := by rw [holo]; omega
  have heq : collatzIter (2 * k - 2) lo = collatzIter (2 * k - 2) hi := by
    rw [← hT]
    exact collatzIter_eq_of_comp_eq (holo.trans hohi.symm) (hlo.trans hhi.symm)
  exact ⟨heq, reachesOne_iff_of_collatzIter_eq heq,
    totalStoppingTime_eq_of_collatzIter_eq hbig (by omega) heq⟩

/-- **All-`k ≥ 4` Infinite `d = 2` Diamond Family**: `2 * (lo_{d=1}(k-1), hi_{d=1}(k-1))`. -/
theorem binary_diamond_d2_all_k {k r : ℕ} (hk : 4 ≤ k) :
    let A := 4 * r + diamondM (k - 1)
    let lo := 2 ^ (k - 2) * A - 4
    let hi := lo + 2
    let target := (3 ^ (k - 3) * A - 1) / 4
    compIter k lo = target ∧ compIter k hi = target ∧
      compOddCount k lo = k - 3 ∧ compOddCount k hi = k - 3 := by
  intro A lo hi target
  have hk1 : 3 ≤ k - 1 := by omega
  have hA : 1 ≤ A := by dsimp only [A, diamondM]; split_ifs <;> omega
  have h2km3 : 2 ≤ 2 ^ (k - 3) := by
    rw [show k - 3 = (k - 4) + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (k - 4) := Nat.one_le_two_pow
    omega
  have hlo_base : 2 ≤ 2 ^ (k - 3) * A := by nlinarith
  have hpow : 2 ^ (k - 2) * A = 2 * (2 ^ (k - 3) * A) := by
    rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']; ring
  have hlo2 : lo = 2 * (2 ^ (k - 3) * A - 2) := by
    dsimp only [lo]; rw [hpow]; omega
  have hhi2 : hi = 2 * (2 ^ (k - 3) * A - 1) := by
    dsimp only [hi, lo]; rw [hpow]; omega
  have hstep_lo : compStep lo = 2 ^ (k - 3) * A - 2 := by
    rw [compStep_even (by rw [hlo2]; omega), hlo2]; omega
  have hstep_hi : compStep hi = 2 ^ (k - 3) * A - 1 := by
    rw [compStep_even (by rw [hhi2]; omega), hhi2]; omega
  obtain ⟨d1, d2, o1, o2, _⟩ := binary_diamond_d1_all_k (r := r) hk1
  rw [show k - 1 - 2 = k - 3 by omega] at d1 d2 o1 o2
  have hhi_sub : 2 ^ (k - 3) * (4 * r + diamondM (k - 1)) - 2 + 1 = 2 ^ (k - 3) * A - 1 := by
    dsimp only [A] at hlo_base ⊢; omega
  rw [hhi_sub] at d2 o2
  have hsucc : k = (k - 1) + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsucc, compIter_succ, hstep_lo]; exact d1
  · rw [hsucc, compIter_succ, hstep_hi]; exact d2
  · rw [hsucc, oddCount_step_even (by rw [hlo2]; omega), hstep_lo]; exact o1
  · rw [hsucc, oddCount_step_even (by rw [hhi2]; omega), hstep_hi]; exact o2

private theorem diamondM_sub_two (k : ℕ) (hk : 2 ≤ k) : diamondM (k - 2) = diamondM k := by
  unfold diamondM
  by_cases h : k % 2 = 0
  · have h2 : (k - 2) % 2 = 0 := by omega
    simp only [h, h2, ↓reduceIte]
  · have h2 : (k - 2) % 2 ≠ 0 := by omega
    simp only [h, h2, ↓reduceIte]

/-- **All-`k ≥ 5` Infinite `d = 4` Diamond Family**: `4 * (lo_{d=1}(k-2), hi_{d=1}(k-2))`. -/
theorem binary_diamond_d4_all_k {k r : ℕ} (hk : 5 ≤ k) :
    let A := 4 * r + diamondM k
    let lo := 2 ^ (k - 2) * A - 8
    let hi := lo + 4
    let target := (3 ^ (k - 4) * A - 1) / 4
    compIter k lo = target ∧ compIter k hi = target ∧
      compOddCount k lo = k - 4 ∧ compOddCount k hi = k - 4 := by
  intro A lo hi target
  have hk2 : 4 ≤ k - 1 := by omega
  have hk2' : 3 ≤ k - 2 := by omega
  have hA : 1 ≤ A := by dsimp only [A, diamondM]; split_ifs <;> omega
  have h2km3 : 4 ≤ 2 ^ (k - 2) := by
    rw [show k - 2 = (k - 4) + 2 by omega, pow_add]
    have : 1 ≤ 2 ^ (k - 4) := Nat.one_le_two_pow
    nlinarith
  have hpow : 2 ^ (k - 2) * A = 2 * (2 ^ (k - 3) * A) := by
    rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']; ring
  have hm_eq : diamondM ((k - 1) - 1) = diamondM k := by
    rw [show (k - 1) - 1 = k - 2 by omega]; exact diamondM_sub_two k (by omega)
  have hlo2 : lo = 2 * (2 ^ (k - 3) * A - 4) := by
    dsimp only [lo]; rw [hpow]; omega
  have hhi2 : hi = 2 * (2 ^ (k - 3) * A - 4 + 2) := by
    dsimp only [hi, lo]; rw [hpow]; omega
  have hstep_lo : compStep lo = 2 ^ (k - 3) * A - 4 := by
    rw [compStep_even (by rw [hlo2]; omega), hlo2]; omega
  have hstep_hi : compStep hi = 2 ^ (k - 3) * A - 4 + 2 := by
    rw [compStep_even (by rw [hhi2]; omega), hhi2]; omega
  have hd2 := binary_diamond_d2_all_k (k := k - 1) (r := r) hk2
  dsimp only at hd2
  rw [hm_eq, show (k - 1) - 2 = k - 3 by omega, show (k - 1) - 3 = k - 4 by omega] at hd2
  have hsucc : k = (k - 1) + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsucc, compIter_succ, hstep_lo]; exact hd2.1
  · rw [hsucc, compIter_succ, hstep_hi]; exact hd2.2.1
  · rw [hsucc]; simp only [compOddCount, show lo % 2 = 0 by rw [hlo2]; omega,
      ↓reduceIte, zero_add, hstep_lo]; exact hd2.2.2.1
  · rw [hsucc]; simp only [compOddCount, show hi % 2 = 0 by rw [hhi2]; omega,
      ↓reduceIte, zero_add, hstep_hi]; exact hd2.2.2.2

/-- **All-`k ≥ 6` Infinite `d = 3` Diamond Family**:
`(lo, hi) = (2^(k-2)*(4r + m(k)) - 6, lo + 3)` enters the `d = 1` diamond at `k - 3` after 3
steps (`EOE` vs `OEE`), merging onto `(3^(k-4)*(4r + m(k)) - 1)/4`. -/
theorem binary_diamond_d3_all_k {k r : ℕ} (hk : 6 ≤ k) :
    let A := 4 * r + diamondM k
    let lo := 2 ^ (k - 2) * A - 6
    let hi := lo + 3
    let target := (3 ^ (k - 4) * A - 1) / 4
    compIter k lo = target ∧ compIter k hi = target ∧
      compOddCount k lo = k - 4 ∧ compOddCount k hi = k - 4 := by
  intro A lo hi target
  let B := 2 ^ (k - 5) * A
  have hA : 1 ≤ A := by dsimp only [A, diamondM]; split_ifs <;> omega
  have hB : 2 ≤ B := by
    dsimp only [B]
    have hpow : 2 ≤ 2 ^ (k - 5) := by
      rw [show k - 5 = (k - 6) + 1 by omega, pow_succ']
      have : 1 ≤ 2 ^ (k - 6) := Nat.one_le_two_pow
      omega
    nlinarith
  have hpow8 : 2 ^ (k - 2) * A = 8 * B := by
    dsimp only [B]; rw [show k - 2 = (k - 5) + 3 by omega, pow_add]; ring
  have hlo_8 : lo = 8 * (B - 1) + 2 := by dsimp only [lo]; rw [hpow8]; omega
  have hhi_8 : hi = 8 * (B - 1) + 5 := by dsimp only [hi, lo]; rw [hpow8]; omega
  have h3_lo : compIter 3 lo = 3 * B - 2 ∧ compOddCount 3 lo = 1 := by
    set X := B - 1
    have hBX : B = X + 1 := by omega
    rw [hlo_8, hBX]
    have h1 : compStep (8 * X + 2) = 4 * X + 1 := by rw [compStep_even (by omega)]; omega
    have h2 : compStep (4 * X + 1) = 6 * X + 2 := by rw [compStep_odd (by omega)]; omega
    have h3 : compStep (6 * X + 2) = 3 * X + 1 := by rw [compStep_even (by omega)]; omega
    refine ⟨?_, ?_⟩
    · rw [compIter_succ, h1, compIter_succ, h2, compIter_succ, h3, compIter_zero]; omega
    · rw [show (3 : ℕ) = (0 + 1 + 1) + 1 by rfl, oddCount_step_even (by omega), h1,
        oddCount_step_odd (by omega), h2, oddCount_step_even (by omega), h3, compOddCount]
  have h3_hi : compIter 3 hi = 3 * B - 1 ∧ compOddCount 3 hi = 1 := by
    set X := B - 1
    have hBX : B = X + 1 := by omega
    rw [hhi_8, hBX]
    have h1 : compStep (8 * X + 5) = 12 * X + 8 := by rw [compStep_odd (by omega)]; omega
    have h2 : compStep (12 * X + 8) = 6 * X + 4 := by rw [compStep_even (by omega)]; omega
    have h3 : compStep (6 * X + 4) = 3 * X + 2 := by rw [compStep_even (by omega)]; omega
    refine ⟨?_, ?_⟩
    · rw [compIter_succ, h1, compIter_succ, h2, compIter_succ, h3, compIter_zero]; omega
    · rw [show (3 : ℕ) = (0 + 1 + 1) + 1 by rfl, oddCount_step_odd (by omega), h1,
        oddCount_step_even (by omega), h2, oddCount_step_even (by omega), h3, compOddCount]
  -- Reduce 3 * B = 2^(k-5) * (3 * A) to d=1 at (k - 3)
  let r' := if k % 2 = 0 then 3 * r else 3 * r + 2
  have h3A : 3 * A = 4 * r' + diamondM (k - 3) := by
    dsimp only [A, r', diamondM]
    by_cases hk2 : k % 2 = 0
    · have hk3 : (k - 3) % 2 ≠ 0 := by omega
      simp only [hk2, hk3, ↓reduceIte]; ring
    · have hk3 : (k - 3) % 2 = 0 := by omega
      simp only [hk2, hk3, ↓reduceIte]; ring
  have h3B_eq : 3 * B = 2 ^ ((k - 3) - 2) * (4 * r' + diamondM (k - 3)) := by
    dsimp only [B]; rw [show (k - 3) - 2 = k - 5 by omega, ← h3A]; ring
  have htarget_eq : (3 ^ ((k - 3) - 2) * (4 * r' + diamondM (k - 3)) - 1) / 4 = target := by
    dsimp only [target]
    rw [show (k - 3) - 2 = k - 5 by omega, ← h3A,
      show 3 ^ (k - 5) * (3 * A) = 3 ^ (k - 4) * A by
        rw [show k - 4 = (k - 5) + 1 by omega, pow_succ']; ring]
  have hd1 := binary_diamond_d1_all_k (k := k - 3) (r := r') (by omega)
  dsimp only at hd1
  rw [← h3B_eq, htarget_eq] at hd1
  have h3B1 : 3 * B - 2 + 1 = 3 * B - 1 := by
    have : 1 ≤ 3 * B := by omega
    omega
  rw [h3B1] at hd1
  have hkadd : k = (k - 3) + 3 := by omega
  have hkadd' : k = 3 + (k - 3) := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hkadd, compIter_add, h3_lo.1]; exact hd1.1
  · rw [hkadd, compIter_add, h3_hi.1]; exact hd1.2.1
  · rw [hkadd', compOddCount_add_right, h3_lo.2, h3_lo.1, hd1.2.2.1]; omega
  · rw [hkadd', compOddCount_add_right, h3_hi.2, h3_hi.1, hd1.2.2.2.1]; omega

/-- Base `k = 5` infinite family for `d = 5`: `(32r + 16, 32r + 21) ↦ 3r + 2`. -/
theorem binary_diamond_d5_k5 (r : ℕ) :
    compIter 5 (32 * r + 16) = 3 * r + 2 ∧
      compIter 5 (32 * r + 21) = 3 * r + 2 ∧
      compOddCount 5 (32 * r + 16) = 1 ∧
      compOddCount 5 (32 * r + 21) = 1 := by
  have hla : compStep (32 * r + 16) = 16 * r + 8 := by rw [compStep_even (by omega)]; omega
  have hlb : compStep (16 * r + 8) = 8 * r + 4 := by rw [compStep_even (by omega)]; omega
  have hlc : compStep (8 * r + 4) = 4 * r + 2 := by rw [compStep_even (by omega)]; omega
  have hld : compStep (4 * r + 2) = 2 * r + 1 := by rw [compStep_even (by omega)]; omega
  have hle : compStep (2 * r + 1) = 3 * r + 2 := by rw [compStep_odd (by omega)]; omega
  have hha : compStep (32 * r + 21) = 48 * r + 32 := by rw [compStep_odd (by omega)]; omega
  have hhb : compStep (48 * r + 32) = 24 * r + 16 := by rw [compStep_even (by omega)]; omega
  have hhc : compStep (24 * r + 16) = 12 * r + 8 := by rw [compStep_even (by omega)]; omega
  have hhd : compStep (12 * r + 8) = 6 * r + 4 := by rw [compStep_even (by omega)]; omega
  have hhe : compStep (6 * r + 4) = 3 * r + 2 := by rw [compStep_even (by omega)]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [compIter_succ, hla, compIter_succ, hlb, compIter_succ, hlc,
      compIter_succ, hld, compIter_succ, hle, compIter_zero]
  · rw [compIter_succ, hha, compIter_succ, hhb, compIter_succ, hhc,
      compIter_succ, hhd, compIter_succ, hhe, compIter_zero]
  · rw [show (5 : ℕ) = 4 + 1 by rfl, oddCount_step_even (by omega), hla,
      oddCount_step_even (by omega), hlb, oddCount_step_even (by omega), hlc,
      oddCount_step_even (by omega), hld, oddCount_step_odd (by omega), compOddCount]
  · rw [show (5 : ℕ) = 4 + 1 by rfl, oddCount_step_odd (by omega), hha,
      oddCount_step_even (by omega), hhb, oddCount_step_even (by omega), hhc,
      oddCount_step_even (by omega), hhd, oddCount_step_even (by omega), compOddCount]

/-- **All-`k ≥ 6` Infinite `d = 5` Diamond Family**:
`(lo, hi) = (2^(k-2)*(4r + m(k)) - 8, lo + 5)` follows `'EEE'+'O'^(k-5)+'EO'` vs `'OEE'+'O'^(k-5)+'EE'`
and merges onto `(3^(k-4)*(4r + m(k)) - 1)/4`. -/
theorem binary_diamond_d5_all_k {k r : ℕ} (hk : 6 ≤ k) :
    let A := 4 * r + diamondM k
    let lo := 2 ^ (k - 2) * A - 8
    let hi := lo + 5
    let target := (3 ^ (k - 4) * A - 1) / 4
    compIter k lo = target ∧ compIter k hi = target ∧
      compOddCount k lo = k - 4 ∧ compOddCount k hi = k - 4 := by
  intro A lo hi target
  let B := 2 ^ (k - 5) * A
  have hA : 1 ≤ A := by dsimp only [A, diamondM]; split_ifs <;> omega
  have hB : 1 ≤ B := by
    dsimp only [B]; have : 1 ≤ 2 ^ (k - 5) := Nat.one_le_two_pow; nlinarith
  have hpow8 : 2 ^ (k - 2) * A = 8 * B := by
    dsimp only [B]; rw [show k - 2 = (k - 5) + 3 by omega, pow_add]; ring
  have hlo_8 : lo = 8 * (B - 1) := by dsimp only [lo]; rw [hpow8]; omega
  have hhi_8 : hi = 8 * (B - 1) + 5 := by dsimp only [hi, lo]; rw [hpow8]; omega
  have h3_lo : compIter 3 lo = B - 1 ∧ compOddCount 3 lo = 0 := by
    set X := B - 1
    rw [hlo_8]
    have h1 : compStep (8 * X) = 4 * X := by rw [compStep_even (by omega)]; omega
    have h2 : compStep (4 * X) = 2 * X := by rw [compStep_even (by omega)]; omega
    have h3 : compStep (2 * X) = X := by rw [compStep_even (by omega)]; omega
    refine ⟨?_, ?_⟩
    · rw [compIter_succ, h1, compIter_succ, h2, compIter_succ, h3, compIter_zero]
    · rw [show (3 : ℕ) = 2 + 1 by rfl, oddCount_step_even (by omega), h1,
        oddCount_step_even (by omega), h2, oddCount_step_even (by omega), compOddCount]
  have h3_hi : compIter 3 hi = 3 * B - 1 ∧ compOddCount 3 hi = 1 := by
    set X := B - 1
    have hBX : B = X + 1 := by omega
    rw [hhi_8, hBX]
    have h1 : compStep (8 * X + 5) = 12 * X + 8 := by rw [compStep_odd (by omega)]; omega
    have h2 : compStep (12 * X + 8) = 6 * X + 4 := by rw [compStep_even (by omega)]; omega
    have h3 : compStep (6 * X + 4) = 3 * X + 2 := by rw [compStep_even (by omega)]; omega
    refine ⟨?_, ?_⟩
    · rw [compIter_succ, h1, compIter_succ, h2, compIter_succ, h3, compIter_zero]; omega
    · rw [show (3 : ℕ) = 2 + 1 by rfl, oddCount_step_odd (by omega), h1,
        oddCount_step_even (by omega), h2, oddCount_step_even (by omega), h3, compOddCount]
  have hmod4 : (3 ^ (k - 4) * A) % 4 = 1 := by
    have h34 : (3 ^ (k - 4) * A) % 4 = (3 ^ (k - 2) * A) % 4 := by
      have : 3 ^ (k - 2) = 9 * 3 ^ (k - 4) := by
        rw [show k - 2 = (k - 4) + 2 by omega, pow_add]; ring
      rw [this, mul_assoc, Nat.mul_mod]; norm_num [Nat.mul_mod]
    rw [h34]; exact three_pow_mul_diamondM_mod_four k r (by omega)
  have htarget : 4 * target + 1 = 3 ^ (k - 4) * A := by
    dsimp only [target]
    have h1 : 1 ≤ 3 ^ (k - 4) := Nat.one_le_pow _ _ (by decide)
    have : 1 ≤ 3 ^ (k - 4) * A := by nlinarith
    omega
  have hmid_lo := compIter_odd_block (k - 5) A hA
  have hmid_hi := compIter_odd_block (k - 5) (3 * A) (by omega)
  have h3pow_eq : 3 ^ (k - 5) * (3 * A) = 3 ^ (k - 4) * A := by
    rw [show k - 4 = (k - 5) + 1 by omega, pow_succ']; ring
  let u := (3 ^ (k - 5) * A - 3) / 4
  have hu_eq : 3 ^ (k - 5) * A = 4 * u + 3 := by
    have : 3 * (3 ^ (k - 5) * A) = 4 * target + 1 := by
      calc 3 * (3 ^ (k - 5) * A) = 3 ^ (k - 4) * A := by
            rw [show k - 4 = (k - 5) + 1 by omega, pow_succ']; ring
        _ = 4 * target + 1 := htarget.symm
    dsimp only [u]; omega
  have hqt_u : target = 3 * u + 2 := by
    have : 3 * (3 ^ (k - 5) * A) = 4 * target + 1 := by
      calc 3 * (3 ^ (k - 5) * A) = 3 ^ (k - 4) * A := by
            rw [show k - 4 = (k - 5) + 1 by omega, pow_succ']; ring
        _ = 4 * target + 1 := htarget.symm
    rw [hu_eq] at this; omega
  have hsplit : k = 2 + ((k - 5) + 3) := by omega
  have hlo_eo : compIter 2 (4 * u + 2) = 3 * u + 2 ∧ compOddCount 2 (4 * u + 2) = 1 := by
    have h1 : compStep (4 * u + 2) = 2 * u + 1 := by rw [compStep_even (by omega)]; omega
    have h2 : compStep (2 * u + 1) = 3 * u + 2 := by rw [compStep_odd (by omega)]; omega
    refine ⟨by rw [compIter_succ, h1, compIter_succ, h2, compIter_zero], ?_⟩
    rw [show (2 : ℕ) = 1 + 1 by rfl, oddCount_step_even (by omega), h1,
      oddCount_step_odd (by omega), compOddCount]
  have hhi_ee : compIter 2 (4 * target) = target ∧ compOddCount 2 (4 * target) = 0 := by
    have h1 : compStep (4 * target) = 2 * target := by rw [compStep_even (by omega)]; omega
    have h2 : compStep (2 * target) = target := by rw [compStep_even (by omega)]; omega
    refine ⟨by rw [compIter_succ, h1, compIter_succ, h2, compIter_zero], ?_⟩
    rw [show (2 : ℕ) = 1 + 1 by rfl, oddCount_step_even (by omega), h1,
      oddCount_step_even (by omega), compOddCount]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsplit, compIter_add, compIter_add, h3_lo.1]
    change compIter 2 (compIter (k - 5) (2 ^ (k - 5) * A - 1)) = target
    rw [hmid_lo.1, hu_eq, show 4 * u + 3 - 1 = 4 * u + 2 by omega, hlo_eo.1, ← hqt_u]
  · rw [hsplit, compIter_add, compIter_add, h3_hi.1]
    rw [show 3 * B = 2 ^ (k - 5) * (3 * A) by dsimp only [B]; ring, hmid_hi.1, h3pow_eq,
      show 3 ^ (k - 4) * A - 1 = 4 * target by omega, hhi_ee.1]
  · rw [show k = (3 + (k - 5)) + 2 by omega, compOddCount_add_right]
    have ha : compOddCount (3 + (k - 5)) lo = k - 5 := by
      rw [compOddCount_add_right 3 (k - 5) lo, h3_lo.2, h3_lo.1]
      change 0 + compOddCount (k - 5) (2 ^ (k - 5) * A - 1) = k - 5
      rw [hmid_lo.2, zero_add]
    have hb : compIter (3 + (k - 5)) lo = 4 * u + 2 := by
      rw [Nat.add_comm 3 (k - 5), compIter_add, h3_lo.1]
      change compIter (k - 5) (2 ^ (k - 5) * A - 1) = 4 * u + 2
      rw [hmid_lo.1, hu_eq]; omega
    rw [ha, hb, hlo_eo.2]; omega
  · rw [show k = (3 + (k - 5)) + 2 by omega, compOddCount_add_right]
    have ha : compOddCount (3 + (k - 5)) hi = 1 + (k - 5) := by
      rw [compOddCount_add_right 3 (k - 5) hi, h3_hi.2, h3_hi.1]
      rw [show 3 * B = 2 ^ (k - 5) * (3 * A) by dsimp only [B]; ring, hmid_hi.2]
    have hb : compIter (3 + (k - 5)) hi = 4 * target := by
      rw [Nat.add_comm 3 (k - 5), compIter_add, h3_hi.1]
      rw [show 3 * B = 2 ^ (k - 5) * (3 * A) by dsimp only [B]; ring, hmid_hi.1, h3pow_eq]; omega
    rw [ha, hb, hhi_ee.2]; omega

/-! ### Cumulative Finite-Horizon Lower Density Bound `≥ 1/4 - 2^{-K}` -/

/-- Exact residue class mod `2^k` in the `d = 1` diamond family for horizon `k ≥ 3`. -/
def diamondResidue (k : ℕ) : ℕ :=
  2 ^ (k - 2) * diamondM k - 2

private theorem diamondResidue_lt (k : ℕ) (hk : 3 ≤ k) :
    diamondResidue k < 2 ^ k := by
  unfold diamondResidue diamondM
  have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  have hpow : 2 ^ k = 2 ^ (k - 2) * 4 := by
    conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
    norm_num
  rw [hpow]
  split_ifs <;> omega

private theorem diamondResidue_mod_sub1 (k : ℕ) (hk : 3 ≤ k) :
    (diamondResidue k + 2) % 2 ^ (k - 1) = 2 ^ (k - 2) := by
  unfold diamondResidue diamondM
  have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  have hpow : 2 ^ (k - 1) = 2 ^ (k - 2) * 2 := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
  split_ifs
  · have hpos : 2 ≤ 2 ^ (k - 2) * 1 := by
      rw [mul_one, show k - 2 = (k - 3) + 1 by omega, pow_succ]
      have : 1 ≤ 2 ^ (k - 3) := Nat.one_le_two_pow
      omega
    rw [Nat.sub_add_cancel hpos, mul_one, hpow]
    exact Nat.mod_eq_of_lt (by omega)
  · have hpos : 2 ≤ 2 ^ (k - 2) * 3 := by nlinarith
    rw [Nat.sub_add_cancel hpos, hpow]
    have hsplit : 2 ^ (k - 2) * 3 = 2 ^ (k - 2) * 2 * 1 + 2 ^ (k - 2) := by ring
    rw [hsplit, Nat.mul_add_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

/-- Residue class at level `k` (`3 ≤ k ≤ K`) lifted into `Fin (2^K)`. -/
def diamondBucket (K k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (K - k))).image (fun r => 2 ^ k * r + diamondResidue k)

private theorem diamondBucket_card (K k : ℕ) (_hk : 3 ≤ k) (_hkK : k ≤ K) :
    (diamondBucket K k).card = 2 ^ (K - k) := by
  unfold diamondBucket
  rw [Finset.card_image_of_injective _ (fun a b hab => by
    have h2 : 0 < 2 ^ k := Nat.two_pow_pos k
    exact Nat.eq_of_mul_eq_mul_left h2 (by omega)), Finset.card_range]

private theorem diamondBucket_subset_range (K k : ℕ) (hk : 3 ≤ k) (hkK : k ≤ K) :
    ∀ x ∈ diamondBucket K k, x < 2 ^ K := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
  have hrlt : r < 2 ^ (K - k) := Finset.mem_range.mp hr
  have hdlt : diamondResidue k < 2 ^ k := diamondResidue_lt k hk
  have hpow : 2 ^ K = 2 ^ k * 2 ^ (K - k) := by
    conv_lhs => rw [show K = k + (K - k) by omega, pow_add]
  rw [hpow]
  have : 2 ^ k * r + diamondResidue k < 2 ^ k * (r + 1) := by rw [mul_add, mul_one]; omega
  have : 2 ^ k * (r + 1) ≤ 2 ^ k * 2 ^ (K - k) := Nat.mul_le_mul_left _ hrlt
  omega

private theorem diamondBucket_disjoint {K k₁ k₂ : ℕ}
    (h1 : 3 ≤ k₁) (h2 : 3 ≤ k₂) (h12 : k₁ < k₂) :
    Disjoint (diamondBucket K k₁) (diamondBucket K k₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_image.mp hx1 with ⟨r₁, _, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨r₂, _, heq⟩
  have h_mod1 : (2 ^ k₁ * r₁ + diamondResidue k₁ + 2) % 2 ^ (k₁ - 1) = 2 ^ (k₁ - 2) := by
    have hdiv : 2 ^ (k₁ - 1) ∣ 2 ^ k₁ := Nat.pow_dvd_pow 2 (by omega)
    rcases hdiv with ⟨c, hc⟩
    rw [show 2 ^ k₁ * r₁ + diamondResidue k₁ + 2 =
        2 ^ (k₁ - 1) * (c * r₁) + (diamondResidue k₁ + 2) by rw [hc]; ring,
      Nat.mul_add_mod_self_left, diamondResidue_mod_sub1 k₁ h1]
  have h_mod2 : (2 ^ k₂ * r₂ + diamondResidue k₂ + 2) % 2 ^ (k₁ - 1) = 0 := by
    have hdvd1 : 2 ^ (k₁ - 1) ∣ 2 ^ k₂ :=
      Nat.pow_dvd_pow 2 (by omega)
    have hdvd2 : 2 ^ (k₁ - 1) ∣ 2 ^ (k₂ - 2) :=
      Nat.pow_dvd_pow 2 (by omega)
    have hres_pos : 2 ≤ 2 ^ (k₂ - 2) * diamondM k₂ := by
      have hm1 : 1 ≤ diamondM k₂ := by unfold diamondM; split_ifs <;> omega
      have : 2 ≤ 2 ^ (k₂ - 2) := by
        rw [show k₂ - 2 = (k₂ - 3) + 1 by omega, pow_succ]
        have := Nat.one_le_two_pow (n := k₂ - 3); omega
      nlinarith
    have hsum : 2 ^ k₂ * r₂ + diamondResidue k₂ + 2 =
        2 ^ k₂ * r₂ + 2 ^ (k₂ - 2) * diamondM k₂ := by
      unfold diamondResidue; omega
    rw [hsum]
    rcases hdvd1 with ⟨a, ha⟩
    rcases hdvd2 with ⟨b, hb⟩
    rw [show 2 ^ k₂ * r₂ + 2 ^ (k₂ - 2) * diamondM k₂ =
        2 ^ (k₁ - 1) * (a * r₂ + b * diamondM k₂) by rw [ha, hb]; ring,
      Nat.mul_mod_right]
  have heq2 : 2 ^ k₂ * r₂ + diamondResidue k₂ + 2 = 2 ^ k₁ * r₁ + diamondResidue k₁ + 2 := by
    rw [heq]
  rw [heq2, h_mod1] at h_mod2
  have hpos : 0 < 2 ^ (k₁ - 2) := Nat.two_pow_pos _
  omega

/-- Union of all disjoint consecutive `d = 1` diamond residue classes of depth `3 ≤ k ≤ K` mod `2^K`. -/
def diamondUnion (K : ℕ) : Finset ℕ :=
  (Finset.Icc 3 K).biUnion (diamondBucket K)

private theorem diamondUnion_card (K : ℕ) (hK : 3 ≤ K) :
    (diamondUnion K).card = 2 ^ (K - 2) - 1 := by
  unfold diamondUnion
  rw [Finset.card_biUnion (fun k₁ _ k₂ _ hne => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact diamondBucket_disjoint (Finset.mem_Icc.mp ‹k₁ ∈ Finset.Icc 3 K›).1
        (Finset.mem_Icc.mp ‹k₂ ∈ Finset.Icc 3 K›).1 hlt
    · exact (diamondBucket_disjoint (Finset.mem_Icc.mp ‹k₂ ∈ Finset.Icc 3 K›).1
        (Finset.mem_Icc.mp ‹k₁ ∈ Finset.Icc 3 K›).1 hgt).symm)]
  have hsum : ∑ k ∈ Finset.Icc 3 K, (diamondBucket K k).card =
      ∑ k ∈ Finset.Icc 3 K, 2 ^ (K - k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    exact diamondBucket_card K k hk'.1 hk'.2
  rw [hsum]
  have hbij : ∑ k ∈ Finset.Icc 3 K, 2 ^ (K - k) = ∑ i ∈ Finset.range (K - 2), 2 ^ i := by
    refine Finset.sum_bij (fun k _ => K - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      refine ⟨K - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _; rfl
  rw [hbij]
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range m, 2 ^ i = 2 ^ m - 1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
  exact hgeom (K - 2)

/-- **All-`K ≥ 3` Cumulative `1/4 - 2^{-K}` Consecutive Coalescence Lower Density Theorem**:
Unconditionally for EVERY horizon `K ≥ 3`, the disjoint union of the `d = 1` diamond families for
`3 ≤ k ≤ K` gives lower natural density `≥ 1/4 - 1/2^K` for consecutive `(n, n + 1)`
compressed coalescence, Collatz coalescence at step `2 * K - 2`, and equal `totalStoppingTime`. -/
theorem consecutive_coalescence_lower_density_ge (K : ℕ) (hK : 3 ≤ K) :
    (1 : ℝ) / 4 - 1 / (2 : ℝ) ^ K ≤
      lowerNatDensity (fun n : ℕ =>
        compIter K n = compIter K (n + 1) ∧
        collatzIter (2 * K - 2) n = collatzIter (2 * K - 2) (n + 1) ∧
        (ReachesOne n ↔ ReachesOne (n + 1)) ∧
        totalStoppingTime n = totalStoppingTime (n + 1)) := by
  have hM : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hd_sub : ∀ x ∈ diamondUnion K, x < 2 ^ K := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxk⟩
    have hk' := Finset.mem_Icc.mp hk
    exact diamondBucket_subset_range K k hk'.1 hk'.2 x hxk
  have hcard : ((diamondUnion K).card : ℝ) / ((2 ^ K : ℕ) : ℝ) = (1 : ℝ) / 4 - 1 / (2 : ℝ) ^ K := by
    rw [diamondUnion_card K hK]
    have h1 : 1 ≤ 2 ^ (K - 2) := Nat.one_le_two_pow
    have hpow2 : 2 ^ K = 4 * 2 ^ (K - 2) := by
      conv_lhs => rw [show K = (K - 2) + 2 by omega, pow_add]
      ring
    rw [Nat.cast_sub h1]; push_cast
    have hpowR : (2 : ℝ) ^ K = 4 * (2 : ℝ) ^ (K - 2) := by exact_mod_cast hpow2
    rw [hpowR]
    have h2km2_ne : (2 : ℝ) ^ (K - 2) ≠ 0 := by positivity
    field_simp [h2km2_ne]
  rw [← hcard]
  refine lowerNatDensity_ge_of_mod_set hM (diamondUnion K) hd_sub (2 ^ (K - 2))
    fun q hq x hx => ?_
  rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxk⟩
  have hk' := Finset.mem_Icc.mp hk
  rcases Finset.mem_image.mp hxk with ⟨r, hr, rfl⟩
  let R := 2 ^ (K - k) * q + r
  have hrew : 2 ^ K * q + (2 ^ k * r + diamondResidue k) = 2 ^ k * R + diamondResidue k := by
    dsimp only [R]
    rw [show 2 ^ K = 2 ^ k * 2 ^ (K - k) by conv_lhs => rw [show K = k + (K - k) by omega, pow_add]]
    ring
  have hbase : 2 ^ k * R + diamondResidue k = 2 ^ (k - 2) * (4 * R + diamondM k) - 2 := by
    unfold diamondResidue
    have hpowk : 2 ^ k = 2 ^ (k - 2) * 4 := by
      rw [show k = (k - 2) + 2 by omega, pow_add]; norm_num
    have h1 : 1 ≤ diamondM k := by unfold diamondM; split_ifs <;> omega
    have h2 : 2 ≤ 2 ^ (k - 2) := by
      rw [show k - 2 = (k - 3) + 1 by omega, pow_succ]
      have := Nat.one_le_two_pow (n := k - 3); omega
    have h22 : 2 ≤ 2 ^ (k - 2) * diamondM k := by nlinarith
    have hdist : 2 ^ (k - 2) * (4 * R + diamondM k) =
        2 ^ (k - 2) * 4 * R + 2 ^ (k - 2) * diamondM k := by ring
    rw [hdist, ← hpowk]; omega
  rw [hrew, hbase]
  obtain ⟨hlo, hhi, holo, hohi, _⟩ := binary_diamond_d1_all_k (k := k) (r := R) hk'.1
  have hcompK : compIter K (2 ^ (k - 2) * (4 * R + diamondM k) - 2) =
      compIter K (2 ^ (k - 2) * (4 * R + diamondM k) - 2 + 1) := by
    rw [show K = (K - k) + k by omega, compIter_add, compIter_add, hlo, hhi]
  have hcolT : collatzIter (k + compOddCount k (2 ^ (k - 2) * (4 * R + diamondM k) - 2))
        (2 ^ (k - 2) * (4 * R + diamondM k) - 2) =
      collatzIter (k + compOddCount k (2 ^ (k - 2) * (4 * R + diamondM k) - 2))
        (2 ^ (k - 2) * (4 * R + diamondM k) - 2 + 1) :=
    collatzIter_eq_of_comp_eq (holo.trans hohi.symm) (hlo.trans hhi.symm)
  have hT_le : k + compOddCount k (2 ^ (k - 2) * (4 * R + diamondM k) - 2) ≤ 2 * K - 2 := by
    rw [holo]; omega
  have heq_col : collatzIter (2 * K - 2) (2 ^ (k - 2) * (4 * R + diamondM k) - 2) =
      collatzIter (2 * K - 2) (2 ^ (k - 2) * (4 * R + diamondM k) - 2 + 1) := by
    have hdiff := collatzIter_tail_eq_of_eq hcolT
      ((2 * K - 2) - (k + compOddCount k (2 ^ (k - 2) * (4 * R + diamondM k) - 2)))
    rwa [Nat.sub_add_cancel hT_le] at hdiff
  have hn_big : 2 ^ (2 * K - 2) ≤ 2 ^ (k - 2) * (4 * R + diamondM k) - 2 := by
    have hpow2K : 2 ^ (2 * K - 2) = 2 ^ K * 2 ^ (K - 2) := by
      rw [show 2 * K - 2 = K + (K - 2) by omega, pow_add]
    have hpowkK : 2 ^ (k - 2) * 4 * 2 ^ (K - k) = 2 ^ K := by
      rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, ← pow_add, show k - 2 + 2 + (K - k) = K by omega]
    have hres : 2 ≤ 2 ^ (k - 2) * diamondM k := by
      have h2k : 2 ≤ 2 ^ (k - 2) := by
        rw [show k - 2 = (k - 3) + 1 by omega, pow_succ]
        have := Nat.one_le_two_pow (n := k - 3); omega
      have hm1 : 1 ≤ diamondM k := by unfold diamondM; split_ifs <;> omega
      calc 2 ≤ 2 ^ (k - 2) := h2k
        _ = 2 ^ (k - 2) * 1 := (mul_one _).symm
        _ ≤ 2 ^ (k - 2) * diamondM k := Nat.mul_le_mul_left _ hm1
    have hres2 : 2 ≤ 2 ^ (k - 2) * (4 * r + diamondM k) :=
      le_trans hres (Nat.mul_le_mul_left _ (by omega))
    have hmain : 2 ^ K * q ≤ 2 ^ (k - 2) * (4 * R + diamondM k) - 2 := by
      dsimp only [R]
      have hdist : 2 ^ (k - 2) * (4 * (2 ^ (K - k) * q + r) + diamondM k) =
          (2 ^ (k - 2) * 4 * 2 ^ (K - k)) * q + 2 ^ (k - 2) * (4 * r + diamondM k) := by ring
      rw [hdist, hpowkK]
      omega
    have hqge : 2 ^ (2 * K - 2) ≤ 2 ^ K * q := by
      rw [hpow2K]; exact Nat.mul_le_mul_left _ hq
    exact le_trans hqge hmain
  exact ⟨hcompK, heq_col, reachesOne_iff_of_collatzIter_eq heq_col,
    totalStoppingTime_eq_of_collatzIter_eq hn_big (Nat.le_trans hn_big (Nat.le_succ _)) heq_col⟩

/-! ### Certified `Fin (2^{12})` (`2443 / 4096 > 59 / 100`) & `Fin (2^{16})` (`63816 / 65536 > 97 / 100`) Coverage -/

/-- Exact Terras coefficient survival predicate up to horizon `K`:
`2^t ≤ 3^(compOddCount t r)` for every `1 ≤ t ≤ K`. -/
def IsCoeffSurv (K r : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ K → 2 ^ t ≤ 3 ^ compOddCount t r

private def takeN : ℕ → List α → List α
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: takeN n xs

private theorem takeN_map {α β : Type} (f : α → β) (n : ℕ) (xs : List α) :
    takeN n (xs.map f) = (takeN n xs).map f := by
  induction n generalizing xs with
  | zero => simp [takeN]
  | succ n ih =>
      cases xs with
      | nil => simp [takeN]
      | cons x xs => simp [takeN, ih]

private theorem takeN_range (n m : ℕ) :
    takeN n (List.range m) = List.range (min n m) := by
  induction n generalizing m with
  | zero => simp [takeN]
  | succ n ih =>
      cases m with
      | zero => simp [takeN]
      | succ m =>
          have h1 : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
            rw [List.range_succ_eq_map]
          have h2 : List.range (min (n + 1) (m + 1)) = 0 :: (List.range (min n m)).map (· + 1) := by
            rw [show min (n + 1) (m + 1) = min n m + 1 by omega, List.range_succ_eq_map]
          rw [h1, takeN, takeN_map, ih, h2]

private def hasCoalWithin15 (st : ℕ → ℕ × ℕ) (r : ℕ) : Bool :=
  (List.range 15).any fun j =>
    let d := j + 1
    (r + d < 4096) && (st (r + d) == st r)

private def walk12Aux (st : ℕ → ℕ × ℕ) : ℕ → ℕ → List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | 0, r, next15 =>
      let s := st r
      let hit := next15.any (fun p => p == s)
      (if hit then 1 else 0, s :: takeN 14 next15)
  | rem + 1, r, next15 =>
      let (cntR, mid) := walk12Aux st rem (r + 2 ^ rem) next15
      let (cntL, head) := walk12Aux st rem r mid
      (cntL + cntR, head)

private def st12 (i : ℕ) : ℕ × ℕ :=
  (compIter 12 i, compOddCount 12 i)

private def tail12At (st : ℕ → ℕ × ℕ) (r : ℕ) : List (ℕ × ℕ) :=
  (List.range (min 15 (4096 - r))).map (fun i => st (r + i))

private theorem walk12Aux_spec (st : ℕ → ℕ × ℕ) (rem r : ℕ) (hbound : r + 2 ^ rem ≤ 4096) :
    walk12Aux st rem r (tail12At st (r + 2 ^ rem)) =
      (((Finset.Ico r (r + 2 ^ rem)).filter (fun x => hasCoalWithin15 st x = true)).card,
        tail12At st r) := by
  induction rem generalizing r with
  | zero =>
      have hr : r < 4096 := by simpa using hbound
      have hhead : st r :: takeN 14 (tail12At st (r + 1)) = tail12At st r := by
        dsimp only [tail12At]
        rw [takeN_map, takeN_range]
        have hmin14 : min 14 (min 15 (4096 - (r + 1))) = min 14 (4096 - (r + 1)) := by omega
        have hlen : min 15 (4096 - r) = min 14 (4096 - (r + 1)) + 1 := by omega
        rw [hmin14, hlen, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero]
        congr 1
        apply List.map_congr_left
        intro i _
        dsimp only [Function.comp_def]
        congr 1
        omega
      have hhit : (tail12At st (r + 1)).any (fun p => p == st r) = hasCoalWithin15 st r := by
        dsimp only [tail12At, hasCoalWithin15]
        rw [List.any_map, Bool.eq_iff_iff]
        simp only [List.any_eq_true, List.mem_range, Function.comp_def,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro ⟨j, hj, hp⟩
          obtain ⟨hj15, hjr⟩ := Nat.lt_min.mp hj
          refine ⟨j, hj15, ⟨by omega, ?_⟩⟩
          rwa [show r + (j + 1) = r + 1 + j by omega]
        · rintro ⟨j, hj, ⟨hlt, hp⟩⟩
          refine ⟨j, Nat.lt_min.mpr ⟨hj, by omega⟩, ?_⟩
          rwa [show r + 1 + j = r + (j + 1) by omega]
      dsimp only [walk12Aux]
      rw [show r + 2 ^ 0 = r + 1 by omega]
      change (if (tail12At st (r + 1)).any (fun p => p == st r) then 1 else 0,
          st r :: takeN 14 (tail12At st (r + 1))) = _
      rw [hhead, hhit, show Finset.Ico r (r + 1) = {r} from Nat.Ico_succ_singleton r]
      by_cases hc : hasCoalWithin15 st r = true
      · have hflt : Finset.filter (fun x => hasCoalWithin15 st x = true) {r} = {r} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hc⟩⟩
        rw [hflt, Finset.card_singleton]; simp [hc]
      · have hflt : Finset.filter (fun x => hasCoalWithin15 st x = true) {r} = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          exact fun ⟨hx, hxt⟩ => hc (hx ▸ hxt)
        rw [hflt, Finset.card_empty]; simp [hc]
  | succ rem ih =>
      have hpow_pos : 1 ≤ 2 ^ rem := Nat.one_le_two_pow
      have hpow : 2 ^ (rem + 1) = 2 ^ rem + 2 ^ rem := by rw [pow_succ]; ring
      have hmid : r + 2 ^ rem + 2 ^ rem ≤ 4096 := by rw [Nat.add_assoc, ← hpow]; exact hbound
      have hR := ih (r + 2 ^ rem) hmid
      have hL := ih r (by omega)
      have hR' : walk12Aux st rem (r + 2 ^ rem) (tail12At st (r + 2 ^ (rem + 1))) =
          ({x ∈ Finset.Ico (r + 2 ^ rem) (r + 2 ^ (rem + 1)) | hasCoalWithin15 st x = true}.card,
            tail12At st (r + 2 ^ rem)) := by
        simpa only [hpow, Nat.add_assoc] using hR
      dsimp only [walk12Aux]
      rw [hR', hL]
      congr 1
      have hunion : Finset.Ico r (r + 2 ^ (rem + 1)) =
          Finset.Ico r (r + 2 ^ rem) ∪ Finset.Ico (r + 2 ^ rem) (r + 2 ^ (rem + 1)) :=
        (Finset.Ico_union_Ico_eq_Ico (by omega) (by rw [hpow]; omega)).symm
      have hdisj : Disjoint (Finset.Ico r (r + 2 ^ rem))
          (Finset.Ico (r + 2 ^ rem) (r + 2 ^ (rem + 1))) :=
        Finset.Ico_disjoint_Ico_consecutive r (r + 2 ^ rem) _
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj)]

private theorem coal12WalkAux_val : (walk12Aux st12 12 0 []).1 = 2443 := rfl

/-- **Pure-Kernel `Fin (2^{12})` Coalescence Density Certificate (`2,443 / 4,096 > 59 / 100`)**:
For `1 ≤ d ≤ 15` at depth `K = 12`, strictly more than `59%` (`2,443 / 4,096`) of all residues
mod `2^{12}` coalesce forward with a partner `r + d < 2^{12}` at step `12`. -/
theorem fin12_coal_ge_59_100 :
    let coalSet := (Finset.univ : Finset (Fin 4096)).filter (fun r =>
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ 15 ∧ r.val + d < 4096 ∧
        compIter 12 (r.val + d) = compIter 12 r.val ∧
        compOddCount 12 (r.val + d) = compOddCount 12 r.val)
    coalSet.card = 2443 ∧ 59 * 4096 < 100 * coalSet.card := by
  intro coalSet
  have hspec := walk12Aux_spec st12 12 0 (by norm_num)
  have htail : tail12At st12 (0 + 2 ^ 12) = [] := by simp [tail12At]
  rw [htail] at hspec
  have hcard_eq : ((Finset.Ico 0 4096).filter (fun x => hasCoalWithin15 st12 x = true)).card =
      2443 := by
    have hf := (congrArg Prod.fst hspec).symm
    simpa [coal12WalkAux_val] using hf
  have hbij : coalSet.card =
      ((Finset.range 4096).filter (fun x => hasCoalWithin15 st12 x = true)).card := by
    refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
    · intro r hr
      simp only [coalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with ⟨d, hd1, hd15, hlt, hci, hco⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.isLt, ?_⟩
      simp only [hasCoalWithin15, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨d - 1, by omega, ⟨by simpa [Nat.sub_add_cancel hd1] using hlt,
        Prod.ext (by dsimp only [st12]; rw [Nat.sub_add_cancel hd1]; exact hci)
          (by dsimp only [st12]; rw [Nat.sub_add_cancel hd1]; exact hco)⟩⟩
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxR, hxc⟩
      have hxlt : x < 4096 := Finset.mem_range.mp hxR
      simp only [hasCoalWithin15, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hxc
      rcases hxc with ⟨j, hj, ⟨hlt, hp⟩⟩
      have hfst : compIter 12 (x + (j + 1)) = compIter 12 x := by
        have h := congrArg Prod.fst hp
        dsimp only [st12] at h
        exact h
      have hsnd : compOddCount 12 (x + (j + 1)) = compOddCount 12 x := by
        have h := congrArg Prod.snd hp
        dsimp only [st12] at h
        exact h
      refine ⟨⟨x, hxlt⟩, ?_, rfl⟩
      simp only [coalSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j + 1, by omega, by omega, hlt, hfst, hsnd⟩
  have hIco : Finset.range 4096 = Finset.Ico 0 4096 := by
    ext x; simp only [Finset.mem_range, Finset.mem_Ico]; omega
  rw [hbij, hIco, hcard_eq]
  exact ⟨rfl, by norm_num⟩

private def jointCoalM1CountAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, r, o, c =>
      if 0 < r ∧ compIter 16 (r - 1) = c ∧ compOddCount 16 (r - 1) = o then 1 else 0
  | rem + 1, t, r, o, c =>
      let p2 := 2 ^ t
      let p3req := 2 ^ (t + 1)
      let c0 :=
        if c % 2 = 0 then
          if p3req ≤ 3 ^ o then jointCoalM1CountAux rem (t + 1) r o (c / 2) else 2 ^ rem
        else
          if p3req ≤ 3 ^ (o + 1) then jointCoalM1CountAux rem (t + 1) r (o + 1) ((3 * c + 1) / 2) else 2 ^ rem
      let v1 := 3 ^ o + c
      let c1 :=
        if v1 % 2 = 0 then
          if p3req ≤ 3 ^ o then jointCoalM1CountAux rem (t + 1) (r + p2) o (v1 / 2) else 2 ^ rem
        else
          if p3req ≤ 3 ^ (o + 1) then jointCoalM1CountAux rem (t + 1) (r + p2) (o + 1) ((3 * v1 + 1) / 2) else 2 ^ rem
      c0 + c1

private def JointProp16 (r : ℕ) : Prop :=
  ¬ IsCoeffSurv 16 r ∨
    (0 < r ∧ compIter 16 (r - 1) = compIter 16 r ∧ compOddCount 16 (r - 1) = compOddCount 16 r)

private theorem card_range_even_odd (m : ℕ) (P : ℕ → Prop) :
    ((Finset.range (2 ^ (m + 1))).filter P).card =
      ((Finset.range (2 ^ m)).filter (fun q => P (2 * q))).card +
        ((Finset.range (2 ^ m)).filter (fun q => P (2 * q + 1))).card := by
  let S0 := ((Finset.range (2 ^ m)).filter (fun q => P (2 * q))).image (fun q => 2 * q)
  let S1 := ((Finset.range (2 ^ m)).filter (fun q => P (2 * q + 1))).image (fun q => 2 * q + 1)
  have hc0 : S0.card = ((Finset.range (2 ^ m)).filter (fun q => P (2 * q))).card :=
    Finset.card_image_of_injective _ (fun _ _ h => by omega)
  have hc1 : S1.card = ((Finset.range (2 ^ m)).filter (fun q => P (2 * q + 1))).card :=
    Finset.card_image_of_injective _ (fun _ _ h => by omega)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rcases Finset.mem_image.mp hx0 with ⟨q0, _, rfl⟩
    rcases Finset.mem_image.mp hx1 with ⟨q1, _, heq⟩
    omega
  have heq : (Finset.range (2 ^ (m + 1))).filter P = S0 ∪ S1 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image, S0, S1]
    constructor
    · rintro ⟨hxlt, hxP⟩
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      rw [hpow] at hxlt
      by_cases he : x % 2 = 0
      · left; exact ⟨x / 2, ⟨by omega, by rwa [show 2 * (x / 2) = x by omega]⟩, by omega⟩
      · right; exact ⟨x / 2, ⟨by omega, by rwa [show 2 * (x / 2) + 1 = x by omega]⟩, by omega⟩
    · rintro (⟨q, ⟨hqlt, hqP⟩, rfl⟩ | ⟨q, ⟨hqlt, hqP⟩, rfl⟩)
      · exact ⟨by rw [pow_succ']; omega, hqP⟩
      · exact ⟨by rw [pow_succ']; omega, hqP⟩
  rw [heq, Finset.card_union_of_disjoint hdisj, hc0, hc1]

private theorem coeffSurv_succ_lift {t q r : ℕ} (hs : IsCoeffSurv t r)
    (_hr : r < 2 ^ t) :
    IsCoeffSurv (t + 1) (2 ^ t * q + r) ↔ 2 ^ (t + 1) ≤ 3 ^ compOddCount (t + 1) (2 ^ t * q + r) := by
  constructor
  · intro h; exact h (t + 1) (by omega) le_rfl
  · intro htop j hj1 hjle
    by_cases hj : j = t + 1
    · subst hj; exact htop
    · have hjle' : j ≤ t := by omega
      have hpow : 2 ^ t * q + r = 2 ^ j * (2 ^ (t - j) * q) + r := by
        conv_lhs => rw [show t = j + (t - j) by omega, pow_add]
        ring
      rw [hpow, compOddCount_add_two_pow_mul]
      exact hs j hj1 hjle'

private theorem coeffSurv_lt_of_not {t K n : ℕ} (ht1 : 1 ≤ t) (htK : t ≤ K)
    (hfail : ¬ 2 ^ t ≤ 3 ^ compOddCount t n) : ¬ IsCoeffSurv K n :=
  fun h => hfail (h t ht1 htK)

private theorem jointCoalM1CountAux_spec (rem t r o c : ℕ) (hsum : rem + t = 16)
    (hr : r < 2 ^ t) (hs : IsCoeffSurv t r)
    (ho : compOddCount t r = o) (hc : compIter t r = c) :
    jointCoalM1CountAux rem t r o c =
      ((Finset.range (2 ^ rem)).filter (fun q => JointProp16 (2 ^ t * q + r))).card := by
  induction rem generalizing t r o c with
  | zero =>
      have ht : t = 16 := by omega
      subst ht
      simp only [pow_zero, Finset.range_one]
      have heqJ : (0 < r ∧ compIter 16 (r - 1) = c ∧ compOddCount 16 (r - 1) = o) ↔ JointProp16 r := by
        unfold JointProp16
        rw [← hc, ← ho]
        exact ⟨fun h => Or.inr h, fun h => h.resolve_left (fun hns => hns hs)⟩
      dsimp only [jointCoalM1CountAux]
      by_cases hJ : JointProp16 r
      · have hl : 0 < r ∧ compIter 16 (r - 1) = c ∧ compOddCount 16 (r - 1) = o := heqJ.mpr hJ
        have hflt : Finset.filter (fun q => JointProp16 (2 ^ 16 * q + r)) {0} = {0} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by simpa [h] using hJ⟩⟩
        rw [ite_eq_left hl, hflt, Finset.card_singleton]
      · have hl : ¬ (0 < r ∧ compIter 16 (r - 1) = c ∧ compOddCount 16 (r - 1) = o) :=
          fun h => hJ (heqJ.mp h)
        have hflt : Finset.filter (fun q => JointProp16 (2 ^ 16 * q + r)) {0} = ∅ := by
          ext q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, h1⟩; exact hJ (by simpa using h1)
        rw [ite_eq_right hl, hflt, Finset.card_empty]
  | succ rem ih =>
      rw [card_range_even_odd]
      have hev : ∀ q : ℕ, 2 ^ t * (2 * q) + r = 2 ^ (t + 1) * q + r := fun q => by
        rw [pow_succ]; ring
      have hod : ∀ q : ℕ, 2 ^ t * (2 * q + 1) + r = 2 ^ (t + 1) * q + (r + 2 ^ t) := fun q => by
        rw [pow_succ]; ring
      have hdiv2 : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ _ _
      have hr0_lt : r < 2 ^ (t + 1) := by rw [hdiv2]; omega
      have hr1_lt : r + 2 ^ t < 2 ^ (t + 1) := by rw [hdiv2]; omega
      have hc0_eq : compIter (t + 1) r = if c % 2 = 0 then c / 2 else (3 * c + 1) / 2 := by
        rw [compIter_succ', hc]; unfold compStep; split_ifs <;> rfl
      have ho0_eq : compOddCount (t + 1) r = if c % 2 = 0 then o else o + 1 := by
        rw [compOddCount_succ_forward, ho, hc]; split_ifs <;> omega
      have hv1_iter : compIter t (r + 2 ^ t) = 3 ^ o + c := by
        have := compIter_add_two_pow_mul t r 1
        rw [mul_one, add_comm (2 ^ t) r] at this
        rw [this, mul_one, ho, hc]
      have hv1_odd : compOddCount t (r + 2 ^ t) = o := by
        have := compOddCount_add_two_pow_mul t r 1
        rw [mul_one, add_comm (2 ^ t) r] at this
        rw [this, ho]
      have hc1_eq : compIter (t + 1) (r + 2 ^ t) =
          if (3 ^ o + c) % 2 = 0 then (3 ^ o + c) / 2 else (3 * (3 ^ o + c) + 1) / 2 := by
        rw [compIter_succ', hv1_iter]; unfold compStep; split_ifs <;> rfl
      have ho1_eq : compOddCount (t + 1) (r + 2 ^ t) =
          if (3 ^ o + c) % 2 = 0 then o else o + 1 := by
        rw [compOddCount_succ_forward, hv1_odd, hv1_iter]; split_ifs <;> omega
      have hdrop_card : ∀ (r' : ℕ), r' < 2 ^ (t + 1) →
          ¬ 2 ^ (t + 1) ≤ 3 ^ compOddCount (t + 1) r' →
          ((Finset.range (2 ^ rem)).filter (fun q => JointProp16 (2 ^ (t + 1) * q + r'))).card =
            2 ^ rem := by
        intro r' hr' hfail
        have hall : (Finset.range (2 ^ rem)).filter (fun q => JointProp16 (2 ^ (t + 1) * q + r')) =
            Finset.range (2 ^ rem) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
          intro _
          left
          refine coeffSurv_lt_of_not (t := t + 1) (K := 16) (by omega) (by omega) ?_
          rw [compOddCount_add_two_pow_mul]
          exact hfail
        rw [hall, Finset.card_range]
      dsimp only [jointCoalM1CountAux]
      have hleft :
          (if c % 2 = 0 then
            if 2 ^ (t + 1) ≤ 3 ^ o then jointCoalM1CountAux rem (t + 1) r o (c / 2) else 2 ^ rem
          else
            if 2 ^ (t + 1) ≤ 3 ^ (o + 1) then
              jointCoalM1CountAux rem (t + 1) r (o + 1) ((3 * c + 1) / 2)
            else 2 ^ rem) =
          ((Finset.range (2 ^ rem)).filter (fun q => JointProp16 (2 ^ t * (2 * q) + r))).card := by
        simp_rw [hev]
        by_cases hce : c % 2 = 0
        · simp only [hce, ↓reduceIte]
          have ho0 : compOddCount (t + 1) r = o := by rw [ho0_eq, ite_eq_left hce]
          have hc0 : compIter (t + 1) r = c / 2 := by rw [hc0_eq, ite_eq_left hce]
          by_cases hs0 : 2 ^ (t + 1) ≤ 3 ^ o
          · simp only [hs0, ↓reduceIte]
            have hsurv : IsCoeffSurv (t + 1) r := by
              have := coeffSurv_succ_lift (q := 0) hs hr
              simpa [ho0, hs0] using this
            exact ih (t + 1) r o (c / 2) (by omega) hr0_lt hsurv ho0 hc0
          · simp only [hs0, ↓reduceIte]
            exact (hdrop_card r hr0_lt (by rwa [ho0])).symm
        · simp only [hce, ↓reduceIte]
          have ho0 : compOddCount (t + 1) r = o + 1 := by rw [ho0_eq]; simp [hce]
          have hc0 : compIter (t + 1) r = (3 * c + 1) / 2 := by rw [hc0_eq]; simp [hce]
          by_cases hs0 : 2 ^ (t + 1) ≤ 3 ^ (o + 1)
          · simp only [hs0, ↓reduceIte]
            have hsurv : IsCoeffSurv (t + 1) r := by
              have := coeffSurv_succ_lift (q := 0) hs hr
              simpa [ho0, hs0] using this
            exact ih (t + 1) r (o + 1) ((3 * c + 1) / 2) (by omega) hr0_lt hsurv ho0 hc0
          · simp only [hs0, ↓reduceIte]
            exact (hdrop_card r hr0_lt (by rwa [ho0])).symm
      have hright :
          (if (3 ^ o + c) % 2 = 0 then
            if 2 ^ (t + 1) ≤ 3 ^ o then
              jointCoalM1CountAux rem (t + 1) (r + 2 ^ t) o ((3 ^ o + c) / 2)
            else 2 ^ rem
          else
            if 2 ^ (t + 1) ≤ 3 ^ (o + 1) then
              jointCoalM1CountAux rem (t + 1) (r + 2 ^ t) (o + 1) ((3 * (3 ^ o + c) + 1) / 2)
            else 2 ^ rem) =
          ((Finset.range (2 ^ rem)).filter (fun q => JointProp16 (2 ^ t * (2 * q + 1) + r))).card := by
        simp_rw [hod]
        have hs_r1 : IsCoeffSurv t (r + 2 ^ t) := by
          intro j hj1 hjt
          have hpow : r + 2 ^ t = 2 ^ j * 2 ^ (t - j) + r := by
            conv_lhs => rw [show t = j + (t - j) by omega, pow_add]
            ring
          rw [hpow, compOddCount_add_two_pow_mul]
          exact hs j hj1 hjt
        by_cases hve : (3 ^ o + c) % 2 = 0
        · simp only [hve, ↓reduceIte]
          have ho1 : compOddCount (t + 1) (r + 2 ^ t) = o := by rw [ho1_eq]; simp [hve]
          have hc1 : compIter (t + 1) (r + 2 ^ t) = (3 ^ o + c) / 2 := by rw [hc1_eq]; simp [hve]
          by_cases hs1 : 2 ^ (t + 1) ≤ 3 ^ o
          · simp only [hs1, ↓reduceIte]
            have hsurv : IsCoeffSurv (t + 1) (r + 2 ^ t) := by
              intro j hj1 hjle
              by_cases hj : j = t + 1
              · subst hj; rwa [ho1]
              · exact hs_r1 j hj1 (by omega)
            exact ih (t + 1) (r + 2 ^ t) o ((3 ^ o + c) / 2) (by omega) hr1_lt hsurv ho1 hc1
          · simp only [hs1, ↓reduceIte]
            exact (hdrop_card (r + 2 ^ t) hr1_lt (by rwa [ho1])).symm
        · simp only [hve, ↓reduceIte]
          have ho1 : compOddCount (t + 1) (r + 2 ^ t) = o + 1 := by rw [ho1_eq]; simp [hve]
          have hc1 : compIter (t + 1) (r + 2 ^ t) = (3 * (3 ^ o + c) + 1) / 2 := by
            rw [hc1_eq]; simp [hve]
          by_cases hs1 : 2 ^ (t + 1) ≤ 3 ^ (o + 1)
          · simp only [hs1, ↓reduceIte]
            have hsurv : IsCoeffSurv (t + 1) (r + 2 ^ t) := by
              intro j hj1 hjle
              by_cases hj : j = t + 1
              · subst hj; rwa [ho1]
              · exact hs_r1 j hj1 (by omega)
            exact ih (t + 1) (r + 2 ^ t) (o + 1) ((3 * (3 ^ o + c) + 1) / 2)
              (by omega) hr1_lt hsurv ho1 hc1
          · simp only [hs1, ↓reduceIte]
            exact (hdrop_card (r + 2 ^ t) hr1_lt (by rwa [ho1])).symm
      rw [hleft, hright]

private theorem jointCoalM1CountAux_val : jointCoalM1CountAux 16 0 0 0 0 = 63816 := rfl

/-- **Pure-Kernel `Fin (2^{16})` Joint `Terras ∪ Coal` Density Certificate (`63,816 / 65,536 > 97 / 100`)**:
Combining Terras coefficient stopping (`¬ IsCoeffSurv 16 r`, `63,422 / 65,536`) with consecutive
`(r - 1, r)` step-16 coalescence on survivors (`394 / 65,536`) already covers `63,816 / 65,536 > 97%`. -/
theorem fin16_joint_terras_coal_ge_97_100 :
    let jointSet := (Finset.univ : Finset (Fin 65536)).filter (fun r =>
      ¬ IsCoeffSurv 16 r.val ∨
        (0 < r.val ∧ compIter 16 (r.val - 1) = compIter 16 r.val ∧
          compOddCount 16 (r.val - 1) = compOddCount 16 r.val))
    jointSet.card = 63816 ∧ 97 * 65536 < 100 * jointSet.card := by
  intro jointSet
  have hspec := jointCoalM1CountAux_spec 16 0 0 0 0 rfl (by decide)
    (fun _ h1 h0 => by omega) rfl rfl
  rw [jointCoalM1CountAux_val] at hspec
  have hspec' : 63816 = ((Finset.range 65536).filter JointProp16).card := by
    simpa only [pow_zero, Nat.one_mul, Nat.add_zero, show (2 ^ 16 : ℕ) = 65536 by norm_num] using hspec
  have hcard : jointSet.card = ((Finset.range 65536).filter JointProp16).card := by
    refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
    · intro r hr
      simp only [jointSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.isLt, hr⟩
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxR, hxP⟩
      refine ⟨⟨x, Finset.mem_range.mp hxR⟩, ?_, rfl⟩
      simp only [jointSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hxP
  rw [hcard, ← hspec']
  exact ⟨rfl, by norm_num⟩

end InfiniteBinaryDiamonds

/-!
## §2. Merge Preimage Dichotomy & Global `S_K` Injectivity (`1 ≤ K ≤ 16`) vs `K_min = 34`
-/

section PreimageMergeAndSurvivorInjectivity

/-- **Symbolic Merge Preimage Dichotomy**:
Two distinct preimages `a ≠ b` sharing `compStep a = compStep b` must have opposite parities:
one is even `a = 3 * b + 1` (immediately dropping `compStep a = a / 2 < a`), and the other is odd
`b = (a - 1) / 3` (`b < a`). -/
theorem compStep_merge_dichotomy {a b : ℕ} (heq : compStep a = compStep b) (hne : a ≠ b) :
    (a % 2 = 0 ∧ b % 2 = 1 ∧ a = 3 * b + 1 ∧ compStep a = a / 2 ∧ a / 2 < a ∧ b < a) ∨
    (b % 2 = 0 ∧ a % 2 = 1 ∧ b = 3 * a + 1 ∧ compStep b = b / 2 ∧ b / 2 < b ∧ a < b) := by
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · rw [compStep_even ha, compStep_even hb] at heq
    exfalso; apply hne; omega
  · have hb1 : b % 2 = 1 := by omega
    rw [compStep_even ha, compStep_odd hb1] at heq
    have haeq : a = 3 * b + 1 := by omega
    have hstep : compStep a = a / 2 := compStep_even ha
    left
    exact ⟨ha, hb1, haeq, hstep, by omega, by omega⟩
  · have ha1 : a % 2 = 1 := by omega
    rw [compStep_odd ha1, compStep_even hb] at heq
    have hbeq : b = 3 * a + 1 := by omega
    have hstep : compStep b = b / 2 := compStep_even hb
    right
    exact ⟨hb, ha1, hbeq, hstep, by omega, by omega⟩
  · have ha1 : a % 2 = 1 := by omega
    have hb1 : b % 2 = 1 := by omega
    rw [compStep_odd ha1, compStep_odd hb1] at heq
    exfalso; apply hne; omega

/-- **Exact Forward Recurrence for `compConst`**:
- Even step `compIter k n % 2 = 0`: `compConst (k + 1) n = compConst k n`.
- Odd step `compIter k n % 2 = 1`: `compConst (k + 1) n = 3 * compConst k n + 2 ^ k`. -/
theorem compConst_succ_forward (k n : ℕ) :
    compConst (k + 1) n =
      if compIter k n % 2 = 0 then compConst k n else 3 * compConst k n + 2 ^ k := by
  have h1 := comp_affine k n
  have h2 := comp_affine (k + 1) n
  change 2 ^ k * compIter k n = 3 ^ compOddCount k n * n + compConst k n at h1
  change 2 ^ (k + 1) * compIter (k + 1) n =
    3 ^ compOddCount (k + 1) n * n + compConst (k + 1) n at h2
  rw [compIter_succ', compOddCount_succ_forward] at h2
  by_cases he : compIter k n % 2 = 0
  · simp only [he, ↓reduceIte, add_zero] at h2 ⊢
    rw [compStep_even he] at h2
    have h2div : 2 * (compIter k n / 2) = compIter k n := by omega
    have hstep : 2 ^ (k + 1) * (compIter k n / 2) = 2 ^ k * compIter k n := by
      calc 2 ^ (k + 1) * (compIter k n / 2)
          = 2 ^ k * (2 * (compIter k n / 2)) := by rw [pow_succ']; ring
        _ = 2 ^ k * compIter k n := by rw [h2div]
    rw [hstep, h1] at h2
    omega
  · have ho : compIter k n % 2 = 1 := by omega
    simp only [he, ↓reduceIte] at h2 ⊢
    rw [compStep_odd ho] at h2
    have hstep : 2 ^ (k + 1) * ((3 * compIter k n + 1) / 2) = 3 * (2 ^ k * compIter k n) + 2 ^ k := by
      have : 2 * ((3 * compIter k n + 1) / 2) = 3 * compIter k n + 1 := by omega
      calc 2 ^ (k + 1) * ((3 * compIter k n + 1) / 2)
          = 2 ^ k * (2 * ((3 * compIter k n + 1) / 2)) := by rw [pow_succ']; ring
        _ = 2 ^ k * (3 * compIter k n + 1) := by rw [this]
        _ = 3 * (2 ^ k * compIter k n) + 2 ^ k := by ring
    have hpow3 : 3 ^ (compOddCount k n + 1) * n = 3 * (3 ^ compOddCount k n * n) := by
      rw [pow_succ']; ring
    rw [hstep, h1, hpow3] at h2
    omega

/-- **Symbolic Non-Drop Prefix Exponential Dominance (`2^(t+1) < 3^m`)**:
Whenever `IsCoeffSurv K r` holds, every odd step `t < K` (`compIter t r % 2 = 1`) with cumulative
odd count `m := compOddCount (t + 1) r` strictly satisfies `2 ^ (t + 1) < 3 ^ m`. -/
theorem coeffSurv_oddStep_three_pow_gt_two_pow {K r t : ℕ} (hs : IsCoeffSurv K r)
    (ht : t < K) :
    2 ^ (t + 1) < 3 ^ compOddCount (t + 1) r ∨ compIter t r % 2 = 0 := by
  by_cases he : compIter t r % 2 = 0
  · exact Or.inr he
  · left
    have hle := hs (t + 1) (by omega) (by omega)
    have hmod2_l : 2 ^ (t + 1) % 2 = 0 := by rw [pow_succ]; omega
    have hmod2_r : 3 ^ compOddCount (t + 1) r % 2 = 1 := by
      clear hs ht he hle hmod2_l
      induction compOddCount (t + 1) r with
      | zero => rfl
      | succ m ih => rw [pow_succ]; omega
    omega

/-- **Symbolic Linear Constant Bound Blocking Steep Negative `c_r / 3^o` Drift**:
For EVERY `K, r : ℕ` satisfying `IsCoeffSurv K r`, `2 * compConst K r ≤ compOddCount K r * 3 ^ compOddCount K r`. -/
theorem coeffSurv_compConst_le_mul (K r : ℕ) (hs : IsCoeffSurv K r) :
    2 * compConst K r ≤ compOddCount K r * 3 ^ compOddCount K r := by
  induction K with
  | zero => simp [compConst, compOddCount]
  | succ K ih =>
      have hs' : IsCoeffSurv K r := fun t ht1 htle => hs t ht1 (by omega)
      have hih := ih hs'
      rw [compConst_succ_forward, compOddCount_succ_forward]
      by_cases he : compIter K r % 2 = 0
      · simp only [he, ↓reduceIte, add_zero]
        exact hih
      · simp only [he, ↓reduceIte]
        have hdom : 2 ^ (K + 1) ≤ 3 ^ (compOddCount K r + 1) := by
          have := hs (K + 1) (by omega) le_rfl
          rwa [compOddCount_succ_forward, ite_eq_right he] at this
        have h3mul : 2 * (3 * compConst K r + 2 ^ K) ≤
            (compOddCount K r + 1) * 3 ^ (compOddCount K r + 1) := by
          have hpow2 : 2 * 2 ^ K = 2 ^ (K + 1) := by rw [pow_succ']
          have hpow3 : 3 ^ (compOddCount K r + 1) = 3 * 3 ^ compOddCount K r := by rw [pow_succ']
          calc 2 * (3 * compConst K r + 2 ^ K)
              = 3 * (2 * compConst K r) + 2 ^ (K + 1) := by rw [← hpow2]; ring
            _ ≤ 3 * (compOddCount K r * 3 ^ compOddCount K r) + 3 ^ (compOddCount K r + 1) :=
                Nat.add_le_add (Nat.mul_le_mul_left 3 hih) hdom
            _ = (compOddCount K r + 1) * 3 ^ (compOddCount K r + 1) := by rw [hpow3]; ring
        exact h3mul

private theorem nat_lt_two_pow_succ (K : ℕ) : K + 1 ≤ 2 ^ K := by
  induction K with
  | zero => decide
  | succ K ih =>
      have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      rw [pow_succ']; omega

/-- **Strict `compIter K r < 2 * 3^o` Ceiling on `Fin (2^K)` Survivors**:
For all `K ≥ 1` and `r < 2^K` satisfying `IsCoeffSurv K r`, `compIter K r < 2 * 3 ^ compOddCount K r`. -/
theorem coeffSurv_compIter_lt_two_mul_three_pow {K r : ℕ} (_hK : 1 ≤ K)
    (hr : r < 2 ^ K) (hs : IsCoeffSurv K r) :
    compIter K r < 2 * 3 ^ compOddCount K r := by
  have haff := comp_affine K r
  change 2 ^ K * compIter K r = 3 ^ compOddCount K r * r + compConst K r at haff
  have hc := coeffSurv_compConst_le_mul K r hs
  have ho_le : compOddCount K r ≤ K := compOddCount_le K r
  have hKlt : K ≤ 2 ^ K := by have := nat_lt_two_pow_succ K; omega
  have h2c : 2 * (2 ^ K * compIter K r) < 2 * (2 ^ K * (2 * 3 ^ compOddCount K r)) := by
    have h3pos : 0 < 3 ^ compOddCount K r := by positivity
    have hc' : 2 * compConst K r ≤ 2 ^ K * 3 ^ compOddCount K r :=
      le_trans hc (Nat.mul_le_mul_right _ (le_trans ho_le hKlt))
    have h1 : 2 * (3 ^ compOddCount K r * r) < 2 * (3 ^ compOddCount K r * 2 ^ K) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hr h3pos) (by decide)
    have hcomm : 3 ^ compOddCount K r * 2 ^ K = 2 ^ K * 3 ^ compOddCount K r := mul_comm _ _
    rw [hcomm] at h1
    have hsum2 : 2 * (3 ^ compOddCount K r * r + compConst K r) =
        2 * (3 ^ compOddCount K r * r) + 2 * compConst K r := by ring
    have hrhs2 : 2 * (2 ^ K * (2 * 3 ^ compOddCount K r)) =
        2 * (2 ^ K * 3 ^ compOddCount K r) + 2 * (2 ^ K * 3 ^ compOddCount K r) := by ring
    rw [haff, hsum2, hrhs2]; omega
  have hpos : 0 < 2 * 2 ^ K := by positivity
  nlinarith

/-- **Exact `Δo = 0` Reduction for ANY `q ≥ 1` (`[GM1]` Structural Theorem)**:
For ANY `K ≥ 1`, ANY `q ≥ 1`, and ANY `r₁, r₂ < 2^K` in `S_K`:
`compIter K (2^K * q + r₁) = compIter K (2^K * q + r₂)` forces identical odd-step counts
`compOddCount K r₁ = compOddCount K r₂` AND identical base outputs `compIter K r₁ = compIter K r₂`! -/
theorem surv_compIter_mul_eq_iff {K q r₁ r₂ : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hs₁ : IsCoeffSurv K r₁) (hs₂ : IsCoeffSurv K r₂) :
    compIter K (2 ^ K * q + r₁) = compIter K (2 ^ K * q + r₂) ↔
      compOddCount K r₁ = compOddCount K r₂ ∧ compIter K r₁ = compIter K r₂ := by
  have heq₁ := compIter_add_two_pow_mul K r₁ q
  have heq₂ := compIter_add_two_pow_mul K r₂ q
  rw [heq₁, heq₂]
  constructor
  · intro heq
    have hlt₁ := coeffSurv_compIter_lt_two_mul_three_pow hK hr₁ hs₁
    have hlt₂ := coeffSurv_compIter_lt_two_mul_three_pow hK hr₂ hs₂
    have ho_eq : compOddCount K r₁ = compOddCount K r₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle3 : 3 ^ (compOddCount K r₁ + 1) ≤ 3 ^ compOddCount K r₂ :=
          Nat.pow_le_pow_right (by decide) hlt
        have h3mul : 3 ^ (compOddCount K r₁ + 1) = 3 * 3 ^ compOddCount K r₁ := pow_succ' 3 _
        have hstep1 : 3 ^ compOddCount K r₁ * q + compIter K r₁ <
            3 ^ compOddCount K r₁ * q + 2 * 3 ^ compOddCount K r₁ := by omega
        have hstep2 : 3 ^ compOddCount K r₁ * q + 2 * 3 ^ compOddCount K r₁ ≤
            3 * 3 ^ compOddCount K r₁ * q := by nlinarith
        have hstep3 : 3 * 3 ^ compOddCount K r₁ * q ≤ 3 ^ compOddCount K r₂ * q := by
          rw [← h3mul]; exact Nat.mul_le_mul_right q hle3
        omega
      · have hle3 : 3 ^ (compOddCount K r₂ + 1) ≤ 3 ^ compOddCount K r₁ :=
          Nat.pow_le_pow_right (by decide) hgt
        have h3mul : 3 ^ (compOddCount K r₂ + 1) = 3 * 3 ^ compOddCount K r₂ := pow_succ' 3 _
        have hstep1 : 3 ^ compOddCount K r₂ * q + compIter K r₂ <
            3 ^ compOddCount K r₂ * q + 2 * 3 ^ compOddCount K r₂ := by omega
        have hstep2 : 3 ^ compOddCount K r₂ * q + 2 * 3 ^ compOddCount K r₂ ≤
            3 * 3 ^ compOddCount K r₂ * q := by nlinarith
        have hstep3 : 3 * 3 ^ compOddCount K r₂ * q ≤ 3 ^ compOddCount K r₁ * q := by
          rw [← h3mul]; exact Nat.mul_le_mul_right q hle3
        omega
    rw [ho_eq] at heq
    exact ⟨ho_eq, by omega⟩
  · rintro ⟨ho, hc⟩; rw [ho, hc]

/-! ### Pure-Kernel `O(N)` Binary-Tree + Path-Compressed Trie Certificate (`1 ≤ K ≤ 16`) -/

inductive SurvTree
  | empty
  | leaf (r o c : ℕ)
  | node (l r : SurvTree)

def buildSurvTreeAux : ℕ → ℕ → ℕ → ℕ → ℕ → SurvTree
  | 0, _, r, o, c => .leaf r o c
  | rem + 1, t, r, o, c =>
      let p2 := 2 ^ t
      let p3req := 2 ^ (t + 1)
      let l :=
        if c % 2 = 0 then
          if p3req ≤ 3 ^ o then buildSurvTreeAux rem (t + 1) r o (c / 2) else .empty
        else
          if p3req ≤ 3 ^ (o + 1) then buildSurvTreeAux rem (t + 1) r (o + 1) ((3 * c + 1) / 2) else .empty
      let v1 := 3 ^ o + c
      let rbt :=
        if v1 % 2 = 0 then
          if p3req ≤ 3 ^ o then buildSurvTreeAux rem (t + 1) (r + p2) o (v1 / 2) else .empty
        else
          if p3req ≤ 3 ^ (o + 1) then buildSurvTreeAux rem (t + 1) (r + p2) (o + 1) ((3 * v1 + 1) / 2) else .empty
      .node l rbt

def survTree (K : ℕ) : SurvTree := buildSurvTreeAux K 0 0 0 0

def survTreeCount : SurvTree → ℕ
  | .empty => 0
  | .leaf _ _ _ => 1
  | .node l r => survTreeCount l + survTreeCount r

private def SurvTreeMem (r o c : ℕ) : SurvTree → Prop
  | .empty => False
  | .leaf r' o' c' => r = r' ∧ o = o' ∧ c = c'
  | .node l rbt => SurvTreeMem r o c l ∨ SurvTreeMem r o c rbt

private theorem mem_buildSurvTreeAux (rem t r o c q : ℕ)
    (hr : r < 2 ^ t) (hs : IsCoeffSurv t r)
    (ho : compOddCount t r = o) (hc : compIter t r = c)
    (hq : q < 2 ^ rem) (hfull : IsCoeffSurv (t + rem) (2 ^ t * q + r)) :
    SurvTreeMem (2 ^ t * q + r) (compOddCount (t + rem) (2 ^ t * q + r))
      (compIter (t + rem) (2 ^ t * q + r)) (buildSurvTreeAux rem t r o c) := by
  induction rem generalizing t r o c q with
  | zero =>
      have hq0 : q = 0 := by simpa using hq
      subst hq0
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, buildSurvTreeAux]
      dsimp only [SurvTreeMem]
      exact ⟨rfl, ho, hc⟩
  | succ rem ih =>
      have h2t : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ _ _
      have hc0_eq : compIter (t + 1) r = if c % 2 = 0 then c / 2 else (3 * c + 1) / 2 := by
        rw [compIter_succ', hc]; unfold compStep; split_ifs <;> rfl
      have ho0_eq : compOddCount (t + 1) r = if c % 2 = 0 then o else o + 1 := by
        rw [compOddCount_succ_forward, ho, hc]; split_ifs <;> omega
      have hv1_iter : compIter t (r + 2 ^ t) = 3 ^ o + c := by
        have := compIter_add_two_pow_mul t r 1
        rw [mul_one, add_comm (2 ^ t) r] at this
        rw [this, mul_one, ho, hc]
      have hv1_odd : compOddCount t (r + 2 ^ t) = o := by
        have := compOddCount_add_two_pow_mul t r 1
        rw [mul_one, add_comm (2 ^ t) r] at this
        rw [this, ho]
      have hc1_eq : compIter (t + 1) (r + 2 ^ t) =
          if (3 ^ o + c) % 2 = 0 then (3 ^ o + c) / 2 else (3 * (3 ^ o + c) + 1) / 2 := by
        rw [compIter_succ', hv1_iter]; unfold compStep; split_ifs <;> rfl
      have ho1_eq : compOddCount (t + 1) (r + 2 ^ t) =
          if (3 ^ o + c) % 2 = 0 then o else o + 1 := by
        rw [compOddCount_succ_forward, hv1_odd, hv1_iter]; split_ifs <;> omega
      dsimp only [buildSurvTreeAux, SurvTreeMem]
      by_cases hqe : q % 2 = 0
      · left
        set q' := q / 2
        have hqq' : q = 2 * q' := by omega
        have hq'lt : q' < 2 ^ rem := by rw [pow_succ'] at hq; omega
        have hrew : 2 ^ t * q + r = 2 ^ (t + 1) * q' + r := by rw [hqq', pow_succ]; ring
        have hs1 : IsCoeffSurv (t + 1) (2 ^ (t + 1) * q' + r) := fun j hj1 hjle => by
          rw [← hrew]; exact hfull j hj1 (by omega)
        have htop : 2 ^ (t + 1) ≤ 3 ^ compOddCount (t + 1) r := by
          have := hs1 (t + 1) (by omega) le_rfl
          rwa [compOddCount_add_two_pow_mul] at this
        have hs_r : IsCoeffSurv (t + 1) r := by
          intro j hj1 hjle
          rw [show compOddCount j r = compOddCount j (2 ^ (t + 1) * q' + r) by
            have hpow : 2 ^ (t + 1) * q' + r = 2 ^ j * (2 ^ (t + 1 - j) * q') + r := by
              conv_lhs => rw [show t + 1 = j + (t + 1 - j) by omega, pow_add]
              ring
            rw [hpow, compOddCount_add_two_pow_mul]]
          exact hs1 j hj1 hjle
        rw [hrew, show t + (rem + 1) = (t + 1) + rem by omega] at hfull ⊢
        by_cases hce : c % 2 = 0
        · have ho0 : compOddCount (t + 1) r = o := by rw [ho0_eq, ite_eq_left hce]
          have hc0 : compIter (t + 1) r = c / 2 := by rw [hc0_eq, ite_eq_left hce]
          have htop' : 2 ^ (t + 1) ≤ 3 ^ o := by rwa [← ho0]
          simp only [hce, htop', ↓reduceIte]
          exact ih (t + 1) r o (c / 2) q' (by rw [h2t]; omega) hs_r ho0 hc0 hq'lt hfull
        · have ho0 : compOddCount (t + 1) r = o + 1 := by rw [ho0_eq]; simp [hce]
          have hc0 : compIter (t + 1) r = (3 * c + 1) / 2 := by rw [hc0_eq]; simp [hce]
          have htop' : 2 ^ (t + 1) ≤ 3 ^ (o + 1) := by rwa [← ho0]
          simp only [hce, htop', ↓reduceIte]
          exact ih (t + 1) r (o + 1) ((3 * c + 1) / 2) q' (by rw [h2t]; omega) hs_r ho0 hc0 hq'lt hfull
      · right
        set q' := q / 2
        have hqq' : q = 2 * q' + 1 := by omega
        have hq'lt : q' < 2 ^ rem := by rw [pow_succ'] at hq; omega
        have hrew : 2 ^ t * q + r = 2 ^ (t + 1) * q' + (r + 2 ^ t) := by rw [hqq', pow_succ]; ring
        have hs1 : IsCoeffSurv (t + 1) (2 ^ (t + 1) * q' + (r + 2 ^ t)) := fun j hj1 hjle => by
          rw [← hrew]; exact hfull j hj1 (by omega)
        have htop : 2 ^ (t + 1) ≤ 3 ^ compOddCount (t + 1) (r + 2 ^ t) := by
          have := hs1 (t + 1) (by omega) le_rfl
          rwa [compOddCount_add_two_pow_mul] at this
        have hs_r : IsCoeffSurv (t + 1) (r + 2 ^ t) := by
          intro j hj1 hjle
          rw [show compOddCount j (r + 2 ^ t) = compOddCount j (2 ^ (t + 1) * q' + (r + 2 ^ t)) by
            have hpow : 2 ^ (t + 1) * q' + (r + 2 ^ t) = 2 ^ j * (2 ^ (t + 1 - j) * q') + (r + 2 ^ t) := by
              conv_lhs => rw [show t + 1 = j + (t + 1 - j) by omega, pow_add]
              ring
            rw [hpow, compOddCount_add_two_pow_mul]]
          exact hs1 j hj1 hjle
        rw [hrew, show t + (rem + 1) = (t + 1) + rem by omega] at hfull ⊢
        by_cases hce : (3 ^ o + c) % 2 = 0
        · have ho1 : compOddCount (t + 1) (r + 2 ^ t) = o := by rw [ho1_eq, ite_eq_left hce]
          have hc1 : compIter (t + 1) (r + 2 ^ t) = (3 ^ o + c) / 2 := by rw [hc1_eq, ite_eq_left hce]
          have htop' : 2 ^ (t + 1) ≤ 3 ^ o := by rwa [← ho1]
          simp only [hce, htop', ↓reduceIte]
          exact ih (t + 1) (r + 2 ^ t) o ((3 ^ o + c) / 2) q' (by rw [h2t]; omega) hs_r ho1 hc1 hq'lt hfull
        · have ho1 : compOddCount (t + 1) (r + 2 ^ t) = o + 1 := by rw [ho1_eq]; simp [hce]
          have hc1 : compIter (t + 1) (r + 2 ^ t) = (3 * (3 ^ o + c) + 1) / 2 := by
            rw [hc1_eq]; simp [hce]
          have htop' : 2 ^ (t + 1) ≤ 3 ^ (o + 1) := by rwa [← ho1]
          simp only [hce, htop', ↓reduceIte]
          exact ih (t + 1) (r + 2 ^ t) (o + 1) ((3 * (3 ^ o + c) + 1) / 2) q'
            (by rw [h2t]; omega) hs_r ho1 hc1 hq'lt hfull

private inductive KTrie
  | empty
  | val (k : ℕ)
  | branch (l r : KTrie)

private def ktInsert : ℕ → ℕ → ℕ → KTrie → Option KTrie
  | 0, _, _, _ => none
  | _ + 1, key, _, .empty => some (.val key)
  | bits + 1, key, cur, .val v =>
      if key == v then none
      else
        let ov := v / (2 ^ (32 - (bits + 1)))
        if cur % 2 == 0 then
          if ov % 2 == 0 then
            (ktInsert bits key (cur / 2) (.val v)).map fun t => .branch t .empty
          else
            some (.branch (.val key) (.val v))
        else
          if ov % 2 == 0 then
            some (.branch (.val v) (.val key))
          else
            (ktInsert bits key (cur / 2) (.val v)).map fun t => .branch .empty t
  | bits + 1, key, cur, .branch l r =>
      if cur % 2 == 0 then
        (ktInsert bits key (cur / 2) l).map fun l' => .branch l' r
      else
        (ktInsert bits key (cur / 2) r).map fun r' => .branch l r'

private def ktKeys : KTrie → Finset ℕ
  | .empty => ∅
  | .val v => {v}
  | .branch l r => ktKeys l ∪ ktKeys r

private def KTrieWF (lvl : ℕ) : KTrie → Prop
  | .empty => True
  | .val v => v < 2 ^ 32
  | .branch l r =>
      KTrieWF (lvl + 1) l ∧ KTrieWF (lvl + 1) r ∧
      (∀ v ∈ ktKeys l, (v / 2 ^ lvl) % 2 = 0) ∧
      (∀ v ∈ ktKeys r, (v / 2 ^ lvl) % 2 = 1)

private theorem nat_div_pow_two_mod_eq_mod_succ {a b lvl : ℕ}
    (hm : a % 2 ^ lvl = b % 2 ^ lvl) (hb : (a / 2 ^ lvl) % 2 = (b / 2 ^ lvl) % 2) :
    a % 2 ^ (lvl + 1) = b % 2 ^ (lvl + 1) := by
  set p := 2 ^ lvl
  set qa := a / p; set ma := a % p
  set qb := b / p; set mb := b % p
  have ha : p * qa + ma = a := Nat.div_add_mod a p
  have hdiva : 2 * (qa / 2) + qa % 2 = qa := Nat.div_add_mod qa 2
  have hb' : p * qb + mb = b := Nat.div_add_mod b p
  have hdivb : 2 * (qb / 2) + qb % 2 = qb := Nat.div_add_mod qb 2
  have hpow : 2 ^ (lvl + 1) = p * 2 := pow_succ _ _
  have h1 : a = 2 ^ (lvl + 1) * (qa / 2) + (p * (qa % 2) + ma) := by
    calc a = p * qa + ma := ha.symm
      _ = p * (2 * (qa / 2) + qa % 2) + ma := by rw [hdiva]
      _ = 2 ^ (lvl + 1) * (qa / 2) + (p * (qa % 2) + ma) := by rw [hpow]; ring
  have h2 : b = 2 ^ (lvl + 1) * (qb / 2) + (p * (qb % 2) + mb) := by
    calc b = p * qb + mb := hb'.symm
      _ = p * (2 * (qb / 2) + qb % 2) + mb := by rw [hdivb]
      _ = 2 ^ (lvl + 1) * (qb / 2) + (p * (qb % 2) + mb) := by rw [hpow]; ring
  have hla : p * (qa % 2) + ma < 2 ^ (lvl + 1) := by
    have hma : ma < p := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hqa : qa % 2 < 2 := Nat.mod_lt _ (by decide)
    have hq1 : p * (qa % 2) ≤ p * 1 := Nat.mul_le_mul_left p (by omega)
    rw [hpow]; omega
  have hlb : p * (qb % 2) + mb < 2 ^ (lvl + 1) := by
    have hmb : mb < p := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hqb : qb % 2 < 2 := Nat.mod_lt _ (by decide)
    have hq1 : p * (qb % 2) ≤ p * 1 := Nat.mul_le_mul_left p (by omega)
    rw [hpow]; omega
  have hm1 : a % 2 ^ (lvl + 1) = p * (qa % 2) + ma := by
    conv_lhs => rw [h1]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hla]
  have hm2 : b % 2 ^ (lvl + 1) = p * (qb % 2) + mb := by
    conv_lhs => rw [h2]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlb]
  rw [hm1, hm2]
  dsimp only [qa, qb, ma, mb, p] at hm hb ⊢
  rw [hm, hb]

private theorem ktInsert_spec (bits key : ℕ) (t t' : KTrie) (hle : bits ≤ 32)
    (hkey : key < 2 ^ 32) (hwf : KTrieWF (32 - bits) t)
    (hmod : ∀ v ∈ ktKeys t, v % 2 ^ (32 - bits) = key % 2 ^ (32 - bits))
    (hins : ktInsert bits key (key / 2 ^ (32 - bits)) t = some t') :
    key ∉ ktKeys t ∧ ktKeys t' = insert key (ktKeys t) ∧ KTrieWF (32 - bits) t' := by
  induction bits generalizing t t' with
  | zero => simp [ktInsert] at hins
  | succ bits ih =>
      set lvl := 32 - (bits + 1)
      have hlvl1 : 32 - bits = lvl + 1 := by omega
      cases t with
      | empty =>
          simp only [ktInsert, Option.some.injEq] at hins
          subst hins
          exact ⟨Finset.notMem_empty _, by simp [ktKeys], hkey⟩
      | val v =>
          dsimp only [ktInsert] at hins
          have hvlt : v < 2 ^ 32 := hwf
          have hv_mod : v % 2 ^ lvl = key % 2 ^ lvl := hmod v (Finset.mem_singleton_self v)
          by_cases hkv : key == v
          · simp [hkv] at hins
          · simp only [hkv, Bool.false_eq_true, ↓reduceIte] at hins
            have hne : key ≠ v := by intro h; subst h; simp at hkv
            have hknotin : key ∉ ktKeys (.val v) := by simp [ktKeys, hne]
            by_cases hc0 : (key / 2 ^ lvl) % 2 == 0
            · have hc_eq : (key / 2 ^ lvl) % 2 = 0 := beq_iff_eq.mp hc0
              have hc0' : ((key / 2 ^ lvl) % 2 == 0) = true := hc0
              simp only [hc0', ↓reduceIte] at hins
              by_cases ho0 : (v / 2 ^ lvl) % 2 == 0
              · have ho_eq : (v / 2 ^ lvl) % 2 = 0 := beq_iff_eq.mp ho0
                have ho0' : ((v / 2 ^ lvl) % 2 == 0) = true := ho0
                simp only [show (v / 2 ^ (32 - (bits + 1)) % 2 == 0) = true from ho0'] at hins
                rcases Option.map_eq_some_iff.mp hins with ⟨tsub, hsub_eq, rfl⟩
                have hmod_sub : ∀ x ∈ ktKeys (.val v), x % 2 ^ (lvl + 1) = key % 2 ^ (lvl + 1) := by
                  intro x hx; rw [Finset.mem_singleton.mp hx]
                  exact nat_div_pow_two_mod_eq_mod_succ hv_mod (ho_eq.trans hc_eq.symm)
                have hdiv_step : (key / 2 ^ lvl) / 2 = key / 2 ^ (32 - bits) := by
                  rw [hlvl1, pow_succ]; exact Nat.div_div_eq_div_mul _ _ _
                rw [hdiv_step] at hsub_eq
                obtain ⟨_, hkeys_sub, hwf_sub⟩ :=
                  ih (.val v) tsub (by omega) hvlt (by rw [hlvl1]; exact hmod_sub) hsub_eq
                refine ⟨hknotin, ?_, ?_⟩
                · simp only [ktKeys, hkeys_sub, Finset.union_empty, insert]
                · refine ⟨by rw [← hlvl1]; exact hwf_sub, trivial, ?_, fun x hx => False.elim (Finset.notMem_empty _ hx)⟩
                  intro x hx
                  rw [hkeys_sub] at hx
                  rcases Finset.mem_insert.mp hx with rfl | hxv
                  · exact hc_eq
                  · rw [Finset.mem_singleton.mp hxv]; exact ho_eq
              · have ho1' : (v / 2 ^ lvl) % 2 ≠ 0 := by simpa using ho0
                have ho_lt2 : (v / 2 ^ lvl) % 2 < 2 := Nat.mod_lt _ (by decide)
                have ho1 : (v / 2 ^ lvl) % 2 = 1 := by omega
                have ho0f : ((v / 2 ^ (32 - (bits + 1))) % 2 == 0) = false := beq_false_of_ne ho1'
                simp only [ho0f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hins
                subst hins
                refine ⟨hknotin, by ext x; simp [ktKeys], ?_⟩
                exact ⟨hkey, hvlt, fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hc_eq,
                  fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ho1⟩
            · have hc1' : (key / 2 ^ lvl) % 2 ≠ 0 := by simpa using hc0
              have hc_lt2 : (key / 2 ^ lvl) % 2 < 2 := Nat.mod_lt _ (by decide)
              have hc1 : (key / 2 ^ lvl) % 2 = 1 := by omega
              have hc0f : ((key / 2 ^ lvl) % 2 == 0) = false := beq_false_of_ne hc1'
              simp only [hc0f, Bool.false_eq_true, ↓reduceIte] at hins
              by_cases ho0 : (v / 2 ^ lvl) % 2 == 0
              · have ho_eq : (v / 2 ^ lvl) % 2 = 0 := beq_iff_eq.mp ho0
                have ho0' : ((v / 2 ^ (32 - (bits + 1))) % 2 == 0) = true := ho0
                simp only [ho0', ↓reduceIte, Option.some.injEq] at hins
                subst hins
                refine ⟨hknotin, by ext x; simp [ktKeys, or_comm], ?_⟩
                exact ⟨hvlt, hkey, fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ho_eq,
                  fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hc1⟩
              · have ho1' : (v / 2 ^ lvl) % 2 ≠ 0 := by simpa using ho0
                have ho_lt2 : (v / 2 ^ lvl) % 2 < 2 := Nat.mod_lt _ (by decide)
                have ho1 : (v / 2 ^ lvl) % 2 = 1 := by omega
                have ho0f : ((v / 2 ^ (32 - (bits + 1))) % 2 == 0) = false := beq_false_of_ne ho1'
                simp only [ho0f, Bool.false_eq_true, ↓reduceIte] at hins
                rcases Option.map_eq_some_iff.mp hins with ⟨tsub, hsub_eq, rfl⟩
                have hmod_sub : ∀ x ∈ ktKeys (.val v), x % 2 ^ (lvl + 1) = key % 2 ^ (lvl + 1) := by
                  intro x hx; rw [Finset.mem_singleton.mp hx]
                  exact nat_div_pow_two_mod_eq_mod_succ hv_mod (ho1.trans hc1.symm)
                have hdiv_step : (key / 2 ^ lvl) / 2 = key / 2 ^ (32 - bits) := by
                  rw [hlvl1, pow_succ]; exact Nat.div_div_eq_div_mul _ _ _
                rw [hdiv_step] at hsub_eq
                obtain ⟨_, hkeys_sub, hwf_sub⟩ :=
                  ih (.val v) tsub (by omega) hvlt (by rw [hlvl1]; exact hmod_sub) hsub_eq
                refine ⟨hknotin, ?_, ?_⟩
                · ext x; simp [ktKeys, hkeys_sub]
                · refine ⟨trivial, by rw [← hlvl1]; exact hwf_sub, fun x hx => False.elim (Finset.notMem_empty _ hx), ?_⟩
                  intro x hx
                  rw [hkeys_sub] at hx
                  rcases Finset.mem_insert.mp hx with rfl | hxv
                  · exact hc1
                  · rw [Finset.mem_singleton.mp hxv]; exact ho1
      | branch l r =>
          rcases hwf with ⟨hwfl, hwfr, hml, hmr⟩
          dsimp only [ktInsert] at hins
          have hdiv_step : (key / 2 ^ lvl) / 2 = key / 2 ^ (32 - bits) := by
            rw [hlvl1, pow_succ]; exact Nat.div_div_eq_div_mul _ _ _
          by_cases hc0 : (key / 2 ^ lvl) % 2 == 0
          · have hc_eq : (key / 2 ^ lvl) % 2 = 0 := beq_iff_eq.mp hc0
            simp only [hc0, ↓reduceIte] at hins
            rcases Option.map_eq_some_iff.mp hins with ⟨l', hl', rfl⟩
            rw [hdiv_step] at hl'
            have hmod_l : ∀ x ∈ ktKeys l, x % 2 ^ (lvl + 1) = key % 2 ^ (lvl + 1) := fun x hx =>
              nat_div_pow_two_mod_eq_mod_succ (hmod x (Finset.mem_union_left _ hx))
                ((hml x hx).trans hc_eq.symm)
            obtain ⟨hknl, hkl', hwfl'⟩ :=
              ih l l' (by omega) (by rw [hlvl1]; exact hwfl) (by rw [hlvl1]; exact hmod_l) hl'
            have hknr : key ∉ ktKeys r := fun h => by
              have := hmr key h; omega
            refine ⟨fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction,
              by simp only [ktKeys, hkl', Finset.insert_union], ?_⟩
            refine ⟨by rw [← hlvl1]; exact hwfl', hwfr, ?_, hmr⟩
            intro x hx; rw [hkl'] at hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hc_eq
            · exact hml x hx'
          · have hc1' : (key / 2 ^ lvl) % 2 ≠ 0 := by simpa using hc0
            have hc_lt2 : (key / 2 ^ lvl) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hc1 : (key / 2 ^ lvl) % 2 = 1 := by omega
            have hc0f : ((key / 2 ^ lvl) % 2 == 0) = false := beq_false_of_ne hc1'
            simp only [hc0f, Bool.false_eq_true, ↓reduceIte] at hins
            rcases Option.map_eq_some_iff.mp hins with ⟨r', hr', rfl⟩
            rw [hdiv_step] at hr'
            have hmod_r : ∀ x ∈ ktKeys r, x % 2 ^ (lvl + 1) = key % 2 ^ (lvl + 1) := fun x hx =>
              nat_div_pow_two_mod_eq_mod_succ (hmod x (Finset.mem_union_right _ hx))
                ((hmr x hx).trans hc1.symm)
            obtain ⟨hknr, hkr', hwfr'⟩ :=
              ih r r' (by omega) (by rw [hlvl1]; exact hwfr) (by rw [hlvl1]; exact hmod_r) hr'
            have hknl : key ∉ ktKeys l := fun h => by
              have := hml key h; omega
            refine ⟨fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction,
              by simp only [ktKeys, hkr', Finset.union_insert], ?_⟩
            refine ⟨hwfl, by rw [← hlvl1]; exact hwfr', hml, ?_⟩
            intro x hx; rw [hkr'] at hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hc1
            · exact hmr x hx'

private def checkTreeInjAux : SurvTree → KTrie → Option KTrie
  | .empty, t => some t
  | .leaf _ o c, t =>
      let key := c * 32 + o
      ktInsert 32 key key t
  | .node l r, t =>
      match checkTreeInjAux l t with
      | none => none
      | some t' => checkTreeInjAux r t'

private def checkKInj (K : ℕ) : Bool :=
  (checkTreeInjAux (survTree K) .empty).isSome

private def SurvTreeAllSmall (K : ℕ) : SurvTree → Prop
  | .empty => True
  | .leaf _ o c => o < 32 ∧ c * 32 + o < 2 ^ 32
  | .node l r => SurvTreeAllSmall K l ∧ SurvTreeAllSmall K r

private theorem checkTreeInjAux_spec (K : ℕ) (s : SurvTree) (t t' : KTrie)
    (hsmall : SurvTreeAllSmall K s) (hwf : KTrieWF 0 t)
    (hchk : checkTreeInjAux s t = some t') :
    KTrieWF 0 t' ∧
    (∀ r o c, SurvTreeMem r o c s → c * 32 + o ∉ ktKeys t ∧ c * 32 + o ∈ ktKeys t') ∧
    (ktKeys t ⊆ ktKeys t') ∧
    (∀ r₁ r₂ o c, SurvTreeMem r₁ o c s → SurvTreeMem r₂ o c s → r₁ = r₂) := by
  induction s generalizing t t' with
  | empty =>
      simp only [checkTreeInjAux, Option.some.injEq] at hchk
      subst hchk
      exact ⟨hwf, fun _ _ _ hm => False.elim hm, Finset.Subset.rfl, fun _ _ _ _ hm => False.elim hm⟩
  | leaf r o c =>
      simp only [checkTreeInjAux] at hchk
      have hk_spec := ktInsert_spec 32 (c * 32 + o) t t' le_rfl hsmall.2
        (by simpa using hwf) (fun v _ => by simp [Nat.mod_one]) (by simpa using hchk)
      refine ⟨by simpa using hk_spec.2.2, ?_, ?_, ?_⟩
      · intro r' o' c' hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        exact ⟨hk_spec.1, by rw [hk_spec.2.1]; exact Finset.mem_insert_self _ _⟩
      · intro x hx; rw [hk_spec.2.1]; exact Finset.mem_insert_of_mem hx
      · intro r₁ r₂ o' c' h1 h2
        rcases h1 with ⟨rfl, rfl, rfl⟩; rcases h2 with ⟨rfl, _, _⟩; rfl
  | node l rbt ihl ihr =>
      dsimp only [checkTreeInjAux] at hchk
      cases hl_res : checkTreeInjAux l t with
      | none => rw [hl_res] at hchk; simp at hchk
      | some t_mid =>
          rw [hl_res] at hchk
          obtain ⟨hwfm, hmemL, hsubL, hinjL⟩ := ihl t t_mid hsmall.1 hwf hl_res
          obtain ⟨hwfr, hmemR, hsubR, hinjR⟩ := ihr t_mid t' hsmall.2 hwfm hchk
          refine ⟨hwfr, ?_, hsubL.trans hsubR, ?_⟩
          · intro r o c hm
            rcases hm with hL | hR
            · obtain ⟨hnotin, hin⟩ := hmemL r o c hL
              exact ⟨hnotin, hsubR hin⟩
            · obtain ⟨hnotin, hin⟩ := hmemR r o c hR
              exact ⟨fun h => hnotin (hsubL h), hin⟩
          · intro r₁ r₂ o c h1 h2
            rcases h1 with h1L | h1R <;> rcases h2 with h2L | h2R
            · exact hinjL r₁ r₂ o c h1L h2L
            · exfalso
              exact (hmemR r₂ o c h2R).1 (hmemL r₁ o c h1L).2
            · exfalso
              exact (hmemR r₁ o c h1R).1 (hmemL r₂ o c h2L).2
            · exact hinjR r₁ r₂ o c h1R h2R

private theorem survTreeAllSmall_of_build (rem t r o c : ℕ)
    (htrem : t + rem ≤ 16) (hr : r < 2 ^ t) (hs : IsCoeffSurv t r)
    (ho : compOddCount t r = o) (hc : compIter t r = c) :
    SurvTreeAllSmall (t + rem) (buildSurvTreeAux rem t r o c) := by
  induction rem generalizing t r o c with
  | zero =>
      have ho_lt : o < 32 := by rw [← ho]; have := compOddCount_le t r; omega
      have hc_lt : c < 2 * 3 ^ t := by
        by_cases ht0 : t = 0
        · subst ht0; rw [pow_zero] at hr; rw [← hc, compIter_zero]; simp only [pow_zero, mul_one]; omega
        · rw [← hc]
          exact lt_of_lt_of_le (coeffSurv_compIter_lt_two_mul_three_pow (by omega) hr hs)
            (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (compOddCount_le t r)))
      have h3t : 3 ^ t ≤ 3 ^ 16 := Nat.pow_le_pow_right (by decide) htrem
      have hk_lt : c * 32 + o < 2 ^ 32 := by
        have h316 : 2 * 3 ^ 16 * 32 + 32 ≤ 2 ^ 32 := by norm_num
        nlinarith
      exact ⟨ho_lt, hk_lt⟩
  | succ rem ih =>
      have h2t : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ _ _
      have hc0_eq : compIter (t + 1) r = if c % 2 = 0 then c / 2 else (3 * c + 1) / 2 := by
        rw [compIter_succ', hc]; unfold compStep; split_ifs <;> rfl
      have ho0_eq : compOddCount (t + 1) r = if c % 2 = 0 then o else o + 1 := by
        rw [compOddCount_succ_forward, ho, hc]; split_ifs <;> omega
      have hv1_iter : compIter t (r + 2 ^ t) = 3 ^ o + c := by
        have := compIter_add_two_pow_mul t r 1
        rw [mul_one, add_comm (2 ^ t) r] at this; rw [this, mul_one, ho, hc]
      have hv1_odd : compOddCount t (r + 2 ^ t) = o := by
        have := compOddCount_add_two_pow_mul t r 1
        rw [mul_one, add_comm (2 ^ t) r] at this; rw [this, ho]
      have hc1_eq : compIter (t + 1) (r + 2 ^ t) =
          if (3 ^ o + c) % 2 = 0 then (3 ^ o + c) / 2 else (3 * (3 ^ o + c) + 1) / 2 := by
        rw [compIter_succ', hv1_iter]; unfold compStep; split_ifs <;> rfl
      have ho1_eq : compOddCount (t + 1) (r + 2 ^ t) =
          if (3 ^ o + c) % 2 = 0 then o else o + 1 := by
        rw [compOddCount_succ_forward, hv1_odd, hv1_iter]; split_ifs <;> omega
      have hsr1 : IsCoeffSurv t (r + 2 ^ t) := fun j hj1 hjt => by
        have hpow : r + 2 ^ t = 2 ^ j * 2 ^ (t - j) + r := by
          conv_lhs => rw [show t = j + (t - j) by omega, pow_add]
          ring
        rw [hpow, compOddCount_add_two_pow_mul]; exact hs j hj1 hjt
      dsimp only [buildSurvTreeAux, SurvTreeAllSmall]
      constructor
      · by_cases hce : c % 2 = 0
        · have ho0 : compOddCount (t + 1) r = o := by rw [ho0_eq, ite_eq_left hce]
          have hc0 : compIter (t + 1) r = c / 2 := by rw [hc0_eq, ite_eq_left hce]
          by_cases htop : 2 ^ (t + 1) ≤ 3 ^ o
          · simp only [hce, htop, ↓reduceIte]
            have hs' : IsCoeffSurv (t + 1) r := fun j hj1 hjle =>
              if hj : j = t + 1 then (hj ▸ (by rwa [ho0])) else hs j hj1 (by omega)
            have := ih (t + 1) r o (c / 2) (by omega) (by rw [h2t]; omega) hs' ho0 hc0
            rwa [show t + 1 + rem = t + (rem + 1) by omega] at this
          · simp only [hce, htop, ↓reduceIte]; trivial
        · have ho0 : compOddCount (t + 1) r = o + 1 := by rw [ho0_eq]; simp [hce]
          have hc0 : compIter (t + 1) r = (3 * c + 1) / 2 := by rw [hc0_eq]; simp [hce]
          by_cases htop : 2 ^ (t + 1) ≤ 3 ^ (o + 1)
          · simp only [hce, htop, ↓reduceIte]
            have hs' : IsCoeffSurv (t + 1) r := fun j hj1 hjle =>
              if hj : j = t + 1 then (hj ▸ (by rwa [ho0])) else hs j hj1 (by omega)
            have := ih (t + 1) r (o + 1) ((3 * c + 1) / 2) (by omega) (by rw [h2t]; omega) hs' ho0 hc0
            rwa [show t + 1 + rem = t + (rem + 1) by omega] at this
          · simp only [hce, htop, ↓reduceIte]; trivial
      · by_cases hve : (3 ^ o + c) % 2 = 0
        · have ho1 : compOddCount (t + 1) (r + 2 ^ t) = o := by rw [ho1_eq, ite_eq_left hve]
          have hc1 : compIter (t + 1) (r + 2 ^ t) = (3 ^ o + c) / 2 := by rw [hc1_eq, ite_eq_left hve]
          by_cases htop : 2 ^ (t + 1) ≤ 3 ^ o
          · simp only [hve, htop, ↓reduceIte]
            have hs' : IsCoeffSurv (t + 1) (r + 2 ^ t) := fun j hj1 hjle =>
              if hj : j = t + 1 then (hj ▸ (by rwa [ho1])) else hsr1 j hj1 (by omega)
            have := ih (t + 1) (r + 2 ^ t) o ((3 ^ o + c) / 2) (by omega)
              (by rw [h2t]; omega) hs' ho1 hc1
            rwa [show t + 1 + rem = t + (rem + 1) by omega] at this
          · simp only [hve, htop, ↓reduceIte]; trivial
        · have ho1 : compOddCount (t + 1) (r + 2 ^ t) = o + 1 := by rw [ho1_eq]; simp [hve]
          have hc1 : compIter (t + 1) (r + 2 ^ t) = (3 * (3 ^ o + c) + 1) / 2 := by
            rw [hc1_eq]; simp [hve]
          by_cases htop : 2 ^ (t + 1) ≤ 3 ^ (o + 1)
          · simp only [hve, htop, ↓reduceIte]
            have hs' : IsCoeffSurv (t + 1) (r + 2 ^ t) := fun j hj1 hjle =>
              if hj : j = t + 1 then (hj ▸ (by rwa [ho1])) else hsr1 j hj1 (by omega)
            have := ih (t + 1) (r + 2 ^ t) (o + 1) ((3 * (3 ^ o + c) + 1) / 2) (by omega)
              (by rw [h2t]; omega) hs' ho1 hc1
            rwa [show t + 1 + rem = t + (rem + 1) by omega] at this
          · simp only [hve, htop, ↓reduceIte]; trivial

private theorem survTree16_card_val : survTreeCount (survTree 16) = 2114 := rfl
private theorem checkKInj_1_to_16_val :
    ((List.range 16).all fun i => checkKInj (i + 1)) = true := rfl

/-- Exact count of `S_{16}` survivors: `2,114` out of `2^{16} = 65,536` residues (`Fin (2^{16})`). -/
theorem survTree16_count : survTreeCount (survTree 16) = 2114 := survTree16_card_val

/-- **Certified Global `S_K` Injectivity (`1 ≤ K ≤ 16`, Universal `∀ q ≥ 1`)**:
For EVERY horizon `1 ≤ K ≤ 16` (`|S_{16}| = 2,114`), EVERY multiplier `q ≥ 1` (in particular
`q = 4`, i.e., `n = 2^(K+2) + r`), and ANY two survivors `r₁, r₂ < 2^K` in `S_K`:
`compIter K (2^K * q + r₁) = compIter K (2^K * q + r₂) → r₁ = r₂`. -/
theorem surv_global_injective_1_to_16 :
    ∀ K : ℕ, 1 ≤ K → K ≤ 16 → ∀ q : ℕ, 1 ≤ q →
      ∀ r₁ r₂ : ℕ, r₁ < 2 ^ K → r₂ < 2 ^ K → IsCoeffSurv K r₁ → IsCoeffSurv K r₂ →
        compIter K (2 ^ K * q + r₁) = compIter K (2 ^ K * q + r₂) → r₁ = r₂ := by
  intro K hK1 hK16 q hq r₁ r₂ hr₁ hr₂ hs₁ hs₂ heq
  obtain ⟨ho_eq, hc_eq⟩ := (surv_compIter_mul_eq_iff hK1 hq hr₁ hr₂ hs₁ hs₂).mp heq
  have hchk_all : ∀ i ∈ List.range 16, checkKInj (i + 1) = true :=
    List.all_eq_true.mp checkKInj_1_to_16_val
  have hchkK : checkKInj K = true := by
    have h1 := hchk_all (K - 1) (List.mem_range.mpr (by omega))
    rwa [show K - 1 + 1 = K by omega] at h1
  unfold checkKInj at hchkK
  rcases Option.isSome_iff_exists.mp hchkK with ⟨t', ht'⟩
  have hsmall : SurvTreeAllSmall K (survTree K) := by
    dsimp only [survTree]
    simpa only [Nat.zero_add] using
      survTreeAllSmall_of_build K 0 0 0 0 (by omega) (by decide) (fun _ h1 h0 => by omega) rfl rfl
  obtain ⟨_, _, _, hinj⟩ := checkTreeInjAux_spec K (survTree K) .empty t' hsmall trivial ht'
  have hm₁ := mem_buildSurvTreeAux K 0 0 0 0 r₁ (by decide) (fun _ h1 h0 => by omega)
    rfl rfl hr₁ (by simpa using hs₁)
  have hm₂ := mem_buildSurvTreeAux K 0 0 0 0 r₂ (by decide) (fun _ h1 h0 => by omega)
    rfl rfl hr₂ (by simpa using hs₂)
  simp only [pow_zero, Nat.one_mul, Nat.add_zero, Nat.zero_add] at hm₁ hm₂
  rw [← ho_eq, ← hc_eq] at hm₂
  exact hinj r₁ r₂ (compOddCount K r₁) (compIter K r₁) hm₁ hm₂

/-! ### Linear `O(K)` Pure-Kernel Trajectory Checker & Minimal Collision Witnesses (`K = 34`, `t = 56`) -/

private def trajCheckLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × Bool × ℕ × ℕ
  | 0, _, _, _, cur, o => (true, true, cur, o)
  | rem + 1, t, r0, p2t, cur, o =>
      let odd := cur % 2 == 1
      let cur' := if odd then (3 * cur + 1) / 2 else cur / 2
      let o' := if odd then o + 1 else o
      let p2' := 2 * p2t
      let survHere := Nat.ble p2' (3 ^ o')
      let nonDropHere := Nat.ble r0 cur'
      let (sRest, ndRest, vEnd, oEnd) := trajCheckLoop rem (t + 1) r0 p2' cur' o'
      (survHere && sRest, nonDropHere && ndRest, vEnd, oEnd)

private theorem trajCheckLoop_sound (rem t r₀ cur o : ℕ)
    (_ht : 2 ^ t ≤ 2 ^ t) :
    let res := trajCheckLoop rem t r₀ (2 ^ t) cur o
    res.2.2.1 = compIter rem cur ∧
    res.2.2.2 = o + compOddCount rem cur ∧
    (res.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → 2 ^ (t + j) ≤ 3 ^ (o + compOddCount j cur)) ∧
    (res.2.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → r₀ ≤ compIter j cur) := by
  induction rem generalizing t cur o with
  | zero =>
      simp only [trajCheckLoop, compIter_zero, compOddCount, Nat.add_zero, true_iff, true_and]
      exact ⟨fun _ h1 h0 => by omega, fun _ h1 h0 => by omega⟩
  | succ rem ih =>
      have hpow : 2 * 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ']
      have ih_spec := ih (t + 1) (compStep cur)
      by_cases hodd : cur % 2 = 1
      · have hbo : (cur % 2 == 1) = true := beq_iff_eq.mpr hodd
        have hstep : (3 * cur + 1) / 2 = compStep cur := (compStep_odd hodd).symm
        have ih' := ih_spec (o + 1) (le_refl _)
        dsimp only at ih'
        simp only [trajCheckLoop, hbo, ↓reduceIte, hstep, hpow]
        rw [ih'.1, ih'.2.1, compIter_succ]
        have hodd_step : o + compOddCount (rem + 1) cur = o + 1 + compOddCount rem (compStep cur) := by
          simp only [compOddCount, show ¬ cur % 2 = 0 by omega, ↓reduceIte]; omega
        refine ⟨rfl, hodd_step.symm, ?_, ?_⟩
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simp only [compOddCount, show ¬ cur % 2 = 0 by omega, ↓reduceIte]
              have h0 : 2 ^ (t + 1) ≤ 3 ^ (o + 1) := h.1
              simpa [Nat.add_comm 1 (compOddCount _ _)] using h0
            · have hsub := ih'.2.2.1.mp h.2 (j - 1) (by omega) (by omega)
              rw [show t + 1 + (j - 1) = t + j by omega] at hsub
              have hjo : compOddCount j cur = 1 + compOddCount (j - 1) (compStep cur) := by
                rw [show j = (j - 1) + 1 by omega]; simp [compOddCount, show ¬ cur % 2 = 0 by omega]
              rwa [hjo, ← Nat.add_assoc]
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨?_, ih'.2.2.1.mpr fun j hj1 hjle => ?_⟩
            · have h1 := h 1 le_rfl (by omega)
              simpa [compOddCount, show ¬ cur % 2 = 0 by omega] using h1
            · have h1 := h (j + 1) (by omega) (by omega)
              rw [show t + (j + 1) = t + 1 + j by omega] at h1
              have hjo : compOddCount (j + 1) cur = 1 + compOddCount j (compStep cur) := by
                simp [compOddCount, show ¬ cur % 2 = 0 by omega]
              rwa [hjo, ← Nat.add_assoc] at h1
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simpa [compIter_succ] using h.1
            · have hsub := ih'.2.2.2.mp h.2 (j - 1) (by omega) (by omega)
              rwa [← compIter_succ, show j - 1 + 1 = j by omega] at hsub
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨by simpa [compIter_succ] using h 1 le_rfl (by omega),
              ih'.2.2.2.mpr fun j hj1 hjle => ?_⟩
            have h1 := h (j + 1) (by omega) (by omega)
            rwa [compIter_succ] at h1
      · have hev : cur % 2 = 0 := by omega
        have hbo : (cur % 2 == 1) = false := beq_false_of_ne hodd
        have hstep : cur / 2 = compStep cur := (compStep_even hev).symm
        have ih' := ih_spec o (le_refl _)
        dsimp only at ih'
        simp only [trajCheckLoop, hbo, Bool.false_eq_true, ↓reduceIte, hstep, hpow]
        rw [ih'.1, ih'.2.1, compIter_succ]
        have hev_step : o + compOddCount (rem + 1) cur = o + compOddCount rem (compStep cur) := by
          simp only [compOddCount, hev, ↓reduceIte, zero_add]
        refine ⟨rfl, hev_step.symm, ?_, ?_⟩
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simpa [compOddCount, hev] using h.1
            · have hsub := ih'.2.2.1.mp h.2 (j - 1) (by omega) (by omega)
              rw [show t + 1 + (j - 1) = t + j by omega] at hsub
              have hjo : compOddCount j cur = compOddCount (j - 1) (compStep cur) := by
                rw [show j = (j - 1) + 1 by omega]; simp [compOddCount, hev]
              rwa [hjo]
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨?_, ih'.2.2.1.mpr fun j hj1 hjle => ?_⟩
            · have h1 := h 1 le_rfl (by omega)
              simpa [compOddCount, hev] using h1
            · have h1 := h (j + 1) (by omega) (by omega)
              rw [show t + (j + 1) = t + 1 + j by omega] at h1
              have hjo : compOddCount (j + 1) cur = compOddCount j (compStep cur) := by
                simp [compOddCount, hev]
              rwa [hjo] at h1
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simpa [compIter_succ] using h.1
            · have hsub := ih'.2.2.2.mp h.2 (j - 1) (by omega) (by omega)
              rwa [← compIter_succ, show j - 1 + 1 = j by omega] at hsub
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨by simpa [compIter_succ] using h 1 le_rfl (by omega),
              ih'.2.2.2.mpr fun j hj1 hjle => ?_⟩
            have h1 := h (j + 1) (by omega) (by omega)
            rwa [compIter_succ] at h1

private theorem trajCheckLoop_coeffSurv {K r : ℕ}
    (h : (trajCheckLoop K 0 r 1 r 0).1 = true) : IsCoeffSurv K r := by
  have hs := (trajCheckLoop_sound K 0 r r 0 le_rfl).2.2.1
  intro j hj1 hjle
  have := hs.mp h j hj1 hjle
  simpa using this

private theorem trajCheckLoop_not_coeffSurv {K r : ℕ}
    (h : (trajCheckLoop K 0 r 1 r 0).1 = false) : ¬ IsCoeffSurv K r := by
  have hs := (trajCheckLoop_sound K 0 r r 0 le_rfl).2.2.1
  intro hsurv
  have ht : (trajCheckLoop K 0 r 1 r 0).1 = true :=
    hs.mpr (fun j hj1 hjle => by simpa using hsurv j hj1 hjle)
  rw [h] at ht; contradiction

private theorem trajCheckLoop_nonDrop {K r : ℕ}
    (h : (trajCheckLoop K 0 r 1 r 0).2.1 = true) : ∀ t ≤ K, r ≤ compIter t r := by
  have hs := (trajCheckLoop_sound K 0 r r 0 le_rfl).2.2.2
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0; simp [compIter_zero]
  · exact hs.mp h t (by omega) ht

private theorem trajCheckLoop_val {K r : ℕ} :
    (trajCheckLoop K 0 r 1 r 0).2.2.1 = compIter K r :=
  (trajCheckLoop_sound K 0 r r 0 le_rfl).1

private theorem trajCheckLoop_odd {K r : ℕ} :
    (trajCheckLoop K 0 r 1 r 0).2.2.2 = compOddCount K r := by
  simpa using (trajCheckLoop_sound K 0 r r 0 le_rfl).2.1

private theorem s34_witness_a_val :
    trajCheckLoop 34 0 5348744187 1 5348744187 0 = (true, true, 9770112830, 22) := rfl

private theorem s34_witness_b_val :
    trajCheckLoop 34 0 5348744191 1 5348744191 0 = (true, true, 9770112830, 22) := rfl

/-- **Certified Minimal `K_min = 34` Global `S_K` Collision Witness `(59 mod 64, d = +4)`**:
`a = 5,348,744,187` (`≡ 59 [MOD 64]`) and `b = 5,348,744,191 = a + 4` BOTH belong to `S_{34}`,
BOTH stay `≥ start` at EVERY step `0 ≤ t ≤ 34`, BOTH accumulate `o = 22` odd steps, and BOTH merge at
compressed step `34` onto `9,770,112,830` (lifting identically to all `2^{34} * q + a` and `2^{34} * q + b`). -/
theorem s34_collision_witness_5348744187 :
    let a := 5348744187
    let b := 5348744191
    b = a + 4 ∧ a % 64 = 59 ∧
      IsCoeffSurv 34 a ∧ IsCoeffSurv 34 b ∧
      (∀ t ≤ 34, a ≤ compIter t a ∧ b ≤ compIter t b) ∧
      compOddCount 34 a = 22 ∧ compOddCount 34 b = 22 ∧
      compIter 34 a = 9770112830 ∧ compIter 34 b = 9770112830 ∧
      (∀ q : ℕ, compIter 34 (2 ^ 34 * q + a) = compIter 34 (2 ^ 34 * q + b)) := by
  intro a b
  have hsa : IsCoeffSurv 34 a :=
    trajCheckLoop_coeffSurv (by rw [s34_witness_a_val])
  have hsb : IsCoeffSurv 34 b :=
    trajCheckLoop_coeffSurv (by rw [s34_witness_b_val])
  have hnda : ∀ t ≤ 34, a ≤ compIter t a :=
    trajCheckLoop_nonDrop (by rw [s34_witness_a_val])
  have hndb : ∀ t ≤ 34, b ≤ compIter t b :=
    trajCheckLoop_nonDrop (by rw [s34_witness_b_val])
  have hca : compIter 34 a = 9770112830 := by
    rw [← trajCheckLoop_val, s34_witness_a_val]
  have hcb : compIter 34 b = 9770112830 := by
    rw [← trajCheckLoop_val, s34_witness_b_val]
  have hoa : compOddCount 34 a = 22 := by
    rw [← trajCheckLoop_odd, s34_witness_a_val]
  have hob : compOddCount 34 b = 22 := by
    rw [← trajCheckLoop_odd, s34_witness_b_val]
  refine ⟨rfl, by norm_num, hsa, hsb, fun t ht => ⟨hnda t ht, hndb t ht⟩, hoa, hob, hca, hcb, ?_⟩
  intro q
  rw [compIter_add_two_pow_mul, compIter_add_two_pow_mul, hoa, hob, hca, hcb]

private theorem w56_witness_a_val :
    trajCheckLoop 56 0 311291 1 311291 0 = (true, true, 648425, 36) := rfl

private theorem w56_witness_b_val :
    trajCheckLoop 56 0 311295 1 311295 0 = (true, true, 648425, 36) := rfl

/-- **Certified `[1..1,000,000]` Unique `Δo = 0` Collision Witness (`t = 56`)**:
`a = 311,291` and `b = 311,295 = a + 4` (`≡ 59 [MOD 64]`) BOTH belong to `S_{56}`, BOTH remain
`≥ start` for ALL `0 ≤ t ≤ 56`, BOTH accumulate `o = 36` odd steps, and BOTH merge at `t = 56`
onto `648,425`. -/
theorem oneM_unique_deltaO0_witness_311291 :
    let a := 311291
    let b := 311295
    b = a + 4 ∧ a % 64 = 59 ∧
      IsCoeffSurv 56 a ∧ IsCoeffSurv 56 b ∧
      (∀ t ≤ 56, a ≤ compIter t a ∧ b ≤ compIter t b) ∧
      compOddCount 56 a = 36 ∧ compOddCount 56 b = 36 ∧
      compIter 56 a = 648425 ∧ compIter 56 b = 648425 := by
  intro a b
  have hsa : IsCoeffSurv 56 a :=
    trajCheckLoop_coeffSurv (by rw [w56_witness_a_val])
  have hsb : IsCoeffSurv 56 b :=
    trajCheckLoop_coeffSurv (by rw [w56_witness_b_val])
  have hnda : ∀ t ≤ 56, a ≤ compIter t a :=
    trajCheckLoop_nonDrop (by rw [w56_witness_a_val])
  have hndb : ∀ t ≤ 56, b ≤ compIter t b :=
    trajCheckLoop_nonDrop (by rw [w56_witness_b_val])
  have hca : compIter 56 a = 648425 := by
    rw [← trajCheckLoop_val, w56_witness_a_val]
  have hcb : compIter 56 b = 648425 := by
    rw [← trajCheckLoop_val, w56_witness_b_val]
  have hoa : compOddCount 56 a = 36 := by
    rw [← trajCheckLoop_odd, w56_witness_a_val]
  have hob : compOddCount 56 b = 36 := by
    rw [← trajCheckLoop_odd, w56_witness_b_val]
  exact ⟨rfl, by norm_num, hsa, hsb, fun t ht => ⟨hnda t ht, hndb t ht⟩, hoa, hob, hca, hcb⟩

end PreimageMergeAndSurvivorInjectivity

/-!
## §3. Non-Drop Prefix Exponential Dominance & `s* = v_2(d)` Unlock Witnesses
-/

section PrefixDominanceAndWitnesses

/-- **Exact Integer Non-Drop ⇒ Asymptotic Prefix Exponential Dominance (`2^(t+1) < 3^m`)**:
For ANY integers `K, r : ℕ`, if every `j ≤ K` satisfies `compConst j r < r` AND `r ≤ compIter j r`
(trajectory non-drop on an integer exceeding its affine drift prefix, or any congruence lift
`2^K * q + r` with large `q`), then `IsCoeffSurv K r` holds and therefore EVERY odd step `t < K`
(`compIter t r % 2 = 1`) satisfies `2 ^ (t + 1) < 3 ^ compOddCount (t + 1) r`. -/
theorem nonDrop_large_oddStep_three_pow_gt {K r : ℕ}
    (hnd : ∀ j, 1 ≤ j → j ≤ K → compConst j r < r ∧ r ≤ compIter j r) :
    IsCoeffSurv K r ∧
      (∀ t : ℕ, t < K → 2 ^ (t + 1) < 3 ^ compOddCount (t + 1) r ∨ compIter t r % 2 = 0) := by
  have hs : IsCoeffSurv K r := by
    intro j hj1 hjK
    obtain ⟨hc_lt, hr_le⟩ := hnd j hj1 hjK
    have haff := comp_affine j r
    change 2 ^ j * compIter j r = 3 ^ compOddCount j r * r + compConst j r at haff
    have hmul : 2 ^ j * r ≤ 3 ^ compOddCount j r * r + compConst j r := by
      calc 2 ^ j * r ≤ 2 ^ j * compIter j r := Nat.mul_le_mul_left _ hr_le
        _ = 3 ^ compOddCount j r * r + compConst j r := haff
    by_contra hlt
    have hle : 3 ^ compOddCount j r + 1 ≤ 2 ^ j := by omega
    have hbig : (3 ^ compOddCount j r + 1) * r ≤ 2 ^ j * r := Nat.mul_le_mul_right r hle
    have hsplit : (3 ^ compOddCount j r + 1) * r = 3 ^ compOddCount j r * r + r := by ring
    omega
  exact ⟨hs, fun t ht => coeffSurv_oddStep_three_pow_gt_two_pow hs ht⟩

/-- **Exact Integer Affine Collision Drift Equation**:
If `compIter K a = compIter K b` and `compOddCount K a = compOddCount K b`, then
`3 ^ compOddCount K a * b + compConst K b = 3 ^ compOddCount K a * a + compConst K a`. -/
theorem collision_affine_diff_eq {K a b : ℕ}
    (hiter : compIter K a = compIter K b) (hodd : compOddCount K a = compOddCount K b) :
    3 ^ compOddCount K a * b + compConst K b = 3 ^ compOddCount K a * a + compConst K a := by
  have ha := comp_affine K a
  have hb := comp_affine K b
  change 2 ^ K * compIter K a = 3 ^ compOddCount K a * a + compConst K a at ha
  change 2 ^ K * compIter K b = 3 ^ compOddCount K b * b + compConst K b at hb
  rw [hiter] at ha
  rw [← hodd] at hb
  exact hb.symm.trans ha

private theorem k18_s1_r_val :
    trajCheckLoop 18 0 121471 1 121471 0 = (true, true, 246260, 12) := rfl
private theorem k18_s1_p_val :
    trajCheckLoop 18 0 121469 1 121469 0 = (false, false, 246260, 12) := rfl

private theorem k19_s2_r_val :
    trajCheckLoop 19 0 45567 1 45567 0 = (true, true, 46190, 12) := rfl
private theorem k19_s2_p_val :
    trajCheckLoop 19 0 45563 1 45563 0 = (false, false, 46190, 12) := rfl

private theorem k25_s3_r_val :
    trajCheckLoop 25 0 158491 1 158491 0 = (true, true, 203330, 16) := rfl
private theorem k25_s3_p_val :
    trajCheckLoop 25 0 158483 1 158483 0 = (false, false, 203330, 16) := rfl

private theorem k29_s4_r_val :
    trajCheckLoop 29 0 15586239 1 15586239 0 = (true, true, 33742352, 19) := rfl
private theorem k29_s4_p1_val :
    trajCheckLoop 29 0 15586223 1 15586223 0 = (false, false, 33742352, 19) := rfl
private theorem k29_s4_p2_val :
    trajCheckLoop 29 0 15586192 1 15586192 0 = (false, false, 33742352, 19) := rfl
private theorem k29_s4_early12 :
    compIter 12 15586223 = compIter 12 15586192 := rfl

private theorem k29_pos2_r_val :
    trajCheckLoop 29 0 186904231 1 186904231 0 = (true, true, 404625368, 19) := rfl
private theorem k29_pos2_p_val :
    trajCheckLoop 29 0 186904233 1 186904233 0 = (false, false, 404625368, 19) := rfl

/-- **Certified Quantized `s* = v_2(d)` Unlock Witnesses (`s* = 1, 2, 3, 4`) & First `+d = +2` Coalescence**:
1. `K = 18, s* = 1`: `(121471, 121469)` (`r ∈ S_{18}, r - 2 ∉ S_{18}`, merge at `K = 18`, `o = 12`).
2. `K = 19, s* = 2`: `(45567, 45563)` (`r ∈ S_{19}, r - 4 ∉ S_{19}`, merge at `K = 19`, `o = 12`).
3. `K = 25, s* = 3`: `(158491, 158483)` (`r ∈ S_{25}, r - 8 ∉ S_{25}`, merge at `K = 25`, `o = 16`).
4. `K = 29, s* = 4` triple: `{15586192, 15586223, 15586239}` (`r ∈ S_{29}`, `p₁ = r - 16`,
   `p₂ = r - 47` merge early at `s = 12`, all 3 merge at `K = 29` with `o = 19`).
5. `K = 29, +d = +2`: `(186904231, 186904233)` (`r ∈ S_{29}, r + 2 ∉ S_{29}`, merge at `K = 29`, `o = 19`). -/
theorem s_star_unlock_witnesses :
    (IsCoeffSurv 18 121471 ∧ ¬ IsCoeffSurv 18 121469 ∧
      compIter 18 121471 = compIter 18 121469 ∧
      compOddCount 18 121471 = compOddCount 18 121469) ∧
    (IsCoeffSurv 19 45567 ∧ ¬ IsCoeffSurv 19 45563 ∧
      compIter 19 45567 = compIter 19 45563 ∧
      compOddCount 19 45567 = compOddCount 19 45563) ∧
    (IsCoeffSurv 25 158491 ∧ ¬ IsCoeffSurv 25 158483 ∧
      compIter 25 158491 = compIter 25 158483 ∧
      compOddCount 25 158491 = compOddCount 25 158483) ∧
    (IsCoeffSurv 29 15586239 ∧ ¬ IsCoeffSurv 29 15586223 ∧ ¬ IsCoeffSurv 29 15586192 ∧
      compIter 12 15586223 = compIter 12 15586192 ∧
      compIter 29 15586239 = compIter 29 15586223 ∧
      compIter 29 15586239 = compIter 29 15586192 ∧
      compOddCount 29 15586239 = 19 ∧
      compOddCount 29 15586223 = 19 ∧ compOddCount 29 15586192 = 19) ∧
    (IsCoeffSurv 29 186904231 ∧ ¬ IsCoeffSurv 29 186904233 ∧
      compIter 29 186904231 = compIter 29 186904233 ∧
      compOddCount 29 186904231 = 19 ∧ compOddCount 29 186904233 = 19) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, k29_s4_early12, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact trajCheckLoop_coeffSurv (by rw [k18_s1_r_val])
  · exact trajCheckLoop_not_coeffSurv (by rw [k18_s1_p_val])
  · rw [← trajCheckLoop_val, ← trajCheckLoop_val, k18_s1_r_val, k18_s1_p_val]
  · rw [← trajCheckLoop_odd, ← trajCheckLoop_odd, k18_s1_r_val, k18_s1_p_val]
  · exact trajCheckLoop_coeffSurv (by rw [k19_s2_r_val])
  · exact trajCheckLoop_not_coeffSurv (by rw [k19_s2_p_val])
  · rw [← trajCheckLoop_val, ← trajCheckLoop_val, k19_s2_r_val, k19_s2_p_val]
  · rw [← trajCheckLoop_odd, ← trajCheckLoop_odd, k19_s2_r_val, k19_s2_p_val]
  · exact trajCheckLoop_coeffSurv (by rw [k25_s3_r_val])
  · exact trajCheckLoop_not_coeffSurv (by rw [k25_s3_p_val])
  · rw [← trajCheckLoop_val, ← trajCheckLoop_val, k25_s3_r_val, k25_s3_p_val]
  · rw [← trajCheckLoop_odd, ← trajCheckLoop_odd, k25_s3_r_val, k25_s3_p_val]
  · exact trajCheckLoop_coeffSurv (by rw [k29_s4_r_val])
  · exact trajCheckLoop_not_coeffSurv (by rw [k29_s4_p1_val])
  · exact trajCheckLoop_not_coeffSurv (by rw [k29_s4_p2_val])
  · rw [← trajCheckLoop_val, ← trajCheckLoop_val, k29_s4_r_val, k29_s4_p1_val]
  · rw [← trajCheckLoop_val, ← trajCheckLoop_val, k29_s4_r_val, k29_s4_p2_val]
  · rw [← trajCheckLoop_odd, k29_s4_r_val]
  · rw [← trajCheckLoop_odd, k29_s4_p1_val]
  · rw [← trajCheckLoop_odd, k29_s4_p2_val]
  · exact trajCheckLoop_coeffSurv (by rw [k29_pos2_r_val])
  · exact trajCheckLoop_not_coeffSurv (by rw [k29_pos2_p_val])
  · rw [← trajCheckLoop_val, ← trajCheckLoop_val, k29_pos2_r_val, k29_pos2_p_val]
  · rw [← trajCheckLoop_odd, k29_pos2_r_val]
  · rw [← trajCheckLoop_odd, k29_pos2_p_val]

end PrefixDominanceAndWitnesses

/-!
## §4. Master Capstone Theorem
-/

/-- **Master Capstone (`infinite_binary_diamonds_and_survivor_injectivity_master`)**:
Unifies ALL infinite binary diamond coalescence families (`d = 1..5`, `1/4 - 2^{-K}` lower density,
certified `Fin (2^{12})` & `Fin (2^{16})` densities), preimage merge dichotomy + global `S_K`
injectivity across `1 ≤ K ≤ 16` (`|S_{16}| = 2,114`) vs `K_min = 34` (`5348744187, 5348744191`) and
`[1..1M]` (`311291, 311295`), and symbolic prefix exponential dominance (`2^(t+1) < 3^m`) together
with all quantized `s* = 1..4` and `+d = +2` unlock witnesses. -/
theorem infinite_binary_diamonds_and_survivor_injectivity_master :
    (∀ k r : ℕ, 3 ≤ k →
      let lo := 2 ^ (k - 2) * (4 * r + diamondM k) - 2
      compIter k lo = (3 ^ (k - 2) * (4 * r + diamondM k) - 1) / 4 ∧
      compIter k (lo + 1) = (3 ^ (k - 2) * (4 * r + diamondM k) - 1) / 4) ∧
    (∀ k r : ℕ, 4 ≤ k →
      let lo := 2 ^ (k - 2) * (4 * r + diamondM (k - 1)) - 4
      compIter k lo = (3 ^ (k - 3) * (4 * r + diamondM (k - 1)) - 1) / 4 ∧
      compIter k (lo + 2) = (3 ^ (k - 3) * (4 * r + diamondM (k - 1)) - 1) / 4) ∧
    (∀ k r : ℕ, 6 ≤ k →
      let lo3 := 2 ^ (k - 2) * (4 * r + diamondM k) - 6
      let lo5 := 2 ^ (k - 2) * (4 * r + diamondM k) - 8
      compIter k lo3 = (3 ^ (k - 4) * (4 * r + diamondM k) - 1) / 4 ∧
      compIter k (lo3 + 3) = (3 ^ (k - 4) * (4 * r + diamondM k) - 1) / 4 ∧
      compIter k lo5 = (3 ^ (k - 4) * (4 * r + diamondM k) - 1) / 4 ∧
      compIter k (lo5 + 5) = (3 ^ (k - 4) * (4 * r + diamondM k) - 1) / 4) ∧
    (∀ k r : ℕ, 5 ≤ k →
      let lo4 := 2 ^ (k - 2) * (4 * r + diamondM k) - 8
      compIter k lo4 = (3 ^ (k - 4) * (4 * r + diamondM k) - 1) / 4 ∧
      compIter k (lo4 + 4) = (3 ^ (k - 4) * (4 * r + diamondM k) - 1) / 4) ∧
    (∀ K : ℕ, 3 ≤ K → (1 : ℝ) / 4 - 1 / (2 : ℝ) ^ K ≤
      lowerNatDensity (fun n : ℕ =>
        compIter K n = compIter K (n + 1) ∧
        collatzIter (2 * K - 2) n = collatzIter (2 * K - 2) (n + 1) ∧
        (ReachesOne n ↔ ReachesOne (n + 1)) ∧
        totalStoppingTime n = totalStoppingTime (n + 1))) ∧
    ((Finset.univ.filter (fun r : Fin 4096 =>
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ 15 ∧ r.val + d < 4096 ∧
        compIter 12 (r.val + d) = compIter 12 r.val ∧
        compOddCount 12 (r.val + d) = compOddCount 12 r.val)).card = 2443) ∧
    ((Finset.univ.filter (fun r : Fin 65536 =>
      ¬ IsCoeffSurv 16 r.val ∨
        (0 < r.val ∧ compIter 16 (r.val - 1) = compIter 16 r.val ∧
          compOddCount 16 (r.val - 1) = compOddCount 16 r.val))).card = 63816) ∧
    (∀ a b : ℕ, compStep a = compStep b → a ≠ b →
      (a % 2 = 0 ∧ b % 2 = 1 ∧ a = 3 * b + 1 ∧ a / 2 < a) ∨
      (b % 2 = 0 ∧ a % 2 = 1 ∧ b = 3 * a + 1 ∧ b / 2 < b)) ∧
    (∀ K : ℕ, 1 ≤ K → K ≤ 16 → ∀ q : ℕ, 1 ≤ q →
      ∀ r₁ r₂ : ℕ, r₁ < 2 ^ K → r₂ < 2 ^ K → IsCoeffSurv K r₁ → IsCoeffSurv K r₂ →
        compIter K (2 ^ K * q + r₁) = compIter K (2 ^ K * q + r₂) → r₁ = r₂) ∧
    (IsCoeffSurv 34 5348744187 ∧ IsCoeffSurv 34 5348744191 ∧
      compIter 34 5348744187 = compIter 34 5348744191 ∧
      IsCoeffSurv 56 311291 ∧ IsCoeffSurv 56 311295 ∧
      compIter 56 311291 = 648425 ∧ compIter 56 311295 = 648425) ∧
    (∀ K r : ℕ, (∀ j, 1 ≤ j → j ≤ K → compConst j r < r ∧ r ≤ compIter j r) →
      IsCoeffSurv K r ∧
      2 * compConst K r ≤ compOddCount K r * 3 ^ compOddCount K r ∧
      ∀ t : ℕ, t < K → 2 ^ (t + 1) < 3 ^ compOddCount (t + 1) r ∨ compIter t r % 2 = 0) ∧
    (IsCoeffSurv 18 121471 ∧ ¬ IsCoeffSurv 18 121469 ∧ compIter 18 121471 = compIter 18 121469 ∧
      IsCoeffSurv 19 45567 ∧ ¬ IsCoeffSurv 19 45563 ∧ compIter 19 45567 = compIter 19 45563 ∧
      IsCoeffSurv 25 158491 ∧ ¬ IsCoeffSurv 25 158483 ∧ compIter 25 158491 = compIter 25 158483 ∧
      IsCoeffSurv 29 15586239 ∧ ¬ IsCoeffSurv 29 15586223 ∧ ¬ IsCoeffSurv 29 15586192 ∧
      compIter 29 15586239 = compIter 29 15586223 ∧ compIter 29 15586239 = compIter 29 15586192 ∧
      IsCoeffSurv 29 186904231 ∧ ¬ IsCoeffSurv 29 186904233 ∧ compIter 29 186904231 = compIter 29 186904233) := by
  refine ⟨?_, ?_, ?_, ?_, consecutive_coalescence_lower_density_ge,
      fin12_coal_ge_59_100.1, fin16_joint_terras_coal_ge_97_100.1, ?_,
      surv_global_injective_1_to_16, ?_, ?_, ?_⟩
  · intro k r hk
    have h := binary_diamond_d1_all_k (r := r) hk
    exact ⟨h.1, h.2.1⟩
  · intro k r hk
    have h := binary_diamond_d2_all_k (r := r) hk
    exact ⟨h.1, h.2.1⟩
  · intro k r hk
    have h3 := binary_diamond_d3_all_k (r := r) hk
    have h5 := binary_diamond_d5_all_k (r := r) hk
    exact ⟨h3.1, h3.2.1, h5.1, h5.2.1⟩
  · intro k r hk
    have h4 := binary_diamond_d4_all_k (r := r) hk
    exact ⟨h4.1, h4.2.1⟩
  · intro a b heq hne
    rcases compStep_merge_dichotomy heq hne with
      ⟨ha, hb, haeq, _, hlt, _⟩ | ⟨hb, ha, hbeq, _, hlt, _⟩
    · left; exact ⟨ha, hb, haeq, hlt⟩
    · right; exact ⟨hb, ha, hbeq, hlt⟩
  · obtain ⟨_, _, hsa, hsb, _, _, _, hca, hcb, _⟩ := s34_collision_witness_5348744187
    obtain ⟨_, _, h1a, h1b, _, _, _, h1c, h1d⟩ := oneM_unique_deltaO0_witness_311291
    exact ⟨hsa, hsb, hca.trans hcb.symm, h1a, h1b, h1c, h1d⟩
  · intro K r hnd
    rcases nonDrop_large_oddStep_three_pow_gt hnd with ⟨hs, hpow⟩
    exact ⟨hs, coeffSurv_compConst_le_mul K r hs, hpow⟩
  · rcases s_star_unlock_witnesses with ⟨⟨a1, a2, a3, _⟩, ⟨b1, b2, b3, _⟩,
      ⟨c1, c2, c3, _⟩, ⟨d1, d2, d3, _, d4, d5, _⟩, ⟨e1, e2, e3, _⟩⟩
    exact ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3, d4, d5, e1, e2, e3⟩

end InfiniteBinaryDiamondsAndSurvivorInjectivity

end
