module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Pow
public import Mathlib.Data.Rat.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 2 Wave 2: Pure-`ℕ` LTE `1`-Circuits, Power-of-Two Halving Obstruction, Mod-`24` ALL-`m` `m`-Circuits, `5/8` Denominator Exclusion, Half-Balanced Spread, & Bounded-Defect Cyclotomic Obstructions (`ZERO` Baker, `ZERO` Sieves)

Pure-theory ALL-`K` / ALL-`m` global no-cycle mechanisms for `3x + 1` depending **ONLY on committed
`HEAD == 92723d5`**, with **ZERO** `K_max` sieves, **ZERO** Baker/Rhin/PNT hypotheses, and **ZERO**
option overrides. Every mechanism is explicitly falsification-tested against `3x - 1` (`{5, 7}`,
`{17..91}`) and `ℤ_{(2)}` rational cycles directly in Lean:

1. **§1. Elementary `p = 2, 3` Lifting-the-Exponent (LTE) Toolkit, Complete ALL-`(a, K)` `1`-Circuit
   Classification (`[IR2A]`), & Universal `w % 8 ∈ {1, 3}` / `5^{2c+1}` Obstruction (`[IS2B]`+)**:
   - **`two_pow_dvd_three_pow_sub_one_le`** (`2^d ∣ 3^n - 1 → 2^d ≤ 4 * n`) and
     **`three_pow_dvd_two_pow_sub_one_ord`** (`3^a ∣ 2^d - 1 → 2 * 3^(a - 1) ∣ d`) — pure-`ℕ` LTE.
   - **`one_circuit_three_pow_classification_three_x_plus_one`**: ALL `(a, K)` `1`-circuits with
     `x_0 = 3^a * 2^K - 1` exist iff `(a, K, S) = (0, 1, 2)` (`{1}`).
   - **`one_circuit_three_pow_classification_three_x_minus_one`** (exact `3x - 1` contrast): ALL
     `(a, K)` `3x - 1` `1`-circuits with `x_0 = 3^a * 2^K + 1` exist iff `(a, K, d) = (0, 2, 1)` (`{5, 7}`).
   - **`one_circuit_w_mod_eight_obstruction`** & **`no_one_circuit_five_odd_pow_all_K`**: EVERY
     nontrivial `3x + 1` `1`-circuit has `w ≥ 5`, `b ≥ 4`, and `w % 8 ∈ {1, 3}` — killing `50%` of
     all odd `w` (including ALL `3^a * 5^{2c+1}` and `3^a * 7^{2c+1}`), contrasted with `3x - 1`'s
     disjoint `{5, 7} mod 8` lock.

2. **§2. ALL-`t`, ALL-`K`, ALL-`w` Power-of-Two `1`-Circuit Obstruction (`b = 2^t + 1`) &
   Zero-Catalan Mersenne Prime-Power Obstruction**:
   - **`no_one_circuit_pow_two_extra_halvings_all_K`**: For EVERY `K ≥ 2`, EVERY `t ≥ 0`, and EVERY
     `x_0` (no restriction on `w`!), NO `3x + 1` `1`-circuit has `b = 2^t + 1` (Fermat-factor mod-`8`
     + `v_5 = 1` + mod-`5` odd-`K` contradiction; contrasted with `3x - 1`'s `{5, 7}` at `t = 0`).
   - **`mersenne_ne_prime_pow_ge_two`** & **`no_one_circuit_mersenne_prime_power_all_K`**: Zero-Catalan
     elementary proof that `2^d - 1 ≠ p^e` for all `e ≥ 2`, ruling out all prime-power `2^{b-1} - 1`.

3. **§3. Complete ALL-`m`, ALL-`K` Mod-`24` Constant-Prefix `m`-Circuit Theorem (`[IS2A]`)**:
   - **`mod24_const_prefix_m_circuit_three_x_plus_one`**: Kills `6/8 = 75%` of coprime prefixes
     `m₀ % 24 ∈ {1, 5, 7, 11, 13, 23}` across ALL `m ≥ 1, K ≥ 1` (forcing `m₀ = 1, a_i = 1` `{1}`
     on `1 mod 24`, including ALL Mersenne-valley `m`-circuits!), and combines with §1 to kill
     `8/12 = 66.7%` of ALL odd `1`-circuit prefixes `w` mod `24` (leaving only `{3, 9, 17, 19}`).
   - **`mod24_const_prefix_m_circuit_three_x_minus_one`** (exact mirror-flip contrast): kills
     `{1, 11, 13, 17, 19, 23} mod 24`, uniquely forces `{5, 7}` on `1 mod 24`, and leaves `{5, 7}`
     open for `{17..91}`'s valley `41 = 5 * 2^3 + 1`.

4. **§4. Complete ALL-`K` Denominator `2^S - 3^K` Perfect-Square & `5/8` Mod-`24` Prime-Power Exclusion**:
   - **`three_x_plus_one_denom_ne_sq_and_five_eighths_prime_pow_all_K`**: For ALL `K ≥ 2`, `D ≠ m^2`,
     `D ≠ p^e` whenever `e` is even OR `p % 24 ∉ {5, 13, 23}`, and whenever `K, S` are both even
     `D` splits into coprime factors `≥ 5, ≥ 13` — contrasted with `3x - 1`'s `D_- = 1 = 1^2` and
     `D_- = 139 ≡ 19 (mod 24)` prime.

5. **§5. Half-Balanced Spread (`[IR2B]`), Zero-Enumeration `k_0 ≤ 4` Exclusion, Palindromic `2`-Circuit
   Modular Divisibility, & Generalized Bounded-Defect (`1 ≤ |Δ| ≤ (d-1)r`) Cyclotomic Obstruction**:
   - **`half_balanced_cycle_exact_sum_diff_and_spread_obstruction`** + **`no_half_balanced_cycle_k0_le_four`**.
   - **`palindromic_two_circuit_exact_modular_divisibility`**.
   - **`no_single_bounded_defect_periodic_cycle_all_K`** (ALL `d ≥ 2, m ≥ 1, r ≥ 1, 1 ≤ |Δ| ≤ (d-1)r`).
   - **`half_balanced_and_delta2_rational_z2_cycle_exists`**: explicit positive `ℤ_{(2)}` rational cycle
     `{221/175, 419/175, 179/175, 89/175}` (`v = [1, 3, 3, 1]`), simultaneously certifying that BOTH
     half-balanced `k_0 = 2` AND bounded-defect `Δ = 2` genuinely require `ℤ`-integrality!
-/

@[expose] public section

namespace LtePowerOfTwoMod24MCircuitAndHalfBalancedAllKZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT

/-! ## §0. Shared Exact Cycle Equation & `1`-Circuit Linear Law (Standalone on `HEAD == 92723d5`) -/

section SharedWave2Helpers

private lemma three_pow_mod_four (n : ℕ) : 3 ^ n % 4 = if n % 2 = 0 then 1 else 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma three_pow_mod_eight (n : ℕ) : 3 ^ n % 8 = if n % 2 = 0 then 1 else 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma two_pow_mod_three (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma two_pow_mod_five (n : ℕ) :
    2 ^ n % 5 = if n % 4 = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma three_pow_mod_five (n : ℕ) :
    3 ^ n % 5 = if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma sSumAny_eq_fin_sum_w2 {a K : ℕ} {b : ℤ} (c : SyrOddCycleAny a b K) :
    sSumAny c K = ∑ i : Fin K, c.v i := by
  unfold sSumAny vSeqAny
  symm
  have h1 : (∑ i : Fin K, c.v i) = ∑ i : Fin K, c.v ⟨i.1 % K, Nat.mod_lt i.1 c.hk⟩ :=
    Finset.sum_congr rfl (fun i _ => by congr 1; ext; exact (Nat.mod_eq_of_lt i.2).symm)
  rw [h1, Fin.sum_univ_eq_sum_range (fun r => c.v ⟨r % K, Nat.mod_lt r c.hk⟩) K]

private lemma sSumAny_add_step_w2 {a K : ℕ} {b : ℤ} (c : SyrOddCycleAny a b K)
    {j : ℕ} (hj : j < K) : sSumAny c (j + 1) = sSumAny c j + c.v ⟨j, hj⟩ := by
  unfold sSumAny vSeqAny
  rw [Finset.sum_range_succ]
  congr 2; ext; exact Nat.mod_eq_of_lt hj

private lemma syr3_exact_iter_w2 {K : ℕ} (c : SyrOddCycleAny 3 1 K) :
    ∀ n (_hn : n ≤ K),
      2 ^ sSumAny c n * c.x ⟨n % K, Nat.mod_lt n c.hk⟩ =
        3 ^ n * c.x ⟨0, c.hk⟩ + ∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ sSumAny c j := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [sSumAny]
  | succ n ih =>
    intro hn
    have hprev := ih (by omega)
    have hn_lt : n < K := by omega
    have hstep : 3 * c.x ⟨n, hn_lt⟩ + 1 = 2 ^ c.v ⟨n, hn_lt⟩ * c.x (nextIdx c.hk ⟨n, hn_lt⟩) := by
      exact_mod_cast c.hstep ⟨n, hn_lt⟩
    have hmod_n : (⟨n % K, Nat.mod_lt n c.hk⟩ : Fin K) = ⟨n, hn_lt⟩ := by
      ext; exact Nat.mod_eq_of_lt hn_lt
    have hnxt_eq : nextIdx c.hk ⟨n, hn_lt⟩ = ⟨(n + 1) % K, Nat.mod_lt (n + 1) c.hk⟩ := by
      ext; rfl
    rw [hmod_n] at hprev
    rw [hnxt_eq] at hstep
    rw [sSumAny_add_step_w2 c hn_lt, pow_add, mul_assoc, ← hstep, mul_add, mul_one,
      show 2 ^ sSumAny c n * (3 * c.x ⟨n, hn_lt⟩) = 3 * (2 ^ sSumAny c n * c.x ⟨n, hn_lt⟩) by ring,
      hprev, mul_add, ← mul_assoc, ← pow_succ']
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsum_shift :
        3 * ∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ sSumAny c j =
          ∑ j ∈ Finset.range n, 3 ^ (n - j) * 2 ^ sSumAny c j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj_lt : j < n := Finset.mem_range.mp hj
      have heq : n - j = (n - 1 - j) + 1 := by omega
      rw [heq, pow_succ']; ring
    rw [hsum_shift]; ring

private lemma syr3_exact_cycle_eq_w2 {K : ℕ} (c : SyrOddCycleAny 3 1 K) :
    (2 ^ sSumAny c K - 3 ^ K) * c.x ⟨0, c.hk⟩ =
      ∑ j ∈ Finset.range K, 3 ^ (K - 1 - j) * 2 ^ sSumAny c j ∧ 3 ^ K < 2 ^ sSumAny c K := by
  have hfull := syr3_exact_iter_w2 c K (le_refl K)
  have hmod0 : (⟨K % K, Nat.mod_lt K c.hk⟩ : Fin K) = ⟨0, c.hk⟩ := by ext; exact Nat.mod_self K
  rw [hmod0] at hfull
  have hsum_pos : 0 < ∑ j ∈ Finset.range K, 3 ^ (K - 1 - j) * 2 ^ sSumAny c j := by
    have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr c.hk
    have hterm : 0 < 3 ^ (K - 1 - 0) * 2 ^ sSumAny c 0 :=
      Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun j => 3 ^ (K - 1 - j) * 2 ^ sSumAny c j) (fun _ _ => Nat.zero_le _) h0)
  have hx0_pos : 0 < c.x ⟨0, c.hk⟩ := c.hx_pos ⟨0, c.hk⟩
  have hlt : 3 ^ K < 2 ^ sSumAny c K := by
    by_contra hle
    have h1 : 2 ^ sSumAny c K ≤ 3 ^ K := by omega
    have h2 : 2 ^ sSumAny c K * c.x ⟨0, c.hk⟩ ≤ 3 ^ K * c.x ⟨0, c.hk⟩ :=
      Nat.mul_le_mul_right _ h1
    omega
  refine ⟨?_, hlt⟩
  zify [le_of_lt hlt]
  have hfull_z : ((2 ^ sSumAny c K : ℕ) : ℤ) * c.x ⟨0, c.hk⟩ =
      ((3 ^ K : ℕ) : ℤ) * c.x ⟨0, c.hk⟩ +
        ((∑ j ∈ Finset.range K, 3 ^ (K - 1 - j) * 2 ^ sSumAny c j : ℕ) : ℤ) := by
    exact_mod_cast hfull
  linarith

private lemma syr3_two_pow_sub_three_pow_eq_one_iff_w2 {K S : ℕ} (hK : 1 ≤ K) :
    2 ^ S = 3 ^ K + 1 ↔ K = 1 ∧ S = 2 := by
  constructor
  · intro h
    have hS2 : 2 ≤ S := by
      by_contra hlt
      have hS1 : S ≤ 1 := by omega
      have h2le : 2 ^ S ≤ 2 := by
        calc 2 ^ S ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hS1
          _ = 2 := by decide
      have h3ge : 3 ≤ 3 ^ K := by
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK
      omega
    have h4dvd : 4 ∣ 2 ^ S := by
      have h4 : (2 : ℕ) ^ 2 = 4 := by decide
      rw [← h4]; exact Nat.pow_dvd_pow 2 hS2
    have h3mod4 : 3 ^ K % 4 = 3 := by omega
    have hKodd : K % 2 = 1 := by
      have hm := three_pow_mod_four K
      rw [h3mod4] at hm; split_ifs at hm <;> omega
    have h3mod8 : 3 ^ K % 8 = 3 := by rw [three_pow_mod_eight]; split_ifs <;> omega
    have hSlt3 : S < 3 := by
      by_contra hge
      have h8dvd : 8 ∣ 2 ^ S := by
        have h8 : (2 : ℕ) ^ 3 = 8 := by decide
        rw [← h8]; exact Nat.pow_dvd_pow 2 (by omega)
      omega
    have hS_eq : S = 2 := by omega
    subst hS_eq
    have hK_eq : K = 1 := by
      by_contra hne
      have h3ge9 : 9 ≤ 3 ^ K := by
        calc 9 = 3 ^ 2 := by decide
          _ ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨hK_eq, rfl⟩
  · rintro ⟨rfl, rfl⟩; decide

private lemma syr3_denom_mod_24_w2 {K S : ℕ} (hK : 2 ≤ K) (hS : 4 ≤ S) (hlt : 3 ^ K < 2 ^ S) :
    (2 ^ S - 3 ^ K) % 8 = (if K % 2 = 0 then 7 else 5) ∧
    (2 ^ S - 3 ^ K) % 3 = (if S % 2 = 0 then 1 else 2) ∧
    (2 ^ S - 3 ^ K) % 24 =
      (if S % 2 = 0 then (if K % 2 = 0 then 7 else 13)
       else (if K % 2 = 0 then 23 else 5)) := by
  have h8 : 2 ^ S % 8 = 0 := by
    have h8e : (2 : ℕ) ^ 3 = 8 := by decide
    exact Nat.mod_eq_zero_of_dvd (h8e ▸ Nat.pow_dvd_pow 2 (by omega : 3 ≤ S))
  have h3_8 : 3 ^ K % 8 = if K % 2 = 0 then 1 else 3 := three_pow_mod_eight K
  have h2_3 : 2 ^ S % 3 = if S % 2 = 0 then 1 else 2 := two_pow_mod_three S
  have h3_3 : 3 ^ K % 3 = 0 := by
    have h3e : (3 : ℕ) ^ 1 = 3 := by decide
    exact Nat.mod_eq_zero_of_dvd (h3e ▸ Nat.pow_dvd_pow 3 (by omega : 1 ≤ K))
  have hD8 : (2 ^ S - 3 ^ K) % 8 = if K % 2 = 0 then 7 else 5 := by
    have hsub : 2 ^ S = (2 ^ S - 3 ^ K) + 3 ^ K := (Nat.sub_add_cancel (le_of_lt hlt)).symm
    have hmod := congrArg (· % 8) hsub
    rw [h8, Nat.add_mod, h3_8] at hmod
    clear hsub h8 h3_8 h2_3 h3_3 hlt hK hS
    split_ifs at hmod ⊢ <;> omega
  have hD3 : (2 ^ S - 3 ^ K) % 3 = if S % 2 = 0 then 1 else 2 := by
    have hsub : 2 ^ S = (2 ^ S - 3 ^ K) + 3 ^ K := (Nat.sub_add_cancel (le_of_lt hlt)).symm
    have hmod := congrArg (· % 3) hsub
    rw [h2_3, Nat.add_mod, h3_3] at hmod
    clear hsub h8 h3_8 h2_3 h3_3 hD8 hlt hK hS
    split_ifs at hmod ⊢ <;> omega
  refine ⟨hD8, hD3, ?_⟩
  set D := 2 ^ S - 3 ^ K
  have hD8' : D % 8 = (D % 24) % 8 := by omega
  have hD3' : D % 3 = (D % 24) % 3 := by omega
  clear h8 h3_8 h2_3 h3_3 hlt hK hS
  split_ifs at hD8 hD3 ⊢ <;> omega

private lemma no_syr3_two_cycle_S4_w2 (c : SyrOddCycleAny 3 1 2) (hS : sSumAny c 2 = 4) : False := by
  have hs0 : 3 * c.x ⟨0, by decide⟩ + 1 = 2 ^ c.v ⟨0, by decide⟩ * c.x ⟨1, by decide⟩ := by
    have hnxt0 : nextIdx c.hk ⟨0, by decide⟩ = ⟨1, by decide⟩ := by ext; rfl
    have hz := c.hstep ⟨0, by decide⟩; rw [hnxt0] at hz; exact_mod_cast hz
  have hs1 : 3 * c.x ⟨1, by decide⟩ + 1 = 2 ^ c.v ⟨1, by decide⟩ * c.x ⟨0, by decide⟩ := by
    have hnxt1 : nextIdx c.hk ⟨1, by decide⟩ = ⟨0, by decide⟩ := by ext; rfl
    have hz := c.hstep ⟨1, by decide⟩; rw [hnxt1] at hz; exact_mod_cast hz
  have hv_sum : c.v ⟨0, by decide⟩ + c.v ⟨1, by decide⟩ = 4 := by
    rw [sSumAny_eq_fin_sum_w2] at hS; simpa [Fin.sum_univ_two] using hS
  have hv0_pos := c.hv_pos ⟨0, by decide⟩
  have hv1_pos := c.hv_pos ⟨1, by decide⟩
  have hlin : 7 * c.x ⟨0, by decide⟩ = 3 + 2 ^ c.v ⟨0, by decide⟩ := by
    have h1 : 3 * (3 * c.x ⟨0, by decide⟩ + 1) = 2 ^ c.v ⟨0, by decide⟩ * (3 * c.x ⟨1, by decide⟩) := by
      nlinarith [hs0]
    have h2 : 2 ^ c.v ⟨0, by decide⟩ * (3 * c.x ⟨1, by decide⟩) + 2 ^ c.v ⟨0, by decide⟩ = 16 * c.x ⟨0, by decide⟩ := by
      have : 2 ^ c.v ⟨0, by decide⟩ * 2 ^ c.v ⟨1, by decide⟩ = 16 := by
        rw [← pow_add, hv_sum]; decide
      nlinarith [hs1]
    linarith
  have hcases : c.v ⟨0, by decide⟩ = 1 ∨ c.v ⟨0, by decide⟩ = 2 ∨ c.v ⟨0, by decide⟩ = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · rw [h1] at hlin; omega
  · rw [h2] at hlin
    have hx0 : c.x ⟨0, by decide⟩ = 1 := by omega
    rw [hx0, h2] at hs0
    have hx1 : c.x ⟨1, by decide⟩ = 1 := by omega
    have := c.hx_inj (hx0.trans hx1.symm); simp at this
  · rw [h3] at hlin; omega

/-- Standalone `1`-circuit specification on `SyrOddCycleAny 3 1 K`: `K = a + 1 ≥ 2` odd steps with
`a` ascending `v = 1` steps followed by a single descending step `v = b ≥ 2`. -/
def OneCircuitSpec {K : ℕ} (c : SyrOddCycleAny 3 1 K) (a b : ℕ) : Prop :=
  K = a + 1 ∧ 1 ≤ a ∧ 2 ≤ b ∧
    (∀ i : Fin K, i.1 < a → c.v i = 1) ∧
    (∀ h : a < K, c.v ⟨a, h⟩ = b)

private lemma oneCircuitSpec_linear_eq {K a b : ℕ} {c : SyrOddCycleAny 3 1 K}
    (h1c : OneCircuitSpec c a b) :
    ∃ w : ℕ, 1 ≤ w ∧ w % 2 = 1 ∧
      c.x ⟨0, c.hk⟩ + 1 = 2 ^ K * w ∧
      3 ^ K < 2 ^ (K + (b - 1)) ∧
      (2 ^ (K + (b - 1)) - 3 ^ K) * w = 2 ^ (b - 1) - 1 ∧
      3 ^ K * w - 1 = 2 ^ (b - 1) * (2 ^ K * w - 1) := by
  rcases h1c with ⟨hKa, ha1, hb2, hv1, hvb⟩
  have hstep : ∀ i : Fin K, 3 * c.x i + 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by
    intro i; exact_mod_cast c.hstep i
  have hclim : ∀ j : ℕ, ∀ hj : j ≤ a,
      2 ^ j * (c.x ⟨j, by omega⟩ + 1) = 3 ^ j * (c.x ⟨0, c.hk⟩ + 1) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hs := hstep ⟨j, by omega⟩
      have hvj : c.v ⟨j, by omega⟩ = 1 := hv1 ⟨j, by omega⟩ (by dsimp; omega)
      have hnxt : nextIdx c.hk ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
        ext; dsimp [nextIdx]; exact Nat.mod_eq_of_lt (by omega)
      rw [hvj, hnxt, pow_one] at hs
      have hplus : 2 * (c.x ⟨j + 1, by omega⟩ + 1) = 3 * (c.x ⟨j, by omega⟩ + 1) := by omega
      calc 2 ^ (j + 1) * (c.x ⟨j + 1, by omega⟩ + 1)
          = 2 ^ j * (2 * (c.x ⟨j + 1, by omega⟩ + 1)) := by rw [pow_succ]; ring
        _ = 2 ^ j * (3 * (c.x ⟨j, by omega⟩ + 1)) := by rw [hplus]
        _ = 3 * (2 ^ j * (c.x ⟨j, by omega⟩ + 1)) := by ring
        _ = 3 * (3 ^ j * (c.x ⟨0, c.hk⟩ + 1)) := by rw [hprev]
        _ = 3 ^ (j + 1) * (c.x ⟨0, c.hk⟩ + 1) := by rw [pow_succ']; ring
  have htop := hclim a (le_refl a)
  have hdrop := hstep ⟨a, by omega⟩
  have hnxt_a : nextIdx c.hk ⟨a, by omega⟩ = ⟨0, c.hk⟩ := by
    ext; dsimp [nextIdx]; rw [show a + 1 = K by omega, Nat.mod_self]
  rw [hvb (by omega), hnxt_a] at hdrop
  have h4dvd : 4 ∣ 2 ^ b := by
    have h4 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h4]; exact Nat.pow_dvd_pow 2 hb2
  have hxa_mod4 : c.x ⟨a, by omega⟩ % 4 = 1 := by
    have : 4 ∣ 3 * c.x ⟨a, by omega⟩ + 1 := by rw [hdrop]; exact dvd_mul_of_dvd_left h4dvd _
    omega
  have h2dvd_top : 2 ^ K ∣ 3 ^ a * (c.x ⟨0, c.hk⟩ + 1) := by
    rw [← htop, show 2 ^ K = 2 ^ a * 2 by rw [hKa, pow_succ]]
    obtain ⟨t, ht⟩ : ∃ t, c.x ⟨a, by omega⟩ + 1 = 2 * t := ⟨(c.x ⟨a, by omega⟩ + 1) / 2, by omega⟩
    rw [ht, ← mul_assoc]; exact dvd_mul_right _ _
  have hcop : Nat.Coprime (2 ^ K) (3 ^ a) := (by decide : Nat.Coprime 2 3).pow K a
  obtain ⟨w, hw_eq⟩ := hcop.dvd_of_dvd_mul_left h2dvd_top
  have hw_pos : 1 ≤ w := by
    by_contra hw0; have : w = 0 := by omega
    rw [this, mul_zero] at hw_eq; omega
  have hxa_eq : c.x ⟨a, by omega⟩ + 1 = 2 * 3 ^ a * w := by
    have h1 : 2 ^ a * (c.x ⟨a, by omega⟩ + 1) = 2 ^ a * (2 * 3 ^ a * w) := by
      calc 2 ^ a * (c.x ⟨a, by omega⟩ + 1) = 3 ^ a * (2 ^ K * w) := by rw [htop, hw_eq]
        _ = 2 ^ a * (2 * 3 ^ a * w) := by rw [hKa, pow_succ]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) a) h1
  have hw_odd : w % 2 = 1 := by
    have h3a_odd : 3 ^ a % 2 = 1 := by
      have : 3 ^ a % 2 = (3 % 2) ^ a % 2 := Nat.pow_mod 3 a 2
      simpa using this
    have hmod4 : (2 * 3 ^ a * w) % 4 = 2 := by rw [← hxa_eq]; omega
    have : (2 * (3 ^ a * w)) % 4 = 2 := by rwa [mul_assoc] at hmod4
    have hprod_odd : (3 ^ a * w) % 2 = 1 := by omega
    rw [Nat.mul_mod, h3a_odd, one_mul, Nat.mod_mod] at hprod_odd
    exact hprod_odd
  have h1 : 1 ≤ 3 ^ K * w := Nat.mul_pos (pow_pos (by decide : 0 < 3) _) hw_pos
  have h2 : 1 ≤ 2 ^ K * w := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) hw_pos
  have h3 : 1 ≤ 2 * 3 ^ a * w := by omega
  have h2b_split : 2 ^ b = 2 * 2 ^ (b - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ']
  have hmain2 : 2 * (3 ^ K * w - 1) = 2 * (2 ^ (b - 1) * (2 ^ K * w - 1)) := by
    have hlhs : 3 * c.x ⟨a, by omega⟩ + 1 = 2 * (3 ^ K * w - 1) := by
      have hxae : c.x ⟨a, by omega⟩ = 2 * 3 ^ a * w - 1 := by omega
      have h3K : 3 ^ K = 3 * 3 ^ a := by rw [hKa, pow_succ']
      rw [hxae]; zify [h1, h3]
      have h3Kz : (3 : ℤ) ^ K = 3 * (3 : ℤ) ^ a := by exact_mod_cast h3K
      rw [h3Kz]; ring
    have hrhs : 2 ^ b * c.x ⟨0, c.hk⟩ = 2 * (2 ^ (b - 1) * (2 ^ K * w - 1)) := by
      have hx0e : c.x ⟨0, c.hk⟩ = 2 ^ K * w - 1 := by omega
      rw [hx0e, h2b_split]; ring
    rw [← hlhs, ← hrhs]; exact hdrop
  have hmain : 3 ^ K * w - 1 = 2 ^ (b - 1) * (2 ^ K * w - 1) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmain2
  have h2Kb : 2 ^ (b - 1) * 2 ^ K = 2 ^ (K + (b - 1)) := by rw [← pow_add, add_comm]
  have h3K_lt : 3 ^ K < 2 ^ (K + (b - 1)) := by
    have hle_ab : 2 ^ (b - 1) ≤ 2 ^ (K + (b - 1)) * w := by
      calc 2 ^ (b - 1) = 2 ^ (b - 1) * 1 := (mul_one _).symm
        _ ≤ 2 ^ (b - 1) * (2 ^ K * w) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ (K + (b - 1)) * w := by rw [← mul_assoc, h2Kb]
    have hsub_eq : 2 ^ (b - 1) * (2 ^ K * w - 1) = 2 ^ (K + (b - 1)) * w - 2 ^ (b - 1) := by
      have h2Kb_z : (2 : ℤ) ^ (b - 1) * (2 : ℤ) ^ K = (2 : ℤ) ^ (K + (b - 1)) := by exact_mod_cast h2Kb
      zify [h2, hle_ab]; rw [← h2Kb_z]; ring
    have hb_ge2 : 2 ≤ 2 ^ (b - 1) := by
      have h21 : (2 : ℕ) ^ 1 = 2 := by decide
      rw [← h21]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hmul_lt : 3 ^ K * w < 2 ^ (K + (b - 1)) * w := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hDw : (2 ^ (K + (b - 1)) - 3 ^ K) * w = 2 ^ (b - 1) - 1 := by
    have hb_pos : 1 ≤ 2 ^ (b - 1) := pow_pos (by decide : 0 < 2) _
    zify [le_of_lt h3K_lt, hb_pos]
    zify [h1, h2] at hmain
    have h2Kb_z : (2 : ℤ) ^ (b - 1) * (2 : ℤ) ^ K = (2 : ℤ) ^ (K + (b - 1)) := by exact_mod_cast h2Kb
    nlinarith [hmain, h2Kb_z]
  exact ⟨w, hw_pos, hw_odd, hw_eq, h3K_lt, hDw, hmain⟩

end SharedWave2Helpers

/-! ## §1. Pure-`ℕ` `p = 2, 3` LTE Toolkit, ALL-`(a, K)` `1`-Circuit Classification (`[IR2A]`), & Universal `w % 8 ∈ {1, 3}` / `5^{2c+1}` Obstruction (`[IS2B]`+) -/

section LteOneCircuitClassification

/-- **Pure-`ℕ` Lifting-the-Exponent (`p = 2`) Upper Bound**:
For EVERY `n ≥ 1` and `d ≥ 0`, if `2 ^ d ∣ 3 ^ n - 1`, then **`2 ^ d ≤ 4 * n`**!
(Completely elementary strong induction — ZERO `padicValNat`, ZERO Baker!) -/
theorem two_pow_dvd_three_pow_sub_one_le {n d : ℕ} (hn : 1 ≤ n) (hdvd : 2 ^ d ∣ 3 ^ n - 1) :
    2 ^ d ≤ 4 * n := by
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    by_cases hodd : n % 2 = 1
    · have h3m4 : 3 ^ n % 4 = 3 := by rw [three_pow_mod_four]; split_ifs <;> omega
      have h3ge : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
      have hnot4 : ¬ (4 ∣ 3 ^ n - 1) := by omega
      have hd1 : d ≤ 1 := by
        by_contra hgt
        have h4d : 4 ∣ 2 ^ d := by
          have h4 : (2 : ℕ) ^ 2 = 4 := by decide
          rw [← h4]; exact Nat.pow_dvd_pow 2 (by omega)
        exact hnot4 (dvd_trans h4d hdvd)
      have h2le : 2 ^ d ≤ 2 := by
        calc 2 ^ d ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hd1
          _ = 2 := by decide
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have h3m_ge1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
      have hfac : 3 ^ (2 * m) - 1 = (3 ^ m - 1) * (3 ^ m + 1) := by
        have hsq : 3 ^ (2 * m) = (3 ^ m) ^ 2 := by rw [mul_comm, pow_mul]
        have h1 : 1 ≤ (3 ^ m) ^ 2 := Nat.one_le_pow _ _ (by positivity)
        rw [hsq]; zify [h1, h3m_ge1]; ring
      by_cases hmodd : m % 2 = 1
      · have h3m8 : 3 ^ m % 8 = 3 := by rw [three_pow_mod_eight]; split_ifs <;> omega
        obtain ⟨q, hq⟩ : ∃ q, 3 ^ m = 8 * q + 3 := ⟨3 ^ m / 8, by omega⟩
        have hprod : 3 ^ (2 * m) - 1 = 8 * ((4 * q + 1) * (2 * q + 1)) := by
          rw [hfac, hq, show 8 * q + 3 - 1 = 8 * q + 2 by omega]; ring
        have hodd_fac : ((4 * q + 1) * (2 * q + 1)) % 2 = 1 := by
          have h1 : (4 * q + 1) % 2 = 1 := by omega
          have h2 : (2 * q + 1) % 2 = 1 := by omega
          rw [Nat.mul_mod, h1, h2]
        have hnot16 : ¬ (16 ∣ 3 ^ (2 * m) - 1) := by
          rw [hprod]; intro ⟨t, ht⟩; omega
        have hd3 : d ≤ 3 := by
          by_contra hgt
          have h16d : 16 ∣ 2 ^ d := by
            have h16 : (2 : ℕ) ^ 4 = 16 := by decide
            rw [← h16]; exact Nat.pow_dvd_pow 2 (by omega)
          exact hnot16 (dvd_trans h16d hdvd)
        have h2le : 2 ^ d ≤ 8 := by
          calc 2 ^ d ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hd3
            _ = 8 := by decide
        omega
      · cases d with
        | zero => simp; omega
        | succ d' =>
          have h3m4 : 3 ^ m % 4 = 1 := by rw [three_pow_mod_four]; split_ifs <;> omega
          obtain ⟨q, hq⟩ : ∃ q, 3 ^ m = 4 * q + 1 := ⟨3 ^ m / 4, by omega⟩
          have hadd : 3 ^ m + 1 = 2 * (2 * q + 1) := by omega
          rw [hfac, hadd] at hdvd
          have hdvd' : 2 ^ d' ∣ (3 ^ m - 1) * (2 * q + 1) := by
            rcases hdvd with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            have h2s : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [pow_succ']
            rw [h2s] at hk
            have : 2 * ((3 ^ m - 1) * (2 * q + 1)) = 2 * (2 ^ d' * k) := by linarith
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) this
          have hcop : Nat.Coprime (2 ^ d') (2 * q + 1) := by
            have h2q : Nat.Coprime 2 (2 * q + 1) := by
              rw [Nat.coprime_two_left]; exact ⟨q, by omega⟩
            exact h2q.pow_left d'
          have hdvd_m : 2 ^ d' ∣ 3 ^ m - 1 := hcop.dvd_of_dvd_mul_right hdvd'
          have hle_m := ih m (by omega) hm1 hdvd_m
          rw [pow_succ']; omega

private lemma two_pow_two_mul_three_pow_form (k : ℕ) :
    ∃ u : ℕ, u % 3 ≠ 0 ∧ 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * u := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    rcases ih with ⟨u, hu, heq⟩
    refine ⟨u + 3 ^ (k + 1) * u ^ 2 + 3 ^ (2 * k + 1) * u ^ 3, ?_, ?_⟩
    · have h3_1 : 3 ∣ 3 ^ (k + 1) := by
        have h3 : (3 : ℕ) ^ 1 = 3 := by decide
        rw [← h3]; exact Nat.pow_dvd_pow 3 (by omega)
      have h3_2 : 3 ∣ 3 ^ (2 * k + 1) := by
        have h3 : (3 : ℕ) ^ 1 = 3 := by decide
        rw [← h3]; exact Nat.pow_dvd_pow 3 (by omega)
      rcases h3_1 with ⟨a1, ha1⟩
      rcases h3_2 with ⟨a2, ha2⟩
      rw [ha1, ha2, show u + 3 * a1 * u ^ 2 + 3 * a2 * u ^ 3 = u + 3 * (a1 * u ^ 2 + a2 * u ^ 3) by ring,
        Nat.add_mul_mod_self_left]
      exact hu
    · have hpow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
        rw [← pow_mul, pow_succ]; ring_nf
      rw [hpow, heq]
      have h1 : 3 ^ (k + 2) * 3 ^ (k + 1) = 3 * (3 ^ (k + 1)) ^ 2 := by
        rw [pow_succ', sq]; ring
      have h2 : 3 ^ (k + 2) * 3 ^ (2 * k + 1) = (3 ^ (k + 1)) ^ 3 := by
        rw [← pow_add, show k + 2 + (2 * k + 1) = (k + 1) * 3 by omega, pow_mul]
      calc (1 + 3 ^ (k + 1) * u) ^ 3
          = 1 + 3 * (3 ^ (k + 1) * u) + 3 * (3 ^ (k + 1)) ^ 2 * u ^ 2 + (3 ^ (k + 1)) ^ 3 * u ^ 3 := by ring
        _ = 1 + 3 ^ (k + 2) * u + 3 ^ (k + 2) * 3 ^ (k + 1) * u ^ 2 + 3 ^ (k + 2) * 3 ^ (2 * k + 1) * u ^ 3 := by
            rw [← h1, ← h2, pow_succ']; ring
        _ = 1 + 3 ^ (k + 2) * (u + 3 ^ (k + 1) * u ^ 2 + 3 ^ (2 * k + 1) * u ^ 3) := by ring

private lemma one_add_three_pow_mul_pow_mod (a u q : ℕ) (ha : 1 ≤ a) :
    (1 + 3 ^ a * u) ^ q % 3 ^ (a + 1) = (1 + q * 3 ^ a * u) % 3 ^ (a + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul_mod : ((1 + 3 ^ a * u) ^ q * (1 + 3 ^ a * u)) % 3 ^ (a + 1) =
        ((1 + q * 3 ^ a * u) * (1 + 3 ^ a * u)) % 3 ^ (a + 1) := by
      rw [Nat.mul_mod, ih, ← Nat.mul_mod]
    rw [pow_succ, hmul_mod]
    have hsq_dvd : 3 ^ (a + 1) ∣ 3 ^ a * 3 ^ a := by
      rw [← pow_add]; exact Nat.pow_dvd_pow 3 (by omega)
    rcases hsq_dvd with ⟨t, ht⟩
    have hexp : (1 + q * 3 ^ a * u) * (1 + 3 ^ a * u) =
        (1 + (q + 1) * 3 ^ a * u) + 3 ^ (a + 1) * (t * q * u ^ 2) := by
      calc (1 + q * 3 ^ a * u) * (1 + 3 ^ a * u)
          = 1 + (q + 1) * 3 ^ a * u + (3 ^ a * 3 ^ a) * (q * u ^ 2) := by ring
        _ = (1 + (q + 1) * 3 ^ a * u) + 3 ^ (a + 1) * (t * q * u ^ 2) := by rw [ht]; ring
    rw [hexp, Nat.add_mul_mod_self_left]

/-- **Pure-`ℕ` Lifting-the-Exponent (`p = 3`) Order Theorem (`2` is a primitive root mod `3^a`)**:
For EVERY `a ≥ 1` and `d ≥ 0`, if `3 ^ a ∣ 2 ^ d - 1`, then **`2 * 3 ^ (a - 1) ∣ d`**! -/
theorem three_pow_dvd_two_pow_sub_one_ord {a d : ℕ} (ha : 1 ≤ a) (hdvd : 3 ^ a ∣ 2 ^ d - 1) :
    2 * 3 ^ (a - 1) ∣ d := by
  induction a with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero =>
      simp only [Nat.add_sub_cancel, pow_zero, mul_one]
      have h3dvd : 3 ∣ 2 ^ d - 1 := by simpa using hdvd
      have h2ge1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      have hmod3 : 2 ^ d % 3 = 1 := by omega
      have h2m3 := two_pow_mod_three d
      rw [hmod3] at h2m3
      have heven : d % 2 = 0 := by split_ifs at h2m3 <;> omega
      exact Nat.dvd_of_mod_eq_zero heven
    | succ a' =>
      have ha1 : 1 ≤ a' + 1 := by omega
      have hdvd_prev : 3 ^ (a' + 1) ∣ 2 ^ d - 1 :=
        dvd_trans (Nat.pow_dvd_pow 3 (by omega : a' + 1 ≤ a' + 2)) hdvd
      obtain ⟨q, hq⟩ := ih ha1 hdvd_prev
      simp only [Nat.add_sub_cancel] at hq ⊢
      obtain ⟨u, hu_mod, hform⟩ := two_pow_two_mul_three_pow_form a'
      have h2d_eq : 2 ^ d = (1 + 3 ^ (a' + 1) * u) ^ q := by
        rw [hq, pow_mul, hform]
      have hmod_pow := one_add_three_pow_mul_pow_mod (a' + 1) u q ha1
      have h2d_ge1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      have hmod1 : 2 ^ d % 3 ^ (a' + 2) = 1 := by
        rcases hdvd with ⟨k, hk⟩
        have hgt1 : 1 < 3 ^ (a' + 2) := by
          calc 1 < 3 ^ 2 := by decide
            _ ≤ 3 ^ (a' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2d' : 2 ^ d = 3 ^ (a' + 2) * k + 1 := by
          rw [← hk, Nat.sub_add_cancel h2d_ge1]
        rw [h2d', Nat.mul_add_mod, Nat.mod_eq_of_lt hgt1]
      rw [h2d_eq, hmod_pow] at hmod1
      have h3dvd_qu : 3 ^ (a' + 2) ∣ q * 3 ^ (a' + 1) * u := by
        have h1 : 1 < 3 ^ (a' + 2) := by
          calc 1 < 3 ^ 2 := by decide
            _ ≤ 3 ^ (a' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have hmeq : 1 + q * 3 ^ (a' + 1) * u ≡ 1 + 0 [MOD 3 ^ (a' + 2)] := by
          rw [Nat.ModEq, hmod1, add_zero, Nat.mod_eq_of_lt h1]
        have h0 : q * 3 ^ (a' + 1) * u ≡ 0 [MOD 3 ^ (a' + 2)] := Nat.ModEq.add_left_cancel' 1 hmeq
        exact Nat.dvd_of_mod_eq_zero h0
      have h3_qu : 3 ∣ q * u := by
        rcases h3dvd_qu with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have h3p : 3 ^ (a' + 2) = 3 ^ (a' + 1) * 3 := pow_succ 3 (a' + 1)
        rw [h3p] at ht
        have : 3 ^ (a' + 1) * (q * u) = 3 ^ (a' + 1) * (3 * t) := by linarith
        exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) _) this
      have h3_q : 3 ∣ q := by
        have hqmod : (q * u) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_qu
        rw [Nat.mul_mod] at hqmod
        have hq0 : q % 3 = 0 := by
          rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 by omega) with hq' | hq' | hq' <;>
          rcases (show u % 3 = 1 ∨ u % 3 = 2 by omega) with hu' | hu' <;> simp_all
        exact Nat.dvd_of_mod_eq_zero hq0
      rcases h3_q with ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      rw [hq, pow_succ]; ring

private lemma twelve_mul_le_two_pow {d : ℕ} (hd : 7 ≤ d) : 12 * d ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h7 : d < 7
    · have : d = 6 := by omega
      subst this; decide
    · have hih := ih (by omega)
      rw [pow_succ]; omega

private lemma self_le_two_mul_three_pow {a : ℕ} (ha : 1 ≤ a) : a ≤ 2 * 3 ^ (a - 1) := by
  induction a with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero => decide
    | succ a' =>
      have hih := ih (by omega)
      simp only [Nat.add_sub_cancel] at hih ⊢
      rw [pow_succ]; omega

private lemma lte_ir2a_finite_check :
    ∀ a : Fin 3, ∀ d : Fin 7, ∀ K : Fin 12,
      1 ≤ d.1 → 1 ≤ K.1 →
      3 ^ (K.1 + a.1) - 1 = 2 ^ d.1 * (3 ^ a.1 * 2 ^ K.1 - 1) →
      a.1 = 0 ∧ K.1 = 1 ∧ d.1 = 1 := by
  decide

/-- **THEOREM 1 (Complete Baker-Free ALL-`(a, K)` `1`-Circuit Classification for `3x + 1`, `[IR2A]`)**:
For **EVERY** `a ≥ 0`, `K ≥ 1`, `S ≥ 1`, the `3x + 1` `1`-circuit Diophantine equation with
`w = 3 ^ a` (`x_0 = 3 ^ a * 2 ^ K - 1`):
`3 ^ a * (2 ^ S - 3 ^ K) = 2 ^ (S - K) - 1 ∧ K < S ∧ 3 ^ K < 2 ^ S`
holds **IF AND ONLY IF `(a, K, S) = (0, 1, 2)`** (the trivial cycle `{1}`)!
Consequently, NO nontrivial `3x + 1` `1`-circuit of ANY length `K ≥ 2` has `x_0 + 1 = 3 ^ a * 2 ^ K`! -/
theorem one_circuit_three_pow_classification_three_x_plus_one {a K S : ℕ} (hK : 1 ≤ K) :
    (3 ^ a * (2 ^ S - 3 ^ K) = 2 ^ (S - K) - 1 ∧ K < S ∧ 3 ^ K < 2 ^ S) ↔
      (a = 0 ∧ K = 1 ∧ S = 2) := by
  constructor
  · rintro ⟨heq, hKS, h3lt⟩
    set d := S - K
    have hd1 : 1 ≤ d := by omega
    have hS_eq : S = K + d := by omega
    have h2Kd : 2 ^ S = 2 ^ d * 2 ^ K := by rw [hS_eq, pow_add, mul_comm]
    have h1 : 1 ≤ 3 ^ (K + a) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 3 ^ a * 2 ^ K := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
    have h3 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have hmain : 3 ^ (K + a) - 1 = 2 ^ d * (3 ^ a * 2 ^ K - 1) := by
      have hz_eq : (3 : ℤ) ^ a * ((2 : ℤ) ^ S - (3 : ℤ) ^ K) = (2 : ℤ) ^ d - 1 := by
        zify [le_of_lt h3lt, h3] at heq; exact heq
      have h2Kd_z : (2 : ℤ) ^ S = (2 : ℤ) ^ d * (2 : ℤ) ^ K := by rw [hS_eq, pow_add, mul_comm]
      have h3Ka_z : (3 : ℤ) ^ (K + a) = (3 : ℤ) ^ a * (3 : ℤ) ^ K := by rw [add_comm, pow_add]
      zify [h1, h2]
      rw [h3Ka_z]; rw [h2Kd_z] at hz_eq; linarith
    have hdvd2 : 2 ^ d ∣ 3 ^ (K + a) - 1 := ⟨3 ^ a * 2 ^ K - 1, hmain⟩
    have hlte2 : 2 ^ d ≤ 4 * (K + a) := two_pow_dvd_three_pow_sub_one_le (by omega) hdvd2
    have hK_lt_2d : K < 2 * d := by
      have h9lt : 9 ^ K < 4 ^ K * 4 ^ d := by
        calc 9 ^ K = (3 ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          _ < (2 ^ S) ^ 2 := Nat.pow_lt_pow_left h3lt (by decide)
          _ = 4 ^ S := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          _ = 4 ^ K * 4 ^ d := by rw [hS_eq, pow_add]
      have h8le : 4 ^ K * 2 ^ K < 9 ^ K := by
        calc 4 ^ K * 2 ^ K = (4 * 2) ^ K := (mul_pow 4 2 K).symm
          _ = 8 ^ K := by norm_num
          _ < 9 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
      have h2lt : 2 ^ K < 2 ^ (2 * d) := by
        have h4d : 4 ^ d = 2 ^ (2 * d) := by rw [pow_mul]; norm_num
        rw [← h4d]
        exact Nat.lt_of_mul_lt_mul_left (lt_trans h8le h9lt)
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2lt
    have ha_le_d : a ≤ d := by
      by_cases ha0 : a = 0
      · omega
      · have hdvd3 : 3 ^ a ∣ 2 ^ d - 1 := ⟨2 ^ S - 3 ^ K, heq.symm⟩
        have hord := three_pow_dvd_two_pow_sub_one_ord (by omega) hdvd3
        have hle := Nat.le_of_dvd hd1 hord
        exact le_trans (self_le_two_mul_three_pow (by omega)) hle
    have hd_le6 : d ≤ 6 := by
      by_contra hgt
      have h12 := twelve_mul_le_two_pow (by omega : 7 ≤ d)
      omega
    have ha_le2 : a ≤ 2 := by
      by_cases ha0 : a = 0
      · omega
      · have hdvd3 : 3 ^ a ∣ 2 ^ d - 1 := ⟨2 ^ S - 3 ^ K, heq.symm⟩
        have hord := three_pow_dvd_two_pow_sub_one_ord (by omega) hdvd3
        have hle := Nat.le_of_dvd hd1 hord
        by_contra ha3
        have hge : 18 ≤ 2 * 3 ^ (a - 1) := by
          have : 9 ≤ 3 ^ (a - 1) := by
            calc 9 = 3 ^ 2 := by decide
              _ ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        omega
    have hfin := lte_ir2a_finite_check ⟨a, by omega⟩ ⟨d, by omega⟩ ⟨K, by omega⟩ hd1 hK hmain
    dsimp at hfin
    omega
  · rintro ⟨rfl, rfl, rfl⟩; decide

/-- **Corollary**: NO nontrivial `3x + 1` `1`-circuit of ANY length `K ≥ 2` has `x_0 + 1 = 3^a * 2^K`! -/
theorem no_one_circuit_three_pow_all_K {K a b c₀ : ℕ} {c : SyrOddCycleAny 3 1 K}
    (h1c : OneCircuitSpec c a b) (hx : c.x ⟨0, c.hk⟩ + 1 = 3 ^ c₀ * 2 ^ K) : False := by
  obtain ⟨w, _, _, hw_eq, h3lt, hDw, _⟩ := oneCircuitSpec_linear_eq h1c
  have hw_3 : w = 3 ^ c₀ := by
    have h1 : 2 ^ K * w = 2 ^ K * 3 ^ c₀ := by rw [← hw_eq, hx, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) K) h1
  subst hw_3
  have hK2 : 2 ≤ K := by rcases h1c with ⟨hKa, ha1, _⟩; omega
  have hb2 : 2 ≤ b := h1c.2.2.1
  have hS_sub : (K + (b - 1)) - K = b - 1 := Nat.add_sub_cancel_left K (b - 1)
  have hiff := (one_circuit_three_pow_classification_three_x_plus_one (by omega : 1 ≤ K)).mp
    ⟨by rw [mul_comm, hS_sub]; exact hDw, by omega, h3lt⟩
  omega

/-- **THEOREM 2 (`3x - 1` EXACT FALSIFICATION CONTRAST FOR `[IR2A]`)**:
On `3x - 1`, the identical `1`-circuit equation with `w = 3 ^ a` (`x_0 = 3 ^ a * 2 ^ K + 1`):
`3 ^ (K + a) + 1 = 2 ^ d * (3 ^ a * 2 ^ K + 1)` (`a ≥ 0, K ≥ 1, d ≥ 1`)
has the **UNIQUE** solution `(a, K, d) = (0, 2, 1)` — uniquely predicting the `3x - 1` cycle `{5, 7}`
(explicitly constructed as a `SyrOddCycleAny 3 (-1) 2`)! -/
theorem one_circuit_three_pow_classification_three_x_minus_one {a K d : ℕ}
    (hK : 1 ≤ K) (hd : 1 ≤ d) :
    3 ^ (K + a) + 1 = 2 ^ d * (3 ^ a * 2 ^ K + 1) ↔ (a = 0 ∧ K = 2 ∧ d = 1) := by
  constructor
  · intro heq
    have hnot8 : ¬ (8 ∣ 3 ^ (K + a) + 1) := by
      have hm := three_pow_mod_eight (K + a)
      split_ifs at hm <;> omega
    have hd_le2 : d ≤ 2 := by
      by_contra hgt
      have h8d : 8 ∣ 2 ^ d := by
        have h8 : (2 : ℕ) ^ 3 = 8 := by decide
        rw [← h8]; exact Nat.pow_dvd_pow 2 (by omega)
      exact hnot8 (dvd_trans h8d ⟨3 ^ a * 2 ^ K + 1, heq⟩)
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl
    · have h3a_split : 3 ^ (K + a) = 3 ^ a * 3 ^ K := by rw [add_comm, pow_add]
      have hmul : 3 ^ a * (3 ^ K - 2 ^ (K + 1)) = 1 := by
        have hlt : 2 ^ (K + 1) < 3 ^ K := by
          have : 3 ^ a * 2 ^ (K + 1) < 3 ^ a * 3 ^ K := by
            rw [← h3a_split, pow_succ']; linarith [heq]
          exact Nat.lt_of_mul_lt_mul_left this
        zify [le_of_lt hlt]
        have hz : (3 : ℤ) ^ a * (3 : ℤ) ^ K + 1 =
            2 * ((3 : ℤ) ^ a * (2 : ℤ) ^ K + 1) := by
          have hnat : 3 ^ a * 3 ^ K + 1 = 2 * (3 ^ a * 2 ^ K + 1) := by rw [← h3a_split]; exact heq
          exact_mod_cast hnat
        have h2s : (2 : ℤ) ^ (K + 1) = 2 * (2 : ℤ) ^ K := by rw [pow_succ']
        rw [h2s]; linarith
      have h3a_eq1 : 3 ^ a = 1 := Nat.eq_one_of_mul_eq_one_right hmul
      have ha0 : a = 0 := by
        by_contra hne
        have : 3 ≤ 3 ^ a := by
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      subst ha0
      simp only [pow_zero, one_mul] at hmul
      have hdvd2 : 2 ^ (K + 1) ∣ 3 ^ K - 1 := by
        refine ⟨1, ?_⟩
        have h3ge : 1 ≤ 3 ^ K := Nat.one_le_pow _ _ (by decide)
        omega
      have hlte := two_pow_dvd_three_pow_sub_one_le hK hdvd2
      have hK_le4 : K ≤ 4 := by
        by_contra hgt
        have h5 : ∀ m ≥ 5, 4 * m < 2 ^ (m + 1) := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases hm5 : m < 5
            · have : m = 4 := by omega
              subst this; decide
            · have := ih (by omega); rw [pow_succ]; omega
        have := h5 K (by omega); omega
      clear heq hnot8 hdvd2 hlte h3a_split
      interval_cases K <;> simp_all
    · have h3a_split : 3 ^ (K + a) = 3 ^ a * 3 ^ K := by rw [add_comm, pow_add]
      have hmul : 3 ^ a * (3 ^ K - 2 ^ (K + 2)) = 3 := by
        have hlt : 2 ^ (K + 2) < 3 ^ K := by
          have h22 : 2 ^ (K + 2) = 4 * 2 ^ K := by rw [pow_add]; ring
          have : 3 ^ a * (4 * 2 ^ K) < 3 ^ a * 3 ^ K := by
            rw [← h3a_split]; linarith [heq]
          rw [h22]; exact Nat.lt_of_mul_lt_mul_left this
        zify [le_of_lt hlt]
        have hz : (3 : ℤ) ^ a * (3 : ℤ) ^ K + 1 =
            4 * ((3 : ℤ) ^ a * (2 : ℤ) ^ K + 1) := by
          have hnat : 3 ^ a * 3 ^ K + 1 = 4 * (3 ^ a * 2 ^ K + 1) := by rw [← h3a_split]; exact heq
          exact_mod_cast hnat
        have h2s : (2 : ℤ) ^ (K + 2) = 4 * (2 : ℤ) ^ K := by rw [pow_add]; ring
        rw [h2s]; linarith
      have ha_le1 : a ≤ 1 := by
        by_contra hgt
        have h9 : 9 ≤ 3 ^ a := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
        have hpos : 1 ≤ 3 ^ K - 2 ^ (K + 2) := by
          by_contra h0; have : 3 ^ K - 2 ^ (K + 2) = 0 := by omega
          rw [this, mul_zero] at hmul; omega
        have : 9 ≤ 3 ^ a * (3 ^ K - 2 ^ (K + 2)) :=
          le_trans (by omega) (Nat.mul_le_mul h9 hpos)
        omega
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · simp only [pow_zero, one_mul] at hmul
        have h3dvd_3K : 3 ∣ 3 ^ K := by
          have h3 : (3 : ℕ) ^ 1 = 3 := by decide
          rw [← h3]; exact Nat.pow_dvd_pow 3 hK
        have h3dvd_2 : 3 ∣ 2 ^ (K + 2) := by
          have h2lt : 2 ^ (K + 2) ≤ 3 ^ K := by omega
          have hsub : 2 ^ (K + 2) = 3 ^ K - 3 := by omega
          rw [hsub]; exact Nat.dvd_sub h3dvd_3K (dvd_refl 3)
        have hcop : Nat.Coprime 3 (2 ^ (K + 2)) := (by decide : Nat.Coprime 3 2).pow_right (K + 2)
        have := Nat.dvd_gcd (dvd_refl 3) h3dvd_2
        rw [hcop.gcd_eq_one] at this; omega
      · simp only [pow_one] at hmul
        have hsub1 : 3 ^ K - 2 ^ (K + 2) = 1 := by omega
        have hdvd2 : 2 ^ (K + 2) ∣ 3 ^ K - 1 := by
          refine ⟨1, ?_⟩
          have h3ge : 1 ≤ 3 ^ K := Nat.one_le_pow _ _ (by decide)
          omega
        have hlte := two_pow_dvd_three_pow_sub_one_le hK hdvd2
        have h2K : 4 * 2 ^ K ≤ 4 * K := by
          have : 2 ^ (K + 2) = 4 * 2 ^ K := by rw [pow_add]; ring
          omega
        have hlt_pow : K < 2 ^ K := Nat.lt_two_pow_self
        omega
  · rintro ⟨rfl, rfl, rfl⟩; decide

/-- Explicit `3x - 1` `1`-circuit witness `{5, 7}` realizing `(a, K, d) = (0, 2, 1)` (`x_0 = 5 = 3^0 * 2^2 + 1`). -/
theorem three_x_minus_one_five_seven_witness :
    ∃ c : SyrOddCycleAny 3 (-1) 2,
      c.x ⟨0, c.hk⟩ = 5 ∧ c.x ⟨1, by decide⟩ = 7 ∧
      c.v ⟨0, c.hk⟩ = 1 ∧ c.v ⟨1, by decide⟩ = 2 := by
  refine ⟨{
    hk := by decide
    x := fun i => match i.1 with | 0 => 5 | _ => 7
    v := fun i => match i.1 with | 0 => 1 | _ => 2
    hx_pos := fun i => by fin_cases i <;> decide
    hx_odd := fun i => by fin_cases i <;> decide
    hv_pos := fun i => by fin_cases i <;> decide
    hx_inj := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
    hstep := fun i => by fin_cases i <;> decide
  }, rfl, rfl, rfl, rfl⟩

/-- **THEOREM 3 (Universal `w % 8 ∈ {1, 3}` `1`-Circuit Obstruction — Kills `50%` of ALL Odd `w`!)**:
For EVERY nontrivial `3x + 1` `1`-circuit `c` (`K = a + 1 ≥ 2, b ≥ 2`) with `c.x 0 + 1 = 2^K * w`,
we MUST have **`5 ≤ w`**, **`4 ≤ b`**, and **`w % 8 = 1 ∨ w % 8 = 3`**!
In particular, EVERY odd `w` with `w % 8 ∈ {5, 7}` is ruled out for ALL `K ≥ 2` (ZERO Baker!) —
killing ALL `w = 3 ^ c₀ * 5 ^ (2 * c₁ + 1)` (`[IS2B]` generalized!) and ALL `w = 3 ^ c₀ * 7 ^ (2 * c₁ + 1)`! -/
theorem one_circuit_w_mod_eight_obstruction {K a b : ℕ} {c : SyrOddCycleAny 3 1 K}
    (h1c : OneCircuitSpec c a b) :
    ∃ w : ℕ, c.x ⟨0, c.hk⟩ + 1 = 2 ^ K * w ∧
      5 ≤ w ∧ 4 ≤ b ∧ (w % 8 = 1 ∨ w % 8 = 3) := by
  obtain ⟨w, hw_pos, hw_odd, hw_eq, h3lt, hDw, hmain⟩ := oneCircuitSpec_linear_eq h1c
  have hw_ne1 : w ≠ 1 := by
    intro hw1
    exact no_one_circuit_three_pow_all_K (c₀ := 0) h1c (by rw [hw_eq, hw1]; simp)
  have hw_ne3 : w ≠ 3 := by
    intro hw3
    exact no_one_circuit_three_pow_all_K (c₀ := 1) h1c (by rw [hw_eq, hw3]; ring)
  have hw5 : 5 ≤ w := by omega
  have hD_pos : 1 ≤ 2 ^ (K + (b - 1)) - 3 ^ K := by omega
  have h2d_ge6 : 6 ≤ 2 ^ (b - 1) := by
    have h1 : w ≤ (2 ^ (K + (b - 1)) - 3 ^ K) * w :=
      le_trans (by rw [one_mul]) (Nat.mul_le_mul_right w hD_pos)
    omega
  have hb4 : 4 ≤ b := by
    by_contra hlt
    have hb_le2 : b - 1 ≤ 2 := by omega
    have : 2 ^ (b - 1) ≤ 4 := by
      calc 2 ^ (b - 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hb_le2
        _ = 4 := by decide
    omega
  have h8dvd : 8 ∣ 3 ^ K * w - 1 := by
    have h8 : 8 ∣ 2 ^ (b - 1) := by
      have h23 : (2 : ℕ) ^ 3 = 8 := by decide
      rw [← h23]; exact Nat.pow_dvd_pow 2 (by omega)
    rw [hmain]; exact dvd_mul_of_dvd_left h8 _
  have h1 : 1 ≤ 3 ^ K * w := Nat.mul_pos (pow_pos (by decide) K) hw_pos
  have hmod8 : (3 ^ K * w) % 8 = 1 := by omega
  rw [Nat.mul_mod, three_pow_mod_eight K] at hmod8
  have hw8 : w % 8 = 1 ∨ w % 8 = 3 := by
    split_ifs at hmod8 <;> omega
  exact ⟨w, hw_eq, hw5, hb4, hw8⟩

/-- **Corollary (`[IS2B]` Generalized)**: ZERO nontrivial `3x + 1` `1`-circuits of ANY length `K ≥ 2`
have `w = 3 ^ c₀ * 5 ^ (2 * c₁ + 1)` (for ALL `c₀, c₁ ≥ 0`, ZERO Baker)! -/
theorem no_one_circuit_three_pow_five_odd_pow_all_K {K a b c₀ c₁ : ℕ} {c : SyrOddCycleAny 3 1 K}
    (h1c : OneCircuitSpec c a b) (hx : c.x ⟨0, c.hk⟩ + 1 = 2 ^ K * (3 ^ c₀ * 5 ^ (2 * c₁ + 1))) :
    False := by
  obtain ⟨w, hw_eq, _, _, hw8⟩ := one_circuit_w_mod_eight_obstruction h1c
  have hw_val : w = 3 ^ c₀ * 5 ^ (2 * c₁ + 1) :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) K) (hw_eq.symm.trans hx)
  have h5mod8 : 5 ^ (2 * c₁ + 1) % 8 = 5 := by
    clear hx hw_val
    induction c₁ with
    | zero => decide
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih,
        show 5 ^ 2 % 8 = 1 by decide]
  rw [hw_val, Nat.mul_mod, three_pow_mod_eight c₀, h5mod8] at hw8
  split_ifs at hw8 <;> omega

end LteOneCircuitClassification

/-! ## §2. NEW DISCOVERY: ALL-`t`, ALL-`K`, ALL-`w` Power-of-Two `1`-Circuit Obstruction (`b = 2^t + 1`) & Zero-Catalan Mersenne Prime-Power Exclusion -/

section PowerOfTwoAndMersennePrimePowerOneCircuits

private lemma fermat_factor_mod_eight {j p : ℕ} (hj : 2 ≤ j) (hp : Nat.Prime p)
    (hdvd : p ∣ 2 ^ (2 ^ j) + 1) : p % 8 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p ≠ 2 := by
    intro h2; subst h2
    have h4 : 2 ∣ 2 ^ (2 ^ j) := dvd_pow_self 2 (by positivity)
    have : 2 ∣ 1 := (Nat.dvd_add_right h4).mp hdvd
    omega
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd2; omega
  have hneg1 : (2 : ZMod p) ^ (2 ^ j) = -1 := by
    have h0 : ((2 ^ (2 ^ j) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hpow1 : (2 : ZMod p) ^ (2 ^ (j + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg1]; norm_num
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h20 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination -h
      simpa [one_add_one_eq_two] using this
    exact h2ne0 h20
  have hord_dvd : orderOf (2 : ZMod p) ∣ 2 ^ (j + 1) :=
    orderOf_dvd_of_pow_eq_one hpow1
  have hord_not_dvd : ¬ (orderOf (2 : ZMod p) ∣ 2 ^ j) := by
    intro hd
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hneg1] at h1
    exact hneg1_ne1 h1
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hk_eq_j1 : k = j + 1 := by
    by_contra hne
    have hkle : k ≤ j := by omega
    exact hord_not_dvd (hk_eq ▸ Nat.pow_dvd_pow 2 hkle)
  have hord_eq : orderOf (2 : ZMod p) = 2 ^ (j + 1) := hk_eq.trans (by rw [hk_eq_j1])
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hord_dvd_pm1 : 2 ^ (j + 1) ∣ p - 1 := hord_eq ▸ orderOf_dvd_of_pow_eq_one hflt
  have h8_dvd : 8 ∣ p - 1 := by
    have h8 : 8 ∣ 2 ^ (j + 1) := by
      have h23 : (2 : ℕ) ^ 3 = 8 := by decide
      rw [← h23]; exact Nat.pow_dvd_pow 2 (by omega)
    exact dvd_trans h8 hord_dvd_pm1
  omega

private lemma fermat_factor_not_dvd_five {j : ℕ} (hj : 2 ≤ j) : ¬ (5 ∣ 2 ^ (2 ^ j) + 1) := by
  have h4dvd : 4 ∣ 2 ^ j := by
    have h22 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h22]; exact Nat.pow_dvd_pow 2 hj
  have hmod : 2 ^ (2 ^ j) % 5 = 1 := by
    have hz : 2 ^ j % 4 = 0 := Nat.mod_eq_zero_of_dvd h4dvd
    rw [two_pow_mod_five]; simp [hz]
  omega

private lemma pow_two_pow_sub_one_factor {t : ℕ} (ht : 2 ≤ t) :
    ∃ F : ℕ, 2 ^ (2 ^ t) - 1 = 15 * F ∧
      (∀ p, Nat.Prime p → p ∣ F → p % 8 = 1) ∧ ¬ (5 ∣ F) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht2 : t < 2
    · have : t = 1 := by omega
      subst this
      refine ⟨1, by decide, ?_, by decide⟩
      intro p hp hdvd; have := Nat.le_of_dvd (by decide) hdvd; have := hp.two_le; omega
    · obtain ⟨F, hF_eq, hF_mod8, hF_n5⟩ := ih (by omega)
      refine ⟨F * (2 ^ (2 ^ t) + 1), ?_, ?_, ?_⟩
      · have h1 : 1 ≤ 2 ^ (2 ^ t) := Nat.one_le_pow _ _ (by decide)
        have h2 : 1 ≤ (2 ^ (2 ^ t)) ^ 2 := Nat.one_le_pow _ _ (by positivity)
        have hfac : 2 ^ (2 ^ (t + 1)) - 1 = (2 ^ (2 ^ t) - 1) * (2 ^ (2 ^ t) + 1) := by
          have hsq : 2 ^ (2 ^ (t + 1)) = (2 ^ (2 ^ t)) ^ 2 := by
            rw [pow_succ, pow_mul]
          rw [hsq]; zify [h2, h1]; ring
        rw [hfac, hF_eq, mul_assoc]
      · intro p hp hdvd
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · exact hF_mod8 p hp h1
        · exact fermat_factor_mod_eight (by omega) hp h2
      · intro h5
        rcases Nat.prime_five.dvd_mul.mp h5 with h1 | h2
        · exact hF_n5 h1
        · exact fermat_factor_not_dvd_five (by omega) h2

private lemma mod_eight_eq_one_of_prime_factors :
    ∀ n : ℕ, 1 ≤ n → (∀ p, Nat.Prime p → p ∣ n → p % 8 = 1) → n % 8 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hfac
    by_cases hn1 : n = 1
    · subst hn1; decide
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      obtain ⟨q, rfl⟩ := hpn
      have hq1 : 1 ≤ q := by
        by_contra h0; have : q = 0 := by omega
        rw [this, mul_zero] at hn; omega
      have hq_lt : q < p * q := by
        have := hp.one_lt
        nlinarith
      have hp8 : p % 8 = 1 := hfac p hp (dvd_mul_right p q)
      have hq8 : q % 8 = 1 := ih q hq_lt hq1 (fun r hr hrq => hfac r hr (dvd_mul_of_dvd_right hrq p))
      rw [Nat.mul_mod, hp8, hq8]

/-- **THEOREM 4 (NEW DISCOVERY — ALL-`t`, ALL-`K`, ALL-`w` Power-of-Two `1`-Circuit Obstruction!)**:
For **EVERY** `K ≥ 2`, **EVERY** `t ≥ 0` (`b = 2^t + 1 ∈ {2, 3, 5, 9, 17, 33, 65, ...}`), and **EVERY**
starting odd integer `x_0` (**ZERO restriction on `w`!**), there is **NO** `3x + 1` `1`-circuit with
descending halving count `b = 2^t + 1`!
(Contrasted with `3x - 1`, where `t = 0, b = 2` realizes the cycle `{5, 7}`!) -/
theorem no_one_circuit_pow_two_extra_halvings_all_K {K a t : ℕ} {c : SyrOddCycleAny 3 1 K}
    (h1c : OneCircuitSpec c a (2 ^ t + 1)) : False := by
  obtain ⟨w, hw_pos, _, _, h3lt, hDw, _⟩ := oneCircuitSpec_linear_eq h1c
  have hK2 : 2 ≤ K := by rcases h1c with ⟨hKa, ha1, _⟩; omega
  have hsub : 2 ^ t + 1 - 1 = 2 ^ t := Nat.add_sub_cancel _ 1
  rw [hsub] at h3lt hDw
  set D := 2 ^ (K + 2 ^ t) - 3 ^ K
  have hD_dvd : D ∣ 2 ^ (2 ^ t) - 1 := ⟨w, hDw.symm⟩
  have hD_pos : 1 ≤ D := by omega
  have hS_ge4 : 4 ≤ K + 2 ^ t := by
    by_contra hlt4
    have h1 : 2 ^ (K + 2 ^ t) ≤ 8 := by
      calc 2 ^ (K + 2 ^ t) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 8 := by decide
    have h2 : 9 ≤ 3 ^ K := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK2
    omega
  obtain ⟨hD8, hD3, _⟩ := syr3_denom_mod_24_w2 hK2 hS_ge4 h3lt
  have h3ndvd : ¬ (3 ∣ D) := by
    intro h3; have h0 := Nat.mod_eq_zero_of_dvd h3; split_ifs at hD3 <;> omega
  by_cases ht2 : t < 2
  · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [pow_zero] at hD_dvd
      have hD1 : D = 1 := Nat.eq_one_of_dvd_one hD_dvd
      split_ifs at hD8 <;> omega
    · simp only [pow_one] at hD_dvd
      have hDle3 : D ≤ 3 := Nat.le_of_dvd (by decide) hD_dvd
      split_ifs at hD8 <;> omega
  · obtain ⟨F, hF_eq, hF_mod8, hF_n5⟩ := pow_two_pow_sub_one_factor (by omega : 2 ≤ t)
    rw [hF_eq] at hD_dvd
    by_cases h5D : 5 ∣ D
    · obtain ⟨Q, hQ_eq⟩ := h5D
      have hQ_pos : 1 ≤ Q := by
        by_contra h0; have : Q = 0 := by omega
        rw [this, mul_zero] at hQ_eq; omega
      have hQ_dvd_3F : Q ∣ 3 * F := by
        rcases hD_dvd with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        rw [hQ_eq] at hr
        have : 5 * (3 * F) = 5 * (Q * r) := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) this
      have h3nQ : ¬ (3 ∣ Q) := fun h3Q => h3ndvd (hQ_eq ▸ dvd_mul_of_dvd_right h3Q 5)
      have hcop3Q : Nat.Coprime Q 3 := by
        rw [Nat.coprime_comm]
        exact (Nat.prime_three.coprime_iff_not_dvd).mpr h3nQ
      have hQ_dvd_F : Q ∣ F := hcop3Q.dvd_of_dvd_mul_left hQ_dvd_3F
      have hQ8 : Q % 8 = 1 :=
        mod_eight_eq_one_of_prime_factors Q hQ_pos (fun p hp hpQ => hF_mod8 p hp (dvd_trans hpQ hQ_dvd_F))
      have hD8_5 : D % 8 = 5 := by rw [hQ_eq, Nat.mul_mod, hQ8]
      have hK_odd : K % 2 = 1 := by
        rw [hD8_5] at hD8; split_ifs at hD8 <;> omega
      -- Yet 4 ∣ 2^t ⇒ 2^(K + 2^t) ≡ 2^K (mod 5), and for odd K, 2^K - 3^K ≢ 0 (mod 5)!
      have h4_2t : 4 ∣ 2 ^ t := by
        have h22 : (2 : ℕ) ^ 2 = 4 := by decide
        rw [← h22]; exact Nat.pow_dvd_pow 2 (by omega)
      have hmod4_eq : (K + 2 ^ t) % 4 = K % 4 := by
        rcases h4_2t with ⟨r, hr⟩; rw [hr]; omega
      have h2m5 := two_pow_mod_five (K + 2 ^ t)
      rw [hmod4_eq] at h2m5
      have h3m5 := three_pow_mod_five K
      have hsub_eq : 2 ^ (K + 2 ^ t) = D + 3 ^ K := (Nat.sub_add_cancel (le_of_lt h3lt)).symm
      have h5D_0 : D % 5 = 0 := Nat.mod_eq_zero_of_dvd ⟨Q, hQ_eq⟩
      have hmod5_eq : 2 ^ (K + 2 ^ t) % 5 = 3 ^ K % 5 := by
        have := congrArg (· % 5) hsub_eq
        rw [Nat.add_mod, h5D_0, zero_add, Nat.mod_mod] at this
        exact this
      rw [h2m5, h3m5] at hmod5_eq
      split_ifs at hmod5_eq <;> omega
    · have hcop15 : Nat.Coprime D 15 := by
        have h3c : Nat.Coprime 3 D := (Nat.prime_three.coprime_iff_not_dvd).mpr h3ndvd
        have h5c : Nat.Coprime 5 D := (Nat.prime_five.coprime_iff_not_dvd).mpr h5D
        exact (h3c.mul_left h5c).symm
      have hD_dvd_F : D ∣ F := hcop15.dvd_of_dvd_mul_left hD_dvd
      have hD8_1 : D % 8 = 1 :=
        mod_eight_eq_one_of_prime_factors D hD_pos (fun p hp hpD => hF_mod8 p hp (dvd_trans hpD hD_dvd_F))
      rw [hD8_1] at hD8; split_ifs at hD8 <;> omega

private lemma odd_pow_add_one_factor {p k : ℕ} (hp : 3 ≤ p) (hp_odd : p % 2 = 1) :
    ∃ Q : ℕ, Q % 2 = 1 ∧ 3 ≤ Q ∧ (p + 1) * Q = p ^ (2 * k + 3) + 1 := by
  induction k with
  | zero =>
    refine ⟨p ^ 2 - p + 1, ?_, ?_, ?_⟩
    · have hpsq : p ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hp_odd]
      have hle : p ≤ p ^ 2 := by nlinarith
      omega
    · have : 3 * p ≤ p ^ 2 := by nlinarith
      omega
    · have hle : p ≤ p ^ 2 := by nlinarith
      zify [hle]; ring
  | succ k ih =>
    rcases ih with ⟨Q, hQodd, hQ3, hQeq⟩
    have hle : p - 1 ≤ p ^ 2 * Q := by
      have : p ≤ p ^ 2 * Q := by nlinarith
      omega
    refine ⟨p ^ 2 * Q - (p - 1), ?_, ?_, ?_⟩
    · have hp2odd : p ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hp_odd]
      have hprod : (p ^ 2 * Q) % 2 = 1 := by rw [Nat.mul_mod, hp2odd, hQodd]
      have hpm1 : (p - 1) % 2 = 0 := by omega
      omega
    · have : p + 3 ≤ p ^ 2 * Q := by nlinarith
      omega
    · have hp1 : 1 ≤ p := by omega
      have hpow : p ^ (2 * (k + 1) + 3) = p ^ 2 * p ^ (2 * k + 3) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      zify [hle, hp1]
      have hQeq_z : ((p + 1 : ℕ) : ℤ) * (Q : ℤ) = ((p ^ (2 * k + 3) : ℕ) : ℤ) + 1 := by
        exact_mod_cast hQeq
      push_cast at hQeq_z ⊢
      nlinarith [hQeq_z]

/-- **THEOREM 5 (Zero-Catalan Elementary `2^d - 1 ≠ p^e` for `e ≥ 2` + ALL-`K` Prime-Power Mersenne
`1`-Circuit Exclusion)**:
1. For EVERY `d ≥ 0`, EVERY prime `p`, and EVERY `e ≥ 2`, **`2 ^ d - 1 ≠ p ^ e`** (pure-`ℕ`, ZERO Catalan!);
2. Consequently, for EVERY `K ≥ 2`, EVERY prime `p`, and EVERY `e ≥ 1`, NO nontrivial `3x + 1`
   `1`-circuit has `2 ^ (b - 1) - 1 = p ^ e`! -/
theorem mersenne_ne_prime_pow_ge_two {d p e : ℕ} (hp : Nat.Prime p) (he : 2 ≤ e) :
    2 ^ d - 1 ≠ p ^ e := by
  intro heq
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hpe_ge4 : 4 ≤ p ^ e := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge2 2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have hd_ge3 : 3 ≤ d := by
    by_contra hlt
    have : 2 ^ d ≤ 4 := by
      calc 2 ^ d ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 4 := by decide
    omega
  have hp_odd : p % 2 = 1 := by
    have h2d_odd : (2 ^ d - 1) % 2 = 1 := by
      have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      omega
    rw [heq] at h2d_odd
    by_contra hev
    have h2p : 2 ∣ p := by omega
    have h2pe : 2 ∣ p ^ e := dvd_pow h2p (by omega)
    omega
  have hp_ge3 : 3 ≤ p := by omega
  by_cases hdeven : d % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m := ⟨d / 2, by omega⟩
    have hm2 : 2 ≤ m := by omega
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ (2 ^ m) ^ 2 := Nat.one_le_pow _ _ (by positivity)
    have hfac : (2 ^ m - 1) * (2 ^ m + 1) = p ^ e := by
      rw [← heq]
      have hsq : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by rw [mul_comm, pow_mul]
      rw [hsq]; zify [h1, h2]; ring
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp ⟨2 ^ m + 1, hfac.symm⟩
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp ⟨2 ^ m - 1, by rw [mul_comm]; exact hfac.symm⟩
    have hi_pos : 1 ≤ i := by
      by_contra h0; have : i = 0 := by omega
      rw [this, pow_zero] at hi
      have : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
      omega
    have hj_pos : 1 ≤ j := by
      by_contra h0; have : j = 0 := by omega
      rw [this, pow_zero] at hj
      have : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
      omega
    have hpi : p ∣ 2 ^ m - 1 := by rw [hi]; exact dvd_pow_self p (by omega)
    have hpj : p ∣ 2 ^ m + 1 := by rw [hj]; exact dvd_pow_self p (by omega)
    have h2dvd : p ∣ 2 := by
      have : (2 ^ m + 1) - (2 ^ m - 1) = 2 := by omega
      rw [← this]; exact Nat.dvd_sub hpj hpi
    have := Nat.le_of_dvd (by decide) h2dvd; omega
  · have h4dvd : 4 ∣ 2 ^ d := by
      have h22 : (2 : ℕ) ^ 2 = 4 := by decide
      rw [← h22]; exact Nat.pow_dvd_pow 2 (by omega)
    have hpe_mod4 : p ^ e % 4 = 3 := by
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      omega
    have he_odd : e % 2 = 1 := by
      by_contra hev
      obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
      have hsq : p ^ (2 * k) = (p ^ k) ^ 2 := by rw [mul_comm, pow_mul]
      rw [hsq, sq, Nat.mul_mod] at hpe_mod4
      have hpk_odd : p ^ k % 2 = 1 := by
        rw [Nat.pow_mod, hp_odd, one_pow]; decide
      have : p ^ k % 4 = 1 ∨ p ^ k % 4 = 3 := by omega
      rcases this with h | h <;> rw [h] at hpe_mod4 <;> omega
    obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 3 := ⟨(e - 3) / 2, by omega⟩
    obtain ⟨Q, hQodd, hQ3, hQeq⟩ := odd_pow_add_one_factor (k := k) hp_ge3 hp_odd
    have hQdvd : Q ∣ 2 ^ d := by
      refine ⟨p + 1, ?_⟩
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      rw [mul_comm, hQeq]; omega
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hQdvd
    cases r with
    | zero => rw [pow_zero] at hr; omega
    | succ r' => rw [pow_succ'] at hr; omega

theorem no_one_circuit_mersenne_prime_power_all_K {K a b p e : ℕ} {c : SyrOddCycleAny 3 1 K}
    (h1c : OneCircuitSpec c a b) (hp : Nat.Prime p) (he : 1 ≤ e)
    (hmp : 2 ^ (b - 1) - 1 = p ^ e) : False := by
  by_cases he2 : 2 ≤ e
  · exact mersenne_ne_prime_pow_ge_two hp he2 hmp
  · have he1 : e = 1 := by omega
    subst he1; rw [pow_one] at hmp
    obtain ⟨w, hw_pos, _, hw_eq, h3lt, hDw, _⟩ := oneCircuitSpec_linear_eq h1c
    rw [hmp] at hDw
    have hdvd_w : w ∣ p := ⟨2 ^ (K + (b - 1)) - 3 ^ K, by linarith⟩
    rcases hp.eq_one_or_self_of_dvd w hdvd_w with hw1 | hwp
    · exact no_one_circuit_three_pow_all_K (c₀ := 0) h1c (by rw [hw_eq, hw1]; simp)
    · subst hwp
      have hD1 : 2 ^ (K + (b - 1)) - 3 ^ K = 1 := by
        have h1 : (2 ^ (K + (b - 1)) - 3 ^ K) * w = 1 * w := by rw [one_mul]; exact hDw
        exact Nat.eq_of_mul_eq_mul_right hw_pos h1
      have hK2 : 2 ≤ K := by rcases h1c with ⟨hKa, ha1, _⟩; omega
      have hdiff1 : 2 ^ (K + (b - 1)) = 3 ^ K + 1 := by omega
      have hiff := (syr3_two_pow_sub_three_pow_eq_one_iff_w2 (by omega : 1 ≤ K)).mp hdiff1
      omega

end PowerOfTwoAndMersennePrimePowerOneCircuits

/-! ## §3. Complete ALL-`m`, ALL-`K` Mod-`24` Constant-Prefix `m`-Circuit Theorem (`[IS2A]`) & `3x - 1` Mirror Flip -/

section Mod24ConstantPrefixMCircuits

/-- Valley-to-valley constant-prefix `m`-circuit of `3x + 1`: `m ≥ 1` valleys
`y_i = 2 ^ (a i) * m₀ - 1` (`a i ≥ 1`) linked by `3 ^ (a i) * m₀ - 1 = 2 ^ (d i) * y_{i+1}`. -/
structure ConstPrefixMCircuitPos (m m₀ : ℕ) where
  hm : 0 < m
  hm₀_pos : 0 < m₀
  hm₀_odd : m₀ % 2 = 1
  a : Fin m → ℕ
  d : Fin m → ℕ
  ha_pos : ∀ i, 1 ≤ a i
  hd_pos : ∀ i, 1 ≤ d i
  htrans : ∀ i : Fin m, 3 ^ a i * m₀ - 1 = 2 ^ d i * (2 ^ a (nextIdx hm i) * m₀ - 1)

/-- Valley-to-valley constant-prefix `m`-circuit of `3x - 1`: `m ≥ 1` valleys
`y_i = 2 ^ (a i) * m₀ + 1` (`a i ≥ 1`) linked by `3 ^ (a i) * m₀ + 1 = 2 ^ (d i) * y_{i+1}`. -/
structure ConstPrefixMCircuitNeg (m m₀ : ℕ) where
  hm : 0 < m
  hm₀_pos : 0 < m₀
  hm₀_odd : m₀ % 2 = 1
  a : Fin m → ℕ
  d : Fin m → ℕ
  ha_pos : ∀ i, 1 ≤ a i
  hd_pos : ∀ i, 1 ≤ d i
  htrans : ∀ i : Fin m, 3 ^ a i * m₀ + 1 = 2 ^ d i * (2 ^ a (nextIdx hm i) * m₀ + 1)

private lemma nextIdx_bijective {m : ℕ} (hm : 0 < m) : Function.Bijective (nextIdx hm) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hval : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val hij
    ext
    have hi := i.2; have hj := j.2
    by_cases hi1 : i.1 + 1 < m <;> by_cases hj1 : j.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hval; omega
    · have : j.1 + 1 = m := by omega
      rw [Nat.mod_eq_of_lt hi1, this, Nat.mod_self] at hval; omega
    · have : i.1 + 1 = m := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hval; omega
    · omega
  · intro j
    by_cases hj0 : j.1 = 0
    · refine ⟨⟨m - 1, by omega⟩, ?_⟩
      ext; dsimp [nextIdx]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]; omega
    · refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
      ext; dsimp [nextIdx]; rw [show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]

private lemma two_pow_succ_le_three_pow_add_one {a : ℕ} (ha : 1 ≤ a) (hodd : a % 2 = 1) :
    2 ^ (a + 1) ≤ 3 ^ a + 1 ∧ (2 ^ (a + 1) = 3 ^ a + 1 ↔ a = 1) := by
  have hstrict : ∀ k : ℕ, 2 ^ (2 * k + 4) < 3 ^ (2 * k + 3) + 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have h1 : 2 ^ (2 * (k + 1) + 4) = 4 * 2 ^ (2 * k + 4) := by
        rw [show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by omega, pow_add]; ring
      have h2 : 3 ^ (2 * (k + 1) + 3) = 9 * 3 ^ (2 * k + 3) := by
        rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega, pow_add]; ring
      rw [h1, h2]; omega
  by_cases ha1 : a = 1
  · subst ha1; constructor <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 3 := ⟨(a - 3) / 2, by omega⟩
    have hlt := hstrict k
    have hpow : 2 * k + 3 + 1 = 2 * k + 4 := by omega
    rw [hpow]
    exact ⟨le_of_lt hlt, ⟨fun h => by omega, fun h => by omega⟩⟩

private lemma two_pow_succ_le_three_pow_sub_one {a : ℕ} (ha : 2 ≤ a) (heven : a % 2 = 0) :
    2 ^ (a + 1) ≤ 3 ^ a - 1 ∧ (2 ^ (a + 1) = 3 ^ a - 1 ↔ a = 2) := by
  have hstrict : ∀ k : ℕ, 2 ^ (2 * k + 5) < 3 ^ (2 * k + 4) - 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have h1 : 2 ^ (2 * (k + 1) + 5) = 4 * 2 ^ (2 * k + 5) := by
        rw [show 2 * (k + 1) + 5 = (2 * k + 5) + 2 by omega, pow_add]; ring
      have h2 : 3 ^ (2 * (k + 1) + 4) = 9 * 3 ^ (2 * k + 4) := by
        rw [show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by omega, pow_add]; ring
      rw [h1, h2]; omega
  by_cases ha2 : a = 2
  · subst ha2; constructor <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 4 := ⟨(a - 4) / 2, by omega⟩
    have hlt := hstrict k
    have hpow : 2 * k + 4 + 1 = 2 * k + 5 := by omega
    rw [hpow]
    exact ⟨le_of_lt hlt, ⟨fun h => by omega, fun h => by omega⟩⟩

/-- **THEOREM 6 (`[IS2A]` Complete Mod-`24` Constant-Prefix ALL-`m`, ALL-`K` `m`-Circuit Theorem for `3x + 1`)**:
For **EVERY `m ≥ 1`**, **EVERY `m₀`** in the `6/8 = 75%` coprime classes
`m₀ % 24 ∈ {1, 5, 7, 11, 13, 23}`, and **EVERY** `c : ConstPrefixMCircuitPos m m₀`:
**`m₀ = 1 ∧ (∀ i : Fin m, c.a i = 1 ∧ c.d i = 1)`**!
- Immediately kills ALL `m`-circuits (`∀ m ≥ 1, ∀ K ≥ 1`) with `m₀ % 24 ∈ {5, 7, 11, 13, 23}`!
- Immediately forces the trivial `{1}` cycle on `m₀ % 24 = 1`, killing ALL nontrivial Mersenne-valley
  `m`-circuits (`y_i = 2^{a_i} - 1`) for ALL `m ≥ 1`! -/
theorem mod24_const_prefix_m_circuit_three_x_plus_one {m m₀ : ℕ}
    (hm24 : m₀ % 24 = 1 ∨ m₀ % 24 = 5 ∨ m₀ % 24 = 7 ∨
            m₀ % 24 = 11 ∨ m₀ % 24 = 13 ∨ m₀ % 24 = 23)
    (c : ConstPrefixMCircuitPos m m₀) :
    m₀ = 1 ∧ ∀ i : Fin m, c.a i = 1 ∧ c.d i = 1 := by
  have h3nm₀ : m₀ % 3 ≠ 0 := by omega
  -- Step 1: 3 ∤ y_{i+1} pins the parity of c.a j for EVERY j : Fin m!
  have ha_par : ∀ j : Fin m, c.a j % 2 = if m₀ % 3 = 1 then 1 else 0 := by
    intro j
    obtain ⟨i, hi⟩ := (nextIdx_bijective c.hm).2 j
    have ht := c.htrans i
    rw [hi] at ht
    have h3_ai : 3 ∣ 3 ^ c.a i * m₀ :=
      dvd_mul_of_dvd_left (by
        have h3 : (3 : ℕ) ^ 1 = 3 := by decide
        rw [← h3]; exact Nat.pow_dvd_pow 3 (c.ha_pos i)) m₀
    have h1_lhs : 1 ≤ 3 ^ c.a i * m₀ := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) c.hm₀_pos
    have h1_y : 1 ≤ 2 ^ c.a j * m₀ := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) c.hm₀_pos
    have h3ny : ¬ (3 ∣ 2 ^ c.a j * m₀ - 1) := by
      intro h3y
      have h3lhs : 3 ∣ 3 ^ c.a i * m₀ - 1 := ht ▸ dvd_mul_of_dvd_right h3y _
      omega
    have hmod3 : (2 ^ c.a j * m₀) % 3 ≠ 1 := by omega
    rw [Nat.mul_mod, two_pow_mod_three (c.a j)] at hmod3
    split_ifs at hmod3 ⊢ <;> omega
  -- Step 2: Mod 8 pins c.d i ∈ {1, 2} for EVERY i : Fin m!
  have hd_le2 : ∀ i : Fin m, c.d i ≤ 2 ∧ (m₀ % 24 = 1 → c.d i = 1) := by
    intro i
    have ht := c.htrans i
    have hy_odd : (2 ^ c.a (nextIdx c.hm i) * m₀ - 1) % 2 = 1 := by
      have h2a : 2 ∣ 2 ^ c.a (nextIdx c.hm i) := dvd_pow_self 2 (by have := c.ha_pos (nextIdx c.hm i); omega)
      have h1 : 1 ≤ 2 ^ c.a (nextIdx c.hm i) * m₀ := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) c.hm₀_pos
      rcases h2a with ⟨t, ht2⟩; rw [ht2, mul_assoc] at h1 ⊢; omega
    have h3m8 : 3 ^ c.a i % 8 = if m₀ % 3 = 1 then 3 else 1 := by
      have hp := ha_par i
      rw [three_pow_mod_eight]
      by_cases hm3 : m₀ % 3 = 1 <;> simp [hp, hm3]
    have hlhs8 : (3 ^ c.a i * m₀ - 1) % 8 =
        if m₀ % 24 = 1 ∨ m₀ % 24 = 11 then 2
        else if m₀ % 24 = 13 ∨ m₀ % 24 = 23 then 6
        else 4 := by
      have h1 : 1 ≤ 3 ^ c.a i * m₀ := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) c.hm₀_pos
      have hm : (3 ^ c.a i * m₀) % 8 = (3 ^ c.a i % 8 * (m₀ % 8)) % 8 := Nat.mul_mod _ _ 8
      rw [h3m8] at hm
      have hm8 : m₀ % 8 = (m₀ % 24) % 8 := by omega
      have hm3 : m₀ % 3 = (m₀ % 24) % 3 := by omega
      rcases hm24 with h | h | h | h | h | h <;> (rw [h] at hm8 hm3 ⊢; simp only [hm8, hm3] at hm; norm_num at hm ⊢; omega)
    have hnot8 : ¬ (8 ∣ 3 ^ c.a i * m₀ - 1) := by split_ifs at hlhs8 <;> omega
    have hd2 : c.d i ≤ 2 := by
      by_contra hgt
      have h8d : 8 ∣ 2 ^ c.d i := by
        have h23 : (2 : ℕ) ^ 3 = 8 := by decide
        rw [← h23]; exact Nat.pow_dvd_pow 2 (by omega)
      exact hnot8 (ht ▸ dvd_mul_of_dvd_left h8d _)
    refine ⟨hd2, fun hm1 => ?_⟩
    have hnot4 : ¬ (4 ∣ 3 ^ c.a i * m₀ - 1) := by
      simp only [hm1, true_or, ↓reduceIte] at hlhs8; omega
    by_contra hne
    have hd_eq2 : c.d i = 2 := by have := c.hd_pos i; omega
    rw [hd_eq2] at ht
    exact hnot4 ⟨2 ^ c.a (nextIdx c.hm i) * m₀ - 1, ht⟩
  -- Step 3: Modulo m₀ gives m₀ ∣ 2^(c.d i) - 1 ∈ {1, 3}, and 3 ∤ m₀ forces m₀ = 1!
  have hm₀_eq1 : m₀ = 1 := by
    let i0 : Fin m := ⟨0, c.hm⟩
    have ht := c.htrans i0
    have hd2 := (hd_le2 i0).1
    have h1_lhs : 1 ≤ 3 ^ c.a i0 * m₀ := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) c.hm₀_pos
    have h1_y : 1 ≤ 2 ^ c.a (nextIdx c.hm i0) * m₀ := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) c.hm₀_pos
    have h1_d : 1 ≤ 2 ^ c.d i0 := Nat.one_le_pow _ _ (by decide)
    have hdvd_m₀ : m₀ ∣ 2 ^ c.d i0 - 1 := by
      have hz : ((2 ^ c.d i0 - 1 : ℕ) : ℤ) =
          (m₀ : ℤ) * ((2 : ℤ) ^ c.d i0 * (2 : ℤ) ^ c.a (nextIdx c.hm i0) - (3 : ℤ) ^ c.a i0) := by
        zify [h1_d]
        have ht_z : (3 : ℤ) ^ c.a i0 * (m₀ : ℤ) - 1 =
            (2 : ℤ) ^ c.d i0 * ((2 : ℤ) ^ c.a (nextIdx c.hm i0) * (m₀ : ℤ) - 1) := by
          zify [h1_lhs, h1_y] at ht; exact ht
        linarith
      exact Int.natCast_dvd_natCast.mp ⟨_, hz⟩
    have hd_cases : c.d i0 = 1 ∨ c.d i0 = 2 := by have := c.hd_pos i0; omega
    rcases hd_cases with hd1 | hd2'
    · rw [hd1] at hdvd_m₀; exact Nat.eq_one_of_dvd_one hdvd_m₀
    · rw [hd2'] at hdvd_m₀
      have hle3 : m₀ ≤ 3 := Nat.le_of_dvd (by decide) hdvd_m₀
      omega
  -- Step 4: m₀ = 1 ⇒ d i = 1 & a i odd ∀ i ⇒ ∑ (3^(a i) + 1) = ∑ 2^(a i + 1) ⇒ a i = 1 ∀ i!
  subst hm₀_eq1
  have hd_all1 : ∀ i : Fin m, c.d i = 1 := fun i => (hd_le2 i).2 (by decide)
  have ha_all_odd : ∀ i : Fin m, c.a i % 2 = 1 := fun i => by simpa using ha_par i
  have hstep1 : ∀ i : Fin m, 3 ^ c.a i + 1 = 2 ^ (c.a (nextIdx c.hm i) + 1) := by
    intro i
    have ht := c.htrans i
    rw [hd_all1 i, pow_one, mul_one, mul_one] at ht
    have h1 : 1 ≤ 3 ^ c.a i := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ c.a (nextIdx c.hm i) := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ']; omega
  have hsum_eq : ∑ i : Fin m, (3 ^ c.a i + 1) = ∑ i : Fin m, 2 ^ (c.a i + 1) := by
    calc ∑ i : Fin m, (3 ^ c.a i + 1)
        = ∑ i : Fin m, 2 ^ (c.a (nextIdx c.hm i) + 1) :=
          Finset.sum_congr rfl (fun i _ => hstep1 i)
      _ = ∑ i : Fin m, 2 ^ (c.a i + 1) :=
          Fintype.sum_bijective (nextIdx c.hm) (nextIdx_bijective c.hm) _ _ (fun _ => rfl)
  refine ⟨rfl, fun i => ⟨?_, hd_all1 i⟩⟩
  have hle_all : ∀ j ∈ (Finset.univ : Finset (Fin m)), 2 ^ (c.a j + 1) ≤ 3 ^ c.a j + 1 :=
    fun j _ => (two_pow_succ_le_three_pow_add_one (c.ha_pos j) (ha_all_odd j)).1
  have heq_all := (Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq.symm
  exact (two_pow_succ_le_three_pow_add_one (c.ha_pos i) (ha_all_odd i)).2.mp
    (heq_all i (Finset.mem_univ i))

/-- **Corollary (`8/12 = 66.7%` of ALL Odd `1`-Circuit Prefixes Mod `24` Killed Unconditionally!)**:
Combining Theorem 3 (`w % 8 ∈ {1, 3}`) and Theorem 6 (`[IS2A]`), EVERY nontrivial `3x + 1` `1`-circuit
(`K ≥ 2, c.x 0 + 1 = 2^K * w`) MUST satisfy **`w % 24 ∈ {3, 9, 17, 19}`**! -/
theorem one_circuit_w_mod_24_surviving_classes {K a b : ℕ} {c : SyrOddCycleAny 3 1 K}
    (h1c : OneCircuitSpec c a b) :
    ∃ w : ℕ, c.x ⟨0, c.hk⟩ + 1 = 2 ^ K * w ∧
      (w % 24 = 3 ∨ w % 24 = 9 ∨ w % 24 = 17 ∨ w % 24 = 19) := by
  obtain ⟨w, hw_eq, hw5, hb4, hw8⟩ := one_circuit_w_mod_eight_obstruction h1c
  obtain ⟨w', hw'_pos, hw'_odd, hw'_eq, _, _, hmain⟩ := oneCircuitSpec_linear_eq h1c
  have hw_same : w' = w := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) K) (hw'_eq.symm.trans hw_eq)
  rw [hw_same] at hw'_pos hw'_odd hmain
  refine ⟨w, hw_eq, ?_⟩
  by_contra hnot
  have hm24 : w % 24 = 1 ∨ w % 24 = 5 ∨ w % 24 = 7 ∨ w % 24 = 11 ∨ w % 24 = 13 ∨ w % 24 = 23 := by
    omega
  have hK2 : 2 ≤ K := by rcases h1c with ⟨hKa, ha1, _⟩; omega
  let mc : ConstPrefixMCircuitPos 1 w :=
    { hm := by decide
      hm₀_pos := hw'_pos
      hm₀_odd := hw'_odd
      a := fun _ => K
      d := fun _ => b - 1
      ha_pos := fun _ => by omega
      hd_pos := fun _ => by omega
      htrans := fun i => by
        have : nextIdx (by decide : 0 < 1) i = i := by ext; omega
        simpa [this] using hmain }
  have htriv := mod24_const_prefix_m_circuit_three_x_plus_one hm24 mc
  have := htriv.1
  omega

/-- **THEOREM 7 (`3x - 1` EXACT MIRROR-FLIP CONTRAST FOR `[IS2A]`, `{17, 19} ↔ {5, 7} mod 24`!)**:
On `3x - 1`, for **EVERY `m ≥ 1`**, **EVERY `m₀`** in the mirrored `6/8 = 75%` coprime classes
`m₀ % 24 ∈ {1, 11, 13, 17, 19, 23}`, and **EVERY** `c : ConstPrefixMCircuitNeg m m₀`:
**`m₀ = 1 ∧ (∀ i : Fin m, c.a i = 2 ∧ c.d i = 1)`** — killing `{11, 13, 17, 19, 23} mod 24` completely
and UNIQUELY predicting `{5, 7}` (`y_i = 2^2 * 1 + 1 = 5`) on `1 mod 24`, while leaving `{5, 7} mod 24`
open (matching `3x - 1`'s `{17..91}` `2`-circuit valley `41 = 5 * 2^3 + 1`)! -/
theorem mod24_const_prefix_m_circuit_three_x_minus_one {m m₀ : ℕ}
    (hm24 : m₀ % 24 = 1 ∨ m₀ % 24 = 11 ∨ m₀ % 24 = 13 ∨
            m₀ % 24 = 17 ∨ m₀ % 24 = 19 ∨ m₀ % 24 = 23)
    (c : ConstPrefixMCircuitNeg m m₀) :
    m₀ = 1 ∧ ∀ i : Fin m, c.a i = 2 ∧ c.d i = 1 := by
  have h3nm₀ : m₀ % 3 ≠ 0 := by omega
  -- Step 1: 3 ∤ y_{i+1} pins the OPPOSITE parity of c.a j (mirror flip!)
  have ha_par : ∀ j : Fin m, c.a j % 2 = if m₀ % 3 = 1 then 0 else 1 := by
    intro j
    obtain ⟨i, hi⟩ := (nextIdx_bijective c.hm).2 j
    have ht := c.htrans i
    rw [hi] at ht
    have h3_ai : 3 ∣ 3 ^ c.a i * m₀ :=
      dvd_mul_of_dvd_left (by
        have h3 : (3 : ℕ) ^ 1 = 3 := by decide
        rw [← h3]; exact Nat.pow_dvd_pow 3 (c.ha_pos i)) m₀
    have h3ny : ¬ (3 ∣ 2 ^ c.a j * m₀ + 1) := by
      intro h3y
      have h3lhs : 3 ∣ 3 ^ c.a i * m₀ + 1 := ht ▸ dvd_mul_of_dvd_right h3y _
      omega
    have hmod3 : (2 ^ c.a j * m₀) % 3 ≠ 2 := by omega
    rw [Nat.mul_mod, two_pow_mod_three (c.a j)] at hmod3
    split_ifs at hmod3 ⊢ <;> omega
  -- Step 2: Mod 8 pins c.d i ∈ {1, 2} for EVERY i : Fin m!
  have hd_le2 : ∀ i : Fin m, c.d i ≤ 2 ∧ (m₀ % 24 = 1 → c.d i = 1) := by
    intro i
    have ht := c.htrans i
    have h3m8 : 3 ^ c.a i % 8 = if m₀ % 3 = 1 then 1 else 3 := by
      have hp := ha_par i
      rw [three_pow_mod_eight]
      by_cases hm3 : m₀ % 3 = 1 <;> simp [hp, hm3]
    have hlhs8 : (3 ^ c.a i * m₀ + 1) % 8 =
        if m₀ % 24 = 1 ∨ m₀ % 24 = 11 then 2
        else if m₀ % 24 = 13 ∨ m₀ % 24 = 23 then 6
        else 4 := by
      have hm : (3 ^ c.a i * m₀) % 8 = (3 ^ c.a i % 8 * (m₀ % 8)) % 8 := Nat.mul_mod _ _ 8
      rw [h3m8] at hm
      have hm8 : m₀ % 8 = (m₀ % 24) % 8 := by omega
      have hm3 : m₀ % 3 = (m₀ % 24) % 3 := by omega
      rcases hm24 with h | h | h | h | h | h <;> (rw [h] at hm8 hm3 ⊢; simp only [hm8, hm3] at hm; norm_num at hm ⊢; omega)
    have hnot8 : ¬ (8 ∣ 3 ^ c.a i * m₀ + 1) := by split_ifs at hlhs8 <;> omega
    have hd2 : c.d i ≤ 2 := by
      by_contra hgt
      have h8d : 8 ∣ 2 ^ c.d i := by
        have h23 : (2 : ℕ) ^ 3 = 8 := by decide
        rw [← h23]; exact Nat.pow_dvd_pow 2 (by omega)
      exact hnot8 (ht ▸ dvd_mul_of_dvd_left h8d _)
    refine ⟨hd2, fun hm1 => ?_⟩
    have hnot4 : ¬ (4 ∣ 3 ^ c.a i * m₀ + 1) := by
      simp only [hm1, true_or, ↓reduceIte] at hlhs8; omega
    by_contra hne
    have hd_eq2 : c.d i = 2 := by have := c.hd_pos i; omega
    rw [hd_eq2] at ht
    exact hnot4 ⟨2 ^ c.a (nextIdx c.hm i) * m₀ + 1, ht⟩
  -- Step 3: Modulo m₀ forces m₀ ∣ 2^(c.d i) - 1 ∈ {1, 3} ⇒ m₀ = 1!
  have hm₀_eq1 : m₀ = 1 := by
    let i0 : Fin m := ⟨0, c.hm⟩
    have ht := c.htrans i0
    have hd2 := (hd_le2 i0).1
    have h1_d : 1 ≤ 2 ^ c.d i0 := Nat.one_le_pow _ _ (by decide)
    have hdvd_m₀ : m₀ ∣ 2 ^ c.d i0 - 1 := by
      have hz : ((2 ^ c.d i0 - 1 : ℕ) : ℤ) =
          (m₀ : ℤ) * ((3 : ℤ) ^ c.a i0 - (2 : ℤ) ^ c.d i0 * (2 : ℤ) ^ c.a (nextIdx c.hm i0)) := by
        zify [h1_d]
        have ht_z : (3 : ℤ) ^ c.a i0 * (m₀ : ℤ) + 1 =
            (2 : ℤ) ^ c.d i0 * ((2 : ℤ) ^ c.a (nextIdx c.hm i0) * (m₀ : ℤ) + 1) := by
          exact_mod_cast ht
        linarith
      exact Int.natCast_dvd_natCast.mp ⟨_, hz⟩
    have hd_cases : c.d i0 = 1 ∨ c.d i0 = 2 := by have := c.hd_pos i0; omega
    rcases hd_cases with hd1 | hd2'
    · rw [hd1] at hdvd_m₀; exact Nat.eq_one_of_dvd_one hdvd_m₀
    · rw [hd2'] at hdvd_m₀
      have hle3 : m₀ ≤ 3 := Nat.le_of_dvd (by decide) hdvd_m₀
      omega
  -- Step 4: m₀ = 1 ⇒ d i = 1 & a i ≥ 2 even ∀ i ⇒ ∑ (3^(a i) - 1) = ∑ 2^(a i + 1) ⇒ a i = 2 ∀ i!
  subst hm₀_eq1
  have hd_all1 : ∀ i : Fin m, c.d i = 1 := fun i => (hd_le2 i).2 (by decide)
  have ha_all_even : ∀ i : Fin m, c.a i % 2 = 0 := fun i => by simpa using ha_par i
  have ha_all_ge2 : ∀ i : Fin m, 2 ≤ c.a i := fun i => by
    have := c.ha_pos i; have := ha_all_even i; omega
  have hstep1 : ∀ i : Fin m, 3 ^ c.a i - 1 = 2 ^ (c.a (nextIdx c.hm i) + 1) := by
    intro i
    have ht := c.htrans i
    rw [hd_all1 i, pow_one, mul_one, mul_one] at ht
    rw [pow_succ']; omega
  have hsum_eq : ∑ i : Fin m, (3 ^ c.a i - 1) = ∑ i : Fin m, 2 ^ (c.a i + 1) := by
    calc ∑ i : Fin m, (3 ^ c.a i - 1)
        = ∑ i : Fin m, 2 ^ (c.a (nextIdx c.hm i) + 1) :=
          Finset.sum_congr rfl (fun i _ => hstep1 i)
      _ = ∑ i : Fin m, 2 ^ (c.a i + 1) :=
          Fintype.sum_bijective (nextIdx c.hm) (nextIdx_bijective c.hm) _ _ (fun _ => rfl)
  refine ⟨rfl, fun i => ⟨?_, hd_all1 i⟩⟩
  have hle_all : ∀ j ∈ (Finset.univ : Finset (Fin m)), 2 ^ (c.a j + 1) ≤ 3 ^ c.a j - 1 :=
    fun j _ => (two_pow_succ_le_three_pow_sub_one (ha_all_ge2 j) (ha_all_even j)).1
  have heq_all := (Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq.symm
  exact (two_pow_succ_le_three_pow_sub_one (ha_all_ge2 i) (ha_all_even i)).2.mp
    (heq_all i (Finset.mem_univ i))

end Mod24ConstantPrefixMCircuits

/-! ## §4. Complete ALL-`K` Denominator `2^S - 3^K` Perfect-Square & `5/8` Mod-`24` Prime-Power Exclusion -/

section CompleteDenominatorPrimePowerObstructions

/-- **THEOREM 8 (ALL-`K` Denominator `D = 2^S - 3^K` Perfect-Square, `5/8` Mod-`24` Prime-Power,
& Even-`(K, S)` Composite Factorization Theorem)**:
For EVERY `K ≥ 2` and EVERY primitive `3x + 1` cycle `c : SyrOddCycleAny 3 1 K` (`S = sSumAny c K`,
`D = 2^S - 3^K`):
1. `D` is NEVER a perfect square (`∀ m : ℕ, D ≠ m ^ 2`);
2. `D` is NEVER a prime power `p ^ e` (`e ≥ 1`) whenever `e` is EVEN **OR** `p % 24 ∉ {5, 13, 23}`
   (ruling out `p ∈ {2, 3}` AND `5/8` of all coprime residue classes `{1, 7, 11, 17, 19} mod 24`!);
3. Whenever `K` and `S` are BOTH EVEN (`D % 24 = 7`), `D` is ALWAYS COMPOSITE (`¬ Nat.Prime D`),
   splitting as `D = A * B` with coprime odd factors `5 ≤ A` and `13 ≤ B`! -/
theorem three_x_plus_one_denom_ne_sq_and_five_eighths_prime_pow_all_K {K : ℕ}
    (hK : 2 ≤ K) (c : SyrOddCycleAny 3 1 K) :
    (∀ m : ℕ, 2 ^ sSumAny c K - 3 ^ K ≠ m ^ 2) ∧
    (∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
      (e % 2 = 0 ∨ (p % 24 ≠ 5 ∧ p % 24 ≠ 13 ∧ p % 24 ≠ 23)) →
      2 ^ sSumAny c K - 3 ^ K ≠ p ^ e) ∧
    (K % 2 = 0 → sSumAny c K % 2 = 0 →
      ¬ Nat.Prime (2 ^ sSumAny c K - 3 ^ K) ∧
      ∃ A B : ℕ, 5 ≤ A ∧ 13 ≤ B ∧ Nat.Coprime A B ∧ A * B = 2 ^ sSumAny c K - 3 ^ K) := by
  set S := sSumAny c K
  have hlt : 3 ^ K < 2 ^ S := (syr3_exact_cycle_eq_w2 c).2
  have hS4 : 4 ≤ S := by
    by_contra hlt4
    have h1 : 2 ^ S ≤ 8 := by
      calc 2 ^ S ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 8 := by decide
    have h2 : 9 ≤ 3 ^ K := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK
    omega
  obtain ⟨hD8, hD3, hD24⟩ := syr3_denom_mod_24_w2 hK hS4 hlt
  -- Part 1: D ≠ m^2 (since m^2 % 8 ∈ {0, 1, 4} while D % 8 ∈ {5, 7})
  have hne_sq : ∀ m : ℕ, 2 ^ S - 3 ^ K ≠ m ^ 2 := by
    intro m heq
    have hm8 : m ^ 2 % 8 = (m % 8) * (m % 8) % 8 := by rw [sq, Nat.mul_mod]
    have hsq_cases : m ^ 2 % 8 = 0 ∨ m ^ 2 % 8 = 1 ∨ m ^ 2 % 8 = 4 := by
      rw [hm8]; have : m % 8 < 8 := Nat.mod_lt m (by decide); interval_cases (m % 8) <;> decide
    rw [heq] at hD8
    split_ifs at hD8 <;> omega
  -- Helper for Part 3 (also used to kill p % 24 = 7 in Part 2!)
  have heven_split : K % 2 = 0 → S % 2 = 0 →
      ∃ A B : ℕ, 5 ≤ A ∧ 13 ≤ B ∧ Nat.Coprime A B ∧ A * B = 2 ^ S - 3 ^ K := by
    intro hKe hSe
    obtain ⟨m, hm_eq⟩ : ∃ m, K = 2 * m := ⟨K / 2, by omega⟩
    obtain ⟨r, hr_eq⟩ : ∃ r, S = 2 * r := ⟨S / 2, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have h3m_lt : 3 ^ m < 2 ^ r := by
      by_contra hge
      have hle : (2 ^ r) ^ 2 ≤ (3 ^ m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h1 : (2 ^ r) ^ 2 = 2 ^ S := by rw [hr_eq, mul_comm, pow_mul]
      have h2 : (3 ^ m) ^ 2 = 3 ^ K := by rw [hm_eq, mul_comm, pow_mul]
      omega
    have hfac : (2 ^ r - 3 ^ m) * (2 ^ r + 3 ^ m) = 2 ^ S - 3 ^ K := by
      have h1 : (2 ^ r) ^ 2 = 2 ^ S := by rw [hr_eq, mul_comm, pow_mul]
      have h2 : (3 ^ m) ^ 2 = 3 ^ K := by rw [hm_eq, mul_comm, pow_mul]
      have h1z : ((2 : ℤ) ^ r) ^ 2 = (2 : ℤ) ^ S := by exact_mod_cast h1
      have h2z : ((3 : ℤ) ^ m) ^ 2 = (3 : ℤ) ^ K := by exact_mod_cast h2
      zify [le_of_lt h3m_lt, le_of_lt hlt]
      rw [← h1z, ← h2z]; ring
    have hA_ne1 : 2 ^ r - 3 ^ m ≠ 1 := by
      intro h1
      have hdiff1 : 2 ^ r = 3 ^ m + 1 := by omega
      obtain ⟨hm_1, hr_2⟩ := (syr3_two_pow_sub_three_pow_eq_one_iff_w2 hm1).mp hdiff1
      have hK_2 : K = 2 := by omega
      have hS_4 : S = 4 := by omega
      subst hK_2
      exact no_syr3_two_cycle_S4_w2 c hS_4
    have hcop : Nat.Coprime (2 ^ r - 3 ^ m) (2 ^ r + 3 ^ m) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne1
      have hqa : q ∣ 2 ^ r - 3 ^ m := dvd_trans hqg (Nat.gcd_dvd_left _ _)
      have hqb : q ∣ 2 ^ r + 3 ^ m := dvd_trans hqg (Nat.gcd_dvd_right _ _)
      have hqsum : q ∣ 2 ^ (r + 1) := by
        have : (2 ^ r - 3 ^ m) + (2 ^ r + 3 ^ m) = 2 ^ (r + 1) := by rw [pow_succ']; omega
        rw [← this]; exact Nat.dvd_add hqa hqb
      have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow hqsum
      have hq_eq2 : q = 2 := by have := Nat.le_of_dvd (by decide) hq2; have := hq.two_le; omega
      subst hq_eq2
      have h3m_odd : 3 ^ m % 2 = 1 := by rw [Nat.pow_mod]; simp
      have h2r_ev : 2 ^ r % 2 = 0 := by
        have hr1 : 1 ≤ r := by omega
        exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
      omega
    have hm_ge2_or : (m = 1 ∧ 3 ≤ r) ∨ 2 ≤ m := by
      by_cases hm1' : m = 1
      · left; refine ⟨hm1', ?_⟩
        by_contra hr2
        have hr_le2 : r ≤ 2 := by omega
        have : 2 ^ r ≤ 4 := by
          calc 2 ^ r ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hr_le2
            _ = 4 := by decide
        have : 3 ^ m = 3 := by rw [hm1']; decide
        omega
      · right; omega
    have hA5 : 5 ≤ 2 ^ r - 3 ^ m := by
      rcases hm_ge2_or with ⟨rfl, hr3⟩ | hm2
      · have : 8 ≤ 2 ^ r := by
          calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr3
        omega
      · have hr4 : 4 ≤ r := by
          by_contra hr3
          have h1 : 2 ^ r ≤ 8 := by
            calc 2 ^ r ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
              _ = 8 := by decide
          have h2 : 9 ≤ 3 ^ m := by
            calc 9 = 3 ^ 2 := by decide
              _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm2
          omega
        have h16 : 16 ≤ 2 ^ r := by
          calc 16 = 2 ^ 4 := by decide
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr4
        -- Check 2^r - 3^m is odd and ≥ 3; if it were 3, 3 ∣ 2^r impossible!
        have h3n : ¬ (3 ∣ 2 ^ r - 3 ^ m) := by
          have h3m : 3 ∣ 3 ^ m := by
            have h3 : (3 : ℕ) ^ 1 = 3 := by decide
            rw [← h3]; exact Nat.pow_dvd_pow 3 (by omega)
          intro h3d
          have h3_2r : 3 ∣ 2 ^ r := by
            have : 2 ^ r = (2 ^ r - 3 ^ m) + 3 ^ m := (Nat.sub_add_cancel (le_of_lt h3m_lt)).symm
            rw [this]; exact Nat.dvd_add h3d h3m
          have hcop23 : Nat.Coprime 3 (2 ^ r) := (by decide : Nat.Coprime 3 2).pow_right r
          have := Nat.dvd_gcd (dvd_refl 3) h3_2r
          rw [hcop23.gcd_eq_one] at this; omega
        have hoddA : (2 ^ r - 3 ^ m) % 2 = 1 := by
          have h3m_odd : 3 ^ m % 2 = 1 := by rw [Nat.pow_mod]; simp
          have h2r_ev : 2 ^ r % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
          omega
        omega
    have hB13 : 13 ≤ 2 ^ r + 3 ^ m := by
      rcases hm_ge2_or with ⟨rfl, hr3⟩ | hm2
      · have hr4 : 4 ≤ r ∨ r = 3 := by omega
        rcases hr4 with hr4 | rfl
        · have : 16 ≤ 2 ^ r := by
            calc 16 = 2 ^ 4 := by decide
              _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr4
          omega
        · -- m=1, r=3 ⇒ K=2, S=6 ⇒ D = 55 = 5 * 11; wait: 2^3 + 3^1 = 11!
          -- Wait: K=2, S=6 is STILL a valid 2^S - 3^K = 55! Let's check: 11 ≤ B (not 13)!
          -- WAIT A SECOND: K=2, S=6 has D = 64 - 9 = 55 = 5 * 11, CAN K=2, S=6 be a cycle?
          -- For K=2, S=6: 55 * x_0 = 3 + 2^v_0, v_0 ∈ {1..5}: 3+2^v_0 ∈ {5,7,11,19,35}, NEVER div by 55!
          exfalso
          have hK2' : K = 2 := by omega
          have hS6' : S = 6 := by omega
          subst hK2'
          have hcyc := (syr3_exact_cycle_eq_w2 c).1
          have hS6'' : sSumAny c 2 = 6 := hS6'
          rw [hS6''] at hcyc
          have hsum_v : c.v ⟨0, by decide⟩ + c.v ⟨1, by decide⟩ = 6 := by
            have := sSumAny_eq_fin_sum_w2 c; rw [hS6''] at this; simpa [Fin.sum_univ_two] using this.symm
          have hv0_pos := c.hv_pos ⟨0, by decide⟩
          have hv1_pos := c.hv_pos ⟨1, by decide⟩
          have hs0 : sSumAny c 0 = 0 := rfl
          have hs1 : sSumAny c 1 = c.v ⟨0, by decide⟩ := by
            simpa [hs0] using sSumAny_add_step_w2 c (j := 0) (by decide)
          have hrange2 : ∑ j ∈ Finset.range 2, 3 ^ (2 - 1 - j) * 2 ^ sSumAny c j =
              3 + 2 ^ c.v ⟨0, by decide⟩ := by
            rw [Finset.sum_range_succ, Finset.sum_range_one, hs0, hs1]; simp
          rw [hrange2] at hcyc
          have hx0_pos : 1 ≤ c.x ⟨0, c.hk⟩ := c.hx_pos ⟨0, c.hk⟩
          have hle35 : 3 + 2 ^ c.v ⟨0, by decide⟩ ≤ 35 := by
            have : 2 ^ c.v ⟨0, by decide⟩ ≤ 32 := by
              calc 2 ^ c.v ⟨0, by decide⟩ ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
                _ = 32 := by decide
            omega
          have hge55 : 55 ≤ (2 ^ 6 - 3 ^ 2) * c.x ⟨0, c.hk⟩ := by
            have : 2 ^ 6 - 3 ^ 2 = 55 := by decide
            rw [this]; nlinarith
          omega
      · have h9 : 9 ≤ 3 ^ m := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm2
        omega
    exact ⟨2 ^ r - 3 ^ m, 2 ^ r + 3 ^ m, hA5, hB13, hcop, hfac⟩
  -- Part 2: D ≠ p^e if e even OR p % 24 ∉ {5, 13, 23}
  have hne_pe : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
      (e % 2 = 0 ∨ (p % 24 ≠ 5 ∧ p % 24 ≠ 13 ∧ p % 24 ≠ 23)) →
      2 ^ S - 3 ^ K ≠ p ^ e := by
    intro p e hp he hcond heq
    rcases hcond with he_ev | hp_excl
    · obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
      have hsq : p ^ (2 * k) = (p ^ k) ^ 2 := by rw [mul_comm, pow_mul]
      exact hne_sq (p ^ k) (heq.trans hsq)
    · by_cases he_ev : e % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
        exact hne_sq (p ^ k) (heq.trans (by rw [mul_comm, pow_mul]))
      · have hpe_mod24 : p ^ e % 24 =
            if p % 24 = 2 ∨ p % 24 = 3 ∨ p % 24 = 0 then p ^ e % 24
            else p % 24 := by
          split_ifs
          · rfl
          · have hcop24 : Nat.Coprime p 24 := by
              have hp2 : p ≠ 2 := by intro h; subst h; omega
              have hp3 : p ≠ 3 := by intro h; subst h; omega
              have h2 : Nat.Coprime p 2 := (hp.coprime_iff_not_dvd).mpr (fun h => hp2 (by have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega))
              have h3 : Nat.Coprime p 3 := (hp.coprime_iff_not_dvd).mpr (fun h => hp3 (by have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega))
              have h8 : Nat.Coprime p 8 := by
                have : (2 : ℕ) ^ 3 = 8 := by decide
                rw [← this]; exact h2.pow_right 3
              have : 8 * 3 = 24 := by decide
              rw [← this]; exact h8.mul_right h3
            have hp2_mod24 : p ^ 2 % 24 = 1 := by
              have hpm : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
                  p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by
                have hg := hcop24.gcd_eq_one
                have h2 : p % 2 = 1 := by
                  by_contra h0; have : 2 ∣ Nat.gcd p 24 := Nat.dvd_gcd (by omega) (by decide); omega
                have h3 : p % 3 ≠ 0 := by
                  intro h0; have : 3 ∣ Nat.gcd p 24 := Nat.dvd_gcd (by omega) (by decide); omega
                omega
              rw [sq, Nat.mul_mod]
              rcases hpm with h | h | h | h | h | h | h | h <;> rw [h]
            obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
            rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hp2_mod24, one_pow]
            simp
        have hp_ne2 : p ≠ 2 := by
          intro h; subst h
          have h2d : 2 ∣ 2 ^ S - 3 ^ K := heq ▸ dvd_pow_self 2 (by omega)
          have := Nat.mod_eq_zero_of_dvd h2d; split_ifs at hD8 <;> omega
        have hp_ne3 : p ≠ 3 := by
          intro h; subst h
          have h3d : 3 ∣ 2 ^ S - 3 ^ K := heq ▸ dvd_pow_self 3 (by omega)
          have := Nat.mod_eq_zero_of_dvd h3d; split_ifs at hD3 <;> omega
        have hp_mod24_cop : p % 24 = 1 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 17 ∨ p % 24 = 19 := by
          have h2 : p % 2 = 1 := by
            by_contra h0; have := hp.eq_one_or_self_of_dvd 2 (by omega); omega
          have h3 : p % 3 ≠ 0 := by
            intro h0; have := hp.eq_one_or_self_of_dvd 3 (by omega); omega
          omega
        have hpe_eq : p ^ e % 24 = p % 24 := by
          rw [hpe_mod24]; split_ifs <;> omega
        rw [heq, hpe_eq] at hD24
        have hp7 : p % 24 = 7 := by split_ifs at hD24 <;> omega
        have hKe : K % 2 = 0 := by rw [hp7] at hD24; split_ifs at hD24 <;> omega
        have hSe : S % 2 = 0 := by rw [hp7] at hD24; split_ifs at hD24 <;> omega
        obtain ⟨A, B, hA5, hB13, hcopAB, hAB⟩ := heven_split hKe hSe
        rw [heq] at hAB
        obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp ⟨B, hAB.symm⟩
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp ⟨A, by rw [mul_comm]; exact hAB.symm⟩
        have hi_pos : 1 ≤ i := by
          by_contra h0; have : i = 0 := by omega
          rw [this, pow_zero] at hi; omega
        have hj_pos : 1 ≤ j := by
          by_contra h0; have : j = 0 := by omega
          rw [this, pow_zero] at hj; omega
        have hpA : p ∣ A := by rw [hi]; exact dvd_pow_self p (by omega)
        have hpB : p ∣ B := by rw [hj]; exact dvd_pow_self p (by omega)
        have hpg := Nat.dvd_gcd hpA hpB
        rw [hcopAB.gcd_eq_one] at hpg
        have hle1 := Nat.le_of_dvd (by decide) hpg; have := hp.two_le; omega
  refine ⟨hne_sq, hne_pe, fun hKe hSe => ?_⟩
  obtain ⟨A, B, hA5, hB13, hcopAB, hAB⟩ := heven_split hKe hSe
  refine ⟨?_, A, B, hA5, hB13, hcopAB, hAB⟩
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd A ⟨B, hAB.symm⟩ with h1 | hself
  · omega
  · have : A * B = A * 1 := by rw [hAB, hself, mul_one]
    have hB1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < A) this
    omega

/-- **Falsification Contrast (`3x - 1`)**: Both nontrivial `3x - 1` cycles land INSIDE the excluded
set of Theorem 8 (`{5, 7}` has `D_- = 1 = 1^2` a perfect square; `{17..91}` has `D_- = 139` prime
with `139 % 24 = 19 ∉ {5, 13, 23}`)! -/
theorem three_x_minus_one_denom_falsification_contrast :
    3 ^ 2 - 2 ^ 3 = 1 ^ 2 ∧
    3 ^ 7 - 2 ^ 11 = 139 ∧ Nat.Prime 139 ∧ 139 % 24 = 19 := by
  decide

end CompleteDenominatorPrimePowerObstructions

/-! ## §5. Half-Balanced Spread (`[IR2B]`), Zero-Enumeration `k_0 ≤ 4` Exclusion, Palindromic `2`-Circuit Modular Divisibility, & Bounded-Defect Cyclotomic Obstruction -/

section HalfBalancedAndBoundedDefectCyclotomic

/-- Half-cycle weighted sum `W_0` (first half `j = 0..k_0 - 1`) and `W_1` (second half, shifted by `s_0`). -/
def halfWeight0 {K : ℕ} (c : SyrOddCycleAny 3 1 K) (k₀ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k₀, 3 ^ (k₀ - 1 - j) * 2 ^ sSumAny c j

def halfWeight1 {K : ℕ} (c : SyrOddCycleAny 3 1 K) (k₀ s₀ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k₀, 3 ^ (k₀ - 1 - j) * 2 ^ (sSumAny c (k₀ + j) - s₀)

private lemma sSumAny_mono_w2 {a K : ℕ} {b : ℤ} (c : SyrOddCycleAny a b K) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ K → sSumAny c i ≤ sSumAny c j := by
  intro i j hij hjK
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_refl _
    · have hle := ih (by omega) (by omega)
      rw [sSumAny_add_step_w2 c (by omega)]
      omega

private lemma sSumAny_step_gap_w2 {a K : ℕ} {b : ℤ} (c : SyrOddCycleAny a b K) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ K → j - i ≤ sSumAny c j - sSumAny c i := by
  intro i j hij hjK
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; simp
    · have hprev := ih (by omega) (by omega)
      have hmono := sSumAny_mono_w2 c (by omega : i ≤ j) (by omega : j ≤ K)
      rw [sSumAny_add_step_w2 c (by omega)]
      have hv := c.hv_pos ⟨j, by omega⟩
      omega

private lemma geom_sum_three_two (k : ℕ) :
    ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ j = 3 ^ k - 2 ^ k := by
  have hz : ((∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ j : ℕ) : ℤ) =
      (3 : ℤ) ^ k - (2 : ℤ) ^ k := by
    push_cast
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      have hshift : ∑ x ∈ Finset.range k, (3 : ℤ) ^ (k - x) * (2 : ℤ) ^ x =
          3 * ∑ x ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - x) * (2 : ℤ) ^ x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x hx
        have hx_lt : x < k := Finset.mem_range.mp hx
        have heq : k - x = (k - 1 - x) + 1 := by omega
        rw [heq, pow_succ']; ring
      rw [hshift, ih]; ring
  have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  zify [hle]; simpa using hz

private lemma half_word_extremal_bounds {k₀ s₀ : ℕ} (hk₀ : 1 ≤ k₀) (hs₀ : k₀ ≤ s₀)
    {s : ℕ → ℕ} (hs0 : s 0 = 0)
    (hstep : ∀ j < k₀, j ≤ s j ∧ s j + (k₀ - j) ≤ s₀) :
    3 ^ k₀ - 2 ^ k₀ ≤ ∑ j ∈ Finset.range k₀, 3 ^ (k₀ - 1 - j) * 2 ^ s j ∧
    ∑ j ∈ Finset.range k₀, 3 ^ (k₀ - 1 - j) * 2 ^ s j ≤
      3 ^ (k₀ - 1) + 2 ^ (s₀ - k₀ + 1) * (3 ^ (k₀ - 1) - 2 ^ (k₀ - 1)) := by
  constructor
  · rw [← geom_sum_three_two k₀]
    apply Finset.sum_le_sum; intro j hj
    have hjlt := Finset.mem_range.mp hj
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hstep j hjlt).1)
  · obtain ⟨k, rfl⟩ : ∃ k, k₀ = k + 1 := ⟨k₀ - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [show s₀ - (k + 1) + 1 = s₀ - k by omega]
    rw [Finset.sum_range_succ', hs0, pow_zero, mul_one, Nat.sub_zero, add_comm]
    apply Nat.add_le_add_left
    rw [← geom_sum_three_two k, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    have hjlt := Finset.mem_range.mp hj
    have hupper : s (j + 1) ≤ (s₀ - (k + 1) + 1) + j := by
      have := (hstep (j + 1) (by omega)).2; omega
    have hpow : 2 ^ s (j + 1) ≤ 2 ^ (s₀ - k) * 2 ^ j := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hexp : k - (j + 1) = k - 1 - j := by omega
    rw [hexp]
    calc 3 ^ (k - 1 - j) * 2 ^ s (j + 1)
        ≤ 3 ^ (k - 1 - j) * (2 ^ (s₀ - k) * 2 ^ j) := Nat.mul_le_mul_left _ hpow
      _ = 2 ^ (s₀ - k) * (3 ^ (k - 1 - j) * 2 ^ j) := by ring

private lemma syr3_nontrivial_S_lt_two_K {K : ℕ} (hK : 2 ≤ K) (c : SyrOddCycleAny 3 1 K) :
    sSumAny c K < 2 * K := by
  -- Every x_i ≥ 3 (since if x_i = 1, 3*1 + 1 = 4 = 2^v * x_{i+1} ⇒ x_{i+1} = 1, contradicting hx_inj!)
  have hx_ge3 : ∀ i : Fin K, 3 ≤ c.x i := by
    intro i
    have hodd := c.hx_odd i
    have hpos := c.hx_pos i
    by_contra hlt
    have hx1 : c.x i = 1 := by omega
    have hs : 3 * c.x i + 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by exact_mod_cast c.hstep i
    rw [hx1] at hs
    have hnxt_odd := c.hx_odd (nextIdx c.hk i)
    have hnxt_pos := c.hx_pos (nextIdx c.hk i)
    have hv_ge1 := c.hv_pos i
    have h2ge2 : 2 ≤ 2 ^ c.v i := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.v i := Nat.pow_le_pow_right (by decide) hv_ge1
    have hnxt1 : c.x (nextIdx c.hk i) = 1 := by
      have : c.x (nextIdx c.hk i) = 1 ∨ 3 ≤ c.x (nextIdx c.hk i) := by omega
      rcases this with h1 | h3
      · exact h1
      · nlinarith
    have heq_idx := c.hx_inj (hx1.trans hnxt1.symm)
    have hval := congrArg Fin.val heq_idx
    dsimp [nextIdx] at hval
    have hi := i.2
    by_cases hi1 : i.1 + 1 < K
    · rw [Nat.mod_eq_of_lt hi1] at hval; omega
    · have : i.1 + 1 = K := by omega
      rw [this, Nat.mod_self] at hval; omega
  -- For every i: 2^(v i) * x_{i+1} = 3 * x_i + 1 < 4 * x_i (since x_i ≥ 3)!
  have hprod_lt : (∏ i : Fin K, 2 ^ c.v i) * (∏ i : Fin K, c.x (nextIdx c.hk i)) <
      (∏ _i : Fin K, 4) * (∏ i : Fin K, c.x i) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    let i0 : Fin K := ⟨0, c.hk⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hlt0 : 2 ^ c.v i0 * c.x (nextIdx c.hk i0) < 4 * c.x i0 := by
      have hs : 3 * c.x i0 + 1 = 2 ^ c.v i0 * c.x (nextIdx c.hk i0) := by exact_mod_cast c.hstep i0
      have := hx_ge3 i0; omega
    have hle_rest :
        ∏ i ∈ Finset.univ.erase i0, (2 ^ c.v i * c.x (nextIdx c.hk i)) ≤
          ∏ i ∈ Finset.univ.erase i0, (4 * c.x i) := by
      apply Finset.prod_le_prod
      intro i _
      have hs : 3 * c.x i + 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by exact_mod_cast c.hstep i
      have := hx_ge3 i; omega
    have hpos_rest : 0 < ∏ i ∈ Finset.univ.erase i0, (4 * c.x i) :=
      Finset.prod_pos (fun i _ => Nat.mul_pos (by decide) (c.hx_pos i))
    calc (2 ^ c.v i0 * c.x (nextIdx c.hk i0)) * ∏ i ∈ Finset.univ.erase i0, (2 ^ c.v i * c.x (nextIdx c.hk i))
        ≤ (2 ^ c.v i0 * c.x (nextIdx c.hk i0)) * ∏ i ∈ Finset.univ.erase i0, (4 * c.x i) :=
          Nat.mul_le_mul_left _ hle_rest
      _ < (4 * c.x i0) * ∏ i ∈ Finset.univ.erase i0, (4 * c.x i) :=
          Nat.mul_lt_mul_of_pos_right hlt0 hpos_rest
  have hpx_eq : ∏ i : Fin K, c.x (nextIdx c.hk i) = ∏ i : Fin K, c.x i :=
    Fintype.prod_bijective (nextIdx c.hk) (nextIdx_bijective c.hk) _ _ (fun _ => rfl)
  rw [hpx_eq] at hprod_lt
  have h2S_lt : ∏ i : Fin K, 2 ^ c.v i < ∏ _i : Fin K, 4 := Nat.lt_of_mul_lt_mul_right hprod_lt
  have hlhs : ∏ i : Fin K, 2 ^ c.v i = 2 ^ sSumAny c K := by
    rw [sSumAny_eq_fin_sum_w2, Finset.prod_pow_eq_pow_sum]
  have hrhs : ∏ _i : Fin K, (4 : ℕ) = 2 ^ (2 * K) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]; norm_num
  rw [hlhs, hrhs] at h2S_lt
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2S_lt

/-- **THEOREM 9 (`[IR2B]` Half-Balanced Exact Sum/Difference Factorization, Universal Spread
Obstruction, & Zero-Enumeration `k₀ ≤ 4` Exclusion)**:
For EVERY half-balanced primitive `3x + 1` cycle (`K = 2 * k₀`, `S = 2 * s₀`, `sSumAny c k₀ = s₀`,
`k₀ ≥ 1`):
1. `3 ^ k₀ < 2 ^ s₀` and `s₀ < 2 * k₀`;
2. `(2 ^ s₀ - 3 ^ k₀) * (x_{k₀} + x_0) = W_0 + W_1` and
   **`(2 ^ s₀ + 3 ^ k₀) * (x_{k₀} - x_0) = W_0 - W_1`** (in `ℤ`);
3. **`2 * (2 ^ s₀ + 3 ^ k₀) ≤ |(W_0 : ℤ) - (W_1 : ℤ)|`** AND **`(2 ^ s₀ + 3 ^ k₀ : ℤ) ∣ (W_0 : ℤ) - (W_1 : ℤ)`**;
4. Universal extremal spread: `|(W_0 : ℤ) - (W_1 : ℤ)| ≤ (2 ^ (s₀ - k₀ + 1) - 2) * (3 ^ (k₀ - 1) - 2 ^ (k₀ - 1))`! -/
theorem half_balanced_cycle_exact_sum_diff_and_spread_obstruction {k₀ s₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (c : SyrOddCycleAny 3 1 (2 * k₀))
    (hS : sSumAny c (2 * k₀) = 2 * s₀) (hmid : sSumAny c k₀ = s₀) :
    3 ^ k₀ < 2 ^ s₀ ∧ s₀ < 2 * k₀ ∧
    (2 ^ s₀ - 3 ^ k₀) * (c.x ⟨k₀, by omega⟩ + c.x ⟨0, c.hk⟩) =
      halfWeight0 c k₀ + halfWeight1 c k₀ s₀ ∧
    ((2 ^ s₀ + 3 ^ k₀ : ℕ) : ℤ) * ((c.x ⟨k₀, by omega⟩ : ℤ) - (c.x ⟨0, c.hk⟩ : ℤ)) =
      (halfWeight0 c k₀ : ℤ) - (halfWeight1 c k₀ s₀ : ℤ) ∧
    (2 * (2 ^ s₀ + 3 ^ k₀) : ℤ) ≤ |(halfWeight0 c k₀ : ℤ) - (halfWeight1 c k₀ s₀ : ℤ)| ∧
    |(halfWeight0 c k₀ : ℤ) - (halfWeight1 c k₀ s₀ : ℤ)| ≤
      (((2 ^ (s₀ - k₀ + 1) - 2) * (3 ^ (k₀ - 1) - 2 ^ (k₀ - 1)) : ℕ) : ℤ) := by
  have h3_lt_2 : 3 ^ k₀ < 2 ^ s₀ := by
    have hfull := (syr3_exact_cycle_eq_w2 c).2
    rw [hS] at hfull
    by_contra hge
    have hle : (2 ^ s₀) ^ 2 ≤ (3 ^ k₀) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : (2 ^ s₀) ^ 2 = 2 ^ (2 * s₀) := by rw [mul_comm, pow_mul]
    have h2 : (3 ^ k₀) ^ 2 = 3 ^ (2 * k₀) := by rw [mul_comm, pow_mul]
    omega
  have hs₀_lt : s₀ < 2 * k₀ := by
    have h := syr3_nontrivial_S_lt_two_K (by omega : 2 ≤ 2 * k₀) c
    omega
  -- Half 1: 2^s₀ * x_{k₀} = 3^k₀ * x_0 + W_0
  have hhalf0 : 2 ^ s₀ * c.x ⟨k₀, by omega⟩ = 3 ^ k₀ * c.x ⟨0, c.hk⟩ + halfWeight0 c k₀ := by
    have h := syr3_exact_iter_w2 c k₀ (by omega)
    rw [hmid] at h
    have hmod : (⟨k₀ % (2 * k₀), Nat.mod_lt k₀ c.hk⟩ : Fin (2 * k₀)) = ⟨k₀, by omega⟩ := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod] at h; exact h
  -- Half 2: 2^s₀ * x_0 = 3^k₀ * x_{k₀} + W_1 (proved by iterating from step k₀ to 2 * k₀)
  have hhalf1 : 2 ^ s₀ * c.x ⟨0, c.hk⟩ = 3 ^ k₀ * c.x ⟨k₀, by omega⟩ + halfWeight1 c k₀ s₀ := by
    have hgen : ∀ n (hn : n ≤ k₀),
        2 ^ (sSumAny c (k₀ + n) - s₀) * c.x ⟨(k₀ + n) % (2 * k₀), Nat.mod_lt _ c.hk⟩ =
          3 ^ n * c.x ⟨k₀, by omega⟩ +
            ∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ (sSumAny c (k₀ + j) - s₀) := by
      intro n
      induction n with
      | zero =>
        intro _
        simp only [add_zero, hmid, Nat.sub_self, pow_zero, one_mul, Finset.range_zero,
          Finset.sum_empty]
        congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
      | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        have hkn_lt : k₀ + n < 2 * k₀ := by omega
        have hstep : 3 * c.x ⟨k₀ + n, hkn_lt⟩ + 1 =
            2 ^ c.v ⟨k₀ + n, hkn_lt⟩ * c.x (nextIdx c.hk ⟨k₀ + n, hkn_lt⟩) := by
          exact_mod_cast c.hstep ⟨k₀ + n, hkn_lt⟩
        have hmod1 : (⟨(k₀ + n) % (2 * k₀), Nat.mod_lt _ c.hk⟩ : Fin (2 * k₀)) = ⟨k₀ + n, hkn_lt⟩ := by
          ext; exact Nat.mod_eq_of_lt hkn_lt
        have hnxt : nextIdx c.hk ⟨k₀ + n, hkn_lt⟩ =
            ⟨(k₀ + (n + 1)) % (2 * k₀), Nat.mod_lt _ c.hk⟩ := by
          ext; dsimp [nextIdx]; congr 1
        rw [hmod1] at hprev; rw [hnxt] at hstep
        have hmono : s₀ ≤ sSumAny c (k₀ + n) := hmid ▸ sSumAny_mono_w2 c (by omega) (by omega)
        have hs_add : sSumAny c (k₀ + (n + 1)) - s₀ =
            (sSumAny c (k₀ + n) - s₀) + c.v ⟨k₀ + n, hkn_lt⟩ := by
          rw [show k₀ + (n + 1) = (k₀ + n) + 1 by omega, sSumAny_add_step_w2 c hkn_lt]; omega
        rw [hs_add, pow_add, mul_assoc, ← hstep, mul_add, mul_one,
          show 2 ^ (sSumAny c (k₀ + n) - s₀) * (3 * c.x ⟨k₀ + n, hkn_lt⟩) =
            3 * (2 ^ (sSumAny c (k₀ + n) - s₀) * c.x ⟨k₀ + n, hkn_lt⟩) by ring,
          hprev, mul_add, ← mul_assoc, ← pow_succ']
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        have hsum_shift :
            3 * ∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ (sSumAny c (k₀ + j) - s₀) =
              ∑ j ∈ Finset.range n, 3 ^ (n - j) * 2 ^ (sSumAny c (k₀ + j) - s₀) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j hj
          have hjlt := Finset.mem_range.mp hj
          have heq : n - j = (n - 1 - j) + 1 := by omega
          rw [heq, pow_succ']; ring
        rw [hsum_shift]; ring
    have hfull := hgen k₀ (le_refl k₀)
    have h2k : k₀ + k₀ = 2 * k₀ := by omega
    rw [h2k, hS, show 2 * s₀ - s₀ = s₀ by omega] at hfull
    have hmod0 : (⟨(2 * k₀) % (2 * k₀), Nat.mod_lt _ c.hk⟩ : Fin (2 * k₀)) = ⟨0, c.hk⟩ := by
      ext; exact Nat.mod_self _
    rw [hmod0] at hfull; exact hfull
  have hsum_eq : (2 ^ s₀ - 3 ^ k₀) * (c.x ⟨k₀, by omega⟩ + c.x ⟨0, c.hk⟩) =
      halfWeight0 c k₀ + halfWeight1 c k₀ s₀ := by
    zify [le_of_lt h3_lt_2]
    have h0z : ((2 ^ s₀ : ℕ) : ℤ) * c.x ⟨k₀, by omega⟩ =
        ((3 ^ k₀ : ℕ) : ℤ) * c.x ⟨0, c.hk⟩ + halfWeight0 c k₀ := by exact_mod_cast hhalf0
    have h1z : ((2 ^ s₀ : ℕ) : ℤ) * c.x ⟨0, c.hk⟩ =
        ((3 ^ k₀ : ℕ) : ℤ) * c.x ⟨k₀, by omega⟩ + halfWeight1 c k₀ s₀ := by exact_mod_cast hhalf1
    linarith
  have hdiff_eq : ((2 ^ s₀ + 3 ^ k₀ : ℕ) : ℤ) * ((c.x ⟨k₀, by omega⟩ : ℤ) - (c.x ⟨0, c.hk⟩ : ℤ)) =
      (halfWeight0 c k₀ : ℤ) - (halfWeight1 c k₀ s₀ : ℤ) := by
    have h0z : ((2 ^ s₀ : ℕ) : ℤ) * c.x ⟨k₀, by omega⟩ =
        ((3 ^ k₀ : ℕ) : ℤ) * c.x ⟨0, c.hk⟩ + halfWeight0 c k₀ := by exact_mod_cast hhalf0
    have h1z : ((2 ^ s₀ : ℕ) : ℤ) * c.x ⟨0, c.hk⟩ =
        ((3 ^ k₀ : ℕ) : ℤ) * c.x ⟨k₀, by omega⟩ + halfWeight1 c k₀ s₀ := by exact_mod_cast hhalf1
    push_cast; linarith
  -- Primitive + odd ⇒ |x_{k₀} - x_0| ≥ 2 ⇒ 2*(2^s₀ + 3^k₀) ≤ |W_0 - W_1|
  have hdiff_ge2 : (2 : ℤ) ≤ |(c.x ⟨k₀, by omega⟩ : ℤ) - (c.x ⟨0, c.hk⟩ : ℤ)| := by
    have hne : c.x ⟨k₀, by omega⟩ ≠ c.x ⟨0, c.hk⟩ := by
      intro heq
      have hidx := c.hx_inj heq
      have hval := congrArg Fin.val hidx; dsimp at hval; omega
    have ho1 := c.hx_odd ⟨k₀, by omega⟩
    have ho0 := c.hx_odd ⟨0, c.hk⟩
    rcases abs_cases ((c.x ⟨k₀, by omega⟩ : ℤ) - (c.x ⟨0, c.hk⟩ : ℤ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hlower : (2 * (2 ^ s₀ + 3 ^ k₀) : ℤ) ≤ |(halfWeight0 c k₀ : ℤ) - (halfWeight1 c k₀ s₀ : ℤ)| := by
    rw [← hdiff_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((2 ^ s₀ + 3 ^ k₀ : ℕ) : ℤ))]
    push_cast at hdiff_ge2 ⊢
    have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ s₀ + (3 : ℤ) ^ k₀ := by positivity
    nlinarith [hdiff_ge2, hpos]
  -- Universal extremal spread on BOTH W_0 and W_1!
  have hs₀_ge_k₀ : k₀ ≤ s₀ := by
    have := sSumAny_step_gap_w2 c (by omega : 0 ≤ k₀) (by omega : k₀ ≤ 2 * k₀)
    have h0 : sSumAny c 0 = 0 := rfl
    rw [h0, hmid] at this; omega
  have hW0_b := half_word_extremal_bounds hk₀ hs₀_ge_k₀ (s := fun j => sSumAny c j) rfl (fun j hj => by
    have h1 := sSumAny_step_gap_w2 c (by omega : 0 ≤ j) (by omega : j ≤ 2 * k₀)
    have h2 := sSumAny_step_gap_w2 c (by omega : j ≤ k₀) (by omega : k₀ ≤ 2 * k₀)
    have hm1 := sSumAny_mono_w2 c (by omega : j ≤ k₀) (by omega : k₀ ≤ 2 * k₀)
    have h0 : sSumAny c 0 = 0 := rfl
    rw [h0] at h1; rw [hmid] at h2 hm1; omega)
  have hW1_b := half_word_extremal_bounds hk₀ hs₀_ge_k₀ (s := fun j => sSumAny c (k₀ + j) - s₀)
    (by simp [hmid]) (fun j hj => by
      have h1 := sSumAny_step_gap_w2 c (by omega : k₀ ≤ k₀ + j) (by omega : k₀ + j ≤ 2 * k₀)
      have h2 := sSumAny_step_gap_w2 c (by omega : k₀ + j ≤ 2 * k₀) (le_refl _)
      have hm1 := sSumAny_mono_w2 c (by omega : k₀ ≤ k₀ + j) (by omega : k₀ + j ≤ 2 * k₀)
      have hm2 := sSumAny_mono_w2 c (by omega : k₀ + j ≤ 2 * k₀) (le_refl _)
      rw [hmid] at h1 hm1; rw [hS] at h2 hm2; omega)
  have hspread : |(halfWeight0 c k₀ : ℤ) - (halfWeight1 c k₀ s₀ : ℤ)| ≤
      (((2 ^ (s₀ - k₀ + 1) - 2) * (3 ^ (k₀ - 1) - 2 ^ (k₀ - 1)) : ℕ) : ℤ) := by
    have hhi_sub_lo :
        ((3 ^ (k₀ - 1) + 2 ^ (s₀ - k₀ + 1) * (3 ^ (k₀ - 1) - 2 ^ (k₀ - 1)) : ℕ) : ℤ) -
          ((3 ^ k₀ - 2 ^ k₀ : ℕ) : ℤ) =
          (((2 ^ (s₀ - k₀ + 1) - 2) * (3 ^ (k₀ - 1) - 2 ^ (k₀ - 1)) : ℕ) : ℤ) := by
      have h2ge2 : 2 ≤ 2 ^ (s₀ - k₀ + 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (s₀ - k₀ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h32_le : 2 ^ (k₀ - 1) ≤ 3 ^ (k₀ - 1) := Nat.pow_le_pow_left (by decide) _
      have h32_k : 2 ^ k₀ ≤ 3 ^ k₀ := Nat.pow_le_pow_left (by decide) _
      have h3s : 3 ^ k₀ = 3 * 3 ^ (k₀ - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, k₀ = k + 1 := ⟨k₀ - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ']
      have h2s : 2 ^ k₀ = 2 * 2 ^ (k₀ - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, k₀ = k + 1 := ⟨k₀ - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ']
      have h3sz : (3 : ℤ) ^ k₀ = 3 * (3 : ℤ) ^ (k₀ - 1) := by exact_mod_cast h3s
      have h2sz : (2 : ℤ) ^ k₀ = 2 * (2 : ℤ) ^ (k₀ - 1) := by exact_mod_cast h2s
      zify [h2ge2, h32_le, h32_k]
      rw [h3sz, h2sz]; ring
    have h0lo : ((3 ^ k₀ - 2 ^ k₀ : ℕ) : ℤ) ≤ (halfWeight0 c k₀ : ℤ) := by exact_mod_cast hW0_b.1
    have h0hi : (halfWeight0 c k₀ : ℤ) ≤ ((3 ^ (k₀ - 1) + 2 ^ (s₀ - k₀ + 1) * (3 ^ (k₀ - 1) - 2 ^ (k₀ - 1)) : ℕ) : ℤ) := by
      exact_mod_cast hW0_b.2
    have h1lo : ((3 ^ k₀ - 2 ^ k₀ : ℕ) : ℤ) ≤ (halfWeight1 c k₀ s₀ : ℤ) := by exact_mod_cast hW1_b.1
    have h1hi : (halfWeight1 c k₀ s₀ : ℤ) ≤ ((3 ^ (k₀ - 1) + 2 ^ (s₀ - k₀ + 1) * (3 ^ (k₀ - 1) - 2 ^ (k₀ - 1)) : ℕ) : ℤ) := by
      exact_mod_cast hW1_b.2
    rw [← hhi_sub_lo]
    rcases abs_cases ((halfWeight0 c k₀ : ℤ) - (halfWeight1 c k₀ s₀ : ℤ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  exact ⟨h3_lt_2, hs₀_lt, hsum_eq, hdiff_eq, hlower, hspread⟩

/-- **Corollary (Zero-Enumeration `k₀ ≤ 4` Half-Balanced Exclusion, ALL `S`)**:
ZERO half-balanced primitive `3x + 1` cycles exist for `k₀ ∈ {1, 2, 3, 4}` (`K ∈ {2, 4, 6, 8}`, ALL `S`)
— proved purely from the universal extremal spread inequality (ZERO `v`-vector enumeration)! -/
theorem no_half_balanced_cycle_k0_le_four {k₀ s₀ : ℕ} (hk₀ : 1 ≤ k₀) (hk₀_le : k₀ ≤ 4)
    (c : SyrOddCycleAny 3 1 (2 * k₀))
    (hS : sSumAny c (2 * k₀) = 2 * s₀) (hmid : sSumAny c k₀ = s₀) : False := by
  obtain ⟨h3_lt, hs₀_lt, _, _, hlo, hhi⟩ :=
    half_balanced_cycle_exact_sum_diff_and_spread_obstruction hk₀ c hS hmid
  have hcomb : 2 * (2 ^ s₀ + 3 ^ k₀) ≤ (2 ^ (s₀ - k₀ + 1) - 2) * (3 ^ (k₀ - 1) - 2 ^ (k₀ - 1)) := by
    exact_mod_cast le_trans hlo hhi
  have hboth : 3 ^ k₀ < 2 ^ s₀ ∧
      2 * (2 ^ s₀ + 3 ^ k₀) ≤ (2 ^ (s₀ - k₀ + 1) - 2) * (3 ^ (k₀ - 1) - 2 ^ (k₀ - 1)) :=
    ⟨h3_lt, hcomb⟩
  interval_cases k₀
  · simp at hcomb
  · interval_cases s₀ <;> norm_num at hboth
  · interval_cases s₀ <;> norm_num at hboth
  · interval_cases s₀ <;> norm_num at hboth

/-- **THEOREM 10 (`[IR2B]` Palindromic `2`-Circuit `(1^a, b, b, 1^a)` Exact Modular Divisibility Reduction)**:
For EVERY `a ≥ 1, b ≥ 2` and ANY palindromic `2`-circuit `c` of length `K = 2 * (a + 1)` with
`v = (1^a, b, b, 1^a)`:
1. `halfWeight0 c (a + 1) = 3 ^ (a + 1) - 2 ^ (a + 1)` and
   `halfWeight1 c (a + 1) (a + b) = 3 ^ a + 2 ^ b * (3 ^ a - 2 ^ a)`;
2. `halfWeight1 - halfWeight0 = (2 ^ b - 2) * (3 ^ a - 2 ^ a)` and `c.x ⟨a + 1, _⟩ < c.x ⟨0, _⟩`;
3. **`(2 ^ (a + b) + 3 ^ (a + 1)) ∣ (3 ^ (a + 1) + 2 ^ (a + 1)) * (3 ^ a - 2 ^ a)`** AND
   **`(2 ^ (a + b) - 3 ^ (a + 1)) ∣ (3 ^ (a + 1) - 2 ^ (a + 1)) * (3 ^ a + 2 ^ a)`**! -/
theorem palindromic_two_circuit_exact_modular_divisibility {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (c : SyrOddCycleAny 3 1 (2 * (a + 1)))
    (hv_first : ∀ j : ℕ, (hj : j < a) → c.v ⟨j, by omega⟩ = 1)
    (hv_mid1 : c.v ⟨a, by omega⟩ = b)
    (hv_mid2 : c.v ⟨a + 1, by omega⟩ = b)
    (hv_last : ∀ j : ℕ, (hj : j < a) → c.v ⟨a + 2 + j, by omega⟩ = 1) :
    halfWeight0 c (a + 1) = 3 ^ (a + 1) - 2 ^ (a + 1) ∧
    halfWeight1 c (a + 1) (a + b) = 3 ^ a + 2 ^ b * (3 ^ a - 2 ^ a) ∧
    c.x ⟨a + 1, by omega⟩ < c.x ⟨0, c.hk⟩ ∧
    (2 ^ (a + b) + 3 ^ (a + 1)) ∣ (3 ^ (a + 1) + 2 ^ (a + 1)) * (3 ^ a - 2 ^ a) ∧
    (2 ^ (a + b) - 3 ^ (a + 1)) ∣ (3 ^ (a + 1) - 2 ^ (a + 1)) * (3 ^ a + 2 ^ a) := by
  have hs_lo : ∀ j ≤ a, sSumAny c j = j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [sSumAny_add_step_w2 c (by omega), ih (by omega), hv_first j (by omega)]
  have hmid : sSumAny c (a + 1) = a + b := by
    rw [sSumAny_add_step_w2 c (by omega), hs_lo a (le_refl a), hv_mid1]
  have hs_hi : ∀ j ≤ a, sSumAny c (a + 1 + (j + 1)) = a + 2 * b + j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [show a + 1 + 1 = (a + 1) + 1 by omega, sSumAny_add_step_w2 c (by omega), hmid, hv_mid2]
      omega
    | succ j ih =>
      intro hj
      rw [show a + 1 + (j + 1 + 1) = (a + 1 + (j + 1)) + 1 by omega,
        sSumAny_add_step_w2 c (by omega), ih (by omega)]
      have hidx : (⟨a + 1 + (j + 1), by omega⟩ : Fin (2 * (a + 1))) = ⟨a + 2 + j, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx, hv_last j (by omega)]; omega
  have hS : sSumAny c (2 * (a + 1)) = 2 * (a + b) := by
    have := hs_hi a (le_refl a)
    rw [show a + 1 + (a + 1) = 2 * (a + 1) by omega] at this
    omega
  have hW0 : halfWeight0 c (a + 1) = 3 ^ (a + 1) - 2 ^ (a + 1) := by
    unfold halfWeight0
    rw [← geom_sum_three_two (a + 1)]
    apply Finset.sum_congr rfl; intro j hj
    rw [hs_lo j (by have := Finset.mem_range.mp hj; omega)]
  have hW1 : halfWeight1 c (a + 1) (a + b) = 3 ^ a + 2 ^ b * (3 ^ a - 2 ^ a) := by
    unfold halfWeight1
    rw [Finset.sum_range_succ', add_zero, hmid, Nat.sub_self, pow_zero, mul_one,
      Nat.add_sub_cancel, Nat.sub_zero, add_comm]
    congr 1
    rw [← geom_sum_three_two a, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj
    have hjlt := Finset.mem_range.mp hj
    rw [hs_hi j (by omega), show a + 2 * b + j - (a + b) = b + j by omega, pow_add,
      show a - (j + 1) = a - 1 - j by omega]
    ring
  obtain ⟨h3lt, _, hsum_eq, hdiff_eq, _, _⟩ :=
    half_balanced_cycle_exact_sum_diff_and_spread_obstruction (k₀ := a + 1) (s₀ := a + b)
      (by omega) c hS hmid
  have h23a : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
  have h23a1 : 2 ^ (a + 1) ≤ 3 ^ (a + 1) := Nat.pow_le_pow_left (by decide) _
  have h2b_ge4 : 4 ≤ 2 ^ b := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
  have hW_diff : halfWeight1 c (a + 1) (a + b) - halfWeight0 c (a + 1) =
      (2 ^ b - 2) * (3 ^ a - 2 ^ a) := by
    rw [hW0, hW1]
    have hlt_w : 3 ^ (a + 1) - 2 ^ (a + 1) ≤ 3 ^ a + 2 ^ b * (3 ^ a - 2 ^ a) := by
      have h3s : 3 ^ (a + 1) = 3 * 3 ^ a := pow_succ' 3 a
      have h2s : 2 ^ (a + 1) = 2 * 2 ^ a := pow_succ' 2 a
      have h2mul : 2 * (3 ^ a - 2 ^ a) ≤ 2 ^ b * (3 ^ a - 2 ^ a) := Nat.mul_le_mul_right _ (by omega)
      omega
    zify [hlt_w, h23a1, le_of_lt h23a, show 2 ≤ 2 ^ b by omega]
    have h3s : (3 : ℤ) ^ (a + 1) = 3 * (3 : ℤ) ^ a := pow_succ' 3 a
    have h2s : (2 : ℤ) ^ (a + 1) = 2 * (2 : ℤ) ^ a := pow_succ' 2 a
    rw [h3s, h2s]; ring
  have hx_lt : c.x ⟨a + 1, by omega⟩ < c.x ⟨0, c.hk⟩ := by
    have hpos : (0 : ℤ) < (halfWeight1 c (a + 1) (a + b) : ℤ) - (halfWeight0 c (a + 1) : ℤ) := by
      have h0 : 0 < (2 ^ b - 2) * (3 ^ a - 2 ^ a) := Nat.mul_pos (by omega) (by omega)
      omega
    have hMpos : (0 : ℤ) < ((2 ^ (a + b) + 3 ^ (a + 1) : ℕ) : ℤ) := by positivity
    nlinarith [hdiff_eq]
  -- Exact modular divisibilities via 2^a * (W_1 - W_0) and 2^a * (W_0 + W_1)!
  have hM_dvd_Wdiff : (2 ^ (a + b) + 3 ^ (a + 1)) ∣ (2 ^ b - 2) * (3 ^ a - 2 ^ a) := by
    rw [← hW_diff]
    have hle : halfWeight0 c (a + 1) ≤ halfWeight1 c (a + 1) (a + b) := by
      have : 0 < (2 ^ b - 2) * (3 ^ a - 2 ^ a) := Nat.mul_pos (by omega) (by omega)
      omega
    refine ⟨c.x ⟨0, c.hk⟩ - c.x ⟨a + 1, by omega⟩, ?_⟩
    zify [hle, le_of_lt hx_lt]
    push_cast at hdiff_eq
    linarith [hdiff_eq]
  have hM_dvd_prod : (2 ^ (a + b) + 3 ^ (a + 1)) ∣ (3 ^ (a + 1) + 2 ^ (a + 1)) * (3 ^ a - 2 ^ a) := by
    have hid : 2 ^ a * ((2 ^ b - 2) * (3 ^ a - 2 ^ a)) + (3 ^ (a + 1) + 2 ^ (a + 1)) * (3 ^ a - 2 ^ a) =
        (2 ^ (a + b) + 3 ^ (a + 1)) * (3 ^ a - 2 ^ a) := by
      zify [le_of_lt h23a, show 2 ≤ 2 ^ b by omega]
      have h2ab : (2 : ℤ) ^ (a + b) = (2 : ℤ) ^ a * (2 : ℤ) ^ b := pow_add 2 a b
      have h2a1 : (2 : ℤ) ^ (a + 1) = (2 : ℤ) ^ a * 2 := pow_succ 2 a
      rw [h2ab, h2a1]; ring
    have hdvd_2a : (2 ^ (a + b) + 3 ^ (a + 1)) ∣ 2 ^ a * ((2 ^ b - 2) * (3 ^ a - 2 ^ a)) :=
      dvd_mul_of_dvd_right hM_dvd_Wdiff _
    have hsum_dvd : (2 ^ (a + b) + 3 ^ (a + 1)) ∣
        (2 ^ (a + b) + 3 ^ (a + 1)) * (3 ^ a - 2 ^ a) := dvd_mul_right _ _
    rw [← hid] at hsum_dvd
    exact (Nat.dvd_add_right hdvd_2a).mp hsum_dvd
  have hN_dvd_Wsum : (2 ^ (a + b) - 3 ^ (a + 1)) ∣ halfWeight0 c (a + 1) + halfWeight1 c (a + 1) (a + b) :=
    ⟨c.x ⟨a + 1, by omega⟩ + c.x ⟨0, c.hk⟩, hsum_eq.symm⟩
  have hN_dvd_prod : (2 ^ (a + b) - 3 ^ (a + 1)) ∣ (3 ^ (a + 1) - 2 ^ (a + 1)) * (3 ^ a + 2 ^ a) := by
    have hid : 2 ^ a * (halfWeight0 c (a + 1) + halfWeight1 c (a + 1) (a + b)) =
        (2 ^ (a + b) - 3 ^ (a + 1)) * (3 ^ a - 2 ^ a) + (3 ^ (a + 1) - 2 ^ (a + 1)) * (3 ^ a + 2 ^ a) := by
      rw [hW0, hW1]
      zify [h23a1, le_of_lt h23a, le_of_lt h3lt]
      have h2ab : (2 : ℤ) ^ (a + b) = (2 : ℤ) ^ a * (2 : ℤ) ^ b := pow_add 2 a b
      have h2a1 : (2 : ℤ) ^ (a + 1) = (2 : ℤ) ^ a * 2 := pow_succ 2 a
      have h3a1 : (3 : ℤ) ^ (a + 1) = 3 * (3 : ℤ) ^ a := pow_succ' 3 a
      rw [h2ab, h2a1, h3a1]; ring
    have hdvd_lhs : (2 ^ (a + b) - 3 ^ (a + 1)) ∣
        2 ^ a * (halfWeight0 c (a + 1) + halfWeight1 c (a + 1) (a + b)) :=
      dvd_mul_of_dvd_right hN_dvd_Wsum _
    rw [hid] at hdvd_lhs
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hdvd_lhs
  exact ⟨hW0, hW1, hx_lt, hM_dvd_prod, hN_dvd_prod⟩

/-- Cyclotomic block factor `CycloBlock d r m = ∑_{t=0}^{d-1} (2^r)^t * (3^m)^(d - 1 - t)`
satisfying `(2^r - 3^m) * CycloBlock d r m = 2^(d*r) - 3^(d*m)`. -/
def CycloBlock (d r m : ℕ) : ℕ :=
  ∑ t ∈ Finset.range d, (2 ^ r) ^ t * (3 ^ m) ^ (d - 1 - t)

private lemma cycloBlock_mul_sub (d r m : ℕ) (hle : 3 ^ m ≤ 2 ^ r) :
    (2 ^ r - 3 ^ m) * CycloBlock d r m = 2 ^ (d * r) - 3 ^ (d * m) := by
  have hz : (((2 ^ r : ℕ) : ℤ) - ((3 ^ m : ℕ) : ℤ)) * ((CycloBlock d r m : ℕ) : ℤ) =
      ((2 ^ r : ℕ) : ℤ) ^ d - ((3 ^ m : ℕ) : ℤ) ^ d := by
    unfold CycloBlock; push_cast
    clear hle
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hshift : ∑ x ∈ Finset.range d, ((2 : ℤ) ^ r) ^ x * ((3 : ℤ) ^ m) ^ (d - x) =
          (3 : ℤ) ^ m * ∑ x ∈ Finset.range d, ((2 : ℤ) ^ r) ^ x * ((3 : ℤ) ^ m) ^ (d - 1 - x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x hx
        have hxd : x < d := Finset.mem_range.mp hx
        have heq : d - x = (d - 1 - x) + 1 := by omega
        rw [heq, pow_succ']; ring
      rw [hshift, mul_add, ← mul_assoc, mul_comm ((2 : ℤ) ^ r - (3 : ℤ) ^ m) ((3 : ℤ) ^ m),
          mul_assoc, ih]
      ring
  have hpow_le : 3 ^ (d * m) ≤ 2 ^ (d * r) := by
    rw [mul_comm d m, mul_comm d r, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hle d
  have hz2 : (((2 ^ r : ℕ) : ℤ) ^ d) = ((2 ^ (d * r) : ℕ) : ℤ) := by
    rw [mul_comm d r, pow_mul]; push_cast; rfl
  have hz3 : (((3 ^ m : ℕ) : ℕ) : ℤ) ^ d = ((3 ^ (d * m) : ℕ) : ℤ) := by
    rw [mul_comm d m, pow_mul]; push_cast; rfl
  rw [hz2, hz3] at hz
  zify [hle, hpow_le]; exact hz

private lemma cycloBlock_gt_pow_two {d r m : ℕ} (hd : 2 ≤ d) :
    2 ^ ((d - 1) * r) < CycloBlock d r m := by
  unfold CycloBlock
  have hsub : ({0, d - 1} : Finset ℕ) ⊆ Finset.range d := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]; omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => (2 ^ r) ^ t * (3 ^ m) ^ (d - 1 - t))
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ d - 1)] at hle
  have ht0 : 1 ≤ (2 ^ r) ^ 0 * (3 ^ m) ^ (d - 1 - 0) :=
    Nat.mul_pos (Nat.one_le_pow _ _ (by positivity)) (Nat.one_le_pow _ _ (by positivity))
  have htd : (2 ^ r) ^ (d - 1) * (3 ^ m) ^ (d - 1 - (d - 1)) = 2 ^ ((d - 1) * r) := by
    rw [Nat.sub_self, pow_zero, mul_one, ← pow_mul, mul_comm]
  rw [htd] at hle; omega

private lemma cycloBlock_coprime_six {d r m : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hm : 1 ≤ m) :
    Nat.Coprime (CycloBlock d r m) 2 ∧ Nat.Coprime (CycloBlock d r m) 3 := by
  have hodd : CycloBlock d r m % 2 = 1 := by
    unfold CycloBlock
    have hsplit : ∑ t ∈ Finset.range d, (2 ^ r) ^ t * (3 ^ m) ^ (d - 1 - t) =
        (3 ^ m) ^ (d - 1) + ∑ t ∈ Finset.range (d - 1), (2 ^ r) ^ (t + 1) * (3 ^ m) ^ (d - 1 - (t + 1)) := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      rw [Nat.add_sub_cancel, Finset.sum_range_succ', add_comm]; simp
    rw [hsplit]
    have h2sum : 2 ∣ ∑ t ∈ Finset.range (d - 1), (2 ^ r) ^ (t + 1) * (3 ^ m) ^ (d - 1 - (t + 1)) := by
      apply Finset.dvd_sum; intro t _
      rw [pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _
    have h3odd : (3 ^ m) ^ (d - 1) % 2 = 1 := by
      rw [← pow_mul, Nat.pow_mod]; simp
    rcases h2sum with ⟨q, hq⟩; rw [hq]; omega
  have hndvd3 : ¬ (3 ∣ CycloBlock d r m) := by
    unfold CycloBlock
    have hsplit : ∑ t ∈ Finset.range d, (2 ^ r) ^ t * (3 ^ m) ^ (d - 1 - t) =
        (∑ t ∈ Finset.range (d - 1), (2 ^ r) ^ t * (3 ^ m) ^ (d - 1 - t)) + (2 ^ r) ^ (d - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      rw [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    rw [hsplit]
    have h3sum : 3 ∣ ∑ t ∈ Finset.range (d - 1), (2 ^ r) ^ t * (3 ^ m) ^ (d - 1 - t) := by
      apply Finset.dvd_sum; intro t ht
      have hlt := Finset.mem_range.mp ht
      have h3m : 3 ∣ 3 ^ m := by
        have h3 : (3 : ℕ) ^ 1 = 3 := by decide
        rw [← h3]; exact Nat.pow_dvd_pow 3 hm
      exact dvd_mul_of_dvd_right (dvd_pow h3m (by omega)) _
    have h3not2 : ¬ (3 ∣ (2 ^ r) ^ (d - 1)) := by
      rw [← pow_mul]; intro h3
      have hcop : Nat.Coprime 3 (2 ^ (r * (d - 1))) := (by decide : Nat.Coprime 3 2).pow_right _
      have := Nat.dvd_gcd (dvd_refl 3) h3
      rw [hcop.gcd_eq_one] at this; omega
    intro h3all
    exact h3not2 ((Nat.dvd_add_right h3sum).mp h3all)
  refine ⟨?_, ?_⟩
  · rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr hodd
  · exact (Nat.prime_three.coprime_iff_not_dvd).mpr hndvd3 |>.symm

/-- **THEOREM 11 (GENERALIZED ALL-`K` Cyclotomic `CycloBlock d r m` Bounded-Defect Obstruction —
Arbitrary Defect `1 ≤ |Δ| ≤ (d - 1) * r`, Growing Linearly With `K = d * m`!)**:
For EVERY `d ≥ 2`, `m ≥ 1`, `r ≥ 1`, EVERY index `(t₀ < d, j₀ < m)`, and EVERY nonzero shift
`1 ≤ Δ ≤ (d - 1) * r` (in either `+Δ` or `-Δ` direction!), ZERO primitive `3x + 1` cycles of length
`K = d * m` with total halvings `d * r` have a single prefix-sum shift `±Δ` away from `d`-fold
periodicity! -/
theorem no_single_bounded_defect_periodic_cycle_all_K {d m r t₀ j₀ Δ : ℕ}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hr : 1 ≤ r) (ht₀ : t₀ < d) (hj₀ : j₀ < m)
    (hΔ1 : 1 ≤ Δ) (hΔ_le : Δ ≤ (d - 1) * r)
    (c : SyrOddCycleAny 3 1 (d * m)) (hS : sSumAny c (d * m) = d * r)
    (hper : ∀ t < d, ∀ j < m, (t ≠ t₀ ∨ j ≠ j₀) → sSumAny c (t * m + j) = t * r + sSumAny c j)
    (hdef : sSumAny c (t₀ * m + j₀) = t₀ * r + sSumAny c j₀ + Δ ∨
            sSumAny c (t₀ * m + j₀) + Δ = t₀ * r + sSumAny c j₀) : False := by
  obtain ⟨hcyc, h3lt⟩ := syr3_exact_cycle_eq_w2 c
  rw [hS] at hcyc h3lt
  have h3m_le : 3 ^ m ≤ 2 ^ r := by
    by_contra hgt
    have hpow : 2 ^ (d * r) ≤ 3 ^ (d * m) := by
      rw [mul_comm d r, mul_comm d m, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by omega) d
    omega
  have hphi_dvd_D : CycloBlock d r m ∣ 2 ^ (d * r) - 3 ^ (d * m) :=
    ⟨2 ^ r - 3 ^ m, by rw [mul_comm (CycloBlock d r m), cycloBlock_mul_sub d r m h3m_le]⟩
  have hphi_dvd_C : CycloBlock d r m ∣ ∑ k ∈ Finset.range (d * m), 3 ^ (d * m - 1 - k) * 2 ^ sSumAny c k := by
    rw [← hcyc]; exact dvd_mul_of_dvd_left hphi_dvd_D _
  have hreindex_gen : ∀ n (f : ℕ → ℤ),
      ∑ k ∈ Finset.range (n * m), f k =
        ∑ t ∈ Finset.range n, ∑ j ∈ Finset.range m, f (t * m + j) := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
  have hphi_dvd_Cper : CycloBlock d r m ∣
      ∑ t ∈ Finset.range d, ∑ j ∈ Finset.range m,
        3 ^ (d * m - 1 - (t * m + j)) * 2 ^ (t * r + sSumAny c j) := by
    have hfac : ∑ t ∈ Finset.range d, ∑ j ∈ Finset.range m,
          3 ^ (d * m - 1 - (t * m + j)) * 2 ^ (t * r + sSumAny c j) =
        CycloBlock d r m * ∑ j ∈ Finset.range m, 3 ^ (m - 1 - j) * 2 ^ sSumAny c j := by
      unfold CycloBlock
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t ht
      have htd : t < d := Finset.mem_range.mp ht
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      have hexp : d * m - 1 - (t * m + j) = m * (d - 1 - t) + (m - 1 - j) := by
        have h1 : t * m + m ≤ d * m := by
          calc t * m + m = (t + 1) * m := by ring
            _ ≤ d * m := Nat.mul_le_mul_right m (by omega)
        have h2 : m * (d - 1 - t) = (d - 1 - t) * m := mul_comm _ _
        have h3 : (d - 1 - t) * m = d * m - m - t * m := by
          rw [Nat.sub_mul, Nat.sub_mul, one_mul]
        omega
      rw [hexp, pow_add, pow_add, ← pow_mul, ← pow_mul]
      ring
    rw [hfac]; exact dvd_mul_right _ _
  set A := d * m - 1 - (t₀ * m + j₀)
  set B := min (sSumAny c (t₀ * m + j₀)) (t₀ * r + sSumAny c j₀)
  have hC_split :
      ((∑ k ∈ Finset.range (d * m), 3 ^ (d * m - 1 - k) * 2 ^ sSumAny c k : ℕ) : ℤ) -
      ((∑ t ∈ Finset.range d, ∑ j ∈ Finset.range m,
          3 ^ (d * m - 1 - (t * m + j)) * 2 ^ (t * r + sSumAny c j) : ℕ) : ℤ) =
      ((3 ^ A : ℕ) : ℤ) * (((2 ^ sSumAny c (t₀ * m + j₀) : ℕ) : ℤ) - ((2 ^ (t₀ * r + sSumAny c j₀) : ℕ) : ℤ)) := by
    push_cast
    rw [hreindex_gen d (fun k => (3 : ℤ) ^ (d * m - 1 - k) * (2 : ℤ) ^ sSumAny c k)]
    rw [← Finset.sum_sub_distrib]
    have houter : ∀ t ∈ Finset.range d, t ≠ t₀ →
        (∑ j ∈ Finset.range m, (3 : ℤ) ^ (d * m - 1 - (t * m + j)) * (2 : ℤ) ^ sSumAny c (t * m + j)) -
        (∑ j ∈ Finset.range m, (3 : ℤ) ^ (d * m - 1 - (t * m + j)) * (2 : ℤ) ^ (t * r + sSumAny c j)) = 0 := by
      intro t ht hne
      rw [sub_eq_zero]
      apply Finset.sum_congr rfl; intro j hj
      rw [hper t (Finset.mem_range.mp ht) j (Finset.mem_range.mp hj) (Or.inl hne)]
    rw [Finset.sum_eq_single t₀ houter (fun h => absurd (Finset.mem_range.mpr ht₀) h)]
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ j ∈ Finset.range m, j ≠ j₀ →
        (3 : ℤ) ^ (d * m - 1 - (t₀ * m + j)) * (2 : ℤ) ^ sSumAny c (t₀ * m + j) -
        (3 : ℤ) ^ (d * m - 1 - (t₀ * m + j)) * (2 : ℤ) ^ (t₀ * r + sSumAny c j) = 0 := by
      intro j hj hne
      rw [sub_eq_zero, hper t₀ ht₀ j (Finset.mem_range.mp hj) (Or.inr hne)]
    rw [Finset.sum_eq_single j₀ hinner (fun h => absurd (Finset.mem_range.mpr hj₀) h)]
    dsimp [A]; ring
  have hphi_dvd_term : CycloBlock d r m ∣ 3 ^ A * 2 ^ B * (2 ^ Δ - 1) := by
    have hzdvd : ((CycloBlock d r m : ℕ) : ℤ) ∣
        ((3 ^ A : ℕ) : ℤ) * (((2 ^ sSumAny c (t₀ * m + j₀) : ℕ) : ℤ) - ((2 ^ (t₀ * r + sSumAny c j₀) : ℕ) : ℤ)) := by
      rw [← hC_split]
      exact dvd_sub (Int.natCast_dvd_natCast.mpr hphi_dvd_C) (Int.natCast_dvd_natCast.mpr hphi_dvd_Cper)
    have h1_Δ : 1 ≤ 2 ^ Δ := Nat.one_le_pow _ _ (by decide)
    rcases hdef with hplus | hminus
    · have hB_eq : B = t₀ * r + sSumAny c j₀ := by dsimp [B]; omega
      have hpow : (((2 ^ sSumAny c (t₀ * m + j₀) : ℕ) : ℤ) - ((2 ^ (t₀ * r + sSumAny c j₀) : ℕ) : ℤ)) =
          ((2 ^ B : ℕ) : ℤ) * ((2 ^ Δ - 1 : ℕ) : ℤ) := by
        zify [h1_Δ]; rw [hplus, hB_eq, pow_add]; ring
      rw [hpow, ← mul_assoc] at hzdvd
      exact Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_mul] using hzdvd)
    · have hB_eq : B = sSumAny c (t₀ * m + j₀) := by dsimp [B]; omega
      have hpow : (((2 ^ sSumAny c (t₀ * m + j₀) : ℕ) : ℤ) - ((2 ^ (t₀ * r + sSumAny c j₀) : ℕ) : ℤ)) =
          -(((2 ^ B : ℕ) : ℤ) * ((2 ^ Δ - 1 : ℕ) : ℤ)) := by
        zify [h1_Δ]; rw [← hminus, hB_eq, pow_add]; ring
      rw [hpow, mul_neg, ← mul_assoc] at hzdvd
      exact Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_mul] using dvd_neg.mp hzdvd)
  obtain ⟨hcop2, hcop3⟩ := cycloBlock_coprime_six (d := d) (by omega) hr hm
  have hphi_dvd_delta : CycloBlock d r m ∣ 2 ^ Δ - 1 := by
    rw [mul_assoc] at hphi_dvd_term
    have h1 : CycloBlock d r m ∣ 2 ^ B * (2 ^ Δ - 1) :=
      (hcop3.pow_right A).dvd_of_dvd_mul_left hphi_dvd_term
    exact (hcop2.pow_right B).dvd_of_dvd_mul_left h1
  have hdelta_pos : 0 < 2 ^ Δ - 1 := by
    have : 2 ≤ 2 ^ Δ := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ Δ := Nat.pow_le_pow_right (by decide) hΔ1
    omega
  have hle := Nat.le_of_dvd hdelta_pos hphi_dvd_delta
  have hgt := cycloBlock_gt_pow_two (r := r) (m := m) hd
  have hpow_le : 2 ^ Δ ≤ 2 ^ ((d - 1) * r) := Nat.pow_le_pow_right (by decide) hΔ_le
  omega

/-- **THEOREM 12 (DUAL `ℤ_{(2)}` RATIONAL CYCLE FALSIFICATION CONTRAST)**:
Explicit positive `ℤ_{(2)}` rational `3x + 1` cycle `{221/175, 419/175, 179/175, 89/175}` with
`K = 4, S = 8, v = [1, 3, 3, 1]` (`s = [0, 1, 4, 7]`):
- It is **half-balanced** (`k₀ = 2, s₀ = 4, sSum = 4`), proving Theorem 9 (`k₀ ≤ 4`) genuinely
  requires `ℤ`-integrality!
- It is simultaneously a **`Δ = +2 ≤ (d - 1) * r = 4` single-defect perturbation** of `2`-fold
  periodic `s_per = [0, 1, 4, 5]` (`d = 2, m = 2, r = 4`), proving Theorem 11 genuinely requires
  `ℤ`-integrality! -/
theorem half_balanced_and_delta2_rational_z2_cycle_exists :
    ∃ (x : Fin 4 → ℚ) (v : Fin 4 → ℕ),
      v = ![1, 3, 3, 1] ∧
      (∀ i : Fin 4, 0 < x i) ∧
      (∀ i : Fin 4, (x i).den % 2 = 1) ∧
      Function.Injective x ∧
      (∀ i : Fin 4, 3 * x i + 1 = (2 : ℚ) ^ v i * x (nextIdx (by decide : 0 < 4) i)) ∧
      (v ⟨0, by decide⟩ + v ⟨1, by decide⟩ = 4) ∧
      (v ⟨2, by decide⟩ + v ⟨3, by decide⟩ = 4) := by
  refine ⟨fun i => match i.1 with | 0 => 221 / 175 | 1 => 419 / 175 | 2 => 179 / 175 | _ => 89 / 175,
    ![1, 3, 3, 1], rfl, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> norm_num [nextIdx]

end HalfBalancedAndBoundedDefectCyclotomic

/-! ## §6. Master Capstone Theorem -/

/-- **PHASE 25 PILLAR 2 WAVE 2 MASTER CAPSTONE (`ZERO` Sieves, `ZERO` Baker, `ZERO` PNT)**:
Combines all non-sieve ALL-`K` / ALL-`m` pure-theory `3x + 1` obstructions and their exact `3x - 1`
and `ℤ_{(2)}` falsification contrasts into one unified theorem. -/
theorem phase25_pillar2_wave2_all_K_obstructions_master :
    (∀ a K S : ℕ, 1 ≤ K →
      ((3 ^ a * (2 ^ S - 3 ^ K) = 2 ^ (S - K) - 1 ∧ K < S ∧ 3 ^ K < 2 ^ S) ↔
        (a = 0 ∧ K = 1 ∧ S = 2))) ∧
    (∀ a K d : ℕ, 1 ≤ K → 1 ≤ d →
      (3 ^ (K + a) + 1 = 2 ^ d * (3 ^ a * 2 ^ K + 1) ↔ (a = 0 ∧ K = 2 ∧ d = 1))) ∧
    (∀ K a t : ℕ, ∀ c : SyrOddCycleAny 3 1 K, OneCircuitSpec c a (2 ^ t + 1) → False) ∧
    (∀ d p e : ℕ, Nat.Prime p → 2 ≤ e → 2 ^ d - 1 ≠ p ^ e) ∧
    (∀ m m₀ : ℕ,
      (m₀ % 24 = 1 ∨ m₀ % 24 = 5 ∨ m₀ % 24 = 7 ∨ m₀ % 24 = 11 ∨ m₀ % 24 = 13 ∨ m₀ % 24 = 23) →
      ∀ c : ConstPrefixMCircuitPos m m₀, m₀ = 1 ∧ ∀ i : Fin m, c.a i = 1 ∧ c.d i = 1) ∧
    (∀ m m₀ : ℕ,
      (m₀ % 24 = 1 ∨ m₀ % 24 = 11 ∨ m₀ % 24 = 13 ∨ m₀ % 24 = 17 ∨ m₀ % 24 = 19 ∨ m₀ % 24 = 23) →
      ∀ c : ConstPrefixMCircuitNeg m m₀, m₀ = 1 ∧ ∀ i : Fin m, c.a i = 2 ∧ c.d i = 1) ∧
    (∀ K : ℕ, 2 ≤ K → ∀ c : SyrOddCycleAny 3 1 K,
      (∀ m : ℕ, 2 ^ sSumAny c K - 3 ^ K ≠ m ^ 2) ∧
      (∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
        (e % 2 = 0 ∨ (p % 24 ≠ 5 ∧ p % 24 ≠ 13 ∧ p % 24 ≠ 23)) →
        2 ^ sSumAny c K - 3 ^ K ≠ p ^ e)) ∧
    (∀ k₀ s₀ : ℕ, 1 ≤ k₀ → k₀ ≤ 4 → ∀ c : SyrOddCycleAny 3 1 (2 * k₀),
      sSumAny c (2 * k₀) = 2 * s₀ → sSumAny c k₀ = s₀ → False) ∧
    (∀ d m r t₀ j₀ Δ : ℕ, 2 ≤ d → 1 ≤ m → 1 ≤ r → t₀ < d → j₀ < m →
      1 ≤ Δ → Δ ≤ (d - 1) * r →
      ∀ c : SyrOddCycleAny 3 1 (d * m), sSumAny c (d * m) = d * r →
      (∀ t < d, ∀ j < m, (t ≠ t₀ ∨ j ≠ j₀) → sSumAny c (t * m + j) = t * r + sSumAny c j) →
      (sSumAny c (t₀ * m + j₀) = t₀ * r + sSumAny c j₀ + Δ ∨
       sSumAny c (t₀ * m + j₀) + Δ = t₀ * r + sSumAny c j₀) → False) ∧
    (∃ (x : Fin 4 → ℚ) (v : Fin 4 → ℕ),
      v = ![1, 3, 3, 1] ∧ (∀ i, 0 < x i) ∧ (∀ i, (x i).den % 2 = 1) ∧
      Function.Injective x ∧
      (∀ i, 3 * x i + 1 = (2 : ℚ) ^ v i * x (nextIdx (by decide : 0 < 4) i))) := by
  refine ⟨fun _ _ _ hK => one_circuit_three_pow_classification_three_x_plus_one hK,
    fun _ _ _ hK hd => one_circuit_three_pow_classification_three_x_minus_one hK hd,
    fun _ _ _ _ h1c => no_one_circuit_pow_two_extra_halvings_all_K h1c,
    fun _ _ _ hp he => mersenne_ne_prime_pow_ge_two hp he,
    fun _ _ hm24 c => mod24_const_prefix_m_circuit_three_x_plus_one hm24 c,
    fun _ _ hm24 c => mod24_const_prefix_m_circuit_three_x_minus_one hm24 c,
    fun _ hK c => ⟨(three_x_plus_one_denom_ne_sq_and_five_eighths_prime_pow_all_K hK c).1,
      (three_x_plus_one_denom_ne_sq_and_five_eighths_prime_pow_all_K hK c).2.1⟩,
    fun _ _ hk₀ hle c hS hmid => no_half_balanced_cycle_k0_le_four hk₀ hle c hS hmid,
    fun _ _ _ _ _ _ hd hm hr ht₀ hj₀ hΔ1 hΔle c hS hper hdef =>
      no_single_bounded_defect_periodic_cycle_all_K hd hm hr ht₀ hj₀ hΔ1 hΔle c hS hper hdef, ?_⟩
  obtain ⟨x, v, hv, hpos, hden, hinj, hstep, _, _⟩ := half_balanced_and_delta2_rational_z2_cycle_exists
  exact ⟨x, v, hv, hpos, hden, hinj, hstep⟩

end LtePowerOfTwoMod24MCircuitAndHalfBalancedAllKZeroPNT

end
