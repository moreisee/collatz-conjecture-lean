module

public import Collatz.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Krasikov–Lagarias Inverse-Tree Difference-Inequality Engine (`ReachesOne` & `piStar` Lower Bounds)

This module provides a self-contained, zero-`MeasureTheory`, pure-algebraic Lean 4 framework
for proving unconditional polynomial lower bounds
`∃ c > 0, ∀ X ≥ 1, c * (X : ℝ) ^ γ ≤ (reachesOneCount X : ℝ)`
and the uniform local Krasikov–Lagarias (2003) Theorem 2.1 lower bounds on `piStar a X`,
ready to verify certificates up to `k = 11` (`γ ≥ 0.84`) and `k = 12` (`γ ≥ 0.85`):

1. **Core `ReachesOne` Counting & Residue-Class API**:
   - `reachesOneCount`, `reachesOneModCount`, `reachesOneEvenModCount`, `reachesOneOddModCount`.
   - Exact parity splitting, monotonicity, lower-cutoff vanishing, and `ReachesOne` pullback
     invariance under `n ↦ 2 * n` and `m ↦ (3 * m + 1) / 2`.
2. **Exact Zero-Error `mod 3^k` Bijections & General Prefix-Free Inverse Word Engine**:
   - Computable `inv2Mod3Pow`, `mul2Mod3Pow`, and `oddTargetMod3Pow`.
   - Exact zero-error identities `reachesOneEvenModCount_eq_mod3Pow`,
     `sum_reachesOneOddModCount_fiber_eq_mod3Pow`, and `reachesOneModCount_fiber_exact_mod3Pow`.
   - General prefix-free backward compressed-Collatz word engine (`invWordApply`,
     `invWordApply_disjoint_of_prefixFree`, `reachesOneModCount_ge_sum_prefixFree`).
3. **Abstract Positive-Branch Strong-Induction Growth Theorem**:
   - `krasikov_positive_branch_growth`: strong induction on `⌊x⌋₊` for arbitrary positive-branch
     inverse-tree systems with a strictly positive right sub-eigenvector `v`.
4. **General Multi-Shift Discrete-Mellin Engine**:
   - `krasikov_discrete_mellin_growth`: multi-shift discrete-Mellin theorem on a geometric grid `ρ^t`.
   - `krasikov_mod3pow_diff_ineq`: specialization to `mod 3^k` difference inequalities.
5. **1-Step `Array ℕ` Certificate Checker & Milestones**:
   - `KrasikovMod3Cert`, `krasikov_mod3_cert_sound`,
     `reachesOneCount_lower_bound_krasikov_1989` (`γ = 43/100`),
     `reachesOneCount_lower_bound_mod27` (`γ = 3/5`).
6. **Compressed `3^(k-1)` `TriTree` Engine A, Chunked `checkRange`, and High-Speed `wTree`/`checkSubW`**:
   - MSB-first radix-3 tree `TriTree` (`TriTree.get`, `TriTree.min3`, `TriTree.checkZipMin3`),
     compressed transitions `next4`, `r1`, `r3`, exact 2-step inequality `krasikov_two_step_weighted_ineq`,
     and explicit-constant Theorem A4 (`krasikov_two_step_mellin_growth`).
   - Unified pure-integer certificate `KrasikovCert` with `checkParams`, `checkIdx`, `checkRange`,
     `checkRange_append`, `checkRange_append3`, and high-speed structural `checkSubW` + `checkZipMin3`.
   - Soundness entry points: `reachesOneCount_lower_bound_of_cert`,
     `reachesOneCount_lower_bound_of_cert_forall`, `reachesOneCount_lower_bound_of_cert_wtree`,
     plus explicit-constant variants and warm-up milestones `reachesOneCount_lower_bound_tri_k2`
     (`γ = 43/100`) and `reachesOneCount_lower_bound_tri_k3` (`γ = 61/100`).
7. **Engine B — Direct `Nat.strongRecOn` Proof of Krasikov–Lagarias (2003) Theorem 2.1**:
   - `piStarSet`, `piStar`, `convergentClass`, `phiK`, Hensel lift `two_primitive_root_three_pow`,
     cycle-freeness `compIter_ne_self_of_reachesOne`, exact local inequalities
     `phiK_diff_ineq_D1`/`D2`/`D3`, and `krasikov_lagarias_thm21`.
   - Uniform local certificate theorems `piStar_lower_bound_of_cert`,
     `piStar_lower_bound_of_cert_forall`, `piStar_lower_bound_of_cert_wtree`, crisp global corollary
     `reachesOneCount_crisp_lower_bound_of_cert_forall` (`(c_min / (32 * c_max)) * X^γ`), and
     `piStar_lower_bound_tri_k3` (`γ = 61/100`).
8. **Hard-Ceiling Barrier Theorem (`γ_k < 1` for Every Finite `k ≥ 2`)**:
   - `klOpTwo`, exact averaging inequality `krasikov_lagarias_averaging_ineq`, and
     `krasikov_lagarias_no_lambda_two` proving no finite level `k ≥ 2` has a nonzero nonnegative
     solution to `c ≤ T_2(c)`.
-/

@[expose] public section

/-!
## 1. Core `ReachesOne` Counting Definitions and Basic Properties
-/

/-- Number of positive integers `1 ≤ n ≤ X` that reach `1` under `collatzStep`. -/
noncomputable def reachesOneCount (X : ℕ) : ℕ :=
  letI := Classical.decPred ReachesOne
  ((Finset.Icc 1 X).filter ReachesOne).card

/-- Number of positive integers `1 ≤ n ≤ ⌊x⌋₊` with `n % M = r` that reach `1`. -/
noncomputable def reachesOneModCount (M r : ℕ) (x : ℝ) : ℕ :=
  letI := Classical.decPred ReachesOne
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ ReachesOne n)).card

/-- Number of even positive integers `1 ≤ n ≤ ⌊x⌋₊` with `n % M = r` that reach `1`. -/
noncomputable def reachesOneEvenModCount (M r : ℕ) (x : ℝ) : ℕ :=
  letI := Classical.decPred ReachesOne
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ ReachesOne n)).card

/-- Number of odd positive integers `1 ≤ n ≤ ⌊x⌋₊` with `n % M = r` that reach `1`. -/
noncomputable def reachesOneOddModCount (M r : ℕ) (x : ℝ) : ℕ :=
  letI := Classical.decPred ReachesOne
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ ReachesOne n)).card

section BasicCounts

open scoped Classical

theorem reachesOne_two : ReachesOne 2 :=
  ⟨1, rfl⟩

theorem reachesOne_two_mul_iff (n : ℕ) :
    ReachesOne (2 * n) ↔ ReachesOne n := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp [collatzIter_zero] at hk
    | succ k =>
      rw [collatzIter_succ, collatzStep_even (by omega), Nat.mul_div_cancel_left n (by decide)] at hk
      exact ⟨k, hk⟩
  · intro h
    refine reachesOne_of_collatzStep ?_
    rwa [collatzStep_even (by omega), Nat.mul_div_cancel_left n (by decide)]

theorem reachesOne_compStep_odd_iff {m : ℕ} (hm : m % 2 = 1) :
    ReachesOne ((3 * m + 1) / 2) ↔ ReachesOne m := by
  have hcomp : compStep m = (3 * m + 1) / 2 := compStep_odd hm
  have hiter : collatzIter 2 m = (3 * m + 1) / 2 := by
    rw [← compStep_eq_collatzIter_two_of_odd hm, hcomp]
  constructor
  · intro h
    rw [← hiter] at h
    exact reachesOne_of_collatzIter h
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [collatzIter_zero] at hk
      subst hk
      exact reachesOne_two
    | succ k =>
      cases k with
      | zero =>
        rw [collatzIter_succ, collatzIter_zero, collatzStep_odd hm] at hk
        omega
      | succ k =>
        rw [show k + 1 + 1 = k + 2 by omega, collatzIter_add, hiter] at hk
        exact ⟨k, hk⟩

theorem reachesOneCount_mono {X Y : ℕ} (h : X ≤ Y) :
    reachesOneCount X ≤ reachesOneCount Y := by
  unfold reachesOneCount
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

theorem reachesOneCount_pos {X : ℕ} (hX : 1 ≤ X) :
    1 ≤ reachesOneCount X := by
  unfold reachesOneCount
  apply Finset.card_pos.mpr
  refine ⟨1, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨le_rfl, hX⟩, reachesOne_one⟩

theorem reachesOneModCount_mono (M r : ℕ) :
    Monotone (reachesOneModCount M r) := by
  intro x y hxy
  unfold reachesOneModCount
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 (Nat.floor_mono hxy)⟩, hn.2⟩

theorem reachesOneModCount_eq_zero_of_lt_one (M r : ℕ) {x : ℝ} (hx : x < 1) :
    reachesOneModCount M r x = 0 := by
  unfold reachesOneModCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  have h1 := (Finset.mem_Icc.mp hn).1
  have h2 := (Finset.mem_Icc.mp hn).2
  omega

theorem reachesOneModCount_eq_zero_of_lt_residue {M r : ℕ} (hr_pos : 0 < r) (hr_lt : r < M)
    {x : ℝ} (hx : x < (r : ℝ)) :
    reachesOneModCount M r x = 0 := by
  unfold reachesOneModCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn ⟨hmod, _⟩
  have hle : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
  have hn_lt_r : n < r := by
    have hfl_lt : ⌊x⌋₊ < r := (Nat.floor_lt' (by omega)).mpr hx
    omega
  have hmod_self : n % M = n := Nat.mod_eq_of_lt (lt_trans hn_lt_r hr_lt)
  omega

theorem reachesOneModCount_pos_of_witness {M r n₀ : ℕ} (hn₀_pos : 1 ≤ n₀)
    (hmod : n₀ % M = r) (hreach : ReachesOne n₀) {x : ℝ} (hx : (n₀ : ℝ) ≤ x) :
    1 ≤ reachesOneModCount M r x := by
  unfold reachesOneModCount
  apply Finset.card_pos.mpr
  refine ⟨n₀, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hn₀_pos, Nat.le_floor hx⟩, hmod, hreach⟩

theorem reachesOneModCount_le_reachesOneCount (M r X : ℕ) :
    reachesOneModCount M r (X : ℝ) ≤ reachesOneCount X := by
  unfold reachesOneModCount reachesOneCount
  rw [Nat.floor_natCast]
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.2⟩

theorem sum_reachesOneModCount_le (M : ℕ) (S : Finset (Fin M)) (X : ℕ) :
    ∑ r ∈ S, reachesOneModCount M r.val (X : ℝ) ≤ reachesOneCount X := by
  unfold reachesOneModCount reachesOneCount
  have hdisj : Set.PairwiseDisjoint (↑S : Set (Fin M))
      (fun r : Fin M => (Finset.Icc 1 ⌊(X : ℝ)⌋₊).filter (fun n => n % M = r.val ∧ ReachesOne n)) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h1 h2
    have hm1 := (Finset.mem_filter.mp h1).2.1
    have hm2 := (Finset.mem_filter.mp h2).2.1
    exact hne (Fin.ext (hm1.symm.trans hm2))
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card
  intro n hn
  rcases Finset.mem_biUnion.mp hn with ⟨r, _, hnr⟩
  simp only [Finset.mem_filter, Nat.floor_natCast] at hnr ⊢
  exact ⟨hnr.1, hnr.2.2⟩

theorem reachesOneModCount_split_parity (M r : ℕ) (x : ℝ) :
    reachesOneModCount M r x =
      reachesOneEvenModCount M r x + reachesOneOddModCount M r x := by
  unfold reachesOneModCount reachesOneEvenModCount reachesOneOddModCount
  have hdisj : Disjoint
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ ReachesOne n))
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ ReachesOne n)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext n
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hIcc, hmod, hreach⟩
    by_cases hev : n % 2 = 0
    · left; exact ⟨hIcc, hmod, hev, hreach⟩
    · right; exact ⟨hIcc, hmod, by omega, hreach⟩
  · rintro (⟨hIcc, hmod, _, hreach⟩ | ⟨hIcc, hmod, _, hreach⟩) <;> exact ⟨hIcc, hmod, hreach⟩

end BasicCounts

/-!
## 2. Exact `mod 3^k` Bijections and General Prefix-Free Inverse Word Engine
-/

/-- Multiplication by `2` modulo `3^k`. -/
def mul2Mod3Pow (k r : ℕ) : ℕ :=
  (2 * r) % 3 ^ k

/-- Computable inverse of `2` modulo `3^k` on `{0, ..., 3^k - 1}`. -/
def inv2Mod3Pow (k r : ℕ) : ℕ :=
  if r % 2 = 0 then r / 2 else (r + 3 ^ k) / 2

/-- Target residue class `a(c) = 2⁻¹ * (3c + 1) mod 3^k` of odd integers `≡ c (mod 3^(k-1))`
under one compressed odd Collatz step `m ↦ (3m + 1) / 2`. -/
def oddTargetMod3Pow (k c : ℕ) : ℕ :=
  inv2Mod3Pow k ((3 * c + 1) % 3 ^ k)

/-- Backward compressed-Collatz step list application:
`false` applies `T₀⁻¹(m) = 2 * m`; `true` applies `T₁⁻¹(m) = (2 * m - 1) / 3` when `m % 3 = 2`. -/
def invWordApply : List Bool → ℕ → Option ℕ
  | [], n => some n
  | false :: rest, n => (invWordApply rest n).map (fun m => 2 * m)
  | true :: rest, n =>
      (invWordApply rest n).bind (fun m => if m % 3 = 2 then some ((2 * m - 1) / 3) else none)

/-- Exact affine parameters `(A, B, C)` of a backward compressed-Collatz word `w` satisfying
`C * m + B = A * n` whenever `invWordApply w n = some m`, with `A = 2 ^ w.length` and
`C = 3 ^ (w.count true)`. -/
def invWordAffine : List Bool → ℕ × ℕ × ℕ
  | [] => (1, 0, 1)
  | false :: rest =>
      let (A, B, C) := invWordAffine rest
      (2 * A, 2 * B, C)
  | true :: rest =>
      let (A, B, C) := invWordAffine rest
      (2 * A, 2 * B + C, 3 * C)

section Mod3PowAndInvWords

open scoped Classical

private theorem three_pow_odd_kl (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem mul2Mod3Pow_lt (k r : ℕ) : mul2Mod3Pow k r < 3 ^ k :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem inv2Mod3Pow_lt {k r : ℕ} (hr : r < 3 ^ k) : inv2Mod3Pow k r < 3 ^ k := by
  unfold inv2Mod3Pow
  have hodd := three_pow_odd_kl k
  split_ifs <;> omega

theorem mul2_inv2Mod3Pow {k r : ℕ} (hr : r < 3 ^ k) :
    mul2Mod3Pow k (inv2Mod3Pow k r) = r := by
  unfold mul2Mod3Pow inv2Mod3Pow
  have hodd := three_pow_odd_kl k
  split_ifs with hev
  · rw [show 2 * (r / 2) = r by omega, Nat.mod_eq_of_lt hr]
  · rw [show 2 * ((r + 3 ^ k) / 2) = r + 3 ^ k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem inv2_mul2Mod3Pow {k r : ℕ} (hr : r < 3 ^ k) :
    inv2Mod3Pow k (mul2Mod3Pow k r) = r := by
  unfold inv2Mod3Pow mul2Mod3Pow
  have hodd := three_pow_odd_kl k
  by_cases hlt : 2 * r < 3 ^ k
  · rw [Nat.mod_eq_of_lt hlt]
    have hev : (2 * r) % 2 = 0 := by omega
    simp only [hev, ↓reduceIte]
    omega
  · have hmod : (2 * r) % 3 ^ k = 2 * r - 3 ^ k := by
      have hsub : 2 * r = (2 * r - 3 ^ k) + 3 ^ k := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hneq : ¬ ((2 * r - 3 ^ k) % 2 = 0) := by omega
    simp only [hneq, ↓reduceIte]
    omega

theorem inv2Mod3Pow_mod_three_ne_zero {k r : ℕ} (hk : 1 ≤ k) (hr : r < 3 ^ k) (h3 : r % 3 ≠ 0) :
    inv2Mod3Pow k r % 3 ≠ 0 := by
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have hmul : (2 * inv2Mod3Pow k r) % 3 = r % 3 := by
    have h1 := mul2_inv2Mod3Pow hr
    unfold mul2Mod3Pow at h1
    have h2 : (2 * inv2Mod3Pow k r) % 3 ^ k % 3 = (2 * inv2Mod3Pow k r) % 3 :=
      Nat.mod_mod_of_dvd _ h3dvd
    rw [← h2, h1]
  omega

theorem mul2Mod3Pow_mod_three_ne_zero {k r : ℕ} (hk : 1 ≤ k) (h3 : r % 3 ≠ 0) :
    mul2Mod3Pow k r % 3 ≠ 0 := by
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  unfold mul2Mod3Pow
  rw [Nat.mod_mod_of_dvd _ h3dvd]
  omega

theorem oddTargetMod3Pow_lt {k c : ℕ} : oddTargetMod3Pow k c < 3 ^ k :=
  inv2Mod3Pow_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))

theorem oddTargetMod3Pow_mod_three {k c : ℕ} (hk : 1 ≤ k) :
    oddTargetMod3Pow k c % 3 = 2 := by
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have hmul : (2 * oddTargetMod3Pow k c) % 3 ^ k = (3 * c + 1) % 3 ^ k :=
    mul2_inv2Mod3Pow (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have hmod3 : (2 * oddTargetMod3Pow k c) % 3 = (3 * c + 1) % 3 := by
    have h1 := congrArg (· % 3) hmul
    rwa [Nat.mod_mod_of_dvd _ h3dvd, Nat.mod_mod_of_dvd _ h3dvd] at h1
  omega

theorem oddTargetMod3Pow_ge_two {k c : ℕ} (hk : 1 ≤ k) :
    2 ≤ oddTargetMod3Pow k c := by
  have h := oddTargetMod3Pow_mod_three (c := c) hk
  omega

theorem oddTargetMod3Pow_mod_nine {k c : ℕ} (hk : 2 ≤ k) :
    (oddTargetMod3Pow k c % 9 = 2 ∨ oddTargetMod3Pow k c % 9 = 8) ↔ c % 3 ≠ 0 := by
  have h9dvd : 9 ∣ 3 ^ k := by
    have hpow : 3 ^ 2 ∣ 3 ^ k := Nat.pow_dvd_pow 3 hk
    simpa using hpow
  have hmul : (2 * oddTargetMod3Pow k c) % 3 ^ k = (3 * c + 1) % 3 ^ k :=
    mul2_inv2Mod3Pow (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have hmod9 : (2 * oddTargetMod3Pow k c) % 9 = (3 * c + 1) % 9 := by
    have h1 := congrArg (· % 9) hmul
    rwa [Nat.mod_mod_of_dvd _ h9dvd, Nat.mod_mod_of_dvd _ h9dvd] at h1
  omega

theorem oddTargetMod3Pow_inv {k c : ℕ} (hk : 1 ≤ k) (hc : c < 3 ^ (k - 1)) :
    ((2 * oddTargetMod3Pow k c - 1) / 3) % 3 ^ (k - 1) = c := by
  have h3pow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    ring
  have h3c_lt : 3 * c + 1 < 3 ^ k := by omega
  have hmul : (2 * oddTargetMod3Pow k c) % 3 ^ k = 3 * c + 1 := by
    have h := mul2_inv2Mod3Pow (k := k) (Nat.mod_lt (3 * c + 1) (Nat.pow_pos (n := k) (by decide : 0 < 3)))
    unfold mul2Mod3Pow at h
    unfold oddTargetMod3Pow
    rw [Nat.mod_eq_of_lt h3c_lt] at h ⊢
    exact h
  have hlt2 : 2 * oddTargetMod3Pow k c < 2 * 3 ^ k := by
    have := oddTargetMod3Pow_lt (k := k) (c := c); omega
  by_cases h1 : 2 * oddTargetMod3Pow k c < 3 ^ k
  · rw [Nat.mod_eq_of_lt h1] at hmul
    have hdiv : (2 * oddTargetMod3Pow k c - 1) / 3 = c := by omega
    rw [hdiv, Nat.mod_eq_of_lt hc]
  · have hmod : (2 * oddTargetMod3Pow k c) % 3 ^ k = 2 * oddTargetMod3Pow k c - 3 ^ k := by
      have hsub : 2 * oddTargetMod3Pow k c = (2 * oddTargetMod3Pow k c - 3 ^ k) + 3 ^ k := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hmul
    have hdiv : (2 * oddTargetMod3Pow k c - 1) / 3 = c + 3 ^ (k - 1) := by omega
    rw [hdiv, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

theorem oddTargetMod3Pow_of_mod_nine {k r : ℕ} (hk : 2 ≤ k) (hr : r < 3 ^ k)
    (h9 : r % 9 = 2 ∨ r % 9 = 8) :
    let c := ((2 * r - 1) / 3) % 3 ^ (k - 1)
    c < 3 ^ (k - 1) ∧ c % 3 ≠ 0 ∧ oddTargetMod3Pow k c = r := by
  intro c
  have h3pow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
    ring
  have hc_lt : c < 3 ^ (k - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have h3c_mod : (3 * c + 1) % 3 ^ k = (2 * r) % 3 ^ k := by
    have hdiv_exact : 3 * ((2 * r - 1) / 3) + 1 = 2 * r := by omega
    have h1 : (3 * ((2 * r - 1) / 3) + 1) % 3 ^ k = (2 * r) % 3 ^ k := by rw [hdiv_exact]
    have h2 : (3 * ((2 * r - 1) / 3)) % 3 ^ k = (3 * c) % 3 ^ k := by
      have hq := Nat.div_add_mod ((2 * r - 1) / 3) (3 ^ (k - 1))
      have hmul : 3 * ((2 * r - 1) / 3) = 3 * c + 3 ^ k * (((2 * r - 1) / 3) / 3 ^ (k - 1)) := by
        rw [h3pow]; dsimp only [c]; nlinarith
      rw [hmul, Nat.add_mul_mod_self_left]
    rw [Nat.add_mod, h2, ← Nat.add_mod] at h1
    exact h1
  have hot : oddTargetMod3Pow k c = r := by
    unfold oddTargetMod3Pow
    rw [h3c_mod]
    exact inv2_mul2Mod3Pow hr
  have hc3 : c % 3 ≠ 0 := by
    have h := (oddTargetMod3Pow_mod_nine (c := c) hk).mp (by rwa [hot])
    exact h
  exact ⟨hc_lt, hc3, hot⟩

/-- **Exact Zero-Error Even-Step Bijection (`mod 3^k`)**:
for ALL `k ≥ 1`, `r < 3^k`, and ALL `x ≥ 0`,
`reachesOneEvenModCount (3^k) r x = reachesOneModCount (3^k) (inv2Mod3Pow k r) (x / 2)`. -/
theorem reachesOneEvenModCount_eq_mod3Pow {k r : ℕ} (hr : r < 3 ^ k) {x : ℝ} (hx : 0 ≤ x) :
    reachesOneEvenModCount (3 ^ k) r x =
      reachesOneModCount (3 ^ k) (inv2Mod3Pow k r) (x / 2) := by
  unfold reachesOneEvenModCount reachesOneModCount
  have hmul_inv := mul2_inv2Mod3Pow hr
  refine Finset.card_bij (fun m _ => m / 2) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨⟨hm1, hm_le⟩, hm_mod, hm_ev, hm_reach⟩
    have hm_eq : m = 2 * (m / 2) := by omega
    have hpos : 1 ≤ m / 2 := by omega
    have hle_half : m / 2 ≤ ⌊x / 2⌋₊ := by
      rw [Nat.le_floor_iff (by linarith)]
      have h1 : (m : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hm_le) (Nat.floor_le hx)
      have h2 : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hm_eq
      linarith
    have hmod_half : (m / 2) % 3 ^ k = inv2Mod3Pow k r := by
      have h2m : (2 * ((m / 2) % 3 ^ k)) % 3 ^ k = r := by
        rw [Nat.mul_mod_mod, ← hm_eq, hm_mod]
      have hinv := inv2_mul2Mod3Pow (k := k) (Nat.mod_lt (m / 2) (Nat.pow_pos (n := k) (by decide : 0 < 3)))
      unfold mul2Mod3Pow at hinv
      rw [h2m] at hinv
      exact hinv.symm
    have hreach_half : ReachesOne (m / 2) := by
      rw [hm_eq] at hm_reach
      exact (reachesOne_two_mul_iff (m / 2)).mp hm_reach
    exact ⟨⟨hpos, hle_half⟩, hmod_half, hreach_half⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_filter] at hm₁ hm₂
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    rcases hn with ⟨⟨hn1, hn_le⟩, hn_mod, hn_reach⟩
    refine ⟨2 * n, ?_, Nat.mul_div_cancel_left n (by decide)⟩
    have hle_x : 2 * n ≤ ⌊x⌋₊ := by
      rw [Nat.le_floor_iff hx]
      have h1 : (n : ℝ) ≤ x / 2 := le_trans (Nat.cast_le.mpr hn_le) (Nat.floor_le (by linarith))
      push_cast; linarith
    have hmod2n : (2 * n) % 3 ^ k = r := by
      rw [Nat.mul_mod, hn_mod, ← Nat.mod_eq_of_lt (inv2Mod3Pow_lt hr), ← Nat.mul_mod]
      exact hmul_inv
    have hreach2n : ReachesOne (2 * n) := (reachesOne_two_mul_iff n).mpr hn_reach
    exact ⟨⟨by omega, hle_x⟩, hmod2n, by omega, hreach2n⟩

/-- Immediate exact even-step lower bound for ALL `r < 3^k` and ALL `x ≥ 0`. -/
theorem reachesOneModCount_ge_inv2_mod3Pow {k r : ℕ} (hr : r < 3 ^ k) {x : ℝ} (hx : 0 ≤ x) :
    reachesOneModCount (3 ^ k) (inv2Mod3Pow k r) (x / 2) ≤
      reachesOneModCount (3 ^ k) r x := by
  rw [reachesOneModCount_split_parity (3 ^ k) r x, reachesOneEvenModCount_eq_mod3Pow hr hx]
  omega

/-- **Exact Zero-Error Odd-Step Fiber Identity (`mod 3^k`)**:
for ALL `k ≥ 1`, `c < 3^(k - 1)`, and ALL `x ≥ 0`,
`∑ j < 3, reachesOneOddModCount (3^k) (c + j * 3^(k-1)) x = reachesOneModCount (3^k) (oddTargetMod3Pow k c) ((3x + 1)/2)`. -/
theorem sum_reachesOneOddModCount_fiber_eq_mod3Pow {k c : ℕ} (hk : 1 ≤ k) (hc : c < 3 ^ (k - 1))
    {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ Finset.range 3, reachesOneOddModCount (3 ^ k) (c + j * 3 ^ (k - 1)) x =
      reachesOneModCount (3 ^ k) (oddTargetMod3Pow k c) ((3 * x + 1) / 2) := by
  have h3pow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    ring
  have h3m_pos : 0 < 3 ^ (k - 1) := Nat.pow_pos (by decide)
  -- Step 1: Collapse the 3-element fiber to `reachesOneOddModCount (3^(k-1)) c x`
  have hfiber :
      ∑ j ∈ Finset.range 3, reachesOneOddModCount (3 ^ k) (c + j * 3 ^ (k - 1)) x =
        reachesOneOddModCount (3 ^ (k - 1)) c x := by
    unfold reachesOneOddModCount
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range 3) : Set ℕ)
        (fun j => (Finset.Icc 1 ⌊x⌋₊).filter
          (fun m => m % 3 ^ k = c + j * 3 ^ (k - 1) ∧ m % 2 = 1 ∧ ReachesOne m)) := by
      intro j₁ hj₁ j₂ hj₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m h1 h2
      have hm1 := (Finset.mem_filter.mp h1).2.1
      have hm2 := (Finset.mem_filter.mp h2).2.1
      have heq : j₁ * 3 ^ (k - 1) = j₂ * 3 ^ (k - 1) := by omega
      exact hne (Nat.eq_of_mul_eq_mul_right h3m_pos heq)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨j, hj3, hIcc, hmod, hodd, hreach⟩
      have hmod' : m % 3 ^ (k - 1) = c := by
        have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := Nat.pow_dvd_pow 3 (Nat.sub_le k 1)
        rw [← Nat.mod_mod_of_dvd m hdvd, hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
      exact ⟨hIcc, hmod', hodd, hreach⟩
    · rintro ⟨hIcc, hmod, hodd, hreach⟩
      let j := (m % 3 ^ k) / 3 ^ (k - 1)
      have hj_lt : j < 3 := by
        dsimp only [j]
        rw [Nat.div_lt_iff_lt_mul h3m_pos, ← h3pow]
        exact Nat.mod_lt m (Nat.pow_pos (by decide))
      have hm_eq : m % 3 ^ k = c + j * 3 ^ (k - 1) := by
        have hdm := Nat.div_add_mod (m % 3 ^ k) (3 ^ (k - 1))
        have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := Nat.pow_dvd_pow 3 (Nat.sub_le k 1)
        rw [Nat.mod_mod_of_dvd m hdvd, hmod] at hdm
        dsimp only [j]; linarith
      exact ⟨j, hj_lt, hIcc, hm_eq, hodd, hreach⟩
  rw [hfiber]
  -- Step 2: Exact bijection `m ↦ (3 * m + 1) / 2` onto `reachesOneModCount (3^k) (oddTargetMod3Pow k c) ((3x+1)/2)`
  unfold reachesOneOddModCount reachesOneModCount
  have h3c_lt : 3 * c + 1 < 3 ^ k := by omega
  have htarget_mul : (2 * oddTargetMod3Pow k c) % 3 ^ k = 3 * c + 1 := by
    have h := mul2_inv2Mod3Pow (k := k) (Nat.mod_lt (3 * c + 1) (Nat.pow_pos (n := k) (by decide : 0 < 3)))
    unfold mul2Mod3Pow at h
    unfold oddTargetMod3Pow
    rw [Nat.mod_eq_of_lt h3c_lt] at h ⊢
    exact h
  refine Finset.card_bij (fun m _ => (3 * m + 1) / 2) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨⟨hm1, hm_le⟩, hm_mod, hm_odd, hm_reach⟩
    have hpos : 1 ≤ (3 * m + 1) / 2 := by omega
    have hle_rhs : (3 * m + 1) / 2 ≤ ⌊(3 * x + 1) / 2⌋₊ := by
      rw [Nat.le_floor_iff (by linarith)]
      have h1 : (m : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hm_le) (Nat.floor_le hx)
      have h2 : (2 : ℝ) * (((3 * m + 1) / 2 : ℕ) : ℝ) = 3 * (m : ℝ) + 1 := by
        have hnat : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
        exact_mod_cast hnat
      linarith
    have hmod_n : ((3 * m + 1) / 2) % 3 ^ k = oddTargetMod3Pow k c := by
      have h2n_eq : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
      have h3m_mod : (3 * m + 1) % 3 ^ k = 3 * c + 1 := by
        have hdm := Nat.div_add_mod m (3 ^ (k - 1))
        rw [hm_mod] at hdm
        have hm_rew : 3 * m + 1 = (3 * c + 1) + 3 ^ k * (m / 3 ^ (k - 1)) := by nlinarith
        rw [hm_rew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3c_lt]
      have hinv := inv2_mul2Mod3Pow (k := k) (Nat.mod_lt ((3 * m + 1) / 2) (Nat.pow_pos (n := k) (by decide : 0 < 3)))
      unfold mul2Mod3Pow at hinv
      rw [Nat.mul_mod_mod, h2n_eq, h3m_mod] at hinv
      unfold oddTargetMod3Pow
      rw [Nat.mod_eq_of_lt h3c_lt]
      exact hinv.symm
    have hreach_n : ReachesOne ((3 * m + 1) / 2) := (reachesOne_compStep_odd_iff hm_odd).mpr hm_reach
    exact ⟨⟨hpos, hle_rhs⟩, hmod_n, hreach_n⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_filter] at hm₁ hm₂
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    rcases hn with ⟨⟨hn1, hn_le⟩, hn_mod, hn_reach⟩
    have hn_mod3 : n % 3 = 2 := by
      have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      rw [← Nat.mod_mod_of_dvd n h3dvd, hn_mod]
      exact oddTargetMod3Pow_mod_three hk
    have h2n_eq : 3 * ((2 * n - 1) / 3) + 1 = 2 * n := by omega
    refine ⟨(2 * n - 1) / 3, ?_, by omega⟩
    have hm1 : 1 ≤ (2 * n - 1) / 3 := by omega
    have hm_odd : ((2 * n - 1) / 3) % 2 = 1 := by omega
    have hm_le : (2 * n - 1) / 3 ≤ ⌊x⌋₊ := by
      rw [Nat.le_floor_iff hx]
      have h1 : (n : ℝ) ≤ (3 * x + 1) / 2 := le_trans (Nat.cast_le.mpr hn_le) (Nat.floor_le (by linarith))
      have h2 : 3 * (((2 * n - 1) / 3 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by exact_mod_cast h2n_eq
      linarith
    have hm_mod : ((2 * n - 1) / 3) % 3 ^ (k - 1) = c := by
      have h1 : (3 * ((2 * n - 1) / 3) + 1) % 3 ^ k = 3 * c + 1 := by
        rw [h2n_eq, Nat.mul_mod, hn_mod, ← Nat.mod_eq_of_lt (oddTargetMod3Pow_lt (k := k) (c := c)),
          ← Nat.mul_mod, htarget_mul]
      have h2 : (3 * ((2 * n - 1) / 3)) % 3 ^ k = 3 * c := by
        have hlt : 3 * c < 3 ^ k := by omega
        have hlt2 : 3 * c + 1 < 3 ^ k := by omega
        have : (3 * ((2 * n - 1) / 3)) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
        rw [Nat.add_mod] at h1
        have h1m : 1 % 3 ^ k = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1m] at h1
        by_cases hwrap : (3 * ((2 * n - 1) / 3)) % 3 ^ k + 1 < 3 ^ k
        · rw [Nat.mod_eq_of_lt hwrap] at h1; omega
        · have heq' : (3 * ((2 * n - 1) / 3)) % 3 ^ k + 1 = 3 ^ k := by omega
          rw [heq', Nat.mod_self] at h1; omega
      have h3m_eq : (3 * ((2 * n - 1) / 3)) % (3 * 3 ^ (k - 1)) = 3 * (((2 * n - 1) / 3) % 3 ^ (k - 1)) :=
        Nat.mul_mod_mul_left 3 _ _
      rw [h3pow, h3m_eq] at h2
      omega
    have hm_reach : ReachesOne ((2 * n - 1) / 3) := by
      rw [← reachesOne_compStep_odd_iff hm_odd, show (3 * ((2 * n - 1) / 3) + 1) / 2 = n by omega]
      exact hn_reach
    exact ⟨⟨hm1, hm_le⟩, hm_mod, hm_odd, hm_reach⟩

/-- **Master Exact Zero-Error Conservation Identity (`mod 3^k`)**:
for ALL `k ≥ 1`, `c < 3^(k - 1)`, and ALL `x ≥ 0`:
`∑ j < 3, (π_{c + j·3^(k-1)}(x) - π_{inv2*(c + j·3^(k-1))}(x / 2)) = π_{a(c)}((3x + 1)/2)`. -/
theorem reachesOneModCount_fiber_exact_mod3Pow {k c : ℕ} (hk : 1 ≤ k) (hc : c < 3 ^ (k - 1))
    {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ Finset.range 3,
      ((reachesOneModCount (3 ^ k) (c + j * 3 ^ (k - 1)) x : ℝ) -
        (reachesOneModCount (3 ^ k) (inv2Mod3Pow k (c + j * 3 ^ (k - 1))) (x / 2) : ℝ)) =
    (reachesOneModCount (3 ^ k) (oddTargetMod3Pow k c) ((3 * x + 1) / 2) : ℝ) := by
  have h3pow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    ring
  have hterm : ∀ j ∈ Finset.range 3,
      ((reachesOneModCount (3 ^ k) (c + j * 3 ^ (k - 1)) x : ℝ) -
        (reachesOneModCount (3 ^ k) (inv2Mod3Pow k (c + j * 3 ^ (k - 1))) (x / 2) : ℝ)) =
      (reachesOneOddModCount (3 ^ k) (c + j * 3 ^ (k - 1)) x : ℝ) := by
    intro j hj
    have hj3 : j < 3 := Finset.mem_range.mp hj
    have hr_lt : c + j * 3 ^ (k - 1) < 3 ^ k := by
      have : j ≤ 2 := by omega
      nlinarith
    have hsplit := reachesOneModCount_split_parity (3 ^ k) (c + j * 3 ^ (k - 1)) x
    have hev := reachesOneEvenModCount_eq_mod3Pow hr_lt hx
    rw [hsplit, hev]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm]
  have hnat := sum_reachesOneOddModCount_fiber_eq_mod3Pow hk hc hx
  exact_mod_cast hnat

/-!
### General Prefix-Free Backward Compressed-Collatz Word Engine
-/

theorem invWordAffine_fst_snd (w : List Bool) :
    (invWordAffine w).1 = 2 ^ w.length ∧ (invWordAffine w).2.2 = 3 ^ (w.count true) := by
  induction w with
  | nil => simp [invWordAffine]
  | cons b rest ih =>
    cases b <;> simp only [invWordAffine, List.length_cons, List.count_cons, beq_iff_eq,
      Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ]
    · exact ⟨by rw [ih.1]; ring, ih.2⟩
    · exact ⟨by rw [ih.1]; ring, by rw [ih.2]; ring⟩

theorem invWordApply_pos {w : List Bool} {n m : ℕ} (hn : 1 ≤ n)
    (h : invWordApply w n = some m) : 1 ≤ m := by
  induction w generalizing m with
  | nil =>
    simp only [invWordApply, Option.some.injEq] at h
    omega
  | cons b rest ih =>
    cases b
    · simp only [invWordApply, Option.map_eq_some_iff] at h
      rcases h with ⟨m', hm', rfl⟩
      have := ih hm'
      omega
    · simp only [invWordApply, Option.bind_eq_some_iff] at h
      rcases h with ⟨m', hm', hstep⟩
      split_ifs at hstep with h3
      simp only [Option.some.injEq] at hstep
      have := ih hm'
      omega

theorem compIter_invWordApply {w : List Bool} {n m : ℕ} (h : invWordApply w n = some m) :
    compIter w.length m = n ∧
      ∀ (i : ℕ) (hi : i < w.length), (compIter i m % 2 == 1) = w[i] := by
  induction w generalizing m with
  | nil =>
    simp only [invWordApply, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons b rest ih =>
    cases b
    · simp only [invWordApply, Option.map_eq_some_iff] at h
      rcases h with ⟨m', hm', rfl⟩
      rcases ih hm' with ⟨hiter, hbits⟩
      have hstep : compStep (2 * m') = m' := by
        rw [compStep_even (by omega), Nat.mul_div_cancel_left m' (by decide)]
      refine ⟨?_, ?_⟩
      · rw [List.length_cons, compIter_succ, hstep, hiter]
      · intro i hi
        cases i with
        | zero => simp [compIter_zero]
        | succ i =>
          rw [compIter_succ, hstep]
          exact hbits i (by simp only [List.length_cons] at hi; omega)
    · simp only [invWordApply, Option.bind_eq_some_iff] at h
      rcases h with ⟨m', hm', hstep_opt⟩
      split_ifs at hstep_opt with h3
      simp only [Option.some.injEq] at hstep_opt
      subst hstep_opt
      rcases ih hm' with ⟨hiter, hbits⟩
      have hodd : ((2 * m' - 1) / 3) % 2 = 1 := by omega
      have hstep : compStep ((2 * m' - 1) / 3) = m' := by
        rw [compStep_odd hodd]
        omega
      refine ⟨?_, ?_⟩
      · rw [List.length_cons, compIter_succ, hstep, hiter]
      · intro i hi
        cases i with
        | zero => simp [compIter_zero, hodd]
        | succ i =>
          rw [compIter_succ, hstep]
          exact hbits i (by simp only [List.length_cons] at hi; omega)

theorem invWordApply_reachesOne {w : List Bool} {n m : ℕ} (hn : 1 ≤ n)
    (hreach : ReachesOne n) (h : invWordApply w n = some m) : ReachesOne m := by
  have hm1 := invWordApply_pos hn h
  have hcomp := (compIter_invWordApply h).1
  rw [reachesOne_iff_compReachesOne (by omega)] at hreach ⊢
  rcases hreach with ⟨j, hj⟩
  exact ⟨j + w.length, by rw [compIter_add, hcomp, hj]⟩

theorem invWordApply_affine {w : List Bool} {n m : ℕ} (h : invWordApply w n = some m) :
    (invWordAffine w).2.2 * m + (invWordAffine w).2.1 = (invWordAffine w).1 * n := by
  induction w generalizing m with
  | nil =>
    simp only [invWordApply, Option.some.injEq] at h
    subst h
    simp [invWordAffine]
  | cons b rest ih =>
    cases b
    · simp only [invWordApply, Option.map_eq_some_iff] at h
      rcases h with ⟨m', hm', rfl⟩
      have hih := ih hm'
      simp only [invWordAffine]
      linarith
    · simp only [invWordApply, Option.bind_eq_some_iff] at h
      rcases h with ⟨m', hm', hstep_opt⟩
      split_ifs at hstep_opt with h3
      simp only [Option.some.injEq] at hstep_opt
      subst hstep_opt
      have hih := ih hm'
      have h3m : 3 * ((2 * m' - 1) / 3) + 1 = 2 * m' := by omega
      simp only [invWordAffine]
      nlinarith

theorem invWordApply_injective {w : List Bool} {n₁ n₂ m : ℕ}
    (h₁ : invWordApply w n₁ = some m) (h₂ : invWordApply w n₂ = some m) : n₁ = n₂ := by
  have ha1 := invWordApply_affine h₁
  have ha2 := invWordApply_affine h₂
  have hA_pos : 0 < (invWordAffine w).1 := by
    rw [(invWordAffine_fst_snd w).1]; exact Nat.two_pow_pos _
  exact Nat.eq_of_mul_eq_mul_left hA_pos (by omega)

theorem invWordApply_le_of_mul_le {w : List Bool} {n m : ℕ} {x : ℝ}
    (h : invWordApply w n = some m)
    (hn : (n : ℝ) ≤ ((3 ^ (w.count true) : ℕ) : ℝ) / ((2 ^ w.length : ℕ) : ℝ) * x) :
    (m : ℝ) ≤ x := by
  have haff := invWordApply_affine h
  have ⟨hA, hC⟩ := invWordAffine_fst_snd w
  rw [hA, hC] at haff
  have hC_pos : (0 : ℝ) < ((3 ^ (w.count true) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hA_pos : (0 : ℝ) < ((2 ^ w.length : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hR : ((3 ^ (w.count true) : ℕ) : ℝ) * (m : ℝ) ≤ ((2 ^ w.length : ℕ) : ℝ) * (n : ℝ) := by
    have hle : 3 ^ (w.count true) * m ≤ 2 ^ w.length * n := by omega
    exact_mod_cast hle
  have hmul := mul_le_mul_of_nonneg_left hn (le_of_lt hA_pos)
  have hcancel : ((2 ^ w.length : ℕ) : ℝ) *
      (((3 ^ (w.count true) : ℕ) : ℝ) / ((2 ^ w.length : ℕ) : ℝ) * x) =
      ((3 ^ (w.count true) : ℕ) : ℝ) * x := by
    field_simp [ne_of_gt hA_pos]
  rw [hcancel] at hmul
  exact le_of_mul_le_mul_left (le_trans hR hmul) hC_pos

/-- Any two prefix-incomparable backward words have strictly disjoint images under `invWordApply`. -/
theorem invWordApply_disjoint_of_prefixFree {w₁ w₂ : List Bool}
    (h12 : ¬ (w₁ <+: w₂)) (h21 : ¬ (w₂ <+: w₁)) {n₁ n₂ m : ℕ}
    (hm₁ : invWordApply w₁ n₁ = some m) (hm₂ : invWordApply w₂ n₂ = some m) : False := by
  have hb1 := (compIter_invWordApply hm₁).2
  have hb2 := (compIter_invWordApply hm₂).2
  have hagree : ∀ (i : ℕ) (h1 : i < w₁.length) (h2 : i < w₂.length), w₁[i] = w₂[i] := by
    intro i h1 h2
    rw [← hb1 i h1, ← hb2 i h2]
  by_cases hlen : w₁.length ≤ w₂.length
  · apply h12
    refine ⟨w₂.drop w₁.length, ?_⟩
    apply List.ext_get (by simp; omega)
    intro i hi1 hi2
    simp only [List.get_eq_getElem]
    by_cases hilt : i < w₁.length
    · rw [List.getElem_append_left hilt]
      exact hagree i hilt hi2
    · rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega
  · apply h21
    refine ⟨w₁.drop w₂.length, ?_⟩
    apply List.ext_get (by simp; omega)
    intro i hi1 hi2
    simp only [List.get_eq_getElem]
    by_cases hilt : i < w₂.length
    · rw [List.getElem_append_left hilt]
      exact (hagree i hi2 hilt).symm
    · rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega

/-- **General Prefix-Free Inverse-Tree Lower Bound**:
given any finite set of pairwise prefix-incomparable backward compressed-Collatz words `w_e`
mapping every `n` with `n % M = src_e` to `some m` with `m % M = r`,
`reachesOneModCount M r x ≥ ∑ e, reachesOneModCount M src_e ((3^(w_e.count true) / 2^(w_e.length)) * x)`. -/
theorem reachesOneModCount_ge_sum_prefixFree {ι : Type*} (B : Finset ι) (M r : ℕ)
    (w : ι → List Bool) (src : ι → ℕ)
    (hpf : ∀ e₁ ∈ B, ∀ e₂ ∈ B, e₁ ≠ e₂ → ¬ (w e₁ <+: w e₂))
    (hmaps : ∀ e ∈ B, ∀ n : ℕ, 1 ≤ n → n % M = src e →
      ∃ m : ℕ, invWordApply (w e) n = some m ∧ m % M = r)
    {x : ℝ} (hx : 0 ≤ x) :
    ∑ e ∈ B,
        reachesOneModCount M (src e)
          (((3 ^ ((w e).count true) : ℕ) : ℝ) / ((2 ^ (w e).length : ℕ) : ℝ) * x) ≤
      reachesOneModCount M r x := by
  let scale (e : ι) : ℝ := ((3 ^ ((w e).count true) : ℕ) : ℝ) / ((2 ^ (w e).length : ℕ) : ℝ)
  let dom (e : ι) : Finset ℕ :=
    (Finset.Icc 1 ⌊scale e * x⌋₊).filter (fun n => n % M = src e ∧ ReachesOne n)
  let img (e : ι) : Finset ℕ :=
    (dom e).image (fun n => (invWordApply (w e) n).getD 0)
  have himg_card : ∀ e ∈ B, (img e).card = (dom e).card := by
    intro e he
    apply Finset.card_image_of_injOn
    intro n₁ hn₁ n₂ hn₂ heq
    have ⟨hn1_Icc, hn1_mod, _⟩ := Finset.mem_filter.mp hn₁
    have ⟨hn2_Icc, hn2_mod, _⟩ := Finset.mem_filter.mp hn₂
    rcases hmaps e he n₁ (Finset.mem_Icc.mp hn1_Icc).1 hn1_mod with ⟨m₁, hm₁, _⟩
    rcases hmaps e he n₂ (Finset.mem_Icc.mp hn2_Icc).1 hn2_mod with ⟨m₂, hm₂, _⟩
    dsimp only at heq
    rw [hm₁, hm₂] at heq
    simp only [Option.getD_some] at heq
    subst heq
    exact invWordApply_injective hm₁ hm₂
  have hdisj : Set.PairwiseDisjoint (↑B : Set ι) img := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rcases Finset.mem_image.mp hm₁ with ⟨n₁, hn₁, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨n₂, hn₂, hmeq⟩
    have ⟨hn1_Icc, hn1_mod, _⟩ := Finset.mem_filter.mp hn₁
    have ⟨hn2_Icc, hn2_mod, _⟩ := Finset.mem_filter.mp hn₂
    rcases hmaps e₁ he₁ n₁ (Finset.mem_Icc.mp hn1_Icc).1 hn1_mod with ⟨m₁, hm₁_eq, _⟩
    rcases hmaps e₂ he₂ n₂ (Finset.mem_Icc.mp hn2_Icc).1 hn2_mod with ⟨m₂, hm₂_eq, _⟩
    rw [hm₁_eq, hm₂_eq] at hmeq
    simp only [Option.getD_some] at hmeq
    subst hmeq
    exact invWordApply_disjoint_of_prefixFree (hpf e₁ he₁ e₂ he₂ hne) (hpf e₂ he₂ e₁ he₁ hne.symm) hm₁_eq hm₂_eq
  have hsub : B.biUnion img ⊆ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => m % M = r ∧ ReachesOne m) := by
    intro m hm
    rcases Finset.mem_biUnion.mp hm with ⟨e, he, hme⟩
    rcases Finset.mem_image.mp hme with ⟨n, hn, rfl⟩
    have ⟨hn_Icc, hn_mod, hn_reach⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_Icc).1
    rcases hmaps e he n hn1 hn_mod with ⟨m₀, hm₀, hm₀_mod⟩
    rw [hm₀, Option.getD_some]
    have hm_pos : 1 ≤ m₀ := invWordApply_pos hn1 hm₀
    have hm_le : m₀ ≤ ⌊x⌋₊ := by
      rw [Nat.le_floor_iff hx]
      have hn_le_R : (n : ℝ) ≤ scale e * x :=
        le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn_Icc).2) (Nat.floor_le (by dsimp only [scale]; positivity))
      exact invWordApply_le_of_mul_le hm₀ hn_le_R
    have hm_reach : ReachesOne m₀ := invWordApply_reachesOne hn1 hn_reach hm₀
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm₀_mod, hm_reach⟩
  calc
    ∑ e ∈ B, reachesOneModCount M (src e) (scale e * x)
        = ∑ e ∈ B, (dom e).card := rfl
    _ = ∑ e ∈ B, (img e).card := (Finset.sum_congr rfl (fun e he => himg_card e he)).symm
    _ = (B.biUnion img).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.Icc 1 ⌊x⌋₊).filter (fun m => m % M = r ∧ ReachesOne m)).card := Finset.card_le_card hsub
    _ = reachesOneModCount M r x := rfl

end Mod3PowAndInvWords

/-!
## 3. Engine B — Master Positive-Branch Strong-Induction Growth Theorem
-/

section PositiveBranchGrowth

open scoped Classical

/-- **Master Positive-Branch Strong-Induction Growth Theorem (Engine B)**:
given `K` nonnegative monotone functions `f : Fin K → ℝ → ℝ`, a positive exponent `γ > 0`,
scale bounds `0 < lam_min ≤ lam_max < 1`, a strictly positive sub-eigenvector `v : Fin K → ℝ`
(`∀ i, 0 < v i`), base witnesses `∀ i, 0 < f i X₀` (`1 ≤ X₀`), and a finite positive-branch
recursion for every `x ≥ X₀ / lam_min` whose `v`-weighted `λ^γ`-sum is `≥ v i`,
there exists `c > 0` such that `c * v i * x^γ ≤ f i x` for ALL `i` and ALL `x ≥ X₀`. -/
theorem krasikov_positive_branch_growth {K : ℕ} (f : Fin K → ℝ → ℝ)
    (hf_nn : ∀ i x, 0 ≤ f i x) (hf_mono : ∀ i, Monotone (f i))
    {γ X₀ lam_min lam_max : ℝ} (hγ : 0 < γ) (hX₀ : 1 ≤ X₀)
    (hmin_pos : 0 < lam_min) (hmin_le : lam_min ≤ lam_max) (hmax_lt : lam_max < 1)
    (v : Fin K → ℝ) (hv_pos : ∀ i, 0 < v i) (hbase : ∀ i, 0 < f i X₀)
    (hstep : ∀ (i : Fin K) (x : ℝ), X₀ / lam_min ≤ x →
      ∃ (m : ℕ) (j : Fin m → Fin K) (coeff lam : Fin m → ℝ),
        (∀ e, 0 ≤ coeff e) ∧
        (∀ e, lam_min ≤ lam e ∧ lam e ≤ lam_max) ∧
        (∑ e, coeff e * f (j e) (lam e * x) ≤ f i x) ∧
        (v i ≤ ∑ e, coeff e * v (j e) * (lam e) ^ γ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (i : Fin K) (x : ℝ), X₀ ≤ x → c * v i * x ^ γ ≤ f i x := by
  by_cases hK : K = 0
  · subst hK
    exact ⟨1, zero_lt_one, fun i => Fin.elim0 i⟩
  have : Nonempty (Fin K) := ⟨⟨0, Nat.pos_of_ne_zero hK⟩⟩
  set X₁ : ℝ := max (X₀ / lam_min) (2 / (1 - lam_max))
  have hX₁_ge_X₀ : X₀ ≤ X₁ := by
    have h1 : X₀ ≤ X₀ / lam_min := by
      rw [le_div_iff₀ hmin_pos]
      have hlam1 : lam_min ≤ 1 := le_trans hmin_le (le_of_lt hmax_lt)
      nlinarith
    exact le_trans h1 (le_max_left _ _)
  have hX₁_pos : 0 < X₁ := lt_of_lt_of_le (by linarith) hX₁_ge_X₀
  -- Pick `c > 0` working across the entire base window `[X₀, X₁]`
  let ratio (i : Fin K) : ℝ := f i X₀ / (v i * X₁ ^ γ)
  have hratio_pos : ∀ i : Fin K, 0 < ratio i := fun i =>
    div_pos (hbase i) (mul_pos (hv_pos i) (Real.rpow_pos_of_pos hX₁_pos γ))
  have hne_univ : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty
  let c : ℝ := (Finset.univ : Finset (Fin K)).inf' hne_univ ratio
  have hc_pos : 0 < c := by
    rw [Finset.lt_inf'_iff]
    intro i _; exact hratio_pos i
  have hc_le : ∀ i : Fin K, c ≤ ratio i := fun i =>
    Finset.inf'_le ratio (Finset.mem_univ i)
  refine ⟨c, hc_pos, ?_⟩
  -- Strong induction on `N = ⌊x⌋₊`
  have hind : ∀ N : ℕ, ∀ (i : Fin K) (x : ℝ), X₀ ≤ x → ⌊x⌋₊ = N → c * v i * x ^ γ ≤ f i x := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro i x hx hfl
      by_cases hwin : x ≤ X₁
      · have hx_pow : x ^ γ ≤ X₁ ^ γ :=
          Real.rpow_le_rpow (by linarith) hwin (le_of_lt hγ)
        have h1 : c * v i * x ^ γ ≤ c * v i * X₁ ^ γ :=
          mul_le_mul_of_nonneg_left hx_pow (mul_nonneg (le_of_lt hc_pos) (le_of_lt (hv_pos i)))
        have h2 : c * (v i * X₁ ^ γ) ≤ f i X₀ := by
          have hci := hc_le i
          dsimp only [ratio] at hci
          exact (le_div_iff₀ (mul_pos (hv_pos i) (Real.rpow_pos_of_pos hX₁_pos γ))).mp hci
        have h3 : f i X₀ ≤ f i x := hf_mono i hx
        linarith
      · push Not at hwin
        have hx_ge_div : X₀ / lam_min ≤ x := le_trans (le_max_left _ _) (le_of_lt hwin)
        have hx_ge_gap : 2 / (1 - lam_max) ≤ x := le_trans (le_max_right _ _) (le_of_lt hwin)
        have hx_pos : 0 < x := lt_of_lt_of_le (by linarith) hx
        rcases hstep i x hx_ge_div with ⟨m, j, coeff, lam, hcoeff_nn, hlam_rng, hrec, heig⟩
        have hbranch : ∀ e : Fin m,
            c * v (j e) * (lam e * x) ^ γ ≤ f (j e) (lam e * x) := by
          intro e
          have hlam_lo : lam_min ≤ lam e := (hlam_rng e).1
          have hlam_hi : lam e ≤ lam_max := (hlam_rng e).2
          have hlam_pos : 0 < lam e := lt_of_lt_of_le hmin_pos hlam_lo
          have harg_ge : X₀ ≤ lam e * x := by
            have h1 : X₀ ≤ lam_min * x := by
              have hdiv := (div_le_iff₀ hmin_pos).mp hx_ge_div
              linarith
            have h2 : lam_min * x ≤ lam e * x := mul_le_mul_of_nonneg_right hlam_lo (le_of_lt hx_pos)
            linarith
          have harg_lt_fl : ⌊lam e * x⌋₊ < N := by
            rw [← hfl]
            have h1 : lam e * x ≤ lam_max * x := mul_le_mul_of_nonneg_right hlam_hi (le_of_lt hx_pos)
            have h2 : 2 ≤ x * (1 - lam_max) := (div_le_iff₀ (by linarith)).mp hx_ge_gap
            have h3 : lam e * x < (⌊x⌋₊ : ℝ) := by
              have hfl_gt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
              linarith
            have hfl_le : (⌊lam e * x⌋₊ : ℝ) ≤ lam e * x := Nat.floor_le (by positivity)
            exact_mod_cast lt_of_le_of_lt hfl_le h3
          exact ih ⌊lam e * x⌋₊ harg_lt_fl (j e) (lam e * x) harg_ge rfl
        have hsum_le :
            ∑ e : Fin m, coeff e * (c * v (j e) * (lam e * x) ^ γ) ≤ f i x :=
          le_trans
            (Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hbranch e) (hcoeff_nn e)))
            hrec
        have hsum_eq :
            ∑ e : Fin m, coeff e * (c * v (j e) * (lam e * x) ^ γ) =
              c * x ^ γ * ∑ e : Fin m, coeff e * v (j e) * (lam e) ^ γ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro e _
          have hlam_pos : 0 < lam e := lt_of_lt_of_le hmin_pos (hlam_rng e).1
          rw [Real.mul_rpow (le_of_lt hlam_pos) (le_of_lt hx_pos)]
          ring
        rw [hsum_eq] at hsum_le
        have hmul_eig : c * x ^ γ * v i ≤ c * x ^ γ * ∑ e : Fin m, coeff e * v (j e) * (lam e) ^ γ :=
          mul_le_mul_of_nonneg_left heig (mul_nonneg (le_of_lt hc_pos) (Real.rpow_nonneg (le_of_lt hx_pos) γ))
        linarith
  intro i x hx
  exact hind ⌊x⌋₊ i x hx rfl

end PositiveBranchGrowth

/-!
## 4. Engine A — Discrete-Mellin Difference-Inequality Growth Theorem & `O(3^k)` Kernel Checker
-/

section DiscreteMellinEngine

open scoped Classical

private theorem discrete_mellin_shift_neg {π : ℝ → ℝ} (hnn : ∀ x, 0 ≤ π x)
    (hmono : Monotone π) (hzero : ∀ x, x < 1 → π x = 0)
    {ρ γ : ℝ} (hρ : 1 < ρ) (hγ : 0 < γ) (q N : ℕ) :
    ρ ^ (-((q : ℝ) * γ)) * (∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (ρ ^ t)) -
        (q : ℝ) * ρ ^ (-((N : ℝ) * γ)) * π (ρ ^ N) ≤
      ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (ρ ^ t / ρ ^ q) := by
  have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ
  have hterm_eq : ∀ t : ℕ, t < q → π (ρ ^ t / ρ ^ q) = 0 := by
    intro t ht
    apply hzero
    rw [div_lt_one (pow_pos hρ_pos q)]
    exact pow_lt_pow_right₀ hρ ht
  have hpow_div : ∀ t : ℕ, q ≤ t → ρ ^ t / ρ ^ q = ρ ^ (t - q) := by
    intro t ht
    rw [div_eq_iff (ne_of_gt (pow_pos hρ_pos q)), ← pow_add, Nat.sub_add_cancel ht]
  -- Evaluate the LHS sum cleanly depending on `q ≤ N` vs `N < q`
  by_cases hqN : q ≤ N
  · have hsplit :
        ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (ρ ^ t / ρ ^ q) =
          ∑ m ∈ Finset.range (N + 1 - q), ρ ^ (-(((m + q : ℕ) : ℝ) * γ)) * π (ρ ^ m) := by
      have hsplit_range :
          ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (ρ ^ t / ρ ^ q) =
            ∑ t ∈ Finset.range q, ρ ^ (-((t : ℝ) * γ)) * π (ρ ^ t / ρ ^ q) +
            ∑ m ∈ Finset.range (N + 1 - q), ρ ^ (-(((q + m : ℕ) : ℝ) * γ)) * π (ρ ^ (q + m) / ρ ^ q) := by
        have hadd : q + (N + 1 - q) = N + 1 := Nat.add_sub_of_le (by omega)
        conv_lhs => rw [← hadd, Finset.sum_range_add]
      rw [hsplit_range]
      have hfirst : ∑ t ∈ Finset.range q, ρ ^ (-((t : ℝ) * γ)) * π (ρ ^ t / ρ ^ q) = 0 := by
        apply Finset.sum_eq_zero; intro t ht
        rw [hterm_eq t (Finset.mem_range.mp ht), mul_zero]
      rw [hfirst, zero_add]
      apply Finset.sum_congr rfl; intro m _
      rw [hpow_div (q + m) (Nat.le_add_right q m), Nat.add_sub_cancel_left, Nat.add_comm q m]
    have hfactor :
        ∑ m ∈ Finset.range (N + 1 - q), ρ ^ (-(((m + q : ℕ) : ℝ) * γ)) * π (ρ ^ m) =
          ρ ^ (-((q : ℝ) * γ)) *
            ∑ m ∈ Finset.range (N + 1 - q), ρ ^ (-((m : ℝ) * γ)) * π (ρ ^ m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _
      rw [← mul_assoc, ← Real.rpow_add hρ_pos]
      congr 2; push_cast; ring
    rw [hsplit, hfactor]
    have hfull_split :
        ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (ρ ^ t) =
          ∑ m ∈ Finset.range (N + 1 - q), ρ ^ (-((m : ℝ) * γ)) * π (ρ ^ m) +
          ∑ j ∈ Finset.range q, ρ ^ (-(((N + 1 - q + j : ℕ) : ℝ) * γ)) * π (ρ ^ (N + 1 - q + j)) := by
      have hadd : (N + 1 - q) + q = N + 1 := Nat.sub_add_cancel (by omega)
      conv_lhs => rw [← hadd, Finset.sum_range_add]
    rw [hfull_split, mul_add]
    have htail :
        ρ ^ (-((q : ℝ) * γ)) *
          ∑ j ∈ Finset.range q, ρ ^ (-(((N + 1 - q + j : ℕ) : ℝ) * γ)) * π (ρ ^ (N + 1 - q + j)) ≤
        (q : ℝ) * ρ ^ (-((N : ℝ) * γ)) * π (ρ ^ N) := by
      rw [Finset.mul_sum]
      calc
        ∑ j ∈ Finset.range q,
            ρ ^ (-((q : ℝ) * γ)) * (ρ ^ (-(((N + 1 - q + j : ℕ) : ℝ) * γ)) * π (ρ ^ (N + 1 - q + j)))
            ≤ ∑ _j ∈ Finset.range q, (ρ ^ (-((N : ℝ) * γ)) * π (ρ ^ N)) := by
              apply Finset.sum_le_sum; intro j hj
              have hjq : j < q := Finset.mem_range.mp hj
              rw [← mul_assoc, ← Real.rpow_add hρ_pos]
              have hexp : -((q : ℝ) * γ) + -(((N + 1 - q + j : ℕ) : ℝ) * γ) ≤ -((N : ℝ) * γ) := by
                have hnat : N ≤ q + (N + 1 - q + j) := by omega
                have hR : (N : ℝ) ≤ (q : ℝ) + ((N + 1 - q + j : ℕ) : ℝ) := by exact_mod_cast hnat
                nlinarith
              have hpow_le : ρ ^ (-((q : ℝ) * γ) + -(((N + 1 - q + j : ℕ) : ℝ) * γ)) ≤
                  ρ ^ (-((N : ℝ) * γ)) :=
                Real.rpow_le_rpow_of_exponent_le (le_of_lt hρ) hexp
              have hpi_le : π (ρ ^ (N + 1 - q + j)) ≤ π (ρ ^ N) :=
                hmono (pow_le_pow_right₀ (le_of_lt hρ) (by omega))
              exact mul_le_mul hpow_le hpi_le (hnn _) (by positivity)
        _ = (q : ℝ) * ρ ^ (-((N : ℝ) * γ)) * π (ρ ^ N) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    linarith
  · -- Case `N < q`: RHS sum is `0`, and `ρ^(-qγ) * S N ≤ (N + 1) * ρ^(-Nγ) * π(ρ^N) ≤ q * ...`
    have hrhs0 : ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (ρ ^ t / ρ ^ q) = 0 := by
      apply Finset.sum_eq_zero; intro t ht
      rw [hterm_eq t (by have := Finset.mem_range.mp ht; omega), mul_zero]
    rw [hrhs0]
    have hbound :
        ρ ^ (-((q : ℝ) * γ)) * (∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (ρ ^ t)) ≤
          (q : ℝ) * ρ ^ (-((N : ℝ) * γ)) * π (ρ ^ N) := by
      rw [Finset.mul_sum]
      calc
        ∑ t ∈ Finset.range (N + 1), ρ ^ (-((q : ℝ) * γ)) * (ρ ^ (-((t : ℝ) * γ)) * π (ρ ^ t))
            ≤ ∑ _t ∈ Finset.range (N + 1), (ρ ^ (-((N : ℝ) * γ)) * π (ρ ^ N)) := by
              apply Finset.sum_le_sum; intro t ht
              have htN : t ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
              rw [← mul_assoc, ← Real.rpow_add hρ_pos]
              have hexp : -((q : ℝ) * γ) + -((t : ℝ) * γ) ≤ -((N : ℝ) * γ) := by
                have hR : (N : ℝ) ≤ (q : ℝ) + (t : ℝ) := by exact_mod_cast (by omega : N ≤ q + t)
                nlinarith
              exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (le_of_lt hρ) hexp)
                (hmono (pow_le_pow_right₀ (le_of_lt hρ) htN)) (hnn _) (by positivity)
        _ = ((N + 1 : ℕ) : ℝ) * (ρ ^ (-((N : ℝ) * γ)) * π (ρ ^ N)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (q : ℝ) * (ρ ^ (-((N : ℝ) * γ)) * π (ρ ^ N)) := by
              have hNq : ((N + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ q)
              exact mul_le_mul_of_nonneg_right hNq (mul_nonneg (by positivity) (hnn _))
        _ = (q : ℝ) * ρ ^ (-((N : ℝ) * γ)) * π (ρ ^ N) := by ring
    linarith

private theorem discrete_mellin_shift_pos {π : ℝ → ℝ} (hnn : ∀ x, 0 ≤ π x)
    {ρ γ : ℝ} (hρ : 1 < ρ) (d N : ℕ) (hbot : ∀ m < d, π (ρ ^ m) = 0) :
    ρ ^ ((d : ℝ) * γ) * (∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (ρ ^ t)) ≤
      ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (ρ ^ (t + d)) := by
  have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ
  have hrew :
      ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (ρ ^ (t + d)) =
        ρ ^ ((d : ℝ) * γ) *
          ∑ t ∈ Finset.range (N + 1), ρ ^ (-(((t + d : ℕ) : ℝ) * γ)) * π (ρ ^ (t + d)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _
    rw [← mul_assoc, ← Real.rpow_add hρ_pos]
    congr 2; push_cast; ring
  rw [hrew]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpad :
      ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (ρ ^ t) ≤
        ∑ m ∈ Finset.range (d + (N + 1)), ρ ^ (-((m : ℝ) * γ)) * π (ρ ^ m) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega : N + 1 ≤ d + (N + 1)))
      (fun m _ _ => mul_nonneg (by positivity) (hnn _))
  have hsplit :
      ∑ m ∈ Finset.range (d + (N + 1)), ρ ^ (-((m : ℝ) * γ)) * π (ρ ^ m) =
        ∑ m ∈ Finset.range d, ρ ^ (-((m : ℝ) * γ)) * π (ρ ^ m) +
        ∑ t ∈ Finset.range (N + 1), ρ ^ (-(((d + t : ℕ) : ℝ) * γ)) * π (ρ ^ (d + t)) :=
    Finset.sum_range_add _ d (N + 1)
  have hfirst : ∑ m ∈ Finset.range d, ρ ^ (-((m : ℝ) * γ)) * π (ρ ^ m) = 0 := by
    apply Finset.sum_eq_zero; intro m hm
    rw [hbot m (Finset.mem_range.mp hm), mul_zero]
  rw [hsplit, hfirst, zero_add] at hpad
  have hcomm :
      ∑ t ∈ Finset.range (N + 1), ρ ^ (-(((d + t : ℕ) : ℝ) * γ)) * π (ρ ^ (d + t)) =
        ∑ t ∈ Finset.range (N + 1), ρ ^ (-(((t + d : ℕ) : ℝ) * γ)) * π (ρ ^ (t + d)) := by
    apply Finset.sum_congr rfl; intro t _
    rw [Nat.add_comm d t]
  rwa [hcomm] at hpad

/-- **Master General Multi-Shift Discrete-Mellin Growth Theorem (Engine A)**:
given `K` nonnegative monotone functions `π : Fin K → ℝ → ℝ` vanishing on `(-∞, 1)`, a grid ratio
`ρ > 1`, exponent `γ > 0`, and a valid nonnegative-multiplier difference inequality
`0 ≤ ∑ i, u i * π i (ρ^t) - ∑ e_neg, w_neg e * π (i_neg e) (ρ^t / ρ^{q_neg e}) - ∑ e_pos, w_pos e * π (i_pos e) (ρ^{t + d_pos e})`
holding for all `t : ℕ` (with `π (i_pos e) (ρ^m) = 0` for `m < d_pos e`), if every class `i` has
nonpositive Mellin symbol and some witness class `i₀` has strictly negative Mellin symbol plus
`0 < π i₀ (ρ^m₀)`, and `0 < ∑ i, π i 1`, then
`∃ c > 0, ∀ X ≥ 1, c * (X : ℝ)^γ ≤ ∑ i, π i (X : ℝ)`. -/
theorem krasikov_discrete_mellin_growth {K m_neg m_pos : ℕ}
    (π : Fin K → ℝ → ℝ)
    (hnn : ∀ i x, 0 ≤ π i x) (hmono : ∀ i, Monotone (π i))
    (hzero : ∀ i x, x < 1 → π i x = 0)
    {ρ γ : ℝ} (hρ : 1 < ρ) (hγ : 0 < γ)
    (u : Fin K → ℝ)
    (i_neg : Fin m_neg → Fin K) (q_neg : Fin m_neg → ℕ) (w_neg : Fin m_neg → ℝ)
    (hw_neg : ∀ e, 0 ≤ w_neg e)
    (i_pos : Fin m_pos → Fin K) (d_pos : Fin m_pos → ℕ) (w_pos : Fin m_pos → ℝ)
    (hw_pos : ∀ e, 0 ≤ w_pos e)
    (hbot : ∀ e, ∀ m < d_pos e, π (i_pos e) (ρ ^ m) = 0)
    (hineq : ∀ t : ℕ,
      0 ≤ (∑ i : Fin K, u i * π i (ρ ^ t)) -
          (∑ e : Fin m_neg, w_neg e * π (i_neg e) (ρ ^ t / ρ ^ q_neg e)) -
          (∑ e : Fin m_pos, w_pos e * π (i_pos e) (ρ ^ (t + d_pos e))))
    (hsymbol_le : ∀ i : Fin K,
      u i -
        (∑ e ∈ Finset.univ.filter (fun e : Fin m_neg => i_neg e = i),
          w_neg e * ρ ^ (-((q_neg e : ℝ) * γ))) -
        (∑ e ∈ Finset.univ.filter (fun e : Fin m_pos => i_pos e = i),
          w_pos e * ρ ^ ((d_pos e : ℝ) * γ)) ≤ 0)
    {i₀ : Fin K} {m₀ : ℕ} (hwit : 0 < π i₀ (ρ ^ m₀))
    (hsymbol_lt :
      u i₀ -
        (∑ e ∈ Finset.univ.filter (fun e : Fin m_neg => i_neg e = i₀),
          w_neg e * ρ ^ (-((q_neg e : ℝ) * γ))) -
        (∑ e ∈ Finset.univ.filter (fun e : Fin m_pos => i_pos e = i₀),
          w_pos e * ρ ^ ((d_pos e : ℝ) * γ)) < 0)
    (hbase_one : 0 < ∑ i : Fin K, π i 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ γ ≤ ∑ i : Fin K, π i (X : ℝ) := by
  have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ
  let S (i : Fin K) (N : ℕ) : ℝ :=
    ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π i (ρ ^ t)
  have hS_nn : ∀ i N, 0 ≤ S i N := fun i N =>
    Finset.sum_nonneg (fun t _ => mul_nonneg (by positivity) (hnn i _))
  let sym (i : Fin K) : ℝ :=
    u i -
      (∑ e ∈ Finset.univ.filter (fun e : Fin m_neg => i_neg e = i),
        w_neg e * ρ ^ (-((q_neg e : ℝ) * γ))) -
      (∑ e ∈ Finset.univ.filter (fun e : Fin m_pos => i_pos e = i),
        w_pos e * ρ ^ ((d_pos e : ℝ) * γ))
  let C_top : ℝ := ∑ e : Fin m_neg, w_neg e * (q_neg e : ℝ)
  have hC_top_nn : 0 ≤ C_top :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (hw_neg e) (Nat.cast_nonneg _))
  -- Core grid bound for all `N ≥ m₀`
  have hgrid : ∀ N : ℕ, m₀ ≤ N →
      (-sym i₀) * (ρ ^ (-((m₀ : ℝ) * γ)) * π i₀ (ρ ^ m₀)) ≤
        C_top * ρ ^ (-((N : ℝ) * γ)) * (∑ i : Fin K, π i (ρ ^ N)) := by
    intro N hN
    have hsum_nn :
        0 ≤ ∑ t ∈ Finset.range (N + 1),
          ρ ^ (-((t : ℝ) * γ)) *
            ((∑ i : Fin K, u i * π i (ρ ^ t)) -
             (∑ e : Fin m_neg, w_neg e * π (i_neg e) (ρ ^ t / ρ ^ q_neg e)) -
             (∑ e : Fin m_pos, w_pos e * π (i_pos e) (ρ ^ (t + d_pos e)))) :=
      Finset.sum_nonneg (fun t _ => mul_nonneg (by positivity) (hineq t))
    -- Distribute `ρ^(-tγ)` and swap sums
    have hswap :
        ∑ t ∈ Finset.range (N + 1),
          ρ ^ (-((t : ℝ) * γ)) *
            ((∑ i : Fin K, u i * π i (ρ ^ t)) -
             (∑ e : Fin m_neg, w_neg e * π (i_neg e) (ρ ^ t / ρ ^ q_neg e)) -
             (∑ e : Fin m_pos, w_pos e * π (i_pos e) (ρ ^ (t + d_pos e)))) =
        (∑ i : Fin K, u i * S i N) -
        (∑ e : Fin m_neg, w_neg e *
          ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (i_neg e) (ρ ^ t / ρ ^ q_neg e)) -
        (∑ e : Fin m_pos, w_pos e *
          ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (i_pos e) (ρ ^ (t + d_pos e))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · congr 1
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          dsimp only [S]; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro t _; ring
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro e _
          apply Finset.sum_congr rfl; intro t _; ring
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro e _
        apply Finset.sum_congr rfl; intro t _; ring
    rw [hswap] at hsum_nn
    -- Apply `discrete_mellin_shift_neg` and `discrete_mellin_shift_pos`
    have hneg_lb :
        ∑ e : Fin m_neg, w_neg e *
          (ρ ^ (-((q_neg e : ℝ) * γ)) * S (i_neg e) N -
            (q_neg e : ℝ) * ρ ^ (-((N : ℝ) * γ)) * π (i_neg e) (ρ ^ N)) ≤
        ∑ e : Fin m_neg, w_neg e *
          ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (i_neg e) (ρ ^ t / ρ ^ q_neg e) :=
      Finset.sum_le_sum (fun e _ =>
        mul_le_mul_of_nonneg_left
          (discrete_mellin_shift_neg (hnn _) (hmono _) (hzero _) hρ hγ (q_neg e) N) (hw_neg e))
    have hpos_lb :
        ∑ e : Fin m_pos, w_pos e * (ρ ^ ((d_pos e : ℝ) * γ) * S (i_pos e) N) ≤
        ∑ e : Fin m_pos, w_pos e *
          ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ)) * π (i_pos e) (ρ ^ (t + d_pos e)) :=
      Finset.sum_le_sum (fun e _ =>
        mul_le_mul_of_nonneg_left
          (discrete_mellin_shift_pos (hnn _) hρ (d_pos e) N (hbot e)) (hw_pos e))
    -- Group negative and positive shifts by class `i`
    have hgroup_neg :
        ∑ e : Fin m_neg, w_neg e * (ρ ^ (-((q_neg e : ℝ) * γ)) * S (i_neg e) N) =
          ∑ i : Fin K,
            (∑ e ∈ Finset.univ.filter (fun e : Fin m_neg => i_neg e = i),
              w_neg e * ρ ^ (-((q_neg e : ℝ) * γ))) * S i N := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin K)))
        (g := i_neg) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro e he
      rw [(Finset.mem_filter.mp he).2]; ring
    have hgroup_pos :
        ∑ e : Fin m_pos, w_pos e * (ρ ^ ((d_pos e : ℝ) * γ) * S (i_pos e) N) =
          ∑ i : Fin K,
            (∑ e ∈ Finset.univ.filter (fun e : Fin m_pos => i_pos e = i),
              w_pos e * ρ ^ ((d_pos e : ℝ) * γ)) * S i N := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin K)))
        (g := i_pos) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro e he
      rw [(Finset.mem_filter.mp he).2]; ring
    have htop_le :
        ∑ e : Fin m_neg, w_neg e * ((q_neg e : ℝ) * ρ ^ (-((N : ℝ) * γ)) * π (i_neg e) (ρ ^ N)) ≤
          C_top * ρ ^ (-((N : ℝ) * γ)) * (∑ i : Fin K, π i (ρ ^ N)) := by
      dsimp only [C_top]
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_le_sum; intro e _
      have hpi_le : π (i_neg e) (ρ ^ N) ≤ ∑ i : Fin K, π i (ρ ^ N) :=
        Finset.single_le_sum (fun i _ => hnn i _) (Finset.mem_univ (i_neg e))
      have hfac_nn : 0 ≤ w_neg e * (q_neg e : ℝ) * ρ ^ (-((N : ℝ) * γ)) :=
        mul_nonneg (mul_nonneg (hw_neg e) (Nat.cast_nonneg _)) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hpi_le hfac_nn
      linarith only [hmul]
    have hneg_split :
        ∑ e : Fin m_neg, w_neg e *
          (ρ ^ (-((q_neg e : ℝ) * γ)) * S (i_neg e) N -
            (q_neg e : ℝ) * ρ ^ (-((N : ℝ) * γ)) * π (i_neg e) (ρ ^ N)) =
        (∑ e : Fin m_neg, w_neg e * (ρ ^ (-((q_neg e : ℝ) * γ)) * S (i_neg e) N)) -
        (∑ e : Fin m_neg, w_neg e * ((q_neg e : ℝ) * ρ ^ (-((N : ℝ) * γ)) * π (i_neg e) (ρ ^ N))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hcomb :
        0 ≤ (∑ i : Fin K, sym i * S i N) +
            C_top * ρ ^ (-((N : ℝ) * γ)) * (∑ i : Fin K, π i (ρ ^ N)) := by
      have hsym_sum :
          ∑ i : Fin K, sym i * S i N =
            (∑ i : Fin K, u i * S i N) -
            (∑ e : Fin m_neg, w_neg e * (ρ ^ (-((q_neg e : ℝ) * γ)) * S (i_neg e) N)) -
            (∑ e : Fin m_pos, w_pos e * (ρ ^ ((d_pos e : ℝ) * γ) * S (i_pos e) N)) := by
        rw [hgroup_neg, hgroup_pos]
        simp_rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        dsimp only [sym]; ring
      rw [hneg_split] at hneg_lb
      linarith only [hsum_nn, hneg_lb, hpos_lb, htop_le, hsym_sum]
    -- Isolate `i₀`: all other `sym i * S i N ≤ 0`
    have hsum_sym_le : ∑ i : Fin K, sym i * S i N ≤ sym i₀ * S i₀ N := by
      have hrew : ∑ i : Fin K, sym i * S i N =
          sym i₀ * S i₀ N + ∑ i ∈ Finset.univ.erase i₀, sym i * S i N :=
        (Finset.add_sum_erase Finset.univ (fun i => sym i * S i N) (Finset.mem_univ i₀)).symm
      rw [hrew]
      have herase : ∑ i ∈ Finset.univ.erase i₀, sym i * S i N ≤ 0 :=
        Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonpos_of_nonneg (hsymbol_le i) (hS_nn i N))
      linarith only [herase]
    have hS0_ge : ρ ^ (-((m₀ : ℝ) * γ)) * π i₀ (ρ ^ m₀) ≤ S i₀ N := by
      dsimp only [S]
      exact Finset.single_le_sum (s := Finset.range (N + 1)) (a := m₀)
        (f := fun (t : ℕ) => ρ ^ (-((t : ℝ) * γ)) * π i₀ (ρ ^ t))
        (fun t _ => mul_nonneg (by positivity) (hnn i₀ _))
        (Finset.mem_range.mpr (by omega))
    have hmul_S0 : (-sym i₀) * (ρ ^ (-((m₀ : ℝ) * γ)) * π i₀ (ρ ^ m₀)) ≤ (-sym i₀) * S i₀ N :=
      mul_le_mul_of_nonneg_left hS0_ge (by linarith only [hsymbol_lt])
    linarith only [hcomb, hsum_sym_le, hmul_S0]
  -- Deduce `0 < C_top` from `hgrid m₀`
  have hdelta_pos : 0 < (-sym i₀) * (ρ ^ (-((m₀ : ℝ) * γ)) * π i₀ (ρ ^ m₀)) :=
    mul_pos (by linarith only [hsymbol_lt]) (mul_pos (by positivity) hwit)
  have hC_top_pos : 0 < C_top := by
    have h0 := hgrid m₀ le_rfl
    by_contra hle
    have hC0 : C_top = 0 := le_antisymm (not_lt.mp hle) hC_top_nn
    rw [hC0, zero_mul, zero_mul] at h0
    linarith only [h0, hdelta_pos]
  let c₁ : ℝ := (-sym i₀) * (ρ ^ (-((m₀ : ℝ) * γ)) * π i₀ (ρ ^ m₀)) / C_top
  have hc₁_pos : 0 < c₁ := div_pos hdelta_pos hC_top_pos
  have hgrid_lb : ∀ N : ℕ, m₀ ≤ N → c₁ * (ρ ^ N) ^ γ ≤ ∑ i : Fin K, π i (ρ ^ N) := by
    intro N hN
    have h1 := hgrid N hN
    have hpow_inv : ρ ^ (-((N : ℝ) * γ)) = ((ρ ^ N) ^ γ)⁻¹ := by
      rw [← Real.rpow_natCast ρ N, ← Real.rpow_mul (le_of_lt hρ_pos), ← Real.rpow_neg (le_of_lt hρ_pos)]
    rw [hpow_inv] at h1
    dsimp only [c₁]
    have hdiv := (div_le_iff₀ hC_top_pos).mpr (by linarith only [h1] :
      (-sym i₀) * (ρ ^ (-((m₀ : ℝ) * γ)) * π i₀ (ρ ^ m₀)) ≤
        (((ρ ^ N) ^ γ)⁻¹ * (∑ i : Fin K, π i (ρ ^ N))) * C_top)
    have hmul := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg (pow_nonneg (le_of_lt hρ_pos) N) γ)
    have hne : (ρ ^ N) ^ γ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (pow_pos hρ_pos N) γ)
    have hsimp : (((ρ ^ N) ^ γ)⁻¹ * (∑ i : Fin K, π i (ρ ^ N))) * (ρ ^ N) ^ γ = ∑ i : Fin K, π i (ρ ^ N) := by
      field_simp [hne]
    linarith only [hmul, hsimp]
  -- Interpolate from grid points `ρ^N` to ALL `X : ℕ` with `1 ≤ X`
  let c : ℝ := min (c₁ * ρ ^ (-γ)) ((∑ i : Fin K, π i 1) / (ρ ^ m₀) ^ γ)
  have hc_pos : 0 < c :=
    lt_min (mul_pos hc₁_pos (by positivity)) (div_pos hbase_one (Real.rpow_pos_of_pos (pow_pos hρ_pos m₀) γ))
  refine ⟨c, hc_pos, ?_⟩
  intro X hX
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le zero_lt_one hX_ge1
  by_cases hbig : ρ ^ m₀ ≤ (X : ℝ)
  · have hlogρ_pos : 0 < Real.log ρ := Real.log_pos hρ
    let N : ℕ := ⌊Real.log (X : ℝ) / Real.log ρ⌋₊
    have hlogX_ge : (m₀ : ℝ) * Real.log ρ ≤ Real.log (X : ℝ) := by
      have h := Real.log_le_log (pow_pos hρ_pos m₀) hbig
      rwa [Real.log_pow] at h
    have hN_ge : m₀ ≤ N := by
      dsimp only [N]
      rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg hX_ge1) (le_of_lt hlogρ_pos)),
        le_div_iff₀ hlogρ_pos]
      exact hlogX_ge
    have hρN_le : ρ ^ N ≤ (X : ℝ) := by
      rw [← Real.log_le_log_iff (pow_pos hρ_pos N) hX_pos, Real.log_pow]
      have hfl : (N : ℝ) ≤ Real.log (X : ℝ) / Real.log ρ :=
        Nat.floor_le (div_nonneg (Real.log_nonneg hX_ge1) (le_of_lt hlogρ_pos))
      exact (le_div_iff₀ hlogρ_pos).mp hfl
    have hX_lt : (X : ℝ) < ρ ^ (N + 1) := by
      rw [← Real.log_lt_log_iff hX_pos (pow_pos hρ_pos (N + 1)), Real.log_pow]
      have hfl : Real.log (X : ℝ) / Real.log ρ < ((N + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      exact (div_lt_iff₀ hlogρ_pos).mp hfl
    have hXpow_le : (X : ℝ) ^ γ ≤ ρ ^ γ * (ρ ^ N) ^ γ := by
      have h1 : (X : ℝ) ^ γ ≤ (ρ ^ (N + 1)) ^ γ :=
        Real.rpow_le_rpow (le_of_lt hX_pos) (le_of_lt hX_lt) (le_of_lt hγ)
      have h2 : (ρ ^ (N + 1)) ^ γ = ρ ^ γ * (ρ ^ N) ^ γ := by
        rw [pow_succ', Real.mul_rpow (le_of_lt hρ_pos) (pow_nonneg (le_of_lt hρ_pos) N)]
      rwa [h2] at h1
    have hmono_sum : ∑ i : Fin K, π i (ρ ^ N) ≤ ∑ i : Fin K, π i (X : ℝ) :=
      Finset.sum_le_sum (fun i _ => hmono i hρN_le)
    have hc_le1 : c ≤ c₁ * ρ ^ (-γ) := min_le_left _ _
    have hcancel : c₁ * ρ ^ (-γ) * (ρ ^ γ * (ρ ^ N) ^ γ) = c₁ * (ρ ^ N) ^ γ := by
      rw [show c₁ * ρ ^ (-γ) * (ρ ^ γ * (ρ ^ N) ^ γ) = c₁ * (ρ ^ (-γ) * ρ ^ γ) * (ρ ^ N) ^ γ by ring,
        ← Real.rpow_add hρ_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    calc
      c * (X : ℝ) ^ γ ≤ (c₁ * ρ ^ (-γ)) * (ρ ^ γ * (ρ ^ N) ^ γ) :=
            mul_le_mul hc_le1 hXpow_le (Real.rpow_nonneg (le_of_lt hX_pos) γ) (by positivity)
      _ = c₁ * (ρ ^ N) ^ γ := hcancel
      _ ≤ ∑ i : Fin K, π i (ρ ^ N) := hgrid_lb N hN_ge
      _ ≤ ∑ i : Fin K, π i (X : ℝ) := hmono_sum
  · push Not at hbig
    have hXpow_le : (X : ℝ) ^ γ ≤ (ρ ^ m₀) ^ γ :=
      Real.rpow_le_rpow (le_of_lt hX_pos) (le_of_lt hbig) (le_of_lt hγ)
    have hc_le2 : c ≤ (∑ i : Fin K, π i 1) / (ρ ^ m₀) ^ γ := min_le_right _ _
    have hmono_sum : ∑ i : Fin K, π i 1 ≤ ∑ i : Fin K, π i (X : ℝ) :=
      Finset.sum_le_sum (fun i _ => hmono i hX_ge1)
    have h1 : c * (X : ℝ) ^ γ ≤ ((∑ i : Fin K, π i 1) / (ρ ^ m₀) ^ γ) * (ρ ^ m₀) ^ γ :=
      mul_le_mul hc_le2 hXpow_le (Real.rpow_nonneg (le_of_lt hX_pos) γ) (by positivity)
    rw [div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (pow_pos hρ_pos m₀) γ))] at h1
    exact le_trans h1 hmono_sum

/-- **Specialization of Engine A to Exact `mod 3^k` Difference Inequalities (`k ≥ 2`)**:
any nonnegative weights `u : Fin (3^k) → ℝ`, `y : Fin (3^(k-1)) → ℝ` with `y c ≤ u (c + j·3^(k-1))`,
brackets `0 < a_lo ≤ 2^(-γ)` and `0 < b_lo < (3/2)^γ`, and contraction
`u r ≤ a_lo * u (2r mod 3^k) + b_lo * [r % 9 ∈ {2, 8}] * y (((2r - 1)/3) mod 3^(k-1))`
for all `3 ∤ r` (strict at `r = 2`), yields an unconditional polynomial lower bound
`∃ c > 0, ∀ X ≥ 1, c * (X : ℝ)^γ ≤ (reachesOneCount X : ℝ)`. -/
theorem krasikov_mod3pow_diff_ineq {k : ℕ} (hk : 2 ≤ k) {γ a_lo b_lo : ℝ}
    (hγ0 : 0 < γ) (_hγ1 : γ < 1)
    (_ha_pos : 0 < a_lo) (ha_le : a_lo ≤ (2 : ℝ) ^ (-γ))
    (hb_pos : 0 < b_lo) (hb_lt : b_lo < (3 / 2 : ℝ) ^ γ)
    (u : Fin (3 ^ k) → ℝ) (hu_nn : ∀ r, 0 ≤ u r)
    (y : Fin (3 ^ (k - 1)) → ℝ) (hy_nn : ∀ c, 0 ≤ y c)
    (hy_le : ∀ (c : Fin (3 ^ (k - 1))) (j : Fin 3),
      c.val % 3 ≠ 0 →
        y c ≤ u ⟨c.val + j.val * 3 ^ (k - 1), by
          have h3pow : 3 ^ k = 3 * 3 ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
            ring
          have := c.isLt; have := j.isLt; nlinarith⟩)
    (hcontr : ∀ r : Fin (3 ^ k), r.val % 3 ≠ 0 →
      u r - a_lo * u ⟨mul2Mod3Pow k r.val, mul2Mod3Pow_lt k r.val⟩ -
        b_lo * (if r.val % 9 = 2 ∨ r.val % 9 = 8 then
          y ⟨((2 * r.val - 1) / 3) % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        else 0) ≤ 0)
    (hstrict2 :
      let r2 : Fin (3 ^ k) := ⟨2, by
        have : 9 ≤ 3 ^ k := by
          calc 9 = 3 ^ 2 := by decide
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
        omega⟩
      u r2 - a_lo * u ⟨mul2Mod3Pow k 2, mul2Mod3Pow_lt k 2⟩ -
        b_lo * y ⟨1 % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ γ ≤ (reachesOneCount X : ℝ) := by
  have h3pow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
    ring
  have h3k_ge9 : 9 ≤ 3 ^ k := by
    calc 9 = 3 ^ 2 := by decide
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h3m_ge3 : 3 ≤ 3 ^ (k - 1) := by
    calc 3 = 3 ^ 1 := by decide
    _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  -- Pick grid subdivision `q : ℕ` large enough that `ρ = 2^(1/q)` satisfies `b_lo ≤ ρ^(d_lo * γ)`
  -- and `ρ^d_lo ≤ 3/2` where `d_lo = ⌊q * log(3/2) / log 2⌋₊`
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hgap_pos : 0 < γ * Real.log (3 / 2 : ℝ) - Real.log b_lo := by
    have h1 := Real.log_lt_log hb_pos hb_lt
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 2)] at h1
    linarith
  obtain ⟨q, hq_big⟩ : ∃ q : ℕ, 1 ≤ q ∧
      γ * Real.log 2 / (q : ℝ) ≤ γ * Real.log (3 / 2 : ℝ) - Real.log b_lo := by
    let q0 : ℕ := max 1 (⌈γ * Real.log 2 / (γ * Real.log (3 / 2 : ℝ) - Real.log b_lo)⌉₊ + 1)
    refine ⟨q0, le_max_left _ _, ?_⟩
    have hq0_pos : (0 : ℝ) < (q0 : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    rw [div_le_iff₀ hq0_pos, ← div_le_iff₀' hgap_pos]
    have hle : (⌈γ * Real.log 2 / (γ * Real.log (3 / 2 : ℝ) - Real.log b_lo)⌉₊ : ℝ) ≤ (q0 : ℝ) := by
      have : ⌈γ * Real.log 2 / (γ * Real.log (3 / 2 : ℝ) - Real.log b_lo)⌉₊ ≤ q0 :=
        le_trans (Nat.le_succ _) (le_max_right _ _)
      exact_mod_cast this
    exact le_trans (Nat.le_ceil _) hle
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_big.1
  let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (q : ℝ))
  have hρ_gt1 : 1 < ρ := by
    dsimp only [ρ]
    exact Real.one_lt_rpow (by norm_num) (by positivity)
  have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ_gt1
  have hρ_pow_q : ρ ^ q = 2 := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hq_pos),
      Real.rpow_one]
  have hρ_neg_q : ρ ^ (-((q : ℝ) * γ)) = (2 : ℝ) ^ (-γ) := by
    dsimp only [ρ]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1; field_simp [ne_of_gt hq_pos]
  let d_lo : ℕ := ⌊(q : ℝ) * (Real.log (3 / 2 : ℝ) / Real.log 2)⌋₊
  have hρ_dlo_le : ρ ^ d_lo ≤ 3 / 2 := by
    rw [← Real.log_le_log_iff (pow_pos hρ_pos d_lo) (by norm_num)]
    rw [Real.log_pow]
    have hlogρ : Real.log ρ = Real.log 2 / (q : ℝ) := by
      dsimp only [ρ]; rw [Real.log_rpow (by norm_num)]; ring
    rw [hlogρ]
    have hfl : (d_lo : ℝ) ≤ (q : ℝ) * (Real.log (3 / 2 : ℝ) / Real.log 2) :=
      Nat.floor_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hfl (by positivity : (0 : ℝ) ≤ Real.log 2 / (q : ℝ))
    have hsimp : (q : ℝ) * (Real.log (3 / 2 : ℝ) / Real.log 2) * (Real.log 2 / (q : ℝ)) =
        Real.log (3 / 2 : ℝ) := by
      field_simp [ne_of_gt hq_pos, ne_of_gt hlog2_pos]
    linarith
  have hb_le_ρdlo : b_lo ≤ ρ ^ ((d_lo : ℝ) * γ) := by
    rw [← Real.log_le_log_iff hb_pos (Real.rpow_pos_of_pos hρ_pos _), Real.log_rpow hρ_pos]
    have hlogρ : Real.log ρ = Real.log 2 / (q : ℝ) := by
      dsimp only [ρ]; rw [Real.log_rpow (by norm_num)]; ring
    rw [hlogρ]
    have hgt : (q : ℝ) * (Real.log (3 / 2 : ℝ) / Real.log 2) - 1 < (d_lo : ℝ) :=
      Nat.sub_one_lt_floor _
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hgt) (by positivity : (0 : ℝ) ≤ γ * (Real.log 2 / (q : ℝ)))
    have hsimp : ((q : ℝ) * (Real.log (3 / 2 : ℝ) / Real.log 2) - 1) * (γ * (Real.log 2 / (q : ℝ))) =
        γ * Real.log (3 / 2 : ℝ) - γ * Real.log 2 / (q : ℝ) := by
      field_simp [ne_of_gt hq_pos, ne_of_gt hlog2_pos]
    have hrhs : (d_lo : ℝ) * γ * (Real.log 2 / (q : ℝ)) = (d_lo : ℝ) * (γ * (Real.log 2 / (q : ℝ))) := by ring
    linarith [hq_big.2]
  -- Define `π r x = if r % 3 ≠ 0 then reachesOneModCount (3^k) r x else 0`
  let π (r : Fin (3 ^ k)) (x : ℝ) : ℝ :=
    if r.val % 3 ≠ 0 then (reachesOneModCount (3 ^ k) r.val x : ℝ) else 0
  have hπ_nn : ∀ r x, 0 ≤ π r x := fun r x => by dsimp only [π]; split_ifs <;> positivity
  have hπ_mono : ∀ r, Monotone (π r) := by
    intro r x y hxy; dsimp only [π]; split_ifs
    · exact Nat.cast_le.mpr (reachesOneModCount_mono (3 ^ k) r.val hxy)
    · exact le_rfl
  have hπ_zero : ∀ r x, x < 1 → π r x = 0 := by
    intro r x hx; dsimp only [π]; split_ifs
    · rw [reachesOneModCount_eq_zero_of_lt_one (3 ^ k) r.val hx]; simp
    · rfl
  -- Effective weights on `Fin (3^k)` (zeroed on `3 ∣ r`) and `Fin (3^(k-1))` (zeroed on `3 ∣ c`)
  let u' (r : Fin (3 ^ k)) : ℝ := if r.val % 3 ≠ 0 then u r else 0
  let y' (c : Fin (3 ^ (k - 1))) : ℝ := if c.val % 3 ≠ 0 then y c else 0
  have hu'_nn : ∀ r, 0 ≤ u' r := fun r => by dsimp only [u']; split_ifs; exact hu_nn r; exact le_rfl
  have hy'_nn : ∀ c, 0 ≤ y' c := fun c => by dsimp only [y']; split_ifs; exact hy_nn c; exact le_rfl
  -- Negative shifts: for each `r : Fin (3^k)`, `w_neg r = u' r` on `i_neg r = inv2Mod3Pow k r`, `q_neg r = q`
  let i_neg (r : Fin (3 ^ k)) : Fin (3 ^ k) := ⟨inv2Mod3Pow k r.val, inv2Mod3Pow_lt r.isLt⟩
  -- Positive shifts: for each `c : Fin (3^(k-1))`, `w_pos c = y' c` on `i_pos c = oddTargetMod3Pow k c`, `d_pos c = d_lo`
  let i_pos (c : Fin (3 ^ (k - 1))) : Fin (3 ^ k) := ⟨oddTargetMod3Pow k c.val, oddTargetMod3Pow_lt⟩
  -- Verify bottom vanishing: for `m < d_lo`, `ρ^m < ρ^d_lo ≤ 3/2 < 2 ≤ oddTargetMod3Pow k c`
  have hbot : ∀ c : Fin (3 ^ (k - 1)), ∀ m < d_lo, π (i_pos c) (ρ ^ m) = 0 := by
    intro c m hm
    dsimp only [π, i_pos]
    split_ifs
    · have hge2 : 2 ≤ oddTargetMod3Pow k c.val := oddTargetMod3Pow_ge_two (by omega)
      have hρm_lt : ρ ^ m < (oddTargetMod3Pow k c.val : ℝ) := by
        have h1 : ρ ^ m < ρ ^ d_lo := pow_lt_pow_right₀ hρ_gt1 hm
        have h2 : (2 : ℝ) ≤ (oddTargetMod3Pow k c.val : ℝ) := by exact_mod_cast hge2
        linarith
      rw [reachesOneModCount_eq_zero_of_lt_residue (by omega) oddTargetMod3Pow_lt hρm_lt]
      simp
    · rfl
  -- Verify the combined inequality at every `t : ℕ`
  have hineq : ∀ t : ℕ,
      0 ≤ (∑ r : Fin (3 ^ k), u' r * π r (ρ ^ t)) -
          (∑ r : Fin (3 ^ k), u' r * π (i_neg r) (ρ ^ t / ρ ^ q)) -
          (∑ c : Fin (3 ^ (k - 1)), y' c * π (i_pos c) (ρ ^ (t + d_lo))) := by
    intro t
    have hx_nn : 0 ≤ ρ ^ t := pow_nonneg (le_of_lt hρ_pos) t
    have hdiff_split :
        (∑ r : Fin (3 ^ k), u' r * π r (ρ ^ t)) -
          (∑ r : Fin (3 ^ k), u' r * π (i_neg r) (ρ ^ t / ρ ^ q)) =
        ∑ r : Fin (3 ^ k), u' r * (π r (ρ ^ t) - π (i_neg r) (ρ ^ t / 2)) := by
      rw [hρ_pow_q, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [hdiff_split]
    -- Partition `r : Fin (3^k)` into 3-element fibers over `c : Fin (3^(k-1))`
    let e_fib : Fin (3 ^ (k - 1)) × Fin 3 ≃ Fin (3 ^ k) :=
      { toFun := fun p => ⟨p.1.val + p.2.val * 3 ^ (k - 1), by
          have := p.1.isLt; have := p.2.isLt; nlinarith⟩
        invFun := fun r =>
          (⟨r.val % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
           ⟨r.val / 3 ^ (k - 1), by
             rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 3))]
             have := r.isLt; linarith⟩)
        left_inv := fun p => by
          apply Prod.ext <;> apply Fin.ext <;> dsimp only
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
          · rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 3)),
              Nat.div_eq_of_lt p.1.isLt, zero_add]
        right_inv := fun r => by
          apply Fin.ext; dsimp only
          have := Nat.div_add_mod r.val (3 ^ (k - 1))
          linarith }
    rw [← Fintype.sum_equiv e_fib _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro c _
    by_cases hc3 : c.val % 3 ≠ 0
    · -- Nonzero mod 3 fiber: `u' (e_fib (c, j)) ≥ y c`, and `π r (x) - π (i_neg r) (x/2) ≥ 0`
      have hfib_mod3 : ∀ j : Fin 3, (e_fib (c, j)).val % 3 = c.val % 3 := by
        intro j
        dsimp only [e_fib, Equiv.coe_fn_mk]
        have h30 : 3 ^ (k - 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 (by omega : k - 1 ≠ 0))
        rw [Nat.add_mod, Nat.mul_mod, h30, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
      have hterm_ge : ∀ j : Fin 3,
          y c * (π (e_fib (c, j)) (ρ ^ t) - π (i_neg (e_fib (c, j))) (ρ ^ t / 2)) ≤
            u' (e_fib (c, j)) * (π (e_fib (c, j)) (ρ ^ t) - π (i_neg (e_fib (c, j))) (ρ ^ t / 2)) := by
        intro j
        have hmod3 : (e_fib (c, j)).val % 3 ≠ 0 := by rw [hfib_mod3 j]; exact hc3
        have hmod3_inv : inv2Mod3Pow k (e_fib (c, j)).val % 3 ≠ 0 :=
          inv2Mod3Pow_mod_three_ne_zero (by omega) (e_fib (c, j)).isLt hmod3
        have hdiff_nn : 0 ≤ π (e_fib (c, j)) (ρ ^ t) - π (i_neg (e_fib (c, j))) (ρ ^ t / 2) := by
          dsimp only [π, i_neg]
          simp only [hmod3, hmod3_inv, ne_eq, not_false_eq_true, ↓reduceIte]
          have h := reachesOneModCount_ge_inv2_mod3Pow (e_fib (c, j)).isLt hx_nn
          have hR : (reachesOneModCount (3 ^ k) (inv2Mod3Pow k (e_fib (c, j)).val) (ρ ^ t / 2) : ℝ) ≤
              (reachesOneModCount (3 ^ k) (e_fib (c, j)).val (ρ ^ t) : ℝ) := Nat.cast_le.mpr h
          linarith
        have hu_ge : y c ≤ u' (e_fib (c, j)) := by
          dsimp only [u']; simp only [hmod3, ne_eq, not_false_eq_true, ↓reduceIte]
          exact hy_le c j hc3
        exact mul_le_mul_of_nonneg_right hu_ge hdiff_nn
      have hsum_ge :
          y c * ∑ j : Fin 3, (π (e_fib (c, j)) (ρ ^ t) - π (i_neg (e_fib (c, j))) (ρ ^ t / 2)) ≤
            ∑ j : Fin 3, u' (e_fib (c, j)) * (π (e_fib (c, j)) (ρ ^ t) - π (i_neg (e_fib (c, j))) (ρ ^ t / 2)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun j _ => hterm_ge j)
      have hfib_eq :
          ∑ j : Fin 3, (π (e_fib (c, j)) (ρ ^ t) - π (i_neg (e_fib (c, j))) (ρ ^ t / 2)) =
            (reachesOneModCount (3 ^ k) (oddTargetMod3Pow k c.val) ((3 * ρ ^ t + 1) / 2) : ℝ) := by
        rw [← reachesOneModCount_fiber_exact_mod3Pow (by omega : 1 ≤ k) c.isLt hx_nn,
          ← Fin.sum_univ_eq_sum_range (fun j : ℕ =>
            ((reachesOneModCount (3 ^ k) (c.val + j * 3 ^ (k - 1)) (ρ ^ t) : ℝ) -
              (reachesOneModCount (3 ^ k) (inv2Mod3Pow k (c.val + j * 3 ^ (k - 1))) (ρ ^ t / 2) : ℝ))) 3]
        apply Finset.sum_congr rfl; intro j _
        have hmod3 : (c.val + j.val * 3 ^ (k - 1)) % 3 ≠ 0 := by
          have := hfib_mod3 j; dsimp only [e_fib, Equiv.coe_fn_mk] at this; omega
        have hmod3_inv : inv2Mod3Pow k (c.val + j.val * 3 ^ (k - 1)) % 3 ≠ 0 :=
          inv2Mod3Pow_mod_three_ne_zero (by omega) (e_fib (c, j)).isLt hmod3
        dsimp only [π, i_neg, e_fib, Equiv.coe_fn_mk]
        simp only [hmod3, hmod3_inv, ne_eq, not_false_eq_true, ↓reduceIte]
      have hup_le :
          π (i_pos c) (ρ ^ (t + d_lo)) ≤
            (reachesOneModCount (3 ^ k) (oddTargetMod3Pow k c.val) ((3 * ρ ^ t + 1) / 2) : ℝ) := by
        have hmod_tgt : oddTargetMod3Pow k c.val % 3 ≠ 0 := by
          have := oddTargetMod3Pow_mod_three (c := c.val) (by omega : 1 ≤ k); omega
        dsimp only [π, i_pos]
        simp only [hmod_tgt, ne_eq, not_false_eq_true, ↓reduceIte]
        have harg_le : ρ ^ (t + d_lo) ≤ (3 * ρ ^ t + 1) / 2 := by
          rw [pow_add]
          have h1 : ρ ^ t * ρ ^ d_lo ≤ ρ ^ t * (3 / 2) :=
            mul_le_mul_of_nonneg_left hρ_dlo_le hx_nn
          linarith
        exact Nat.cast_le.mpr (reachesOneModCount_mono (3 ^ k) (oddTargetMod3Pow k c.val) harg_le)
      have hy'_eq : y' c = y c := by dsimp only [y']; simp [hc3]
      rw [hy'_eq]
      rw [hfib_eq] at hsum_ge
      have hmul_up := mul_le_mul_of_nonneg_left hup_le (hy_nn c)
      linarith
    · -- `c ≡ 0 (mod 3)`: both `u' (e_fib (c, j)) = 0` and `y' c = 0`
      have hy0 : y' c = 0 := by dsimp only [y']; simp [hc3]
      have hu0 : ∀ j : Fin 3, u' (e_fib (c, j)) = 0 := by
        intro j
        have hmod3 : ¬ ((e_fib (c, j)).val % 3 ≠ 0) := by
          dsimp only [e_fib, Equiv.coe_fn_mk]
          have h30 : 3 ^ (k - 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 (by omega : k - 1 ≠ 0))
          have hmod : (c.val + j.val * 3 ^ (k - 1)) % 3 = c.val % 3 := by
            rw [Nat.add_mod, Nat.mul_mod, h30, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
          omega
        dsimp only [u']; simp [hmod3]
      rw [hy0, zero_mul, sub_zero]
      have hsum0 : ∑ j : Fin 3, u' (e_fib (c, j)) * (π (e_fib (c, j)) (ρ ^ t) - π (i_neg (e_fib (c, j))) (ρ ^ t / 2)) = 0 := by
        apply Finset.sum_eq_zero; intro j _; rw [hu0 j, zero_mul]
      linarith
  -- Compute exact fiber sums for the Mellin symbol at every `r : Fin (3^k)`
  have hneg_fiber : ∀ r : Fin (3 ^ k),
      ∑ s ∈ Finset.univ.filter (fun s : Fin (3 ^ k) => i_neg s = r),
        u' s * ρ ^ (-((q : ℝ) * γ)) =
      u' ⟨mul2Mod3Pow k r.val, mul2Mod3Pow_lt k r.val⟩ * (2 : ℝ) ^ (-γ) := by
    intro r
    let s0 : Fin (3 ^ k) := ⟨mul2Mod3Pow k r.val, mul2Mod3Pow_lt k r.val⟩
    have hflt : Finset.univ.filter (fun s : Fin (3 ^ k) => i_neg s = r) = {s0} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, i_neg, s0]
      constructor
      · intro h
        rw [← h, mul2_inv2Mod3Pow s.isLt]
      · intro h
        rw [h, inv2_mul2Mod3Pow r.isLt]
    rw [hflt, Finset.sum_singleton, hρ_neg_q]
  have hpos_fiber : ∀ r : Fin (3 ^ k),
      ∑ c ∈ Finset.univ.filter (fun c : Fin (3 ^ (k - 1)) => i_pos c = r),
        y' c * ρ ^ ((d_lo : ℝ) * γ) =
      (if r.val % 9 = 2 ∨ r.val % 9 = 8 then
        y ⟨((2 * r.val - 1) / 3) % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      else 0) * ρ ^ ((d_lo : ℝ) * γ) := by
    intro r
    by_cases h9 : r.val % 9 = 2 ∨ r.val % 9 = 8
    · simp only [h9, ↓reduceIte]
      have ⟨hc_lt, hc3, hot⟩ := oddTargetMod3Pow_of_mod_nine hk r.isLt h9
      let c0 : Fin (3 ^ (k - 1)) := ⟨((2 * r.val - 1) / 3) % 3 ^ (k - 1), hc_lt⟩
      have hflt : Finset.univ.filter (fun c : Fin (3 ^ (k - 1)) => i_pos c = r) = {c0} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, i_pos, c0]
        constructor
        · intro h
          rw [← h, oddTargetMod3Pow_inv (by omega) c.isLt]
        · intro h
          rw [h, hot]
      rw [hflt, Finset.sum_singleton]
      have hy'0 : y' c0 = y c0 := by dsimp only [y', c0]; simp [hc3]
      rw [hy'0]
    · simp only [h9, ↓reduceIte, zero_mul]
      apply Finset.sum_eq_zero; intro c hc
      have heq : oddTargetMod3Pow k c.val = r.val := congrArg Fin.val (Finset.mem_filter.mp hc).2
      have hc3 : ¬ (c.val % 3 ≠ 0) := by
        intro hne
        exact h9 (heq ▸ (oddTargetMod3Pow_mod_nine (c := c.val) hk).mpr hne)
      have hy0 : y' c = 0 := by dsimp only [y']; simp [hc3]
      rw [hy0, zero_mul]
  -- Verify Mellin symbol `≤ 0` for all `r`, and `< 0` at `r2 = 2`
  have hsym_le : ∀ r : Fin (3 ^ k),
      u' r -
        (∑ s ∈ Finset.univ.filter (fun s : Fin (3 ^ k) => i_neg s = r),
          u' s * ρ ^ (-((q : ℝ) * γ))) -
        (∑ c ∈ Finset.univ.filter (fun c : Fin (3 ^ (k - 1)) => i_pos c = r),
          y' c * ρ ^ ((d_lo : ℝ) * γ)) ≤ 0 := by
    intro r
    rw [hneg_fiber r, hpos_fiber r]
    by_cases hr3 : r.val % 3 ≠ 0
    · have h2r3 : mul2Mod3Pow k r.val % 3 ≠ 0 := mul2Mod3Pow_mod_three_ne_zero (by omega) hr3
      have hu1 : u' r = u r := by dsimp only [u']; simp [hr3]
      have hu2 : u' ⟨mul2Mod3Pow k r.val, mul2Mod3Pow_lt k r.val⟩ =
          u ⟨mul2Mod3Pow k r.val, mul2Mod3Pow_lt k r.val⟩ := by dsimp only [u']; simp [h2r3]
      rw [hu1, hu2]
      have h1 : a_lo * u ⟨mul2Mod3Pow k r.val, mul2Mod3Pow_lt k r.val⟩ ≤
          u ⟨mul2Mod3Pow k r.val, mul2Mod3Pow_lt k r.val⟩ * (2 : ℝ) ^ (-γ) := by
        have := mul_le_mul_of_nonneg_right ha_le (hu_nn ⟨mul2Mod3Pow k r.val, mul2Mod3Pow_lt k r.val⟩)
        linarith
      have h2 : b_lo * (if r.val % 9 = 2 ∨ r.val % 9 = 8 then
            y ⟨((2 * r.val - 1) / 3) % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          else 0) ≤
          (if r.val % 9 = 2 ∨ r.val % 9 = 8 then
            y ⟨((2 * r.val - 1) / 3) % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          else 0) * ρ ^ ((d_lo : ℝ) * γ) := by
        have hyn : 0 ≤ (if r.val % 9 = 2 ∨ r.val % 9 = 8 then
            y ⟨((2 * r.val - 1) / 3) % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          else 0) := by split_ifs; exact hy_nn _; exact le_rfl
        have := mul_le_mul_of_nonneg_right hb_le_ρdlo hyn
        linarith
      linarith [hcontr r hr3]
    · have hu0 : u' r = 0 := by dsimp only [u']; simp [hr3]
      have h9f : ¬ (r.val % 9 = 2 ∨ r.val % 9 = 8) := by omega
      rw [hu0]
      simp only [h9f, ↓reduceIte, zero_mul, sub_zero]
      have hnn1 : 0 ≤ u' ⟨mul2Mod3Pow k r.val, mul2Mod3Pow_lt k r.val⟩ * (2 : ℝ) ^ (-γ) :=
        mul_nonneg (hu'_nn _) (by positivity)
      linarith
  let r2 : Fin (3 ^ k) := ⟨2, by omega⟩
  have hsym_lt2 :
      u' r2 -
        (∑ s ∈ Finset.univ.filter (fun s : Fin (3 ^ k) => i_neg s = r2),
          u' s * ρ ^ (-((q : ℝ) * γ))) -
        (∑ c ∈ Finset.univ.filter (fun c : Fin (3 ^ (k - 1)) => i_pos c = r2),
          y' c * ρ ^ ((d_lo : ℝ) * γ)) < 0 := by
    rw [hneg_fiber r2, hpos_fiber r2]
    have hr3 : r2.val % 3 ≠ 0 := by dsimp only [r2]; decide
    have h2r3 : mul2Mod3Pow k r2.val % 3 ≠ 0 := mul2Mod3Pow_mod_three_ne_zero (by omega) hr3
    have h9t : r2.val % 9 = 2 ∨ r2.val % 9 = 8 := Or.inl rfl
    have hu1 : u' r2 = u r2 := by dsimp only [u']; simp [hr3]
    have hu2 : u' ⟨mul2Mod3Pow k r2.val, mul2Mod3Pow_lt k r2.val⟩ =
        u ⟨mul2Mod3Pow k r2.val, mul2Mod3Pow_lt k r2.val⟩ := by dsimp only [u']; simp [h2r3]
    rw [hu1, hu2]
    simp only [h9t, ↓reduceIte]
    have h1 : a_lo * u ⟨mul2Mod3Pow k 2, mul2Mod3Pow_lt k 2⟩ ≤
        u ⟨mul2Mod3Pow k 2, mul2Mod3Pow_lt k 2⟩ * (2 : ℝ) ^ (-γ) := by
      have := mul_le_mul_of_nonneg_right ha_le (hu_nn ⟨mul2Mod3Pow k 2, mul2Mod3Pow_lt k 2⟩)
      linarith
    have h2 : b_lo * y ⟨1 % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ≤
        y ⟨1 % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ * ρ ^ ((d_lo : ℝ) * γ) := by
      have := mul_le_mul_of_nonneg_right hb_le_ρdlo
        (hy_nn ⟨1 % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
      linarith
    simp only [r2] at h1 h2 ⊢
    rw [show (2 * 2 - 1) / 3 = 1 by decide]
    linarith [hstrict2]
  -- Witness `π r2 (ρ ^ q) = π r2 2 ≥ 1` and `∑ r, π r 1 ≥ π 1 1 ≥ 1`
  have hwit2 : 0 < π r2 (ρ ^ q) := by
    rw [hρ_pow_q]
    dsimp only [π, r2]
    simp only [show 2 % 3 ≠ 0 by decide, ne_eq, not_false_eq_true, ↓reduceIte]
    have h1 : 1 ≤ reachesOneModCount (3 ^ k) 2 (2 : ℝ) :=
      reachesOneModCount_pos_of_witness (n₀ := 2) (by decide) (Nat.mod_eq_of_lt (by omega))
        reachesOne_two (by norm_num)
    exact_mod_cast (lt_of_lt_of_le zero_lt_one h1)
  have hbase1 : 0 < ∑ r : Fin (3 ^ k), π r 1 := by
    let r1 : Fin (3 ^ k) := ⟨1, by omega⟩
    have h1_pos : 0 < π r1 1 := by
      dsimp only [π, r1]
      simp only [show 1 % 3 ≠ 0 by decide, ne_eq, not_false_eq_true, ↓reduceIte]
      have h1 : 1 ≤ reachesOneModCount (3 ^ k) 1 (1 : ℝ) :=
        reachesOneModCount_pos_of_witness (n₀ := 1) le_rfl (Nat.mod_eq_of_lt (by omega))
          reachesOne_one (by norm_num)
      exact_mod_cast (lt_of_lt_of_le zero_lt_one h1)
    exact lt_of_lt_of_le h1_pos (Finset.single_le_sum (fun r _ => hπ_nn r 1) (Finset.mem_univ r1))
  obtain ⟨c, hc_pos, hbound⟩ :=
    krasikov_discrete_mellin_growth π hπ_nn hπ_mono hπ_zero hρ_gt1 hγ0
      u' i_neg (fun _ => q) u' hu'_nn i_pos (fun _ => d_lo) y' hy'_nn hbot hineq
      hsym_le (i₀ := r2) (m₀ := q) hwit2 hsym_lt2 hbase1
  refine ⟨c, hc_pos, fun X hX => le_trans (hbound X hX) ?_⟩
  have hsum_le : ∑ r : Fin (3 ^ k), π r (X : ℝ) ≤ (reachesOneCount X : ℝ) := by
    have hle1 : ∑ r : Fin (3 ^ k), π r (X : ℝ) ≤
        ∑ r : Fin (3 ^ k), (reachesOneModCount (3 ^ k) r.val (X : ℝ) : ℝ) :=
      Finset.sum_le_sum (fun r _ => by dsimp only [π]; split_ifs; exact le_rfl; exact Nat.cast_nonneg _)
    have hle2 : ∑ r : Fin (3 ^ k), reachesOneModCount (3 ^ k) r.val (X : ℝ) ≤ reachesOneCount X :=
      sum_reachesOneModCount_le (3 ^ k) Finset.univ X
    have hle2R : ∑ r : Fin (3 ^ k), (reachesOneModCount (3 ^ k) r.val (X : ℝ) : ℝ) ≤ (reachesOneCount X : ℝ) := by
      exact_mod_cast hle2
    exact le_trans hle1 hle2R
  exact hsum_le

end DiscreteMellinEngine

/-!
## 5. Pure-`ℕ` `O(3^k)` Certificate Checker (`KrasikovMod3Cert`) and Unconditional Milestones
-/

/-- Pure-`ℕ` certificate for Krasikov–Lagarias `mod 3^k` difference-inequality lower bounds. -/
structure KrasikovMod3Cert where
  /-- Exponent `k ≥ 2` giving modulus `3^k`. -/
  k : ℕ
  /-- Rational target exponent `γ = γ_num / γ_den ∈ (0, 1)`. -/
  γ_num : ℕ
  γ_den : ℕ
  /-- Rational lower bounds `a_num / scale_den ≤ 2^(-γ)` and `b_num / scale_den < (3/2)^γ`. -/
  a_num : ℕ
  b_num : ℕ
  scale_den : ℕ
  /-- Nonnegative integer class weights `u[r]` (`r < 3^k`). -/
  u : Array ℕ
  /-- Nonnegative integer fiber weights `y[c]` (`c < 3^(k-1)`). -/
  y : Array ℕ

/-- Pure computable `O(3^k)` boolean verifier for `KrasikovMod3Cert`. -/
def KrasikovMod3Cert.check (C : KrasikovMod3Cert) : Bool :=
  let M := 3 ^ C.k
  let M1 := 3 ^ (C.k - 1)
  (2 ≤ C.k) &&
  (0 < C.γ_num) && (C.γ_num < C.γ_den) &&
  (0 < C.a_num) && (0 < C.b_num) && (0 < C.scale_den) &&
  (C.u.size == M) && (C.y.size == M1) &&
  (2 ^ C.γ_num * C.a_num ^ C.γ_den ≤ C.scale_den ^ C.γ_den) &&
  (2 ^ C.γ_num * C.b_num ^ C.γ_den < 3 ^ C.γ_num * C.scale_den ^ C.γ_den) &&
  ((List.range M1).all fun c =>
    if c % 3 == 0 then true
    else
      let yc := C.y.getD c 0
      (yc ≤ C.u.getD c 0) &&
      (yc ≤ C.u.getD (c + M1) 0) &&
      (yc ≤ C.u.getD (c + 2 * M1) 0)) &&
  ((List.range M).all fun r =>
    if r % 3 == 0 then true
    else
      let lhs := C.scale_den * C.u.getD r 0
      let rhs := C.a_num * C.u.getD (mul2Mod3Pow C.k r) 0 +
        C.b_num * (if r % 9 == 2 || r % 9 == 8 then C.y.getD (((2 * r - 1) / 3) % M1) 0 else 0)
      if r == 2 then lhs < rhs else lhs ≤ rhs)

section CertSoundness

open scoped Classical

private theorem rpow_bound_of_nat_pow_le {a D p q : ℕ} (ha : 0 < a) (hD : 0 < D) (hq : 0 < q)
    (h : 2 ^ p * a ^ q ≤ D ^ q) :
    (a : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hR : ((2 ^ p : ℕ) : ℝ) * ((a ^ q : ℕ) : ℝ) ≤ ((D ^ q : ℕ) : ℝ) := by exact_mod_cast h
  have hpow : ((a : ℝ) / (D : ℝ)) ^ q ≤ ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q := by
    rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) q,
      ← Real.rpow_mul (by norm_num), show -((p : ℝ) / (q : ℝ)) * (q : ℝ) = -(p : ℝ) by
        field_simp [ne_of_gt hq_pos],
      Real.rpow_neg (by norm_num), Real.rpow_natCast, div_le_iff₀ (pow_pos hD_pos q)]
    have hmul := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ p)⁻¹)
    have h2ne : (2 : ℝ) ^ p ≠ 0 := by positivity
    push_cast at hmul
    have hlhs : ((2 : ℝ) ^ p)⁻¹ * ((2 : ℝ) ^ p * (a : ℝ) ^ q) = (a : ℝ) ^ q := by
      field_simp [h2ne]
    rw [hlhs] at hmul
    linarith
  have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  rw [← Real.rpow_natCast ((a : ℝ) / (D : ℝ)) q, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (ne_of_gt hq_pos), Real.rpow_one,
    ← Real.rpow_natCast ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) q, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (ne_of_gt hq_pos), Real.rpow_one] at hle
  exact hle

private theorem rpow_bound_of_nat_pow_lt {b D p q : ℕ} (hb : 0 < b) (hD : 0 < D) (hq : 0 < q)
    (h : 2 ^ p * b ^ q < 3 ^ p * D ^ q) :
    (b : ℝ) / (D : ℝ) < (3 / 2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hR : ((2 ^ p : ℕ) : ℝ) * ((b ^ q : ℕ) : ℝ) < ((3 ^ p : ℕ) : ℝ) * ((D ^ q : ℕ) : ℝ) := by
    exact_mod_cast h
  have hpow : ((b : ℝ) / (D : ℝ)) ^ q < ((3 / 2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q := by
    rw [div_pow, ← Real.rpow_natCast ((3 / 2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) q,
      ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (ne_of_gt hq_pos),
      Real.rpow_natCast, div_pow, div_lt_div_iff₀ (pow_pos hD_pos q) (by positivity)]
    push_cast at hR
    linarith
  have hlt := Real.rpow_lt_rpow (by positivity) hpow (by positivity : (0 : ℝ) < 1 / (q : ℝ))
  rw [← Real.rpow_natCast ((b : ℝ) / (D : ℝ)) q, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (ne_of_gt hq_pos), Real.rpow_one,
    ← Real.rpow_natCast ((3 / 2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) q, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (ne_of_gt hq_pos), Real.rpow_one] at hlt
  exact hlt

/-- **Soundness of `KrasikovMod3Cert.check`**:
if `C.check = true` (verifiable in a single pure-kernel `rfl`), then unconditionally
`∃ c > 0, ∀ X ≥ 1, c * (X : ℝ) ^ (C.γ_num / C.γ_den) ≤ (reachesOneCount X : ℝ)`. -/
theorem krasikov_mod3_cert_sound (C : KrasikovMod3Cert) (hcheck : C.check = true) :
    ∃ c : ℝ, 0 < c ∧
      ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((C.γ_num : ℝ) / (C.γ_den : ℝ)) ≤ (reachesOneCount X : ℝ) := by
  unfold KrasikovMod3Cert.check at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hcheck
  rcases hcheck with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hγn⟩, hγd⟩, ha_pos⟩, hb_pos⟩, hD_pos⟩, _⟩, _⟩, ha_pow⟩, hb_pow⟩, hy_all⟩, hr_all⟩
  have hγq_pos : 0 < C.γ_den := lt_trans hγn hγd
  have hγ0 : 0 < (C.γ_num : ℝ) / (C.γ_den : ℝ) :=
    div_pos (Nat.cast_pos.mpr hγn) (Nat.cast_pos.mpr hγq_pos)
  have hγ1 : (C.γ_num : ℝ) / (C.γ_den : ℝ) < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr hγq_pos)]
    exact_mod_cast hγd
  have hD_pos_R : (0 : ℝ) < (C.scale_den : ℝ) := Nat.cast_pos.mpr hD_pos
  have ha_le : (C.a_num : ℝ) / (C.scale_den : ℝ) ≤ (2 : ℝ) ^ (-((C.γ_num : ℝ) / (C.γ_den : ℝ))) :=
    rpow_bound_of_nat_pow_le ha_pos hD_pos hγq_pos ha_pow
  have hb_lt : (C.b_num : ℝ) / (C.scale_den : ℝ) < (3 / 2 : ℝ) ^ ((C.γ_num : ℝ) / (C.γ_den : ℝ)) :=
    rpow_bound_of_nat_pow_lt hb_pos hD_pos hγq_pos hb_pow
  let uR (r : Fin (3 ^ C.k)) : ℝ := (C.u.getD r.val 0 : ℝ)
  let yR (c : Fin (3 ^ (C.k - 1))) : ℝ := (C.y.getD c.val 0 : ℝ)
  apply krasikov_mod3pow_diff_ineq hk hγ0 hγ1
    (div_pos (Nat.cast_pos.mpr ha_pos) hD_pos_R) ha_le
    (div_pos (Nat.cast_pos.mpr hb_pos) hD_pos_R) hb_lt
    uR (fun r => Nat.cast_nonneg _)
    yR (fun c => Nat.cast_nonneg _)
  · intro c j hc3
    have hc_ok := hy_all c.val c.isLt
    simp only [hc3, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc_ok
    dsimp only [yR, uR]
    fin_cases j
    · simpa using (Nat.cast_le (α := ℝ)).mpr hc_ok.1.1
    · simpa using (Nat.cast_le (α := ℝ)).mpr hc_ok.1.2
    · simpa using (Nat.cast_le (α := ℝ)).mpr hc_ok.2
  · intro r hr3
    have hr_ok := hr_all r.val r.isLt
    simp only [hr3, ↓reduceIte] at hr_ok
    have hle_nat :
        C.scale_den * C.u.getD r.val 0 ≤
          C.a_num * C.u.getD (mul2Mod3Pow C.k r.val) 0 +
            C.b_num * (if r.val % 9 = 2 ∨ r.val % 9 = 8 then
              C.y.getD (((2 * r.val - 1) / 3) % 3 ^ (C.k - 1)) 0 else 0) := by
      by_cases h9 : r.val % 9 = 2 ∨ r.val % 9 = 8
      · have h9b : (r.val % 9 == 2 || r.val % 9 == 8) = true := by
          rcases h9 with h9 | h9 <;> simp [h9]
        simp only [h9, ↓reduceIte]
        simp only [h9b, ↓reduceIte] at hr_ok
        split_ifs at hr_ok with h2
        · simp only [decide_eq_true_eq] at hr_ok; omega
        · simp only [decide_eq_true_eq] at hr_ok; exact hr_ok
      · have h9b : (r.val % 9 == 2 || r.val % 9 == 8) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨fun h => h9 (Or.inl h), fun h => h9 (Or.inr h)⟩
        simp only [h9, ↓reduceIte]
        simp only [h9b, Bool.false_eq_true, ↓reduceIte] at hr_ok
        split_ifs at hr_ok with h2
        · simp only [decide_eq_true_eq] at hr_ok; omega
        · simp only [decide_eq_true_eq] at hr_ok; exact hr_ok
    have hle_R :
        (C.scale_den : ℝ) * uR r ≤
          (C.a_num : ℝ) * uR ⟨mul2Mod3Pow C.k r.val, mul2Mod3Pow_lt C.k r.val⟩ +
            (C.b_num : ℝ) * (if r.val % 9 = 2 ∨ r.val % 9 = 8 then
              yR ⟨((2 * r.val - 1) / 3) % 3 ^ (C.k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
            else 0) := by
      dsimp only [uR, yR]
      split_ifs at hle_nat ⊢
      · exact_mod_cast hle_nat
      · exact_mod_cast hle_nat
    have hdiv := div_le_div_of_nonneg_right hle_R (le_of_lt hD_pos_R)
    have hlhs : (C.scale_den : ℝ) * uR r / (C.scale_den : ℝ) = uR r :=
      mul_div_cancel_left₀ _ (ne_of_gt hD_pos_R)
    rw [hlhs, add_div, ← div_mul_eq_mul_div, ← div_mul_eq_mul_div] at hdiv
    linarith
  · have h3k_ge9 : 9 ≤ 3 ^ C.k := by
      calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ C.k := Nat.pow_le_pow_right (by decide) hk
    have hr2_ok := hr_all 2 (by omega)
    have hr2_lt : C.scale_den * C.u.getD 2 0 <
        C.a_num * C.u.getD (mul2Mod3Pow C.k 2) 0 +
          C.b_num * C.y.getD (1 % 3 ^ (C.k - 1)) 0 := by
      simpa using hr2_ok
    have hlt_R :
        (C.scale_den : ℝ) * uR ⟨2, by omega⟩ <
          (C.a_num : ℝ) * uR ⟨mul2Mod3Pow C.k 2, mul2Mod3Pow_lt C.k 2⟩ +
            (C.b_num : ℝ) * yR ⟨1 % 3 ^ (C.k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
      dsimp only [uR, yR]; exact_mod_cast hr2_lt
    have hdiv := div_lt_div_of_pos_right hlt_R hD_pos_R
    have hlhs : (C.scale_den : ℝ) * uR ⟨2, by omega⟩ / (C.scale_den : ℝ) = uR ⟨2, by omega⟩ :=
      mul_div_cancel_left₀ _ (ne_of_gt hD_pos_R)
    rw [hlhs, add_div, ← div_mul_eq_mul_div, ← div_mul_eq_mul_div] at hdiv
    linarith

/-!
### Immediate Unconditional Milestones (`γ = 43/100 = 0.43` and `γ = 3/5 = 0.60`)
-/

/-- Exact `mod 9` (`k = 2`) certificate achieving `γ = 43 / 100 = 0.43` (beating Krasikov 1989's `3/7`). -/
def krasikovCertMod9 : KrasikovMod3Cert :=
  { k := 2
    γ_num := 43
    γ_den := 100
    a_num := 741
    b_num := 1189
    scale_den := 1000
    u := #[0, 67336, 91006, 0, 63904, 49796, 0, 36799, 86375]
    y := #[0, 36799, 49796] }

/-- Exact `mod 27` (`k = 3`) certificate achieving `γ = 3 / 5 = 0.60`. -/
def krasikovCertMod27 : KrasikovMod3Cert :=
  { k := 3
    γ_num := 3
    γ_den := 5
    a_num := 658
    b_num := 1274
    scale_den := 1000
    u := #[0, 46714, 71146, 0, 30359, 29673, 0, 20060, 46290,
           0, 45248, 61312, 0, 46111, 30638, 0, 19425, 91211,
           0, 40243, 68918, 0, 59917, 26380, 0, 17258, 70229]
    y := #[0, 40243, 61312, 0, 30359, 26380, 0, 17258, 46290] }

/-- **Unconditional Krasikov (1989) `ReachesOne` Lower Bound (`γ = 43 / 100 = 0.43`)**:
`∃ c > 0, ∀ X ≥ 1, c * X^(43/100) ≤ reachesOneCount X`. -/
theorem reachesOneCount_lower_bound_krasikov_1989 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((43 : ℝ) / 100) ≤ (reachesOneCount X : ℝ) := by
  simpa [krasikovCertMod9] using krasikov_mod3_cert_sound krasikovCertMod9 rfl

/-- **Unconditional `mod 27` `ReachesOne` Lower Bound (`γ = 3 / 5 = 0.60`)**:
`∃ c > 0, ∀ X ≥ 1, c * X^(3/5) ≤ reachesOneCount X`. -/
theorem reachesOneCount_lower_bound_mod27 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((3 : ℝ) / 5) ≤ (reachesOneCount X : ℝ) := by
  simpa [krasikovCertMod27] using krasikov_mod3_cert_sound krasikovCertMod27 rfl

end CertSoundness

/-!
## 6. Compressed `3^(k-1)` `TriTree` Engine A, Chunked `checkRange`, and `KrasikovCert`

This section implements the exact `2×`-compressed residue-class system on the `3^(k-1)` classes
`m(i) = 3 * i + 2 (mod 3^k)`, eliminating all `r ≡ 1 (mod 3)` states with zero loss in `γ`,
backed by an MSB-first radix-3 tree (`TriTree`) for `O(k)` kernel lookup and chunked `checkRange`
verification scaling cleanly to `k = 11` (`N = 59,049`) and `k = 12` (`N = 177,147`).
-/

/-- MSB-first radix-3 tree of depth `d` storing `3^d` natural-number weights with `O(d)` kernel lookup. -/
inductive TriTree : Type
  | leaf (v : ℕ) : TriTree
  | node (t0 t1 t2 : TriTree) : TriTree

/-- Kernel-fast minimum on `ℕ` avoiding `Decidable`/`Min` typeclass overhead during reduction. -/
def natMin (a b : ℕ) : ℕ :=
  match Nat.ble a b with
  | true => a
  | false => b

theorem natMin_eq_min (a b : ℕ) : natMin a b = min a b := by
  unfold natMin
  cases h : Nat.ble a b with
  | true =>
    have hle : a ≤ b := Nat.ble_eq.mp h
    exact (min_eq_left hle).symm
  | false =>
    have hgt : b < a := by
      by_contra hle
      have h1 : a ≤ b := by omega
      have h2 : Nat.ble a b = true := Nat.ble_eq.mpr h1
      rw [h2] at h; cases h
    exact (min_eq_right (le_of_lt hgt)).symm

/-- Fast MSB-first `O(d)` lookup helper passing `stride = 3^(d-1)` down the recursion. -/
def TriTree.getAux : ℕ → ℕ → TriTree → ℕ → ℕ
  | 0,     _,      TriTree.leaf v,        _ => v
  | d + 1, stride, TriTree.node t0 t1 t2, i =>
      match Nat.blt i stride with
      | true => TriTree.getAux d (stride / 3) t0 i
      | false =>
        match Nat.blt i (2 * stride) with
        | true => TriTree.getAux d (stride / 3) t1 (i - stride)
        | false => TriTree.getAux d (stride / 3) t2 (i - 2 * stride)
  | _,     _,      _,                     _ => 0

/-- MSB-first `O(d)` kernel lookup on a depth-`d` ternary tree of size `3^d`. -/
def TriTree.get (d : ℕ) (t : TriTree) (i : ℕ) : ℕ :=
  TriTree.getAux d (3 ^ (d - 1)) t i

/-- `O(d)` 3-lift minimum accessing the three top-level subtrees `t0, t1, t2` at index `r < 3^(d-1)`. -/
def TriTree.min3 (d : ℕ) (t : TriTree) (r : ℕ) : ℕ :=
  match d, t with
  | d' + 1, TriTree.node t0 t1 t2 =>
      let s := 3 ^ (d' - 1)
      natMin (TriTree.getAux d' s t0 r)
        (natMin (TriTree.getAux d' s t1 r) (TriTree.getAux d' s t2 r))
  | _, _ => 0

/-- Compressed `×4 (mod 3^k)` index transition on `Fin (3^(k-1))` encoding `m(i) = 3 * i + 2`. -/
def next4 (k i : ℕ) : ℕ :=
  (4 * i + 2) % 3 ^ (k - 1)

/-- Compressed branch-(D1) lift index on `Fin (3^(k-2))` for `i ≡ 0 (mod 3)`. -/
def r1 (k i : ℕ) : ℕ :=
  (4 * (i / 3)) % 3 ^ (k - 2)

/-- Compressed branch-(D3) lift index on `Fin (3^(k-2))` for `i ≡ 2 (mod 3)`. -/
def r3 (k i : ℕ) : ℕ :=
  (2 * (i / 3) + 1) % 3 ^ (k - 2)

/-- Pure-integer certificate for the `2×`-compressed `3^(k-1)` Krasikov–Lagarias system `L_k^{NT}(λ)`.
One single certificate feeds both Engine A (`reachesOneCount_lower_bound_of_cert`) and Engine B
(`piStar_lower_bound_of_cert`). -/
structure KrasikovCert where
  /-- Level `k ≥ 2`, giving `N = 3^(k-1)` compressed residue classes `3 * i + 2 (mod 3^k)`. -/
  k     : ℕ
  /-- Numerator of rational `λ = p_lam / q_lam ∈ (1, 2]`. -/
  p_lam : ℕ
  /-- Denominator of rational `λ = p_lam / q_lam ∈ (1, 2]`. -/
  q_lam : ℕ
  /-- Numerator of rational lower convergent `p_a / q_a ≤ log₂ 3` (`2^p_a ≤ 3^q_a`, `q_a < p_a < 2*q_a`). -/
  p_a   : ℕ
  /-- Denominator of rational lower convergent `p_a / q_a ≤ log₂ 3`. -/
  q_a   : ℕ
  /-- Numerator of target rational exponent `γ = g_num / g_den ≤ log₂ λ`. -/
  g_num : ℕ
  /-- Denominator of target rational exponent `γ = g_num / g_den ≤ log₂ λ`. -/
  g_den : ℕ
  /-- Common positive integer weight scale `W_lhs > 0`. -/
  W_lhs : ℕ
  /-- Integer weight with `W_4 / W_lhs ≤ λ^(-2)`. -/
  W_4   : ℕ
  /-- Integer weight with `W_34 / W_lhs ≤ λ^(-(2*q_a - p_a)/q_a) ≤ λ^(log₂ 3 - 2)`. -/
  W_34  : ℕ
  /-- Integer weight with `W_32 / W_lhs ≤ λ^((p_a - q_a)/q_a) ≤ λ^(log₂ 3 - 1)`. -/
  W_32  : ℕ
  /-- Positive integer lower bound `1 ≤ c_min ≤ c(i)` for all `i < 3^(k-1)`. -/
  c_min : ℕ
  /-- Integer upper bound `c(i) ≤ c_max` for all `i < 3^(k-1)`. -/
  c_max : ℕ
  /-- Depth-`(k-1)` MSB-first ternary tree of integer weights `c(i)`. -/
  cTree : TriTree

/-- Pure-integer scalar parameter verifier for `KrasikovCert` (zero `Real.log` or floating point). -/
def KrasikovCert.checkParams (cert : KrasikovCert) : Bool :=
  Nat.ble 2 cert.k &&
  Nat.blt 0 cert.q_lam &&
  Nat.blt cert.q_lam cert.p_lam &&
  Nat.ble cert.p_lam (2 * cert.q_lam) &&
  Nat.blt 0 cert.q_a &&
  Nat.blt cert.q_a cert.p_a &&
  Nat.blt cert.p_a (2 * cert.q_a) &&
  Nat.ble (2 ^ cert.p_a) (3 ^ cert.q_a) &&
  Nat.blt 0 cert.g_den &&
  Nat.blt 0 cert.W_lhs &&
  Nat.ble 1 cert.c_min &&
  Nat.ble cert.c_min cert.c_max &&
  Nat.ble (2 ^ cert.g_num * cert.q_lam ^ cert.g_den) (cert.p_lam ^ cert.g_den) &&
  Nat.ble (cert.W_4 * cert.p_lam ^ 2) (cert.W_lhs * cert.q_lam ^ 2) &&
  Nat.ble (cert.W_34 ^ cert.q_a * cert.p_lam ^ (2 * cert.q_a - cert.p_a))
    (cert.W_lhs ^ cert.q_a * cert.q_lam ^ (2 * cert.q_a - cert.p_a)) &&
  Nat.ble (cert.W_32 ^ cert.q_a * cert.q_lam ^ (cert.p_a - cert.q_a))
    (cert.W_lhs ^ cert.q_a * cert.p_lam ^ (cert.p_a - cert.q_a))

/-- Pure `ℕ` per-index verifier for `KrasikovCert` (`O(k)` kernel work per index). -/
def checkIdx (cert : KrasikovCert) (i : ℕ) : Bool :=
  let d := cert.k - 1
  let ci := TriTree.get d cert.cTree i
  match Nat.ble cert.c_min ci, Nat.ble ci cert.c_max with
  | true, true =>
    let rhs0 := TriTree.get d cert.cTree (next4 cert.k i) * cert.W_4
    let rhs :=
      match i % 3 with
      | 0 => rhs0 + TriTree.min3 d cert.cTree (r1 cert.k i) * cert.W_34
      | 2 => rhs0 + TriTree.min3 d cert.cTree (r3 cert.k i) * cert.W_32
      | _ => rhs0
    Nat.blt (ci * cert.W_lhs) rhs
  | _, _ => false

/-- Chunked range verifier checking `checkIdx cert i = true` for `lo ≤ i < lo + len`. -/
def checkRange (cert : KrasikovCert) (lo len : ℕ) : Bool :=
  match len with
  | 0 => true
  | n + 1 => checkIdx cert lo && checkRange cert (lo + 1) n

section CompressedEngineA

open scoped Classical

private theorem TriTree.getAux_zero_eq (s1 s2 : ℕ) (t : TriTree) (i : ℕ) :
    TriTree.getAux 0 s1 t i = TriTree.getAux 0 s2 t i := by
  cases t <;> rfl

theorem TriTree.get_succ_node (d : ℕ) (t0 t1 t2 : TriTree) (i : ℕ) :
    TriTree.get (d + 1) (TriTree.node t0 t1 t2) i =
      if i < 3 ^ d then TriTree.get d t0 i
      else if i < 2 * 3 ^ d then TriTree.get d t1 (i - 3 ^ d)
      else TriTree.get d t2 (i - 2 * 3 ^ d) := by
  unfold TriTree.get
  simp only [Nat.add_sub_cancel, TriTree.getAux]
  cases h1 : Nat.blt i (3 ^ d) with
  | true =>
    have hlt1 : i < 3 ^ d := Nat.blt_eq.mp h1
    simp only [hlt1, ↓reduceIte]
    cases d with
    | zero => exact TriTree.getAux_zero_eq _ _ _ _
    | succ d' =>
      have hdiv : 3 ^ (d' + 1) / 3 = 3 ^ d' := by
        rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
      simp only [Nat.add_sub_cancel, hdiv]
  | false =>
    have hge1 : ¬ (i < 3 ^ d) := by
      intro hlt; have := Nat.blt_eq.mpr hlt; rw [this] at h1; cases h1
    simp only [hge1, ↓reduceIte]
    cases h2 : Nat.blt i (2 * 3 ^ d) with
    | true =>
      have hlt2 : i < 2 * 3 ^ d := Nat.blt_eq.mp h2
      simp only [hlt2, ↓reduceIte]
      cases d with
      | zero => exact TriTree.getAux_zero_eq _ _ _ _
      | succ d' =>
        have hdiv : 3 ^ (d' + 1) / 3 = 3 ^ d' := by
          rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
        simp only [Nat.add_sub_cancel, hdiv]
    | false =>
      have hge2 : ¬ (i < 2 * 3 ^ d) := by
        intro hlt; have := Nat.blt_eq.mpr hlt; rw [this] at h2; cases h2
      simp only [hge2, ↓reduceIte]
      cases d with
      | zero => exact TriTree.getAux_zero_eq _ _ _ _
      | succ d' =>
        have hdiv : 3 ^ (d' + 1) / 3 = 3 ^ d' := by
          rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
        simp only [Nat.add_sub_cancel, hdiv]

theorem three_mul_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    3 * 3 ^ (k - 1) = 3 ^ k := by
  calc 3 * 3 ^ (k - 1) = 3 ^ (k - 1) * 3 := mul_comm _ _
    _ = 3 ^ (k - 1 + 1) := (Nat.pow_succ 3 (k - 1)).symm
    _ = 3 ^ k := by rw [Nat.sub_add_cancel hk]

theorem three_mul_pow_sub_two {k : ℕ} (hk : 2 ≤ k) :
    3 * 3 ^ (k - 2) = 3 ^ (k - 1) := by
  have h1 : 1 ≤ k - 1 := by omega
  have h2 : k - 1 - 1 = k - 2 := by omega
  simpa [h2] using three_mul_pow_sub_one h1

theorem TriTree.min3_eq_min_get (d : ℕ) (t0 t1 t2 : TriTree) {r : ℕ} (hr : r < 3 ^ d) :
    TriTree.min3 (d + 1) (TriTree.node t0 t1 t2) r =
      min (TriTree.get (d + 1) (TriTree.node t0 t1 t2) r)
        (min (TriTree.get (d + 1) (TriTree.node t0 t1 t2) (r + 3 ^ d))
             (TriTree.get (d + 1) (TriTree.node t0 t1 t2) (r + 2 * 3 ^ d))) := by
  dsimp only [TriTree.min3]
  rw [natMin_eq_min, natMin_eq_min,
    TriTree.get_succ_node, TriTree.get_succ_node, TriTree.get_succ_node]
  have h1 : ¬ (r + 3 ^ d < 3 ^ d) := by omega
  have h2 : r + 3 ^ d < 2 * 3 ^ d := by omega
  have h3 : ¬ (r + 2 * 3 ^ d < 3 ^ d) := by omega
  have h4 : ¬ (r + 2 * 3 ^ d < 2 * 3 ^ d) := by omega
  simp only [hr, h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel]
  rfl

theorem TriTree.get_succ_leaf (d v i : ℕ) :
    TriTree.get (d + 1) (TriTree.leaf v) i = 0 := rfl

theorem checkRange_sound {cert : KrasikovCert} {lo len : ℕ}
    (h : checkRange cert lo len = true) :
    ∀ i, lo ≤ i → i < lo + len → checkIdx cert i = true := by
  induction len generalizing lo with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro i h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem checkRange_append {cert : KrasikovCert} {lo a b : ℕ}
    (ha : checkRange cert lo a = true) (hb : checkRange cert (lo + a) b = true) :
    checkRange cert lo (a + b) = true := by
  induction a generalizing lo with
  | zero => simpa [Nat.zero_add, Nat.add_zero] using hb
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [checkRange, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 n] using hb)⟩

theorem checkRange_append3 {cert : KrasikovCert} {lo a b c : ℕ}
    (ha : checkRange cert lo a = true)
    (hb : checkRange cert (lo + a) b = true)
    (hc : checkRange cert (lo + a + b) c = true) :
    checkRange cert lo (a + b + c) = true :=
  checkRange_append (checkRange_append ha hb) (by simpa [Nat.add_assoc] using hc)

/-!
### Lemma 1.1: Exact Modular Identifications and Bijectivity of `next4`, `r1`, `r3`
-/

theorem next4_lt (k i : ℕ) : next4 k i < 3 ^ (k - 1) :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem r1_lt (k i : ℕ) : r1 k i < 3 ^ (k - 2) :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem r3_lt (k i : ℕ) : r3 k i < 3 ^ (k - 2) :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem three_mul_next4_add_two {k i : ℕ} (hk : 1 ≤ k) :
    3 * next4 k i + 2 = (4 * (3 * i + 2)) % 3 ^ k := by
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
  let q0 := (4 * i + 2) / 3 ^ (k - 1)
  have hdiv : 4 * i + 2 = 3 ^ (k - 1) * q0 + next4 k i := by
    simpa [next4, q0] using (Nat.div_add_mod (4 * i + 2) (3 ^ (k - 1))).symm
  have h4 : 4 * (3 * i + 2) = 3 ^ k * q0 + (3 * next4 k i + 2) := by
    calc 4 * (3 * i + 2) = 3 * (4 * i + 2) + 2 := by ring
      _ = 3 * (3 ^ (k - 1) * q0 + next4 k i) + 2 := by rw [hdiv]
      _ = (3 * 3 ^ (k - 1)) * q0 + (3 * next4 k i + 2) := by ring
      _ = 3 ^ k * q0 + (3 * next4 k i + 2) := by rw [hpow]
  have hlt : 3 * next4 k i + 2 < 3 ^ k := by
    have := next4_lt k i; omega
  rw [h4, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem three_mul_next4_add_two_eq_mul2_mul2 {k i : ℕ} (hk : 1 ≤ k) :
    3 * next4 k i + 2 = mul2Mod3Pow k (mul2Mod3Pow k (3 * i + 2)) := by
  rw [three_mul_next4_add_two hk]
  unfold mul2Mod3Pow
  have h : (2 * ((2 * (3 * i + 2)) % 3 ^ k)) % 3 ^ k = (2 * (2 * (3 * i + 2))) % 3 ^ k := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h, show 2 * (2 * (3 * i + 2)) = 4 * (3 * i + 2) by ring]

theorem inv2_inv2_three_mul_next4_add_two {k i : ℕ} (hk : 1 ≤ k) (hi : i < 3 ^ (k - 1)) :
    inv2Mod3Pow k (inv2Mod3Pow k (3 * next4 k i + 2)) = 3 * i + 2 := by
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
  have hlt : 3 * i + 2 < 3 ^ k := by omega
  rw [three_mul_next4_add_two_eq_mul2_mul2 hk,
    inv2_mul2Mod3Pow (mul2Mod3Pow_lt k (3 * i + 2)), inv2_mul2Mod3Pow hlt]

theorem next4_mod_three_of_mod_three_eq_one {k i : ℕ} (hk : 2 ≤ k) (hi : i % 3 = 1) :
    next4 k i % 3 = 0 := by
  unfold next4
  have h3dvd : 3 ∣ 3 ^ (k - 1) := dvd_pow_self 3 (by omega : k - 1 ≠ 0)
  rw [Nat.mod_mod_of_dvd _ h3dvd]
  omega

theorem next4_bijective {k : ℕ} (hk : 1 ≤ k) :
    Function.Bijective (fun i : Fin (3 ^ (k - 1)) =>
      (⟨next4 k i.val, next4_lt k i.val⟩ : Fin (3 ^ (k - 1)))) := by
  apply (Finite.injective_iff_bijective).mp
  intro a b hab
  have hval : next4 k a.val = next4 k b.val := congrArg Fin.val hab
  have h3 : 3 * next4 k a.val + 2 = 3 * next4 k b.val + 2 := by omega
  have hinv := congrArg (fun x => inv2Mod3Pow k (inv2Mod3Pow k x)) h3
  rw [inv2_inv2_three_mul_next4_add_two hk a.isLt,
    inv2_inv2_three_mul_next4_add_two hk b.isLt] at hinv
  exact Fin.ext (by omega)

theorem r1_three_mul_bijective (k : ℕ) :
    Function.Bijective (fun q : Fin (3 ^ (k - 2)) =>
      (⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩ : Fin (3 ^ (k - 2)))) := by
  apply (Finite.injective_iff_bijective).mp
  intro a b hab
  have hval : (4 * a.val) % 3 ^ (k - 2) = (4 * b.val) % 3 ^ (k - 2) := by
    have h0 := congrArg Fin.val hab
    simp only [r1, Nat.mul_div_right _ (by decide : 0 < 3)] at h0
    exact h0
  have hmul : mul2Mod3Pow (k - 2) (mul2Mod3Pow (k - 2) a.val) =
      mul2Mod3Pow (k - 2) (mul2Mod3Pow (k - 2) b.val) := by
    unfold mul2Mod3Pow
    have hmod : ∀ x : ℕ, (2 * ((2 * x) % 3 ^ (k - 2))) % 3 ^ (k - 2) = (4 * x) % 3 ^ (k - 2) := by
      intro x
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show 2 * (2 * x) = 4 * x by ring]
    rw [hmod a.val, hmod b.val, hval]
  have hinv := congrArg (fun x => inv2Mod3Pow (k - 2) (inv2Mod3Pow (k - 2) x)) hmul
  rw [inv2_mul2Mod3Pow (mul2Mod3Pow_lt _ _), inv2_mul2Mod3Pow a.isLt,
    inv2_mul2Mod3Pow (mul2Mod3Pow_lt _ _), inv2_mul2Mod3Pow b.isLt] at hinv
  exact Fin.ext hinv

theorem r3_three_mul_add_two_bijective (k : ℕ) :
    Function.Bijective (fun q : Fin (3 ^ (k - 2)) =>
      (⟨r3 k (3 * q.val + 2), r3_lt k (3 * q.val + 2)⟩ : Fin (3 ^ (k - 2)))) := by
  apply (Finite.injective_iff_bijective).mp
  intro a b hab
  have hval : (2 * a.val + 1) % 3 ^ (k - 2) = (2 * b.val + 1) % 3 ^ (k - 2) := by
    have h0 := congrArg Fin.val hab
    have hd : ∀ x : ℕ, (3 * x + 2) / 3 = x := fun x => by omega
    simp only [r3, hd] at h0
    exact h0
  have h2eq : (2 * a.val) % 3 ^ (k - 2) = (2 * b.val) % 3 ^ (k - 2) := by
    have hM_pos : 0 < 3 ^ (k - 2) := Nat.pow_pos (by decide)
    have hdiff : ∀ x : ℕ, (2 * x) % 3 ^ (k - 2) =
        ((2 * x + 1) % 3 ^ (k - 2) + (3 ^ (k - 2) - 1)) % 3 ^ (k - 2) := by
      intro x
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : 2 * x + 1 + (3 ^ (k - 2) - 1) = 2 * x + 3 ^ (k - 2) := by omega
      rw [h1, Nat.add_mod_right]
    rw [hdiff a.val, hdiff b.val, hval]
  have hmul : mul2Mod3Pow (k - 2) a.val = mul2Mod3Pow (k - 2) b.val := h2eq
  have hinv := congrArg (inv2Mod3Pow (k - 2)) hmul
  rw [inv2_mul2Mod3Pow a.isLt, inv2_mul2Mod3Pow b.isLt] at hinv
  exact Fin.ext hinv

theorem oddTargetMod3Pow_inv2_r1 {k q : ℕ} (hk : 2 ≤ k) (hq : q < 3 ^ (k - 2)) :
    oddTargetMod3Pow k (inv2Mod3Pow (k - 1) (3 * r1 k (3 * q) + 2)) = 3 * (3 * q) + 2 := by
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one (by omega)
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  have hpow9 : 9 * 3 ^ (k - 2) = 3 ^ k := by omega
  have hr_lt : 3 * r1 k (3 * q) + 2 < 3 ^ (k - 1) := by
    have := r1_lt k (3 * q); omega
  let c := inv2Mod3Pow (k - 1) (3 * r1 k (3 * q) + 2)
  have h2c : (2 * c) % 3 ^ (k - 1) = 3 * r1 k (3 * q) + 2 := by
    simpa [c, mul2Mod3Pow] using mul2_inv2Mod3Pow hr_lt
  have h6c : (6 * c) % 3 ^ k = 9 * r1 k (3 * q) + 6 := by
    let q0 := (2 * c) / 3 ^ (k - 1)
    have hdiv : 3 ^ (k - 1) * q0 + (3 * r1 k (3 * q) + 2) = 2 * c := by
      simpa [q0, h2c] using Nat.div_add_mod (2 * c) (3 ^ (k - 1))
    have h6 : 6 * c = 3 ^ k * q0 + (9 * r1 k (3 * q) + 6) := by
      calc 6 * c = 3 * (2 * c) := by ring
        _ = 3 * (3 ^ (k - 1) * q0 + (3 * r1 k (3 * q) + 2)) := by rw [hdiv]
        _ = (3 * 3 ^ (k - 1)) * q0 + (9 * r1 k (3 * q) + 6) := by ring
        _ = 3 ^ k * q0 + (9 * r1 k (3 * q) + 6) := by rw [hpow1]
    have hlt9 : 9 * r1 k (3 * q) + 6 < 3 ^ k := by have := r1_lt k (3 * q); omega
    rw [h6, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt9]
  have h9r : (9 * r1 k (3 * q)) % 3 ^ k = (36 * q) % 3 ^ k := by
    let q1 := (4 * q) / 3 ^ (k - 2)
    have hdiv : 4 * q = 3 ^ (k - 2) * q1 + r1 k (3 * q) := by
      have hd : (3 * q) / 3 = q := by omega
      simpa [r1, hd, q1] using (Nat.div_add_mod (4 * q) (3 ^ (k - 2))).symm
    have h36 : 36 * q = 3 ^ k * q1 + 9 * r1 k (3 * q) := by
      calc 36 * q = 9 * (4 * q) := by ring
        _ = 9 * (3 ^ (k - 2) * q1 + r1 k (3 * q)) := by rw [hdiv]
        _ = (9 * 3 ^ (k - 2)) * q1 + 9 * r1 k (3 * q) := by ring
        _ = 3 ^ k * q1 + 9 * r1 k (3 * q) := by rw [hpow9]
    have hlt9 : 9 * r1 k (3 * q) < 3 ^ k := by have := r1_lt k (3 * q); omega
    rw [h36, Nat.mul_add_mod]
  have h2_target : (2 * (3 * c + 1)) % 3 ^ k = (4 * (3 * (3 * q) + 2)) % 3 ^ k := by
    have hl : 2 * (3 * c + 1) = 6 * c + 2 := by ring
    have hr : 4 * (3 * (3 * q) + 2) = 36 * q + 8 := by ring
    calc (2 * (3 * c + 1)) % 3 ^ k
        = (6 * c + 2) % 3 ^ k := by rw [hl]
      _ = ((6 * c) % 3 ^ k + 2 % 3 ^ k) % 3 ^ k := Nat.add_mod (6 * c) 2 (3 ^ k)
      _ = ((9 * r1 k (3 * q) + 6) + 2 % 3 ^ k) % 3 ^ k := by rw [h6c]
      _ = (((9 * r1 k (3 * q) + 6) % 3 ^ k) + 2 % 3 ^ k) % 3 ^ k := by
            have hlt9 : 9 * r1 k (3 * q) + 6 < 3 ^ k := by have := r1_lt k (3 * q); omega
            rw [Nat.mod_eq_of_lt hlt9]
      _ = ((9 * r1 k (3 * q) + 6) + 2) % 3 ^ k := (Nat.add_mod _ _ _).symm
      _ = (9 * r1 k (3 * q) + 8) % 3 ^ k := by ring_nf
      _ = ((9 * r1 k (3 * q)) % 3 ^ k + 8 % 3 ^ k) % 3 ^ k := Nat.add_mod _ _ _
      _ = ((36 * q) % 3 ^ k + 8 % 3 ^ k) % 3 ^ k := by rw [h9r]
      _ = (36 * q + 8) % 3 ^ k := (Nat.add_mod _ _ _).symm
      _ = (4 * (3 * (3 * q) + 2)) % 3 ^ k := by rw [hr]
  have h4eq : mul2Mod3Pow k (mul2Mod3Pow k (oddTargetMod3Pow k c)) =
      mul2Mod3Pow k (mul2Mod3Pow k (3 * (3 * q) + 2)) := by
    have h1 : mul2Mod3Pow k (oddTargetMod3Pow k c) = (3 * c + 1) % 3 ^ k := by
      unfold oddTargetMod3Pow
      exact mul2_inv2Mod3Pow (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    rw [h1]
    unfold mul2Mod3Pow
    have hL : (2 * ((3 * c + 1) % 3 ^ k)) % 3 ^ k = (2 * (3 * c + 1)) % 3 ^ k := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hR : (2 * ((2 * (3 * (3 * q) + 2)) % 3 ^ k)) % 3 ^ k = (4 * (3 * (3 * q) + 2)) % 3 ^ k := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show 2 * (2 * (3 * (3 * q) + 2)) = 4 * (3 * (3 * q) + 2) by ring]
    rw [hL, hR, h2_target]
  have hinv := congrArg (fun x => inv2Mod3Pow k (inv2Mod3Pow k x)) h4eq
  have hlt_lhs : oddTargetMod3Pow k c < 3 ^ k := oddTargetMod3Pow_lt
  have hlt_rhs : 3 * (3 * q) + 2 < 3 ^ k := by omega
  rw [inv2_mul2Mod3Pow (mul2Mod3Pow_lt _ _), inv2_mul2Mod3Pow hlt_lhs,
    inv2_mul2Mod3Pow (mul2Mod3Pow_lt _ _), inv2_mul2Mod3Pow hlt_rhs] at hinv
  exact hinv

theorem oddTargetMod3Pow_r3 {k q : ℕ} (hk : 2 ≤ k) (hq : q < 3 ^ (k - 2)) :
    oddTargetMod3Pow k (3 * r3 k (3 * q + 2) + 2) = 3 * (3 * q + 2) + 2 := by
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one (by omega)
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  have hpow9 : 9 * 3 ^ (k - 2) = 3 ^ k := by omega
  have h9r : (9 * r3 k (3 * q + 2)) % 3 ^ k = (18 * q + 9) % 3 ^ k := by
    have hd : (3 * q + 2) / 3 = q := by omega
    let q1 := (2 * q + 1) / 3 ^ (k - 2)
    have hdiv : 2 * q + 1 = 3 ^ (k - 2) * q1 + r3 k (3 * q + 2) := by
      simpa [r3, hd, q1] using (Nat.div_add_mod (2 * q + 1) (3 ^ (k - 2))).symm
    have h18 : 18 * q + 9 = 3 ^ k * q1 + 9 * r3 k (3 * q + 2) := by
      calc 18 * q + 9 = 9 * (2 * q + 1) := by ring
        _ = 9 * (3 ^ (k - 2) * q1 + r3 k (3 * q + 2)) := by rw [hdiv]
        _ = (9 * 3 ^ (k - 2)) * q1 + 9 * r3 k (3 * q + 2) := by ring
        _ = 3 ^ k * q1 + 9 * r3 k (3 * q + 2) := by rw [hpow9]
    rw [h18, Nat.mul_add_mod]
  have h2eq : mul2Mod3Pow k (oddTargetMod3Pow k (3 * r3 k (3 * q + 2) + 2)) =
      mul2Mod3Pow k (3 * (3 * q + 2) + 2) := by
    have h1 : mul2Mod3Pow k (oddTargetMod3Pow k (3 * r3 k (3 * q + 2) + 2)) =
        (3 * (3 * r3 k (3 * q + 2) + 2) + 1) % 3 ^ k := by
      unfold oddTargetMod3Pow
      exact mul2_inv2Mod3Pow (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    rw [h1]
    unfold mul2Mod3Pow
    have hl : 3 * (3 * r3 k (3 * q + 2) + 2) + 1 = 9 * r3 k (3 * q + 2) + 7 := by ring
    have hr : 2 * (3 * (3 * q + 2) + 2) = (18 * q + 9) + 7 := by ring
    rw [hl, hr, Nat.add_mod (9 * r3 k (3 * q + 2)) 7, h9r, ← Nat.add_mod]
  have hinv := congrArg (inv2Mod3Pow k) h2eq
  have hlt_lhs : oddTargetMod3Pow k (3 * r3 k (3 * q + 2) + 2) < 3 ^ k := oddTargetMod3Pow_lt
  have hlt_rhs : 3 * (3 * q + 2) + 2 < 3 ^ k := by omega
  rw [inv2_mul2Mod3Pow hlt_lhs, inv2_mul2Mod3Pow hlt_rhs] at hinv
  exact hinv

/-!
### Proposition A3: Exact 2-Step Compressed Functional Inequality on `3^(k-1)` Classes
-/

/-- 3-lift fiber minimum `m_3(c, r) = min (c r) (min (c (r + 3^(k-2))) (c (r + 2*3^(k-2))))`. -/
def liftMin3 {k : ℕ} (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ) (r : Fin (3 ^ (k - 2))) : ℝ :=
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  min (c ⟨r.val, by omega⟩)
    (min (c ⟨r.val + 3 ^ (k - 2), by omega⟩) (c ⟨r.val + 2 * 3 ^ (k - 2), by omega⟩))

theorem liftMin3_le {k : ℕ} (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ)
    (r : Fin (3 ^ (k - 2))) (j : Fin 3) :
    liftMin3 hk c r ≤
      c ⟨r.val + j.val * 3 ^ (k - 2), by
        have hpow := three_mul_pow_sub_two hk
        have hj2 : j.val * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by have := j.isLt; omega)
        have := r.isLt; omega⟩ := by
  unfold liftMin3
  fin_cases j
  · simp only [zero_mul, add_zero]
    exact min_le_left _ _
  · simp only [one_mul]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

theorem liftMin3_nonneg {k : ℕ} (hk : 2 ≤ k) {c : Fin (3 ^ (k - 1)) → ℝ}
    (hc : ∀ i, 0 ≤ c i) (r : Fin (3 ^ (k - 2))) :
    0 ≤ liftMin3 hk c r := by
  unfold liftMin3
  exact le_min (hc _) (le_min (hc _) (hc _))

theorem liftMin3_le_bound {k : ℕ} (hk : 2 ≤ k) {c : Fin (3 ^ (k - 1)) → ℝ} {C : ℝ}
    (hc : ∀ i, c i ≤ C) (r : Fin (3 ^ (k - 2))) :
    liftMin3 hk c r ≤ C := by
  unfold liftMin3
  exact le_trans (min_le_left _ _) (hc _)

/-- **Proposition A3 (Exact 2-Step Weighted Functional Inequality on `3^(k-1)` Classes)**:
for every `k ≥ 2`, every nonnegative weight vector `c : Fin (3^(k-1)) → ℝ`, and every `x ≥ 0`,
`∑ i, c(next4 i) π_{3i+2}(x/4) + ∑_{i ≡ 0 (3)} m_3(c, r1 i) π_{3i+2}(3x/4) + ∑_{i ≡ 2 (3)} m_3(c, r3 i) π_{3i+2}(3x/2) ≤ ∑ i, c(i) π_{3i+2}(x)`. -/
theorem krasikov_two_step_weighted_ineq {k : ℕ} (hk : 2 ≤ k)
    (c : Fin (3 ^ (k - 1)) → ℝ) (hc : ∀ i, 0 ≤ c i)
    {x : ℝ} (hx : 0 ≤ x) :
    (∑ i : Fin (3 ^ (k - 1)),
      c ⟨next4 k i.val, next4_lt k i.val⟩ *
        (reachesOneModCount (3 ^ k) (3 * i.val + 2) (x / 4) : ℝ)) +
    (∑ i : Fin (3 ^ (k - 1)),
      if i.val % 3 = 0 then
        liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ *
          (reachesOneModCount (3 ^ k) (3 * i.val + 2) (3 * x / 4) : ℝ)
      else 0) +
    (∑ i : Fin (3 ^ (k - 1)),
      if i.val % 3 = 2 then
        liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ *
          (reachesOneModCount (3 ^ k) (3 * i.val + 2) (3 * x / 2) : ℝ)
      else 0) ≤
    ∑ i : Fin (3 ^ (k - 1)),
      c i * (reachesOneModCount (3 ^ k) (3 * i.val + 2) x : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  -- Step 0: Apply the exact even/odd split twice to each `s = 3 * i + 2`:
  -- `π_s(x) = π_{inv2(inv2(s))}(x/4) + O_{inv2(s)}(x/2) + O_s(x)`.
  have hsplit : ∀ i : Fin (3 ^ (k - 1)),
      (reachesOneModCount (3 ^ k) (3 * i.val + 2) x : ℝ) =
        (reachesOneModCount (3 ^ k) (inv2Mod3Pow k (inv2Mod3Pow k (3 * i.val + 2))) (x / 4) : ℝ) +
        (reachesOneOddModCount (3 ^ k) (inv2Mod3Pow k (3 * i.val + 2)) (x / 2) : ℝ) +
        (reachesOneOddModCount (3 ^ k) (3 * i.val + 2) x : ℝ) := by
    intro i
    have hs_lt : 3 * i.val + 2 < 3 ^ k := by have := i.isLt; omega
    have h1 := reachesOneModCount_split_parity (3 ^ k) (3 * i.val + 2) x
    have h1e := reachesOneEvenModCount_eq_mod3Pow (k := k) hs_lt hx
    have h2 := reachesOneModCount_split_parity (3 ^ k) (inv2Mod3Pow k (3 * i.val + 2)) (x / 2)
    have h2e := reachesOneEvenModCount_eq_mod3Pow (k := k) (inv2Mod3Pow_lt hs_lt)
      (by linarith : 0 ≤ x / 2)
    have hx4 : (x / 2) / 2 = x / 4 := by ring
    rw [hx4] at h2e
    have hnat : reachesOneModCount (3 ^ k) (3 * i.val + 2) x =
        reachesOneModCount (3 ^ k) (inv2Mod3Pow k (inv2Mod3Pow k (3 * i.val + 2))) (x / 4) +
        reachesOneOddModCount (3 ^ k) (inv2Mod3Pow k (3 * i.val + 2)) (x / 2) +
        reachesOneOddModCount (3 ^ k) (3 * i.val + 2) x := by
      omega
    exact_mod_cast hnat
  have hrhs_decomp :
      ∑ i : Fin (3 ^ (k - 1)), c i * (reachesOneModCount (3 ^ k) (3 * i.val + 2) x : ℝ) =
      (∑ i : Fin (3 ^ (k - 1)),
        c i * (reachesOneModCount (3 ^ k) (inv2Mod3Pow k (inv2Mod3Pow k (3 * i.val + 2))) (x / 4) : ℝ)) +
      (∑ i : Fin (3 ^ (k - 1)),
        c i * (reachesOneOddModCount (3 ^ k) (inv2Mod3Pow k (3 * i.val + 2)) (x / 2) : ℝ)) +
      (∑ i : Fin (3 ^ (k - 1)),
        c i * (reachesOneOddModCount (3 ^ k) (3 * i.val + 2) x : ℝ)) := by
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  rw [hrhs_decomp]
  -- Term 1: Re-index via the bijection `i ↦ next4 k i`.
  have hterm1 :
      ∑ i : Fin (3 ^ (k - 1)),
        c ⟨next4 k i.val, next4_lt k i.val⟩ *
          (reachesOneModCount (3 ^ k) (3 * i.val + 2) (x / 4) : ℝ) =
      ∑ i : Fin (3 ^ (k - 1)),
        c i * (reachesOneModCount (3 ^ k) (inv2Mod3Pow k (inv2Mod3Pow k (3 * i.val + 2))) (x / 4) : ℝ) := by
    let e4 : Fin (3 ^ (k - 1)) ≃ Fin (3 ^ (k - 1)) :=
      Equiv.ofBijective (fun i => ⟨next4 k i.val, next4_lt k i.val⟩) (next4_bijective hk1)
    rw [← Fintype.sum_equiv e4 _ (fun i =>
      c i * (reachesOneModCount (3 ^ k) (inv2Mod3Pow k (inv2Mod3Pow k (3 * i.val + 2))) (x / 4) : ℝ))]
    intro i
    dsimp only [e4, Equiv.ofBijective_apply]
    rw [inv2_inv2_three_mul_next4_add_two hk1 i.isLt]
  -- Equivalence `Fin (3^(k-2)) × Fin 3 ≃ Fin (3^(k-1))` via `(r, j) ↦ r + j * 3^(k-2)`
  let eLift : Fin (3 ^ (k - 2)) × Fin 3 ≃ Fin (3 ^ (k - 1)) :=
    { toFun := fun p => ⟨p.1.val + p.2.val * 3 ^ (k - 2), by
        have hj2 : p.2.val * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by have := p.2.isLt; omega)
        have := p.1.isLt; omega⟩
      invFun := fun i => (⟨i.val % 3 ^ (k - 2), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
        ⟨i.val / 3 ^ (k - 2), by
          have := i.isLt
          exact Nat.div_lt_of_lt_mul (by omega)⟩)
      left_inv := fun ⟨r, j⟩ => by
        ext
        · dsimp only
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        · dsimp only
          have hpos : 0 < 3 ^ (k - 2) := Nat.pow_pos (by decide)
          rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt r.isLt, zero_add]
      right_inv := fun i => by
        ext
        dsimp only
        rw [mul_comm, Nat.mod_add_div] }
  -- Equivalence `Fin (3^(k-2)) × Fin 3 ≃ Fin (3^(k-1))` via `(q, j) ↦ 3 * q + j`
  let eMod3 : Fin (3 ^ (k - 2)) × Fin 3 ≃ Fin (3 ^ (k - 1)) :=
    { toFun := fun p => ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun i => (⟨i.val / 3, by have := i.isLt; omega⟩,
        ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, j⟩ => by
        ext
        · dsimp only; have := j.isLt; omega
        · dsimp only; have := j.isLt; omega
      right_inv := fun i => by
        ext
        dsimp only; omega }
  -- Term 2: `i ≡ 0 (mod 3)` sum bounded by `∑ i, c i * O_{inv2(3i+2)}(x/2)`
  have hterm2 :
      (∑ i : Fin (3 ^ (k - 1)),
        if i.val % 3 = 0 then
          liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ *
            (reachesOneModCount (3 ^ k) (3 * i.val + 2) (3 * x / 4) : ℝ)
        else 0) ≤
      ∑ i : Fin (3 ^ (k - 1)),
        c i * (reachesOneOddModCount (3 ^ k) (inv2Mod3Pow k (3 * i.val + 2)) (x / 2) : ℝ) := by
    have hlhs_q :
        (∑ i : Fin (3 ^ (k - 1)),
          if i.val % 3 = 0 then
            liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ *
              (reachesOneModCount (3 ^ k) (3 * i.val + 2) (3 * x / 4) : ℝ)
          else 0) =
        ∑ q : Fin (3 ^ (k - 2)),
          liftMin3 hk c ⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩ *
            (reachesOneModCount (3 ^ k) (3 * (3 * q.val) + 2) (3 * x / 4) : ℝ) := by
      rw [← Fintype.sum_equiv eMod3 _ (fun i =>
        if i.val % 3 = 0 then
          liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ *
            (reachesOneModCount (3 ^ k) (3 * i.val + 2) (3 * x / 4) : ℝ)
        else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro q _
      rw [Fin.sum_univ_three]
      dsimp only [eMod3, Equiv.coe_fn_mk]
      have h0 : (3 * q.val) % 3 = 0 := by omega
      have h1 : ¬ ((3 * q.val + 1) % 3 = 0) := by omega
      have h2 : ¬ ((3 * q.val + 2) % 3 = 0) := by omega
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, h0, h1, h2, ↓reduceIte]
    have hrhs_r :
        ∑ r : Fin (3 ^ (k - 2)),
          liftMin3 hk c r *
            ∑ j : Fin 3,
              (reachesOneOddModCount (3 ^ k) (inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2)) (x / 2) : ℝ) ≤
        ∑ i : Fin (3 ^ (k - 1)),
          c i * (reachesOneOddModCount (3 ^ k) (inv2Mod3Pow k (3 * i.val + 2)) (x / 2) : ℝ) := by
      rw [← Fintype.sum_equiv eLift _ (fun i =>
        c i * (reachesOneOddModCount (3 ^ k) (inv2Mod3Pow k (3 * i.val + 2)) (x / 2) : ℝ)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_le_sum; intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_right (liftMin3_le hk c r j) (Nat.cast_nonneg _)
    have hfib_eq : ∀ r : Fin (3 ^ (k - 2)),
        ∑ j : Fin 3,
          (reachesOneOddModCount (3 ^ k) (inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2)) (x / 2) : ℝ) =
        (reachesOneModCount (3 ^ k)
          (oddTargetMod3Pow k (inv2Mod3Pow (k - 1) (3 * r.val + 2))) ((3 * (x / 2) + 1) / 2) : ℝ) := by
      intro r
      have h3r_lt : 3 * r.val + 2 < 3 ^ (k - 1) := by have := r.isLt; omega
      let u := inv2Mod3Pow (k - 1) (3 * r.val + 2)
      have hu_lt : u < 3 ^ (k - 1) := inv2Mod3Pow_lt h3r_lt
      have hmod_u : ∀ j : Fin 3,
          inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) % 3 ^ (k - 1) = u := by
        intro j
        have hj2 : j.val * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by have := j.isLt; omega)
        have hlt_a : 3 * (r.val + j.val * 3 ^ (k - 2)) + 2 < 3 ^ k := by
          have := r.isLt; omega
        have h2a : (2 * inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2)) % 3 ^ k =
            3 * (r.val + j.val * 3 ^ (k - 2)) + 2 := by
          simpa [mul2Mod3Pow] using mul2_inv2Mod3Pow hlt_a
        have h2mod : (2 * (inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) % 3 ^ (k - 1))) % 3 ^ (k - 1) =
            3 * r.val + 2 := by
          have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by omega⟩
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mod_mod_of_dvd _ hdvd, h2a]
          have hrew : 3 * (r.val + j.val * 3 ^ (k - 2)) + 2 = (3 * r.val + 2) + j.val * 3 ^ (k - 1) := by
            have : 3 * (j.val * 3 ^ (k - 2)) = j.val * (3 * 3 ^ (k - 2)) := by ring
            rw [mul_add, this, hpow2]; ring
          rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h3r_lt]
        have hinv := congrArg (inv2Mod3Pow (k - 1)) (show mul2Mod3Pow (k - 1)
          (inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) % 3 ^ (k - 1)) = 3 * r.val + 2 from h2mod)
        rw [inv2_mul2Mod3Pow (Nat.mod_lt _ (Nat.pow_pos (by decide)))] at hinv
        exact hinv
      let perm_f : Fin 3 → Fin 3 := fun j =>
        ⟨inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) / 3 ^ (k - 1), by
          have hj2 : j.val * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by have := j.isLt; omega)
          have hlt_a : 3 * (r.val + j.val * 3 ^ (k - 2)) + 2 < 3 ^ k := by
            have := r.isLt; omega
          have := inv2Mod3Pow_lt hlt_a
          exact Nat.div_lt_of_lt_mul (by omega)⟩
      have hperm_eq : ∀ j : Fin 3,
          inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) =
            u + (perm_f j).val * 3 ^ (k - 1) := by
        intro j
        have hdm := (Nat.div_add_mod (inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2))
          (3 ^ (k - 1))).symm
        rw [hmod_u j] at hdm
        dsimp only [perm_f]
        linarith
      have hperm_bij : Function.Bijective perm_f := by
        apply (Finite.injective_iff_bijective).mp
        intro j1 j2 hj
        have hval : (perm_f j1).val = (perm_f j2).val := congrArg Fin.val hj
        have heq_inv : inv2Mod3Pow k (3 * (r.val + j1.val * 3 ^ (k - 2)) + 2) =
            inv2Mod3Pow k (3 * (r.val + j2.val * 3 ^ (k - 2)) + 2) := by
          rw [hperm_eq j1, hperm_eq j2, hval]
        have hj1 : j1.val * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by have := j1.isLt; omega)
        have hj2 : j2.val * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by have := j2.isLt; omega)
        have hlt1 : 3 * (r.val + j1.val * 3 ^ (k - 2)) + 2 < 3 ^ k := by
          have := r.isLt; omega
        have hlt2 : 3 * (r.val + j2.val * 3 ^ (k - 2)) + 2 < 3 ^ k := by
          have := r.isLt; omega
        have hmul := congrArg (mul2Mod3Pow k) heq_inv
        rw [mul2_inv2Mod3Pow hlt1, mul2_inv2Mod3Pow hlt2] at hmul
        have hpos2 : 0 < 3 ^ (k - 2) := Nat.pow_pos (by decide)
        have hjeq : j1.val = j2.val := by
          have : j1.val * 3 ^ (k - 2) = j2.val * 3 ^ (k - 2) := by omega
          exact Nat.eq_of_mul_eq_mul_right hpos2 this
        exact Fin.ext hjeq
      let eP : Fin 3 ≃ Fin 3 := Equiv.ofBijective perm_f hperm_bij
      have hsum_nat :
          ∑ j : Fin 3, reachesOneOddModCount (3 ^ k) (inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2)) (x / 2) =
          reachesOneModCount (3 ^ k) (oddTargetMod3Pow k u) ((3 * (x / 2) + 1) / 2) := by
        rw [← sum_reachesOneOddModCount_fiber_eq_mod3Pow hk1 hu_lt (by linarith : 0 ≤ x / 2)]
        rw [← Fin.sum_univ_eq_sum_range (fun j => reachesOneOddModCount (3 ^ k) (u + j * 3 ^ (k - 1)) (x / 2)) 3]
        rw [← Fintype.sum_equiv eP _ (fun j : Fin 3 => reachesOneOddModCount (3 ^ k) (u + j.val * 3 ^ (k - 1)) (x / 2))]
        intro j
        dsimp only [eP, Equiv.ofBijective_apply]
        rw [hperm_eq j]
      exact_mod_cast hsum_nat
    rw [hlhs_q]
    refine le_trans ?_ hrhs_r
    let eR1 : Fin (3 ^ (k - 2)) ≃ Fin (3 ^ (k - 2)) :=
      Equiv.ofBijective (fun q => ⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩) (r1_three_mul_bijective k)
    have hreidx :
        ∑ r : Fin (3 ^ (k - 2)),
          liftMin3 hk c r *
            ∑ j : Fin 3,
              (reachesOneOddModCount (3 ^ k)
                (inv2Mod3Pow k (3 * (r.val + j.val * 3 ^ (k - 2)) + 2)) (x / 2) : ℝ) =
        ∑ q : Fin (3 ^ (k - 2)),
          liftMin3 hk c ⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩ *
            ∑ j : Fin 3,
              (reachesOneOddModCount (3 ^ k)
                (inv2Mod3Pow k (3 * (r1 k (3 * q.val) + j.val * 3 ^ (k - 2)) + 2)) (x / 2) : ℝ) :=
      (Fintype.sum_equiv eR1 _ _ (fun _ => rfl)).symm
    rw [hreidx]
    apply Finset.sum_le_sum; intro q _
    rw [hfib_eq ⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩, oddTargetMod3Pow_inv2_r1 hk q.isLt]
    apply mul_le_mul_of_nonneg_left _ (liftMin3_nonneg hk hc _)
    exact Nat.cast_le.mpr (reachesOneModCount_mono (3 ^ k) (3 * (3 * q.val) + 2) (by linarith))
  -- Term 3: `i ≡ 2 (mod 3)` sum bounded by `∑ i, c i * O_{3i+2}(x)`
  have hterm3 :
      (∑ i : Fin (3 ^ (k - 1)),
        if i.val % 3 = 2 then
          liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ *
            (reachesOneModCount (3 ^ k) (3 * i.val + 2) (3 * x / 2) : ℝ)
        else 0) ≤
      ∑ i : Fin (3 ^ (k - 1)),
        c i * (reachesOneOddModCount (3 ^ k) (3 * i.val + 2) x : ℝ) := by
    have hlhs_q :
        (∑ i : Fin (3 ^ (k - 1)),
          if i.val % 3 = 2 then
            liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ *
              (reachesOneModCount (3 ^ k) (3 * i.val + 2) (3 * x / 2) : ℝ)
          else 0) =
        ∑ q : Fin (3 ^ (k - 2)),
          liftMin3 hk c ⟨r3 k (3 * q.val + 2), r3_lt k (3 * q.val + 2)⟩ *
            (reachesOneModCount (3 ^ k) (3 * (3 * q.val + 2) + 2) (3 * x / 2) : ℝ) := by
      rw [← Fintype.sum_equiv eMod3 _ (fun i =>
        if i.val % 3 = 2 then
          liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ *
            (reachesOneModCount (3 ^ k) (3 * i.val + 2) (3 * x / 2) : ℝ)
        else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro q _
      rw [Fin.sum_univ_three]
      dsimp only [eMod3, Equiv.coe_fn_mk]
      have h0 : ¬ ((3 * q.val + 0) % 3 = 2) := by omega
      have h1 : ¬ ((3 * q.val + 1) % 3 = 2) := by omega
      have h2 : (3 * q.val + 2) % 3 = 2 := by omega
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2, ↓reduceIte, zero_add]
    have hrhs_r :
        ∑ r : Fin (3 ^ (k - 2)),
          liftMin3 hk c r *
            ∑ j : Fin 3,
              (reachesOneOddModCount (3 ^ k) (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) x : ℝ) ≤
        ∑ i : Fin (3 ^ (k - 1)),
          c i * (reachesOneOddModCount (3 ^ k) (3 * i.val + 2) x : ℝ) := by
      rw [← Fintype.sum_equiv eLift _ (fun i =>
        c i * (reachesOneOddModCount (3 ^ k) (3 * i.val + 2) x : ℝ)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_le_sum; intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_right (liftMin3_le hk c r j) (Nat.cast_nonneg _)
    have hfib_eq : ∀ r : Fin (3 ^ (k - 2)),
        ∑ j : Fin 3, (reachesOneOddModCount (3 ^ k) (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) x : ℝ) =
        (reachesOneModCount (3 ^ k) (oddTargetMod3Pow k (3 * r.val + 2)) ((3 * x + 1) / 2) : ℝ) := by
      intro r
      have h3r_lt : 3 * r.val + 2 < 3 ^ (k - 1) := by have := r.isLt; omega
      have hsum_nat :
          ∑ j : Fin 3, reachesOneOddModCount (3 ^ k) (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) x =
          reachesOneModCount (3 ^ k) (oddTargetMod3Pow k (3 * r.val + 2)) ((3 * x + 1) / 2) := by
        rw [← sum_reachesOneOddModCount_fiber_eq_mod3Pow hk1 h3r_lt hx,
          ← Fin.sum_univ_eq_sum_range (fun j => reachesOneOddModCount (3 ^ k) ((3 * r.val + 2) + j * 3 ^ (k - 1)) x) 3]
        apply Finset.sum_congr rfl; intro j _
        congr 1
        have : 3 * (j.val * 3 ^ (k - 2)) = j.val * (3 * 3 ^ (k - 2)) := by ring
        rw [mul_add, this, hpow2]; ring
      exact_mod_cast hsum_nat
    rw [hlhs_q]
    refine le_trans ?_ hrhs_r
    let eR3 : Fin (3 ^ (k - 2)) ≃ Fin (3 ^ (k - 2)) :=
      Equiv.ofBijective (fun q => ⟨r3 k (3 * q.val + 2), r3_lt k (3 * q.val + 2)⟩) (r3_three_mul_add_two_bijective k)
    have hreidx :
        ∑ r : Fin (3 ^ (k - 2)),
          liftMin3 hk c r *
            ∑ j : Fin 3,
              (reachesOneOddModCount (3 ^ k) (3 * (r.val + j.val * 3 ^ (k - 2)) + 2) x : ℝ) =
        ∑ q : Fin (3 ^ (k - 2)),
          liftMin3 hk c ⟨r3 k (3 * q.val + 2), r3_lt k (3 * q.val + 2)⟩ *
            ∑ j : Fin 3,
              (reachesOneOddModCount (3 ^ k)
                (3 * (r3 k (3 * q.val + 2) + j.val * 3 ^ (k - 2)) + 2) x : ℝ) :=
      (Fintype.sum_equiv eR3 _ _ (fun _ => rfl)).symm
    rw [hreidx]
    apply Finset.sum_le_sum; intro q _
    rw [hfib_eq ⟨r3 k (3 * q.val + 2), r3_lt k (3 * q.val + 2)⟩, oddTargetMod3Pow_r3 hk q.isLt]
    apply mul_le_mul_of_nonneg_left _ (liftMin3_nonneg hk hc _)
    exact Nat.cast_le.mpr (reachesOneModCount_mono (3 ^ k) (3 * (3 * q.val + 2) + 2) (by linarith))
  linarith

/-!
### Theorem A4: 2-Step Discrete-Mellin Lower Bound (Explicit Constant for All `X ≥ 1`)
-/

private theorem krasikov_two_step_mellin_grid {k p q : ℕ} (hk : 2 ≤ k)
    (hq : 0 < q) (hqp : q < p) (hp2q : p < 2 * q) (h23 : 2 ^ p ≤ 3 ^ q)
    {lam δ C_max : ℝ} (hlam1 : 1 < lam) (hlam2 : lam ≤ 2)
    (hδ : 0 < δ) (hC_pos : 0 < C_max)
    (c : Fin (3 ^ (k - 1)) → ℝ) (hc_nn : ∀ i, 0 ≤ c i) (hc_le : ∀ i, c i ≤ C_max)
    (hineq : ∀ i : Fin (3 ^ (k - 1)),
      c i + δ ≤
        lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
        (if i.val % 3 = 0 then
          lam ^ (-(((2 * q - p : ℕ) : ℝ) / (q : ℝ))) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (((p - q : ℕ) : ℝ) / (q : ℝ)) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩
        else 0)) :
    ∀ N : ℕ, q ≤ N →
      δ / (2 * ((4 * q - p : ℕ) : ℝ) * C_max) *
        (((2 : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ N) ^ (Real.log lam / Real.log 2) ≤
        (reachesOneCount ⌊((2 : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ N⌋₊ : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk1
  have h3k1_ge3 : 3 ≤ 3 ^ (k - 1) := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam1
  let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (q : ℝ))
  let γ_lam : ℝ := Real.log lam / Real.log 2
  let d1 : ℕ := p - q
  let d2 : ℕ := 2 * q - p
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_lam_pos : 0 < γ_lam := div_pos (Real.log_pos hlam1) hlog2_pos
  have h2_rpow_γlam : (2 : ℝ) ^ γ_lam = lam := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : Real.log 2 * γ_lam = Real.log lam := by
      dsimp only [γ_lam]; field_simp [ne_of_gt hlog2_pos]
    rw [hmul, Real.exp_log hlam_pos]
  have hρ_gt1 : 1 < ρ := Real.one_lt_rpow (by norm_num) (by positivity)
  have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ_gt1
  have hρ_pow : ∀ m : ℕ, ρ ^ m = (2 : ℝ) ^ ((m : ℝ) / (q : ℝ)) := by
    intro m
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_eq_div]
  have hρ_q : ρ ^ q = 2 := by
    rw [hρ_pow q, div_self (ne_of_gt hq_pos), Real.rpow_one]
  have hρ_2q : ρ ^ (2 * q) = 4 := by
    rw [pow_mul', hρ_q]; norm_num
  have hρ_d1_le : ρ ^ d1 ≤ 3 / 2 := by
    have hpow_q : (ρ ^ d1) ^ q ≤ (3 / 2 : ℝ) ^ q := by
      rw [← pow_mul, hρ_pow (d1 * q)]
      push_cast
      rw [mul_div_cancel_right₀ _ (ne_of_gt hq_pos), Real.rpow_natCast, div_pow,
        le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ q)]
      have h23R : ((2 ^ p : ℕ) : ℝ) ≤ ((3 ^ q : ℕ) : ℝ) := by exact_mod_cast h23
      push_cast at h23R
      have hp_eq : d1 + q = p := by omega
      rw [← pow_add, hp_eq]; exact h23R
    have hle := Real.rpow_le_rpow (by positivity) hpow_q (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
    rw [← Real.rpow_natCast (ρ ^ d1) q, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hq_pos), Real.rpow_one,
      ← Real.rpow_natCast (3 / 2 : ℝ) q, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hq_pos), Real.rpow_one] at hle
    exact hle
  have hρ_d2_ge : ρ ^ d2 ≥ 4 / 3 := by
    have hd_sum : d1 + d2 = q := by omega
    have hmul : ρ ^ d1 * ρ ^ d2 = 2 := by rw [← pow_add, hd_sum, hρ_q]
    have h1 : ρ ^ d1 * ρ ^ d2 ≤ (3 / 2) * ρ ^ d2 :=
      mul_le_mul_of_nonneg_right hρ_d1_le (by positivity)
    linarith
  have hρ_rpow_lam : ∀ r : ℝ, ρ ^ (r * γ_lam) = lam ^ (r / (q : ℝ)) := by
    intro r
    dsimp only [ρ]
    rw [← Real.rpow_mul (by norm_num), show (1 : ℝ) / (q : ℝ) * (r * γ_lam) = γ_lam * (r / (q : ℝ)) by ring,
      Real.rpow_mul (by norm_num), h2_rpow_γlam]
  have hρ_neg_m : ∀ m : ℕ, ρ ^ (-((m : ℝ) * γ_lam)) = lam ^ (-((m : ℝ) / (q : ℝ))) := by
    intro m
    have h1 : -((m : ℝ) * γ_lam) = (-(m : ℝ)) * γ_lam := by ring
    rw [h1, hρ_rpow_lam, neg_div]
  have hρ_neg_2q : ρ ^ (-(((2 * q : ℕ) : ℝ) * γ_lam)) = lam ^ (-2 : ℝ) := by
    rw [hρ_neg_m (2 * q)]
    push_cast
    rw [mul_div_cancel_right₀ _ (ne_of_gt hq_pos)]
  let π (i : Fin (3 ^ (k - 1))) (x : ℝ) : ℝ :=
    (reachesOneModCount (3 ^ k) (3 * i.val + 2) x : ℝ)
  have hπ_nn : ∀ i x, 0 ≤ π i x := fun i x => Nat.cast_nonneg _
  have hπ_mono : ∀ i, Monotone (π i) := fun i x y hxy =>
    Nat.cast_le.mpr (reachesOneModCount_mono (3 ^ k) (3 * i.val + 2) hxy)
  have hπ_zero : ∀ i x, x < 1 → π i x = 0 := fun i x hx => by
    dsimp only [π]; rw [reachesOneModCount_eq_zero_of_lt_one (3 ^ k) (3 * i.val + 2) hx, Nat.cast_zero]
  have hπ_bot : ∀ i, ∀ m < d1, π i (ρ ^ m) = 0 := by
    intro i m hm
    dsimp only [π]
    have hlt1 : ρ ^ m < ρ ^ d1 := pow_lt_pow_right₀ hρ_gt1 hm
    have hlt2 : ρ ^ m < ((3 * i.val + 2 : ℕ) : ℝ) := by
      have hge2 : (2 : ℝ) ≤ ((3 * i.val + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ 3 * i.val + 2)
      linarith
    have hltM : 3 * i.val + 2 < 3 ^ k := by have := i.isLt; omega
    rw [reachesOneModCount_eq_zero_of_lt_residue (by omega) hltM hlt2, Nat.cast_zero]
  let S (i : Fin (3 ^ (k - 1))) (N : ℕ) : ℝ :=
    ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ_lam)) * π i (ρ ^ t)
  have hS_nn : ∀ i N, 0 ≤ S i N := fun i N =>
    Finset.sum_nonneg (fun t _ => mul_nonneg (by positivity) (hπ_nn i _))
  intro N hN
  change δ / (2 * ((4 * q - p : ℕ) : ℝ) * C_max) * (ρ ^ N) ^ γ_lam ≤
    (reachesOneCount ⌊ρ ^ N⌋₊ : ℝ)
  have hstep : ∀ t : ℕ,
      (∑ i : Fin (3 ^ (k - 1)),
        c ⟨next4 k i.val, next4_lt k i.val⟩ * π i (ρ ^ t / ρ ^ (2 * q))) +
      (∑ i : Fin (3 ^ (k - 1)),
        if i.val % 3 = 0 then
          liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ * π i (ρ ^ t / ρ ^ d2)
        else 0) +
      (∑ i : Fin (3 ^ (k - 1)),
        if i.val % 3 = 2 then
          liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ * π i (ρ ^ (t + d1))
        else 0) ≤
      ∑ i : Fin (3 ^ (k - 1)), c i * π i (ρ ^ t) := by
    intro t
    have hA3 := krasikov_two_step_weighted_ineq hk c hc_nn (by positivity : (0 : ℝ) ≤ ρ ^ t)
    have h1 : ∀ i : Fin (3 ^ (k - 1)),
        c ⟨next4 k i.val, next4_lt k i.val⟩ * π i (ρ ^ t / ρ ^ (2 * q)) =
        c ⟨next4 k i.val, next4_lt k i.val⟩ * π i (ρ ^ t / 4) := fun i => by rw [hρ_2q]
    have h2 : ∀ i : Fin (3 ^ (k - 1)),
        (if i.val % 3 = 0 then
          liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ * π i (ρ ^ t / ρ ^ d2)
        else 0) ≤
        (if i.val % 3 = 0 then
          liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ * π i (3 * ρ ^ t / 4)
        else 0) := by
      intro i; split_ifs
      · apply mul_le_mul_of_nonneg_left _ (liftMin3_nonneg hk hc_nn _)
        apply hπ_mono i
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := mul_le_mul_of_nonneg_left hρ_d2_ge (by positivity : (0 : ℝ) ≤ 3 * ρ ^ t)
        linarith
      · exact le_rfl
    have h3 : ∀ i : Fin (3 ^ (k - 1)),
        (if i.val % 3 = 2 then
          liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ * π i (ρ ^ (t + d1))
        else 0) ≤
        (if i.val % 3 = 2 then
          liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ * π i (3 * ρ ^ t / 2)
        else 0) := by
      intro i; split_ifs
      · apply mul_le_mul_of_nonneg_left _ (liftMin3_nonneg hk hc_nn _)
        apply hπ_mono i
        rw [pow_add]
        have := mul_le_mul_of_nonneg_left hρ_d1_le (by positivity : (0 : ℝ) ≤ ρ ^ t)
        linarith
      · exact le_rfl
    have hs1 : (∑ i : Fin (3 ^ (k - 1)), c ⟨next4 k i.val, next4_lt k i.val⟩ * π i (ρ ^ t / ρ ^ (2 * q))) =
        ∑ i : Fin (3 ^ (k - 1)), c ⟨next4 k i.val, next4_lt k i.val⟩ * π i (ρ ^ t / 4) :=
      Finset.sum_congr rfl (fun i _ => h1 i)
    have hs2 : (∑ i : Fin (3 ^ (k - 1)), if i.val % 3 = 0 then
          liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ * π i (ρ ^ t / ρ ^ d2) else 0) ≤
        ∑ i : Fin (3 ^ (k - 1)), if i.val % 3 = 0 then
          liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ * π i (3 * ρ ^ t / 4) else 0 :=
      Finset.sum_le_sum (fun i _ => h2 i)
    have hs3 : (∑ i : Fin (3 ^ (k - 1)), if i.val % 3 = 2 then
          liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ * π i (ρ ^ (t + d1)) else 0) ≤
        ∑ i : Fin (3 ^ (k - 1)), if i.val % 3 = 2 then
          liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ * π i (3 * ρ ^ t / 2) else 0 :=
      Finset.sum_le_sum (fun i _ => h3 i)
    dsimp only [π] at hs1 hs2 hs3 ⊢
    linarith only [hA3, hs1, hs2, hs3]
  have hsum_t :
      ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ_lam)) *
        ((∑ i : Fin (3 ^ (k - 1)),
            c ⟨next4 k i.val, next4_lt k i.val⟩ * π i (ρ ^ t / ρ ^ (2 * q))) +
         (∑ i : Fin (3 ^ (k - 1)),
            if i.val % 3 = 0 then
              liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ * π i (ρ ^ t / ρ ^ d2)
            else 0) +
         (∑ i : Fin (3 ^ (k - 1)),
            if i.val % 3 = 2 then
              liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ * π i (ρ ^ (t + d1))
            else 0)) ≤
      ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ_lam)) *
        (∑ i : Fin (3 ^ (k - 1)), c i * π i (ρ ^ t)) :=
    Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hstep t) (by positivity))
  have hrhs_swap :
      ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ_lam)) *
        (∑ i : Fin (3 ^ (k - 1)), c i * π i (ρ ^ t)) =
      ∑ i : Fin (3 ^ (k - 1)), c i * S i N := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    dsimp only [S]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _; ring
  have hlhs_swap :
      ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ_lam)) *
        ((∑ i : Fin (3 ^ (k - 1)),
            c ⟨next4 k i.val, next4_lt k i.val⟩ * π i (ρ ^ t / ρ ^ (2 * q))) +
         (∑ i : Fin (3 ^ (k - 1)),
            if i.val % 3 = 0 then
              liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ * π i (ρ ^ t / ρ ^ d2)
            else 0) +
         (∑ i : Fin (3 ^ (k - 1)),
            if i.val % 3 = 2 then
              liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ * π i (ρ ^ (t + d1))
            else 0)) =
      (∑ i : Fin (3 ^ (k - 1)), c ⟨next4 k i.val, next4_lt k i.val⟩ *
        ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ_lam)) * π i (ρ ^ t / ρ ^ (2 * q))) +
      (∑ i : Fin (3 ^ (k - 1)),
        (if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) *
        ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ_lam)) * π i (ρ ^ t / ρ ^ d2)) +
      (∑ i : Fin (3 ^ (k - 1)),
        (if i.val % 3 = 2 then liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ else 0) *
        ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ_lam)) * π i (ρ ^ (t + d1))) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro t _; ring
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro t _
        split_ifs <;> ring
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro t _
      split_ifs <;> ring
  rw [hrhs_swap, hlhs_swap] at hsum_t
  have hsh1 :
      ∑ i : Fin (3 ^ (k - 1)), c ⟨next4 k i.val, next4_lt k i.val⟩ *
        (lam ^ (-2 : ℝ) * S i N - ((2 * q : ℕ) : ℝ) * ρ ^ (-((N : ℝ) * γ_lam)) * π i (ρ ^ N)) ≤
      ∑ i : Fin (3 ^ (k - 1)), c ⟨next4 k i.val, next4_lt k i.val⟩ *
        ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ_lam)) * π i (ρ ^ t / ρ ^ (2 * q)) := by
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hc_nn _)
    rw [← hρ_neg_2q]
    exact discrete_mellin_shift_neg (hπ_nn i) (hπ_mono i) (hπ_zero i) hρ_gt1 hγ_lam_pos (2 * q) N
  have hsh2 :
      ∑ i : Fin (3 ^ (k - 1)),
        (if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) *
        (lam ^ (-((d2 : ℝ) / (q : ℝ))) * S i N - (d2 : ℝ) * ρ ^ (-((N : ℝ) * γ_lam)) * π i (ρ ^ N)) ≤
      ∑ i : Fin (3 ^ (k - 1)),
        (if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) *
        ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ_lam)) * π i (ρ ^ t / ρ ^ d2) := by
    apply Finset.sum_le_sum; intro i _
    have hw : 0 ≤ (if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) := by
      split_ifs; exact liftMin3_nonneg hk hc_nn _; exact le_rfl
    apply mul_le_mul_of_nonneg_left _ hw
    rw [← hρ_neg_m d2]
    exact discrete_mellin_shift_neg (hπ_nn i) (hπ_mono i) (hπ_zero i) hρ_gt1 hγ_lam_pos d2 N
  have hsh3 :
      ∑ i : Fin (3 ^ (k - 1)),
        (if i.val % 3 = 2 then liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ else 0) *
        (lam ^ ((d1 : ℝ) / (q : ℝ)) * S i N) ≤
      ∑ i : Fin (3 ^ (k - 1)),
        (if i.val % 3 = 2 then liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ else 0) *
        ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ_lam)) * π i (ρ ^ (t + d1)) := by
    apply Finset.sum_le_sum; intro i _
    have hw : 0 ≤ (if i.val % 3 = 2 then liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ else 0) := by
      split_ifs; exact liftMin3_nonneg hk hc_nn _; exact le_rfl
    apply mul_le_mul_of_nonneg_left _ hw
    rw [← hρ_rpow_lam (d1 : ℝ)]
    exact discrete_mellin_shift_pos (hπ_nn i) hρ_gt1 d1 N (hπ_bot i)
  have hdelta_sum :
      δ * ∑ i : Fin (3 ^ (k - 1)), S i N ≤
        ∑ i : Fin (3 ^ (k - 1)),
          (lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
           (if i.val % 3 = 0 then
             lam ^ (-((d2 : ℝ) / (q : ℝ))) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩
           else 0) +
           (if i.val % 3 = 2 then
             lam ^ ((d1 : ℝ) / (q : ℝ)) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩
           else 0) - c i) * S i N := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    have hi := hineq i
    have hdiff : δ ≤ lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
        (if i.val % 3 = 0 then
          lam ^ (-((d2 : ℝ) / (q : ℝ))) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ ((d1 : ℝ) / (q : ℝ)) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩
        else 0) - c i := by dsimp only [d1, d2]; linarith only [hi]
    exact mul_le_mul_of_nonneg_right hdiff (hS_nn i N)
  have htop_bound :
      (∑ i : Fin (3 ^ (k - 1)),
        c ⟨next4 k i.val, next4_lt k i.val⟩ *
          (((2 * q : ℕ) : ℝ) * ρ ^ (-((N : ℝ) * γ_lam)) * π i (ρ ^ N))) +
      (∑ i : Fin (3 ^ (k - 1)),
        (if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) *
          ((d2 : ℝ) * ρ ^ (-((N : ℝ) * γ_lam)) * π i (ρ ^ N))) ≤
      ((4 * q - p : ℕ) : ℝ) * C_max * ρ ^ (-((N : ℝ) * γ_lam)) *
        ∑ i : Fin (3 ^ (k - 1)), π i (ρ ^ N) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    have hc1 : c ⟨next4 k i.val, next4_lt k i.val⟩ ≤ C_max := hc_le _
    have hc2 : (if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) ≤ C_max := by
      split_ifs
      · exact liftMin3_le_bound hk hc_le _
      · exact le_of_lt hC_pos
    have h4qp : (((2 * q : ℕ) : ℝ) + (d2 : ℝ)) = ((4 * q - p : ℕ) : ℝ) := by
      have hnat : 2 * q + d2 = 4 * q - p := by omega
      exact_mod_cast hnat
    have hfac_nn : 0 ≤ ρ ^ (-((N : ℝ) * γ_lam)) * π i (ρ ^ N) :=
      mul_nonneg (by positivity) (hπ_nn i _)
    have h1 : c ⟨next4 k i.val, next4_lt k i.val⟩ * ((2 * q : ℕ) : ℝ) +
        (if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) * (d2 : ℝ) ≤
        ((4 * q - p : ℕ) : ℝ) * C_max := by
      have ha := mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg (2 * q))
      have hb := mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg d2)
      rw [← h4qp]; linarith only [ha, hb]
    have hmul := mul_le_mul_of_nonneg_right h1 hfac_nn
    linarith only [hmul]
  have hrearr :
      ∑ i : Fin (3 ^ (k - 1)),
        (lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
         (if i.val % 3 = 0 then
           lam ^ (-((d2 : ℝ) / (q : ℝ))) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩
         else 0) +
         (if i.val % 3 = 2 then
           lam ^ ((d1 : ℝ) / (q : ℝ)) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩
         else 0) - c i) * S i N ≤
      (∑ i : Fin (3 ^ (k - 1)),
        c ⟨next4 k i.val, next4_lt k i.val⟩ *
          (((2 * q : ℕ) : ℝ) * ρ ^ (-((N : ℝ) * γ_lam)) * π i (ρ ^ N))) +
      (∑ i : Fin (3 ^ (k - 1)),
        (if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) *
          ((d2 : ℝ) * ρ ^ (-((N : ℝ) * γ_lam)) * π i (ρ ^ N))) := by
    have hexp :
        ∑ i : Fin (3 ^ (k - 1)),
          (lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
           (if i.val % 3 = 0 then
             lam ^ (-((d2 : ℝ) / (q : ℝ))) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩
           else 0) +
           (if i.val % 3 = 2 then
             lam ^ ((d1 : ℝ) / (q : ℝ)) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩
           else 0) - c i) * S i N =
        (∑ i : Fin (3 ^ (k - 1)), c ⟨next4 k i.val, next4_lt k i.val⟩ * (lam ^ (-2 : ℝ) * S i N)) +
        (∑ i : Fin (3 ^ (k - 1)),
          (if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) *
            (lam ^ (-((d2 : ℝ) / (q : ℝ))) * S i N)) +
        (∑ i : Fin (3 ^ (k - 1)),
          (if i.val % 3 = 2 then liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ else 0) *
            (lam ^ ((d1 : ℝ) / (q : ℝ)) * S i N)) -
        (∑ i : Fin (3 ^ (k - 1)), c i * S i N) := by
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 1; congr 1; congr 1
      · apply Finset.sum_congr rfl; intro i _; ring
      · apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
      · apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
    have hsh1' :
        (∑ i : Fin (3 ^ (k - 1)), c ⟨next4 k i.val, next4_lt k i.val⟩ * (lam ^ (-2 : ℝ) * S i N)) -
        (∑ i : Fin (3 ^ (k - 1)), c ⟨next4 k i.val, next4_lt k i.val⟩ *
          (((2 * q : ℕ) : ℝ) * ρ ^ (-((N : ℝ) * γ_lam)) * π i (ρ ^ N))) ≤
        ∑ i : Fin (3 ^ (k - 1)), c ⟨next4 k i.val, next4_lt k i.val⟩ *
          ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ_lam)) * π i (ρ ^ t / ρ ^ (2 * q)) := by
      rw [← Finset.sum_sub_distrib]
      simpa [mul_sub] using hsh1
    have hsh2' :
        (∑ i : Fin (3 ^ (k - 1)),
          (if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) *
            (lam ^ (-((d2 : ℝ) / (q : ℝ))) * S i N)) -
        (∑ i : Fin (3 ^ (k - 1)),
          (if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) *
            ((d2 : ℝ) * ρ ^ (-((N : ℝ) * γ_lam)) * π i (ρ ^ N))) ≤
        ∑ i : Fin (3 ^ (k - 1)),
          (if i.val % 3 = 0 then liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) *
            ∑ t ∈ Finset.range (N + 1), ρ ^ (-((t : ℝ) * γ_lam)) * π i (ρ ^ t / ρ ^ d2) := by
      rw [← Finset.sum_sub_distrib]
      simpa [mul_sub] using hsh2
    linarith only [hexp, hsh1', hsh2', hsh3, hsum_t]
  have hS_ge_half : (1 / 2 : ℝ) ≤ ∑ i : Fin (3 ^ (k - 1)), S i N := by
    let i0 : Fin (3 ^ (k - 1)) := ⟨0, by omega⟩
    have hterm_q : (1 / 2 : ℝ) ≤ ρ ^ (-((q : ℝ) * γ_lam)) * π i0 (ρ ^ q) := by
      have hρq_lam : ρ ^ (-((q : ℝ) * γ_lam)) = lam⁻¹ := by
        rw [hρ_neg_m q, div_self (ne_of_gt hq_pos), Real.rpow_neg_one]
      rw [hρq_lam, hρ_q]
      have hπ2 : (1 : ℝ) ≤ π i0 2 := by
        dsimp only [π, i0]
        have h1 : 1 ≤ reachesOneModCount (3 ^ k) 2 (2 : ℝ) :=
          reachesOneModCount_pos_of_witness (n₀ := 2) (by decide)
            (Nat.mod_eq_of_lt (by omega)) reachesOne_two (by norm_num)
        exact_mod_cast h1
      have hinv_ge : (1 / 2 : ℝ) ≤ lam⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hlam_pos hlam2
      nlinarith only [hπ2, hinv_ge]
    have hS0 : ρ ^ (-((q : ℝ) * γ_lam)) * π i0 (ρ ^ q) ≤ S i0 N := by
      dsimp only [S]
      exact Finset.single_le_sum (s := Finset.range (N + 1)) (a := q)
        (f := fun (t : ℕ) => ρ ^ (-((t : ℝ) * γ_lam)) * π i0 (ρ ^ t))
        (fun t _ => mul_nonneg (by positivity) (hπ_nn i0 _))
        (Finset.mem_range.mpr (by omega))
    have htot : S i0 N ≤ ∑ i : Fin (3 ^ (k - 1)), S i N :=
      Finset.single_le_sum (fun i _ => hS_nn i N) (Finset.mem_univ i0)
    linarith only [hterm_q, hS0, htot]
  have hsum_π_le : ∑ i : Fin (3 ^ (k - 1)), π i (ρ ^ N) ≤ (reachesOneCount ⌊ρ ^ N⌋₊ : ℝ) := by
    let emb : Fin (3 ^ (k - 1)) ↪ Fin (3 ^ k) :=
      ⟨fun i => ⟨3 * i.val + 2, by have := i.isLt; omega⟩,
       fun a b h => by
         have hv : 3 * a.val + 2 = 3 * b.val + 2 := congrArg Fin.val h
         exact Fin.ext (by omega)⟩
    let Sfin : Finset (Fin (3 ^ k)) := Finset.univ.map emb
    have h1 : ∑ i : Fin (3 ^ (k - 1)), reachesOneModCount (3 ^ k) (3 * i.val + 2) (ρ ^ N) =
        ∑ r ∈ Sfin, reachesOneModCount (3 ^ k) r.val ((⌊ρ ^ N⌋₊ : ℕ) : ℝ) := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl; intro i _
      have hemb : (emb i).val = 3 * i.val + 2 := rfl
      rw [hemb]
      simp only [reachesOneModCount, Nat.floor_natCast]
    have h2 := sum_reachesOneModCount_le (3 ^ k) Sfin ⌊ρ ^ N⌋₊
    rw [← h1] at h2
    dsimp only [π]
    exact_mod_cast h2
  have h4qp_pos : (0 : ℝ) < ((4 * q - p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcomb : δ / 2 ≤ ((4 * q - p : ℕ) : ℝ) * C_max * ρ ^ (-((N : ℝ) * γ_lam)) *
      (reachesOneCount ⌊ρ ^ N⌋₊ : ℝ) := by
    have hmul1 : δ / 2 ≤ δ * ∑ i : Fin (3 ^ (k - 1)), S i N := by nlinarith only [hδ, hS_ge_half]
    have hmul2 : ((4 * q - p : ℕ) : ℝ) * C_max * ρ ^ (-((N : ℝ) * γ_lam)) *
        (∑ i : Fin (3 ^ (k - 1)), π i (ρ ^ N)) ≤
        ((4 * q - p : ℕ) : ℝ) * C_max * ρ ^ (-((N : ℝ) * γ_lam)) *
          (reachesOneCount ⌊ρ ^ N⌋₊ : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_π_le (by positivity)
    linarith only [hmul1, hdelta_sum, hrearr, htop_bound, hmul2]
  have hρN_eq : ρ ^ (-((N : ℝ) * γ_lam)) = ((ρ ^ N) ^ γ_lam)⁻¹ := by
    rw [← Real.rpow_natCast ρ N, ← Real.rpow_mul hρ_pos.le, Real.rpow_neg hρ_pos.le]
  rw [hρN_eq] at hcomb
  have hden_pos : (0 : ℝ) < 2 * ((4 * q - p : ℕ) : ℝ) * C_max := by positivity
  have hmul_pow := mul_le_mul_of_nonneg_right hcomb
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ρ ^ N) γ_lam)
  have hinv_cancel : ((ρ ^ N) ^ γ_lam)⁻¹ * (ρ ^ N) ^ γ_lam = 1 :=
    inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos (by positivity) γ_lam))
  have hrhs_simp :
      ((4 * q - p : ℕ) : ℝ) * C_max * ((ρ ^ N) ^ γ_lam)⁻¹ * (reachesOneCount ⌊ρ ^ N⌋₊ : ℝ) *
        (ρ ^ N) ^ γ_lam =
      ((4 * q - p : ℕ) : ℝ) * C_max * (reachesOneCount ⌊ρ ^ N⌋₊ : ℝ) := by
    calc _ = ((4 * q - p : ℕ) : ℝ) * C_max * (reachesOneCount ⌊ρ ^ N⌋₊ : ℝ) *
            (((ρ ^ N) ^ γ_lam)⁻¹ * (ρ ^ N) ^ γ_lam) := by ring
      _ = _ := by rw [hinv_cancel, mul_one]
  rw [hrhs_simp] at hmul_pow
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  linarith only [hmul_pow]

/-- **Theorem A4 (2-Step Discrete-Mellin Lower Bound on `reachesOneCount`)**:
from a compressed `3^(k-1)` super-solution with margin `δ > 0`, rational convergent `2^p ≤ 3^q`
(`0 < q < p < 2*q`), `λ ∈ (1, 2]`, and `γ ≤ log₂ λ`, proves the explicit unconditional lower bound
`δ / (4 * (4 * q - p) * C_max) * X^γ ≤ reachesOneCount X` for ALL `X ≥ 1`. -/
theorem krasikov_two_step_mellin_growth {k p q : ℕ} (hk : 2 ≤ k)
    (hq : 0 < q) (hqp : q < p) (hp2q : p < 2 * q) (h23 : 2 ^ p ≤ 3 ^ q)
    {lam γ δ C_max : ℝ} (hlam1 : 1 < lam) (hlam2 : lam ≤ 2)
    (hγ_le : (2 : ℝ) ^ γ ≤ lam) (hδ : 0 < δ) (hC_pos : 0 < C_max)
    (c : Fin (3 ^ (k - 1)) → ℝ) (hc_nn : ∀ i, 0 ≤ c i) (hc_le : ∀ i, c i ≤ C_max)
    (hineq : ∀ i : Fin (3 ^ (k - 1)),
      c i + δ ≤
        lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
        (if i.val % 3 = 0 then
          lam ^ (-(((2 * q - p : ℕ) : ℝ) / (q : ℝ))) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (((p - q : ℕ) : ℝ) / (q : ℝ)) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩
        else 0)) :
    ∀ X : ℕ, 1 ≤ X →
      δ / (4 * ((4 * q - p : ℕ) : ℝ) * C_max) * (X : ℝ) ^ γ ≤ (reachesOneCount X : ℝ) := by
  have h3k1_ge3 : 3 ≤ 3 ^ (k - 1) := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam1
  let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (q : ℝ))
  let γ_lam : ℝ := Real.log lam / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_lam_pos : 0 < γ_lam := div_pos (Real.log_pos hlam1) hlog2_pos
  have h2_rpow_γlam : (2 : ℝ) ^ γ_lam = lam := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : Real.log 2 * γ_lam = Real.log lam := by
      dsimp only [γ_lam]; field_simp [ne_of_gt hlog2_pos]
    rw [hmul, Real.exp_log hlam_pos]
  have hγ_le_lam : γ ≤ γ_lam := by
    have h1 : Real.log ((2 : ℝ) ^ γ) ≤ Real.log lam :=
      Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) γ) hγ_le
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
    dsimp only [γ_lam]
    exact (le_div_iff₀ hlog2_pos).mpr h1
  have hρ_gt1 : 1 < ρ := Real.one_lt_rpow (by norm_num) (by positivity)
  have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ_gt1
  have hρ_q : ρ ^ q = 2 := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_eq_div,
      div_self (ne_of_gt hq_pos), Real.rpow_one]
  have hgrid := krasikov_two_step_mellin_grid hk hq hqp hp2q h23 hlam1 hlam2 hδ hC_pos c hc_nn hc_le hineq
  intro X hX
  have h4qp_pos : (0 : ℝ) < ((4 * q - p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hX2 : 2 ≤ X
  · have hex : ∃ n : ℕ, (X : ℝ) < ρ ^ n := by
      obtain ⟨n, hn⟩ := exists_nat_gt ((X : ℝ) / (ρ - 1))
      refine ⟨n, ?_⟩
      have hρm : 0 < ρ - 1 := sub_pos.mpr hρ_gt1
      have hbern : 1 + (n : ℝ) * (ρ - 1) ≤ (1 + (ρ - 1)) ^ n :=
        one_add_mul_le_pow (by linarith) n
      rw [add_sub_cancel] at hbern
      have h1 : (X : ℝ) < (n : ℝ) * (ρ - 1) := (div_lt_iff₀ hρm).mp hn
      linarith only [hbern, h1]
    let N_hi := Nat.find hex
    have hN_hi_gt : (X : ℝ) < ρ ^ N_hi := Nat.find_spec hex
    have hq_lt : q < N_hi := by
      by_contra hle
      have h1 : ρ ^ N_hi ≤ ρ ^ q := pow_le_pow_right₀ hρ_gt1.le (by omega)
      have hX2R : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      linarith only [hN_hi_gt, h1, hρ_q, hX2R]
    let N := N_hi - 1
    have hN_ge : q ≤ N := by omega
    have hN_succ : N + 1 = N_hi := by omega
    have hρN_le : ρ ^ N ≤ (X : ℝ) := by
      by_contra hgt
      push Not at hgt
      exact Nat.find_min hex (by omega : N < N_hi) hgt
    have hX_lt : (X : ℝ) < ρ ^ (N + 1) := by rw [hN_succ]; exact hN_hi_gt
    have hfloor_le : ⌊ρ ^ N⌋₊ ≤ X := Nat.floor_le_of_le hρN_le
    have hcnt_mono : (reachesOneCount ⌊ρ ^ N⌋₊ : ℝ) ≤ (reachesOneCount X : ℝ) :=
      Nat.cast_le.mpr (reachesOneCount_mono hfloor_le)
    have hX_rpow_le : (X : ℝ) ^ γ ≤ (X : ℝ) ^ γ_lam :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : (1 : ℝ) ≤ (X : ℝ)) hγ_le_lam
    have hX_lt_pow : (X : ℝ) ^ γ_lam ≤ (ρ ^ (N + 1)) ^ γ_lam :=
      Real.rpow_le_rpow (by positivity) (le_of_lt hX_lt) hγ_lam_pos.le
    have hρ_succ_rpow : (ρ ^ (N + 1)) ^ γ_lam ≤ 2 * (ρ ^ N) ^ γ_lam := by
      rw [pow_succ, Real.mul_rpow (by positivity) hρ_pos.le]
      have hρ_γ : ρ ^ γ_lam ≤ 2 := by
        have h1 : ρ ^ γ_lam = lam ^ ((1 : ℝ) / (q : ℝ)) := by
          dsimp only [ρ]
          rw [← Real.rpow_mul (by norm_num), mul_comm ((1 : ℝ) / (q : ℝ)) γ_lam,
            Real.rpow_mul (by norm_num), h2_rpow_γlam]
        rw [h1]
        have h2 : lam ^ ((1 : ℝ) / (q : ℝ)) ≤ lam ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlam1.le (div_le_one_of_le₀ (by exact_mod_cast hq) hq_pos.le)
        rw [Real.rpow_one] at h2
        linarith only [h2, hlam2]
      have hnn := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ρ ^ N) γ_lam
      have hmul := mul_le_mul_of_nonneg_left hρ_γ hnn
      linarith only [hmul]
    have hg : δ / (2 * ((4 * q - p : ℕ) : ℝ) * C_max) * (ρ ^ N) ^ γ_lam ≤
        (reachesOneCount ⌊ρ ^ N⌋₊ : ℝ) := hgrid N hN_ge
    have hconst_pos : 0 < δ / (4 * ((4 * q - p : ℕ) : ℝ) * C_max) := by positivity
    have hhalf : δ / (4 * ((4 * q - p : ℕ) : ℝ) * C_max) * (2 * (ρ ^ N) ^ γ_lam) =
        δ / (2 * ((4 * q - p : ℕ) : ℝ) * C_max) * (ρ ^ N) ^ γ_lam := by ring
    have hstep1 : δ / (4 * ((4 * q - p : ℕ) : ℝ) * C_max) * (X : ℝ) ^ γ ≤
        δ / (4 * ((4 * q - p : ℕ) : ℝ) * C_max) * (2 * (ρ ^ N) ^ γ_lam) :=
      mul_le_mul_of_nonneg_left (le_trans hX_rpow_le (le_trans hX_lt_pow hρ_succ_rpow)) hconst_pos.le
    linarith only [hstep1, hhalf, hg, hcnt_mono]
  · have hX1 : X = 1 := by omega
    subst hX1
    have hcnt1 : (1 : ℝ) ≤ (reachesOneCount 1 : ℝ) := by
      exact_mod_cast reachesOneCount_pos (by decide : 1 ≤ 1)
    have hδ_le_C : δ ≤ C_max := by
      have hi1 := hineq ⟨1, by omega⟩
      simp only [show ¬ (1 % 3 = 0) by decide, show ¬ (1 % 3 = 2) by decide, ↓reduceIte, add_zero] at hi1
      have hlam_m2 : lam ^ (-2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlam1.le (by norm_num)
      have hmul : lam ^ (-2 : ℝ) * c ⟨next4 k 1, next4_lt k 1⟩ ≤ C_max := by
        calc lam ^ (-2 : ℝ) * c ⟨next4 k 1, next4_lt k 1⟩
            ≤ 1 * c ⟨next4 k 1, next4_lt k 1⟩ := mul_le_mul_of_nonneg_right hlam_m2 (hc_nn _)
          _ ≤ C_max := by rw [one_mul]; exact hc_le _
      linarith only [hi1, hmul, hc_nn ⟨1, by omega⟩]
    have h4qp_ge1 : (1 : ℝ) ≤ 4 * ((4 * q - p : ℕ) : ℝ) := by
      have : 1 ≤ 4 * (4 * q - p) := by omega
      exact_mod_cast this
    have hdiv_le1 : δ / (4 * ((4 * q - p : ℕ) : ℝ) * C_max) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hC_le : C_max ≤ 4 * ((4 * q - p : ℕ) : ℝ) * C_max := by
        calc C_max = 1 * C_max := (one_mul C_max).symm
          _ ≤ 4 * ((4 * q - p : ℕ) : ℝ) * C_max := mul_le_mul_of_nonneg_right h4qp_ge1 hC_pos.le
      exact le_trans hδ_le_C hC_le
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    exact le_trans hdiv_le1 hcnt1

/-!
### Soundness of `KrasikovCert` (Engine A: Pure-Integer Certificate → `reachesOneCount` Bound)
-/

private theorem cert_param_rpow_bounds (cert : KrasikovCert)
    (hparams : cert.checkParams = true) :
    2 ≤ cert.k ∧ 0 < cert.q_lam ∧ cert.q_lam < cert.p_lam ∧ cert.p_lam ≤ 2 * cert.q_lam ∧
    0 < cert.q_a ∧ cert.q_a < cert.p_a ∧ cert.p_a < 2 * cert.q_a ∧ 2 ^ cert.p_a ≤ 3 ^ cert.q_a ∧
    0 < cert.g_den ∧ 0 < cert.W_lhs ∧ 1 ≤ cert.c_min ∧ cert.c_min ≤ cert.c_max ∧
    (2 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ (cert.p_lam : ℝ) / (cert.q_lam : ℝ) ∧
    (cert.W_4 : ℝ) / (cert.W_lhs : ℝ) ≤ ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (-2 : ℝ) ∧
    (cert.W_34 : ℝ) / (cert.W_lhs : ℝ) ≤
      ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (-(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ))) ∧
    (cert.W_32 : ℝ) / (cert.W_lhs : ℝ) ≤
      ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (((cert.p_a - cert.q_a : ℕ) : ℝ) / (cert.q_a : ℝ)) := by
  unfold KrasikovCert.checkParams at hparams
  simp only [Bool.and_eq_true] at hparams
  rcases hparams with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk_b, hq_lam_b⟩, hlam_gt_b⟩, hlam_le2_b⟩, hq_a_b⟩, hqp_a_b⟩, hp2q_a_b⟩, h23_b⟩,
      hg_den_b⟩, hW_lhs_b⟩, hc_min_b⟩, hc_minmax_b⟩, hγ_pow_b⟩, hW4_pow_b⟩, hW34_pow_b⟩, hW32_pow_b⟩
  have hk : 2 ≤ cert.k := Nat.ble_eq.mp hk_b
  have hq_lam : 0 < cert.q_lam := Nat.blt_eq.mp hq_lam_b
  have hlam_gt : cert.q_lam < cert.p_lam := Nat.blt_eq.mp hlam_gt_b
  have hlam_le2 : cert.p_lam ≤ 2 * cert.q_lam := Nat.ble_eq.mp hlam_le2_b
  have hq_a : 0 < cert.q_a := Nat.blt_eq.mp hq_a_b
  have hqp_a : cert.q_a < cert.p_a := Nat.blt_eq.mp hqp_a_b
  have hp2q_a : cert.p_a < 2 * cert.q_a := Nat.blt_eq.mp hp2q_a_b
  have h23 : 2 ^ cert.p_a ≤ 3 ^ cert.q_a := Nat.ble_eq.mp h23_b
  have hg_den : 0 < cert.g_den := Nat.blt_eq.mp hg_den_b
  have hW_lhs : 0 < cert.W_lhs := Nat.blt_eq.mp hW_lhs_b
  have hc_min : 1 ≤ cert.c_min := Nat.ble_eq.mp hc_min_b
  have hc_minmax : cert.c_min ≤ cert.c_max := Nat.ble_eq.mp hc_minmax_b
  have hγ_pow : 2 ^ cert.g_num * cert.q_lam ^ cert.g_den ≤ cert.p_lam ^ cert.g_den := Nat.ble_eq.mp hγ_pow_b
  have hW4_pow : cert.W_4 * cert.p_lam ^ 2 ≤ cert.W_lhs * cert.q_lam ^ 2 := Nat.ble_eq.mp hW4_pow_b
  have hW34_pow : cert.W_34 ^ cert.q_a * cert.p_lam ^ (2 * cert.q_a - cert.p_a) ≤
      cert.W_lhs ^ cert.q_a * cert.q_lam ^ (2 * cert.q_a - cert.p_a) := Nat.ble_eq.mp hW34_pow_b
  have hW32_pow : cert.W_32 ^ cert.q_a * cert.q_lam ^ (cert.p_a - cert.q_a) ≤
      cert.W_lhs ^ cert.q_a * cert.p_lam ^ (cert.p_a - cert.q_a) := Nat.ble_eq.mp hW32_pow_b
  have hql_pos : (0 : ℝ) < (cert.q_lam : ℝ) := Nat.cast_pos.mpr hq_lam
  have hpl_pos : (0 : ℝ) < (cert.p_lam : ℝ) := Nat.cast_pos.mpr (lt_trans hq_lam hlam_gt)
  have hqa_pos : (0 : ℝ) < (cert.q_a : ℝ) := Nat.cast_pos.mpr hq_a
  have hgd_pos : (0 : ℝ) < (cert.g_den : ℝ) := Nat.cast_pos.mpr hg_den
  have hWl_pos : (0 : ℝ) < (cert.W_lhs : ℝ) := Nat.cast_pos.mpr hW_lhs
  let lam : ℝ := (cert.p_lam : ℝ) / (cert.q_lam : ℝ)
  have hlam_pos : 0 < lam := div_pos hpl_pos hql_pos
  have hγ_bound : (2 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ lam := by
    have hpow : ((2 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ))) ^ cert.g_den ≤ lam ^ cert.g_den := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        div_mul_cancel₀ _ (ne_of_gt hgd_pos), Real.rpow_natCast]
      dsimp only [lam]
      rw [div_pow, le_div_iff₀ (pow_pos hql_pos _)]
      exact_mod_cast hγ_pow
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (cert.g_den : ℝ))
    rw [← Real.rpow_natCast _ cert.g_den, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hgd_pos), Real.rpow_one,
      ← Real.rpow_natCast lam cert.g_den, ← Real.rpow_mul hlam_pos.le,
      mul_one_div_cancel (ne_of_gt hgd_pos), Real.rpow_one] at hle
    exact hle
  have hW4_bound : (cert.W_4 : ℝ) / (cert.W_lhs : ℝ) ≤ lam ^ (-2 : ℝ) := by
    have hR : (cert.W_4 : ℝ) * (cert.p_lam : ℝ) ^ 2 ≤ (cert.W_lhs : ℝ) * (cert.q_lam : ℝ) ^ 2 := by
      exact_mod_cast hW4_pow
    have hlam_m2 : lam ^ (-2 : ℝ) = (cert.q_lam : ℝ) ^ 2 / (cert.p_lam : ℝ) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam_pos.le, Real.rpow_natCast]
      dsimp only [lam]; rw [div_pow, inv_div]
    rw [hlam_m2, div_le_div_iff₀ hWl_pos (pow_pos hpl_pos 2)]
    linarith
  have hW34_bound : (cert.W_34 : ℝ) / (cert.W_lhs : ℝ) ≤
      lam ^ (-(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ))) := by
    have hpow : ((cert.W_34 : ℝ) / (cert.W_lhs : ℝ)) ^ cert.q_a ≤
        (lam ^ (-(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ)))) ^ cert.q_a := by
      rw [div_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam_pos.le,
        neg_mul, div_mul_cancel₀ _ (ne_of_gt hqa_pos), Real.rpow_neg hlam_pos.le, Real.rpow_natCast]
      dsimp only [lam]
      rw [div_pow, inv_div, div_le_div_iff₀ (pow_pos hWl_pos _) (pow_pos hpl_pos _)]
      rw [mul_comm ((cert.q_lam : ℝ) ^ _)]
      exact_mod_cast hW34_pow
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (cert.q_a : ℝ))
    rw [← Real.rpow_natCast _ cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one,
      ← Real.rpow_natCast (lam ^ _) cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one] at hle
    exact hle
  have hW32_bound : (cert.W_32 : ℝ) / (cert.W_lhs : ℝ) ≤
      lam ^ (((cert.p_a - cert.q_a : ℕ) : ℝ) / (cert.q_a : ℝ)) := by
    have hpow : ((cert.W_32 : ℝ) / (cert.W_lhs : ℝ)) ^ cert.q_a ≤
        (lam ^ (((cert.p_a - cert.q_a : ℕ) : ℝ) / (cert.q_a : ℝ))) ^ cert.q_a := by
      rw [div_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam_pos.le,
        div_mul_cancel₀ _ (ne_of_gt hqa_pos), Real.rpow_natCast]
      dsimp only [lam]
      rw [div_pow, div_le_div_iff₀ (pow_pos hWl_pos _) (pow_pos hql_pos _)]
      rw [mul_comm ((cert.p_lam : ℝ) ^ _)]
      exact_mod_cast hW32_pow
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (cert.q_a : ℝ))
    rw [← Real.rpow_natCast _ cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one,
      ← Real.rpow_natCast (lam ^ _) cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one] at hle
    exact hle
  exact ⟨hk, hq_lam, hlam_gt, hlam_le2, hq_a, hqp_a, hp2q_a, h23, hg_den, hW_lhs,
    hc_min, hc_minmax, hγ_bound, hW4_bound, hW34_bound, hW32_bound⟩

private theorem cert_checkIdx_extract (cert : KrasikovCert)
    (hk : 2 ≤ cert.k) (hc_min : 1 ≤ cert.c_min)
    (hidx : ∀ i < 3 ^ (cert.k - 1), checkIdx cert i = true) :
    (∃ t0 t1 t2, cert.cTree = TriTree.node t0 t1 t2) ∧
    (∀ i : Fin (3 ^ (cert.k - 1)),
      cert.c_min ≤ TriTree.get (cert.k - 1) cert.cTree i.val ∧
      TriTree.get (cert.k - 1) cert.cTree i.val ≤ cert.c_max ∧
      TriTree.get (cert.k - 1) cert.cTree i.val * cert.W_lhs + 1 ≤
        TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
        (if i.val % 3 = 0 then
          TriTree.min3 (cert.k - 1) cert.cTree (r1 cert.k i.val) * cert.W_34
        else 0) +
        (if i.val % 3 = 2 then
          TriTree.min3 (cert.k - 1) cert.cTree (r3 cert.k i.val) * cert.W_32
        else 0)) := by
  have h3k1_pos : 0 < 3 ^ (cert.k - 1) := Nat.pow_pos (by decide)
  have hnode : ∃ t0 t1 t2, cert.cTree = TriTree.node t0 t1 t2 := by
    have h0 := hidx 0 h3k1_pos
    dsimp only [checkIdx] at h0
    cases htree : cert.cTree with
    | leaf v =>
      have hd_eq : cert.k - 1 = (cert.k - 2) + 1 := by omega
      rw [htree, hd_eq, TriTree.get_succ_leaf] at h0
      have hble : Nat.ble cert.c_min 0 = false := by
        cases hb : Nat.ble cert.c_min 0 with
        | true => have := Nat.ble_eq.mp hb; omega
        | false => rfl
      rw [hble] at h0; cases h0
    | node t0 t1 t2 => exact ⟨t0, t1, t2, rfl⟩
  refine ⟨hnode, fun i => ?_⟩
  have hi := hidx i.val i.isLt
  dsimp only [checkIdx] at hi
  cases hlo : Nat.ble cert.c_min (TriTree.get (cert.k - 1) cert.cTree i.val) with
  | false => rw [hlo] at hi; cases hi
  | true =>
    cases hhi : Nat.ble (TriTree.get (cert.k - 1) cert.cTree i.val) cert.c_max with
    | false => rw [hlo, hhi] at hi; cases hi
    | true =>
      rw [hlo, hhi] at hi
      have hc1 : cert.c_min ≤ TriTree.get (cert.k - 1) cert.cTree i.val := Nat.ble_eq.mp hlo
      have hc2 : TriTree.get (cert.k - 1) cert.cTree i.val ≤ cert.c_max := Nat.ble_eq.mp hhi
      have hlt : TriTree.get (cert.k - 1) cert.cTree i.val * cert.W_lhs <
          (match i.val % 3 with
          | 0 => TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
                 TriTree.min3 (cert.k - 1) cert.cTree (r1 cert.k i.val) * cert.W_34
          | 2 => TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
                 TriTree.min3 (cert.k - 1) cert.cTree (r3 cert.k i.val) * cert.W_32
          | _ => TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4) :=
        Nat.blt_eq.mp hi
      refine ⟨hc1, hc2, ?_⟩
      have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · rw [hm] at hlt
        simp only [hm, ↓reduceIte, show ¬ (0 = 2) by decide, add_zero]
        exact Nat.succ_le_of_lt hlt
      · rw [hm] at hlt
        simp only [hm, ↓reduceIte, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, add_zero]
        exact Nat.succ_le_of_lt hlt
      · rw [hm] at hlt
        simp only [hm, ↓reduceIte, show ¬ (2 = 0) by decide, add_zero]
        exact Nat.succ_le_of_lt hlt

/-- **Explicit-Constant Soundness of `KrasikovCert` (forall form, Engine A)**:
if `cert.checkParams = true` and `∀ i < 3^(cert.k - 1), checkIdx cert i = true`, then unconditionally
for EVERY `X ≥ 1`:
`(1 / (4 * (4 * q_a - p_a) * c_max * W_lhs)) * X ^ (g_num / g_den) ≤ reachesOneCount X`. -/
theorem reachesOneCount_explicit_lower_bound_of_cert_forall (cert : KrasikovCert)
    (hparams : cert.checkParams = true)
    (hidx : ∀ i < 3 ^ (cert.k - 1), checkIdx cert i = true) :
    ∀ X : ℕ, 1 ≤ X →
      (1 : ℝ) / (4 * ((4 * cert.q_a - cert.p_a : ℕ) : ℝ) * (cert.c_max : ℝ) * (cert.W_lhs : ℝ)) *
        (X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤
        (reachesOneCount X : ℝ) := by
  rcases cert_param_rpow_bounds cert hparams with
    ⟨hk, hq_lam, hlam_gt, hlam_le2, hq_a, hqp_a, hp2q_a, h23, hg_den, hW_lhs,
      hc_min, hc_minmax, hγ_bound, hW4_bound, hW34_bound, hW32_bound⟩
  rcases cert_checkIdx_extract cert hk hc_min hidx with ⟨⟨t0, t1, t2, htree⟩, hall⟩
  have hWl_pos : (0 : ℝ) < (cert.W_lhs : ℝ) := Nat.cast_pos.mpr hW_lhs
  have hC_pos : (0 : ℝ) < (cert.c_max : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam1 : (1 : ℝ) < (cert.p_lam : ℝ) / (cert.q_lam : ℝ) := by
    rw [one_lt_div (Nat.cast_pos.mpr hq_lam)]; exact_mod_cast hlam_gt
  have hlam2 : (cert.p_lam : ℝ) / (cert.q_lam : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hq_lam)]; exact_mod_cast hlam_le2
  let cR (i : Fin (3 ^ (cert.k - 1))) : ℝ := (TriTree.get (cert.k - 1) cert.cTree i.val : ℝ)
  have hmin3_eq : ∀ r : Fin (3 ^ (cert.k - 2)),
      (TriTree.min3 (cert.k - 1) cert.cTree r.val : ℝ) = liftMin3 hk cR r := by
    intro r
    have hd_eq : cert.k - 1 = (cert.k - 2) + 1 := by omega
    have hnat : TriTree.min3 (cert.k - 1) cert.cTree r.val =
        min (TriTree.get (cert.k - 1) cert.cTree r.val)
          (min (TriTree.get (cert.k - 1) cert.cTree (r.val + 3 ^ (cert.k - 2)))
               (TriTree.get (cert.k - 1) cert.cTree (r.val + 2 * 3 ^ (cert.k - 2)))) := by
      rw [htree, hd_eq]
      exact TriTree.min3_eq_min_get (cert.k - 2) t0 t1 t2 r.isLt
    rw [hnat]
    unfold liftMin3
    dsimp only [cR]
    simp only [Nat.cast_min]
  have hineq : ∀ i : Fin (3 ^ (cert.k - 1)),
      cR i + (1 : ℝ) / (cert.W_lhs : ℝ) ≤
        ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (-2 : ℝ) * cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ +
        (if i.val % 3 = 0 then
          ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (-(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ))) *
            liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (((cert.p_a - cert.q_a : ℕ) : ℝ) / (cert.q_a : ℝ)) *
            liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩
        else 0) := by
    intro i
    have hnat := (hall i).2.2
    have hR : (cR i) * (cert.W_lhs : ℝ) + 1 ≤
        cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ * (cert.W_4 : ℝ) +
        (if i.val % 3 = 0 then
          liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩ * (cert.W_34 : ℝ)
        else 0) +
        (if i.val % 3 = 2 then
          liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩ * (cert.W_32 : ℝ)
        else 0) := by
      have hR0 : ((TriTree.get (cert.k - 1) cert.cTree i.val * cert.W_lhs + 1 : ℕ) : ℝ) ≤
          ((TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
            (if i.val % 3 = 0 then
              TriTree.min3 (cert.k - 1) cert.cTree (r1 cert.k i.val) * cert.W_34
            else 0) +
            (if i.val % 3 = 2 then
              TriTree.min3 (cert.k - 1) cert.cTree (r3 cert.k i.val) * cert.W_32
            else 0) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hR0
      have h1 := hmin3_eq ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩
      have h3 := hmin3_eq ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩
      dsimp only [cR]
      split_ifs at hR0 ⊢
      · omega
      · rw [← h1]; exact hR0
      · rw [← h3]; exact hR0
      · exact hR0
    have hdiv := div_le_div_of_nonneg_right hR hWl_pos.le
    have hlhs : (cR i * (cert.W_lhs : ℝ) + 1) / (cert.W_lhs : ℝ) = cR i + 1 / (cert.W_lhs : ℝ) := by
      rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hWl_pos)]
    rw [hlhs, add_div, add_div] at hdiv
    have ht1 : cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ * (cert.W_4 : ℝ) / (cert.W_lhs : ℝ) ≤
        ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (-2 : ℝ) * cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ := by
      rw [mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right hW4_bound (Nat.cast_nonneg _)
    have ht2 : (if i.val % 3 = 0 then liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩ * (cert.W_34 : ℝ) else 0) /
        (cert.W_lhs : ℝ) ≤
        (if i.val % 3 = 0 then
          ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (-(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ))) *
            liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩
        else 0) := by
      split_ifs
      · rw [mul_div_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right hW34_bound (liftMin3_nonneg hk (fun _ => Nat.cast_nonneg _) _)
      · rw [zero_div]
    have ht3 : (if i.val % 3 = 2 then liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩ * (cert.W_32 : ℝ) else 0) /
        (cert.W_lhs : ℝ) ≤
        (if i.val % 3 = 2 then
          ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (((cert.p_a - cert.q_a : ℕ) : ℝ) / (cert.q_a : ℝ)) *
            liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩
        else 0) := by
      split_ifs
      · rw [mul_div_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right hW32_bound (liftMin3_nonneg hk (fun _ => Nat.cast_nonneg _) _)
      · rw [zero_div]
    linarith
  have hmain := krasikov_two_step_mellin_growth hk hq_a hqp_a hp2q_a h23 hlam1 hlam2 hγ_bound
    (by positivity : (0 : ℝ) < 1 / (cert.W_lhs : ℝ)) hC_pos cR
    (fun _ => Nat.cast_nonneg _) (fun i => Nat.cast_le.mpr (hall i).2.1) hineq
  intro X hX
  have hEq : (1 : ℝ) / (cert.W_lhs : ℝ) / (4 * ((4 * cert.q_a - cert.p_a : ℕ) : ℝ) * (cert.c_max : ℝ)) =
      (1 : ℝ) / (4 * ((4 * cert.q_a - cert.p_a : ℕ) : ℝ) * (cert.c_max : ℝ) * (cert.W_lhs : ℝ)) := by
    field_simp
  rw [← hEq]
  exact hmain X hX

/-- **Explicit-Constant Soundness of `KrasikovCert` (chunked `checkRange` form, Engine A)**. -/
theorem reachesOneCount_explicit_lower_bound_of_cert (cert : KrasikovCert)
    (hparams : cert.checkParams = true)
    (hrange : checkRange cert 0 (3 ^ (cert.k - 1)) = true) :
    ∀ X : ℕ, 1 ≤ X →
      (1 : ℝ) / (4 * ((4 * cert.q_a - cert.p_a : ℕ) : ℝ) * (cert.c_max : ℝ) * (cert.W_lhs : ℝ)) *
        (X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤
        (reachesOneCount X : ℝ) :=
  reachesOneCount_explicit_lower_bound_of_cert_forall cert hparams (fun i hi =>
    checkRange_sound hrange i (Nat.zero_le _) (by simpa using hi))

/-- **Master Soundness Theorem for `KrasikovCert` (forall form, Engine A)**:
from `cert.checkParams = true` and `∀ i < 3^(cert.k - 1), checkIdx cert i = true`, proves
`∃ c > 0, ∀ X ≥ 1, c * X ^ (g_num / g_den) ≤ reachesOneCount X`. -/
theorem reachesOneCount_lower_bound_of_cert_forall (cert : KrasikovCert)
    (hparams : cert.checkParams = true)
    (hidx : ∀ i < 3 ^ (cert.k - 1), checkIdx cert i = true) :
    ∃ c : ℝ, 0 < c ∧
      ∀ X : ℕ, 1 ≤ X →
        c * (X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ (reachesOneCount X : ℝ) := by
  rcases cert_param_rpow_bounds cert hparams with
    ⟨_, _, _, _, hq_a, hqp_a, hp2q_a, _, _, hW_lhs, hc_min, hc_minmax, _, _, _, _⟩
  have hpos : (0 : ℝ) <
      (1 : ℝ) / (4 * ((4 * cert.q_a - cert.p_a : ℕ) : ℝ) * (cert.c_max : ℝ) * (cert.W_lhs : ℝ)) := by
    have h1 : (0 : ℝ) < ((4 * cert.q_a - cert.p_a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < (cert.c_max : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3 : (0 : ℝ) < (cert.W_lhs : ℝ) := Nat.cast_pos.mpr hW_lhs
    positivity
  exact ⟨_, hpos, reachesOneCount_explicit_lower_bound_of_cert_forall cert hparams hidx⟩

/-- **Master Soundness Theorem for `KrasikovCert` (chunked `checkRange` form, Engine A)**:
the canonical entry point for `Collatz/KrasikovCert.lean` (`k = 2, 3, ..., 11, 12`). -/
theorem reachesOneCount_lower_bound_of_cert (cert : KrasikovCert)
    (hparams : cert.checkParams = true)
    (hrange : checkRange cert 0 (3 ^ (cert.k - 1)) = true) :
    ∃ c : ℝ, 0 < c ∧
      ∀ X : ℕ, 1 ≤ X →
        c * (X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ (reachesOneCount X : ℝ) :=
  reachesOneCount_lower_bound_of_cert_forall cert hparams (fun i hi =>
    checkRange_sound hrange i (Nat.zero_le _) (by simpa using hi))

/-!
### High-Speed Structural `wTree` + `checkSubW` Verifier (`3×` Faster for `k = 11, 12`!)

Precomputing the depth-`(k-2)` minimum tree `wTree` verified structurally by `TriTree.checkZipMin3`
and walking subtrees of `cert.cTree` directly via `checkSubW` eliminates both `c[i]` lookups and
triple-subtree `min3` traversals, decomposing cleanly into independent `243`-leaf pure-kernel `rfl`
lemmas that verify `k = 11` (`γ = 21/25 = 0.84`) and `k = 12` (`γ = 17/20 = 0.85`) well within
default heartbeats.
-/

/-- Structural depth-`d` verifier checking `w[r] = min (t0[r], t1[r], t2[r])` at every leaf. -/
def TriTree.checkZipMin3 : ℕ → TriTree → TriTree → TriTree → TriTree → Bool
  | 0, TriTree.leaf a, TriTree.leaf b, TriTree.leaf c, TriTree.leaf w =>
      Nat.beq w (natMin a (natMin b c))
  | d + 1, TriTree.node a0 a1 a2, TriTree.node b0 b1 b2,
      TriTree.node c0 c1 c2, TriTree.node w0 w1 w2 =>
      TriTree.checkZipMin3 d a0 b0 c0 w0 &&
      TriTree.checkZipMin3 d a1 b1 c1 w1 &&
      TriTree.checkZipMin3 d a2 b2 c2 w2
  | _, _, _, _, _ => false

theorem TriTree.checkZipMin3_node {d : ℕ}
    {a0 a1 a2 b0 b1 b2 c0 c1 c2 w0 w1 w2 : TriTree}
    (h0 : TriTree.checkZipMin3 d a0 b0 c0 w0 = true)
    (h1 : TriTree.checkZipMin3 d a1 b1 c1 w1 = true)
    (h2 : TriTree.checkZipMin3 d a2 b2 c2 w2 = true) :
    TriTree.checkZipMin3 (d + 1)
      (TriTree.node a0 a1 a2) (TriTree.node b0 b1 b2)
      (TriTree.node c0 c1 c2) (TriTree.node w0 w1 w2) = true := by
  simp [TriTree.checkZipMin3, h0, h1, h2]

theorem TriTree.checkZipMin3_sound : ∀ (d : ℕ) (t0 t1 t2 w : TriTree),
    TriTree.checkZipMin3 d t0 t1 t2 w = true →
    ∀ r < 3 ^ d, TriTree.get d w r = TriTree.min3 (d + 1) (TriTree.node t0 t1 t2) r := by
  intro d
  induction d with
  | zero =>
    intro t0 t1 t2 w h r hr
    cases t0 with
    | node _ _ _ => cases h
    | leaf a =>
      cases t1 with
      | node _ _ _ => cases h
      | leaf b =>
        cases t2 with
        | node _ _ _ => cases h
        | leaf c =>
          cases w with
          | node _ _ _ => cases h
          | leaf wv =>
            have heq : wv = natMin a (natMin b c) := Nat.beq_eq.mp h
            simpa [TriTree.get, TriTree.getAux, TriTree.min3] using heq
  | succ d' ih =>
    intro t0 t1 t2 w h r hr
    cases t0 with
    | leaf _ => cases h
    | node a0 a1 a2 =>
      cases t1 with
      | leaf _ => cases h
      | node b0 b1 b2 =>
        cases t2 with
        | leaf _ => cases h
        | node c0 c1 c2 =>
          cases w with
          | leaf _ => cases h
          | node w0 w1 w2 =>
            simp only [TriTree.checkZipMin3, Bool.and_eq_true] at h
            rcases h with ⟨⟨h0, h1⟩, h2⟩
            have hpow : 3 * 3 ^ d' = 3 ^ (d' + 1) := by
              rw [mul_comm, ← Nat.pow_succ]
            have hmin3_step : ∀ (x0 x1 x2 : TriTree) (idx : ℕ),
                TriTree.min3 (d' + 2) (TriTree.node x0 x1 x2) idx =
                  natMin (TriTree.get (d' + 1) x0 idx)
                    (natMin (TriTree.get (d' + 1) x1 idx) (TriTree.get (d' + 1) x2 idx)) := by
              intro x0 x1 x2 idx; rfl
            rw [hmin3_step, TriTree.get_succ_node, TriTree.get_succ_node,
              TriTree.get_succ_node, TriTree.get_succ_node]
            by_cases hr1 : r < 3 ^ d'
            · simp only [hr1, ↓reduceIte]
              simpa [TriTree.min3, TriTree.get] using ih a0 b0 c0 w0 h0 r hr1
            · by_cases hr2 : r < 2 * 3 ^ d'
              · simp only [hr1, hr2, ↓reduceIte]
                simpa [TriTree.min3, TriTree.get] using ih a1 b1 c1 w1 h1 (r - 3 ^ d') (by omega)
              · simp only [hr1, hr2, ↓reduceIte]
                simpa [TriTree.min3, TriTree.get] using ih a2 b2 c2 w2 h2 (r - 2 * 3 ^ d') (by omega)

/-- Fast per-row verifier using pre-unpacked leaf value `v = c[i]` and precomputed `wTree = min3(c)`. -/
def checkRowW (N M strideN strideM W4 W34 W32 Wlhs c_min c_max : ℕ)
    (cTree wTree : TriTree) (dN dM i v : ℕ) : Bool :=
  match Nat.ble c_min v, Nat.ble v c_max with
  | true, true =>
    let rhs0 := TriTree.getAux dN strideN cTree ((4 * i + 2) % N) * W4
    let rhs :=
      match i % 3 with
      | 0 => rhs0 + TriTree.getAux dM strideM wTree ((4 * (i / 3)) % M) * W34
      | 2 => rhs0 + TriTree.getAux dM strideM wTree ((2 * (i / 3) + 1) % M) * W32
      | _ => rhs0
    Nat.blt (v * Wlhs) rhs
  | _, _ => false

/-- Structural subtree verifier walking a depth-`subD` subtree `sub` of `cTree` at index offset `base`. -/
def checkSubW (N M strideN strideM W4 W34 W32 Wlhs c_min c_max : ℕ)
    (cTree wTree : TriTree) (dN dM : ℕ) : ℕ → ℕ → ℕ → TriTree → Bool
  | 0, _, base, TriTree.leaf v =>
      checkRowW N M strideN strideM W4 W34 W32 Wlhs c_min c_max cTree wTree dN dM base v
  | subD + 1, subStride, base, TriTree.node s0 s1 s2 =>
      let ns := subStride / 3
      checkSubW N M strideN strideM W4 W34 W32 Wlhs c_min c_max cTree wTree dN dM subD ns base s0 &&
      checkSubW N M strideN strideM W4 W34 W32 Wlhs c_min c_max cTree wTree dN dM subD ns (base + subStride) s1 &&
      checkSubW N M strideN strideM W4 W34 W32 Wlhs c_min c_max cTree wTree dN dM subD ns (base + 2 * subStride) s2
  | _, _, _, _ => false

theorem checkSubW_node {N M strideN strideM W4 W34 W32 Wlhs c_min c_max dN dM subD subStride base : ℕ}
    {cTree wTree s0 s1 s2 : TriTree}
    (h0 : checkSubW N M strideN strideM W4 W34 W32 Wlhs c_min c_max cTree wTree dN dM
      subD (subStride / 3) base s0 = true)
    (h1 : checkSubW N M strideN strideM W4 W34 W32 Wlhs c_min c_max cTree wTree dN dM
      subD (subStride / 3) (base + subStride) s1 = true)
    (h2 : checkSubW N M strideN strideM W4 W34 W32 Wlhs c_min c_max cTree wTree dN dM
      subD (subStride / 3) (base + 2 * subStride) s2 = true) :
    checkSubW N M strideN strideM W4 W34 W32 Wlhs c_min c_max cTree wTree dN dM
      (subD + 1) subStride base (TriTree.node s0 s1 s2) = true := by
  simp [checkSubW, h0, h1, h2]

theorem checkSubW_sound {N M strideN strideM W4 W34 W32 Wlhs c_min c_max dN dM : ℕ}
    {cTree wTree : TriTree} :
    ∀ (subD base : ℕ) (sub : TriTree),
      checkSubW N M strideN strideM W4 W34 W32 Wlhs c_min c_max cTree wTree dN dM
        subD (3 ^ (subD - 1)) base sub = true →
      ∀ j < 3 ^ subD,
        checkRowW N M strideN strideM W4 W34 W32 Wlhs c_min c_max cTree wTree dN dM
          (base + j) (TriTree.get subD sub j) = true := by
  intro subD
  induction subD with
  | zero =>
    intro base sub h j hj
    have hj0 : j = 0 := by omega
    subst hj0
    cases sub with
    | node _ _ _ => cases h
    | leaf v => simpa [checkSubW, TriTree.get, TriTree.getAux] using h
  | succ d' ih =>
    intro base sub h j hj
    cases sub with
    | leaf _ => cases h
    | node s0 s1 s2 =>
      simp only [Nat.add_sub_cancel, checkSubW, Bool.and_eq_true] at h
      rcases h with ⟨⟨h0, h1⟩, h2⟩
      have hdiv : ∀ (x : ℕ), 3 ^ d' / 3 = 3 ^ (d' - 1) ∨ d' = 0 := by
        intro _; cases d' with
        | zero => exact Or.inr rfl
        | succ m =>
          left; rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
      have hstep_sub : ∀ (b : ℕ) (s : TriTree),
          checkSubW N M strideN strideM W4 W34 W32 Wlhs c_min c_max cTree wTree dN dM
            d' (3 ^ d' / 3) b s = true →
          ∀ u < 3 ^ d',
            checkRowW N M strideN strideM W4 W34 W32 Wlhs c_min c_max cTree wTree dN dM
              (b + u) (TriTree.get d' s u) = true := by
        intro b s hs u hu
        rcases hdiv 0 with hdiv_eq | rfl
        · rw [hdiv_eq] at hs
          exact ih b s hs u hu
        · have hu0 : u = 0 := by omega
          subst hu0
          cases s with
          | node _ _ _ => cases hs
          | leaf v => simpa [checkSubW, TriTree.get, TriTree.getAux] using hs
      have hpow : 3 * 3 ^ d' = 3 ^ (d' + 1) := by rw [mul_comm, ← Nat.pow_succ]
      rw [TriTree.get_succ_node]
      by_cases hj1 : j < 3 ^ d'
      · simp only [hj1, ↓reduceIte]
        exact hstep_sub base s0 h0 j hj1
      · by_cases hj2 : j < 2 * 3 ^ d'
        · simp only [hj1, hj2, ↓reduceIte]
          have hrew : base + 3 ^ d' + (j - 3 ^ d') = base + j := by omega
          simpa [hrew] using hstep_sub (base + 3 ^ d') s1 h1 (j - 3 ^ d') (by omega)
        · simp only [hj1, hj2, ↓reduceIte]
          have hrew : base + 2 * 3 ^ d' + (j - 2 * 3 ^ d') = base + j := by omega
          simpa [hrew] using hstep_sub (base + 2 * 3 ^ d') s2 h2 (j - 2 * 3 ^ d') (by omega)

/-- Lift a structural `wTree` + `checkSubW` proof (using a top-level `cTree` definition to avoid
projection overhead during kernel `rfl`) directly to `∀ i < 3^(cert.k - 1), checkIdx cert i = true`. -/
theorem checkIdx_forall_of_checkSubW (cert : KrasikovCert)
    (hk : 2 ≤ cert.k) (t0 t1 t2 cTree wTree : TriTree)
    (hcTree : cert.cTree = cTree)
    (htree : cTree = TriTree.node t0 t1 t2)
    (hzip : TriTree.checkZipMin3 (cert.k - 2) t0 t1 t2 wTree = true)
    (hsub : checkSubW (3 ^ (cert.k - 1)) (3 ^ (cert.k - 2))
      (3 ^ (cert.k - 2)) (3 ^ (cert.k - 3))
      cert.W_4 cert.W_34 cert.W_32 cert.W_lhs cert.c_min cert.c_max
      cTree wTree (cert.k - 1) (cert.k - 2)
      (cert.k - 1) (3 ^ (cert.k - 2)) 0 cTree = true) :
    ∀ i < 3 ^ (cert.k - 1), checkIdx cert i = true := by
  have hd_sub : cert.k - 1 - 1 = cert.k - 2 := by omega
  have hd_sub2 : cert.k - 2 - 1 = cert.k - 3 := by omega
  have hd_succ : cert.k - 2 + 1 = cert.k - 1 := by omega
  have hsub' : checkSubW (3 ^ (cert.k - 1)) (3 ^ (cert.k - 2))
      (3 ^ (cert.k - 1 - 1)) (3 ^ (cert.k - 2 - 1))
      cert.W_4 cert.W_34 cert.W_32 cert.W_lhs cert.c_min cert.c_max
      cTree wTree (cert.k - 1) (cert.k - 2)
      (cert.k - 1) (3 ^ (cert.k - 1 - 1)) 0 cTree = true := by
    simpa [hd_sub, hd_sub2] using hsub
  have hw_eq : ∀ r < 3 ^ (cert.k - 2),
      TriTree.get (cert.k - 2) wTree r = TriTree.min3 (cert.k - 1) cTree r := by
    intro r hr
    rw [htree, ← hd_succ]
    exact TriTree.checkZipMin3_sound (cert.k - 2) t0 t1 t2 wTree hzip r hr
  intro i hi
  have hrow := checkSubW_sound (cert.k - 1) 0 cTree hsub' i hi
  rw [Nat.zero_add] at hrow
  have hr1_eq : TriTree.getAux (cert.k - 2) (3 ^ (cert.k - 2 - 1)) wTree ((4 * (i / 3)) % 3 ^ (cert.k - 2)) =
      TriTree.min3 (cert.k - 1) cTree ((4 * (i / 3)) % 3 ^ (cert.k - 2)) :=
    hw_eq (r1 cert.k i) (r1_lt cert.k i)
  have hr3_eq : TriTree.getAux (cert.k - 2) (3 ^ (cert.k - 2 - 1)) wTree ((2 * (i / 3) + 1) % 3 ^ (cert.k - 2)) =
      TriTree.min3 (cert.k - 1) cTree ((2 * (i / 3) + 1) % 3 ^ (cert.k - 2)) :=
    hw_eq (r3 cert.k i) (r3_lt cert.k i)
  unfold checkRowW at hrow
  unfold checkIdx
  rw [hcTree]
  dsimp only [next4, r1, r3, TriTree.get]
  dsimp only [TriTree.get] at hrow
  rw [hr1_eq, hr3_eq] at hrow
  exact hrow

/-- **Explicit-Constant Soundness of `KrasikovCert` (High-Speed Structural `wTree` + `checkSubW` Form, Engine A)**. -/
theorem reachesOneCount_explicit_lower_bound_of_cert_wtree (cert : KrasikovCert)
    (t0 t1 t2 cTree wTree : TriTree)
    (hcTree : cert.cTree = cTree)
    (htree : cTree = TriTree.node t0 t1 t2)
    (hparams : cert.checkParams = true)
    (hzip : TriTree.checkZipMin3 (cert.k - 2) t0 t1 t2 wTree = true)
    (hsub : checkSubW (3 ^ (cert.k - 1)) (3 ^ (cert.k - 2))
      (3 ^ (cert.k - 2)) (3 ^ (cert.k - 3))
      cert.W_4 cert.W_34 cert.W_32 cert.W_lhs cert.c_min cert.c_max
      cTree wTree (cert.k - 1) (cert.k - 2)
      (cert.k - 1) (3 ^ (cert.k - 2)) 0 cTree = true) :
    ∀ X : ℕ, 1 ≤ X →
      (1 : ℝ) / (4 * ((4 * cert.q_a - cert.p_a : ℕ) : ℝ) * (cert.c_max : ℝ) * (cert.W_lhs : ℝ)) *
        (X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤
        (reachesOneCount X : ℝ) := by
  have hk : 2 ≤ cert.k := (cert_param_rpow_bounds cert hparams).1
  exact reachesOneCount_explicit_lower_bound_of_cert_forall cert hparams
    (checkIdx_forall_of_checkSubW cert hk t0 t1 t2 cTree wTree hcTree htree hzip hsub)

/-- **Master Soundness Theorem for `KrasikovCert` (High-Speed Structural `wTree` + `checkSubW` Form, Engine A)**:
designed for `k = 11` (`γ = 21/25 = 0.84`) and `k = 12` (`γ = 17/20 = 0.85`, NEW WORLD RECORD)
using `243`-leaf pure-kernel `rfl` chunk proofs on top-level `cTree` combined via `checkZipMin3_node`
and `checkSubW_node`. -/
theorem reachesOneCount_lower_bound_of_cert_wtree (cert : KrasikovCert)
    (t0 t1 t2 cTree wTree : TriTree)
    (hcTree : cert.cTree = cTree)
    (htree : cTree = TriTree.node t0 t1 t2)
    (hparams : cert.checkParams = true)
    (hzip : TriTree.checkZipMin3 (cert.k - 2) t0 t1 t2 wTree = true)
    (hsub : checkSubW (3 ^ (cert.k - 1)) (3 ^ (cert.k - 2))
      (3 ^ (cert.k - 2)) (3 ^ (cert.k - 3))
      cert.W_4 cert.W_34 cert.W_32 cert.W_lhs cert.c_min cert.c_max
      cTree wTree (cert.k - 1) (cert.k - 2)
      (cert.k - 1) (3 ^ (cert.k - 2)) 0 cTree = true) :
    ∃ c : ℝ, 0 < c ∧
      ∀ X : ℕ, 1 ≤ X →
        c * (X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ (reachesOneCount X : ℝ) := by
  have hk : 2 ≤ cert.k := (cert_param_rpow_bounds cert hparams).1
  exact reachesOneCount_lower_bound_of_cert_forall cert hparams
    (checkIdx_forall_of_checkSubW cert hk t0 t1 t2 cTree wTree hcTree htree hzip hsub)

/-!
### End-to-End `TriTree` Warm-Up Certificates (`k = 2`: `γ = 43/100`, `k = 3`: `γ = 61/100`)
-/

/-- Compressed `k = 2` (`N = 3`) `TriTree` certificate proving `γ ≥ 43 / 100 = 0.43`. -/
def krasikovTriCert_k2 : KrasikovCert :=
  { k := 2
    p_lam := 27
    q_lam := 20
    p_a := 19
    q_a := 12
    g_num := 43
    g_den := 100
    W_lhs := 10000
    W_4 := 5486
    W_34 := 8824
    W_32 := 11913
    c_min := 100
    c_max := 183
    cTree := TriTree.node (TriTree.leaf 183) (TriTree.leaf 100) (TriTree.leaf 173) }

/-- Compressed `k = 3` (`N = 9`) `TriTree` certificate proving `γ ≥ 61 / 100 = 0.61`. -/
def krasikovTriCert_k3 : KrasikovCert :=
  { k := 3
    p_lam := 1527
    q_lam := 1000
    p_a := 84
    q_a := 53
    g_num := 61
    g_den := 100
    W_lhs := 100000
    W_4 := 42886
    W_34 := 83885
    W_32 := 128093
    c_min := 1000
    c_max := 3485
    cTree :=
      TriTree.node
        (TriTree.node (TriTree.leaf 2712) (TriTree.leaf 1128) (TriTree.leaf 1764))
        (TriTree.node (TriTree.leaf 2333) (TriTree.leaf 1163) (TriTree.leaf 3485))
        (TriTree.node (TriTree.leaf 2631) (TriTree.leaf 1000) (TriTree.leaf 2687)) }

/-- **Unconditional `TriTree` `k = 2` Lower Bound (`γ = 43 / 100 = 0.43`)** via pure kernel `rfl`. -/
theorem reachesOneCount_lower_bound_tri_k2 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((43 : ℝ) / 100) ≤ (reachesOneCount X : ℝ) := by
  simpa [krasikovTriCert_k2] using
    reachesOneCount_lower_bound_of_cert krasikovTriCert_k2 rfl rfl

/-- **Unconditional `TriTree` `k = 3` Lower Bound (`γ = 61 / 100 = 0.61`)** via pure kernel `rfl`. -/
theorem reachesOneCount_lower_bound_tri_k3 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((61 : ℝ) / 100) ≤ (reachesOneCount X : ℝ) := by
  simpa [krasikovTriCert_k3] using
    reachesOneCount_lower_bound_of_cert krasikovTriCert_k3 rfl rfl

end CompressedEngineA

/-!
## 7. Engine B: Direct `Nat.strongRecOn` Proof of Krasikov–Lagarias (2003) Theorem 2.1

This section proves the strictly stronger uniform local lower bound on `piStar a X`
simultaneously for EVERY convergent root `a ≥ 5` with `3 ∤ a` and `ReachesOne a`, replacing
Krasikov–Lagarias's back-substitution trees and König's lemma with a direct strong induction
on the natural-number infimum `phiK k i y ∈ ℕ`, driven by the exact same `KrasikovCert`.
-/

/-- The local Krasikov–Lagarias set of positive integers `1 ≤ n ≤ ⌊x⌋₊` whose compressed
Collatz orbit reaches `a` without ever exceeding `x` along the prefix to `a`. -/
noncomputable def piStarSet (a : ℕ) (x : ℝ) : Finset ℕ :=
  letI := Classical.decPred
    (fun n => ∃ j : ℕ, compIter j n = a ∧ ∀ i ≤ j, (compIter i n : ℝ) ≤ x)
  (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n => ∃ j : ℕ, compIter j n = a ∧ ∀ i ≤ j, (compIter i n : ℝ) ≤ x)

/-- The local Krasikov–Lagarias counting function `π_a^*(x) = |piStarSet a x|`. -/
noncomputable def piStar (a : ℕ) (x : ℝ) : ℕ :=
  (piStarSet a x).card

/-- Convergent roots `a ≥ 5` in residue class `3 * i + 2 (mod 3^k)`. -/
def convergentClass (k i : ℕ) : Set ℕ :=
  {a : ℕ | 5 ≤ a ∧ a % 3 ^ k = 3 * i + 2 ∧ ReachesOne a}

/-- Natural-number infimum `φ_k(i, y) = inf { π_a^*(2^y · a) : a ∈ convergentClass k i }`. -/
noncomputable def phiK (k i : ℕ) (y : ℝ) : ℕ :=
  sInf ((fun a : ℕ => piStar a ((2 : ℝ) ^ y * (a : ℝ))) '' convergentClass k i)

section EngineBThm21

open scoped Classical

theorem reachesOne_pow_two (m : ℕ) : ReachesOne (2 ^ m) := by
  induction m with
  | zero => exact reachesOne_one
  | succ m ih =>
    rw [pow_succ', reachesOne_two_mul_iff (2 ^ m)]
    exact ih

theorem compIter_pos_of_pos {j n : ℕ} (hn : 0 < n) : 0 < compIter j n := by
  induction j generalizing n with
  | zero => exact hn
  | succ j ih => rw [compIter_succ]; exact ih (compStep_pos hn)

theorem reachesOne_of_compIter {j n : ℕ} (hn : 0 < n) (h : ReachesOne (compIter j n)) : ReachesOne n := by
  rw [reachesOne_iff_compReachesOne (compIter_pos_of_pos hn)] at h
  rw [reachesOne_iff_compReachesOne hn]
  rcases h with ⟨r, hr⟩
  exact ⟨r + j, by rw [compIter_add, hr]⟩

theorem piStar_pos_of_le {a : ℕ} {x : ℝ} (ha : 1 ≤ a) (hax : (a : ℝ) ≤ x) :
    1 ≤ piStar a x := by
  have hmem : a ∈ piStarSet a x := by
    unfold piStarSet
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨ha, Nat.le_floor hax⟩, 0, rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0; simpa using hax
  exact Finset.card_pos.mpr ⟨a, hmem⟩

theorem piStar_le_reachesOneCount {a X : ℕ} (hreach : ReachesOne a) :
    piStar a (X : ℝ) ≤ reachesOneCount X := by
  unfold piStar reachesOneCount
  apply Finset.card_le_card
  intro n hn
  unfold piStarSet at hn
  rw [Finset.mem_filter, Finset.mem_Icc, Nat.floor_natCast] at hn
  rw [Finset.mem_filter, Finset.mem_Icc]
  rcases hn with ⟨⟨h1, hX⟩, j, hj, _⟩
  exact ⟨⟨h1, hX⟩, reachesOne_of_compIter (by omega) (hj.symm ▸ hreach)⟩

private theorem piStarSet_subset_of_compIter {a b s : ℕ} {x' x : ℝ}
    (hstep : compIter s b = a) (hxx : x' ≤ x)
    (hprefix : ∀ t ≤ s, (compIter t b : ℝ) ≤ x) :
    piStarSet b x' ⊆ piStarSet a x := by
  intro n hn
  unfold piStarSet at hn ⊢
  rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  rcases hn with ⟨⟨h1, hfl⟩, j, hj, hle⟩
  refine ⟨⟨h1, le_trans hfl (Nat.floor_mono hxx)⟩, s + j, by rw [compIter_add, hj, hstep], fun u hu => ?_⟩
  by_cases huj : u ≤ j
  · exact le_trans (hle u huj) hxx
  · have hsub : u - j + j = u := by omega
    rw [← hsub, compIter_add, hj]
    exact hprefix (u - j) (by omega)

/-!
### Lemma B1: Hensel Lift `ord_{3^k}(2) = 2 · 3^(k-1)` and Nonemptiness of `convergentClass k i`
-/

/-- Hensel lifting identity: `2 ^ (2 * 3 ^ (k - 1)) = 1 + t * 3 ^ k` with `3 ∤ t` for all `k ≥ 1`. -/
theorem two_pow_two_mul_three_pow_hensel {k : ℕ} (hk : 1 ≤ k) :
    ∃ t : ℕ, t % 3 ≠ 0 ∧ 2 ^ (2 * 3 ^ (k - 1)) = 1 + t * 3 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨1, by decide, by decide⟩
    | succ m' =>
      rcases ih (by omega) with ⟨t, ht3, hpow⟩
      have hexp : 2 * 3 ^ (m' + 1) = (2 * 3 ^ m') * 3 := by
        rw [Nat.pow_succ]; ring
      have hpow_m : 3 ^ (m' + 2) = 3 * 3 ^ (m' + 1) := by
        rw [Nat.pow_succ]; ring
      have hpow_2m : 3 ^ (2 * m' + 1) = 3 ^ m' * 3 ^ (m' + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hpow_3m : 3 ^ (3 * m' + 3) = 3 ^ (2 * m' + 1) * 3 ^ (m' + 2) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hpow_sq : (3 ^ (m' + 1)) ^ 2 = 3 ^ (2 * m' + 2) := by
        rw [← Nat.pow_mul]; congr 1; omega
      have hpow_cu : (3 ^ (m' + 1)) ^ 3 = 3 ^ (3 * m' + 3) := by
        rw [← Nat.pow_mul]; congr 1; omega
      let t' := t + t ^ 2 * 3 ^ (m' + 1) + t ^ 3 * 3 ^ (2 * m' + 1)
      refine ⟨t', ?_, ?_⟩
      · have h3_1 : 3 ∣ 3 ^ (m' + 1) := dvd_pow_self 3 (by omega)
        have h3_2 : 3 ∣ 3 ^ (2 * m' + 1) := dvd_pow_self 3 (by omega)
        rcases h3_1 with ⟨a1, ha1⟩
        rcases h3_2 with ⟨a2, ha2⟩
        have hmod : t' % 3 = t % 3 := by
          dsimp only [t']
          rw [ha1, ha2, show t + t ^ 2 * (3 * a1) + t ^ 3 * (3 * a2) =
            t + 3 * (t ^ 2 * a1 + t ^ 3 * a2) by ring, Nat.add_mul_mod_self_left]
        omega
      · have hcub : 2 ^ (2 * 3 ^ (m' + 1)) = (1 + t * 3 ^ (m' + 1)) ^ 3 := by
          rw [hexp, pow_mul]
          exact congrArg (fun x => x ^ 3) hpow
        have hexpand : (1 + t * 3 ^ (m' + 1)) ^ 3 =
            1 + t * (3 * 3 ^ (m' + 1)) +
            t ^ 2 * (3 * (3 ^ (m' + 1)) ^ 2) +
            t ^ 3 * (3 ^ (m' + 1)) ^ 3 := by ring
        have hterm2 : 3 * (3 ^ (m' + 1)) ^ 2 = 3 ^ (m' + 1) * 3 ^ (m' + 2) := by
          rw [hpow_sq, ← Nat.pow_add, show 3 * 3 ^ (2 * m' + 2) = 3 ^ (2 * m' + 3) by
            rw [Nat.pow_succ]; ring]
          congr 1; omega
        rw [Nat.add_sub_cancel, hcub, hexpand, ← hpow_m, hterm2, hpow_cu, hpow_3m]
        dsimp only [t']; ring

private theorem two_pow_odd_mod_three (m : ℕ) (hodd : m % 2 = 1) :
    2 ^ m % 3 = 2 := by
  have hm : m = 2 * (m / 2) + 1 := by omega
  rw [hm, pow_succ, pow_mul, Nat.mul_mod]
  have h4 : 4 ^ (m / 2) % 3 = 1 := by
    induction (m / 2) with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  rw [show (2 : ℕ) ^ 2 = 4 by decide, h4]

private theorem two_pow_mod_three_pow_inj {k : ℕ} (hk : 1 ≤ k) :
    ∀ a b : ℕ, a < 2 * 3 ^ (k - 1) → b < 2 * 3 ^ (k - 1) →
      2 ^ a % 3 ^ k = 2 ^ b % 3 ^ k → a = b := by
  have hmul_cancel : ∀ n x y : ℕ, (2 * x) % 3 ^ k = (2 * y) % 3 ^ k → x % 3 ^ k = y % 3 ^ k := by
    intro _ x y h
    have hx := Nat.mod_lt x (Nat.pow_pos (by decide : 0 < 3) (n := k))
    have hy := Nat.mod_lt y (Nat.pow_pos (by decide : 0 < 3) (n := k))
    have h1 : mul2Mod3Pow k (x % 3 ^ k) = mul2Mod3Pow k (y % 3 ^ k) := by
      unfold mul2Mod3Pow
      rw [Nat.mul_mod 2 (x % 3 ^ k), Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod 2 (y % 3 ^ k), Nat.mod_mod, ← Nat.mul_mod, h]
    have h2 := congrArg (inv2Mod3Pow k) h1
    rw [inv2_mul2Mod3Pow hx, inv2_mul2Mod3Pow hy] at h2
    exact h2
  have hpow2_cancel : ∀ a x y : ℕ, (2 ^ a * x) % 3 ^ k = (2 ^ a * y) % 3 ^ k → x % 3 ^ k = y % 3 ^ k := by
    intro a
    induction a with
    | zero => intro x y h; simpa using h
    | succ a ih =>
      intro x y h
      apply ih
      apply hmul_cancel 0
      simpa [pow_succ', mul_assoc] using h
  -- First show `2 ^ d % 3 ^ k ≠ 1` for `0 < d < 2 * 3 ^ (k - 1)`
  have hno_small : ∀ d : ℕ, 0 < d → d < 2 * 3 ^ (k - 1) → 2 ^ d % 3 ^ k ≠ 1 := by
    intro d hd_pos hd_lt hd1
    have hhex : ∃ n : ℕ, 0 < n ∧ 2 ^ n % 3 ^ k = 1 := ⟨d, hd_pos, hd1⟩
    let o := Nat.find hhex
    have ho_spec : 0 < o ∧ 2 ^ o % 3 ^ k = 1 := Nat.find_spec hhex
    have ho_le : o ≤ d := Nat.find_min' hhex ⟨hd_pos, hd1⟩
    -- Any `n` with `2 ^ n % 3 ^ k = 1` is divisible by `o`
    have ho_dvd : ∀ n : ℕ, 2 ^ n % 3 ^ k = 1 → o ∣ n := by
      intro n hn
      let q := n / o
      let r := n % o
      have hdm : o * q + r = n := Nat.div_add_mod n o
      have hr_lt : r < o := Nat.mod_lt n ho_spec.1
      have h2oq : 2 ^ (o * q) % 3 ^ k = 1 := by
        induction q with
        | zero =>
          simp only [mul_zero, pow_zero]
          exact Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk; omega)
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih, ho_spec.2, one_mul]
          exact Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk; omega)
      have h2r : 2 ^ r % 3 ^ k = 1 := by
        have h1 : (2 ^ (o * q) * 2 ^ r) % 3 ^ k = 1 := by
          rw [← pow_add, hdm]; exact hn
        rw [Nat.mul_mod, h2oq, one_mul, Nat.mod_mod] at h1
        exact h1
      have hr0 : r = 0 := by
        by_contra hr_ne
        exact Nat.find_min hhex hr_lt ⟨Nat.pos_of_ne_zero hr_ne, h2r⟩
      exact Nat.dvd_of_mod_eq_zero hr0
    -- By Hensel, `2 ^ (2 * 3 ^ (k - 1)) % 3 ^ k = 1`, so `o ∣ 2 * 3 ^ (k - 1)`
    rcases two_pow_two_mul_three_pow_hensel hk with ⟨t, _, ht_eq⟩
    have h2full : 2 ^ (2 * 3 ^ (k - 1)) % 3 ^ k = 1 := by
      rw [ht_eq, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk; omega)
    have ho_dvd_full : o ∣ 2 * 3 ^ (k - 1) := ho_dvd _ h2full
    rcases ho_dvd_full with ⟨c, hc⟩
    have hc_ge2 : 2 ≤ c := by
      by_contra hlt
      have hc1 : c = 0 ∨ c = 1 := by omega
      rcases hc1 with rfl | rfl
      · have hpos : 0 < 2 * 3 ^ (k - 1) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
        omega
      · omega
    -- Either `2 ∣ c` (so `o ∣ 3^(k-1)`) or `3 ∣ c` (so `k ≥ 2` and `o ∣ 2 * 3^(k-2)`)
    by_cases h2c : 2 ∣ c
    · rcases h2c with ⟨c', rfl⟩
      have ho_dvd_odd : o ∣ 3 ^ (k - 1) :=
        ⟨c', Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith)⟩
      rcases ho_dvd_odd with ⟨u, hu⟩
      have h2odd : 2 ^ (3 ^ (k - 1)) % 3 ^ k = 1 := by
        have h3ge : 3 ≤ 3 ^ k := by
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
        rw [hu]
        clear hu
        induction u with
        | zero => simp only [mul_zero, pow_zero]; exact Nat.mod_eq_of_lt (by omega)
        | succ u ih =>
          rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih, ho_spec.2, one_mul]
          exact Nat.mod_eq_of_lt (by omega)
      have hmod3 : 2 ^ (3 ^ (k - 1)) % 3 = 1 := by
        have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
        rw [← Nat.mod_mod_of_dvd _ h3dvd, h2odd]
      have hpow_odd : 3 ^ (k - 1) % 2 = 1 := by
        induction (k - 1) with
        | zero => decide
        | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
      have hmod3_2 : 2 ^ (3 ^ (k - 1)) % 3 = 2 := two_pow_odd_mod_three _ hpow_odd
      omega
    · have hcop : Nat.Coprime c 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; exact h2c
      have hc_dvd_pow : c ∣ 3 ^ (k - 1) :=
        hcop.dvd_of_dvd_mul_left ⟨o, by linarith⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        rw [hk1] at hc_dvd_pow
        have := Nat.le_of_dvd (by decide) hc_dvd_pow; omega
      have h3c : 3 ∣ c := by
        have hp := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
        rcases hp with ⟨p, hp_prime, hp_dvd⟩
        have hp3 : p = 3 :=
          (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_three).mp
            (hp_prime.dvd_of_dvd_pow (dvd_trans hp_dvd hc_dvd_pow))
        exact hp3 ▸ hp_dvd
      rcases h3c with ⟨c', rfl⟩
      have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk2
      have ho_dvd_prev : o ∣ 2 * 3 ^ (k - 2) :=
        ⟨c', Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by linarith)⟩
      rcases ho_dvd_prev with ⟨u, hu⟩
      have h2prev : 2 ^ (2 * 3 ^ (k - 2)) % 3 ^ k = 1 := by
        have h3ge : 3 ≤ 3 ^ k := by
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
        rw [hu]
        clear hu
        induction u with
        | zero => simp only [mul_zero, pow_zero]; exact Nat.mod_eq_of_lt (by omega)
        | succ u ih =>
          rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih, ho_spec.2, one_mul]
          exact Nat.mod_eq_of_lt (by omega)
      rcases two_pow_two_mul_three_pow_hensel (k := k - 1) (by omega) with ⟨t1, ht1_3, ht1_eq⟩
      have hsub2 : k - 1 - 1 = k - 2 := by omega
      rw [hsub2] at ht1_eq
      rw [ht1_eq] at h2prev
      have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
      have hdvd : 3 ^ k ∣ t1 * 3 ^ (k - 1) := by
        have h1 : (1 + t1 * 3 ^ (k - 1)) % 3 ^ k = 1 % 3 ^ k := by
          rw [h2prev, Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk; omega)]
        have h2 : (t1 * 3 ^ (k - 1)) % 3 ^ k = 0 := by
          have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
          have h3ge : 3 ≤ 3 ^ k := by
            calc 3 = 3 ^ 1 := by decide
              _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
          rw [Nat.add_mod] at h1
          have h1m : 1 % 3 ^ k = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1m] at h1
          have hlt := Nat.mod_lt (t1 * 3 ^ (k - 1)) hpos
          by_cases h0 : (t1 * 3 ^ (k - 1)) % 3 ^ k = 0
          · exact h0
          · have hsum_lt : 1 + (t1 * 3 ^ (k - 1)) % 3 ^ k < 3 ^ k ∨
                1 + (t1 * 3 ^ (k - 1)) % 3 ^ k = 3 ^ k := by omega
            rcases hsum_lt with hlt' | heq'
            · rw [Nat.mod_eq_of_lt hlt'] at h1; omega
            · rw [heq', Nat.mod_self] at h1; omega
        exact Nat.dvd_of_mod_eq_zero h2
      rcases hdvd with ⟨q, hq⟩
      have h3_dvd_t1 : 3 ∣ t1 := by
        refine ⟨q, ?_⟩
        have hpos1 : 0 < 3 ^ (k - 1) := Nat.pow_pos (by decide)
        have hmul_eq : t1 * 3 ^ (k - 1) = (3 * q) * 3 ^ (k - 1) := by
          rw [hq, ← hpow1]; ring
        exact Nat.eq_of_mul_eq_mul_right hpos1 hmul_eq
      omega
  -- Conclude injectivity
  intro a b ha hb hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have hrew : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [hrew] at hab
    have h1 : 1 % 3 ^ k = 2 ^ (b - a) % 3 ^ k :=
      hpow2_cancel a 1 (2 ^ (b - a)) (by simpa [mul_one] using hab)
    have h1m : 1 % 3 ^ k = 1 :=
      Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk; omega)
    exact hno_small (b - a) (by omega) (by omega) (by rw [← h1, h1m])
  · rfl
  · exfalso
    have hrew : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add, Nat.add_sub_cancel' hgt.le]
    rw [hrew] at hab
    have h1 : 2 ^ (a - b) % 3 ^ k = 1 % 3 ^ k :=
      hpow2_cancel b (2 ^ (a - b)) 1 (by simpa [mul_one] using hab)
    have h1m : 1 % 3 ^ k = 1 :=
      Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk; omega)
    exact hno_small (a - b) (by omega) (by omega) (by rw [h1, h1m])

/-- **Primitive Root Theorem for `2 (mod 3^k)`**:
every residue `m < 3^k` with `3 ∤ m` is congruent to `2^r (mod 3^k)` for some `r < 2 * 3^(k-1)`. -/
theorem two_primitive_root_three_pow {k m : ℕ} (hk : 1 ≤ k) (hm : m < 3 ^ k) (hm3 : m % 3 ≠ 0) :
    ∃ r < 2 * 3 ^ (k - 1), 2 ^ r % 3 ^ k = m := by
  let U : Finset ℕ := (Finset.range (3 ^ k)).filter (fun n => n % 3 ≠ 0)
  let I : Finset ℕ := (Finset.range (2 * 3 ^ (k - 1))).image (fun r => 2 ^ r % 3 ^ k)
  have hsub : I ⊆ U := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
    have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
    rw [Nat.mod_mod_of_dvd _ h3dvd]
    have h2r_ne0 : ∀ r' : ℕ, 2 ^ r' % 3 ≠ 0 := by
      intro r'
      induction r' with
      | zero => decide
      | succ r' ih =>
        rw [pow_succ, Nat.mul_mod]
        have hlt3 : 2 ^ r' % 3 < 3 := Nat.mod_lt _ (by decide)
        have hcases : 2 ^ r' % 3 = 1 ∨ 2 ^ r' % 3 = 2 := by omega
        rcases hcases with h | h <;> rw [h] <;> decide
    exact h2r_ne0 r
  have hcard_I : I.card = 2 * 3 ^ (k - 1) := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb hab
      exact two_pow_mod_three_pow_inj hk a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have hcard_U : U.card = 2 * 3 ^ (k - 1) := by
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
    let f : ℕ → ℕ := fun x => 3 * (x / 2) + (x % 2 + 1)
    have hU_eq : U = (Finset.range (2 * 3 ^ (k - 1))).image f := by
      ext x
      simp only [U, Finset.mem_filter, Finset.mem_range, Finset.mem_image, f]
      constructor
      · rintro ⟨hx_lt, hx3⟩
        refine ⟨2 * (x / 3) + (x % 3 - 1), by omega, by omega⟩
      · rintro ⟨y, hy_lt, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hU_eq, Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a _ b _ hab; dsimp only [f] at hab; omega
  have hIU : I = U := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hm_mem : m ∈ I := by
    rw [hIU, Finset.mem_filter, Finset.mem_range]
    exact ⟨hm, hm3⟩
  rcases Finset.mem_image.mp hm_mem with ⟨r, hr, hrm⟩
  exact ⟨r, Finset.mem_range.mp hr, hrm⟩

/-- **Nonemptiness of `convergentClass k i`**: every residue class `3 * i + 2 (mod 3^k)` (`k ≥ 2`)
contains a convergent power of `2` with `a ≥ 5`. -/
theorem convergentClass_nonempty {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) :
    (convergentClass k i).Nonempty := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk1
  have hlt : 3 * i + 2 < 3 ^ k := by omega
  rcases two_primitive_root_three_pow hk1 hlt (by omega) with ⟨r, _, hr⟩
  rcases two_pow_two_mul_three_pow_hensel hk1 with ⟨t, _, ht⟩
  refine ⟨2 ^ (r + 2 * 3 ^ (k - 1)), ?_, ?_, reachesOne_pow_two _⟩
  · have hexp_ge : 6 ≤ r + 2 * 3 ^ (k - 1) := by
      have h3 : 3 ≤ 3 ^ (k - 1) := by
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    calc 5 ≤ 2 ^ 6 := by decide
      _ ≤ 2 ^ (r + 2 * 3 ^ (k - 1)) := Nat.pow_le_pow_right (by decide) hexp_ge
  · have h3ge : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk1
    rw [pow_add, Nat.mul_mod, hr, ht, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega : 1 < 3 ^ k), mul_one, Nat.mod_eq_of_lt hlt]

/-!
### Lemma B2: Cycle-Freeness of Convergent Roots `a ≥ 3`
-/

private theorem compIter_one_mem (t : ℕ) : compIter t 1 = 1 ∨ compIter t 1 = 2 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [compIter_succ']
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)

/-- **Lemma B2 (Cycle-Freeness)**: no convergent integer `a ≥ 3` can return to itself in `j ≥ 1`
compressed Collatz steps. -/
theorem compIter_ne_self_of_reachesOne {a j : ℕ} (ha : 3 ≤ a) (hreach : ReachesOne a) (hj : 1 ≤ j) :
    compIter j a ≠ a := by
  intro hcyc
  rw [reachesOne_iff_compReachesOne (by omega)] at hreach
  rcases hreach with ⟨r, hr⟩
  have hmul : ∀ m : ℕ, compIter (m * j) a = a := by
    intro m
    induction m with
    | zero => simp only [zero_mul, compIter_zero]
    | succ m ih => rw [Nat.succ_mul, Nat.add_comm, compIter_add, ih, hcyc]
  have hrj := hmul r
  have hle : r ≤ r * j := Nat.le_mul_of_pos_right r hj
  have ha_eq : a = compIter (r * j - r) 1 := by
    rw [← hr, ← compIter_add, Nat.sub_add_cancel hle, hrj]
  rcases compIter_one_mem (r * j - r) with h1 | h2 <;> omega

/-!
### Basic Properties of `phiK` and Proposition B3 (Exact Local Difference Inequalities)
-/

theorem phiK_attained {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) (y : ℝ) :
    ∃ a ∈ convergentClass k i, piStar a ((2 : ℝ) ^ y * (a : ℝ)) = phiK k i y := by
  have hne : ((fun a : ℕ => piStar a ((2 : ℝ) ^ y * (a : ℝ))) '' convergentClass k i).Nonempty :=
    (convergentClass_nonempty hk hi).image _
  have hmem := Nat.sInf_mem hne
  rcases hmem with ⟨a, ha, haeq⟩
  exact ⟨a, ha, haeq⟩

theorem phiK_le_piStar {k i a : ℕ} (ha : a ∈ convergentClass k i) (y : ℝ) :
    phiK k i y ≤ piStar a ((2 : ℝ) ^ y * (a : ℝ)) :=
  Nat.sInf_le ⟨a, ha, rfl⟩

theorem phiK_pos {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ phiK k i y := by
  rcases phiK_attained hk hi y with ⟨a, ⟨ha5, _, _⟩, haeq⟩
  rw [← haeq]
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ y := Real.one_le_rpow (by norm_num) hy
  have hle : (a : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    calc (a : ℝ) = 1 * (a : ℝ) := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ y * (a : ℝ) := mul_le_mul_of_nonneg_right h2ge1 (Nat.cast_nonneg a)
  exact piStar_pos_of_le (by omega) hle

/-- **Proposition B3 (D2)**: `φ_k(next4 k i, y - 2) ≤ φ_k(i, y)` for all `i < 3^(k-1)` and `y ≥ 2`. -/
theorem phiK_diff_ineq_D2 {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) {y : ℝ} (hy : 2 ≤ y) :
    phiK k (next4 k i) (y - 2) ≤ phiK k i y := by
  rcases phiK_attained hk hi y with ⟨a, ⟨ha5, hamod, hareach⟩, haeq⟩
  rw [← haeq]
  let b0 : ℕ := 4 * a
  have hb0_mem : b0 ∈ convergentClass k (next4 k i) := by
    have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one (by omega)
    refine ⟨by omega, ?_, ?_⟩
    · dsimp only [b0]
      rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 2 < 3 ^ k), ← Nat.mul_mod,
        three_mul_next4_add_two (by omega)]
    · rw [show b0 = 2 * (2 * a) by ring,
        reachesOne_two_mul_iff (2 * a), reachesOne_two_mul_iff a]
      exact hareach
  have hcomp2 : compIter 2 b0 = a := by
    have h4e : (4 * a) % 2 = 0 := by omega
    have h2e : (2 * a) % 2 = 0 := by omega
    dsimp only [b0]
    rw [compIter_succ, compIter_succ, compIter_zero, compStep_even h4e,
      show 4 * a / 2 = 2 * a by omega, compStep_even h2e]
    omega
  have h2eq : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have hsub : piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply piStarSet_subset_of_compIter hcomp2 (le_of_eq h2eq)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero, b0]; push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega),
        show b0 / 2 = 2 * a by dsimp only [b0]; omega]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp2]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  exact le_trans (phiK_le_piStar hb0_mem (y - 2)) (Finset.card_le_card hsub)

/-- **Proposition B3 (D1)**: for `i ≡ 0 (mod 3)` and `y ≥ 2`,
`φ_k(next4 k i, y - 2) + min_{j < 3} φ_k(r1 k i + j · 3^(k-2), y + log₂ 3 - 2) ≤ φ_k(i, y)`. -/
theorem phiK_diff_ineq_D1 {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) (hi3 : i % 3 = 0)
    {y : ℝ} (hy : 2 ≤ y) :
    ∃ j < 3,
      phiK k (next4 k i) (y - 2) +
        phiK k (r1 k i + j * 3 ^ (k - 2)) (y + Real.log 3 / Real.log 2 - 2) ≤
        phiK k i y := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  rcases phiK_attained hk hi y with ⟨a, ⟨ha5, hamod, hareach⟩, haeq⟩
  rw [← haeq]
  -- `a ≡ 2 (mod 9)`, so `a ≥ 11` and `b1 = (4 * a - 2) / 3` is exact and even
  have ha9 : a % 9 = 2 := by
    have h9dvd : 9 ∣ 3 ^ k := ⟨3 ^ (k - 2), by omega⟩
    rw [← Nat.mod_mod_of_dvd a h9dvd, hamod]; omega
  have ha11 : 11 ≤ a := by omega
  let b0 : ℕ := 4 * a
  let b1 : ℕ := (4 * a - 2) / 3
  have hb1_eq : 3 * b1 = 4 * a - 2 := by dsimp only [b1]; omega
  have hb1_ge5 : 5 ≤ b1 := by omega
  have hb1_even : b1 % 2 = 0 := by omega
  have hb1_half_odd : (b1 / 2) % 2 = 1 := by omega
  have hcomp_b0 : compIter 2 b0 = a := by
    have h4e : (4 * a) % 2 = 0 := by omega
    have h2e : (2 * a) % 2 = 0 := by omega
    dsimp only [b0]
    rw [compIter_succ, compIter_succ, compIter_zero, compStep_even h4e,
      show 4 * a / 2 = 2 * a by omega, compStep_even h2e]
    omega
  have hcomp_b1 : compIter 2 b1 = a := by
    rw [compIter_succ, compIter_succ, compIter_zero,
      compStep_even hb1_even, compStep_odd hb1_half_odd]
    omega
  have hb0_mem : b0 ∈ convergentClass k (next4 k i) := by
    refine ⟨by omega, ?_, reachesOne_of_compIter (by dsimp only [b0]; omega) (hcomp_b0.symm ▸ hareach)⟩
    dsimp only [b0]
    rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 2 < 3 ^ k), ← Nat.mul_mod,
      three_mul_next4_add_two hk1]
  -- Identify `b1 % 3^k = 3 * (r1 k i + j * 3^(k-2)) + 2` for `j = (b1 % 3^k) / 3^(k-1) < 3`
  have hb1_mod_prev : b1 % 3 ^ (k - 1) = 3 * r1 k i + 2 := by
    let qa := a / 3 ^ k
    have ha_div : a = 3 ^ k * qa + (3 * i + 2) := by
      simpa [qa, hamod] using (Nat.div_add_mod a (3 ^ k)).symm
    let qi := i / 3
    have hi_eq : i = 3 * qi := by omega
    have hb1_form : b1 = 3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi) + 2) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      have h4a : 4 * a = 3 * (3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi) + 2)) + 2 := by
        calc 4 * a = 4 * (3 ^ k * qa + (3 * (3 * qi) + 2)) := by rw [ha_div, hi_eq]
          _ = 4 * ((3 * 3 ^ (k - 1)) * qa + (3 * (3 * qi) + 2)) := by rw [hpow1]
          _ = 3 * (3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi) + 2)) + 2 := by ring
      omega
    let q4 := (4 * qi) / 3 ^ (k - 2)
    have h4div : 4 * qi = 3 ^ (k - 2) * q4 + r1 k i := by
      simpa [r1, qi, q4] using (Nat.div_add_mod (4 * qi) (3 ^ (k - 2))).symm
    have hb1_full : b1 = 3 ^ (k - 1) * (4 * qa + q4) + (3 * r1 k i + 2) := by
      calc b1 = 3 ^ (k - 1) * (4 * qa) + (3 * (3 ^ (k - 2) * q4 + r1 k i) + 2) := by
                rw [hb1_form, h4div]
        _ = 3 ^ (k - 1) * (4 * qa) + (3 * 3 ^ (k - 2)) * q4 + (3 * r1 k i + 2) := by ring
        _ = 3 ^ (k - 1) * (4 * qa) + 3 ^ (k - 1) * q4 + (3 * r1 k i + 2) := by rw [hpow2]
        _ = 3 ^ (k - 1) * (4 * qa + q4) + (3 * r1 k i + 2) := by ring
    have hlt_r : 3 * r1 k i + 2 < 3 ^ (k - 1) := by have := r1_lt k i; omega
    rw [hb1_full, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
  let j := (b1 % 3 ^ k) / 3 ^ (k - 1)
  have hj_lt : j < 3 := by
    have hlt := Nat.mod_lt b1 (Nat.pow_pos (by decide : 0 < 3) (n := k))
    exact Nat.div_lt_of_lt_mul (by omega)
  have hb1_mod_k : b1 % 3 ^ k = 3 * (r1 k i + j * 3 ^ (k - 2)) + 2 := by
    have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by omega⟩
    have hdm := (Nat.div_add_mod (b1 % 3 ^ k) (3 ^ (k - 1))).symm
    rw [Nat.mod_mod_of_dvd b1 hdvd, hb1_mod_prev] at hdm
    calc b1 % 3 ^ k = 3 ^ (k - 1) * j + (3 * r1 k i + 2) := hdm
      _ = (3 * 3 ^ (k - 2)) * j + (3 * r1 k i + 2) := by rw [hpow2]
      _ = 3 * (r1 k i + j * 3 ^ (k - 2)) + 2 := by ring
  have hb1_mem : b1 ∈ convergentClass k (r1 k i + j * 3 ^ (k - 2)) :=
    ⟨hb1_ge5, hb1_mod_k, reachesOne_of_compIter (by omega) (hcomp_b1.symm ▸ hareach)⟩
  -- Size inequalities
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have h2eq0 : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h2α : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt hlog2), Real.exp_log (by norm_num)]
  have h2le1 : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    have hpow_rew : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) = (2 : ℝ) ^ y * (3 / 4) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2α]
      norm_num; ring
    have hb1R : (3 : ℝ) * (b1 : ℝ) = 4 * (a : ℝ) - 2 := by
      have : 3 * b1 + 2 = 4 * a := by omega
      have hR : ((3 * b1 + 2 : ℕ) : ℝ) = ((4 * a : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    rw [hpow_rew]
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ y := by positivity
    nlinarith
  have hsub0 : piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply piStarSet_subset_of_compIter hcomp_b0 (le_of_eq h2eq0)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero, b0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega),
        show b0 / 2 = 2 * a by dsimp only [b0]; omega]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b0]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hsub1 : piStarSet b1 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ)) ⊆
      piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply piStarSet_subset_of_compIter hcomp_b1 h2le1
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero]
      have : (b1 : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b1 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even hb1_even]
      have : ((b1 / 2 : ℕ) : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b1 / 2 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b1]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  -- Disjointness via Lemma B2 (cycle-freeness of `a ≥ 5 ≥ 3`)
  have hdisj : Disjoint (piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)))
      (piStarSet b1 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ))) := by
    rw [Finset.disjoint_left]
    intro n hn0 hn1
    unfold piStarSet at hn0 hn1
    rcases (Finset.mem_filter.mp hn0).2 with ⟨j0, hj0, _⟩
    rcases (Finset.mem_filter.mp hn1).2 with ⟨j1, hj1, _⟩
    rcases lt_trichotomy j0 j1 with hlt | rfl | hgt
    · have hd : j1 - j0 = 1 ∨ 2 ≤ j1 - j0 := by omega
      have hstep : compIter (j1 - j0) b0 = b1 := by
        rw [← hj0, ← compIter_add, Nat.sub_add_cancel hlt.le, hj1]
      rcases hd with hd1 | hd2
      · rw [hd1, compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega)] at hstep
        dsimp only [b0] at hstep; omega
      · have hsplit : j1 - j0 = (j1 - j0 - 2) + 2 := by omega
        rw [hsplit, compIter_add, hcomp_b0] at hstep
        have hcyc : compIter (j1 - j0) a = a := by
          rw [show j1 - j0 = 2 + (j1 - j0 - 2) by omega, compIter_add, hstep, hcomp_b1]
        exact compIter_ne_self_of_reachesOne (by omega) hareach (by omega) hcyc
    · rw [hj0] at hj1; dsimp only [b0] at hj1; omega
    · have hd : j0 - j1 = 1 ∨ 2 ≤ j0 - j1 := by omega
      have hstep : compIter (j0 - j1) b1 = b0 := by
        rw [← hj1, ← compIter_add, Nat.sub_add_cancel hgt.le, hj0]
      rcases hd with hd1 | hd2
      · rw [hd1, compIter_succ, compIter_zero, compStep_even hb1_even] at hstep
        dsimp only [b0] at hstep; omega
      · have hsplit : j0 - j1 = (j0 - j1 - 2) + 2 := by omega
        rw [hsplit, compIter_add, hcomp_b1] at hstep
        have hcyc : compIter (j0 - j1) a = a := by
          rw [show j0 - j1 = 2 + (j0 - j1 - 2) by omega, compIter_add, hstep, hcomp_b0]
        exact compIter_ne_self_of_reachesOne (by omega) hareach (by omega) hcyc
  refine ⟨j, hj_lt, ?_⟩
  have hcard_sum :
      piStar b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) +
        piStar b1 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ)) ≤
      piStar a ((2 : ℝ) ^ y * (a : ℝ)) := by
    unfold piStar
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsub0 hsub1)
  have h1 := phiK_le_piStar hb0_mem (y - 2)
  have h2 := phiK_le_piStar hb1_mem (y + Real.log 3 / Real.log 2 - 2)
  omega

/-- **Proposition B3 (D3)**: for `i ≡ 2 (mod 3)` and `y ≥ 2`,
`φ_k(next4 k i, y - 2) + min_{j < 3} φ_k(r3 k i + j · 3^(k-2), y + log₂ 3 - 1) ≤ φ_k(i, y)`. -/
theorem phiK_diff_ineq_D3 {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) (hi3 : i % 3 = 2)
    {y : ℝ} (hy : 2 ≤ y) :
    ∃ j < 3,
      phiK k (next4 k i) (y - 2) +
        phiK k (r3 k i + j * 3 ^ (k - 2)) (y + Real.log 3 / Real.log 2 - 1) ≤
        phiK k i y := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  rcases phiK_attained hk hi y with ⟨a, ⟨ha5, hamod, hareach⟩, haeq⟩
  rw [← haeq]
  have ha9 : a % 9 = 8 := by
    have h9dvd : 9 ∣ 3 ^ k := ⟨3 ^ (k - 2), by omega⟩
    rw [← Nat.mod_mod_of_dvd a h9dvd, hamod]; omega
  have ha8 : 8 ≤ a := by omega
  let b0 : ℕ := 4 * a
  let b3 : ℕ := (2 * a - 1) / 3
  have hb3_eq : 3 * b3 = 2 * a - 1 := by dsimp only [b3]; omega
  have hb3_ge5 : 5 ≤ b3 := by omega
  have hb3_odd : b3 % 2 = 1 := by omega
  have hcomp_b0 : compIter 2 b0 = a := by
    have h4e : (4 * a) % 2 = 0 := by omega
    have h2e : (2 * a) % 2 = 0 := by omega
    dsimp only [b0]
    rw [compIter_succ, compIter_succ, compIter_zero, compStep_even h4e,
      show 4 * a / 2 = 2 * a by omega, compStep_even h2e]
    omega
  have hcomp_b3 : compIter 1 b3 = a := by
    rw [compIter_succ, compIter_zero, compStep_odd hb3_odd]; omega
  have hb0_mem : b0 ∈ convergentClass k (next4 k i) := by
    refine ⟨by omega, ?_, reachesOne_of_compIter (by dsimp only [b0]; omega) (hcomp_b0.symm ▸ hareach)⟩
    dsimp only [b0]
    rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 2 < 3 ^ k), ← Nat.mul_mod,
      three_mul_next4_add_two hk1]
  have hb3_mod_prev : b3 % 3 ^ (k - 1) = 3 * r3 k i + 2 := by
    let qa := a / 3 ^ k
    have ha_div : a = 3 ^ k * qa + (3 * i + 2) := by
      simpa [qa, hamod] using (Nat.div_add_mod a (3 ^ k)).symm
    let qi := i / 3
    have hi_eq : i = 3 * qi + 2 := by omega
    have hb3_form : b3 = 3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi + 1) + 2) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      have h2a : 2 * a = 3 * (3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi + 1) + 2)) + 1 := by
        calc 2 * a = 2 * (3 ^ k * qa + (3 * (3 * qi + 2) + 2)) := by rw [ha_div, hi_eq]
          _ = 2 * ((3 * 3 ^ (k - 1)) * qa + (3 * (3 * qi + 2) + 2)) := by rw [hpow1]
          _ = 3 * (3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi + 1) + 2)) + 1 := by ring
      omega
    let q2 := (2 * qi + 1) / 3 ^ (k - 2)
    have h2div : 2 * qi + 1 = 3 ^ (k - 2) * q2 + r3 k i := by
      simpa [r3, qi, q2] using (Nat.div_add_mod (2 * qi + 1) (3 ^ (k - 2))).symm
    have hb3_full : b3 = 3 ^ (k - 1) * (2 * qa + q2) + (3 * r3 k i + 2) := by
      calc b3 = 3 ^ (k - 1) * (2 * qa) + (3 * (3 ^ (k - 2) * q2 + r3 k i) + 2) := by
                rw [hb3_form, h2div]
        _ = 3 ^ (k - 1) * (2 * qa) + (3 * 3 ^ (k - 2)) * q2 + (3 * r3 k i + 2) := by ring
        _ = 3 ^ (k - 1) * (2 * qa) + 3 ^ (k - 1) * q2 + (3 * r3 k i + 2) := by rw [hpow2]
        _ = 3 ^ (k - 1) * (2 * qa + q2) + (3 * r3 k i + 2) := by ring
    have hlt_r : 3 * r3 k i + 2 < 3 ^ (k - 1) := by have := r3_lt k i; omega
    rw [hb3_full, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
  let j := (b3 % 3 ^ k) / 3 ^ (k - 1)
  have hj_lt : j < 3 := by
    have hlt := Nat.mod_lt b3 (Nat.pow_pos (by decide : 0 < 3) (n := k))
    exact Nat.div_lt_of_lt_mul (by omega)
  have hb3_mod_k : b3 % 3 ^ k = 3 * (r3 k i + j * 3 ^ (k - 2)) + 2 := by
    have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by omega⟩
    have hdm := (Nat.div_add_mod (b3 % 3 ^ k) (3 ^ (k - 1))).symm
    rw [Nat.mod_mod_of_dvd b3 hdvd, hb3_mod_prev] at hdm
    calc b3 % 3 ^ k = 3 ^ (k - 1) * j + (3 * r3 k i + 2) := hdm
      _ = (3 * 3 ^ (k - 2)) * j + (3 * r3 k i + 2) := by rw [hpow2]
      _ = 3 * (r3 k i + j * 3 ^ (k - 2)) + 2 := by ring
  have hb3_mem : b3 ∈ convergentClass k (r3 k i + j * 3 ^ (k - 2)) :=
    ⟨hb3_ge5, hb3_mod_k, reachesOne_of_compIter (by omega) (hcomp_b3.symm ▸ hareach)⟩
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have h2eq0 : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h2α : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt hlog2), Real.exp_log (by norm_num)]
  have h2le3 : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    have hpow_rew : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) = (2 : ℝ) ^ y * (3 / 2) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2α]
      norm_num; ring
    have hb3R : (3 : ℝ) * (b3 : ℝ) = 2 * (a : ℝ) - 1 := by
      have : 3 * b3 + 1 = 2 * a := by omega
      have hR : ((3 * b3 + 1 : ℕ) : ℝ) = ((2 * a : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    rw [hpow_rew]
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ y := by positivity
    nlinarith
  have hsub0 : piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply piStarSet_subset_of_compIter hcomp_b0 (le_of_eq h2eq0)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero, b0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega),
        show b0 / 2 = 2 * a by dsimp only [b0]; omega]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b0]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hsub3 : piStarSet b3 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ)) ⊆
      piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply piStarSet_subset_of_compIter hcomp_b3 h2le3
    intro t ht
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with rfl | rfl
    · dsimp only [compIter_zero]
      have : (b3 : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b3 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b3]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hdisj : Disjoint (piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)))
      (piStarSet b3 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ))) := by
    rw [Finset.disjoint_left]
    intro n hn0 hn3
    unfold piStarSet at hn0 hn3
    rcases (Finset.mem_filter.mp hn0).2 with ⟨j0, hj0, _⟩
    rcases (Finset.mem_filter.mp hn3).2 with ⟨j3, hj3, _⟩
    rcases lt_trichotomy j0 j3 with hlt | rfl | hgt
    · have hd : j3 - j0 = 1 ∨ 2 ≤ j3 - j0 := by omega
      have hstep : compIter (j3 - j0) b0 = b3 := by
        rw [← hj0, ← compIter_add, Nat.sub_add_cancel hlt.le, hj3]
      rcases hd with hd1 | hd2
      · rw [hd1, compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega)] at hstep
        dsimp only [b0] at hstep; omega
      · have hsplit : j3 - j0 = (j3 - j0 - 2) + 2 := by omega
        rw [hsplit, compIter_add, hcomp_b0] at hstep
        have hcyc : compIter (j3 - j0 - 1) a = a := by
          rw [show j3 - j0 - 1 = 1 + (j3 - j0 - 2) by omega, compIter_add, hstep, hcomp_b3]
        exact compIter_ne_self_of_reachesOne (by omega) hareach (by omega) hcyc
    · rw [hj0] at hj3; dsimp only [b0] at hj3; omega
    · have hstep : compIter (j0 - j3) b3 = b0 := by
        rw [← hj3, ← compIter_add, Nat.sub_add_cancel hgt.le, hj0]
      have hsplit : j0 - j3 = (j0 - j3 - 1) + 1 := by omega
      rw [hsplit, compIter_add, hcomp_b3] at hstep
      have hcyc : compIter (j0 - j3 + 1) a = a := by
        rw [show j0 - j3 + 1 = 2 + (j0 - j3 - 1) by omega, compIter_add, hstep, hcomp_b0]
      exact compIter_ne_self_of_reachesOne (by omega) hareach (by omega) hcyc
  refine ⟨j, hj_lt, ?_⟩
  have hcard_sum :
      piStar b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) +
        piStar b3 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ)) ≤
      piStar a ((2 : ℝ) ^ y * (a : ℝ)) := by
    unfold piStar
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsub0 hsub3)
  have h1 := phiK_le_piStar hb0_mem (y - 2)
  have h2 := phiK_le_piStar hb3_mem (y + Real.log 3 / Real.log 2 - 1)
  omega

/-!
### Theorem B4: Direct `Nat.strongRecOn` Proof of Krasikov–Lagarias (2003) Theorem 2.1
-/

/-- **Krasikov–Lagarias (2003) Theorem 2.1 (Direct `Nat.strongRecOn` Proof, Engine B)**:
given any non-strict sub-solution `c ≤ T_λ(c)` on `Fin (3^(k-1))` with `1 ≤ λ ≤ 2` and
`0 < c_i ≤ C_max`, proves unconditionally for EVERY `i < 3^(k-1)` and EVERY `y ≥ 0`:
`(1 / (4 * C_max)) * c(i) * λ^y ≤ phiK k i y`. -/
theorem krasikov_lagarias_thm21 {k : ℕ} (hk : 2 ≤ k)
    {lam C_max : ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2) (hC_pos : 0 < C_max)
    (c : Fin (3 ^ (k - 1)) → ℝ) (hc_le : ∀ i, c i ≤ C_max)
    (hineq : ∀ i : Fin (3 ^ (k - 1)),
      c i ≤
        lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
        (if i.val % 3 = 0 then
          lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩
        else 0)) :
    ∀ (i : Fin (3 ^ (k - 1))) (y : ℝ), 0 ≤ y →
      (1 / (4 * C_max)) * c i * lam ^ y ≤ (phiK k i.val y : ℝ) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  let Δ : ℝ := 1 / (4 * C_max)
  have hΔ_pos : 0 < Δ := by positivity
  -- Observation (★): any counterexample `(i', y')` with `y' ≥ 0` must satisfy `2 < y'`.
  have hobs : ∀ (i' : Fin (3 ^ (k - 1))) (y' : ℝ), 0 ≤ y' →
      (phiK k i'.val y' : ℝ) < Δ * c i' * lam ^ y' → 2 < y' := by
    intro i' y' hy' hlt
    by_contra hle2
    push Not at hle2
    have hlam_y : lam ^ y' ≤ 4 := by
      calc lam ^ y' ≤ lam ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlam1 hle2
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow hlam_pos.le hlam2 (by norm_num)
        _ = 4 := by norm_num
    have hbound : Δ * c i' * lam ^ y' ≤ 1 := by
      have h1 : Δ * c i' ≤ 1 / 4 := by
        dsimp only [Δ]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [hc_le i']
      have hlam_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le y'
      calc Δ * c i' * lam ^ y' ≤ (1 / 4) * lam ^ y' := mul_le_mul_of_nonneg_right h1 hlam_nn
        _ ≤ (1 / 4) * 4 := by linarith
        _ = 1 := by norm_num
    have hphi1 : (1 : ℝ) ≤ (phiK k i'.val y' : ℝ) := by
      exact_mod_cast phiK_pos hk i'.isLt hy'
    linarith
  have hα_gt1 : (1 : ℝ) < Real.log 3 / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [one_lt_div hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  -- Strong induction on `N = phiK k i y`
  suffices hstrong : ∀ N : ℕ, ∀ (i : Fin (3 ^ (k - 1))) (y : ℝ), 0 ≤ y →
      phiK k i.val y = N → Δ * c i * lam ^ y ≤ (phiK k i.val y : ℝ) by
    intro i y hy
    exact hstrong (phiK k i.val y) i y hy rfl
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    -- Helper (★★): no counterexample `(i', y')` with `phiK k i' y' ≤ N` can have `i' % 3 ∈ {0, 2}`.
    have hno_branch : ∀ (i' : Fin (3 ^ (k - 1))) (y' : ℝ), 0 ≤ y' →
        phiK k i'.val y' ≤ N → (i'.val % 3 = 0 ∨ i'.val % 3 = 2) →
        ¬ ((phiK k i'.val y' : ℝ) < Δ * c i' * lam ^ y') := by
      intro i' y' hy' hleN hmod hlt
      have hy2 : 2 < y' := hobs i' y' hy' hlt
      rcases hmod with hm0 | hm2
      · rcases phiK_diff_ineq_D1 hk i'.isLt hm0 hy2.le with ⟨j, hj, hD1⟩
        have hj2 : j * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)
        let i0 : Fin (3 ^ (k - 1)) := ⟨next4 k i'.val, next4_lt k i'.val⟩
        let i1 : Fin (3 ^ (k - 1)) := ⟨r1 k i'.val + j * 3 ^ (k - 2), by have := r1_lt k i'.val; omega⟩
        have hpos0 : 1 ≤ phiK k i0.val (y' - 2) := phiK_pos hk i0.isLt (by linarith)
        have hpos1 : 1 ≤ phiK k i1.val (y' + Real.log 3 / Real.log 2 - 2) :=
          phiK_pos hk i1.isLt (by linarith)
        have hD1' : phiK k i0.val (y' - 2) + phiK k i1.val (y' + Real.log 3 / Real.log 2 - 2) ≤
            phiK k i'.val y' := hD1
        have hih0 := ih (phiK k i0.val (y' - 2)) (by omega) i0 (y' - 2) (by linarith) rfl
        have hih1 := ih (phiK k i1.val (y' + Real.log 3 / Real.log 2 - 2)) (by omega)
          i1 (y' + Real.log 3 / Real.log 2 - 2) (by linarith) rfl
        have hlift_le : liftMin3 hk c ⟨r1 k i'.val, r1_lt k i'.val⟩ ≤ c i1 :=
          liftMin3_le hk c ⟨r1 k i'.val, r1_lt k i'.val⟩ ⟨j, hj⟩
        have hD1R : (phiK k i0.val (y' - 2) : ℝ) +
            (phiK k i1.val (y' + Real.log 3 / Real.log 2 - 2) : ℝ) ≤ (phiK k i'.val y' : ℝ) := by
          exact_mod_cast hD1
        have hpow_m2 : lam ^ (y' - 2) = lam ^ (-2 : ℝ) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hpow_a2 : lam ^ (y' + Real.log 3 / Real.log 2 - 2) =
            lam ^ (Real.log 3 / Real.log 2 - 2) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hi_ineq := hineq i'
        simp only [hm0, ↓reduceIte, show ¬ (0 = 2) by decide, add_zero] at hi_ineq
        have hcomb : Δ * c i' * lam ^ y' ≤
            Δ * c i0 * lam ^ (y' - 2) + Δ * c i1 * lam ^ (y' + Real.log 3 / Real.log 2 - 2) := by
          rw [hpow_m2, hpow_a2]
          have hlam_a2_nn : 0 ≤ lam ^ (Real.log 3 / Real.log 2 - 2) := Real.rpow_nonneg hlam_pos.le _
          have hlam_y_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le _
          have hstep1 : Δ * c i' ≤
              Δ * (lam ^ (-2 : ℝ) * c i0 + lam ^ (Real.log 3 / Real.log 2 - 2) * c i1) := by
            apply mul_le_mul_of_nonneg_left _ hΔ_pos.le
            have hstep_lift := mul_le_mul_of_nonneg_left hlift_le hlam_a2_nn
            linarith
          have hstep2 := mul_le_mul_of_nonneg_right hstep1 hlam_y_nn
          linarith
        linarith
      · rcases phiK_diff_ineq_D3 hk i'.isLt hm2 hy2.le with ⟨j, hj, hD3⟩
        have hj2 : j * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)
        let i0 : Fin (3 ^ (k - 1)) := ⟨next4 k i'.val, next4_lt k i'.val⟩
        let i3 : Fin (3 ^ (k - 1)) := ⟨r3 k i'.val + j * 3 ^ (k - 2), by have := r3_lt k i'.val; omega⟩
        have hpos0 : 1 ≤ phiK k i0.val (y' - 2) := phiK_pos hk i0.isLt (by linarith)
        have hpos3 : 1 ≤ phiK k i3.val (y' + Real.log 3 / Real.log 2 - 1) :=
          phiK_pos hk i3.isLt (by linarith)
        have hD3' : phiK k i0.val (y' - 2) + phiK k i3.val (y' + Real.log 3 / Real.log 2 - 1) ≤
            phiK k i'.val y' := hD3
        have hih0 := ih (phiK k i0.val (y' - 2)) (by omega) i0 (y' - 2) (by linarith) rfl
        have hih3 := ih (phiK k i3.val (y' + Real.log 3 / Real.log 2 - 1)) (by omega)
          i3 (y' + Real.log 3 / Real.log 2 - 1) (by linarith) rfl
        have hlift_le : liftMin3 hk c ⟨r3 k i'.val, r3_lt k i'.val⟩ ≤ c i3 :=
          liftMin3_le hk c ⟨r3 k i'.val, r3_lt k i'.val⟩ ⟨j, hj⟩
        have hD3R : (phiK k i0.val (y' - 2) : ℝ) +
            (phiK k i3.val (y' + Real.log 3 / Real.log 2 - 1) : ℝ) ≤ (phiK k i'.val y' : ℝ) := by
          exact_mod_cast hD3
        have hpow_m2 : lam ^ (y' - 2) = lam ^ (-2 : ℝ) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hpow_a1 : lam ^ (y' + Real.log 3 / Real.log 2 - 1) =
            lam ^ (Real.log 3 / Real.log 2 - 1) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hi_ineq := hineq i'
        simp only [hm2, ↓reduceIte, show ¬ (2 = 0) by decide, add_zero] at hi_ineq
        have hcomb : Δ * c i' * lam ^ y' ≤
            Δ * c i0 * lam ^ (y' - 2) + Δ * c i3 * lam ^ (y' + Real.log 3 / Real.log 2 - 1) := by
          rw [hpow_m2, hpow_a1]
          have hlam_a1_nn : 0 ≤ lam ^ (Real.log 3 / Real.log 2 - 1) := Real.rpow_nonneg hlam_pos.le _
          have hlam_y_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le _
          have hstep1 : Δ * c i' ≤
              Δ * (lam ^ (-2 : ℝ) * c i0 + lam ^ (Real.log 3 / Real.log 2 - 1) * c i3) := by
            apply mul_le_mul_of_nonneg_left _ hΔ_pos.le
            have hstep_lift := mul_le_mul_of_nonneg_left hlift_le hlam_a1_nn
            linarith
          have hstep2 := mul_le_mul_of_nonneg_right hstep1 hlam_y_nn
          linarith
        linarith
    -- Close all three cases for `(i, y)`
    intro i y hy hN
    by_contra hlt
    push Not at hlt
    have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · exact hno_branch i y hy (le_of_eq hN) (Or.inl hm0) hlt
    · have hy2 : 2 < y := hobs i y hy hlt
      let i1 : Fin (3 ^ (k - 1)) := ⟨next4 k i.val, next4_lt k i.val⟩
      have hD2 : phiK k i1.val (y - 2) ≤ phiK k i.val y := phiK_diff_ineq_D2 hk i.isLt hy2.le
      have hD2R : (phiK k i1.val (y - 2) : ℝ) ≤ (phiK k i.val y : ℝ) := by exact_mod_cast hD2
      have hi_ineq := hineq i
      simp only [hm1, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, ↓reduceIte, add_zero] at hi_ineq
      have hpow_m2 : lam ^ (y - 2) = lam ^ (-2 : ℝ) * lam ^ y := by
        rw [← Real.rpow_add hlam_pos]; congr 1; ring
      have hlam_y_nn : 0 ≤ lam ^ y := Real.rpow_nonneg hlam_pos.le y
      have hstep : Δ * c i * lam ^ y ≤ Δ * c i1 * lam ^ (y - 2) := by
        rw [hpow_m2]
        have h1 := mul_le_mul_of_nonneg_left hi_ineq hΔ_pos.le
        have h2 := mul_le_mul_of_nonneg_right h1 hlam_y_nn
        linarith
      have hi1_mod : i1.val % 3 = 0 := next4_mod_three_of_mod_three_eq_one hk hm1
      exact hno_branch i1 (y - 2) (by linarith) (by omega) (Or.inl hi1_mod) (lt_of_le_of_lt hD2R (lt_of_lt_of_le hlt hstep))
    · exact hno_branch i y hy (le_of_eq hN) (Or.inr hm2) hlt

/-- **Krasikov–Lagarias (2003) Theorem 2.1 Certificate Soundness (Engine B, forall form)**:
from the EXACT SAME `KrasikovCert` as Engine A, proves the uniform local lower bound
`(1 / (4 * c_max)) * c(i) * (X / a) ^ (g_num / g_den) ≤ piStar a X` simultaneously for EVERY
`i < 3^(k-1)`, EVERY convergent root `a ≥ 5` with `a % 3^k = 3 * i + 2`, and EVERY `X ≥ a`! -/
theorem piStar_lower_bound_of_cert_forall (cert : KrasikovCert)
    (hparams : cert.checkParams = true)
    (hidx : ∀ i < 3 ^ (cert.k - 1), checkIdx cert i = true) :
    ∀ (i : ℕ) (_ : i < 3 ^ (cert.k - 1)) (a : ℕ),
      5 ≤ a → a % 3 ^ cert.k = 3 * i + 2 → ReachesOne a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (1 : ℝ) / (4 * (cert.c_max : ℝ)) *
          (TriTree.get (cert.k - 1) cert.cTree i : ℝ) *
          (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤
          (piStar a X : ℝ) := by
  rcases cert_param_rpow_bounds cert hparams with
    ⟨hk, hq_lam, hlam_gt, hlam_le2, hq_a, hqp_a, hp2q_a, h23, hg_den, hW_lhs,
      hc_min, hc_minmax, hγ_bound, hW4_bound, hW34_bound, hW32_bound⟩
  rcases cert_checkIdx_extract cert hk hc_min hidx with ⟨⟨t0, t1, t2, htree⟩, hall⟩
  have hWl_pos : (0 : ℝ) < (cert.W_lhs : ℝ) := Nat.cast_pos.mpr hW_lhs
  have hC_pos : (0 : ℝ) < (cert.c_max : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqa_pos : (0 : ℝ) < (cert.q_a : ℝ) := Nat.cast_pos.mpr hq_a
  let lam : ℝ := (cert.p_lam : ℝ) / (cert.q_lam : ℝ)
  have hlam1 : (1 : ℝ) < lam := by
    dsimp only [lam]; rw [one_lt_div (Nat.cast_pos.mpr hq_lam)]; exact_mod_cast hlam_gt
  have hlam2 : lam ≤ 2 := by
    dsimp only [lam]; rw [div_le_iff₀ (Nat.cast_pos.mpr hq_lam)]; exact_mod_cast hlam_le2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `p_a / q_a ≤ log₂ 3` from `2 ^ p_a ≤ 3 ^ q_a`
  have hpa_le_α : (cert.p_a : ℝ) / (cert.q_a : ℝ) ≤ Real.log 3 / Real.log 2 := by
    have h23R : (2 : ℝ) ^ cert.p_a ≤ (3 : ℝ) ^ cert.q_a := by exact_mod_cast h23
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ cert.p_a) h23R
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_le_div_iff₀ hqa_pos hlog2_pos]
    linarith
  have hW34_α : (cert.W_34 : ℝ) / (cert.W_lhs : ℝ) ≤ lam ^ (Real.log 3 / Real.log 2 - 2) := by
    refine le_trans hW34_bound (Real.rpow_le_rpow_of_exponent_le hlam1.le ?_)
    have hsub : ((2 * cert.q_a - cert.p_a : ℕ) : ℝ) = 2 * (cert.q_a : ℝ) - (cert.p_a : ℝ) := by
      rw [Nat.cast_sub hp2q_a.le]; push_cast; ring
    rw [hsub, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hqa_pos)]
    linarith
  have hW32_α : (cert.W_32 : ℝ) / (cert.W_lhs : ℝ) ≤ lam ^ (Real.log 3 / Real.log 2 - 1) := by
    refine le_trans hW32_bound (Real.rpow_le_rpow_of_exponent_le hlam1.le ?_)
    have hsub : ((cert.p_a - cert.q_a : ℕ) : ℝ) = (cert.p_a : ℝ) - (cert.q_a : ℝ) := by
      rw [Nat.cast_sub hqp_a.le]
    rw [hsub, sub_div, div_self (ne_of_gt hqa_pos)]
    linarith
  let cR (i : Fin (3 ^ (cert.k - 1))) : ℝ := (TriTree.get (cert.k - 1) cert.cTree i.val : ℝ)
  have hmin3_eq : ∀ r : Fin (3 ^ (cert.k - 2)),
      (TriTree.min3 (cert.k - 1) cert.cTree r.val : ℝ) = liftMin3 hk cR r := by
    intro r
    have hd_eq : cert.k - 1 = (cert.k - 2) + 1 := by omega
    have hnat : TriTree.min3 (cert.k - 1) cert.cTree r.val =
        min (TriTree.get (cert.k - 1) cert.cTree r.val)
          (min (TriTree.get (cert.k - 1) cert.cTree (r.val + 3 ^ (cert.k - 2)))
               (TriTree.get (cert.k - 1) cert.cTree (r.val + 2 * 3 ^ (cert.k - 2)))) := by
      rw [htree, hd_eq]
      exact TriTree.min3_eq_min_get (cert.k - 2) t0 t1 t2 r.isLt
    rw [hnat]; unfold liftMin3; dsimp only [cR]; simp only [Nat.cast_min]
  have hineq : ∀ i : Fin (3 ^ (cert.k - 1)),
      cR i ≤
        lam ^ (-2 : ℝ) * cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ +
        (if i.val % 3 = 0 then
          lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩
        else 0) := by
    intro i
    have hnat := (hall i).2.2
    have hR0 : ((TriTree.get (cert.k - 1) cert.cTree i.val * cert.W_lhs + 1 : ℕ) : ℝ) ≤
        ((TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
          (if i.val % 3 = 0 then TriTree.min3 (cert.k - 1) cert.cTree (r1 cert.k i.val) * cert.W_34 else 0) +
          (if i.val % 3 = 2 then TriTree.min3 (cert.k - 1) cert.cTree (r3 cert.k i.val) * cert.W_32 else 0) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hR0
    have h1 := hmin3_eq ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩
    have h3 := hmin3_eq ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩
    have hR : cR i * (cert.W_lhs : ℝ) ≤
        cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ * (cert.W_4 : ℝ) +
        (if i.val % 3 = 0 then liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩ * (cert.W_34 : ℝ) else 0) +
        (if i.val % 3 = 2 then liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩ * (cert.W_32 : ℝ) else 0) := by
      dsimp only [cR]
      split_ifs at hR0 ⊢
      · omega
      · rw [← h1]; linarith
      · rw [← h3]; linarith
      · linarith
    have hdiv := div_le_div_of_nonneg_right hR hWl_pos.le
    rw [mul_div_cancel_right₀ _ (ne_of_gt hWl_pos), add_div, add_div] at hdiv
    have ht1 : cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ * (cert.W_4 : ℝ) / (cert.W_lhs : ℝ) ≤
        lam ^ (-2 : ℝ) * cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ := by
      rw [mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right hW4_bound (Nat.cast_nonneg _)
    have ht2 : (if i.val % 3 = 0 then liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩ * (cert.W_34 : ℝ) else 0) /
        (cert.W_lhs : ℝ) ≤
        (if i.val % 3 = 0 then lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩ else 0) := by
      split_ifs
      · rw [mul_div_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right hW34_α (liftMin3_nonneg hk (fun _ => Nat.cast_nonneg _) _)
      · rw [zero_div]
    have ht3 : (if i.val % 3 = 2 then liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩ * (cert.W_32 : ℝ) else 0) /
        (cert.W_lhs : ℝ) ≤
        (if i.val % 3 = 2 then lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩ else 0) := by
      split_ifs
      · rw [mul_div_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right hW32_α (liftMin3_nonneg hk (fun _ => Nat.cast_nonneg _) _)
      · rw [zero_div]
    linarith
  have hthm21 := krasikov_lagarias_thm21 hk hlam1.le hlam2 hC_pos cR
    (fun i => Nat.cast_le.mpr (hall i).2.1) hineq
  intro i hi a ha5 hamod hareach X haX
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_ge1 : (1 : ℝ) ≤ X / (a : ℝ) := (one_le_div ha_pos).mpr haX
  let y : ℝ := Real.log (X / (a : ℝ)) / Real.log 2
  have hy_nn : 0 ≤ y := div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le
  have h2y : (2 : ℝ) ^ y * (a : ℝ) = X := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt hlog2_pos), Real.exp_log (lt_of_lt_of_le zero_lt_one hratio_ge1),
      div_mul_cancel₀ _ (ne_of_gt ha_pos)]
  have hγ_le_lam : (cert.g_num : ℝ) / (cert.g_den : ℝ) ≤ Real.log lam / Real.log 2 := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hγ_bound
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
    exact (le_div_iff₀ hlog2_pos).mpr h1
  have hpow_le : (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ lam ^ y := by
    have hlam_y_eq : lam ^ y = (X / (a : ℝ)) ^ (Real.log lam / Real.log 2) := by
      have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam1
      have hXa_pos : 0 < X / (a : ℝ) := lt_of_lt_of_le zero_lt_one hratio_ge1
      rw [Real.rpow_def_of_pos hlam_pos, Real.rpow_def_of_pos hXa_pos]
      dsimp only [y]; congr 1; ring
    rw [hlam_y_eq]
    exact Real.rpow_le_rpow_of_exponent_le hratio_ge1 hγ_le_lam
  have hphi_le : (phiK cert.k i y : ℝ) ≤ (piStar a X : ℝ) := by
    have hnat := phiK_le_piStar (k := cert.k) (i := i) ⟨ha5, hamod, hareach⟩ y
    rw [h2y] at hnat
    exact_mod_cast hnat
  have hphi_lb := hthm21 ⟨i, hi⟩ y hy_nn
  have hfac_nn : 0 ≤ (1 : ℝ) / (4 * (cert.c_max : ℝ)) * cR ⟨i, hi⟩ :=
    mul_nonneg (by positivity) (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hpow_le hfac_nn
  exact le_trans hmul (le_trans hphi_lb hphi_le)

/-- **Krasikov–Lagarias (2003) Theorem 2.1 Certificate Soundness (Engine B, `checkRange` form)**. -/
theorem piStar_lower_bound_of_cert (cert : KrasikovCert)
    (hparams : cert.checkParams = true)
    (hrange : checkRange cert 0 (3 ^ (cert.k - 1)) = true) :
    ∀ (i : ℕ) (_ : i < 3 ^ (cert.k - 1)) (a : ℕ),
      5 ≤ a → a % 3 ^ cert.k = 3 * i + 2 → ReachesOne a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (1 : ℝ) / (4 * (cert.c_max : ℝ)) *
          (TriTree.get (cert.k - 1) cert.cTree i : ℝ) *
          (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤
          (piStar a X : ℝ) :=
  piStar_lower_bound_of_cert_forall cert hparams (fun i hi =>
    checkRange_sound hrange i (Nat.zero_le _) (by simpa using hi))

/-- **Krasikov–Lagarias (2003) Theorem 2.1 Certificate Soundness (Engine B, High-Speed `wTree` form)**. -/
theorem piStar_lower_bound_of_cert_wtree (cert : KrasikovCert)
    (t0 t1 t2 cTree wTree : TriTree)
    (hcTree : cert.cTree = cTree)
    (htree : cTree = TriTree.node t0 t1 t2)
    (hparams : cert.checkParams = true)
    (hzip : TriTree.checkZipMin3 (cert.k - 2) t0 t1 t2 wTree = true)
    (hsub : checkSubW (3 ^ (cert.k - 1)) (3 ^ (cert.k - 2))
      (3 ^ (cert.k - 2)) (3 ^ (cert.k - 3))
      cert.W_4 cert.W_34 cert.W_32 cert.W_lhs cert.c_min cert.c_max
      cTree wTree (cert.k - 1) (cert.k - 2)
      (cert.k - 1) (3 ^ (cert.k - 2)) 0 cTree = true) :
    ∀ (i : ℕ) (_ : i < 3 ^ (cert.k - 1)) (a : ℕ),
      5 ≤ a → a % 3 ^ cert.k = 3 * i + 2 → ReachesOne a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (1 : ℝ) / (4 * (cert.c_max : ℝ)) *
          (TriTree.get (cert.k - 1) cert.cTree i : ℝ) *
          (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤
          (piStar a X : ℝ) := by
  have hk : 2 ≤ cert.k := (cert_param_rpow_bounds cert hparams).1
  exact piStar_lower_bound_of_cert_forall cert hparams
    (checkIdx_forall_of_checkSubW cert hk t0 t1 t2 cTree wTree hcTree htree hzip hsub)

/-- **Crisp-Constant Global Corollary from Engine B**:
`(c_min / (32 * c_max)) * X ^ (g_num / g_den) ≤ reachesOneCount X` for ALL `X ≥ 1`
(independent of `W_lhs` and `q_a`!). -/
theorem reachesOneCount_crisp_lower_bound_of_cert_forall (cert : KrasikovCert)
    (hparams : cert.checkParams = true)
    (hidx : ∀ i < 3 ^ (cert.k - 1), checkIdx cert i = true) :
    ∀ X : ℕ, 1 ≤ X →
      (cert.c_min : ℝ) / (32 * (cert.c_max : ℝ)) *
        (X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤
        (reachesOneCount X : ℝ) := by
  rcases cert_param_rpow_bounds cert hparams with
    ⟨hk, hq_lam, hlam_gt, hlam_le2, _, _, _, _, hg_den, _, hc_min, hc_minmax, hγ_bound, _, _, _⟩
  rcases cert_checkIdx_extract cert hk hc_min hidx with ⟨_, hall⟩
  have h3k1_ge3 : 3 ≤ 3 ^ (cert.k - 1) := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ (cert.k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3k_ge9 : 9 ≤ 3 ^ cert.k := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ cert.k := Nat.pow_le_pow_right (by decide) hk
  have hC_pos : (0 : ℝ) < (cert.c_max : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_le1 : (cert.g_num : ℝ) / (cert.g_den : ℝ) ≤ 1 := by
    have hlam2 : (cert.p_lam : ℝ) / (cert.q_lam : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hq_lam)]; exact_mod_cast hlam_le2
    have h2le2 : (2 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact le_trans hγ_bound hlam2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) h2le2
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    nlinarith
  have hγ_nn : (0 : ℝ) ≤ (cert.g_num : ℝ) / (cert.g_den : ℝ) := by positivity
  intro X hX
  by_cases hX8 : 8 ≤ X
  · have h8_reach : ReachesOne 8 := by
      simpa using reachesOne_pow_two 3
    have hpi := piStar_lower_bound_of_cert_forall cert hparams hidx 2 (by omega) 8
      (by decide) (Nat.mod_eq_of_lt (by omega)) h8_reach (X : ℝ) (by exact_mod_cast hX8)
    have hc2_ge : (cert.c_min : ℝ) ≤ (TriTree.get (cert.k - 1) cert.cTree 2 : ℝ) :=
      Nat.cast_le.mpr (hall ⟨2, by omega⟩).1
    have h8_rpow : (8 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ 8 := by
      calc (8 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ (8 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ_le1
        _ = 8 := Real.rpow_one 8
    have hdiv_rpow : (X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) / 8 ≤
        ((X : ℝ) / 8) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) := by
      rw [Real.div_rpow (Nat.cast_nonneg X) (by norm_num : (0 : ℝ) ≤ 8)]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg X) _)
        (Real.rpow_pos_of_pos (by norm_num) _) h8_rpow
    have hpi_le : (piStar 8 (X : ℝ) : ℝ) ≤ (reachesOneCount X : ℝ) :=
      Nat.cast_le.mpr (piStar_le_reachesOneCount h8_reach)
    have hstep1 : (cert.c_min : ℝ) / (32 * (cert.c_max : ℝ)) *
        (X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) =
        (1 : ℝ) / (4 * (cert.c_max : ℝ)) * (cert.c_min : ℝ) *
          ((X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) / 8) := by ring
    rw [hstep1]
    have hstep2 : (1 : ℝ) / (4 * (cert.c_max : ℝ)) * (cert.c_min : ℝ) *
        ((X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) / 8) ≤
        (1 : ℝ) / (4 * (cert.c_max : ℝ)) * (TriTree.get (cert.k - 1) cert.cTree 2 : ℝ) *
          ((X : ℝ) / 8) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_left hc2_ge (by positivity : (0 : ℝ) ≤ 1 / (4 * (cert.c_max : ℝ)))
      have hb := mul_le_mul_of_nonneg_right ha
        (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) ((cert.g_num : ℝ) / (cert.g_den : ℝ))) (by norm_num : (0 : ℝ) ≤ 8))
      have hc := mul_le_mul_of_nonneg_left hdiv_rpow
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * (cert.c_max : ℝ)))
          (Nat.cast_nonneg (TriTree.get (cert.k - 1) cert.cTree 2)))
      exact le_trans hb hc
    have hcast8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [hcast8] at hpi
    exact le_trans hstep2 (le_trans hpi hpi_le)
  · have hcnt1 : (1 : ℝ) ≤ (reachesOneCount X : ℝ) := by
      exact_mod_cast reachesOneCount_pos hX
    have hX_le7 : (X : ℝ) ≤ 7 := by exact_mod_cast (by omega : X ≤ 7)
    have hXrpow : (X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ 7 := by
      calc (X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hγ_le1
        _ = (X : ℝ) := Real.rpow_one _
        _ ≤ 7 := hX_le7
    have hcm_le : (cert.c_min : ℝ) / (32 * (cert.c_max : ℝ)) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hR : (cert.c_min : ℝ) ≤ (cert.c_max : ℝ) := Nat.cast_le.mpr hc_minmax
      linarith
    have hprod : (cert.c_min : ℝ) / (32 * (cert.c_max : ℝ)) *
        (X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ 7 / 32 := by
      calc _ ≤ (1 / 32) * (X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) :=
            mul_le_mul_of_nonneg_right hcm_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)
        _ ≤ (1 / 32) * 7 := by linarith
        _ = 7 / 32 := by ring
    linarith

/-- **Crisp-Constant Global Corollary from Engine B (High-Speed `wTree` Form)**:
`(c_min / (32 * c_max)) * X ^ (g_num / g_den) ≤ reachesOneCount X` for ALL `X ≥ 1`. -/
theorem reachesOneCount_crisp_lower_bound_of_cert_wtree (cert : KrasikovCert)
    (t0 t1 t2 cTree wTree : TriTree)
    (hcTree : cert.cTree = cTree)
    (htree : cTree = TriTree.node t0 t1 t2)
    (hparams : cert.checkParams = true)
    (hzip : TriTree.checkZipMin3 (cert.k - 2) t0 t1 t2 wTree = true)
    (hsub : checkSubW (3 ^ (cert.k - 1)) (3 ^ (cert.k - 2))
      (3 ^ (cert.k - 2)) (3 ^ (cert.k - 3))
      cert.W_4 cert.W_34 cert.W_32 cert.W_lhs cert.c_min cert.c_max
      cTree wTree (cert.k - 1) (cert.k - 2)
      (cert.k - 1) (3 ^ (cert.k - 2)) 0 cTree = true) :
    ∀ X : ℕ, 1 ≤ X →
      (cert.c_min : ℝ) / (32 * (cert.c_max : ℝ)) *
        (X : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤
        (reachesOneCount X : ℝ) := by
  have hk : 2 ≤ cert.k := (cert_param_rpow_bounds cert hparams).1
  exact reachesOneCount_crisp_lower_bound_of_cert_forall cert hparams
    (checkIdx_forall_of_checkSubW cert hk t0 t1 t2 cTree wTree hcTree htree hzip hsub)

/-- **Unconditional Krasikov–Lagarias Theorem 2.1 Local Milestone (`k = 3`, `γ = 61 / 100 = 0.61`)**:
for EVERY `i < 9`, EVERY convergent root `a ≥ 5` with `a % 27 = 3 * i + 2`, and EVERY `X ≥ a`,
`(1 / 13940) * c(i) * (X / a)^(61/100) ≤ piStar a X`. -/
theorem piStar_lower_bound_tri_k3 :
    ∀ (i : ℕ) (_ : i < 9) (a : ℕ),
      5 ≤ a → a % 27 = 3 * i + 2 → ReachesOne a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (1 : ℝ) / (4 * 3485) *
          (TriTree.get 2 krasikovTriCert_k3.cTree i : ℝ) *
          (X / (a : ℝ)) ^ ((61 : ℝ) / 100) ≤
          (piStar a X : ℝ) := by
  simpa [krasikovTriCert_k3] using
    piStar_lower_bound_of_cert krasikovTriCert_k3 rfl rfl

end EngineBThm21

/-!
## 8. Hard-Ceiling Barrier Theorem: No Finite Level `k ≥ 2` Can Reach `λ = 2` (`γ = 1`)

This section formalizes Theorem 4.1 of the Krasikov–Lagarias barrier analysis:
1. `krasikov_lagarias_averaging_ineq`: exact averaging identity
   `(1 - λ^(-2)) * ∑ i, c i ≤ (λ^(log₂ 3 - 2) + λ^(log₂ 3 - 1)) * ∑ r, liftMin3 c r`
   for any `c ≤ T_λ(c)`.
2. `krasikov_lagarias_no_lambda_two`: for every finite `k ≥ 2`, the nonlinear system `c ≤ T_2(c)`
   has **no nonzero nonnegative solution** `c : Fin (3^(k-1)) → ℝ`.
-/

/-- The critical (`λ = 2`, `γ = 1`) nonlinear Krasikov–Lagarias operator `T_2` on `Fin (3^(k-1))`. -/
noncomputable def klOpTwo {k : ℕ} (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ) (i : Fin (3 ^ (k - 1))) : ℝ :=
  (1 / 4 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
  (if i.val % 3 = 0 then (3 / 4 : ℝ) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) +
  (if i.val % 3 = 2 then (3 / 2 : ℝ) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ else 0)

section HardCeilingBarrier

/-- Sum of `c (next4 k i)` over `Fin (3^(k-1))` equals `∑ i, c i` (by `next4_bijective`). -/
private theorem sum_next4_eq {k : ℕ} (hk : 1 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ) :
    ∑ i : Fin (3 ^ (k - 1)), c ⟨next4 k i.val, next4_lt k i.val⟩ =
      ∑ i : Fin (3 ^ (k - 1)), c i := by
  let e4 : Fin (3 ^ (k - 1)) ≃ Fin (3 ^ (k - 1)) :=
    Equiv.ofBijective (fun i => ⟨next4 k i.val, next4_lt k i.val⟩) (next4_bijective hk)
  exact Fintype.sum_equiv e4 _ c (fun _ => rfl)

/-- Sum of `f (r1 k i)` over `i ≡ 0 (mod 3)` equals `∑ r : Fin (3^(k-2)), f r`. -/
private theorem sum_r1_mod3_eq {k : ℕ} (hk : 2 ≤ k) (f : Fin (3 ^ (k - 2)) → ℝ) :
    (∑ i : Fin (3 ^ (k - 1)), if i.val % 3 = 0 then f ⟨r1 k i.val, r1_lt k i.val⟩ else 0) =
      ∑ r : Fin (3 ^ (k - 2)), f r := by
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  let eMod3 : Fin (3 ^ (k - 2)) × Fin 3 ≃ Fin (3 ^ (k - 1)) :=
    { toFun := fun p => ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun i => (⟨i.val / 3, by have := i.isLt; omega⟩,
        ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, j⟩ => by ext <;> dsimp only <;> have := j.isLt <;> omega
      right_inv := fun i => by ext; dsimp only; omega }
  have h1 : (∑ i : Fin (3 ^ (k - 1)), if i.val % 3 = 0 then f ⟨r1 k i.val, r1_lt k i.val⟩ else 0) =
      ∑ q : Fin (3 ^ (k - 2)), f ⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩ := by
    rw [← Fintype.sum_equiv eMod3 _ (fun i =>
      if i.val % 3 = 0 then f ⟨r1 k i.val, r1_lt k i.val⟩ else 0) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro q _
    rw [Fin.sum_univ_three]
    dsimp only [eMod3, Equiv.coe_fn_mk]
    have h0 : (3 * q.val) % 3 = 0 := by omega
    have h1' : ¬ ((3 * q.val + 1) % 3 = 0) := by omega
    have h2' : ¬ ((3 * q.val + 2) % 3 = 0) := by omega
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, h0, h1', h2', ↓reduceIte]
  rw [h1]
  let eR1 : Fin (3 ^ (k - 2)) ≃ Fin (3 ^ (k - 2)) :=
    Equiv.ofBijective (fun q => ⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩) (r1_three_mul_bijective k)
  exact Fintype.sum_equiv eR1 _ f (fun _ => rfl)

/-- Sum of `f (r3 k i)` over `i ≡ 2 (mod 3)` equals `∑ r : Fin (3^(k-2)), f r`. -/
private theorem sum_r3_mod3_eq {k : ℕ} (hk : 2 ≤ k) (f : Fin (3 ^ (k - 2)) → ℝ) :
    (∑ i : Fin (3 ^ (k - 1)), if i.val % 3 = 2 then f ⟨r3 k i.val, r3_lt k i.val⟩ else 0) =
      ∑ r : Fin (3 ^ (k - 2)), f r := by
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  let eMod3 : Fin (3 ^ (k - 2)) × Fin 3 ≃ Fin (3 ^ (k - 1)) :=
    { toFun := fun p => ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun i => (⟨i.val / 3, by have := i.isLt; omega⟩,
        ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, j⟩ => by ext <;> dsimp only <;> have := j.isLt <;> omega
      right_inv := fun i => by ext; dsimp only; omega }
  have h1 : (∑ i : Fin (3 ^ (k - 1)), if i.val % 3 = 2 then f ⟨r3 k i.val, r3_lt k i.val⟩ else 0) =
      ∑ q : Fin (3 ^ (k - 2)), f ⟨r3 k (3 * q.val + 2), r3_lt k (3 * q.val + 2)⟩ := by
    rw [← Fintype.sum_equiv eMod3 _ (fun i =>
      if i.val % 3 = 2 then f ⟨r3 k i.val, r3_lt k i.val⟩ else 0) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro q _
    rw [Fin.sum_univ_three]
    dsimp only [eMod3, Equiv.coe_fn_mk]
    have h0 : ¬ ((3 * q.val + 0) % 3 = 2) := by omega
    have h1' : ¬ ((3 * q.val + 1) % 3 = 2) := by omega
    have h2' : (3 * q.val + 2) % 3 = 2 := by omega
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1', h2', ↓reduceIte, zero_add]
  rw [h1]
  let eR3 : Fin (3 ^ (k - 2)) ≃ Fin (3 ^ (k - 2)) :=
    Equiv.ofBijective (fun q => ⟨r3 k (3 * q.val + 2), r3_lt k (3 * q.val + 2)⟩) (r3_three_mul_add_two_bijective k)
  exact Fintype.sum_equiv eR3 _ f (fun _ => rfl)

/-- **Exact Averaging Identity (Theorem 4.1(1))**:
for any `k ≥ 2`, any `lam > 0`, and any `c : Fin (3^(k-1)) → ℝ` satisfying `c ≤ T_λ(c)`,
`(1 - lam^(-2)) * ∑ i, c i ≤ (lam^(log₂ 3 - 2) + lam^(log₂ 3 - 1)) * ∑ r, liftMin3 c r`. -/
theorem krasikov_lagarias_averaging_ineq {k : ℕ} (hk : 2 ≤ k) {lam : ℝ}
    (c : Fin (3 ^ (k - 1)) → ℝ)
    (hineq : ∀ i : Fin (3 ^ (k - 1)),
      c i ≤
        lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
        (if i.val % 3 = 0 then
          lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩
        else 0)) :
    (1 - lam ^ (-2 : ℝ)) * ∑ i : Fin (3 ^ (k - 1)), c i ≤
      (lam ^ (Real.log 3 / Real.log 2 - 2) + lam ^ (Real.log 3 / Real.log 2 - 1)) *
        ∑ r : Fin (3 ^ (k - 2)), liftMin3 hk c r := by
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (3 ^ (k - 1))))) (fun i _ => hineq i)
  simp only [Finset.sum_add_distrib] at hsum
  have hs1 : ∑ i : Fin (3 ^ (k - 1)), lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ =
      lam ^ (-2 : ℝ) * ∑ i : Fin (3 ^ (k - 1)), c i := by
    rw [← Finset.mul_sum, sum_next4_eq (by omega)]
  have hs2 :
      (∑ i : Fin (3 ^ (k - 1)), if i.val % 3 = 0 then
        lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) =
      lam ^ (Real.log 3 / Real.log 2 - 2) * ∑ r : Fin (3 ^ (k - 2)), liftMin3 hk c r := by
    rw [sum_r1_mod3_eq hk (fun r => lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk c r),
      ← Finset.mul_sum]
  have hs3 :
      (∑ i : Fin (3 ^ (k - 1)), if i.val % 3 = 2 then
        lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ else 0) =
      lam ^ (Real.log 3 / Real.log 2 - 1) * ∑ r : Fin (3 ^ (k - 2)), liftMin3 hk c r := by
    rw [sum_r3_mod3_eq hk (fun r => lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk c r),
      ← Finset.mul_sum]
  rw [hs1, hs2, hs3] at hsum
  linarith

/-- **Hard-Ceiling Barrier Theorem (Theorem 4.1(3))**:
for EVERY finite level `k ≥ 2`, the critical (`λ = 2`, `γ = 1`) Krasikov–Lagarias system
`c ≤ T_2(c)` has NO nonzero nonnegative solution `c : Fin (3^(k-1)) → ℝ`.
Consequently, no finite level `k` of the Krasikov–Lagarias system can reach `γ = 1` (`λ = 2`). -/
theorem krasikov_lagarias_no_lambda_two :
    ∀ (k : ℕ) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ),
      (∀ i, 0 ≤ c i) → (∀ i, c i ≤ klOpTwo hk c i) → ∀ i, c i = 0 := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro hk c hc_nn hle
    have hpow2 : 3 * 3 ^ (m + 1 - 2) = 3 ^ (m + 1 - 1) := three_mul_pow_sub_two hk
    -- Step 1: Sum `c i ≤ klOpTwo hk c i` over all `i` to get `∑ i, c i ≤ 3 * ∑ r, liftMin3 hk c r`.
    have hsum_op :
        ∑ i : Fin (3 ^ (m + 1 - 1)), klOpTwo hk c i =
          (1 / 4 : ℝ) * (∑ i : Fin (3 ^ (m + 1 - 1)), c i) +
          (9 / 4 : ℝ) * (∑ r : Fin (3 ^ (m + 1 - 2)), liftMin3 hk c r) := by
      unfold klOpTwo
      simp only [Finset.sum_add_distrib]
      have hs1 : ∑ i : Fin (3 ^ (m + 1 - 1)), (1 / 4 : ℝ) * c ⟨next4 (m + 1) i.val, next4_lt (m + 1) i.val⟩ =
          (1 / 4 : ℝ) * ∑ i : Fin (3 ^ (m + 1 - 1)), c i := by
        rw [← Finset.mul_sum, sum_next4_eq (by omega)]
      have hs2 :
          (∑ i : Fin (3 ^ (m + 1 - 1)), if i.val % 3 = 0 then
            (3 / 4 : ℝ) * liftMin3 hk c ⟨r1 (m + 1) i.val, r1_lt (m + 1) i.val⟩ else 0) =
          (3 / 4 : ℝ) * ∑ r : Fin (3 ^ (m + 1 - 2)), liftMin3 hk c r := by
        rw [sum_r1_mod3_eq hk (fun r => (3 / 4 : ℝ) * liftMin3 hk c r), ← Finset.mul_sum]
      have hs3 :
          (∑ i : Fin (3 ^ (m + 1 - 1)), if i.val % 3 = 2 then
            (3 / 2 : ℝ) * liftMin3 hk c ⟨r3 (m + 1) i.val, r3_lt (m + 1) i.val⟩ else 0) =
          (3 / 2 : ℝ) * ∑ r : Fin (3 ^ (m + 1 - 2)), liftMin3 hk c r := by
        rw [sum_r3_mod3_eq hk (fun r => (3 / 2 : ℝ) * liftMin3 hk c r), ← Finset.mul_sum]
      rw [hs1, hs2, hs3]; ring
    have hsum_le : ∑ i : Fin (3 ^ (m + 1 - 1)), c i ≤ ∑ i : Fin (3 ^ (m + 1 - 1)), klOpTwo hk c i :=
      Finset.sum_le_sum (fun i _ => hle i)
    -- Step 2: Fiberwise decomposition gives `3 * ∑ r, liftMin3 hk c r ≤ ∑ i, c i`.
    let eLift : Fin (3 ^ (m + 1 - 2)) × Fin 3 ≃ Fin (3 ^ (m + 1 - 1)) :=
      { toFun := fun p => ⟨p.1.val + p.2.val * 3 ^ (m + 1 - 2), by
          have hj2 : p.2.val * 3 ^ (m + 1 - 2) ≤ 2 * 3 ^ (m + 1 - 2) :=
            Nat.mul_le_mul_right _ (by have := p.2.isLt; omega)
          have := p.1.isLt; omega⟩
        invFun := fun i => (⟨i.val % 3 ^ (m + 1 - 2), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
          ⟨i.val / 3 ^ (m + 1 - 2), Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩)
        left_inv := fun ⟨r, j⟩ => by
          ext
          · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
          · dsimp only
            have hpos : 0 < 3 ^ (m + 1 - 2) := Nat.pow_pos (by decide)
            rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt r.isLt, zero_add]
        right_inv := fun i => by ext; dsimp only; rw [mul_comm, Nat.mod_add_div] }
    have hsum_c_decomp :
        ∑ i : Fin (3 ^ (m + 1 - 1)), c i =
          ∑ r : Fin (3 ^ (m + 1 - 2)), ∑ j : Fin 3, c (eLift (r, j)) := by
      rw [← Fintype.sum_equiv eLift _ c (fun _ => rfl), Fintype.sum_prod_type]
    have hfib_ge : ∀ r : Fin (3 ^ (m + 1 - 2)),
        3 * liftMin3 hk c r ≤ ∑ j : Fin 3, c (eLift (r, j)) := by
      intro r
      have h0 := liftMin3_le hk c r 0
      have h1 := liftMin3_le hk c r 1
      have h2 := liftMin3_le hk c r 2
      rw [Fin.sum_univ_three]
      dsimp only [eLift, Equiv.coe_fn_mk]
      linarith
    have hsum_fib_ge :
        3 * ∑ r : Fin (3 ^ (m + 1 - 2)), liftMin3 hk c r ≤ ∑ i : Fin (3 ^ (m + 1 - 1)), c i := by
      rw [hsum_c_decomp, Finset.mul_sum]
      exact Finset.sum_le_sum (fun r _ => hfib_ge r)
    -- Step 3: Both inequalities are exact equalities → coordinatewise equality + fiber constancy!
    have hsum_eq : ∑ i : Fin (3 ^ (m + 1 - 1)), c i = 3 * ∑ r : Fin (3 ^ (m + 1 - 2)), liftMin3 hk c r := by
      linarith
    have hsum_op_eq : ∑ i : Fin (3 ^ (m + 1 - 1)), c i = ∑ i : Fin (3 ^ (m + 1 - 1)), klOpTwo hk c i := by
      linarith
    have hcoord_eq : ∀ i : Fin (3 ^ (m + 1 - 1)), c i = klOpTwo hk c i := by
      intro i
      by_contra hne
      have hlt : c i < klOpTwo hk c i := lt_of_le_of_ne (hle i) hne
      have hstrict : ∑ j : Fin (3 ^ (m + 1 - 1)), c j < ∑ j : Fin (3 ^ (m + 1 - 1)), klOpTwo hk c j :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
      linarith
    have hfib_const : ∀ (r : Fin (3 ^ (m + 1 - 2))) (j : Fin 3),
        c (eLift (r, j)) = liftMin3 hk c r := by
      intro r j
      have hfib_sum_eq : 3 * liftMin3 hk c r = ∑ s : Fin 3, c (eLift (r, s)) := by
        by_contra hne
        have hlt : 3 * liftMin3 hk c r < ∑ s : Fin 3, c (eLift (r, s)) :=
          lt_of_le_of_ne (hfib_ge r) hne
        have hstrict : ∑ r' : Fin (3 ^ (m + 1 - 2)), 3 * liftMin3 hk c r' <
            ∑ r' : Fin (3 ^ (m + 1 - 2)), ∑ s : Fin 3, c (eLift (r', s)) :=
          Finset.sum_lt_sum (fun r' _ => hfib_ge r') ⟨r, Finset.mem_univ r, hlt⟩
        rw [← Finset.mul_sum, ← hsum_c_decomp] at hstrict
        linarith
      have h0 := liftMin3_le hk c r 0
      have h1 := liftMin3_le hk c r 1
      have h2 := liftMin3_le hk c r 2
      rw [Fin.sum_univ_three] at hfib_sum_eq
      dsimp only [eLift, Equiv.coe_fn_mk] at hfib_sum_eq ⊢
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by
        have := j.isLt; rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases hj_cases with rfl | rfl | rfl <;> linarith
    -- Step 4: Base `m = 1` (`k = 2`) vs downward induction `m ≥ 2` (`k ≥ 3 → k - 1`)
    by_cases hm1 : m = 1
    · subst hm1
      have hc0 : c ⟨0, by decide⟩ = liftMin3 hk c ⟨0, by decide⟩ := by
        simpa [eLift] using hfib_const ⟨0, by decide⟩ 0
      have hc1 : c ⟨1, by decide⟩ = liftMin3 hk c ⟨0, by decide⟩ := by
        simpa [eLift] using hfib_const ⟨0, by decide⟩ 1
      have hc2 : c ⟨2, by decide⟩ = liftMin3 hk c ⟨0, by decide⟩ := by
        simpa [eLift] using hfib_const ⟨0, by decide⟩ 2
      have h1eq := hcoord_eq ⟨1, by decide⟩
      unfold klOpTwo at h1eq
      have hnext1 : (⟨next4 2 1, next4_lt 2 1⟩ : Fin (3 ^ (1 + 1 - 1))) = ⟨0, by decide⟩ :=
        Fin.ext (by decide)
      simp only [show ¬ (1 % 3 = 0) by decide, show ¬ (1 % 3 = 2) by decide,
        ↓reduceIte, add_zero, hnext1] at h1eq
      have hzero : liftMin3 hk c ⟨0, by decide⟩ = 0 := by linarith
      intro i
      have hi_cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
      rcases hi_cases with h0 | h1 | h2
      · have : i = ⟨0, by decide⟩ := Fin.ext h0; rw [this]; linarith
      · have : i = ⟨1, by decide⟩ := Fin.ext h1; rw [this]; linarith
      · have : i = ⟨2, by decide⟩ := Fin.ext h2; rw [this]; linarith
    · have hm_ge2 : 2 ≤ m := by omega
      have hpow3 : 3 * 3 ^ (m - 2) = 3 ^ (m - 1) := three_mul_pow_sub_two hm_ge2
      have hsub1 : m + 1 - 2 = m - 1 := by omega
      have hpow_eq1 : 3 ^ (m + 1 - 2) = 3 ^ (m - 1) := congrArg (3 ^ ·) hsub1
      let c' : Fin (3 ^ (m - 1)) → ℝ := fun j =>
        c ⟨j.val, by have := j.isLt; omega⟩
      have hc_mod : ∀ i : Fin (3 ^ (m + 1 - 1)),
          c i = c' ⟨i.val % 3 ^ (m - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
        intro i
        let r : Fin (3 ^ (m + 1 - 2)) := ⟨i.val % 3 ^ (m + 1 - 2), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        let s : Fin 3 := ⟨i.val / 3 ^ (m + 1 - 2), Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩
        have heq_i : eLift (r, s) = i := eLift.apply_symm_apply i
        have heq_0 : eLift (r, 0) = ⟨r.val, by have := r.isLt; omega⟩ := by
          ext; dsimp only [eLift, Equiv.coe_fn_mk, r]; simp
        have h1 := hfib_const r s
        have h0 := hfib_const r 0
        rw [heq_i] at h1
        rw [heq_0] at h0
        have hval_eq : (⟨r.val, by have := r.isLt; omega⟩ : Fin (3 ^ (m + 1 - 1))) =
            ⟨i.val % 3 ^ (m - 1), by have := Nat.mod_lt i.val (Nat.pow_pos (by decide : 0 < 3) (n := m - 1)); omega⟩ := by
          ext; dsimp only [r]; exact congrArg (i.val % ·) hpow_eq1
        dsimp only [c']
        rw [h1, ← h0, hval_eq]
      have hmin_eq_c' : ∀ r : Fin (3 ^ (m + 1 - 2)),
          liftMin3 hk c r = c' ⟨r.val, by have := r.isLt; omega⟩ := by
        intro r
        have h0 := hfib_const r 0
        have heq_0 : eLift (r, 0) = ⟨r.val, by have := r.isLt; omega⟩ := by
          ext; dsimp only [eLift]; simp
        rw [heq_0] at h0
        exact h0.symm
      have hc'_le : ∀ j : Fin (3 ^ (m - 1)), c' j ≤ klOpTwo hm_ge2 c' j := by
        intro j
        have h3dvd_m1 : 3 ∣ 3 ^ (m - 1) := dvd_pow_self 3 (by omega)
        have his_lt : ∀ s : ℕ, s < 3 → j.val + s * 3 ^ (m - 1) < 3 ^ (m + 1 - 1) := by
          intro s hs
          have hs2 : s * 3 ^ (m - 1) ≤ 2 * 3 ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
          have := j.isLt; omega
        have hc_is : ∀ s : ℕ, (hs : s < 3) → c ⟨j.val + s * 3 ^ (m - 1), his_lt s hs⟩ = c' j := by
          intro s hs
          rw [hc_mod]
          congr 1; ext; dsimp only
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        have hnext_is : ∀ s : ℕ, (hs : s < 3) →
            c ⟨next4 (m + 1) (j.val + s * 3 ^ (m - 1)), next4_lt _ _⟩ =
              c' ⟨next4 m j.val, next4_lt m j.val⟩ := by
          intro s hs
          rw [hc_mod]
          congr 1; ext; dsimp only [next4]
          have hdvd : 3 ^ (m - 1) ∣ 3 ^ (m + 1 - 1) := ⟨3, by omega⟩
          rw [Nat.mod_mod_of_dvd _ hdvd]
          have hrew : 4 * (j.val + s * 3 ^ (m - 1)) + 2 = (4 * j.val + 2) + (4 * s) * 3 ^ (m - 1) := by ring
          rw [hrew, Nat.add_mul_mod_self_right]
        have hmod3_is : ∀ s : ℕ, (j.val + s * 3 ^ (m - 1)) % 3 = j.val % 3 := by
          intro s
          rcases h3dvd_m1 with ⟨t, ht⟩
          have hrew : j.val + s * 3 ^ (m - 1) = j.val + 3 * (s * t) := by
            calc j.val + s * 3 ^ (m - 1) = j.val + s * (3 * t) := congrArg (j.val + s * ·) ht
              _ = j.val + 3 * (s * t) := by ring
          rw [hrew, Nat.add_mul_mod_self_left]
        unfold klOpTwo
        have hmodj : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
        rcases hmodj with hj0 | hj1 | hj2
        · simp only [hj0, ↓reduceIte, show ¬ (0 = 2) by decide, add_zero]
          have heq_s : ∀ s : ℕ, (hs : s < 3) →
              c' j = (1 / 4 : ℝ) * c' ⟨next4 m j.val, next4_lt m j.val⟩ +
                (3 / 4 : ℝ) * c' ⟨r1 (m + 1) (j.val + s * 3 ^ (m - 1)), by
                  have := r1_lt (m + 1) (j.val + s * 3 ^ (m - 1)); omega⟩ := by
            intro s hs
            have hce := hcoord_eq ⟨j.val + s * 3 ^ (m - 1), his_lt s hs⟩
            unfold klOpTwo at hce
            rw [hc_is s hs, hnext_is s hs, hmod3_is s] at hce
            simp only [hj0, ↓reduceIte, show ¬ (0 = 2) by decide, add_zero] at hce
            rw [hmin_eq_c'] at hce
            exact hce
          have hex_u : ∃ u : Fin 3,
              liftMin3 hm_ge2 c' ⟨r1 m j.val, r1_lt m j.val⟩ =
                c' ⟨r1 m j.val + u.val * 3 ^ (m - 2), by
                  have hu2 : u.val * 3 ^ (m - 2) ≤ 2 * 3 ^ (m - 2) :=
                    Nat.mul_le_mul_right _ (by have := u.isLt; omega)
                  have := r1_lt m j.val; omega⟩ := by
            unfold liftMin3
            rcases min_choice (c' ⟨r1 m j.val, by have := r1_lt m j.val; omega⟩)
              (min (c' ⟨r1 m j.val + 3 ^ (m - 2), by have := r1_lt m j.val; omega⟩)
                   (c' ⟨r1 m j.val + 2 * 3 ^ (m - 2), by have := r1_lt m j.val; omega⟩)) with h | h
            · exact ⟨0, by simpa using h⟩
            · rcases min_choice (c' ⟨r1 m j.val + 3 ^ (m - 2), by have := r1_lt m j.val; omega⟩)
                (c' ⟨r1 m j.val + 2 * 3 ^ (m - 2), by have := r1_lt m j.val; omega⟩) with h1 | h2
              · exact ⟨1, by rw [h]; simpa using h1⟩
              · exact ⟨2, by rw [h]; exact h2⟩
          rcases hex_u with ⟨u, hu_eq⟩
          let q0 := (4 * (j.val / 3)) / 3 ^ (m - 2)
          let rem := (4 * (j.val / 3)) % 3 ^ (m - 2)
          let s := (u.val + 3 - q0 % 3) % 3
          have hs_lt : s < 3 := Nat.mod_lt _ (by decide)
          have hr1_hit : r1 (m + 1) (j.val + s * 3 ^ (m - 1)) = r1 m j.val + u.val * 3 ^ (m - 2) := by
            unfold r1
            rw [hpow_eq1]
            have hdiv_j : (j.val + s * 3 ^ (m - 1)) / 3 = j.val / 3 + s * 3 ^ (m - 2) := by
              have hrew : j.val + s * 3 ^ (m - 1) = j.val + (s * 3 ^ (m - 2)) * 3 := by
                calc j.val + s * 3 ^ (m - 1) = j.val + s * (3 * 3 ^ (m - 2)) :=
                      congrArg (j.val + s * ·) hpow3.symm
                  _ = j.val + (s * 3 ^ (m - 2)) * 3 := by ring
              rw [hrew, Nat.add_mul_div_right _ _ (by decide)]
            rw [hdiv_j]
            have hdm : 4 * (j.val / 3) = 3 ^ (m - 2) * q0 + rem :=
              (Nat.div_add_mod (4 * (j.val / 3)) (3 ^ (m - 2))).symm
            have hsum_mod : (q0 + 4 * s) % 3 = u.val := by
              dsimp only [s]
              have hq0_lt : q0 % 3 < 3 := Nat.mod_lt _ (by decide)
              have hu_lt : u.val < 3 := u.isLt
              rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
              have h4m : 4 % 3 = 1 := by decide
              rw [h4m, one_mul, Nat.mod_mod]
              have : (q0 % 3 + (u.val + 3 - q0 % 3) % 3) % 3 = u.val % 3 := by omega
              rw [this, Nat.mod_eq_of_lt hu_lt]
            let t := (q0 + 4 * s) / 3
            have hqt : q0 + 4 * s = 3 * t + u.val := by
              simpa [t, hsum_mod] using (Nat.div_add_mod (q0 + 4 * s) 3).symm
            have hval : 4 * (j.val / 3 + s * 3 ^ (m - 2)) =
                3 ^ (m - 1) * t + (rem + u.val * 3 ^ (m - 2)) := by
              calc 4 * (j.val / 3 + s * 3 ^ (m - 2))
                  = 4 * (j.val / 3) + (4 * s) * 3 ^ (m - 2) := by ring
                _ = (3 ^ (m - 2) * q0 + rem) + (4 * s) * 3 ^ (m - 2) := by rw [hdm]
                _ = (q0 + 4 * s) * 3 ^ (m - 2) + rem := by ring
                _ = (3 * t + u.val) * 3 ^ (m - 2) + rem := by rw [hqt]
                _ = (3 * 3 ^ (m - 2)) * t + (rem + u.val * 3 ^ (m - 2)) := by ring
                _ = 3 ^ (m - 1) * t + (rem + u.val * 3 ^ (m - 2)) := by rw [hpow3]
            have hlt_rhs : rem + u.val * 3 ^ (m - 2) < 3 ^ (m - 1) := by
              have hu2 : u.val * 3 ^ (m - 2) ≤ 2 * 3 ^ (m - 2) :=
                Nat.mul_le_mul_right _ (by have := u.isLt; omega)
              have : rem < 3 ^ (m - 2) := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3) (n := m - 2))
              omega
            rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rhs]
          have hhit := heq_s s hs_lt
          have hc'_eq : c' ⟨r1 (m + 1) (j.val + s * 3 ^ (m - 1)), by
              have := r1_lt (m + 1) (j.val + s * 3 ^ (m - 1)); omega⟩ =
              liftMin3 hm_ge2 c' ⟨r1 m j.val, r1_lt m j.val⟩ := by
            rw [hu_eq]; congr 1; exact Fin.ext hr1_hit
          rw [hc'_eq] at hhit
          exact le_of_eq hhit
        · simp only [hj1, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, ↓reduceIte, add_zero]
          have hce := hcoord_eq ⟨j.val + 0 * 3 ^ (m - 1), his_lt 0 (by decide)⟩
          unfold klOpTwo at hce
          rw [hc_is 0 (by decide), hnext_is 0 (by decide), hmod3_is 0] at hce
          simp only [hj1, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, ↓reduceIte, add_zero] at hce
          exact le_of_eq hce
        · simp only [hj2, ↓reduceIte, show ¬ (2 = 0) by decide, add_zero]
          have heq_s : ∀ s : ℕ, (hs : s < 3) →
              c' j = (1 / 4 : ℝ) * c' ⟨next4 m j.val, next4_lt m j.val⟩ +
                (3 / 2 : ℝ) * c' ⟨r3 (m + 1) (j.val + s * 3 ^ (m - 1)), by
                  have := r3_lt (m + 1) (j.val + s * 3 ^ (m - 1)); omega⟩ := by
            intro s hs
            have hce := hcoord_eq ⟨j.val + s * 3 ^ (m - 1), his_lt s hs⟩
            unfold klOpTwo at hce
            rw [hc_is s hs, hnext_is s hs, hmod3_is s] at hce
            simp only [hj2, ↓reduceIte, show ¬ (2 = 0) by decide, add_zero] at hce
            rw [hmin_eq_c'] at hce
            exact hce
          have hex_u : ∃ u : Fin 3,
              liftMin3 hm_ge2 c' ⟨r3 m j.val, r3_lt m j.val⟩ =
                c' ⟨r3 m j.val + u.val * 3 ^ (m - 2), by
                  have hu2 : u.val * 3 ^ (m - 2) ≤ 2 * 3 ^ (m - 2) :=
                    Nat.mul_le_mul_right _ (by have := u.isLt; omega)
                  have := r3_lt m j.val; omega⟩ := by
            unfold liftMin3
            rcases min_choice (c' ⟨r3 m j.val, by have := r3_lt m j.val; omega⟩)
              (min (c' ⟨r3 m j.val + 3 ^ (m - 2), by have := r3_lt m j.val; omega⟩)
                   (c' ⟨r3 m j.val + 2 * 3 ^ (m - 2), by have := r3_lt m j.val; omega⟩)) with h | h
            · exact ⟨0, by simpa using h⟩
            · rcases min_choice (c' ⟨r3 m j.val + 3 ^ (m - 2), by have := r3_lt m j.val; omega⟩)
                (c' ⟨r3 m j.val + 2 * 3 ^ (m - 2), by have := r3_lt m j.val; omega⟩) with h1 | h2
              · exact ⟨1, by rw [h]; simpa using h1⟩
              · exact ⟨2, by rw [h]; exact h2⟩
          rcases hex_u with ⟨u, hu_eq⟩
          let q0 := (2 * (j.val / 3) + 1) / 3 ^ (m - 2)
          let rem := (2 * (j.val / 3) + 1) % 3 ^ (m - 2)
          let s := (2 * (u.val + 3 - q0 % 3)) % 3
          have hs_lt : s < 3 := Nat.mod_lt _ (by decide)
          have hr3_hit : r3 (m + 1) (j.val + s * 3 ^ (m - 1)) = r3 m j.val + u.val * 3 ^ (m - 2) := by
            unfold r3
            rw [hpow_eq1]
            have hdiv_j : (j.val + s * 3 ^ (m - 1)) / 3 = j.val / 3 + s * 3 ^ (m - 2) := by
              have hrew : j.val + s * 3 ^ (m - 1) = j.val + (s * 3 ^ (m - 2)) * 3 := by
                calc j.val + s * 3 ^ (m - 1) = j.val + s * (3 * 3 ^ (m - 2)) :=
                      congrArg (j.val + s * ·) hpow3.symm
                  _ = j.val + (s * 3 ^ (m - 2)) * 3 := by ring
              rw [hrew, Nat.add_mul_div_right _ _ (by decide)]
            rw [hdiv_j]
            have hdm : 2 * (j.val / 3) + 1 = 3 ^ (m - 2) * q0 + rem :=
              (Nat.div_add_mod (2 * (j.val / 3) + 1) (3 ^ (m - 2))).symm
            have hsum_mod : (q0 + 2 * s) % 3 = u.val := by
              dsimp only [s]
              have hq0_lt : q0 % 3 < 3 := Nat.mod_lt _ (by decide)
              have hu_lt : u.val < 3 := u.isLt
              rw [Nat.add_mod, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod]
              omega
            let t := (q0 + 2 * s) / 3
            have hqt : q0 + 2 * s = 3 * t + u.val := by
              simpa [t, hsum_mod] using (Nat.div_add_mod (q0 + 2 * s) 3).symm
            have hval : 2 * (j.val / 3 + s * 3 ^ (m - 2)) + 1 =
                3 ^ (m - 1) * t + (rem + u.val * 3 ^ (m - 2)) := by
              calc 2 * (j.val / 3 + s * 3 ^ (m - 2)) + 1
                  = (2 * (j.val / 3) + 1) + (2 * s) * 3 ^ (m - 2) := by ring
                _ = (3 ^ (m - 2) * q0 + rem) + (2 * s) * 3 ^ (m - 2) := by rw [hdm]
                _ = (q0 + 2 * s) * 3 ^ (m - 2) + rem := by ring
                _ = (3 * t + u.val) * 3 ^ (m - 2) + rem := by rw [hqt]
                _ = (3 * 3 ^ (m - 2)) * t + (rem + u.val * 3 ^ (m - 2)) := by ring
                _ = 3 ^ (m - 1) * t + (rem + u.val * 3 ^ (m - 2)) := by rw [hpow3]
            have hlt_rhs : rem + u.val * 3 ^ (m - 2) < 3 ^ (m - 1) := by
              have hu2 : u.val * 3 ^ (m - 2) ≤ 2 * 3 ^ (m - 2) :=
                Nat.mul_le_mul_right _ (by have := u.isLt; omega)
              have : rem < 3 ^ (m - 2) := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3) (n := m - 2))
              omega
            rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rhs]
          have hhit := heq_s s hs_lt
          have hc'_eq : c' ⟨r3 (m + 1) (j.val + s * 3 ^ (m - 1)), by
              have := r3_lt (m + 1) (j.val + s * 3 ^ (m - 1)); omega⟩ =
              liftMin3 hm_ge2 c' ⟨r3 m j.val, r3_lt m j.val⟩ := by
            rw [hu_eq]; congr 1; exact Fin.ext hr3_hit
          rw [hc'_eq] at hhit
          exact le_of_eq hhit
      have hc'_zero := ih hm_ge2 c' (fun j => hc_nn _) hc'_le
      intro i
      rw [hc_mod i]
      exact hc'_zero _

end HardCeilingBarrier

end
