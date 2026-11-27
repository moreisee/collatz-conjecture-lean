module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.KrasikovTaoDuality
public import Collatz.SyracuseMeasureLpPhaseTransition
public import Collatz.Wall1LaplaceAndBarriers

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wirsching (1998) Predecessor Tree, Exact `(a, b)`-Counting Function `e(a, b, n)`, Pascal Conservation, & Exact Wirsching–Tao Identity

This standalone module formalizes Günther Wirsching's (1998, Springer LNM 1681) exact predecessor-tree
counting theory for the compressed Collatz map and establishes the exact algebraic identification
linking Wirsching's predecessor generating function `W_b` to Terence Tao's (2019/2022) `3`-adic
Syracuse measure `syrMeasure b`, transferring our complete `L^p(ℤ_3)` phase transition (`p_c = 2`)
and exponential `-1` hot-spot blowup directly to Wirsching predecessor densities.

All results are proved 100% unconditionally using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`), with completely elementary finite combinatorics
and finite analysis:

1. **§1 Exact Compressed Backward Tree & `0 mod 3` Dead-End Spine**:
   - `wirschingPredSet k n : Finset ℕ` with exact membership `mem_wirschingPredSet_iff`
     (`m ∈ wirschingPredSet k n ↔ 1 ≤ m ∧ compIter k m = n`), exact Collatz equivalence
     `collatzConjecture_iff_mem_wirschingPredSet_one`, and the **`0 mod 3` Dead-End Spine Theorem**
     `wirschingPredSet_mod3_zero` (`3 ∣ n → wirschingPredSet k n = {2 ^ k * n}`).
2. **§2 Wirsching's Exact `(a, b)`-Predecessor Function `wirschingE a b n` & `3^b`-Periodicity**:
   - `wirschingE a b n := ((wirschingPredSet (a + b) n).filter (fun m => compOddCount (a + b) m = b)).card`.
   - Exact Wirsching recurrence (`wirschingE_zero_right`, `wirschingE_zero_succ`, `wirschingE_succ_succ`),
     `wirschingE_mod3_zero`, `wirschingPredSet_card_eq_sum_wirschingE`, and **Wirsching's `3^b`-Periodicity
     Theorem** `wirschingE_mod_three_pow` + canonical table `wirschingEMod a b (r : Fin (3 ^ b))`.
3. **§3 Exact Pascal Conservation Law & `(4/3)^k` Average Predecessor Growth (Wirsching 1998 Thm 3.3)**:
   - **`sum_wirschingEMod_eq_choose`**: `∑ r : Fin (3 ^ b), wirschingEMod a b r = Nat.choose (a + b) b`.
   - **`avg_wirschingPredSet_card_exact`**: exact Haar average of `(wirschingPredSet k n).card` over a
     full period `n ∈ {1, ..., 3^k}` is **`(4 / 3 : ℝ) ^ k`** identically!
   - Exact extremal residue evaluations at `a = 0` (`wirschingEMod_zero_eq_ite_last`: unique `1` at `3^b - 1`).
4. **§4 The Exact Wirsching–Tao Identity (`W_b(r) = 2^{b + 1} · syrMeasure b r`)**:
   - Finite `A`-truncated Wirsching predecessor generating function `wirschingWTrunc A b r`
     and exact closed-form `wirschingW b r`.
   - **`wirschingW_linear_system`** & **`wirschingW_unique`** (maximum-principle uniqueness),
     **`wirschingW_eq_syrMeasure`** (`wirschingW b r = 2^(b + 1) * syrMeasure b r` for ALL `b ≥ 1`, ALL `r`),
     **`wirschingW_eq_taoDensity`**, **`wirschingW_mod3_zero`**, **`wirschingW_mod3_one_half`**,
     exact conservation sum **`sum_wirschingW_eq`** (`= 2^(b + 1)`), and elementary convergence
     **`tendsto_wirschingWTrunc`** (`wirschingWTrunc A b r → wirschingW b r` as `A → ∞`).
5. **§5 Transfer of Tao `L^p(ℤ_3)` Phase Transition (`p_c = 2`) & `-1` Hot-Spot Blowup to Wirsching Densities**:
   - `wirschingNormW b i = taoDensity b i`, transferring **`wirschingNormW_Lp_bounded_iff`** (`↔ p < 2`),
     **`wirschingNormW_L2_two_sided_poly`** (`1 + c₁ (b - 1) ≤ E[·^2] ≤ 396 b^4`),
     **`wirschingNormW_Lp_exp_blowup`** (`p > 2`), and **`wirschingW_hotspot_lower`**
     (`wirschingW b ⟨3^b - 1, _⟩ ≥ 8 / 3` while the Haar average decays exponentially as `2 * (2 / 3)^b`).
-/

@[expose] public section

open scoped BigOperators

/-!
## §1. Exact Compressed Backward Tree & `0 mod 3` Dead-End Spine
-/

section CompressedBackwardTree

/-- One-step compressed Collatz backward expansion of a `Finset ℕ`:
every `m` lifts to `2 * m`, and whenever `m % 3 = 2`, also to the odd predecessor `(2 * m - 1) / 3`. -/
def wirschingPredStep (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun m => if m % 3 = 2 then {2 * m, (2 * m - 1) / 3} else {2 * m})

/-- Exact `k`-step compressed Collatz predecessor set rooted at `n`:
for `n ≥ 1`, `wirschingPredSet k n = {m ≥ 1 | compIter k m = n}`. -/
def wirschingPredSet : ℕ → ℕ → Finset ℕ
  | 0, n => {n}
  | k + 1, n => wirschingPredStep (wirschingPredSet k n)

theorem wirschingPredSet_zero (n : ℕ) : wirschingPredSet 0 n = {n} := rfl

theorem wirschingPredSet_succ (k n : ℕ) :
    wirschingPredSet (k + 1) n = wirschingPredStep (wirschingPredSet k n) := rfl

/-- Exact one-step inverse characterization of `compStep` on positive integers. -/
private theorem compStep_eq_iff_pred {x m : ℕ} (hm : 1 ≤ m) :
    (1 ≤ x ∧ compStep x = m) ↔ (x = 2 * m ∨ (m % 3 = 2 ∧ x = (2 * m - 1) / 3)) := by
  constructor
  · rintro ⟨hx, hstep⟩
    unfold compStep at hstep
    by_cases hev : x % 2 = 0
    · simp only [hev, ↓reduceIte] at hstep
      left; omega
    · simp only [hev, ↓reduceIte] at hstep
      right
      have h2m : 2 * m = 3 * x + 1 := by omega
      exact ⟨by omega, by omega⟩
  · rintro (rfl | ⟨hmod, rfl⟩)
    · refine ⟨by omega, ?_⟩
      unfold compStep
      have : (2 * m) % 2 = 0 := by omega
      simp [this]
    · have hm2 : 2 ≤ m := by omega
      have hodd : ((2 * m - 1) / 3) % 2 = 1 := by omega
      have hge1 : 1 ≤ (2 * m - 1) / 3 := by omega
      refine ⟨hge1, ?_⟩
      unfold compStep
      simp only [show ¬ ((2 * m - 1) / 3) % 2 = 0 by omega, ↓reduceIte]
      omega

/-- **Theorem 1.1 (Exact Membership in `wirschingPredSet k n`)**:
for every `k : ℕ`, `n ≥ 1`, and `x : ℕ`,
`x ∈ wirschingPredSet k n ↔ 1 ≤ x ∧ compIter k x = n`. -/
theorem mem_wirschingPredSet_iff (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    x ∈ wirschingPredSet k n ↔ 1 ≤ x ∧ compIter k x = n := by
  induction k generalizing x with
  | zero =>
    simp only [wirschingPredSet_zero, Finset.mem_singleton, compIter_zero]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  | succ k ih =>
    rw [wirschingPredSet_succ, wirschingPredStep, Finset.mem_biUnion]
    constructor
    · rintro ⟨m, hm_mem, hx_mem⟩
      have hm := (ih m).mp hm_mem
      have hpred : x = 2 * m ∨ (m % 3 = 2 ∧ x = (2 * m - 1) / 3) := by
        split_ifs at hx_mem with h3
        · rcases Finset.mem_insert.mp hx_mem with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h3, Finset.mem_singleton.mp h2⟩
        · exact Or.inl (Finset.mem_singleton.mp hx_mem)
      have hx := (compStep_eq_iff_pred hm.1).mpr hpred
      rw [compIter_succ, hx.2]
      exact ⟨hx.1, hm.2⟩
    · rintro ⟨hx, hiter⟩
      rw [compIter_succ] at hiter
      have hcs_pos : 1 ≤ compStep x := by
        unfold compStep; split_ifs <;> omega
      have hmem_cs : compStep x ∈ wirschingPredSet k n := (ih (compStep x)).mpr ⟨hcs_pos, hiter⟩
      refine ⟨compStep x, hmem_cs, ?_⟩
      rcases (compStep_eq_iff_pred hcs_pos).mp ⟨hx, rfl⟩ with h1 | ⟨hmod, h2⟩
      · split_ifs
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · exact Finset.mem_singleton.mpr h1
      · simp only [hmod, ↓reduceIte]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h2)

/-- Exact Collatz conjecture reformulation via the compressed predecessor tree rooted at `1`. -/
theorem collatzConjecture_iff_mem_wirschingPredSet_one :
    CollatzConjecture ↔ ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m ∈ wirschingPredSet k 1 := by
  rw [collatzConjecture_iff_compConjecture]
  constructor
  · intro h m hm
    rcases h m (by omega) with ⟨k, hk⟩
    exact ⟨k, (mem_wirschingPredSet_iff k le_rfl m).mpr ⟨hm, hk⟩⟩
  · intro h m hm
    rcases h m (by omega) with ⟨k, hk⟩
    exact ⟨k, ((mem_wirschingPredSet_iff k le_rfl m).mp hk).2⟩

/-- **Theorem 1.2 (Exact `0 mod 3` Dead-End Spine Theorem)**:
for EVERY `n ≥ 1` with `3 ∣ n` and EVERY `k : ℕ`, `wirschingPredSet k n = {2 ^ k * n}`
(multiples of `3` NEVER have odd predecessors at any depth!). -/
theorem wirschingPredSet_mod3_zero (k : ℕ) {n : ℕ} (h3 : 3 ∣ n) :
    wirschingPredSet k n = {2 ^ k * n} := by
  induction k with
  | zero => simp [wirschingPredSet_zero]
  | succ k ih =>
    rw [wirschingPredSet_succ, ih, wirschingPredStep, Finset.singleton_biUnion]
    have hmod : (2 ^ k * n) % 3 = 0 := by
      rcases h3 with ⟨q, rfl⟩
      have : 2 ^ k * (3 * q) = 3 * (2 ^ k * q) := by ring
      omega
    simp only [show ¬ (2 ^ k * n) % 3 = 2 by omega, ↓reduceIte]
    congr 1; rw [pow_succ']; ring

/-- Exact top-down (last-step) decomposition of `wirschingPredSet (k + 1) n` into disjoint even/odd
last-step predecessor subtrees. -/
theorem wirschingPredSet_succ_top (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    wirschingPredSet (k + 1) n =
      wirschingPredSet k (2 * n) ∪
        (if n % 3 = 2 then wirschingPredSet k ((2 * n - 1) / 3) else ∅) ∧
    Disjoint (wirschingPredSet k (2 * n))
      (if n % 3 = 2 then wirschingPredSet k ((2 * n - 1) / 3) else ∅) := by
  constructor
  · ext x
    rw [mem_wirschingPredSet_iff (k + 1) hn, Finset.mem_union]
    rw [mem_wirschingPredSet_iff k (by omega : 1 ≤ 2 * n)]
    constructor
    · rintro ⟨hx, hiter⟩
      rw [compIter_succ'] at hiter
      have hcs_pos : 1 ≤ compIter k x := by
        by_contra h0
        have hz : compIter k x = 0 := by omega
        rw [hz] at hiter
        have : compStep 0 = 0 := by decide
        omega
      rcases (compStep_eq_iff_pred hn).mp ⟨hcs_pos, hiter⟩ with h1 | ⟨hmod, h2⟩
      · exact Or.inl ⟨hx, h1⟩
      · right
        simp only [hmod, ↓reduceIte]
        exact (mem_wirschingPredSet_iff k (by omega) x).mpr ⟨hx, h2⟩
    · rintro (⟨hx, h1⟩ | h2)
      · refine ⟨hx, ?_⟩
        rw [compIter_succ', h1]
        exact ((compStep_eq_iff_pred hn).mpr (Or.inl rfl)).2
      · split_ifs at h2 with hmod
        · have hm := (mem_wirschingPredSet_iff k (by omega) x).mp h2
          refine ⟨hm.1, ?_⟩
          rw [compIter_succ', hm.2]
          exact ((compStep_eq_iff_pred hn).mpr (Or.inr ⟨hmod, rfl⟩)).2
        · exact absurd h2 (Finset.notMem_empty x)
  · rw [Finset.disjoint_left]
    intro x h1 h2
    split_ifs at h2 with hmod
    · have hm1 := (mem_wirschingPredSet_iff k (by omega) x).mp h1
      have hm2 := (mem_wirschingPredSet_iff k (by omega) x).mp h2
      have heq : 2 * n = (2 * n - 1) / 3 := hm1.2.symm.trans hm2.2
      omega
    · exact Finset.notMem_empty x h2

end CompressedBackwardTree

/-!
## §2. Wirsching's Exact `(a, b)`-Predecessor Function `wirschingE a b n` & `3^b`-Periodicity
-/

section WirschingCountingFunction

/-- Right-step recursion for `compOddCount`:
`compOddCount (k + 1) x = compOddCount k x + (if compIter k x % 2 = 0 then 0 else 1)`. -/
private theorem compOddCount_succ' (k x : ℕ) :
    compOddCount (k + 1) x = compOddCount k x + (if compIter k x % 2 = 0 then 0 else 1) := by
  induction k generalizing x with
  | zero =>
    simp [compOddCount, compIter_zero]
    rfl
  | succ k ih =>
    have h1 : compOddCount (k + 1 + 1) x =
        (if x % 2 = 0 then 0 else 1) + compOddCount (k + 1) (compStep x) := rfl
    have h2 : compOddCount (k + 1) x =
        (if x % 2 = 0 then 0 else 1) + compOddCount k (compStep x) := rfl
    rw [h1, ih (compStep x), h2, compIter_succ]
    omega

/-- **Wirsching's (1998) Exact `(a, b)`-Predecessor Counting Function `e(a, b, n)`**:
the exact number of positive integers `m` reaching `n` in `a + b` compressed Collatz steps
with exactly `a` even (halving) steps and `b` odd (`(3x+1)/2`) steps. -/
def wirschingE (a b n : ℕ) : ℕ :=
  ((wirschingPredSet (a + b) n).filter (fun m => compOddCount (a + b) m = b)).card

/-- Total `k`-step predecessor count decomposes into Wirsching's `(k - b, b)` counts. -/
theorem wirschingPredSet_card_eq_sum_wirschingE (k n : ℕ) :
    (wirschingPredSet k n).card = ∑ b ∈ Finset.range (k + 1), wirschingE (k - b) b n := by
  have hle : ∀ m ∈ wirschingPredSet k n, compOddCount k m ∈ Finset.range (k + 1) := by
    intro m _
    rw [Finset.mem_range]
    have hbd : ∀ t x : ℕ, compOddCount t x ≤ t := by
      intro t
      induction t with
      | zero => intro _; simp [compOddCount]
      | succ t iht =>
        intro x; unfold compOddCount; split_ifs <;> have := iht (compStep x) <;> omega
    have := hbd k m
    omega
  have hflt : (wirschingPredSet k n).filter (fun m => compOddCount k m ∈ Finset.range (k + 1)) =
      wirschingPredSet k n :=
    Finset.filter_true_of_mem hle
  rw [← hflt, ← Finset.sum_card_fiberwise_eq_card_filter]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  have hbk : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  unfold wirschingE
  have hsub : k - b + b = k := Nat.sub_add_cancel hbk
  rw [hsub]

/-- Base case `b = 0`: `wirschingE a 0 n = 1` for every `n ≥ 1` (unique `2^a * n` path). -/
theorem wirschingE_zero_right (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    wirschingE a 0 n = 1 := by
  unfold wirschingE
  simp only [add_zero]
  have heq : (wirschingPredSet a n).filter (fun m => compOddCount a m = 0) = {2 ^ a * n} := by
    ext m
    simp only [Finset.mem_filter, mem_wirschingPredSet_iff a hn, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hm, hiter⟩, hodd0⟩
      have h2a : ∀ t x : ℕ, compOddCount t x = 0 → x = 2 ^ t * compIter t x := by
        intro t
        induction t with
        | zero => intro x _; simp [compIter_zero]
        | succ t iht =>
          intro x h0
          unfold compOddCount at h0
          have hev : x % 2 = 0 := by split_ifs at h0 with h <;> omega
          simp only [hev, ↓reduceIte, zero_add] at h0
          have hstep : compStep x = x / 2 := by unfold compStep; simp [hev]
          have hih := iht (compStep x) h0
          rw [compIter_succ, pow_succ', mul_assoc, ← hih, hstep]
          omega
      rw [h2a a m hodd0, hiter]
    · rintro rfl
      have hzero : ∀ t x : ℕ, compOddCount t (2 ^ t * x) = 0 ∧ compIter t (2 ^ t * x) = x := by
        intro t
        induction t with
        | zero => intro x; simp [compOddCount, compIter_zero]
        | succ t iht =>
          intro x
          have hev : (2 ^ (t + 1) * x) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
          have hstep : compStep (2 ^ (t + 1) * x) = 2 ^ t * x := by
            unfold compStep
            simp only [hev, ↓reduceIte]
            rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
          constructor
          · unfold compOddCount; simp only [hev, ↓reduceIte, zero_add]; rw [hstep]; exact (iht x).1
          · rw [compIter_succ, hstep]; exact (iht x).2
      refine ⟨⟨?_, (hzero a n).2⟩, (hzero a n).1⟩
      exact Nat.mul_pos (Nat.pow_pos (by decide)) hn
  rw [heq, Finset.card_singleton]

/-- General top-down step decomposition of `wirschingE` when `k = a + b ≥ 1`. -/
private theorem wirschingE_step_decomp (a b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((wirschingPredSet (a + b + 1) n).filter (fun m => compOddCount (a + b + 1) m = b + 1)).card =
      ((wirschingPredSet (a + b) (2 * n)).filter (fun m => compOddCount (a + b) m = b + 1)).card +
      (if n % 3 = 2 then
        ((wirschingPredSet (a + b) ((2 * n - 1) / 3)).filter (fun m => compOddCount (a + b) m = b)).card
      else 0) := by
  have htop := wirschingPredSet_succ_top (a + b) hn
  rw [htop.1, Finset.filter_union,
      Finset.card_union_of_disjoint (htop.2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  · refine congrArg Finset.card (Finset.filter_congr (fun m hm => ?_))
    have hiter := ((mem_wirschingPredSet_iff (a + b) (by omega) m).mp hm).2
    rw [compOddCount_succ', hiter]
    have hev : (2 * n) % 2 = 0 := by omega
    simp [hev]
  · split_ifs with hmod
    · refine congrArg Finset.card (Finset.filter_congr (fun m hm => ?_))
      have hiter := ((mem_wirschingPredSet_iff (a + b) (by omega) m).mp hm).2
      rw [compOddCount_succ', hiter]
      have hodd : ((2 * n - 1) / 3) % 2 = 1 := by omega
      simp only [show ¬ ((2 * n - 1) / 3) % 2 = 0 by omega, ↓reduceIte]
      omega
    · simp

/-- Exact Wirsching recursion at `a = 0, b + 1`:
`wirschingE 0 (b + 1) n = if n % 3 = 2 then wirschingE 0 b ((2 * n - 1) / 3) else 0`. -/
theorem wirschingE_zero_succ (b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    wirschingE 0 (b + 1) n =
      if n % 3 = 2 then wirschingE 0 b ((2 * n - 1) / 3) else 0 := by
  unfold wirschingE
  simp only [zero_add]
  have h := wirschingE_step_decomp 0 b hn
  simp only [zero_add] at h
  have hzero : ((wirschingPredSet b (2 * n)).filter (fun m => compOddCount b m = b + 1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _
    have hbd : ∀ t x : ℕ, compOddCount t x ≤ t := by
      intro t
      induction t with
      | zero => intro _; simp [compOddCount]
      | succ t iht => intro x; unfold compOddCount; split_ifs <;> have := iht (compStep x) <;> omega
    have := hbd b m
    omega
  rw [h, hzero, zero_add]

/-- **Theorem 2.1 (Wirsching's 1998 Fundamental Recurrence for `e(a, b, n)`)**:
for ALL `a, b : ℕ` and ALL `n ≥ 1`,
`wirschingE (a + 1) (b + 1) n = wirschingE a (b + 1) (2 * n) + if n % 3 = 2 then wirschingE (a + 1) b ((2 * n - 1) / 3) else 0`. -/
theorem wirschingE_succ_succ (a b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    wirschingE (a + 1) (b + 1) n =
      wirschingE a (b + 1) (2 * n) +
        if n % 3 = 2 then wirschingE (a + 1) b ((2 * n - 1) / 3) else 0 := by
  unfold wirschingE
  have h := wirschingE_step_decomp (a + 1) b hn
  have h1 : a + 1 + (b + 1) = a + 1 + b + 1 := by omega
  have h2 : a + (b + 1) = a + 1 + b := by omega
  rw [h1, h2]
  exact h

/-- `wirschingE a b n = 0` whenever `3 ∣ n` and `1 ≤ b` (`0 mod 3` dead-end vanishing). -/
theorem wirschingE_mod3_zero (a : ℕ) {b n : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (h3 : 3 ∣ n) :
    wirschingE a b n = 0 := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  induction a generalizing n with
  | zero =>
    rw [wirschingE_zero_succ b' hn]
    have : ¬ n % 3 = 2 := by rcases h3 with ⟨q, rfl⟩; omega
    simp [this]
  | succ a ih =>
    rw [wirschingE_succ_succ a b' hn]
    have hnot2 : ¬ n % 3 = 2 := by rcases h3 with ⟨q, rfl⟩; omega
    simp only [hnot2, ↓reduceIte, add_zero]
    exact ih (by omega) (dvd_mul_of_dvd_right h3 2)

/-- Helper: congruence `n₁ ≡ n₂ [MOD 3^(b+1)]` with `n₁ % 3 = 2` descends to
`(2 * n₁ - 1) / 3 ≡ (2 * n₂ - 1) / 3 [MOD 3^b]`. -/
private theorem oddPred_mod_three_pow (b : ℕ) {n₁ n₂ : ℕ}
    (hmod : n₁ ≡ n₂ [MOD 3 ^ (b + 1)]) (h2 : n₁ % 3 = 2) :
    (2 * n₁ - 1) / 3 ≡ (2 * n₂ - 1) / 3 [MOD 3 ^ b] := by
  have h3dvd : 3 ∣ 3 ^ (b + 1) := dvd_pow_self 3 (by omega)
  have hmod3 : n₁ % 3 = n₂ % 3 := hmod.of_dvd h3dvd
  have hn1_pos : 1 ≤ n₁ := by omega
  have hn2_pos : 1 ≤ n₂ := by omega
  have hm1 : 3 * ((2 * n₁ - 1) / 3) + 1 = 2 * n₁ := by omega
  have hm2 : 3 * ((2 * n₂ - 1) / 3) + 1 = 2 * n₂ := by omega
  have h2mod : 3 * ((2 * n₁ - 1) / 3) + 1 ≡ 3 * ((2 * n₂ - 1) / 3) + 1 [MOD 3 ^ (b + 1)] := by
    rw [hm1, hm2]; exact hmod.mul_left 2
  have h3mod : 3 * ((2 * n₁ - 1) / 3) ≡ 3 * ((2 * n₂ - 1) / 3) [MOD 3 * 3 ^ b] := by
    rw [← pow_succ' 3 b]
    exact Nat.ModEq.add_right_cancel' 1 h2mod
  change (3 * ((2 * n₁ - 1) / 3)) % (3 * 3 ^ b) = (3 * ((2 * n₂ - 1) / 3)) % (3 * 3 ^ b) at h3mod
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h3mod
  change ((2 * n₁ - 1) / 3) % 3 ^ b = ((2 * n₂ - 1) / 3) % 3 ^ b
  omega

/-- **Theorem 2.2 (Wirsching's Exact `3^b`-Periodicity Theorem)**:
for ALL `a, b : ℕ` and ALL `n₁, n₂ ≥ 1` with `n₁ ≡ n₂ [MOD 3 ^ b]`,
`wirschingE a b n₁ = wirschingE a b n₂`. -/
theorem wirschingE_mod_three_pow (a b : ℕ) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hmod : n₁ ≡ n₂ [MOD 3 ^ b]) :
    wirschingE a b n₁ = wirschingE a b n₂ := by
  induction b generalizing a n₁ n₂ with
  | zero =>
    rw [wirschingE_zero_right a hn₁, wirschingE_zero_right a hn₂]
  | succ b ihb =>
    induction a generalizing n₁ n₂ with
    | zero =>
      rw [wirschingE_zero_succ b hn₁, wirschingE_zero_succ b hn₂]
      have h3dvd : 3 ∣ 3 ^ (b + 1) := dvd_pow_self 3 (by omega)
      have hmod3 : n₁ % 3 = n₂ % 3 := hmod.of_dvd h3dvd
      rw [hmod3]
      split_ifs with h2
      · exact ihb 0 (by omega) (by omega) (oddPred_mod_three_pow b hmod (by omega))
      · rfl
    | succ a iha =>
      rw [wirschingE_succ_succ a b hn₁, wirschingE_succ_succ a b hn₂]
      have h3dvd : 3 ∣ 3 ^ (b + 1) := dvd_pow_self 3 (by omega)
      have hmod3 : n₁ % 3 = n₂ % 3 := hmod.of_dvd h3dvd
      have h2mod : 2 * n₁ ≡ 2 * n₂ [MOD 3 ^ (b + 1)] := hmod.mul_left 2
      have hterm1 : wirschingE a (b + 1) (2 * n₁) = wirschingE a (b + 1) (2 * n₂) :=
        iha (by omega) (by omega) h2mod
      rw [hterm1, hmod3]
      congr 1
      split_ifs with h2
      · exact ihb (a + 1) (by omega) (by omega) (oddPred_mod_three_pow b hmod (by omega))
      · rfl

/-- Canonical `3^b`-periodic Wirsching residue table `wirschingEMod a b (r : Fin (3 ^ b))`
(evaluating `wirschingE a b` at the positive representative `r.val + 3 ^ b ≥ 1`). -/
def wirschingEMod (a b : ℕ) (r : Fin (3 ^ b)) : ℕ :=
  wirschingE a b (r.val + 3 ^ b)

theorem wirschingE_eq_wirschingEMod (a b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    wirschingE a b n = wirschingEMod a b ⟨n % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
  unfold wirschingEMod
  apply wirschingE_mod_three_pow a b hn (by have := Nat.pow_pos (a := 3) (n := b) (by decide); omega)
  change n % 3 ^ b = (n % 3 ^ b + 3 ^ b) % 3 ^ b
  rw [Nat.add_mod_right, Nat.mod_mod]

/-- Helper: multiplication by `2` as an explicit bijection on `Fin (3 ^ b)`. -/
def mul2ModEquiv (b : ℕ) : Fin (3 ^ b) ≃ Fin (3 ^ b) where
  toFun r := ⟨(2 * r.val) % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  invFun r := ⟨((3 ^ b + 1) / 2 * r.val) % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  left_inv r := by
    ext; dsimp only
    have hodd : 3 ^ b % 2 = 1 := by
      have : Odd (3 ^ b) := Odd.pow (by decide)
      exact Nat.odd_iff.mp this
    have h2inv : 2 * ((3 ^ b + 1) / 2) = 3 ^ b + 1 := by omega
    rw [Nat.mul_mod_mod]
    have hmul : (3 ^ b + 1) / 2 * (2 * r.val) = r.val + (r.val * 3 ^ b) := by
      have : (3 ^ b + 1) / 2 * (2 * r.val) = (2 * ((3 ^ b + 1) / 2)) * r.val := by ring
      rw [this, h2inv]; ring
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  right_inv r := by
    ext; dsimp only
    have hodd : 3 ^ b % 2 = 1 := by
      have : Odd (3 ^ b) := Odd.pow (by decide)
      exact Nat.odd_iff.mp this
    have h2inv : 2 * ((3 ^ b + 1) / 2) = 3 ^ b + 1 := by omega
    rw [Nat.mul_mod_mod]
    have hmul : 2 * ((3 ^ b + 1) / 2 * r.val) = r.val + (r.val * 3 ^ b) := by
      have : 2 * ((3 ^ b + 1) / 2 * r.val) = (2 * ((3 ^ b + 1) / 2)) * r.val := by ring
      rw [this, h2inv]; ring
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]

/-- Predecessor-branch map `r ↦ ((2 * r - 1) / 3) mod 3^b` for `r : Fin (3^(b+1))` with `r % 3 = 2`. -/
def wirschingOddPredMod (b : ℕ) (r : Fin (3 ^ (b + 1))) : Fin (3 ^ b) :=
  ⟨((2 * (r.val + 3 ^ (b + 1)) - 1) / 3) % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem wirschingEMod_zero_right (a : ℕ) (r : Fin (3 ^ 0)) :
    wirschingEMod a 0 r = 1 :=
  wirschingE_zero_right a (by simp)

theorem wirschingEMod_zero_succ (b : ℕ) (r : Fin (3 ^ (b + 1))) :
    wirschingEMod 0 (b + 1) r =
      if r.val % 3 = 2 then wirschingEMod 0 b (wirschingOddPredMod b r) else 0 := by
  unfold wirschingEMod
  have hpos : 1 ≤ r.val + 3 ^ (b + 1) := by have := Nat.pow_pos (a := 3) (n := b + 1) (by decide); omega
  rw [wirschingE_zero_succ b hpos]
  have hmod3 : (r.val + 3 ^ (b + 1)) % 3 = r.val % 3 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega)), add_zero, Nat.mod_mod]
  rw [hmod3]
  split_ifs with h2
  · have hpos2 : 1 ≤ (2 * (r.val + 3 ^ (b + 1)) - 1) / 3 := by
      have h3p : 3 ≤ 3 ^ (b + 1) := by
        calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact wirschingE_eq_wirschingEMod 0 b hpos2
  · rfl

theorem wirschingEMod_succ_succ (a b : ℕ) (r : Fin (3 ^ (b + 1))) :
    wirschingEMod (a + 1) (b + 1) r =
      wirschingEMod a (b + 1) (mul2ModEquiv (b + 1) r) +
        if r.val % 3 = 2 then wirschingEMod (a + 1) b (wirschingOddPredMod b r) else 0 := by
  unfold wirschingEMod
  have hpos : 1 ≤ r.val + 3 ^ (b + 1) := by have := Nat.pow_pos (a := 3) (n := b + 1) (by decide); omega
  rw [wirschingE_succ_succ a b hpos]
  have hmod3 : (r.val + 3 ^ (b + 1)) % 3 = r.val % 3 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega)), add_zero, Nat.mod_mod]
  rw [hmod3]
  congr 1
  · rw [wirschingE_eq_wirschingEMod a (b + 1) (by omega)]
    congr 1; ext; dsimp only [mul2ModEquiv, Equiv.coe_fn_mk]
    rw [mul_add, show 2 * 3 ^ (b + 1) = 3 ^ (b + 1) * 2 by ring, Nat.add_mul_mod_self_left]
  · split_ifs with h2
    · have hpos2 : 1 ≤ (2 * (r.val + 3 ^ (b + 1)) - 1) / 3 := by
        have h3p : 3 ≤ 3 ^ (b + 1) := by
          calc 3 = 3 ^ 1 := (pow_one 3).symm
            _ ≤ 3 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact wirschingE_eq_wirschingEMod (a + 1) b hpos2
    · rfl

theorem wirschingEMod_mod3_zero (a b : ℕ) {r : Fin (3 ^ (b + 1))} (h3 : r.val % 3 = 0) :
    wirschingEMod a (b + 1) r = 0 := by
  unfold wirschingEMod
  have hpos : 1 ≤ r.val + 3 ^ (b + 1) := by have := Nat.pow_pos (a := 3) (n := b + 1) (by decide); omega
  have hdvd : 3 ∣ r.val + 3 ^ (b + 1) := by
    have h3p : 3 ∣ 3 ^ (b + 1) := dvd_pow_self 3 (by omega)
    have h3r : 3 ∣ r.val := Nat.dvd_of_mod_eq_zero h3
    exact dvd_add h3r h3p
  exact wirschingE_mod3_zero a (by omega) hpos hdvd

end WirschingCountingFunction

/-!
## §3. Exact Pascal Conservation Law & `(4 / 3)^k` Average Predecessor Growth (Wirsching 1998 Thm 3.3)
-/

section PascalConservationAndAverageGrowth

/-- Helper: summing `f (wirschingOddPredMod b r)` over `{r : Fin (3^(b+1)) | r % 3 = 2}` equals
`∑ s : Fin (3^b), f s` (since `i ↦ (2 * i + 1) mod 3^b` is an exact bijection on `Fin (3^b)`). -/
private theorem sum_wirschingOddPredMod {α : Type*} [AddCommMonoid α] (b : ℕ)
    (f : Fin (3 ^ b) → α) :
    ∑ r : Fin (3 ^ (b + 1)), (if r.val % 3 = 2 then f (wirschingOddPredMod b r) else 0) =
      ∑ s : Fin (3 ^ b), f s := by
  have hpow : 3 * 3 ^ b = 3 ^ (b + 1) := (pow_succ' 3 b).symm
  let e3 : Fin (3 ^ b) × Fin 3 ≃ Fin (3 ^ (b + 1)) :=
    { toFun := fun p => ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun r => (⟨r.val / 3, by have := r.isLt; omega⟩, ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun p => by ext <;> dsimp <;> have := p.2.isLt <;> omega
      right_inv := fun r => by ext; dsimp; omega }
  rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
  have hinner : ∀ i : Fin (3 ^ b),
      (∑ t : Fin 3, if (e3 (i, t)).val % 3 = 2 then f (wirschingOddPredMod b (e3 (i, t))) else 0) =
        f ⟨(2 * i.val + 1) % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
    intro i
    rw [Fin.sum_univ_three]
    have hm0 : (3 * i.val + 0) % 3 = 0 := by omega
    have hm1 : (3 * i.val + 1) % 3 = 1 := by omega
    have hm2 : (3 * i.val + 2) % 3 = 2 := by omega
    have he0 : (e3 (i, 0)).val = 3 * i.val + 0 := rfl
    have he1 : (e3 (i, 1)).val = 3 * i.val + 1 := rfl
    have he2 : (e3 (i, 2)).val = 3 * i.val + 2 := rfl
    rw [he0, he1, he2, hm0, hm1, hm2]
    have h02 : (0 : ℕ) ≠ 2 := by decide
    have h12 : (1 : ℕ) ≠ 2 := by decide
    simp only [h02, h12, ↓reduceIte, zero_add]
    congr 1; ext; dsimp only [wirschingOddPredMod]
    rw [he2]
    have hdiv : (2 * (3 * i.val + 2 + 3 ^ (b + 1)) - 1) / 3 = 2 * i.val + 1 + 2 * 3 ^ b := by
      have : 2 * (3 * i.val + 2 + 3 ^ (b + 1)) - 1 = 3 * (2 * i.val + 1 + 2 * 3 ^ b) := by
        rw [← hpow]; omega
      omega
    rw [hdiv, show 2 * 3 ^ b = 3 ^ b * 2 by ring, Nat.add_mul_mod_self_left]
  simp_rw [hinner]
  let eShift : Fin (3 ^ b) ≃ Fin (3 ^ b) :=
    (mul2ModEquiv b).trans
      { toFun := fun s => ⟨(s.val + 1) % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        invFun := fun s => ⟨(s.val + (3 ^ b - 1)) % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        left_inv := fun s => by
          ext; dsimp only
          have hpos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
          rw [Nat.mod_add_mod, show s.val + 1 + (3 ^ b - 1) = s.val + 3 ^ b by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
        right_inv := fun s => by
          ext; dsimp only
          have hpos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
          rw [Nat.mod_add_mod, show s.val + (3 ^ b - 1) + 1 = s.val + 3 ^ b by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt] }
  have heq : ∀ i : Fin (3 ^ b),
      (⟨(2 * i.val + 1) % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ b)) = eShift i := by
    intro i; ext; dsimp only [eShift, mul2ModEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [Nat.mod_add_mod]
  simp_rw [heq]
  exact Equiv.sum_comp eShift f

/-- **Theorem 3.1 (Wirsching 1998 Exact Pascal Conservation Law)**:
for ALL `a, b : ℕ`,
`∑ r : Fin (3 ^ b), wirschingEMod a b r = Nat.choose (a + b) b`. -/
theorem sum_wirschingEMod_eq_choose (a b : ℕ) :
    ∑ r : Fin (3 ^ b), wirschingEMod a b r = Nat.choose (a + b) b := by
  induction b generalizing a with
  | zero =>
    simp [wirschingEMod_zero_right]
  | succ b ihb =>
    induction a with
    | zero =>
      simp_rw [wirschingEMod_zero_succ]
      rw [sum_wirschingOddPredMod b (wirschingEMod 0 b), ihb 0]
      simp
    | succ a iha =>
      simp_rw [wirschingEMod_succ_succ]
      rw [Finset.sum_add_distrib, Equiv.sum_comp (mul2ModEquiv (b + 1)) (wirschingEMod a (b + 1)),
          sum_wirschingOddPredMod b (wirschingEMod (a + 1) b), iha, ihb (a + 1)]
      have h1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
      have h2 : a + (b + 1) = a + b + 1 := by omega
      have h3 : a + 1 + b = a + b + 1 := by omega
      rw [h1, h2, h3]
      rw [Nat.choose_succ_succ (a + b + 1) b, add_comm]

/-- Exact hot-spot characterization at `a = 0`:
`wirschingEMod 0 b r = 1` iff `r.val = 3^b - 1` (`-1 mod 3^b`), and `0` everywhere else! -/
theorem wirschingEMod_zero_eq_ite_last (b : ℕ) (r : Fin (3 ^ b)) :
    wirschingEMod 0 b r = if r.val = 3 ^ b - 1 then 1 else 0 := by
  induction b with
  | zero =>
    simp [wirschingEMod_zero_right]
  | succ b ih =>
    rw [wirschingEMod_zero_succ]
    have hpow : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
    have h3b_pos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
    by_cases hmod : r.val % 3 = 2
    · simp only [hmod, ↓reduceIte]
      rw [ih (wirschingOddPredMod b r)]
      have hiff : (wirschingOddPredMod b r).val = 3 ^ b - 1 ↔ r.val = 3 ^ (b + 1) - 1 := by
        dsimp only [wirschingOddPredMod]
        have hr_lt := r.isLt
        have h3r : 3 ∣ 2 * (r.val + 3 ^ (b + 1)) - 1 := by omega
        constructor
        · intro heq
          have hmul3 : (2 * (r.val + 3 ^ (b + 1)) - 1) % (3 * 3 ^ b) = 3 * (3 ^ b - 1) := by
            rcases h3r with ⟨q, hq⟩
            have hq_eq : (2 * (r.val + 3 ^ (b + 1)) - 1) / 3 = q := by omega
            rw [hq_eq] at heq
            rw [hq, Nat.mul_mod_mul_left, heq]
          rw [← hpow] at hmul3
          have hval : (2 * (r.val + 3 ^ (b + 1)) - 1) % 3 ^ (b + 1) = (2 * r.val - 1) % 3 ^ (b + 1) := by
            have : 2 * (r.val + 3 ^ (b + 1)) - 1 = (2 * r.val - 1) + 3 ^ (b + 1) * 2 := by omega
            rw [this, Nat.add_mul_mod_self_left]
          rw [hval] at hmul3
          have h2r_lt : 2 * r.val - 1 < 2 * 3 ^ (b + 1) := by omega
          by_cases hsmall : 2 * r.val - 1 < 3 ^ (b + 1)
          · rw [Nat.mod_eq_of_lt hsmall] at hmul3
            have hodd : (3 * (3 ^ b - 1)) % 2 = 0 := by
              have : Odd (3 ^ b) := Odd.pow (by decide)
              rcases this with ⟨t, ht⟩; omega
            omega
          · have hsub : (2 * r.val - 1) % 3 ^ (b + 1) = (2 * r.val - 1) - 3 ^ (b + 1) := by
              have hrew : 2 * r.val - 1 = (2 * r.val - 1 - 3 ^ (b + 1)) + 3 ^ (b + 1) := by omega
              conv_lhs => rw [hrew]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hmul3
            omega
        · intro hr_last
          rw [hr_last]
          have hcalc : (2 * (3 ^ (b + 1) - 1 + 3 ^ (b + 1)) - 1) / 3 = 3 ^ b * 3 + (3 ^ b - 1) := by
            omega
          rw [hcalc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      by_cases hlast : r.val = 3 ^ (b + 1) - 1
      · simp [hlast, hiff.mpr hlast]
      · have hnot : (wirschingOddPredMod b r).val ≠ 3 ^ b - 1 := mt hiff.mp hlast
        simp [hlast, hnot]
    · simp only [hmod, ↓reduceIte]
      have hne : r.val ≠ 3 ^ (b + 1) - 1 := by
        intro heq; rw [heq, hpow] at hmod; omega
      simp [hne]

/-- **Theorem 3.2 (Exact `(4 / 3)^k` Average Predecessor Growth, Wirsching 1998 Thm 3.3)**:
for EVERY `k : ℕ`, the exact Haar average of `(wirschingPredSet k n).card` over a full period
`n ∈ {1, ..., 3^k}` is identically **`(4 / 3 : ℝ) ^ k`**! -/
theorem avg_wirschingPredSet_card_exact (k : ℕ) :
    ((∑ r : Fin (3 ^ k), (wirschingPredSet k (r.val + 1)).card : ℕ) : ℝ) / ((3 : ℝ) ^ k) =
      (4 / 3 : ℝ) ^ k := by
  have hsum_nat :
      ∑ r : Fin (3 ^ k), (wirschingPredSet k (r.val + 1)).card = 4 ^ k := by
    have hdecomp : ∀ r : Fin (3 ^ k),
        (wirschingPredSet k (r.val + 1)).card =
          ∑ b ∈ Finset.range (k + 1), wirschingE (k - b) b (r.val + 1) :=
      fun r => wirschingPredSet_card_eq_sum_wirschingE k (r.val + 1)
    simp_rw [hdecomp]
    rw [Finset.sum_comm]
    have hterm : ∀ b ∈ Finset.range (k + 1),
        ∑ r : Fin (3 ^ k), wirschingE (k - b) b (r.val + 1) =
          3 ^ (k - b) * Nat.choose k b := by
      intro b hb
      have hbk : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hpow : 3 ^ b * 3 ^ (k - b) = 3 ^ k := by
        rw [← pow_add, Nat.add_sub_cancel' hbk]
      let e : Fin (3 ^ b) × Fin (3 ^ (k - b)) ≃ Fin (3 ^ k) :=
        { toFun := fun p => ⟨p.1.val + p.2.val * 3 ^ b, by
            have h1 := p.1.isLt; have h2 := p.2.isLt
            have hmul : p.2.val * 3 ^ b + 3 ^ b ≤ 3 ^ (k - b) * 3 ^ b := by
              have : p.2.val + 1 ≤ 3 ^ (k - b) := h2; nlinarith
            have hpow' : 3 ^ (k - b) * 3 ^ b = 3 ^ k := by rw [mul_comm, hpow]
            omega⟩
          invFun := fun r =>
            (⟨r.val % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
             ⟨r.val / 3 ^ b, Nat.div_lt_of_lt_mul (hpow.symm ▸ r.isLt)⟩)
          left_inv := fun p => by
            ext
            · dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
            · dsimp; rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 3)),
                Nat.div_eq_of_lt p.1.isLt, zero_add]
          right_inv := fun r => by ext; dsimp; have := Nat.mod_add_div r.val (3 ^ b); linarith }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hinner : ∀ s : Fin (3 ^ b),
          (∑ q : Fin (3 ^ (k - b)), wirschingE (k - b) b ((e (s, q)).val + 1)) =
            3 ^ (k - b) * wirschingEMod (k - b) b ⟨(s.val + 1) % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
        intro s
        have hconst : ∀ q : Fin (3 ^ (k - b)),
            wirschingE (k - b) b ((e (s, q)).val + 1) =
              wirschingEMod (k - b) b ⟨(s.val + 1) % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
          intro q
          rw [wirschingE_eq_wirschingEMod (k - b) b (by omega)]
          congr 1; ext
          change (s.val + q.val * 3 ^ b + 1) % 3 ^ b = (s.val + 1) % 3 ^ b
          rw [show s.val + q.val * 3 ^ b + 1 = (s.val + 1) + q.val * 3 ^ b by ring,
              Nat.add_mul_mod_self_right]
        simp_rw [hconst]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      simp_rw [hinner, ← Finset.mul_sum]
      let ePlus : Fin (3 ^ b) ≃ Fin (3 ^ b) :=
        { toFun := fun s => ⟨(s.val + 1) % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          invFun := fun s => ⟨(s.val + (3 ^ b - 1)) % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          left_inv := fun s => by
            ext; dsimp only
            have hpos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
            rw [Nat.mod_add_mod, show s.val + 1 + (3 ^ b - 1) = s.val + 3 ^ b by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
          right_inv := fun s => by
            ext; dsimp only
            have hpos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
            rw [Nat.mod_add_mod, show s.val + (3 ^ b - 1) + 1 = s.val + 3 ^ b by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt] }
      change 3 ^ (k - b) * ∑ s : Fin (3 ^ b), wirschingEMod (k - b) b (ePlus s) =
        3 ^ (k - b) * Nat.choose k b
      rw [Equiv.sum_comp ePlus (wirschingEMod (k - b) b), sum_wirschingEMod_eq_choose,
          Nat.sub_add_cancel hbk]
    rw [Finset.sum_congr rfl hterm]
    have hbin := add_pow 1 3 k
    rw [show (1 : ℕ) + 3 = 4 by norm_num] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    simp only [one_pow, one_mul, Nat.cast_id, mul_comm]
  rw [hsum_nat, Nat.cast_pow, div_pow]
  norm_num

end PascalConservationAndAverageGrowth


/-!
## §4. Exact Wirsching–Tao Identity (`W_b(r) = 2^{b + 1} · syrMeasure b r`) & Truncation Convergence
-/

section WirschingTaoIdentity

/-- Finite `A`-truncated Wirsching predecessor generating function
`W_b^{(A)}(r) = ∑_{a < A} e(a, b, r) / 2^a`. -/
noncomputable def wirschingWTrunc (A b : ℕ) (r : Fin (3 ^ b)) : ℝ :=
  ∑ a ∈ Finset.range A, (wirschingEMod a b r : ℝ) / (2 : ℝ) ^ a

/-- Exact Wirsching predecessor generating function `W_b(r) = lim_{A → ∞} W_b^{(A)}(r)`,
given in closed form by the exact Wirsching–Tao identity `2^(b + 1) * syrMeasure b r`. -/
noncomputable def wirschingW (b : ℕ) (r : Fin (3 ^ b)) : ℝ :=
  (2 : ℝ) ^ (b + 1) * syrMeasure b ((r.val : ℕ) : ZMod (3 ^ b))

/-- Helper: `3 * i.val + 2 < 3 ^ b` for `1 ≤ b` and `i : Fin (3 ^ (b - 1))`. -/
theorem three_mul_add_two_lt_pow {b : ℕ} (hb : 1 ≤ b) (i : Fin (3 ^ (b - 1))) :
    3 * i.val + 2 < 3 ^ b := by
  have hpow : 3 * 3 ^ (b - 1) = 3 ^ b := by
    rw [← pow_succ', Nat.sub_add_cancel hb]
  have hi := i.isLt
  omega

/-- Exact evaluation at `b = 0`: `wirschingW 0 r = 2` (since `∑_{a ≥ 0} 1 / 2^a = 2`). -/
theorem wirschingW_zero (r : Fin (3 ^ 0)) : wirschingW 0 r = 2 := by
  unfold wirschingW
  have hsum := syrMeasure_sum_eq_one 0
  have h1 : syrMeasure 0 ((r.val : ℕ) : ZMod (3 ^ 0)) = 1 := by
    have huniv : (Finset.univ : Finset (ZMod (3 ^ 0))) = {((r.val : ℕ) : ZMod (3 ^ 0))} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim (α := ZMod 1) x _
    rw [huniv, Finset.sum_singleton] at hsum
    exact hsum
  rw [h1]
  norm_num

/-- Nonnegativity of `wirschingW b r`. -/
theorem wirschingW_nonneg (b : ℕ) (r : Fin (3 ^ b)) : 0 ≤ wirschingW b r := by
  unfold wirschingW
  exact mul_nonneg (by positivity) (syrMeasure_nonneg b _)

/-- **Theorem 4.1 (Exact Wirsching–Tao Identity, All Levels `b : ℕ` and All Residues `r`)**:
`wirschingW b r = 2^(b + 1) * syrMeasure b r`. -/
theorem wirschingW_eq_syrMeasure (b : ℕ) (r : Fin (3 ^ b)) :
    wirschingW b r = (2 : ℝ) ^ (b + 1) * syrMeasure b ((r.val : ℕ) : ZMod (3 ^ b)) :=
  rfl

/-- Exact algebraic bridge from `wirschingW b` on `2 mod 3` residues to `taoDensity b`:
`wirschingW b (3 * i + 2) = (8 / 3) * (2 / 3)^(b - 1) * taoDensity b i`. -/
theorem wirschingW_eq_taoDensity {b : ℕ} (hb : 1 ≤ b) (i : Fin (3 ^ (b - 1))) :
    wirschingW b ⟨3 * i.val + 2, three_mul_add_two_lt_pow hb i⟩ =
      (8 / 3 : ℝ) * (2 / 3 : ℝ) ^ (b - 1) * taoDensity b i := by
  unfold wirschingW taoDensity
  have hpow2 : (2 : ℝ) ^ (b + 1) = 4 * (2 : ℝ) ^ (b - 1) := by
    have heq : b + 1 = (b - 1) + 2 := by omega
    rw [heq, pow_add]
    ring
  have h3pos : ((3 ^ (b - 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hpow2, div_pow, Nat.cast_pow]
  field_simp [h3pos]
  ring

/-- Helper: exact `3`-adic fiber characterization of the equation `3 * x + 1 = 2 * r` in
`ZMod (3 ^ (b + 1))` when `r % 3 = 2`. -/
private theorem three_mul_add_one_eq_two_mul_iff (b : ℕ) (r : Fin (3 ^ (b + 1)))
    (h2 : r.val % 3 = 2) (x : ZMod (3 ^ (b + 1))) :
    (3 : ZMod (3 ^ (b + 1))) * x + 1 = 2 * ((r.val : ℕ) : ZMod (3 ^ (b + 1))) ↔
      projThreePow b (b + 1) (Nat.le_succ b) x =
        ((wirschingOddPredMod b r).val : ZMod (3 ^ b)) := by
  have : NeZero (3 ^ (b + 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have : NeZero (3 ^ b) := ⟨pow_ne_zero _ (by decide)⟩
  set u : ℕ := (2 * (r.val + 3 ^ (b + 1)) - 1) / 3
  have hu3 : 3 * u + 1 = 2 * r.val + 2 * 3 ^ (b + 1) := by omega
  have hu_mod : (3 : ZMod (3 ^ (b + 1))) * (u : ZMod (3 ^ (b + 1))) + 1 =
      2 * ((r.val : ℕ) : ZMod (3 ^ (b + 1))) := by
    have hcast : ((3 * u + 1 : ℕ) : ZMod (3 ^ (b + 1))) =
        ((2 * r.val + 2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 1))) := congrArg Nat.cast hu3
    simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hcast
  have hproj_x : projThreePow b (b + 1) (Nat.le_succ b) x = (x.val : ZMod (3 ^ b)) := by
    unfold projThreePow
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    simp
  have hpred_cast : ((wirschingOddPredMod b r).val : ZMod (3 ^ b)) = (u : ZMod (3 ^ b)) := by
    dsimp only [wirschingOddPredMod]
    rw [ZMod.natCast_mod]
  rw [← hu_mod, hproj_x, hpred_cast]
  have hstep1 :
      (3 : ZMod (3 ^ (b + 1))) * x + 1 = (3 : ZMod (3 ^ (b + 1))) * (u : ZMod (3 ^ (b + 1))) + 1 ↔
        (3 : ZMod (3 ^ (b + 1))) * x = (3 : ZMod (3 ^ (b + 1))) * (u : ZMod (3 ^ (b + 1))) :=
    add_left_inj 1
  rw [hstep1]
  have hx_cast : (3 : ZMod (3 ^ (b + 1))) * x = ((3 * x.val : ℕ) : ZMod (3 ^ (b + 1))) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  have hu_cast : (3 : ZMod (3 ^ (b + 1))) * (u : ZMod (3 ^ (b + 1))) =
      ((3 * u : ℕ) : ZMod (3 ^ (b + 1))) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [hx_cast, hu_cast, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  set m : ℕ := x.val
  have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
  change (3 * m) % 3 ^ (b + 1) = (3 * u) % 3 ^ (b + 1) ↔ m % 3 ^ b = u % 3 ^ b
  rw [h3p, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  omega

/-- Helper: when `r % 3 ≠ 2`, the equation `3 * x + 1 = 2 * r` has NO solution in
`ZMod (3 ^ (b + 1))`. -/
private theorem three_mul_add_one_ne_two_mul_of_ne_two (b : ℕ) (r : Fin (3 ^ (b + 1)))
    (hne : r.val % 3 ≠ 2) (x : ZMod (3 ^ (b + 1))) :
    (3 : ZMod (3 ^ (b + 1))) * x + 1 ≠ 2 * ((r.val : ℕ) : ZMod (3 ^ (b + 1))) := by
  intro heq
  have h3dvd : 3 ∣ 3 ^ (b + 1) := dvd_pow_self 3 (by omega)
  have hmap := congrArg (ZMod.castHom h3dvd (ZMod 3)) heq
  simp only [map_add, map_mul, map_one, map_ofNat, map_natCast] at hmap
  have h30 : (3 : ZMod 3) = 0 := by decide
  rw [h30, zero_mul, zero_add] at hmap
  have hmod : (1 : ZMod 3) = ((2 * r.val : ℕ) : ZMod 3) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hmap
  have hval := congrArg ZMod.val hmod
  simp only [ZMod.val_one, ZMod.val_natCast] at hval
  omega

/-- **Theorem 4.2 (Wirsching's Exact Linear System on `ZMod (3^(b + 1))`)**:
for EVERY `b : ℕ` and EVERY `r : Fin (3 ^ (b + 1))`, `wirschingW` satisfies the exact Wirsching
functional equation
`W_{b + 1}(r) = (1 / 2) * W_{b + 1}(2r mod 3^(b+1)) + [r ≡ 2 mod 3] · W_b((2r - 1)/3 mod 3^b)`. -/
theorem wirschingW_linear_system (b : ℕ) (r : Fin (3 ^ (b + 1))) :
    wirschingW (b + 1) r =
      (1 / 2 : ℝ) * wirschingW (b + 1) (mul2ModEquiv (b + 1) r) +
        if r.val % 3 = 2 then wirschingW b (wirschingOddPredMod b r) else 0 := by
  have : NeZero (3 ^ (b + 1)) := ⟨pow_ne_zero _ (by decide)⟩
  let y : ZMod (3 ^ (b + 1)) := ((r.val : ℕ) : ZMod (3 ^ (b + 1)))
  have h2y : (((mul2ModEquiv (b + 1) r).val : ℕ) : ZMod (3 ^ (b + 1))) = 2 * y := by
    dsimp only [mul2ModEquiv, Equiv.coe_fn_mk, y]
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
  have hrec := syrMeasure_two_term_recurrence (m := b + 1) (by omega) y
  have hsum_eval :
      (∑ x : ZMod (3 ^ (b + 1)), if 3 * x + 1 = 2 * y then syrMeasure (b + 1) x else 0) =
        if r.val % 3 = 2 then syrMeasure b ((wirschingOddPredMod b r).val : ZMod (3 ^ b)) else 0 := by
    by_cases h2 : r.val % 3 = 2
    · simp only [h2, ↓reduceIte]
      have hcongr :
          (∑ x : ZMod (3 ^ (b + 1)), if 3 * x + 1 = 2 * y then syrMeasure (b + 1) x else 0) =
            ∑ x : ZMod (3 ^ (b + 1)),
              if projThreePow b (b + 1) (Nat.le_succ b) x =
                  ((wirschingOddPredMod b r).val : ZMod (3 ^ b))
              then syrMeasure (b + 1) x else 0 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [y, three_mul_add_one_eq_two_mul_iff b r h2 x]
      rw [hcongr, ← Finset.sum_filter]
      exact syrMeasure_projThreePow_eq (Nat.le_succ b) ((wirschingOddPredMod b r).val : ZMod (3 ^ b))
    · simp only [h2, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro x _
      have hne : 3 * x + 1 ≠ 2 * y := three_mul_add_one_ne_two_mul_of_ne_two b r h2 x
      simp only [hne, ↓reduceIte]
  rw [hsum_eval] at hrec
  unfold wirschingW
  rw [h2y]
  have hpow : (2 : ℝ) ^ (b + 1 + 1) = 2 * (2 : ℝ) ^ (b + 1) := by rw [pow_succ']
  split_ifs at hrec ⊢ with h2
  · have hmul := congrArg (fun t : ℝ => (2 : ℝ) ^ (b + 1 + 1) * t) hrec
    rw [hpow] at hmul ⊢
    linarith
  · have hmul := congrArg (fun t : ℝ => (2 : ℝ) ^ (b + 1 + 1) * t) hrec
    linarith

/-- **Theorem 4.3 (Maximum-Principle Uniqueness of the Wirsching Linear System)**:
for ANY `b : ℕ` and ANY forcing function `g : Fin (3^(b+1)) → ℝ`, the linear system
`f(r) = (1/2) * f(2r mod 3^(b+1)) + g(r)` has at most one solution. -/
theorem wirschingLinearSystem_unique (b : ℕ) (g f₁ f₂ : Fin (3 ^ (b + 1)) → ℝ)
    (hf₁ : ∀ r : Fin (3 ^ (b + 1)), f₁ r = (1 / 2 : ℝ) * f₁ (mul2ModEquiv (b + 1) r) + g r)
    (hf₂ : ∀ r : Fin (3 ^ (b + 1)), f₂ r = (1 / 2 : ℝ) * f₂ (mul2ModEquiv (b + 1) r) + g r) :
    f₁ = f₂ := by
  have hne : (Finset.univ : Finset (Fin (3 ^ (b + 1)))).Nonempty := by
    refine ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin (3 ^ (b + 1))))
      (fun r => |f₁ r - f₂ r|) hne
  have hdiff : ∀ r : Fin (3 ^ (b + 1)),
      |f₁ r - f₂ r| = (1 / 2 : ℝ) * |f₁ (mul2ModEquiv (b + 1) r) - f₂ (mul2ModEquiv (b + 1) r)| := by
    intro r
    have heq : f₁ r - f₂ r = (1 / 2 : ℝ) * (f₁ (mul2ModEquiv (b + 1) r) - f₂ (mul2ModEquiv (b + 1) r)) := by
      linarith [hf₁ r, hf₂ r]
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hle : |f₁ r₀ - f₂ r₀| ≤ (1 / 2 : ℝ) * |f₁ r₀ - f₂ r₀| :=
    calc |f₁ r₀ - f₂ r₀|
        = (1 / 2 : ℝ) * |f₁ (mul2ModEquiv (b + 1) r₀) - f₂ (mul2ModEquiv (b + 1) r₀)| := hdiff r₀
      _ ≤ (1 / 2 : ℝ) * |f₁ r₀ - f₂ r₀| :=
          mul_le_mul_of_nonneg_left (hr₀_max _ (Finset.mem_univ _)) (by norm_num)
  have hzero : |f₁ r₀ - f₂ r₀| = 0 := by
    have hnn : 0 ≤ |f₁ r₀ - f₂ r₀| := abs_nonneg _
    linarith
  funext r
  have hr_le : |f₁ r - f₂ r| ≤ 0 := hzero ▸ hr₀_max r (Finset.mem_univ r)
  have hr_eq : |f₁ r - f₂ r| = 0 := le_antisymm hr_le (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hr_eq)

/-- Uniqueness of `wirschingW (b + 1)` as the unique solution to Wirsching's linear system. -/
theorem wirschingW_unique (b : ℕ) (f : Fin (3 ^ (b + 1)) → ℝ)
    (hf : ∀ r : Fin (3 ^ (b + 1)),
      f r = (1 / 2 : ℝ) * f (mul2ModEquiv (b + 1) r) +
        if r.val % 3 = 2 then wirschingW b (wirschingOddPredMod b r) else 0) :
    f = wirschingW (b + 1) :=
  wirschingLinearSystem_unique b
    (fun r => if r.val % 3 = 2 then wirschingW b (wirschingOddPredMod b r) else 0)
    f (wirschingW (b + 1)) hf (wirschingW_linear_system b)

/-- `wirschingW (b + 1) r = 0` identically on the `0 mod 3` dead-end spine. -/
theorem wirschingW_mod3_zero (b : ℕ) {r : Fin (3 ^ (b + 1))} (h3 : r.val % 3 = 0) :
    wirschingW (b + 1) r = 0 := by
  unfold wirschingW
  have hdvd : (3 : ZMod (3 ^ (b + 1))) ∣ ((r.val : ℕ) : ZMod (3 ^ (b + 1))) := by
    rcases Nat.dvd_of_mod_eq_zero h3 with ⟨q, hq⟩
    refine ⟨(q : ZMod (3 ^ (b + 1))), ?_⟩
    rw [hq, Nat.cast_mul, Nat.cast_ofNat]
  rw [syrMeasure_zero_of_three_dvd (by omega) hdvd, mul_zero]

/-- Exact halving law on `1 mod 3` residues: `W_{b + 1}(r) = (1 / 2) * W_{b + 1}(2r mod 3^(b+1))`. -/
theorem wirschingW_mod3_one_half (b : ℕ) {r : Fin (3 ^ (b + 1))} (h1 : r.val % 3 = 1) :
    wirschingW (b + 1) r = (1 / 2 : ℝ) * wirschingW (b + 1) (mul2ModEquiv (b + 1) r) := by
  have hlin := wirschingW_linear_system b r
  have hne : ¬ r.val % 3 = 2 := by omega
  simp only [hne, ↓reduceIte, add_zero] at hlin
  exact hlin

/-- Exact total mass conservation: `∑ r : Fin (3 ^ b), wirschingW b r = 2^(b + 1)`. -/
theorem sum_wirschingW_eq (b : ℕ) :
    ∑ r : Fin (3 ^ b), wirschingW b r = (2 : ℝ) ^ (b + 1) := by
  have : NeZero (3 ^ b) := ⟨pow_ne_zero _ (by decide)⟩
  unfold wirschingW
  rw [← Finset.mul_sum]
  let e : Fin (3 ^ b) ≃ ZMod (3 ^ b) :=
    { toFun := fun r => ((r.val : ℕ) : ZMod (3 ^ b))
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun r => by ext; exact ZMod.val_natCast_of_lt r.isLt
      right_inv := fun z => ZMod.natCast_zmod_val z }
  have hsum : ∑ r : Fin (3 ^ b), syrMeasure b (e r) = 1 := by
    rw [Equiv.sum_comp e (syrMeasure b), syrMeasure_sum_eq_one b]
  change (2 : ℝ) ^ (b + 1) * ∑ r : Fin (3 ^ b), syrMeasure b (e r) = (2 : ℝ) ^ (b + 1)
  rw [hsum, mul_one]

/-- Exact Haar average of `wirschingW b` over `Fin (3 ^ b)`:
`taoHaarAvg (wirschingW b) = 2 * (2 / 3) ^ b` (exponential decay!). -/
theorem wirschingW_haarAvg_eq (b : ℕ) :
    taoHaarAvg (wirschingW b) = 2 * (2 / 3 : ℝ) ^ b := by
  unfold taoHaarAvg
  rw [sum_wirschingW_eq b, div_pow, pow_succ']
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have h3pos : (3 : ℝ) ^ b ≠ 0 := by positivity
  field_simp [h3pos]

/-- Upper bound `wirschingW b r ≤ 2^(b + 1)` for every `b : ℕ` and `r : Fin (3 ^ b)`. -/
theorem wirschingW_le_pow (b : ℕ) (r : Fin (3 ^ b)) :
    wirschingW b r ≤ (2 : ℝ) ^ (b + 1) := by
  calc wirschingW b r
      ≤ ∑ s : Fin (3 ^ b), wirschingW b s :=
        Finset.single_le_sum (fun s _ => wirschingW_nonneg b s) (Finset.mem_univ r)
    _ = (2 : ℝ) ^ (b + 1) := sum_wirschingW_eq b

/-- Nonnegativity of `wirschingWTrunc A b r`. -/
theorem wirschingWTrunc_nonneg (A b : ℕ) (r : Fin (3 ^ b)) :
    0 ≤ wirschingWTrunc A b r :=
  Finset.sum_nonneg (fun _ _ => by positivity)

/-- Monotonicity of `wirschingWTrunc A b r` in the truncation depth `A`. -/
theorem wirschingWTrunc_mono {A₁ A₂ : ℕ} (hA : A₁ ≤ A₂) (b : ℕ) (r : Fin (3 ^ b)) :
    wirschingWTrunc A₁ b r ≤ wirschingWTrunc A₂ b r :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hA) (fun _ _ _ => by positivity)

/-- Exact closed form at `b = 0`: `wirschingWTrunc A 0 r = 2 - 2 * (1 / 2)^A`. -/
theorem wirschingWTrunc_zero_right (A : ℕ) (r : Fin (3 ^ 0)) :
    wirschingWTrunc A 0 r = 2 - 2 * (1 / 2 : ℝ) ^ A := by
  unfold wirschingWTrunc
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Finset.sum_range_succ, ih, wirschingEMod_zero_right]
    push_cast
    rw [one_div, inv_pow, one_div, inv_pow, pow_succ]
    ring

/-- Exact finite-truncation recurrence for `wirschingWTrunc`:
`W_{b + 1}^{(A + 1)}(r) = (1/2) * W_{b + 1}^{(A)}(2r) + [r % 3 = 2] · W_b^{(A + 1)}((2r-1)/3)`. -/
theorem wirschingWTrunc_recurrence (A b : ℕ) (r : Fin (3 ^ (b + 1))) :
    wirschingWTrunc (A + 1) (b + 1) r =
      (1 / 2 : ℝ) * wirschingWTrunc A (b + 1) (mul2ModEquiv (b + 1) r) +
        if r.val % 3 = 2 then wirschingWTrunc (A + 1) b (wirschingOddPredMod b r) else 0 := by
  unfold wirschingWTrunc
  rw [Finset.sum_range_succ']
  simp_rw [wirschingEMod_succ_succ]
  rw [wirschingEMod_zero_succ]
  have hterm : ∀ k : ℕ,
      (((wirschingEMod k (b + 1) (mul2ModEquiv (b + 1) r) +
          if r.val % 3 = 2 then wirschingEMod (k + 1) b (wirschingOddPredMod b r) else 0 : ℕ) : ℝ) /
        (2 : ℝ) ^ (k + 1)) =
      (1 / 2 : ℝ) * ((wirschingEMod k (b + 1) (mul2ModEquiv (b + 1) r) : ℝ) / (2 : ℝ) ^ k) +
        if r.val % 3 = 2 then
          (wirschingEMod (k + 1) b (wirschingOddPredMod b r) : ℝ) / (2 : ℝ) ^ (k + 1)
        else 0 := by
    intro k
    split_ifs with h2
    · push_cast; rw [pow_succ' (2 : ℝ) k]; ring
    · simp only [add_zero]; rw [pow_succ' (2 : ℝ) k]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs with h2
  · rw [Finset.sum_range_succ' (fun a => (wirschingEMod a b (wirschingOddPredMod b r) : ℝ) / (2 : ℝ) ^ a) A]
    ring
  · simp

/-- Exact total truncated mass via Pascal conservation:
`∑ r : Fin (3 ^ b), wirschingWTrunc A b r = ∑ a < A, C(a + b, b) / 2^a`. -/
theorem sum_wirschingWTrunc_eq (A b : ℕ) :
    ∑ r : Fin (3 ^ b), wirschingWTrunc A b r =
      ∑ a ∈ Finset.range A, (Nat.choose (a + b) b : ℝ) / (2 : ℝ) ^ a := by
  unfold wirschingWTrunc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_wirschingEMod_eq_choose]

/-- Monotone bound from below: `wirschingWTrunc A b r ≤ wirschingW b r` for ALL `A, b, r`. -/
theorem wirschingWTrunc_le_wirschingW (A b : ℕ) (r : Fin (3 ^ b)) :
    wirschingWTrunc A b r ≤ wirschingW b r := by
  induction b generalizing A with
  | zero =>
    rw [wirschingWTrunc_zero_right, wirschingW_zero]
    have : 0 ≤ 2 * (1 / 2 : ℝ) ^ A := by positivity
    linarith
  | succ b ihb =>
    induction A generalizing r with
    | zero =>
      unfold wirschingWTrunc
      simp only [Finset.range_zero, Finset.sum_empty]
      exact wirschingW_nonneg (b + 1) r
    | succ A ihA =>
      rw [wirschingWTrunc_recurrence, wirschingW_linear_system]
      have h1 := ihA (mul2ModEquiv (b + 1) r)
      split_ifs with h2
      · have h3 := ihb (A + 1) (wirschingOddPredMod b r)
        linarith
      · linarith

/-- Uniform convergence of `wirschingWTrunc A b` to `wirschingW b` over all `r : Fin (3 ^ b)`. -/
theorem tendsto_wirschingWTrunc_uniform (b : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → ∀ r : Fin (3 ^ b),
      |wirschingWTrunc A b r - wirschingW b r| < ε := by
  induction b with
  | zero =>
    intro ε hε
    have htend : Filter.Tendsto (fun A : ℕ => (1 / 2 : ℝ) ^ A) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨A₀, hA₀⟩ := htend (ε / 2) (by linarith)
    refine ⟨A₀, fun A hA r => ?_⟩
    rw [wirschingWTrunc_zero_right, wirschingW_zero]
    have hlt := hA₀ A hA
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have habs : |2 - 2 * (1 / 2 : ℝ) ^ A - 2| = 2 * (1 / 2 : ℝ) ^ A := by
      have : 2 - 2 * (1 / 2 : ℝ) ^ A - 2 = -(2 * (1 / 2 : ℝ) ^ A) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    rw [habs]
    linarith
  | succ b ihb =>
    intro ε hε
    obtain ⟨A₀, hA₀⟩ := ihb (ε / 4) (by linarith)
    have hstep : ∀ t : ℕ, ∀ r : Fin (3 ^ (b + 1)),
        wirschingW (b + 1) r - wirschingWTrunc (A₀ + t) (b + 1) r ≤
          (1 / 2 : ℝ) ^ t * (2 : ℝ) ^ (b + 2) + (1 - (1 / 2 : ℝ) ^ t) * (ε / 2) := by
      intro t
      induction t with
      | zero =>
        intro r
        simp only [add_zero, pow_zero, one_mul, sub_self, zero_mul, add_zero]
        have h1 := wirschingW_le_pow (b + 1) r
        have h2 := wirschingWTrunc_nonneg A₀ (b + 1) r
        linarith
      | succ t iht =>
        intro r
        have hrec :
            wirschingW (b + 1) r - wirschingWTrunc (A₀ + t + 1) (b + 1) r =
              (1 / 2 : ℝ) * (wirschingW (b + 1) (mul2ModEquiv (b + 1) r) -
                  wirschingWTrunc (A₀ + t) (b + 1) (mul2ModEquiv (b + 1) r)) +
                if r.val % 3 = 2 then
                  wirschingW b (wirschingOddPredMod b r) -
                    wirschingWTrunc (A₀ + t + 1) b (wirschingOddPredMod b r)
                else 0 := by
          have hlin := wirschingW_linear_system b r
          have htr := wirschingWTrunc_recurrence (A₀ + t) b r
          split_ifs at hlin htr ⊢ <;> linarith
        rw [show A₀ + (t + 1) = A₀ + t + 1 by omega, hrec]
        have h1 := iht (mul2ModEquiv (b + 1) r)
        have h2 :
            (if r.val % 3 = 2 then
              wirschingW b (wirschingOddPredMod b r) -
                wirschingWTrunc (A₀ + t + 1) b (wirschingOddPredMod b r)
            else 0) ≤ ε / 4 := by
          split_ifs with hmod
          · have hlt := hA₀ (A₀ + t + 1) (by omega) (wirschingOddPredMod b r)
            have hle' := wirschingWTrunc_le_wirschingW (A₀ + t + 1) b (wirschingOddPredMod b r)
            have habs : |wirschingWTrunc (A₀ + t + 1) b (wirschingOddPredMod b r) -
                wirschingW b (wirschingOddPredMod b r)| =
                wirschingW b (wirschingOddPredMod b r) -
                  wirschingWTrunc (A₀ + t + 1) b (wirschingOddPredMod b r) := by
              rw [abs_of_nonpos (by linarith)]; ring
            rw [habs] at hlt
            linarith
          · linarith
        have halg :
            (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ t * (2 : ℝ) ^ (b + 2) + (1 - (1 / 2 : ℝ) ^ t) * (ε / 2)) +
              ε / 4 =
            (1 / 2 : ℝ) ^ (t + 1) * (2 : ℝ) ^ (b + 2) + (1 - (1 / 2 : ℝ) ^ (t + 1)) * (ε / 2) := by
          rw [pow_succ']
          ring
        linarith
    have htend : Filter.Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at htend
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (b + 2) := by positivity
    obtain ⟨T, hT⟩ := htend (ε / (2 * (2 : ℝ) ^ (b + 2))) (by positivity)
    refine ⟨A₀ + T, fun A hA r => ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t, A = A₀ + t := ⟨A - A₀, by omega⟩
    have htT : T ≤ t := by omega
    have hlt := hT t htT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hprod : (1 / 2 : ℝ) ^ t * (2 : ℝ) ^ (b + 2) < ε / 2 := by
      have hmul := mul_lt_mul_of_pos_right hlt hpow_pos
      have hsimp : ε / (2 * (2 : ℝ) ^ (b + 2)) * (2 : ℝ) ^ (b + 2) = ε / 2 := by
        field_simp [ne_of_gt hpow_pos]
      linarith
    have hbd := hstep t r
    have hle' := wirschingWTrunc_le_wirschingW (A₀ + t) (b + 1) r
    have habs : |wirschingWTrunc (A₀ + t) (b + 1) r - wirschingW (b + 1) r| =
        wirschingW (b + 1) r - wirschingWTrunc (A₀ + t) (b + 1) r := by
      rw [abs_of_nonpos (by linarith)]; ring
    have h1m : (1 - (1 / 2 : ℝ) ^ t) * (ε / 2) ≤ ε / 2 := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
      nlinarith
    rw [habs]
    linarith

/-- **Theorem 4.4 (Elementary Convergence of Wirsching's Predecessor Generating Function)**:
for EVERY `b : ℕ` and EVERY residue `r : Fin (3 ^ b)`,
`wirschingWTrunc A b r → wirschingW b r = 2^(b + 1) * syrMeasure b r` as `A → ∞`. -/
theorem tendsto_wirschingWTrunc (b : ℕ) (r : Fin (3 ^ b)) :
    Filter.Tendsto (fun A : ℕ => wirschingWTrunc A b r) Filter.atTop (nhds (wirschingW b r)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A₀, hA₀⟩ := tendsto_wirschingWTrunc_uniform b ε hε
  exact ⟨A₀, fun A hA => by rw [Real.dist_eq]; exact hA₀ A hA r⟩

/-- Bonus corollary: exact negative-binomial series convergence
`∑_{a < A} C(a + b, b) / 2^a → 2^(b + 1)` as `A → ∞`. -/
theorem tendsto_sum_choose_div_two_pow (b : ℕ) :
    Filter.Tendsto (fun A : ℕ => ∑ a ∈ Finset.range A, (Nat.choose (a + b) b : ℝ) / (2 : ℝ) ^ a)
      Filter.atTop (nhds ((2 : ℝ) ^ (b + 1))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h3pos : (0 : ℝ) < ((3 ^ b : ℕ) : ℝ) := by positivity
  obtain ⟨A₀, hA₀⟩ := tendsto_wirschingWTrunc_uniform b (ε / ((3 ^ b : ℕ) : ℝ)) (div_pos hε h3pos)
  refine ⟨A₀, fun A hA => ?_⟩
  rw [Real.dist_eq, ← sum_wirschingWTrunc_eq A b, ← sum_wirschingW_eq b, ← Finset.sum_sub_distrib]
  have hle : |∑ r : Fin (3 ^ b), (wirschingWTrunc A b r - wirschingW b r)| ≤
      ∑ r : Fin (3 ^ b), |wirschingWTrunc A b r - wirschingW b r| :=
    Finset.abs_sum_le_sum_abs _ _
  have hlt : ∑ r : Fin (3 ^ b), |wirschingWTrunc A b r - wirschingW b r| <
      ∑ _r : Fin (3 ^ b), (ε / ((3 ^ b : ℕ) : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty ?_ (fun r _ => hA₀ A hA r)
    exact ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (ne_of_gt h3pos)] at hlt
  linarith

end WirschingTaoIdentity


/-!
## §5. Transfer of Tao `L^p(ℤ_3)` Phase Transition (`p_c = 2`) & `-1` Hot-Spot Blowup to Wirsching Densities
-/

section WirschingLpPhaseTransitionAndHotspot

/-- Normalized Wirsching predecessor density on `2 mod 3` residues (`Fin (3 ^ (b - 1))`):
for `b ≥ 1`, `wirschingNormW b i = (3 / 8) * (3 / 2)^(b - 1) * wirschingW b (3 * i + 2)`. -/
noncomputable def wirschingNormW (b : ℕ) (i : Fin (3 ^ (b - 1))) : ℝ :=
  if h : 1 ≤ b then
    (3 / 8 : ℝ) * (3 / 2 : ℝ) ^ (b - 1) *
      wirschingW b ⟨3 * i.val + 2, three_mul_add_two_lt_pow h i⟩
  else 1

/-- Exact identity between normalized Wirsching predecessor densities and Tao's `3`-adic
Syracuse densities: `wirschingNormW b i = taoDensity b i` for ALL `b ≥ 1` and ALL `i`. -/
theorem wirschingNormW_eq_taoDensity {b : ℕ} (hb : 1 ≤ b) (i : Fin (3 ^ (b - 1))) :
    wirschingNormW b i = taoDensity b i := by
  unfold wirschingNormW
  simp only [hb, ↓reduceDIte]
  rw [wirschingW_eq_taoDensity hb i]
  have hmul : (3 / 2 : ℝ) ^ (b - 1) * (2 / 3 : ℝ) ^ (b - 1) = 1 := by
    rw [← mul_pow]
    norm_num
  calc (3 / 8 : ℝ) * (3 / 2 : ℝ) ^ (b - 1) * ((8 / 3 : ℝ) * (2 / 3 : ℝ) ^ (b - 1) * taoDensity b i)
      = ((3 / 8 : ℝ) * (8 / 3 : ℝ)) * ((3 / 2 : ℝ) ^ (b - 1) * (2 / 3 : ℝ) ^ (b - 1)) * taoDensity b i := by ring
    _ = 1 * 1 * taoDensity b i := by rw [hmul]; norm_num
    _ = taoDensity b i := by ring

theorem wirschingNormW_pos (b : ℕ) (i : Fin (3 ^ (b - 1))) :
    0 < wirschingNormW b i := by
  by_cases hb : 1 ≤ b
  · rw [wirschingNormW_eq_taoDensity hb i]
    exact taoDensity_pos hb i
  · unfold wirschingNormW; simp [hb]

theorem wirschingNormW_nonneg (b : ℕ) (i : Fin (3 ^ (b - 1))) :
    0 ≤ wirschingNormW b i :=
  le_of_lt (wirschingNormW_pos b i)

/-- Unit Haar normalization: `taoHaarAvg (wirschingNormW b) = 1` for EVERY `b : ℕ`. -/
theorem wirschingNormW_avg_eq_one (b : ℕ) :
    taoHaarAvg (wirschingNormW b) = 1 := by
  by_cases hb : 1 ≤ b
  · have hfn : wirschingNormW b = taoDensity b := funext (wirschingNormW_eq_taoDensity hb)
    rw [hfn]
    exact taoDensity_avg_eq_one hb
  · have hb0 : b = 0 := by omega
    subst hb0
    unfold taoHaarAvg wirschingNormW
    simp

/-- Uniform `L^p` boundedness of `wirschingNormW` for ALL `1 ≤ p < 2`. -/
theorem wirschingNormW_Lp_uniform_bound {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, 1 ≤ b →
      taoHaarAvg (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ p) ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := taoDensity_Lp_uniform_bound hp1 hp2
  refine ⟨C, hCpos, fun b hb => ?_⟩
  have hfn : (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ p) =
      (fun i : Fin (3 ^ (b - 1)) => (taoDensity b i) ^ p) :=
    funext (fun i => by rw [wirschingNormW_eq_taoDensity hb i])
  rw [hfn]
  exact hC b hb

/-- Superpolynomial `L^p(ℤ_3)` Cauchy convergence of `wirschingNormW` for ALL `1 ≤ p < 2`. -/
theorem wirschingNormW_Lp_cauchy_superpoly {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → ∀ hmn : m ≤ n,
      (taoHaarAvg (fun i : Fin (3 ^ (n - 1)) =>
        |wirschingNormW n i -
          taoLift (by omega : m - 1 ≤ n - 1) (wirschingNormW m) i| ^ p)) ^ (1 / p) ≤
        C * (m : ℝ) ^ (-(B : ℤ)) := by
  obtain ⟨C, hCpos, hC⟩ := taoDensity_Lp_cauchy_superpoly hp1 hp2 B
  refine ⟨C, hCpos, fun m n hm hmn => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hfn :
      (fun i : Fin (3 ^ (n - 1)) =>
        |wirschingNormW n i -
          taoLift (by omega : m - 1 ≤ n - 1) (wirschingNormW m) i| ^ p) =
      (fun i : Fin (3 ^ (n - 1)) =>
        |taoDensity n i -
          taoLift (by omega : m - 1 ≤ n - 1) (taoDensity m) i| ^ p) := by
    funext i
    unfold taoLift
    rw [wirschingNormW_eq_taoDensity hn1 i, wirschingNormW_eq_taoDensity hm1]
  rw [hfn]
  exact hC m n hm hmn

/-- **Theorem 5.1 (Exact `L^p(ℤ_3)` Phase Transition for Wirsching Predecessor Densities, `p_c = 2`)**:
for ALL `1 ≤ p`, the normalized Wirsching predecessor densities `wirschingNormW b` are uniformly
bounded in `L^p(ℤ_3)` if and only if **`p < 2`**. -/
theorem wirschingNormW_Lp_bounded_iff {p : ℝ} (hp : 1 ≤ p) :
    (∃ C : ℝ, ∀ b : ℕ, 1 ≤ b →
      taoHaarAvg (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ p) ≤ C) ↔ p < 2 := by
  have heq :
      (∃ C : ℝ, ∀ b : ℕ, 1 ≤ b →
        taoHaarAvg (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ p) ≤ C) ↔
      (∃ C : ℝ, ∀ b : ℕ, 1 ≤ b →
        taoHaarAvg (fun i : Fin (3 ^ (b - 1)) => (taoDensity b i) ^ p) ≤ C) := by
    constructor <;> rintro ⟨C, hC⟩ <;> refine ⟨C, fun b hb => ?_⟩
    · have hfn : (fun i : Fin (3 ^ (b - 1)) => (taoDensity b i) ^ p) =
          (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ p) :=
        funext (fun i => by rw [wirschingNormW_eq_taoDensity hb i])
      rw [hfn]; exact hC b hb
    · have hfn : (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ p) =
          (fun i : Fin (3 ^ (b - 1)) => (taoDensity b i) ^ p) :=
        funext (fun i => by rw [wirschingNormW_eq_taoDensity hb i])
      rw [hfn]; exact hC b hb
  exact heq.trans (taoDensity_Lp_bounded_iff hp)

/-- **Theorem 5.2 (Critical `L^2` Two-Sided Polynomial Growth for Wirsching Densities)**:
there exists `c₁ > 0` such that for EVERY `b ≥ 1`,
`1 + c₁ * (b - 1) ≤ E[(wirschingNormW b)^2] ≤ 396 * b^4`. -/
theorem wirschingNormW_L2_two_sided_poly :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ b : ℕ, 1 ≤ b →
      1 + c₁ * ((b - 1 : ℕ) : ℝ) ≤
        taoHaarAvg (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ 2) ∧
      taoHaarAvg (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ 2) ≤
        396 * (b : ℝ) ^ 4 := by
  obtain ⟨c₁, hc₁, hbd⟩ := taoDensity_L2_two_sided_poly
  refine ⟨c₁, hc₁, fun b hb => ?_⟩
  have hfn : (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ 2) =
      (fun i : Fin (3 ^ (b - 1)) => (taoDensity b i) ^ 2) :=
    funext (fun i => by rw [wirschingNormW_eq_taoDensity hb i])
  rw [hfn]
  exact hbd b hb

/-- Critical `L^2` divergence of normalized Wirsching predecessor densities: `E[(wirschingNormW b)^2] → ∞`. -/
theorem wirschingNormW_L2_tendsto_atTop :
    Filter.Tendsto
      (fun b : ℕ => taoHaarAvg (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ 2))
      Filter.atTop Filter.atTop := by
  refine taoDensity_L2_tendsto_atTop.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun b hb => ?_⟩
  have hfn : (fun i : Fin (3 ^ (b - 1)) => (taoDensity b i) ^ 2) =
      (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ 2) :=
    funext (fun i => by rw [wirschingNormW_eq_taoDensity hb i])
  rw [hfn]

/-- **Theorem 5.3 (Supercritical `L^p` Exponential Blowup for Wirsching Densities, `p > 2`)**:
for EVERY `p > 2`, the growth base `3^(p - 1) / (2^p - 1) > 1` strictly, and for EVERY `b ≥ 1`,
`(3^(p - 1) / (2^p - 1)) ^ (b - 1) ≤ E[(wirschingNormW b)^p]`. -/
theorem wirschingNormW_Lp_exp_blowup {p : ℝ} (hp : 2 < p) :
    1 < (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) ∧
      ∀ b : ℕ, 1 ≤ b →
        ((3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) ^ (b - 1) ≤
          taoHaarAvg (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ p) := by
  constructor
  · have h1 := one_lt_taoLpGrowthRate_two_of_gt_two hp
    rwa [taoLpGrowthRate_two_eq] at h1
  · intro b hb
    have hfn : (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ p) =
        (fun i : Fin (3 ^ (b - 1)) => (taoDensity b i) ^ p) :=
      funext (fun i => by rw [wirschingNormW_eq_taoDensity hb i])
    rw [hfn]
    exact taoDensity_Lp_exp_blowup (by linarith) hb

/-- Supercritical `L^p` divergence of normalized Wirsching predecessor densities for ALL `p > 2`. -/
theorem wirschingNormW_Lp_tendsto_atTop {p : ℝ} (hp : 2 < p) :
    Filter.Tendsto
      (fun b : ℕ => taoHaarAvg (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ p))
      Filter.atTop Filter.atTop := by
  refine (taoDensity_Lp_tendsto_atTop hp).congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun b hb => ?_⟩
  have hfn : (fun i : Fin (3 ^ (b - 1)) => (taoDensity b i) ^ p) =
      (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ p) :=
    funext (fun i => by rw [wirschingNormW_eq_taoDensity hb i])
  rw [hfn]

/-- **Theorem 5.4 (Non-Decaying `-1` Hot-Spot Lower Bound on `wirschingW b`)**:
for EVERY `b ≥ 1`, at the extremal residue `r = 3^b - 1` (`-1 mod 3^b`),
`wirschingW b ⟨3^b - 1, _⟩ ≥ 8 / 3`, EVEN THOUGH the Haar average `taoHaarAvg (wirschingW b) = 2 * (2/3)^b`
decays exponentially to `0`! -/
theorem wirschingW_hotspot_lower {b : ℕ} (hb : 1 ≤ b) :
    (8 / 3 : ℝ) ≤
      wirschingW b ⟨3 ^ b - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ := by
  let iLast : Fin (3 ^ (b - 1)) :=
    ⟨3 ^ (b - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩
  have hidx :
      (⟨3 ^ b - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ : Fin (3 ^ b)) =
        ⟨3 * iLast.val + 2, three_mul_add_two_lt_pow hb iLast⟩ := by
    ext
    dsimp only [iLast]
    have hpow : 3 * 3 ^ (b - 1) = 3 ^ b := by
      rw [← pow_succ', Nat.sub_add_cancel hb]
    have hpos : 1 ≤ 3 ^ (b - 1) := Nat.one_le_pow (b - 1) 3 (by decide)
    omega
  rw [hidx, wirschingW_eq_taoDensity hb iLast]
  have hhot := taoDensity_hotspot_lower_bound hb
  have hmul : (2 / 3 : ℝ) ^ (b - 1) * (3 / 2 : ℝ) ^ (b - 1) = 1 := by
    rw [← mul_pow]; norm_num
  calc (8 / 3 : ℝ)
      = (8 / 3 : ℝ) * (2 / 3 : ℝ) ^ (b - 1) * (3 / 2 : ℝ) ^ (b - 1) := by
          rw [mul_assoc, hmul, mul_one]
    _ ≤ (8 / 3 : ℝ) * (2 / 3 : ℝ) ^ (b - 1) * taoDensity b iLast :=
          mul_le_mul_of_nonneg_left hhot (by positivity)

/-- Exponential `-1` hot-spot concentration ratio relative to the Haar average of `wirschingW b`:
`wirschingW b (3^b - 1) / taoHaarAvg (wirschingW b) ≥ 2 * (3 / 2)^(b - 1)` for EVERY `b ≥ 1`. -/
theorem wirschingW_hotspot_ratio_exp {b : ℕ} (hb : 1 ≤ b) :
    2 * (3 / 2 : ℝ) ^ (b - 1) ≤
      wirschingW b ⟨3 ^ b - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ /
        taoHaarAvg (wirschingW b) := by
  rw [wirschingW_haarAvg_eq b]
  have hlow := wirschingW_hotspot_lower hb
  have hden_pos : (0 : ℝ) < 2 * (2 / 3 : ℝ) ^ b := by positivity
  rw [le_div_iff₀ hden_pos]
  have hpow : (2 / 3 : ℝ) ^ b = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (b - 1) := by
    have heq : b = (b - 1) + 1 := by omega
    conv_lhs => rw [heq]
    rw [pow_succ']
  have hmul : (3 / 2 : ℝ) ^ (b - 1) * (2 / 3 : ℝ) ^ (b - 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hcalc : 2 * (3 / 2 : ℝ) ^ (b - 1) * (2 * (2 / 3 : ℝ) ^ b) = 8 / 3 := by
    rw [hpow]
    calc 2 * (3 / 2 : ℝ) ^ (b - 1) * (2 * ((2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (b - 1)))
        = (8 / 3 : ℝ) * ((3 / 2 : ℝ) ^ (b - 1) * (2 / 3 : ℝ) ^ (b - 1)) := by ring
      _ = 8 / 3 := by rw [hmul, mul_one]
  linarith

/-- **Master Summary Theorem (`Wirsching 1998 ↔ Tao 2019/2022` Exact Correspondence)**:
unifies the `0 mod 3` dead-end spine, Pascal conservation, exact `(4/3)^k` average growth,
exact Wirsching–Tao identity `W_b(r) = 2^(b+1) · syrMeasure b r` with elementary convergence,
the `L^p(ℤ_3)` phase transition (`p_c = 2`), and the exponential `-1` hot-spot concentration. -/
theorem wirsching_tao_master_correspondence :
    (∀ k n : ℕ, 3 ∣ n → wirschingPredSet k n = {2 ^ k * n}) ∧
    (∀ a b : ℕ, ∑ r : Fin (3 ^ b), wirschingEMod a b r = Nat.choose (a + b) b) ∧
    (∀ k : ℕ,
      ((∑ r : Fin (3 ^ k), (wirschingPredSet k (r.val + 1)).card : ℕ) : ℝ) / ((3 : ℝ) ^ k) =
        (4 / 3 : ℝ) ^ k) ∧
    (∀ b : ℕ, ∀ r : Fin (3 ^ b),
      Filter.Tendsto (fun A : ℕ => wirschingWTrunc A b r) Filter.atTop
        (nhds ((2 : ℝ) ^ (b + 1) * syrMeasure b ((r.val : ℕ) : ZMod (3 ^ b))))) ∧
    (∀ p : ℝ, 1 ≤ p →
      ((∃ C : ℝ, ∀ b : ℕ, 1 ≤ b →
        taoHaarAvg (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ p) ≤ C) ↔ p < 2)) ∧
    (∀ b : ℕ, 1 ≤ b →
      (8 / 3 : ℝ) ≤
        wirschingW b ⟨3 ^ b - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩) :=
  ⟨fun k _ h3 => wirschingPredSet_mod3_zero k h3,
   sum_wirschingEMod_eq_choose,
   avg_wirschingPredSet_card_exact,
   tendsto_wirschingWTrunc,
   fun _ hp => wirschingNormW_Lp_bounded_iff hp,
   fun _ hb => wirschingW_hotspot_lower hb⟩

end WirschingLpPhaseTransitionAndHotspot
