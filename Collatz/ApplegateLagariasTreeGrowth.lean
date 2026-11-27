module

public import Collatz.Basic
public import Collatz.PredecessorTree
public import Collatz.WirschingPredecessorTree

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applegate–Lagarias (1995) Pure-`ℕ` Backward-Tree Growth Bounds & Three-Way Exponential Separation

Building directly on the audited modules `Collatz.Basic`, `Collatz.PredecessorTree`, and
`Collatz.WirschingPredecessorTree`, this file establishes sharp two-sided exponential growth bounds
for the positive-integer backward predecessor trees of four `qx ± 1` dynamical systems using
pure-kernel `rfl` integer Perron certificates (strictly standard Lean foundations):

1. **§1 — Exact Positive-Integer Backward-Tree Predecessor Counts & Cycle-Free Recurrences**:
   - Exact depth-`k` positive-integer predecessor sets and counts `compPredCount` (`T^[k] m = a`),
     `stdPredCount` (`C^[k] m = a`), `compNegPredCount` (`T_{-}^[k] m = a` for `3x - 1`), and
     `comp5PredCount` (`T_5^[k] m = a` for `5x + 1`), each proved identically equal to the
     cardinality of `{m ∈ [1, 2^k · a] | f^[k] m = a}` (exhausting ALL positive preimages!).
   - Exact dead-end spines (`3 ∣ a → N_k(a) = 1` for `T, C, T_-`; `5 ∣ a → N_k(a) = 1` for `T_5`),
     exact branching recurrences, and cycle-free root avoidance (`a ≥ 3` avoids `{1, 2}` under `T`;
     `a ≥ 5` avoids `{1, 2, 4}` under `C`).
2. **§2 — Pure-`ℕ` Applegate–Lagarias Bounds for Compressed `3x + 1` & Zero-Extra-Array `3x - 1` Reflection**:
   - General pure-`ℕ` sub- and super-eigenvector induction with `C = 1` dead-end absorption
     (`Q^k · N_k(a) ≤ P^k · w(a)` and `P^k · v(a) ≤ Q^k · v_max · N_k(a)`).
   - Pure-kernel `rfl` certificates at BOTH `m = 5` (`162` coprime states mod `243`, `[53/40, 337/250] = [1.325, 1.348]`,
     beating Applegate–Lagarias 1995 `[1.30208, 1.35838]` on BOTH sides) AND `m = 6` (`486` coprime states mod `729`,
     `[166/125, 1343/1000] = [1.328, 1.343]`).
   - Exact zero-extra-array algebraic reflection `a ↦ 3^m - a`, transferring BOTH `[53/40, 337/250]`
     and `[166/125, 1343/1000]` verbatim to compressed `3x - 1` (`compNegPredCount`) for all `a ≥ 1, 3 ∤ a`.
3. **§3 — Pure-`ℕ` Bounds for Standard Collatz `C^{-k}(a)` & Expansive `5x + 1` `T_5^{-k}(a)`**:
   - Standard Collatz `m = 5` (`324` coprime states mod `486`):
     `(1249 / 3645) · (1261 / 1000)^k ≤ stdPredCount k a ≤ 1558 · (317 / 250)^k`,
     tightly bracketing the linearized average `(3 + √21) / 6 ≈ 1.26376`.
   - Expansive `5x + 1` `m = 4` (`500` coprime states mod `625`):
     `(399 / 2692) · (47 / 40)^k ≤ comp5PredCount k a ≤ 1441 · (31 / 25)^k`.
4. **§4 — Master Three-Way Strict Exponential Separation Theorem & Wirsching `(4 / 3)^k` Comparison**:
   - Proves `comp5PredCount k a / stdPredCount k a → 0`, `stdPredCount k a / compPredCount k a → 0`,
     `stdPredCount k a / compNegPredCount k a → 0`, uniform eventual strict ordering
     `comp5PredCount k a < stdPredCount k a < compPredCount k a` (and `< compNegPredCount k a`),
     and exact comparison with `WirschingPredecessorTree.avg_wirschingPredSet_card_exact` (`(4 / 3)^k`).
-/

@[expose] public section

open scoped BigOperators

/-!
## §1. Exact Positive-Integer Backward-Tree Predecessor Counts & Cycle-Free Recurrences
-/

section ExactBackwardTrees

/-!
### 1A. Forward Maps & Iterates for `3x - 1` and `5x + 1`
-/

/-- One step of the compressed `3x - 1` map: `n / 2` if even, `(3n - 1) / 2` if odd. -/
def compNegStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

/-- The `k`-th iterate of `compNegStep` starting from `n`. -/
def compNegIter (k n : ℕ) : ℕ :=
  (compNegStep^[k]) n

/-- One step of the compressed `5x + 1` map: `n / 2` if even, `(5n + 1) / 2` if odd. -/
def comp5Step (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (5 * n + 1) / 2

/-- The `k`-th iterate of `comp5Step` starting from `n`. -/
def comp5Iter (k n : ℕ) : ℕ :=
  (comp5Step^[k]) n

theorem compNegIter_zero (n : ℕ) : compNegIter 0 n = n := rfl

theorem compNegIter_succ (k n : ℕ) : compNegIter (k + 1) n = compNegIter k (compNegStep n) :=
  Function.iterate_succ_apply compNegStep k n

theorem compNegIter_succ' (k n : ℕ) : compNegIter (k + 1) n = compNegStep (compNegIter k n) :=
  Function.iterate_succ_apply' compNegStep k n

theorem comp5Iter_zero (n : ℕ) : comp5Iter 0 n = n := rfl

theorem comp5Iter_succ (k n : ℕ) : comp5Iter (k + 1) n = comp5Iter k (comp5Step n) :=
  Function.iterate_succ_apply comp5Step k n

theorem comp5Iter_succ' (k n : ℕ) : comp5Iter (k + 1) n = comp5Step (comp5Iter k n) :=
  Function.iterate_succ_apply' comp5Step k n

/-!
### 1B. Compressed `3x + 1` Predecessor Count (`compPredCount`), `Icc` Exhaustion, & `{1, 2}` Avoidance
-/

/-- Exact depth-`k` positive-integer predecessor count `N_k(a) = |{m ≥ 1 | T^[k] m = a}|`
for compressed Collatz `T = compStep`. -/
def compPredCount (k a : ℕ) : ℕ :=
  (wirschingPredSet k a).card

theorem compPredCount_zero (a : ℕ) : compPredCount 0 a = 1 := by
  simp [compPredCount, wirschingPredSet_zero]

private lemma compIter_preimage_le_pow {k m a : ℕ} (h : compIter k m = a) : m ≤ 2 ^ k * a := by
  induction k generalizing m with
  | zero => simp [compIter_zero] at h; omega
  | succ k ih =>
    rw [compIter_succ] at h
    have hcs := ih h
    have hm_le : m ≤ 2 * compStep m := by
      unfold compStep; split_ifs <;> omega
    rw [pow_succ']
    nlinarith

/-- Every positive `k`-step preimage of `a ≥ 1` under `compStep` lies in `[1, 2^k · a]`,
and `wirschingPredSet k a` equals the exact `Finset.Icc 1 (2^k · a)` preimage filter! -/
theorem wirschingPredSet_eq_filter_Icc (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    wirschingPredSet k a = (Finset.Icc 1 (2 ^ k * a)).filter (fun m => compStep^[k] m = a) := by
  ext m
  rw [mem_wirschingPredSet_iff k ha, Finset.mem_filter, Finset.mem_Icc]
  change (1 ≤ m ∧ compStep^[k] m = a) ↔ (1 ≤ m ∧ m ≤ 2 ^ k * a) ∧ compStep^[k] m = a
  exact ⟨fun ⟨hm1, hit⟩ => ⟨⟨hm1, compIter_preimage_le_pow hit⟩, hit⟩,
    fun ⟨⟨hm1, _⟩, hit⟩ => ⟨hm1, hit⟩⟩

theorem compPredCount_eq_filter_Icc_card (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    compPredCount k a = ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compStep^[k] m = a)).card := by
  rw [compPredCount, wirschingPredSet_eq_filter_Icc k ha]

/-- Exact `0 mod 3` dead-end spine for `compPredCount`: `3 ∣ a → compPredCount k a = 1`. -/
theorem compPredCount_mod3_zero (k : ℕ) {a : ℕ} (h3 : 3 ∣ a) : compPredCount k a = 1 := by
  rw [compPredCount, wirschingPredSet_mod3_zero k h3, Finset.card_singleton]

/-- Exact universal branching recurrence for `compPredCount` (`∀ a ≥ 1, k ≥ 0`). -/
theorem compPredCount_succ (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    compPredCount (k + 1) a =
      compPredCount k (2 * a) + if a % 3 = 2 then compPredCount k ((2 * a - 1) / 3) else 0 := by
  obtain ⟨hun, hdisj⟩ := wirschingPredSet_succ_top k ha
  unfold compPredCount
  rw [hun, Finset.card_union_of_disjoint hdisj]
  split_ifs <;> simp

/-- Exact dead-end recurrence at `a % 9 = 5`: `compPredCount (k + 1) a = compPredCount k (2 * a) + 1`. -/
theorem compPredCount_succ_dead (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h5 : a % 9 = 5) :
    compPredCount (k + 1) a = compPredCount k (2 * a) + 1 := by
  rw [compPredCount_succ k ha]
  simp only [show a % 3 = 2 by omega, ↓reduceIte]
  have h3dvd : 3 ∣ (2 * a - 1) / 3 := by omega
  rw [compPredCount_mod3_zero k h3dvd]

/-- **Cycle-Free `{1, 2}` Avoidance for Compressed `T`**:
for EVERY `a ≥ 3` and EVERY `k ≥ 0`, every `m ∈ wirschingPredSet k a` satisfies `3 ≤ m`
(ZERO `{1, 2}` cycle collision anywhere in the backward tree!). -/
theorem wirschingPredSet_ge_three (k : ℕ) {a : ℕ} (ha : 3 ≤ a) {m : ℕ}
    (hm : m ∈ wirschingPredSet k a) : 3 ≤ m := by
  induction k generalizing a with
  | zero =>
    rw [wirschingPredSet_zero, Finset.mem_singleton] at hm
    omega
  | succ k ih =>
    obtain ⟨hun, _⟩ := wirschingPredSet_succ_top k (by omega : 1 ≤ a)
    rw [hun, Finset.mem_union] at hm
    rcases hm with h1 | h2
    · exact ih (by omega) h1
    · split_ifs at h2 with hmod
      · exact ih (by omega) h2
      · exact absurd h2 (Finset.notMem_empty m)

/-!
### 1C. Standard Collatz `C^{-k}(a)` Predecessor Set & Count (`stdPredSetAt`, `stdPredCount`)
-/

/-- One-step standard Collatz backward expansion of a `Finset ℕ`:
every `m` lifts to `2 * m`, and whenever `m % 6 = 4`, also to the odd predecessor `(m - 1) / 3`. -/
def stdPredStep (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun m => if m % 6 = 4 then {2 * m, (m - 1) / 3} else {2 * m})

/-- Exact `k`-step positive-integer standard Collatz predecessor set rooted at `a`:
for `a ≥ 1`, `stdPredSetAt k a = {m ≥ 1 | collatzIter k m = a}`. -/
def stdPredSetAt : ℕ → ℕ → Finset ℕ
  | 0, a => {a}
  | k + 1, a => stdPredStep (stdPredSetAt k a)

/-- Exact depth-`k` positive-integer predecessor count `N_k^{std}(a) = |{m ≥ 1 | C^[k] m = a}|`. -/
def stdPredCount (k a : ℕ) : ℕ :=
  (stdPredSetAt k a).card

theorem stdPredSetAt_zero (a : ℕ) : stdPredSetAt 0 a = {a} := rfl

theorem stdPredSetAt_succ (k a : ℕ) : stdPredSetAt (k + 1) a = stdPredStep (stdPredSetAt k a) := rfl

theorem stdPredCount_zero (a : ℕ) : stdPredCount 0 a = 1 := by
  simp [stdPredCount, stdPredSetAt_zero]

private theorem collatzStep_eq_iff_pred {x m : ℕ} (hm : 1 ≤ m) :
    (1 ≤ x ∧ collatzStep x = m) ↔ (x = 2 * m ∨ (m % 6 = 4 ∧ x = (m - 1) / 3)) := by
  constructor
  · rintro ⟨hx, hstep⟩
    unfold collatzStep at hstep
    by_cases hev : x % 2 = 0
    · simp only [hev, ↓reduceIte] at hstep
      left; omega
    · simp only [hev, ↓reduceIte] at hstep
      right; omega
  · rintro (rfl | ⟨hmod, rfl⟩)
    · refine ⟨by omega, ?_⟩
      unfold collatzStep
      simp [show (2 * m) % 2 = 0 by omega]
    · have hm4 : 4 ≤ m := by omega
      have hodd : ((m - 1) / 3) % 2 = 1 := by omega
      refine ⟨by omega, ?_⟩
      unfold collatzStep
      simp only [show ¬ ((m - 1) / 3) % 2 = 0 by omega, ↓reduceIte]
      omega

/-- Exact membership characterization for `stdPredSetAt k a` (`a ≥ 1`). -/
theorem mem_stdPredSetAt_iff (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (x : ℕ) :
    x ∈ stdPredSetAt k a ↔ 1 ≤ x ∧ collatzIter k x = a := by
  induction k generalizing x with
  | zero =>
    simp only [stdPredSetAt_zero, Finset.mem_singleton, collatzIter_zero]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  | succ k ih =>
    rw [stdPredSetAt_succ, stdPredStep, Finset.mem_biUnion]
    constructor
    · rintro ⟨m, hm_mem, hx_mem⟩
      have hm := (ih m).mp hm_mem
      have hpred : x = 2 * m ∨ (m % 6 = 4 ∧ x = (m - 1) / 3) := by
        split_ifs at hx_mem with h6
        · rcases Finset.mem_insert.mp hx_mem with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h6, Finset.mem_singleton.mp h2⟩
        · exact Or.inl (Finset.mem_singleton.mp hx_mem)
      have hx := (collatzStep_eq_iff_pred hm.1).mpr hpred
      rw [collatzIter_succ, hx.2]
      exact ⟨hx.1, hm.2⟩
    · rintro ⟨hx, hiter⟩
      rw [collatzIter_succ] at hiter
      have hcs_pos : 1 ≤ collatzStep x := collatzStep_pos (by omega)
      have hmem_cs : collatzStep x ∈ stdPredSetAt k a := (ih (collatzStep x)).mpr ⟨hcs_pos, hiter⟩
      refine ⟨collatzStep x, hmem_cs, ?_⟩
      rcases (collatzStep_eq_iff_pred hcs_pos).mp ⟨hx, rfl⟩ with h1 | ⟨hmod, h2⟩
      · split_ifs
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · exact Finset.mem_singleton.mpr h1
      · simp only [hmod, ↓reduceIte]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h2)

private lemma collatzIter_preimage_le_pow {k m a : ℕ} (h : collatzIter k m = a) : m ≤ 2 ^ k * a := by
  induction k generalizing m with
  | zero => simp [collatzIter_zero] at h; omega
  | succ k ih =>
    rw [collatzIter_succ] at h
    have hcs := ih h
    have hm_le : m ≤ 2 * collatzStep m := by
      unfold collatzStep; split_ifs <;> omega
    rw [pow_succ']
    nlinarith

theorem stdPredSetAt_eq_filter_Icc (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    stdPredSetAt k a = (Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a) := by
  ext m
  rw [mem_stdPredSetAt_iff k ha, Finset.mem_filter, Finset.mem_Icc]
  change (1 ≤ m ∧ collatzStep^[k] m = a) ↔ (1 ≤ m ∧ m ≤ 2 ^ k * a) ∧ collatzStep^[k] m = a
  exact ⟨fun ⟨hm1, hit⟩ => ⟨⟨hm1, collatzIter_preimage_le_pow hit⟩, hit⟩,
    fun ⟨⟨hm1, _⟩, hit⟩ => ⟨hm1, hit⟩⟩

theorem stdPredCount_eq_filter_Icc_card (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    stdPredCount k a = ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card := by
  rw [stdPredCount, stdPredSetAt_eq_filter_Icc k ha]

/-- Exact `0 mod 3` dead-end spine for standard Collatz `C`. -/
theorem stdPredSetAt_mod3_zero (k : ℕ) {a : ℕ} (h3 : 3 ∣ a) :
    stdPredSetAt k a = {2 ^ k * a} := by
  induction k with
  | zero => simp [stdPredSetAt_zero]
  | succ k ih =>
    rw [stdPredSetAt_succ, ih, stdPredStep, Finset.singleton_biUnion]
    have hmod : (2 ^ k * a) % 3 = 0 := by
      rcases h3 with ⟨q, rfl⟩
      have : 2 ^ k * (3 * q) = 3 * (2 ^ k * q) := by ring
      omega
    simp only [show ¬ (2 ^ k * a) % 6 = 4 by omega, ↓reduceIte]
    congr 1; rw [pow_succ']; ring

theorem stdPredCount_mod3_zero (k : ℕ) {a : ℕ} (h3 : 3 ∣ a) : stdPredCount k a = 1 := by
  rw [stdPredCount, stdPredSetAt_mod3_zero k h3, Finset.card_singleton]

/-- Exact top-down decomposition of `stdPredSetAt (k + 1) a` (`a ≥ 1`). -/
theorem stdPredSetAt_succ_top (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    stdPredSetAt (k + 1) a =
      stdPredSetAt k (2 * a) ∪
        (if a % 6 = 4 then stdPredSetAt k ((a - 1) / 3) else ∅) ∧
    Disjoint (stdPredSetAt k (2 * a))
      (if a % 6 = 4 then stdPredSetAt k ((a - 1) / 3) else ∅) := by
  constructor
  · ext x
    rw [mem_stdPredSetAt_iff (k + 1) ha, Finset.mem_union,
        mem_stdPredSetAt_iff k (by omega : 1 ≤ 2 * a)]
    constructor
    · rintro ⟨hx, hiter⟩
      rw [collatzIter_succ'] at hiter
      have hcs_pos : 1 ≤ collatzIter k x := collatzIter_pos (by omega) k
      rcases (collatzStep_eq_iff_pred ha).mp ⟨hcs_pos, hiter⟩ with h1 | ⟨hmod, h2⟩
      · exact Or.inl ⟨hx, h1⟩
      · right
        simp only [hmod, ↓reduceIte]
        exact (mem_stdPredSetAt_iff k (by omega : 1 ≤ (a - 1) / 3) x).mpr ⟨hx, h2⟩
    · rintro (⟨hx, hiter⟩ | h2)
      · refine ⟨hx, ?_⟩
        rw [collatzIter_succ', hiter]
        exact ((collatzStep_eq_iff_pred ha).mpr (Or.inl rfl)).2
      · split_ifs at h2 with hmod
        · obtain ⟨hx, hiter⟩ := (mem_stdPredSetAt_iff k (by omega : 1 ≤ (a - 1) / 3) x).mp h2
          refine ⟨hx, ?_⟩
          rw [collatzIter_succ', hiter]
          exact ((collatzStep_eq_iff_pred ha).mpr (Or.inr ⟨hmod, rfl⟩)).2
        · exact absurd h2 (Finset.notMem_empty x)
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    split_ifs at hx2 with hmod
    · have h1 := ((mem_stdPredSetAt_iff k (by omega : 1 ≤ 2 * a) x).mp hx1).2
      have h2 := ((mem_stdPredSetAt_iff k (by omega : 1 ≤ (a - 1) / 3) x).mp hx2).2
      omega
    · exact Finset.notMem_empty x hx2

theorem stdPredCount_succ (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    stdPredCount (k + 1) a =
      stdPredCount k (2 * a) + if a % 6 = 4 then stdPredCount k ((a - 1) / 3) else 0 := by
  obtain ⟨hun, hdisj⟩ := stdPredSetAt_succ_top k ha
  unfold stdPredCount
  rw [hun, Finset.card_union_of_disjoint hdisj]
  split_ifs <;> simp

theorem stdPredCount_succ_dead (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h10 : a % 18 = 10) :
    stdPredCount (k + 1) a = stdPredCount k (2 * a) + 1 := by
  rw [stdPredCount_succ k ha]
  simp only [show a % 6 = 4 by omega, ↓reduceIte]
  have h3dvd : 3 ∣ (a - 1) / 3 := by omega
  rw [stdPredCount_mod3_zero k h3dvd]

/-- **Cycle-Free `{1, 2, 4}` Avoidance for Standard `C`**:
for EVERY `a ≥ 5` and EVERY `k ≥ 0`, every `m ∈ stdPredSetAt k a` avoids `{1, 2, 4}`
(ZERO `{1, 2, 4}` cycle collision anywhere in the backward tree!). -/
theorem stdPredSetAt_avoid_cycle (k : ℕ) {a : ℕ} (ha : 5 ≤ a) {m : ℕ}
    (hm : m ∈ stdPredSetAt k a) : m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4 := by
  -- Stronger invariant: every node `m` in `stdPredSetAt k a` satisfies `5 ≤ m ∨ 3 ∣ m`!
  have hinv : ∀ j : ℕ, ∀ b : ℕ, 1 ≤ b → (5 ≤ b ∨ 3 ∣ b) →
      ∀ x ∈ stdPredSetAt j b, 5 ≤ x ∨ 3 ∣ x := by
    intro j
    induction j with
    | zero =>
      intro b _ hb x hx
      rw [stdPredSetAt_zero, Finset.mem_singleton] at hx
      rwa [hx]
    | succ j ih =>
      intro b hb1 hb x hx
      obtain ⟨hun, _⟩ := stdPredSetAt_succ_top j hb1
      rw [hun, Finset.mem_union] at hx
      rcases hx with h1 | h2
      · apply ih (2 * b) (by omega) _ x h1
        rcases hb with h5 | ⟨q, rfl⟩
        · left; omega
        · right; exact ⟨2 * q, by ring⟩
      · split_ifs at h2 with hmod
        · have hb5 : 5 ≤ b := by
            rcases hb with h5 | ⟨q, rfl⟩
            · exact h5
            · omega
          apply ih ((b - 1) / 3) (by omega) _ x h2
          by_cases hb10 : b = 10
          · subst hb10; right; decide
          · left; omega
        · exact absurd h2 (Finset.notMem_empty x)
  have hres := hinv k a (by omega) (Or.inl ha) m hm
  rcases hres with h5 | ⟨q, hq⟩ <;> omega

/-!
### 1D. Compressed `3x - 1` Predecessor Set & Count (`compNegPredSetAt`, `compNegPredCount`)
-/

/-- One-step compressed `3x - 1` backward expansion of a `Finset ℕ`:
every `m` lifts to `2 * m`, and whenever `m % 3 = 1`, also to the odd predecessor `(2 * m + 1) / 3`. -/
def compNegPredStep (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun m => if m % 3 = 1 then {2 * m, (2 * m + 1) / 3} else {2 * m})

/-- Exact `k`-step positive-integer compressed `3x - 1` predecessor set rooted at `a`. -/
def compNegPredSetAt : ℕ → ℕ → Finset ℕ
  | 0, a => {a}
  | k + 1, a => compNegPredStep (compNegPredSetAt k a)

/-- Exact depth-`k` positive-integer predecessor count `N_k^{3x-1}(a) = |{m ≥ 1 | T_{-}^[k] m = a}|`. -/
def compNegPredCount (k a : ℕ) : ℕ :=
  (compNegPredSetAt k a).card

theorem compNegPredSetAt_zero (a : ℕ) : compNegPredSetAt 0 a = {a} := rfl

theorem compNegPredSetAt_succ (k a : ℕ) :
    compNegPredSetAt (k + 1) a = compNegPredStep (compNegPredSetAt k a) := rfl

theorem compNegPredCount_zero (a : ℕ) : compNegPredCount 0 a = 1 := by
  simp [compNegPredCount, compNegPredSetAt_zero]

private theorem compNegStep_eq_iff_pred {x m : ℕ} (hm : 1 ≤ m) :
    (1 ≤ x ∧ compNegStep x = m) ↔ (x = 2 * m ∨ (m % 3 = 1 ∧ x = (2 * m + 1) / 3)) := by
  constructor
  · rintro ⟨hx, hstep⟩
    unfold compNegStep at hstep
    by_cases hev : x % 2 = 0
    · simp only [hev, ↓reduceIte] at hstep
      left; omega
    · simp only [hev, ↓reduceIte] at hstep
      right; omega
  · rintro (rfl | ⟨hmod, rfl⟩)
    · refine ⟨by omega, ?_⟩
      unfold compNegStep
      simp [show (2 * m) % 2 = 0 by omega]
    · have hodd : ((2 * m + 1) / 3) % 2 = 1 := by omega
      refine ⟨by omega, ?_⟩
      unfold compNegStep
      simp only [show ¬ ((2 * m + 1) / 3) % 2 = 0 by omega, ↓reduceIte]
      omega

theorem mem_compNegPredSetAt_iff (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (x : ℕ) :
    x ∈ compNegPredSetAt k a ↔ 1 ≤ x ∧ compNegIter k x = a := by
  induction k generalizing x with
  | zero =>
    simp only [compNegPredSetAt_zero, Finset.mem_singleton, compNegIter_zero]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  | succ k ih =>
    rw [compNegPredSetAt_succ, compNegPredStep, Finset.mem_biUnion]
    constructor
    · rintro ⟨m, hm_mem, hx_mem⟩
      have hm := (ih m).mp hm_mem
      have hpred : x = 2 * m ∨ (m % 3 = 1 ∧ x = (2 * m + 1) / 3) := by
        split_ifs at hx_mem with h3
        · rcases Finset.mem_insert.mp hx_mem with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h3, Finset.mem_singleton.mp h2⟩
        · exact Or.inl (Finset.mem_singleton.mp hx_mem)
      have hx := (compNegStep_eq_iff_pred hm.1).mpr hpred
      rw [compNegIter_succ, hx.2]
      exact ⟨hx.1, hm.2⟩
    · rintro ⟨hx, hiter⟩
      rw [compNegIter_succ] at hiter
      have hcs_pos : 1 ≤ compNegStep x := by
        unfold compNegStep; split_ifs <;> omega
      have hmem_cs : compNegStep x ∈ compNegPredSetAt k a := (ih (compNegStep x)).mpr ⟨hcs_pos, hiter⟩
      refine ⟨compNegStep x, hmem_cs, ?_⟩
      rcases (compNegStep_eq_iff_pred hcs_pos).mp ⟨hx, rfl⟩ with h1 | ⟨hmod, h2⟩
      · split_ifs
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · exact Finset.mem_singleton.mpr h1
      · simp only [hmod, ↓reduceIte]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h2)

private lemma compNegIter_preimage_le_pow {k m a : ℕ} (h : compNegIter k m = a) : m ≤ 2 ^ k * a := by
  induction k generalizing m with
  | zero => simp [compNegIter_zero] at h; omega
  | succ k ih =>
    rw [compNegIter_succ] at h
    have hcs := ih h
    have hm_le : m ≤ 2 * compNegStep m := by
      unfold compNegStep; split_ifs <;> omega
    rw [pow_succ']
    nlinarith

theorem compNegPredSetAt_eq_filter_Icc (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    compNegPredSetAt k a = (Finset.Icc 1 (2 ^ k * a)).filter (fun m => compNegStep^[k] m = a) := by
  ext m
  rw [mem_compNegPredSetAt_iff k ha, Finset.mem_filter, Finset.mem_Icc]
  change (1 ≤ m ∧ compNegStep^[k] m = a) ↔ (1 ≤ m ∧ m ≤ 2 ^ k * a) ∧ compNegStep^[k] m = a
  exact ⟨fun ⟨hm1, hit⟩ => ⟨⟨hm1, compNegIter_preimage_le_pow hit⟩, hit⟩,
    fun ⟨⟨hm1, _⟩, hit⟩ => ⟨hm1, hit⟩⟩

theorem compNegPredCount_eq_filter_Icc_card (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    compNegPredCount k a = ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compNegStep^[k] m = a)).card := by
  rw [compNegPredCount, compNegPredSetAt_eq_filter_Icc k ha]

theorem compNegPredSetAt_mod3_zero (k : ℕ) {a : ℕ} (h3 : 3 ∣ a) :
    compNegPredSetAt k a = {2 ^ k * a} := by
  induction k with
  | zero => simp [compNegPredSetAt_zero]
  | succ k ih =>
    rw [compNegPredSetAt_succ, ih, compNegPredStep, Finset.singleton_biUnion]
    have hmod : (2 ^ k * a) % 3 = 0 := by
      rcases h3 with ⟨q, rfl⟩
      have : 2 ^ k * (3 * q) = 3 * (2 ^ k * q) := by ring
      omega
    simp only [show ¬ (2 ^ k * a) % 3 = 1 by omega, ↓reduceIte]
    congr 1; rw [pow_succ']; ring

theorem compNegPredCount_mod3_zero (k : ℕ) {a : ℕ} (h3 : 3 ∣ a) : compNegPredCount k a = 1 := by
  rw [compNegPredCount, compNegPredSetAt_mod3_zero k h3, Finset.card_singleton]

private lemma compNegIter_pos {k x : ℕ} (hx : 1 ≤ x) : 1 ≤ compNegIter k x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [compNegIter_succ]
    exact ih (by unfold compNegStep; split_ifs <;> omega)

theorem compNegPredSetAt_succ_top (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    compNegPredSetAt (k + 1) a =
      compNegPredSetAt k (2 * a) ∪
        (if a % 3 = 1 then compNegPredSetAt k ((2 * a + 1) / 3) else ∅) ∧
    Disjoint (compNegPredSetAt k (2 * a))
      (if a % 3 = 1 then compNegPredSetAt k ((2 * a + 1) / 3) else ∅) := by
  constructor
  · ext x
    rw [mem_compNegPredSetAt_iff (k + 1) ha, Finset.mem_union,
        mem_compNegPredSetAt_iff k (by omega : 1 ≤ 2 * a)]
    constructor
    · rintro ⟨hx, hiter⟩
      rw [compNegIter_succ'] at hiter
      have hcs_pos : 1 ≤ compNegIter k x := compNegIter_pos hx
      rcases (compNegStep_eq_iff_pred ha).mp ⟨hcs_pos, hiter⟩ with h1 | ⟨hmod, h2⟩
      · exact Or.inl ⟨hx, h1⟩
      · right
        simp only [hmod, ↓reduceIte]
        exact (mem_compNegPredSetAt_iff k (by omega : 1 ≤ (2 * a + 1) / 3) x).mpr ⟨hx, h2⟩
    · rintro (⟨hx, hiter⟩ | h2)
      · refine ⟨hx, ?_⟩
        rw [compNegIter_succ', hiter]
        exact ((compNegStep_eq_iff_pred ha).mpr (Or.inl rfl)).2
      · split_ifs at h2 with hmod
        · obtain ⟨hx, hiter⟩ := (mem_compNegPredSetAt_iff k (by omega : 1 ≤ (2 * a + 1) / 3) x).mp h2
          refine ⟨hx, ?_⟩
          rw [compNegIter_succ', hiter]
          exact ((compNegStep_eq_iff_pred ha).mpr (Or.inr ⟨hmod, rfl⟩)).2
        · exact absurd h2 (Finset.notMem_empty x)
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    split_ifs at hx2 with hmod
    · have h1 := ((mem_compNegPredSetAt_iff k (by omega : 1 ≤ 2 * a) x).mp hx1).2
      have h2 := ((mem_compNegPredSetAt_iff k (by omega : 1 ≤ (2 * a + 1) / 3) x).mp hx2).2
      omega
    · exact Finset.notMem_empty x hx2

theorem compNegPredCount_succ (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    compNegPredCount (k + 1) a =
      compNegPredCount k (2 * a) + if a % 3 = 1 then compNegPredCount k ((2 * a + 1) / 3) else 0 := by
  obtain ⟨hun, hdisj⟩ := compNegPredSetAt_succ_top k ha
  unfold compNegPredCount
  rw [hun, Finset.card_union_of_disjoint hdisj]
  split_ifs <;> simp

theorem compNegPredCount_succ_dead (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h4 : a % 9 = 4) :
    compNegPredCount (k + 1) a = compNegPredCount k (2 * a) + 1 := by
  rw [compNegPredCount_succ k ha]
  simp only [show a % 3 = 1 by omega, ↓reduceIte]
  have h3dvd : 3 ∣ (2 * a + 1) / 3 := by omega
  rw [compNegPredCount_mod3_zero k h3dvd]

/-!
### 1E. Compressed `5x + 1` Predecessor Set & Count (`comp5PredSetAt`, `comp5PredCount`)
-/

/-- One-step compressed `5x + 1` backward expansion of a `Finset ℕ`:
every `m` lifts to `2 * m`, and whenever `m % 5 = 3`, also to the odd predecessor `(2 * m - 1) / 5`. -/
def comp5PredStep (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun m => if m % 5 = 3 then {2 * m, (2 * m - 1) / 5} else {2 * m})

/-- Exact `k`-step positive-integer compressed `5x + 1` predecessor set rooted at `a`. -/
def comp5PredSetAt : ℕ → ℕ → Finset ℕ
  | 0, a => {a}
  | k + 1, a => comp5PredStep (comp5PredSetAt k a)

/-- Exact depth-`k` positive-integer predecessor count `N_k^{(5)}(a) = |{m ≥ 1 | T_5^[k] m = a}|`. -/
def comp5PredCount (k a : ℕ) : ℕ :=
  (comp5PredSetAt k a).card

theorem comp5PredSetAt_zero (a : ℕ) : comp5PredSetAt 0 a = {a} := rfl

theorem comp5PredSetAt_succ (k a : ℕ) :
    comp5PredSetAt (k + 1) a = comp5PredStep (comp5PredSetAt k a) := rfl

theorem comp5PredCount_zero (a : ℕ) : comp5PredCount 0 a = 1 := by
  simp [comp5PredCount, comp5PredSetAt_zero]

private theorem comp5Step_eq_iff_pred {x m : ℕ} (hm : 1 ≤ m) :
    (1 ≤ x ∧ comp5Step x = m) ↔ (x = 2 * m ∨ (m % 5 = 3 ∧ x = (2 * m - 1) / 5)) := by
  constructor
  · rintro ⟨hx, hstep⟩
    unfold comp5Step at hstep
    by_cases hev : x % 2 = 0
    · simp only [hev, ↓reduceIte] at hstep
      left; omega
    · simp only [hev, ↓reduceIte] at hstep
      right; omega
  · rintro (rfl | ⟨hmod, rfl⟩)
    · refine ⟨by omega, ?_⟩
      unfold comp5Step
      simp [show (2 * m) % 2 = 0 by omega]
    · have hm3 : 3 ≤ m := by omega
      have hodd : ((2 * m - 1) / 5) % 2 = 1 := by omega
      refine ⟨by omega, ?_⟩
      unfold comp5Step
      simp only [show ¬ ((2 * m - 1) / 5) % 2 = 0 by omega, ↓reduceIte]
      omega

theorem mem_comp5PredSetAt_iff (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (x : ℕ) :
    x ∈ comp5PredSetAt k a ↔ 1 ≤ x ∧ comp5Iter k x = a := by
  induction k generalizing x with
  | zero =>
    simp only [comp5PredSetAt_zero, Finset.mem_singleton, comp5Iter_zero]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  | succ k ih =>
    rw [comp5PredSetAt_succ, comp5PredStep, Finset.mem_biUnion]
    constructor
    · rintro ⟨m, hm_mem, hx_mem⟩
      have hm := (ih m).mp hm_mem
      have hpred : x = 2 * m ∨ (m % 5 = 3 ∧ x = (2 * m - 1) / 5) := by
        split_ifs at hx_mem with h5
        · rcases Finset.mem_insert.mp hx_mem with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h5, Finset.mem_singleton.mp h2⟩
        · exact Or.inl (Finset.mem_singleton.mp hx_mem)
      have hx := (comp5Step_eq_iff_pred hm.1).mpr hpred
      rw [comp5Iter_succ, hx.2]
      exact ⟨hx.1, hm.2⟩
    · rintro ⟨hx, hiter⟩
      rw [comp5Iter_succ] at hiter
      have hcs_pos : 1 ≤ comp5Step x := by
        unfold comp5Step; split_ifs <;> omega
      have hmem_cs : comp5Step x ∈ comp5PredSetAt k a := (ih (comp5Step x)).mpr ⟨hcs_pos, hiter⟩
      refine ⟨comp5Step x, hmem_cs, ?_⟩
      rcases (comp5Step_eq_iff_pred hcs_pos).mp ⟨hx, rfl⟩ with h1 | ⟨hmod, h2⟩
      · split_ifs
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · exact Finset.mem_singleton.mpr h1
      · simp only [hmod, ↓reduceIte]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h2)

private lemma comp5Iter_preimage_le_pow {k m a : ℕ} (h : comp5Iter k m = a) : m ≤ 2 ^ k * a := by
  induction k generalizing m with
  | zero => simp [comp5Iter_zero] at h; omega
  | succ k ih =>
    rw [comp5Iter_succ] at h
    have hcs := ih h
    have hm_le : m ≤ 2 * comp5Step m := by
      unfold comp5Step; split_ifs <;> omega
    rw [pow_succ']
    nlinarith

theorem comp5PredSetAt_eq_filter_Icc (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    comp5PredSetAt k a = (Finset.Icc 1 (2 ^ k * a)).filter (fun m => comp5Step^[k] m = a) := by
  ext m
  rw [mem_comp5PredSetAt_iff k ha, Finset.mem_filter, Finset.mem_Icc]
  change (1 ≤ m ∧ comp5Step^[k] m = a) ↔ (1 ≤ m ∧ m ≤ 2 ^ k * a) ∧ comp5Step^[k] m = a
  exact ⟨fun ⟨hm1, hit⟩ => ⟨⟨hm1, comp5Iter_preimage_le_pow hit⟩, hit⟩,
    fun ⟨⟨hm1, _⟩, hit⟩ => ⟨hm1, hit⟩⟩

theorem comp5PredCount_eq_filter_Icc_card (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    comp5PredCount k a = ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => comp5Step^[k] m = a)).card := by
  rw [comp5PredCount, comp5PredSetAt_eq_filter_Icc k ha]

theorem comp5PredSetAt_mod5_zero (k : ℕ) {a : ℕ} (h5 : 5 ∣ a) :
    comp5PredSetAt k a = {2 ^ k * a} := by
  induction k with
  | zero => simp [comp5PredSetAt_zero]
  | succ k ih =>
    rw [comp5PredSetAt_succ, ih, comp5PredStep, Finset.singleton_biUnion]
    have hmod : (2 ^ k * a) % 5 = 0 := by
      rcases h5 with ⟨q, rfl⟩
      have : 2 ^ k * (5 * q) = 5 * (2 ^ k * q) := by ring
      omega
    simp only [show ¬ (2 ^ k * a) % 5 = 3 by omega, ↓reduceIte]
    congr 1; rw [pow_succ']; ring

theorem comp5PredCount_mod5_zero (k : ℕ) {a : ℕ} (h5 : 5 ∣ a) : comp5PredCount k a = 1 := by
  rw [comp5PredCount, comp5PredSetAt_mod5_zero k h5, Finset.card_singleton]

private lemma comp5Iter_pos {k x : ℕ} (hx : 1 ≤ x) : 1 ≤ comp5Iter k x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [comp5Iter_succ]
    exact ih (by unfold comp5Step; split_ifs <;> omega)

theorem comp5PredSetAt_succ_top (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    comp5PredSetAt (k + 1) a =
      comp5PredSetAt k (2 * a) ∪
        (if a % 5 = 3 then comp5PredSetAt k ((2 * a - 1) / 5) else ∅) ∧
    Disjoint (comp5PredSetAt k (2 * a))
      (if a % 5 = 3 then comp5PredSetAt k ((2 * a - 1) / 5) else ∅) := by
  constructor
  · ext x
    rw [mem_comp5PredSetAt_iff (k + 1) ha, Finset.mem_union,
        mem_comp5PredSetAt_iff k (by omega : 1 ≤ 2 * a)]
    constructor
    · rintro ⟨hx, hiter⟩
      rw [comp5Iter_succ'] at hiter
      have hcs_pos : 1 ≤ comp5Iter k x := comp5Iter_pos hx
      rcases (comp5Step_eq_iff_pred ha).mp ⟨hcs_pos, hiter⟩ with h1 | ⟨hmod, h2⟩
      · exact Or.inl ⟨hx, h1⟩
      · right
        simp only [hmod, ↓reduceIte]
        exact (mem_comp5PredSetAt_iff k (by omega : 1 ≤ (2 * a - 1) / 5) x).mpr ⟨hx, h2⟩
    · rintro (⟨hx, hiter⟩ | h2)
      · refine ⟨hx, ?_⟩
        rw [comp5Iter_succ', hiter]
        exact ((comp5Step_eq_iff_pred ha).mpr (Or.inl rfl)).2
      · split_ifs at h2 with hmod
        · obtain ⟨hx, hiter⟩ := (mem_comp5PredSetAt_iff k (by omega : 1 ≤ (2 * a - 1) / 5) x).mp h2
          refine ⟨hx, ?_⟩
          rw [comp5Iter_succ', hiter]
          exact ((comp5Step_eq_iff_pred ha).mpr (Or.inr ⟨hmod, rfl⟩)).2
        · exact absurd h2 (Finset.notMem_empty x)
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    split_ifs at hx2 with hmod
    · have h1 := ((mem_comp5PredSetAt_iff k (by omega : 1 ≤ 2 * a) x).mp hx1).2
      have h2 := ((mem_comp5PredSetAt_iff k (by omega : 1 ≤ (2 * a - 1) / 5) x).mp hx2).2
      omega
    · exact Finset.notMem_empty x hx2

theorem comp5PredCount_succ (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    comp5PredCount (k + 1) a =
      comp5PredCount k (2 * a) + if a % 5 = 3 then comp5PredCount k ((2 * a - 1) / 5) else 0 := by
  obtain ⟨hun, hdisj⟩ := comp5PredSetAt_succ_top k ha
  unfold comp5PredCount
  rw [hun, Finset.card_union_of_disjoint hdisj]
  split_ifs <;> simp

theorem comp5PredCount_succ_dead (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h13 : a % 25 = 13) :
    comp5PredCount (k + 1) a = comp5PredCount k (2 * a) + 1 := by
  rw [comp5PredCount_succ k ha]
  simp only [show a % 5 = 3 by omega, ↓reduceIte]
  have h5dvd : 5 ∣ (2 * a - 1) / 5 := by omega
  rw [comp5PredCount_mod5_zero k h5dvd]

end ExactBackwardTrees


/-!
## §2. Pure-`ℕ` Applegate–Lagarias Bounds for Compressed `3x + 1` & Zero-Extra-Array `3x - 1` Reflection
-/

section CompressedAndReflectionBounds

/-!
### 2A. Pure-Kernel Grid Verifier (`allShift`, `allGrid`) & Pure-`ℕ` to `ℝ` Conversion
-/

/-- Pure-kernel row range checker: checks `f (base + j) = true` for all `j < n`. -/
def allShift (f : ℕ → Bool) (base : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => f (base + n) && allShift f base n

/-- Pure-kernel 2D grid checker: checks `f x = true` for all `x < rows * stride` with recursion
depth `max rows stride` (staying tiny without needing any option overrides!). -/
def allGrid (f : ℕ → Bool) (stride : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 => allShift f (r * stride) stride && allGrid f stride r

theorem allShift_spec {f : ℕ → Bool} {base n : ℕ} (h : allShift f base n = true) :
    ∀ j, j < n → f (base + j) = true := by
  induction n with
  | zero => intro j hj; omega
  | succ m ih =>
    simp only [allShift, Bool.and_eq_true] at h
    intro j hj
    by_cases hjm : j = m
    · subst hjm; exact h.1
    · exact ih h.2 j (by omega)

theorem allGrid_spec {f : ℕ → Bool} {stride rows : ℕ} (h : allGrid f stride rows = true) :
    ∀ x, x < rows * stride → f x = true := by
  induction rows with
  | zero => intro x hx; simp at hx
  | succ r ih =>
    simp only [allGrid, Bool.and_eq_true] at h
    intro x hx
    by_cases hlt : x < r * stride
    · exact ih h.2 x hlt
    · have hsub : x - r * stride < stride := by
        have : (r + 1) * stride = r * stride + stride := by ring
        omega
      have heq : r * stride + (x - r * stride) = x := by omega
      rw [← heq]
      exact allShift_spec h.1 (x - r * stride) hsub

private lemma real_lb_of_pure_nat {P Q vmin vmax k N : ℕ} (hQ : 0 < Q) (hvmax : 0 < vmax)
    (h : P ^ k * vmin ≤ Q ^ k * vmax * N) :
    ((vmin : ℝ) / (vmax : ℝ)) * ((P : ℝ) / (Q : ℝ)) ^ k ≤ (N : ℝ) := by
  have hR : (P : ℝ) ^ k * (vmin : ℝ) ≤ (Q : ℝ) ^ k * (vmax : ℝ) * (N : ℝ) := by
    exact_mod_cast h
  have hQk : (0 : ℝ) < (Q : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hQ) k
  have hvm : (0 : ℝ) < (vmax : ℝ) := Nat.cast_pos.mpr hvmax
  rw [div_pow, ← mul_div_mul_comm, div_le_iff₀ (mul_pos hvm hQk)]
  linarith

private lemma real_ub_of_pure_nat {P Q wmax k N : ℕ} (hQ : 0 < Q)
    (h : Q ^ k * N ≤ P ^ k * wmax) :
    (N : ℝ) ≤ (wmax : ℝ) * ((P : ℝ) / (Q : ℝ)) ^ k := by
  have hR : (Q : ℝ) ^ k * (N : ℝ) ≤ (P : ℝ) ^ k * (wmax : ℝ) := by
    exact_mod_cast h
  have hQk : (0 : ℝ) < (Q : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hQ) k
  rw [div_pow, mul_div_assoc', le_div_iff₀ hQk]
  linarith

/-!
### 2B. General Modular Pure-`ℕ` Induction for Compressed `3x + 1` & Zero-Extra-Array `3x - 1` Reflection
-/

/-- Pure-kernel Boolean verifier for a compressed `3x + 1` lower Perron certificate on `mod M` (`M = 3 * Mp`). -/
def checkCompLb (M Mp P Q vmin vmax : ℕ) (v : ℕ → ℕ) (r : ℕ) : Bool :=
  if r % 3 == 0 then true
  else
    let ev := v ((2 * r) % M)
    let rhs :=
      if r % 9 == 2 || r % 9 == 8 then
        let b := ((2 * r - 1) / 3) % Mp
        ev + min (v b) (min (v (b + Mp)) (v (b + 2 * Mp)))
      else ev
    Nat.ble vmin (v r) && Nat.ble (v r) vmax && Nat.ble (P * v r) (Q * rhs)

/-- Pure-kernel Boolean verifier for a compressed `3x + 1` `C = 1` upper Perron certificate on `mod M`. -/
def checkCompUb (M Mp P Q wmin wmax : ℕ) (w : ℕ → ℕ) (r : ℕ) : Bool :=
  if r % 3 == 0 then true
  else
    let ev := w ((2 * r) % M)
    let ok :=
      if r % 9 == 5 then
        Nat.ble (Q * ev + Q) (P * w r)
      else if r % 9 == 2 || r % 9 == 8 then
        let b := ((2 * r - 1) / 3) % Mp
        let mx := max (w b) (max (w (b + Mp)) (w (b + 2 * Mp)))
        Nat.ble (Q * (ev + mx)) (P * w r)
      else
        Nat.ble (Q * ev) (P * w r)
    Nat.ble wmin (w r) && Nat.ble (w r) wmax && ok

private lemma mod_three_dvd_of_mul {M Mp a : ℕ} (hM : M = 3 * Mp) : (a % M) % 3 = a % 3 :=
  Nat.mod_mod_of_dvd a ⟨Mp, hM⟩

private lemma mod_nine_dvd_of_mul {M Mp a : ℕ} (hM : M = 3 * Mp) (h3Mp : 3 ∣ Mp) :
    (a % M) % 9 = a % 9 := by
  rcases h3Mp with ⟨q, rfl⟩
  exact Nat.mod_mod_of_dvd a ⟨q, by omega⟩

private lemma comp_odd_lift_mem {M Mp a : ℕ} (hM : M = 3 * Mp) (hMp : 0 < Mp)
    (hmod2 : a % 3 = 2) :
    let r := a % M
    let b := ((2 * r - 1) / 3) % Mp
    let c := (2 * a - 1) / 3
    c % M = b ∨ c % M = b + Mp ∨ c % M = b + 2 * Mp := by
  dsimp only
  set r := a % M
  have hr2 : r % 3 = 2 := by rw [mod_three_dvd_of_mul hM]; exact hmod2
  set q := a / M
  have ha_decomp : a = M * q + r := (Nat.div_add_mod a M).symm
  have hc_eq : (2 * a - 1) / 3 = 2 * Mp * q + (2 * r - 1) / 3 := by
    have h2a : 2 * a = 3 * (2 * Mp * q) + 2 * r := by rw [ha_decomp, hM]; ring
    have hnum : 2 * a - 1 = 3 * (2 * Mp * q) + (2 * r - 1) := by omega
    rw [hnum, Nat.mul_add_div (by decide : 0 < 3)]
  have hc_mod : ((2 * a - 1) / 3) % Mp = ((2 * r - 1) / 3) % Mp := by
    rw [hc_eq, show 2 * Mp * q = Mp * (2 * q) by ring, Nat.mul_add_mod]
  have hdvd : Mp ∣ M := ⟨3, by omega⟩
  set x := ((2 * a - 1) / 3) % M
  have hx_lt : x < 3 * Mp := by rw [← hM]; exact Nat.mod_lt _ (by omega)
  have hx_mod : x % Mp = ((2 * r - 1) / 3) % Mp := by
    rw [Nat.mod_mod_of_dvd _ hdvd, hc_mod]
  have hx_div : x / Mp < 3 := (Nat.div_lt_iff_lt_mul hMp).mpr hx_lt
  have hx_dec : x = Mp * (x / Mp) + x % Mp := (Nat.div_add_mod x Mp).symm
  have hcases : x / Mp = 0 ∨ x / Mp = 1 ∨ x / Mp = 2 :=
    (by intro d (hd : d < 3); omega : ∀ d < 3, d = 0 ∨ d = 1 ∨ d = 2) _ hx_div
  rcases hcases with h0 | h1 | h2
  · left; rw [hx_dec, h0, hx_mod]; simp
  · right; left; rw [hx_dec, h1, hx_mod]; ring
  · right; right; rw [hx_dec, h2, hx_mod]; ring

/-- **General Pure-`ℕ` Lower Induction for Compressed `3x + 1`**:
any verified `checkCompLb` table on `mod M` (`M = 3 * Mp`, `3 ∣ Mp`) yields
`P ^ k * v (a % M) ≤ Q ^ k * vmax * compPredCount k a` for ALL `a ≥ 1, ¬ (3 ∣ a), k ≥ 0`! -/
theorem compPredCount_lb_of_cert {M Mp P Q vmin vmax : ℕ} {v : ℕ → ℕ}
    (hM : M = 3 * Mp) (h3Mp : 3 ∣ Mp) (hMp : 0 < Mp)
    (hcert : ∀ r, r < M → checkCompLb M Mp P Q vmin vmax v r = true)
    (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    P ^ k * v (a % M) ≤ Q ^ k * vmax * compPredCount k a := by
  induction k generalizing a with
  | zero =>
    have hr := hcert (a % M) (Nat.mod_lt a (by omega))
    have hrmod : (a % M) % 3 ≠ 0 := by rw [mod_three_dvd_of_mul hM]; omega
    unfold checkCompLb at hr
    simp only [beq_iff_eq, hrmod, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hr
    rw [pow_zero, pow_zero, one_mul, one_mul, compPredCount_zero, mul_one]
    exact hr.1.2
  | succ k ih =>
    set r := a % M
    have hr_lt : r < M := Nat.mod_lt a (by omega)
    have hrmod3 : r % 3 ≠ 0 := by rw [mod_three_dvd_of_mul hM]; omega
    have hrmod9 : r % 9 = a % 9 := mod_nine_dvd_of_mul hM h3Mp
    have hr := hcert r hr_lt
    unfold checkCompLb at hr
    simp only [beq_iff_eq, hrmod3, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hr
    have hev_mod : (2 * a) % M = (2 * r) % M := by
      rw [Nat.mul_mod, Nat.mul_mod 2 r, Nat.mod_mod]
    have hev_ih : P ^ k * v ((2 * r) % M) ≤ Q ^ k * vmax * compPredCount k (2 * a) := by
      rw [← hev_mod]
      exact ih (by omega) (by omega)
    by_cases hlive : r % 9 = 2 ∨ r % 9 = 8
    · have hstep_cert : P * v r ≤ Q * (v ((2 * r) % M) +
          min (v (((2 * r - 1) / 3) % Mp))
            (min (v (((2 * r - 1) / 3) % Mp + Mp)) (v (((2 * r - 1) / 3) % Mp + 2 * Mp)))) := by
        have h := hr.2
        simp only [Bool.or_eq_true, beq_iff_eq, hlive, ↓reduceIte] at h
        exact h
      have ha3 : a % 3 = 2 := by omega
      set c := (2 * a - 1) / 3
      have hc_pos : 1 ≤ c := by dsimp only [c]; omega
      have hc_ndvd : ¬ (3 ∣ c) := by dsimp only [c]; omega
      have hodd_ih : P ^ k * v (c % M) ≤ Q ^ k * vmax * compPredCount k c := ih hc_pos hc_ndvd
      have hmin_le : min (v (((2 * r - 1) / 3) % Mp))
          (min (v (((2 * r - 1) / 3) % Mp + Mp)) (v (((2 * r - 1) / 3) % Mp + 2 * Mp))) ≤ v (c % M) := by
        rcases comp_odd_lift_mem hM hMp ha3 with h0 | h1 | h2
        · rw [h0]; exact min_le_left _ _
        · rw [h1]; exact le_trans (min_le_right _ _) (min_le_left _ _)
        · rw [h2]; exact le_trans (min_le_right _ _) (min_le_right _ _)
      have hrec : compPredCount (k + 1) a = compPredCount k (2 * a) + compPredCount k c := by
        rw [compPredCount_succ k ha]; simp only [ha3, ↓reduceIte]; rfl
      rw [hrec]
      calc P ^ (k + 1) * v r
          = P ^ k * (P * v r) := by rw [pow_succ']; ring
        _ ≤ P ^ k * (Q * (v ((2 * r) % M) + v (c % M))) :=
              Nat.mul_le_mul_left _ (le_trans hstep_cert (Nat.mul_le_mul_left _ (Nat.add_le_add_left hmin_le _)))
        _ = Q * (P ^ k * v ((2 * r) % M) + P ^ k * v (c % M)) := by ring
        _ ≤ Q * (Q ^ k * vmax * compPredCount k (2 * a) + Q ^ k * vmax * compPredCount k c) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add hev_ih hodd_ih)
        _ = Q ^ (k + 1) * vmax * (compPredCount k (2 * a) + compPredCount k c) := by rw [pow_succ']; ring
    · have hstep_cert : P * v r ≤ Q * v ((2 * r) % M) := by
        have h := hr.2
        simp only [Bool.or_eq_true, beq_iff_eq, hlive, ↓reduceIte] at h
        exact h
      have hle_rec : compPredCount k (2 * a) ≤ compPredCount (k + 1) a := by
        rw [compPredCount_succ k ha]; omega
      calc P ^ (k + 1) * v r
          = P ^ k * (P * v r) := by rw [pow_succ']; ring
        _ ≤ P ^ k * (Q * v ((2 * r) % M)) := Nat.mul_le_mul_left _ hstep_cert
        _ = Q * (P ^ k * v ((2 * r) % M)) := by ring
        _ ≤ Q * (Q ^ k * vmax * compPredCount k (2 * a)) := Nat.mul_le_mul_left _ hev_ih
        _ = Q ^ (k + 1) * vmax * compPredCount k (2 * a) := by rw [pow_succ']; ring
        _ ≤ Q ^ (k + 1) * vmax * compPredCount (k + 1) a := Nat.mul_le_mul_left _ hle_rec

/-- **General Pure-`ℕ` `C = 1` Upper Induction for Compressed `3x + 1`**:
any verified `checkCompUb` table with `Q ≤ P` and `1 ≤ wmin` yields
`Q ^ k * compPredCount k a ≤ P ^ k * w (a % M)` (`C = 1`!) for ALL `a ≥ 1, ¬ (3 ∣ a), k ≥ 0`! -/
theorem compPredCount_ub_of_cert {M Mp P Q wmin wmax : ℕ} {w : ℕ → ℕ}
    (hM : M = 3 * Mp) (h3Mp : 3 ∣ Mp) (hMp : 0 < Mp)
    (hQP : Q ≤ P) (hwmin : 1 ≤ wmin)
    (hcert : ∀ r, r < M → checkCompUb M Mp P Q wmin wmax w r = true)
    (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    Q ^ k * compPredCount k a ≤ P ^ k * w (a % M) := by
  induction k generalizing a with
  | zero =>
    have hr := hcert (a % M) (Nat.mod_lt a (by omega))
    have hrmod : (a % M) % 3 ≠ 0 := by rw [mod_three_dvd_of_mul hM]; omega
    unfold checkCompUb at hr
    simp only [beq_iff_eq, hrmod, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hr
    rw [pow_zero, pow_zero, one_mul, one_mul, compPredCount_zero]
    exact le_trans hwmin hr.1.1
  | succ k ih =>
    set r := a % M
    have hr_lt : r < M := Nat.mod_lt a (by omega)
    have hrmod3 : r % 3 ≠ 0 := by rw [mod_three_dvd_of_mul hM]; omega
    have hrmod9 : r % 9 = a % 9 := mod_nine_dvd_of_mul hM h3Mp
    have hr := hcert r hr_lt
    unfold checkCompUb at hr
    simp only [beq_iff_eq, hrmod3, ↓reduceIte, Bool.and_eq_true] at hr
    have hev_mod : (2 * a) % M = (2 * r) % M := by
      rw [Nat.mul_mod, Nat.mul_mod 2 r, Nat.mod_mod]
    have hev_ih : Q ^ k * compPredCount k (2 * a) ≤ P ^ k * w ((2 * r) % M) := by
      rw [← hev_mod]
      exact ih (by omega) (by omega)
    by_cases hdead : r % 9 = 5
    · have hstep_cert : Q * w ((2 * r) % M) + Q ≤ P * w r := by
        have h := hr.2
        simp only [hdead, ↓reduceIte, Nat.ble_eq] at h
        exact h
      have hrec : compPredCount (k + 1) a = compPredCount k (2 * a) + 1 :=
        compPredCount_succ_dead k ha (by omega)
      have hpow_le : Q ^ k ≤ P ^ k := Nat.pow_le_pow_left hQP k
      rw [hrec]
      calc Q ^ (k + 1) * (compPredCount k (2 * a) + 1)
          = Q * (Q ^ k * compPredCount k (2 * a)) + Q * Q ^ k := by rw [pow_succ']; ring
        _ ≤ Q * (P ^ k * w ((2 * r) % M)) + Q * P ^ k :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hev_ih) (Nat.mul_le_mul_left _ hpow_le)
        _ = P ^ k * (Q * w ((2 * r) % M) + Q) := by ring
        _ ≤ P ^ k * (P * w r) := Nat.mul_le_mul_left _ hstep_cert
        _ = P ^ (k + 1) * w r := by rw [pow_succ']; ring
    · by_cases hlive : r % 9 = 2 ∨ r % 9 = 8
      · have hstep_cert : Q * (w ((2 * r) % M) +
            max (w (((2 * r - 1) / 3) % Mp))
              (max (w (((2 * r - 1) / 3) % Mp + Mp)) (w (((2 * r - 1) / 3) % Mp + 2 * Mp)))) ≤ P * w r := by
          have h := hr.2
          simp only [beq_iff_eq, hdead, Bool.or_eq_true, hlive, ↓reduceIte, Nat.ble_eq] at h
          exact h
        have ha3 : a % 3 = 2 := by omega
        set c := (2 * a - 1) / 3
        have hc_pos : 1 ≤ c := by dsimp only [c]; omega
        have hc_ndvd : ¬ (3 ∣ c) := by dsimp only [c]; omega
        have hodd_ih : Q ^ k * compPredCount k c ≤ P ^ k * w (c % M) := ih hc_pos hc_ndvd
        have hmax_ge : w (c % M) ≤ max (w (((2 * r - 1) / 3) % Mp))
            (max (w (((2 * r - 1) / 3) % Mp + Mp)) (w (((2 * r - 1) / 3) % Mp + 2 * Mp))) := by
          rcases comp_odd_lift_mem hM hMp ha3 with h0 | h1 | h2
          · rw [h0]; exact le_max_left _ _
          · rw [h1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
          · rw [h2]; exact le_trans (le_max_right _ _) (le_max_right _ _)
        have hrec : compPredCount (k + 1) a = compPredCount k (2 * a) + compPredCount k c := by
          rw [compPredCount_succ k ha]; simp only [ha3, ↓reduceIte]; rfl
        rw [hrec]
        calc Q ^ (k + 1) * (compPredCount k (2 * a) + compPredCount k c)
            = Q * (Q ^ k * compPredCount k (2 * a) + Q ^ k * compPredCount k c) := by rw [pow_succ']; ring
          _ ≤ Q * (P ^ k * w ((2 * r) % M) + P ^ k * w (c % M)) :=
                Nat.mul_le_mul_left _ (Nat.add_le_add hev_ih hodd_ih)
          _ = P ^ k * (Q * (w ((2 * r) % M) + w (c % M))) := by ring
          _ ≤ P ^ k * (P * w r) :=
                Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hmax_ge _)) hstep_cert)
          _ = P ^ (k + 1) * w r := by rw [pow_succ']; ring
      · have hstep_cert : Q * w ((2 * r) % M) ≤ P * w r := by
          have h := hr.2
          simp only [beq_iff_eq, hdead, Bool.or_eq_true, hlive, ↓reduceIte, Nat.ble_eq] at h
          exact h
        have ha3_ne : a % 3 ≠ 2 := by omega
        have hrec : compPredCount (k + 1) a = compPredCount k (2 * a) := by
          rw [compPredCount_succ k ha]; simp only [ha3_ne, ↓reduceIte, add_zero]
        rw [hrec]
        calc Q ^ (k + 1) * compPredCount k (2 * a)
            = Q * (Q ^ k * compPredCount k (2 * a)) := by rw [pow_succ']; ring
          _ ≤ Q * (P ^ k * w ((2 * r) % M)) := Nat.mul_le_mul_left _ hev_ih
          _ = P ^ k * (Q * w ((2 * r) % M)) := by ring
          _ ≤ P ^ k * (P * w r) := Nat.mul_le_mul_left _ hstep_cert
          _ = P ^ (k + 1) * w r := by rw [pow_succ']; ring

/-!
#### Zero-Extra-Array Algebraic Reflection `a ↦ M - a % M` for Compressed `3x - 1`
-/

private lemma reflect_double_mod {M r : ℕ} (hM_odd : M % 2 = 1) (hr_pos : 0 < r) (hr_lt : r < M) :
    M - (2 * r) % M = (2 * (M - r)) % M := by
  by_cases h2 : 2 * r < M
  · have h1 : (2 * r) % M = 2 * r := Nat.mod_eq_of_lt h2
    have h2' : 2 * (M - r) = M + (M - 2 * r) := by omega
    rw [h1, h2', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have h1 : (2 * r) % M = 2 * r - M := by
      have hsub : (2 * r) % M = (M + (2 * r - M)) % M := congrArg (· % M) (by omega)
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h2' : (2 * (M - r)) % M = 2 * (M - r) := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2']; omega

private lemma compNeg_reflect_odd_lift_mem {M Mp a : ℕ} (hM : M = 3 * Mp) (h3Mp : 3 ∣ Mp) (hMp : 0 < Mp)
    (h17 : a % 9 = 1 ∨ a % 9 = 7) :
    let rRef := M - a % M
    let bPos := ((2 * rRef - 1) / 3) % Mp
    let c := (2 * a + 1) / 3
    let cRef := M - c % M
    cRef = bPos ∨ cRef = bPos + Mp ∨ cRef = bPos + 2 * Mp := by
  dsimp only
  set r := a % M
  set rRef := M - r
  set c := (2 * a + 1) / 3
  have hr_lt : r < M := Nat.mod_lt a (by omega)
  have hrmod9 : r % 9 = a % 9 := mod_nine_dvd_of_mul hM h3Mp
  have hr_pos : 0 < r := by omega
  have hr1 : r % 3 = 1 := by omega
  set q := a / M
  have ha_decomp : a = M * q + r := (Nat.div_add_mod a M).symm
  have hc_eq : c = 2 * Mp * q + (2 * r + 1) / 3 := by
    have h2a : 2 * a = 3 * (2 * Mp * q) + 2 * r := by rw [ha_decomp, hM]; ring
    have hnum : 2 * a + 1 = 3 * (2 * Mp * q) + (2 * r + 1) := by omega
    dsimp only [c]; rw [hnum, Nat.mul_add_div (by decide : 0 < 3)]
  set u := (2 * r + 1) / 3
  set u' := (2 * rRef - 1) / 3
  have hu_sum : u + u' = 2 * Mp := by
    dsimp only [u, u', rRef]; omega
  have hc_mod : c % Mp = u % Mp := by
    rw [hc_eq, show 2 * Mp * q = Mp * (2 * q) by ring, Nat.mul_add_mod]
  have hdvd : Mp ∣ M := ⟨3, by omega⟩
  have hcm_mod : (c % M) % Mp = u % Mp := by
    rw [Nat.mod_mod_of_dvd _ hdvd, hc_mod]
  have hu_mod_pos : 0 < u % Mp := by
    have h3u : (u % Mp) % 3 = u % 3 := Nat.mod_mod_of_dvd u h3Mp
    have hu3 : u % 3 ≠ 0 := by dsimp only [u]; omega
    omega
  have hu_mod_lt : u % Mp < Mp := Nat.mod_lt u hMp
  have hu'_mod : u' % Mp = Mp - u % Mp := by
    have hdec : u = Mp * (u / Mp) + u % Mp := (Nat.div_add_mod u Mp).symm
    have hq : u / Mp < 2 := (Nat.div_lt_iff_lt_mul hMp).mpr (by omega)
    have hq_cases : u / Mp = 0 ∨ u / Mp = 1 :=
      (by intro d (hd : d < 2); omega : ∀ d < 2, d = 0 ∨ d = 1) _ hq
    rcases hq_cases with h0 | h1
    · rw [h0] at hdec
      have hrew : u' = Mp + (Mp - u % Mp) := by omega
      rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [h1] at hdec
      have hrew : u' = Mp - u % Mp := by omega
      rw [hrew, Nat.mod_eq_of_lt (by omega)]
  set cRef := M - c % M
  have hc_cm_lt : c % M < 3 * Mp := by rw [← hM]; exact Nat.mod_lt c (by omega)
  have hcm_dec : c % M = Mp * ((c % M) / Mp) + u % Mp := by
    rw [← hcm_mod]; exact (Nat.div_add_mod (c % M) Mp).symm
  have hs_lt : (c % M) / Mp < 3 := (Nat.div_lt_iff_lt_mul hMp).mpr hc_cm_lt
  have hs_cases : (c % M) / Mp = 0 ∨ (c % M) / Mp = 1 ∨ (c % M) / Mp = 2 :=
    (by intro d (hd : d < 3); omega : ∀ d < 3, d = 0 ∨ d = 1 ∨ d = 2) _ hs_lt
  rcases hs_cases with h0 | h1 | h2
  · rw [h0] at hcm_dec
    right; right; rw [hu'_mod]; dsimp only [cRef]; omega
  · rw [h1] at hcm_dec
    right; left; rw [hu'_mod]; dsimp only [cRef]; omega
  · rw [h2] at hcm_dec
    left; rw [hu'_mod]; dsimp only [cRef]; omega

/-- **Zero-Extra-Array Reflection Theorem (Lower Bound) for Compressed `3x - 1`**:
ANY verified `3x + 1` lower certificate `v` on `mod M` (`M = 3 * Mp`, odd `M`, `3 ∣ Mp`)
AUTOMATICALLY certifies `P ^ k * v (M - a % M) ≤ Q ^ k * vmax * compNegPredCount k a`
for ALL `a ≥ 1, ¬ (3 ∣ a), k ≥ 0`! -/
theorem compNegPredCount_lb_of_reflected_cert {M Mp P Q vmin vmax : ℕ} {v : ℕ → ℕ}
    (hM : M = 3 * Mp) (hM_odd : M % 2 = 1) (h3Mp : 3 ∣ Mp) (hMp : 0 < Mp)
    (hcert : ∀ r, r < M → checkCompLb M Mp P Q vmin vmax v r = true)
    (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    P ^ k * v (M - a % M) ≤ Q ^ k * vmax * compNegPredCount k a := by
  induction k generalizing a with
  | zero =>
    set r := a % M
    have hr_lt : r < M := Nat.mod_lt a (by omega)
    have hrmod3 : r % 3 ≠ 0 := by rw [mod_three_dvd_of_mul hM]; omega
    have hr_pos : 0 < r := by omega
    set rRef := M - r
    have hrRef_lt : rRef < M := by omega
    have hrRef_mod3 : rRef % 3 ≠ 0 := by dsimp only [rRef]; omega
    have hr := hcert rRef hrRef_lt
    unfold checkCompLb at hr
    simp only [beq_iff_eq, hrRef_mod3, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hr
    rw [pow_zero, pow_zero, one_mul, one_mul, compNegPredCount_zero, mul_one]
    exact hr.1.2
  | succ k ih =>
    set r := a % M
    have hr_lt : r < M := Nat.mod_lt a (by omega)
    have hrmod3 : r % 3 ≠ 0 := by rw [mod_three_dvd_of_mul hM]; omega
    have hrmod9 : r % 9 = a % 9 := mod_nine_dvd_of_mul hM h3Mp
    have hr_pos : 0 < r := by omega
    set rRef := M - r
    have hrRef_lt : rRef < M := by omega
    have hrRef_mod3 : rRef % 3 ≠ 0 := by dsimp only [rRef]; omega
    have h9dvd : 9 ∣ M := by rcases h3Mp with ⟨q, rfl⟩; exact ⟨q, by omega⟩
    have hr := hcert rRef hrRef_lt
    unfold checkCompLb at hr
    simp only [beq_iff_eq, hrRef_mod3, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hr
    have hev_ref : M - (2 * a) % M = (2 * rRef) % M := by
      have hev_mod : (2 * a) % M = (2 * r) % M := by
        rw [Nat.mul_mod, Nat.mul_mod 2 r, Nat.mod_mod]
      rw [hev_mod]
      exact reflect_double_mod hM_odd hr_pos hr_lt
    have hev_ih : P ^ k * v ((2 * rRef) % M) ≤ Q ^ k * vmax * compNegPredCount k (2 * a) := by
      rw [← hev_ref]
      exact ih (by omega) (by omega)
    by_cases hlive : rRef % 9 = 2 ∨ rRef % 9 = 8
    · have ha17 : a % 9 = 1 ∨ a % 9 = 7 := by
        rcases h9dvd with ⟨q, hq⟩; dsimp only [rRef] at hlive; omega
      have hstep_cert : P * v rRef ≤ Q * (v ((2 * rRef) % M) +
          min (v (((2 * rRef - 1) / 3) % Mp))
            (min (v (((2 * rRef - 1) / 3) % Mp + Mp)) (v (((2 * rRef - 1) / 3) % Mp + 2 * Mp)))) := by
        have h := hr.2
        simp only [Bool.or_eq_true, beq_iff_eq, hlive, ↓reduceIte] at h
        exact h
      have ha3 : a % 3 = 1 := by omega
      set c := (2 * a + 1) / 3
      have hc_pos : 1 ≤ c := by dsimp only [c]; omega
      have hc_ndvd : ¬ (3 ∣ c) := by dsimp only [c]; omega
      have hodd_ih : P ^ k * v (M - c % M) ≤ Q ^ k * vmax * compNegPredCount k c := ih hc_pos hc_ndvd
      have hmin_le : min (v (((2 * rRef - 1) / 3) % Mp))
          (min (v (((2 * rRef - 1) / 3) % Mp + Mp)) (v (((2 * rRef - 1) / 3) % Mp + 2 * Mp))) ≤
          v (M - c % M) := by
        rcases compNeg_reflect_odd_lift_mem hM h3Mp hMp ha17 with h0 | h1 | h2
        · rw [h0]; exact min_le_left _ _
        · rw [h1]; exact le_trans (min_le_right _ _) (min_le_left _ _)
        · rw [h2]; exact le_trans (min_le_right _ _) (min_le_right _ _)
      have hrec : compNegPredCount (k + 1) a = compNegPredCount k (2 * a) + compNegPredCount k c := by
        rw [compNegPredCount_succ k ha]; simp only [ha3, ↓reduceIte]; rfl
      rw [hrec]
      calc P ^ (k + 1) * v rRef
          = P ^ k * (P * v rRef) := by rw [pow_succ']; ring
        _ ≤ P ^ k * (Q * (v ((2 * rRef) % M) + v (M - c % M))) :=
              Nat.mul_le_mul_left _ (le_trans hstep_cert (Nat.mul_le_mul_left _ (Nat.add_le_add_left hmin_le _)))
        _ = Q * (P ^ k * v ((2 * rRef) % M) + P ^ k * v (M - c % M)) := by ring
        _ ≤ Q * (Q ^ k * vmax * compNegPredCount k (2 * a) + Q ^ k * vmax * compNegPredCount k c) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add hev_ih hodd_ih)
        _ = Q ^ (k + 1) * vmax * (compNegPredCount k (2 * a) + compNegPredCount k c) := by rw [pow_succ']; ring
    · have hstep_cert : P * v rRef ≤ Q * v ((2 * rRef) % M) := by
        have h := hr.2
        simp only [Bool.or_eq_true, beq_iff_eq, hlive, ↓reduceIte] at h
        exact h
      have hle_rec : compNegPredCount k (2 * a) ≤ compNegPredCount (k + 1) a := by
        rw [compNegPredCount_succ k ha]; omega
      calc P ^ (k + 1) * v rRef
          = P ^ k * (P * v rRef) := by rw [pow_succ']; ring
        _ ≤ P ^ k * (Q * v ((2 * rRef) % M)) := Nat.mul_le_mul_left _ hstep_cert
        _ = Q * (P ^ k * v ((2 * rRef) % M)) := by ring
        _ ≤ Q * (Q ^ k * vmax * compNegPredCount k (2 * a)) := Nat.mul_le_mul_left _ hev_ih
        _ = Q ^ (k + 1) * vmax * compNegPredCount k (2 * a) := by rw [pow_succ']; ring
        _ ≤ Q ^ (k + 1) * vmax * compNegPredCount (k + 1) a := Nat.mul_le_mul_left _ hle_rec

/-- **Zero-Extra-Array Reflection Theorem (`C = 1` Upper Bound) for Compressed `3x - 1`**:
ANY verified `3x + 1` `C = 1` upper certificate `w` on `mod M` AUTOMATICALLY certifies
`Q ^ k * compNegPredCount k a ≤ P ^ k * w (M - a % M)` for ALL `a ≥ 1, ¬ (3 ∣ a), k ≥ 0`! -/
theorem compNegPredCount_ub_of_reflected_cert {M Mp P Q wmin wmax : ℕ} {w : ℕ → ℕ}
    (hM : M = 3 * Mp) (hM_odd : M % 2 = 1) (h3Mp : 3 ∣ Mp) (hMp : 0 < Mp)
    (hQP : Q ≤ P) (hwmin : 1 ≤ wmin)
    (hcert : ∀ r, r < M → checkCompUb M Mp P Q wmin wmax w r = true)
    (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    Q ^ k * compNegPredCount k a ≤ P ^ k * w (M - a % M) := by
  induction k generalizing a with
  | zero =>
    set r := a % M
    have hr_lt : r < M := Nat.mod_lt a (by omega)
    have hrmod3 : r % 3 ≠ 0 := by rw [mod_three_dvd_of_mul hM]; omega
    have hr_pos : 0 < r := by omega
    set rRef := M - r
    have hrRef_lt : rRef < M := by omega
    have hrRef_mod3 : rRef % 3 ≠ 0 := by dsimp only [rRef]; omega
    have hr := hcert rRef hrRef_lt
    unfold checkCompUb at hr
    simp only [beq_iff_eq, hrRef_mod3, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hr
    rw [pow_zero, pow_zero, one_mul, one_mul, compNegPredCount_zero]
    exact le_trans hwmin hr.1.1
  | succ k ih =>
    set r := a % M
    have hr_lt : r < M := Nat.mod_lt a (by omega)
    have hrmod3 : r % 3 ≠ 0 := by rw [mod_three_dvd_of_mul hM]; omega
    have hrmod9 : r % 9 = a % 9 := mod_nine_dvd_of_mul hM h3Mp
    have hr_pos : 0 < r := by omega
    set rRef := M - r
    have hrRef_lt : rRef < M := by omega
    have hrRef_mod3 : rRef % 3 ≠ 0 := by dsimp only [rRef]; omega
    have h9dvd : 9 ∣ M := by rcases h3Mp with ⟨q, rfl⟩; exact ⟨q, by omega⟩
    have hr := hcert rRef hrRef_lt
    unfold checkCompUb at hr
    simp only [beq_iff_eq, hrRef_mod3, ↓reduceIte, Bool.and_eq_true] at hr
    have hev_ref : M - (2 * a) % M = (2 * rRef) % M := by
      have hev_mod : (2 * a) % M = (2 * r) % M := by
        rw [Nat.mul_mod, Nat.mul_mod 2 r, Nat.mod_mod]
      rw [hev_mod]
      exact reflect_double_mod hM_odd hr_pos hr_lt
    have hev_ih : Q ^ k * compNegPredCount k (2 * a) ≤ P ^ k * w ((2 * rRef) % M) := by
      rw [← hev_ref]
      exact ih (by omega) (by omega)
    by_cases hdead : rRef % 9 = 5
    · have ha4 : a % 9 = 4 := by rcases h9dvd with ⟨q, hq⟩; dsimp only [rRef] at hdead; omega
      have hstep_cert : Q * w ((2 * rRef) % M) + Q ≤ P * w rRef := by
        have h := hr.2
        simp only [hdead, ↓reduceIte, Nat.ble_eq] at h
        exact h
      have hrec : compNegPredCount (k + 1) a = compNegPredCount k (2 * a) + 1 :=
        compNegPredCount_succ_dead k ha ha4
      have hpow_le : Q ^ k ≤ P ^ k := Nat.pow_le_pow_left hQP k
      rw [hrec]
      calc Q ^ (k + 1) * (compNegPredCount k (2 * a) + 1)
          = Q * (Q ^ k * compNegPredCount k (2 * a)) + Q * Q ^ k := by rw [pow_succ']; ring
        _ ≤ Q * (P ^ k * w ((2 * rRef) % M)) + Q * P ^ k :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hev_ih) (Nat.mul_le_mul_left _ hpow_le)
        _ = P ^ k * (Q * w ((2 * rRef) % M) + Q) := by ring
        _ ≤ P ^ k * (P * w rRef) := Nat.mul_le_mul_left _ hstep_cert
        _ = P ^ (k + 1) * w rRef := by rw [pow_succ']; ring
    · by_cases hlive : rRef % 9 = 2 ∨ rRef % 9 = 8
      · have ha17 : a % 9 = 1 ∨ a % 9 = 7 := by
          rcases h9dvd with ⟨q, hq⟩; dsimp only [rRef] at hlive; omega
        have hstep_cert : Q * (w ((2 * rRef) % M) +
            max (w (((2 * rRef - 1) / 3) % Mp))
              (max (w (((2 * rRef - 1) / 3) % Mp + Mp)) (w (((2 * rRef - 1) / 3) % Mp + 2 * Mp)))) ≤ P * w rRef := by
          have h := hr.2
          simp only [beq_iff_eq, hdead, Bool.or_eq_true, hlive, ↓reduceIte, Nat.ble_eq] at h
          exact h
        have ha3 : a % 3 = 1 := by omega
        set c := (2 * a + 1) / 3
        have hc_pos : 1 ≤ c := by dsimp only [c]; omega
        have hc_ndvd : ¬ (3 ∣ c) := by dsimp only [c]; omega
        have hodd_ih : Q ^ k * compNegPredCount k c ≤ P ^ k * w (M - c % M) := ih hc_pos hc_ndvd
        have hmax_ge : w (M - c % M) ≤ max (w (((2 * rRef - 1) / 3) % Mp))
            (max (w (((2 * rRef - 1) / 3) % Mp + Mp)) (w (((2 * rRef - 1) / 3) % Mp + 2 * Mp))) := by
          rcases compNeg_reflect_odd_lift_mem hM h3Mp hMp ha17 with h0 | h1 | h2
          · rw [h0]; exact le_max_left _ _
          · rw [h1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
          · rw [h2]; exact le_trans (le_max_right _ _) (le_max_right _ _)
        have hrec : compNegPredCount (k + 1) a = compNegPredCount k (2 * a) + compNegPredCount k c := by
          rw [compNegPredCount_succ k ha]; simp only [ha3, ↓reduceIte]; rfl
        rw [hrec]
        calc Q ^ (k + 1) * (compNegPredCount k (2 * a) + compNegPredCount k c)
            = Q * (Q ^ k * compNegPredCount k (2 * a) + Q ^ k * compNegPredCount k c) := by rw [pow_succ']; ring
          _ ≤ Q * (P ^ k * w ((2 * rRef) % M) + P ^ k * w (M - c % M)) :=
                Nat.mul_le_mul_left _ (Nat.add_le_add hev_ih hodd_ih)
          _ = P ^ k * (Q * (w ((2 * rRef) % M) + w (M - c % M))) := by ring
          _ ≤ P ^ k * (P * w rRef) :=
                Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hmax_ge _)) hstep_cert)
          _ = P ^ (k + 1) * w rRef := by rw [pow_succ']; ring
      · have hstep_cert : Q * w ((2 * rRef) % M) ≤ P * w rRef := by
          have h := hr.2
          simp only [beq_iff_eq, hdead, Bool.or_eq_true, hlive, ↓reduceIte, Nat.ble_eq] at h
          exact h
        have ha3_ne : a % 3 ≠ 1 := by
          rcases h9dvd with ⟨q, hq⟩; dsimp only [rRef] at hdead hlive; omega
        have hrec : compNegPredCount (k + 1) a = compNegPredCount k (2 * a) := by
          rw [compNegPredCount_succ k ha]; simp only [ha3_ne, ↓reduceIte, add_zero]
        rw [hrec]
        calc Q ^ (k + 1) * compNegPredCount k (2 * a)
            = Q * (Q ^ k * compNegPredCount k (2 * a)) := by rw [pow_succ']; ring
          _ ≤ Q * (P ^ k * w ((2 * rRef) % M)) := Nat.mul_le_mul_left _ hev_ih
          _ = P ^ k * (Q * w ((2 * rRef) % M)) := by ring
          _ ≤ P ^ k * (P * w rRef) := Nat.mul_le_mul_left _ hstep_cert
          _ = P ^ (k + 1) * w rRef := by rw [pow_succ']; ring

/-!
### 2C. Pure-Kernel `m = 5` (`[53/40, 337/250]`) & `m = 6` (`[166/125, 1343/1000]`) Certificates
-/

/-- Pure-`ℕ` `m = 5` lower Perron certificate (`53/40 = 1.325`, `[400, 1206]`) on `mod 243`. -/
def alComp5LbTab (r : ℕ) : ℕ :=
  match r / 27 with
  | 0 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 802 | 2 => 1063 | 4 => 635 | 5 => 670 | 7 => 458 | 8 => 842 | _ => 0
    | 1 => match r % 9 with | 1 => 888 | 2 => 967 | 4 => 820 | 5 => 608 | 7 => 466 | 8 => 1048 | _ => 0
    | 2 => match r % 9 with | 1 => 751 | 2 => 1178 | 4 => 824 | 5 => 551 | 7 => 419 | 8 => 1087 | _ => 0
    | _ => 0
  | 1 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 806 | 2 => 984 | 4 => 619 | 5 => 618 | 7 => 422 | 8 => 766 | _ => 0
    | 1 => match r % 9 with | 1 => 818 | 2 => 996 | 4 => 741 | 5 => 612 | 7 => 490 | 8 => 1092 | _ => 0
    | 2 => match r % 9 with | 1 => 731 | 2 => 1098 | 4 => 769 | 5 => 556 | 7 => 421 | 8 => 887 | _ => 0
    | _ => 0
  | 2 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 739 | 2 => 1068 | 4 => 583 | 5 => 670 | 7 => 456 | 8 => 821 | _ => 0
    | 1 => match r % 9 with | 1 => 819 | 2 => 966 | 4 => 705 | 5 => 560 | 7 => 465 | 8 => 1167 | _ => 0
    | 2 => match r % 9 with | 1 => 703 | 2 => 1085 | 4 => 910 | 5 => 550 | 7 => 400 | 8 => 982 | _ => 0
    | _ => 0
  | 3 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 811 | 2 => 1026 | 4 => 619 | 5 => 650 | 7 => 467 | 8 => 824 | _ => 0
    | 1 => match r % 9 with | 1 => 870 | 2 => 969 | 4 => 858 | 5 => 636 | 7 => 470 | 8 => 1020 | _ => 0
    | 2 => match r % 9 with | 1 => 737 | 2 => 1143 | 4 => 881 | 5 => 558 | 7 => 410 | 8 => 1181 | _ => 0
    | _ => 0
  | 4 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 821 | 2 => 980 | 4 => 598 | 5 => 630 | 7 => 423 | 8 => 773 | _ => 0
    | 1 => match r % 9 with | 1 => 889 | 2 => 956 | 4 => 788 | 5 => 605 | 7 => 505 | 8 => 1120 | _ => 0
    | 2 => match r % 9 with | 1 => 729 | 2 => 1086 | 4 => 790 | 5 => 566 | 7 => 415 | 8 => 935 | _ => 0
    | _ => 0
  | 5 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 742 | 2 => 1117 | 4 => 578 | 5 => 617 | 7 => 461 | 8 => 828 | _ => 0
    | 1 => match r % 9 with | 1 => 828 | 2 => 932 | 4 => 669 | 5 => 557 | 7 => 505 | 8 => 1206 | _ => 0
    | 2 => match r % 9 with | 1 => 729 | 2 => 1153 | 4 => 880 | 5 => 530 | 7 => 415 | 8 => 1122 | _ => 0
    | _ => 0
  | 6 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 774 | 2 => 1075 | 4 => 621 | 5 => 656 | 7 => 480 | 8 => 821 | _ => 0
    | 1 => match r % 9 with | 1 => 862 | 2 => 981 | 4 => 891 | 5 => 619 | 7 => 475 | 8 => 1040 | _ => 0
    | 2 => match r % 9 with | 1 => 721 | 2 => 1153 | 4 => 845 | 5 => 550 | 7 => 427 | 8 => 1137 | _ => 0
    | _ => 0
  | 7 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 843 | 2 => 986 | 4 => 624 | 5 => 624 | 7 => 420 | 8 => 791 | _ => 0
    | 1 => match r % 9 with | 1 => 870 | 2 => 977 | 4 => 846 | 5 => 584 | 7 => 495 | 8 => 1168 | _ => 0
    | 2 => match r % 9 with | 1 => 740 | 2 => 1108 | 4 => 784 | 5 => 544 | 7 => 415 | 8 => 920 | _ => 0
    | _ => 0
  | 8 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 744 | 2 => 1089 | 4 => 596 | 5 => 656 | 7 => 440 | 8 => 793 | _ => 0
    | 1 => match r % 9 with | 1 => 836 | 2 => 942 | 4 => 694 | 5 => 561 | 7 => 495 | 8 => 1150 | _ => 0
    | 2 => match r % 9 with | 1 => 710 | 2 => 1178 | 4 => 867 | 5 => 535 | 7 => 403 | 8 => 1045 | _ => 0
    | _ => 0
  | _ => 0

/-- Pure-`ℕ` `m = 5` `C = 1` upper Perron certificate (`337/250 = 1.348`, `[401, 1430]`) on `mod 243`. -/
def alComp5UbTab (r : ℕ) : ℕ :=
  match r / 27 with
  | 0 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 869 | 2 => 1171 | 4 => 696 | 5 => 741 | 7 => 500 | 8 => 938 | _ => 0
    | 1 => match r % 9 with | 1 => 997 | 2 => 1024 | 4 => 869 | 5 => 673 | 7 => 476 | 8 => 1114 | _ => 0
    | 2 => match r % 9 with | 1 => 832 | 2 => 1343 | 4 => 856 | 5 => 580 | 7 => 420 | 8 => 1171 | _ => 0
    | _ => 0
  | 1 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 906 | 2 => 1070 | 4 => 664 | 5 => 641 | 7 => 438 | 8 => 788 | _ => 0
    | 1 => match r % 9 with | 1 => 861 | 2 => 1121 | 4 => 798 | 5 => 655 | 7 => 525 | 8 => 1153 | _ => 0
    | 2 => match r % 9 with | 1 => 780 | 2 => 1228 | 4 => 815 | 5 => 565 | 7 => 436 | 8 => 963 | _ => 0
    | _ => 0
  | 2 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 783 | 2 => 1220 | 4 => 610 | 5 => 740 | 7 => 480 | 8 => 894 | _ => 0
    | 1 => match r % 9 with | 1 => 862 | 2 => 1048 | 4 => 748 | 5 => 590 | 7 => 475 | 8 => 1272 | _ => 0
    | 2 => match r % 9 with | 1 => 726 | 2 => 1160 | 4 => 1052 | 5 => 578 | 7 => 401 | 8 => 1075 | _ => 0
    | _ => 0
  | 3 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 881 | 2 => 1098 | 4 => 650 | 5 => 707 | 7 => 483 | 8 => 923 | _ => 0
    | 1 => match r % 9 with | 1 => 1061 | 2 => 1050 | 4 => 975 | 5 => 706 | 7 => 503 | 8 => 1098 | _ => 0
    | 2 => match r % 9 with | 1 => 760 | 2 => 1282 | 4 => 994 | 5 => 587 | 7 => 431 | 8 => 1363 | _ => 0
    | _ => 0
  | 4 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 876 | 2 => 1055 | 4 => 647 | 5 => 677 | 7 => 418 | 8 => 822 | _ => 0
    | 1 => match r % 9 with | 1 => 996 | 2 => 1051 | 4 => 955 | 5 => 646 | 7 => 550 | 8 => 1252 | _ => 0
    | 2 => match r % 9 with | 1 => 760 | 2 => 1161 | 4 => 827 | 5 => 618 | 7 => 431 | 8 => 1008 | _ => 0
    | _ => 0
  | 5 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 794 | 2 => 1280 | 4 => 585 | 5 => 640 | 7 => 486 | 8 => 914 | _ => 0
    | 1 => match r % 9 with | 1 => 911 | 2 => 978 | 4 => 715 | 5 => 582 | 7 => 549 | 8 => 1417 | _ => 0
    | 2 => match r % 9 with | 1 => 778 | 2 => 1293 | 4 => 944 | 5 => 540 | 7 => 429 | 8 => 1309 | _ => 0
    | _ => 0
  | 6 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 815 | 2 => 1187 | 4 => 685 | 5 => 788 | 7 => 524 | 8 => 876 | _ => 0
    | 1 => match r % 9 with | 1 => 952 | 2 => 1063 | 4 => 1012 | 5 => 651 | 7 => 503 | 8 => 1142 | _ => 0
    | 2 => match r % 9 with | 1 => 780 | 2 => 1430 | 4 => 929 | 5 => 565 | 7 => 459 | 8 => 1314 | _ => 0
    | _ => 0
  | 7 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 950 | 2 => 1020 | 4 => 679 | 5 => 677 | 7 => 432 | 8 => 866 | _ => 0
    | 1 => match r % 9 with | 1 => 960 | 2 => 1024 | 4 => 972 | 5 => 606 | 7 => 585 | 8 => 1339 | _ => 0
    | 2 => match r % 9 with | 1 => 789 | 2 => 1228 | 4 => 848 | 5 => 580 | 7 => 420 | 8 => 1019 | _ => 0
    | _ => 0
  | 8 => match (r % 27) / 9 with
    | 0 => match r % 9 with | 1 => 757 | 2 => 1180 | 4 => 643 | 5 => 713 | 7 => 450 | 8 => 872 | _ => 0
    | 1 => match r % 9 with | 1 => 911 | 2 => 1037 | 4 => 756 | 5 => 563 | 7 => 529 | 8 => 1330 | _ => 0
    | 2 => match r % 9 with | 1 => 770 | 2 => 1342 | 4 => 987 | 5 => 572 | 7 => 425 | 8 => 1287 | _ => 0
    | _ => 0
  | _ => 0

/-- Pure-`ℕ` `m = 6` lower Perron certificate (`166/125 = 1.328`, `[500, 1568]`) on `mod 729`. -/
def alComp6LbTab (r : ℕ) : ℕ :=
  match r / 81 with
  | 0 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 1021 | 2 => 1356 | 4 => 796 | 5 => 828 | 7 => 573 | 8 => 1058 | _ => 0
    | 1 => match r % 9 with | 1 => 1100 | 2 => 1205 | 4 => 1040 | 5 => 762 | 7 => 578 | 8 => 1301 | _ => 0
    | 2 => match r % 9 with | 1 => 941 | 2 => 1461 | 4 => 1028 | 5 => 704 | 7 => 527 | 8 => 1382 | _ => 0
    | 3 => match r % 9 with | 1 => 1012 | 2 => 1259 | 4 => 807 | 5 => 768 | 7 => 523 | 8 => 960 | _ => 0
    | 4 => match r % 9 with | 1 => 1033 | 2 => 1250 | 4 => 914 | 5 => 771 | 7 => 631 | 8 => 1366 | _ => 0
    | 5 => match r % 9 with | 1 => 935 | 2 => 1412 | 4 => 981 | 5 => 701 | 7 => 535 | 8 => 1099 | _ => 0
    | 6 => match r % 9 with | 1 => 929 | 2 => 1345 | 4 => 731 | 5 => 850 | 7 => 580 | 8 => 1073 | _ => 0
    | 7 => match r % 9 with | 1 => 1021 | 2 => 1213 | 4 => 871 | 5 => 695 | 7 => 579 | 8 => 1487 | _ => 0
    | 8 => match r % 9 with | 1 => 886 | 2 => 1373 | 4 => 1145 | 5 => 701 | 7 => 500 | 8 => 1214 | _ => 0
    | _ => 0
  | 1 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 1025 | 2 => 1293 | 4 => 785 | 5 => 839 | 7 => 587 | 8 => 1084 | _ => 0
    | 1 => match r % 9 with | 1 => 1133 | 2 => 1243 | 4 => 1099 | 5 => 813 | 7 => 602 | 8 => 1304 | _ => 0
    | 2 => match r % 9 with | 1 => 931 | 2 => 1451 | 4 => 1144 | 5 => 711 | 7 => 506 | 8 => 1488 | _ => 0
    | 3 => match r % 9 with | 1 => 1051 | 2 => 1234 | 4 => 764 | 5 => 782 | 7 => 523 | 8 => 972 | _ => 0
    | 4 => match r % 9 with | 1 => 1130 | 2 => 1188 | 4 => 1085 | 5 => 771 | 7 => 660 | 8 => 1409 | _ => 0
    | 5 => match r % 9 with | 1 => 924 | 2 => 1356 | 4 => 993 | 5 => 719 | 7 => 527 | 8 => 1157 | _ => 0
    | 6 => match r % 9 with | 1 => 924 | 2 => 1441 | 4 => 718 | 5 => 770 | 7 => 576 | 8 => 1065 | _ => 0
    | 7 => match r % 9 with | 1 => 1053 | 2 => 1177 | 4 => 856 | 5 => 713 | 7 => 652 | 8 => 1521 | _ => 0
    | 8 => match r % 9 with | 1 => 931 | 2 => 1493 | 4 => 1115 | 5 => 665 | 7 => 514 | 8 => 1480 | _ => 0
    | _ => 0
  | 2 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 959 | 2 => 1362 | 4 => 792 | 5 => 866 | 7 => 600 | 8 => 1043 | _ => 0
    | 1 => match r % 9 with | 1 => 1115 | 2 => 1235 | 4 => 1103 | 5 => 780 | 7 => 606 | 8 => 1291 | _ => 0
    | 2 => match r % 9 with | 1 => 939 | 2 => 1505 | 4 => 1082 | 5 => 682 | 7 => 533 | 8 => 1460 | _ => 0
    | 3 => match r % 9 with | 1 => 1080 | 2 => 1226 | 4 => 789 | 5 => 800 | 7 => 526 | 8 => 1015 | _ => 0
    | 4 => match r % 9 with | 1 => 1074 | 2 => 1237 | 4 => 1056 | 5 => 732 | 7 => 642 | 8 => 1520 | _ => 0
    | 5 => match r % 9 with | 1 => 945 | 2 => 1384 | 4 => 1005 | 5 => 673 | 7 => 523 | 8 => 1196 | _ => 0
    | 6 => match r % 9 with | 1 => 931 | 2 => 1396 | 4 => 757 | 5 => 845 | 7 => 543 | 8 => 1015 | _ => 0
    | 7 => match r % 9 with | 1 => 1039 | 2 => 1204 | 4 => 887 | 5 => 695 | 7 => 608 | 8 => 1489 | _ => 0
    | 8 => match r % 9 with | 1 => 897 | 2 => 1501 | 4 => 1078 | 5 => 682 | 7 => 508 | 8 => 1442 | _ => 0
    | _ => 0
  | 3 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 1025 | 2 => 1336 | 4 => 792 | 5 => 877 | 7 => 598 | 8 => 1085 | _ => 0
    | 1 => match r % 9 with | 1 => 1147 | 2 => 1228 | 4 => 1027 | 5 => 780 | 7 => 576 | 8 => 1319 | _ => 0
    | 2 => match r % 9 with | 1 => 955 | 2 => 1548 | 4 => 1025 | 5 => 700 | 7 => 515 | 8 => 1364 | _ => 0
    | 3 => match r % 9 with | 1 => 1057 | 2 => 1228 | 4 => 782 | 5 => 781 | 7 => 536 | 8 => 954 | _ => 0
    | 4 => match r % 9 with | 1 => 1023 | 2 => 1271 | 4 => 954 | 5 => 766 | 7 => 618 | 8 => 1371 | _ => 0
    | 5 => match r % 9 with | 1 => 926 | 2 => 1399 | 4 => 968 | 5 => 697 | 7 => 526 | 8 => 1137 | _ => 0
    | 6 => match r % 9 with | 1 => 947 | 2 => 1378 | 4 => 736 | 5 => 866 | 7 => 570 | 8 => 1032 | _ => 0
    | 7 => match r % 9 with | 1 => 1018 | 2 => 1237 | 4 => 881 | 5 => 702 | 7 => 583 | 8 => 1482 | _ => 0
    | 8 => match r % 9 with | 1 => 884 | 2 => 1369 | 4 => 1180 | 5 => 683 | 7 => 500 | 8 => 1266 | _ => 0
    | _ => 0
  | 4 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 1039 | 2 => 1274 | 4 => 786 | 5 => 828 | 7 => 580 | 8 => 1052 | _ => 0
    | 1 => match r % 9 with | 1 => 1151 | 2 => 1236 | 4 => 1126 | 5 => 797 | 7 => 604 | 8 => 1292 | _ => 0
    | 2 => match r % 9 with | 1 => 911 | 2 => 1481 | 4 => 1118 | 5 => 693 | 7 => 524 | 8 => 1466 | _ => 0
    | 3 => match r % 9 with | 1 => 1036 | 2 => 1230 | 4 => 757 | 5 => 805 | 7 => 527 | 8 => 981 | _ => 0
    | 4 => match r % 9 with | 1 => 1108 | 2 => 1248 | 4 => 1024 | 5 => 768 | 7 => 623 | 8 => 1437 | _ => 0
    | 5 => match r % 9 with | 1 => 907 | 2 => 1379 | 4 => 979 | 5 => 708 | 7 => 530 | 8 => 1189 | _ => 0
    | 6 => match r % 9 with | 1 => 948 | 2 => 1435 | 4 => 722 | 5 => 777 | 7 => 580 | 8 => 1048 | _ => 0
    | 7 => match r % 9 with | 1 => 1063 | 2 => 1172 | 4 => 827 | 5 => 699 | 7 => 640 | 8 => 1536 | _ => 0
    | 8 => match r % 9 with | 1 => 913 | 2 => 1427 | 4 => 1119 | 5 => 667 | 7 => 527 | 8 => 1403 | _ => 0
    | _ => 0
  | 5 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 973 | 2 => 1353 | 4 => 816 | 5 => 853 | 7 => 612 | 8 => 1030 | _ => 0
    | 1 => match r % 9 with | 1 => 1092 | 2 => 1255 | 4 => 1120 | 5 => 791 | 7 => 588 | 8 => 1335 | _ => 0
    | 2 => match r % 9 with | 1 => 894 | 2 => 1505 | 4 => 1060 | 5 => 695 | 7 => 541 | 8 => 1422 | _ => 0
    | 3 => match r % 9 with | 1 => 1085 | 2 => 1237 | 4 => 801 | 5 => 792 | 7 => 536 | 8 => 1006 | _ => 0
    | 4 => match r % 9 with | 1 => 1123 | 2 => 1231 | 4 => 1114 | 5 => 722 | 7 => 652 | 8 => 1464 | _ => 0
    | 5 => match r % 9 with | 1 => 929 | 2 => 1381 | 4 => 972 | 5 => 707 | 7 => 513 | 8 => 1178 | _ => 0
    | 6 => match r % 9 with | 1 => 923 | 2 => 1360 | 4 => 764 | 5 => 808 | 7 => 551 | 8 => 1006 | _ => 0
    | 7 => match r % 9 with | 1 => 1042 | 2 => 1192 | 4 => 900 | 5 => 701 | 7 => 636 | 8 => 1432 | _ => 0
    | 8 => match r % 9 with | 1 => 906 | 2 => 1530 | 4 => 1121 | 5 => 675 | 7 => 513 | 8 => 1296 | _ => 0
    | _ => 0
  | 6 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 1006 | 2 => 1362 | 4 => 816 | 5 => 863 | 7 => 587 | 8 => 1052 | _ => 0
    | 1 => match r % 9 with | 1 => 1165 | 2 => 1208 | 4 => 1027 | 5 => 795 | 7 => 588 | 8 => 1330 | _ => 0
    | 2 => match r % 9 with | 1 => 957 | 2 => 1524 | 4 => 1032 | 5 => 697 | 7 => 524 | 8 => 1364 | _ => 0
    | 3 => match r % 9 with | 1 => 1037 | 2 => 1240 | 4 => 777 | 5 => 766 | 7 => 528 | 8 => 960 | _ => 0
    | 4 => match r % 9 with | 1 => 1030 | 2 => 1269 | 4 => 953 | 5 => 782 | 7 => 623 | 8 => 1362 | _ => 0
    | 5 => match r % 9 with | 1 => 930 | 2 => 1417 | 4 => 972 | 5 => 685 | 7 => 521 | 8 => 1126 | _ => 0
    | 6 => match r % 9 with | 1 => 926 | 2 => 1404 | 4 => 738 | 5 => 834 | 7 => 578 | 8 => 1039 | _ => 0
    | 7 => match r % 9 with | 1 => 1038 | 2 => 1206 | 4 => 895 | 5 => 713 | 7 => 585 | 8 => 1454 | _ => 0
    | 8 => match r % 9 with | 1 => 882 | 2 => 1359 | 4 => 1156 | 5 => 687 | 7 => 502 | 8 => 1268 | _ => 0
    | _ => 0
  | 7 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 1018 | 2 => 1310 | 4 => 775 | 5 => 822 | 7 => 595 | 8 => 1022 | _ => 0
    | 1 => match r % 9 with | 1 => 1133 | 2 => 1231 | 4 => 1070 | 5 => 816 | 7 => 596 | 8 => 1286 | _ => 0
    | 2 => match r % 9 with | 1 => 926 | 2 => 1461 | 4 => 1102 | 5 => 699 | 7 => 532 | 8 => 1531 | _ => 0
    | 3 => match r % 9 with | 1 => 1024 | 2 => 1258 | 4 => 757 | 5 => 784 | 7 => 527 | 8 => 978 | _ => 0
    | 4 => match r % 9 with | 1 => 1151 | 2 => 1231 | 4 => 975 | 5 => 757 | 7 => 649 | 8 => 1460 | _ => 0
    | 5 => match r % 9 with | 1 => 909 | 2 => 1352 | 4 => 1001 | 5 => 720 | 7 => 524 | 8 => 1170 | _ => 0
    | 6 => match r % 9 with | 1 => 933 | 2 => 1407 | 4 => 722 | 5 => 775 | 7 => 588 | 8 => 1049 | _ => 0
    | 7 => match r % 9 with | 1 => 1067 | 2 => 1174 | 4 => 847 | 5 => 697 | 7 => 628 | 8 => 1568 | _ => 0
    | 8 => match r % 9 with | 1 => 908 | 2 => 1472 | 4 => 1094 | 5 => 664 | 7 => 517 | 8 => 1448 | _ => 0
    | _ => 0
  | 8 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 986 | 2 => 1381 | 4 => 769 | 5 => 853 | 7 => 614 | 8 => 1045 | _ => 0
    | 1 => match r % 9 with | 1 => 1100 | 2 => 1224 | 4 => 1152 | 5 => 771 | 7 => 590 | 8 => 1307 | _ => 0
    | 2 => match r % 9 with | 1 => 926 | 2 => 1529 | 4 => 1099 | 5 => 684 | 7 => 542 | 8 => 1496 | _ => 0
    | 3 => match r % 9 with | 1 => 1059 | 2 => 1237 | 4 => 789 | 5 => 803 | 7 => 524 | 8 => 979 | _ => 0
    | 4 => match r % 9 with | 1 => 1108 | 2 => 1210 | 4 => 1090 | 5 => 742 | 7 => 642 | 8 => 1486 | _ => 0
    | 5 => match r % 9 with | 1 => 921 | 2 => 1422 | 4 => 984 | 5 => 697 | 7 => 515 | 8 => 1165 | _ => 0
    | 6 => match r % 9 with | 1 => 931 | 2 => 1376 | 4 => 737 | 5 => 834 | 7 => 558 | 8 => 1006 | _ => 0
    | 7 => match r % 9 with | 1 => 1070 | 2 => 1198 | 4 => 877 | 5 => 701 | 7 => 628 | 8 => 1528 | _ => 0
    | 8 => match r % 9 with | 1 => 902 | 2 => 1472 | 4 => 1150 | 5 => 679 | 7 => 511 | 8 => 1360 | _ => 0
    | _ => 0
  | _ => 0

/-- Pure-`ℕ` `m = 6` `C = 1` upper Perron certificate (`1343/1000 = 1.343`, `[401, 1449]`) on `mod 729`. -/
def alComp6UbTab (r : ℕ) : ℕ :=
  match r / 81 with
  | 0 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 859 | 2 => 1152 | 4 => 683 | 5 => 686 | 7 => 466 | 8 => 917 | _ => 0
    | 1 => match r % 9 with | 1 => 920 | 2 => 1027 | 4 => 873 | 5 => 625 | 7 => 470 | 8 => 1096 | _ => 0
    | 2 => match r % 9 with | 1 => 787 | 2 => 1235 | 4 => 872 | 5 => 572 | 7 => 429 | 8 => 1172 | _ => 0
    | 3 => match r % 9 with | 1 => 838 | 2 => 1079 | 4 => 683 | 5 => 631 | 7 => 438 | 8 => 780 | _ => 0
    | 4 => match r % 9 with | 1 => 863 | 2 => 1056 | 4 => 779 | 5 => 636 | 7 => 532 | 8 => 1170 | _ => 0
    | 5 => match r % 9 with | 1 => 767 | 2 => 1207 | 4 => 828 | 5 => 575 | 7 => 448 | 8 => 899 | _ => 0
    | 6 => match r % 9 with | 1 => 765 | 2 => 1125 | 4 => 607 | 5 => 717 | 7 => 480 | 8 => 916 | _ => 0
    | 7 => match r % 9 with | 1 => 846 | 2 => 1021 | 4 => 756 | 5 => 587 | 7 => 465 | 8 => 1280 | _ => 0
    | 8 => match r % 9 with | 1 => 726 | 2 => 1159 | 4 => 980 | 5 => 592 | 7 => 413 | 8 => 1046 | _ => 0
    | _ => 0
  | 1 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 852 | 2 => 1093 | 4 => 668 | 5 => 714 | 7 => 491 | 8 => 946 | _ => 0
    | 1 => match r % 9 with | 1 => 1079 | 2 => 1030 | 4 => 937 | 5 => 705 | 7 => 500 | 8 => 1111 | _ => 0
    | 2 => match r % 9 with | 1 => 770 | 2 => 1235 | 4 => 1003 | 5 => 601 | 7 => 401 | 8 => 1286 | _ => 0
    | 3 => match r % 9 with | 1 => 886 | 2 => 1027 | 4 => 645 | 5 => 662 | 7 => 417 | 8 => 815 | _ => 0
    | 4 => match r % 9 with | 1 => 961 | 2 => 968 | 4 => 981 | 5 => 644 | 7 => 567 | 8 => 1215 | _ => 0
    | 5 => match r % 9 with | 1 => 770 | 2 => 1135 | 4 => 838 | 5 => 627 | 7 => 434 | 8 => 1015 | _ => 0
    | 6 => match r % 9 with | 1 => 786 | 2 => 1282 | 4 => 586 | 5 => 624 | 7 => 487 | 8 => 911 | _ => 0
    | 7 => match r % 9 with | 1 => 871 | 2 => 975 | 4 => 728 | 5 => 596 | 7 => 561 | 8 => 1315 | _ => 0
    | 8 => match r % 9 with | 1 => 794 | 2 => 1299 | 4 => 967 | 5 => 554 | 7 => 427 | 8 => 1336 | _ => 0
    | _ => 0
  | 2 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 784 | 2 => 1143 | 4 => 668 | 5 => 760 | 7 => 498 | 8 => 897 | _ => 0
    | 1 => match r % 9 with | 1 => 957 | 2 => 1034 | 4 => 985 | 5 => 659 | 7 => 517 | 8 => 1124 | _ => 0
    | 2 => match r % 9 with | 1 => 801 | 2 => 1449 | 4 => 902 | 5 => 571 | 7 => 438 | 8 => 1258 | _ => 0
    | 3 => match r % 9 with | 1 => 945 | 2 => 1006 | 4 => 673 | 5 => 671 | 7 => 426 | 8 => 865 | _ => 0
    | 4 => match r % 9 with | 1 => 904 | 2 => 1034 | 4 => 884 | 5 => 607 | 7 => 600 | 8 => 1346 | _ => 0
    | 5 => match r % 9 with | 1 => 805 | 2 => 1161 | 4 => 858 | 5 => 538 | 7 => 429 | 8 => 1027 | _ => 0
    | 6 => match r % 9 with | 1 => 759 | 2 => 1189 | 4 => 637 | 5 => 722 | 7 => 436 | 8 => 866 | _ => 0
    | 7 => match r % 9 with | 1 => 888 | 2 => 1041 | 4 => 752 | 5 => 560 | 7 => 502 | 8 => 1304 | _ => 0
    | 8 => match r % 9 with | 1 => 744 | 2 => 1290 | 4 => 887 | 5 => 579 | 7 => 414 | 8 => 1317 | _ => 0
    | _ => 0
  | 3 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 863 | 2 => 1160 | 4 => 668 | 5 => 761 | 7 => 507 | 8 => 966 | _ => 0
    | 1 => match r % 9 with | 1 => 1003 | 2 => 1033 | 4 => 855 | 5 => 677 | 7 => 489 | 8 => 1125 | _ => 0
    | 2 => match r % 9 with | 1 => 841 | 2 => 1369 | 4 => 862 | 5 => 582 | 7 => 417 | 8 => 1180 | _ => 0
    | 3 => match r % 9 with | 1 => 911 | 2 => 1055 | 4 => 642 | 5 => 659 | 7 => 447 | 8 => 786 | _ => 0
    | 4 => match r % 9 with | 1 => 837 | 2 => 1112 | 4 => 822 | 5 => 654 | 7 => 511 | 8 => 1147 | _ => 0
    | 5 => match r % 9 with | 1 => 776 | 2 => 1169 | 4 => 799 | 5 => 586 | 7 => 429 | 8 => 977 | _ => 0
    | 6 => match r % 9 with | 1 => 799 | 2 => 1217 | 4 => 607 | 5 => 753 | 7 => 481 | 8 => 880 | _ => 0
    | 7 => match r % 9 with | 1 => 879 | 2 => 1065 | 4 => 741 | 5 => 577 | 7 => 481 | 8 => 1298 | _ => 0
    | 8 => match r % 9 with | 1 => 742 | 2 => 1161 | 4 => 1069 | 5 => 573 | 7 => 407 | 8 => 1080 | _ => 0
    | _ => 0
  | 4 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 887 | 2 => 1052 | 4 => 648 | 5 => 713 | 7 => 481 | 8 => 896 | _ => 0
    | 1 => match r % 9 with | 1 => 1019 | 2 => 1047 | 4 => 986 | 5 => 668 | 7 => 510 | 8 => 1100 | _ => 0
    | 2 => match r % 9 with | 1 => 750 | 2 => 1284 | 4 => 954 | 5 => 579 | 7 => 437 | 8 => 1321 | _ => 0
    | 3 => match r % 9 with | 1 => 884 | 2 => 1050 | 4 => 632 | 5 => 694 | 7 => 434 | 8 => 825 | _ => 0
    | 4 => match r % 9 with | 1 => 978 | 2 => 1075 | 4 => 964 | 5 => 641 | 7 => 511 | 8 => 1211 | _ => 0
    | 5 => match r % 9 with | 1 => 765 | 2 => 1187 | 4 => 817 | 5 => 587 | 7 => 426 | 8 => 1039 | _ => 0
    | 6 => match r % 9 with | 1 => 804 | 2 => 1269 | 4 => 581 | 5 => 644 | 7 => 474 | 8 => 903 | _ => 0
    | 7 => match r % 9 with | 1 => 899 | 2 => 983 | 4 => 670 | 5 => 571 | 7 => 534 | 8 => 1377 | _ => 0
    | 8 => match r % 9 with | 1 => 761 | 2 => 1213 | 4 => 954 | 5 => 542 | 7 => 441 | 8 => 1187 | _ => 0
    | _ => 0
  | 5 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 814 | 2 => 1176 | 4 => 705 | 5 => 805 | 7 => 525 | 8 => 863 | _ => 0
    | 1 => match r % 9 with | 1 => 920 | 2 => 1080 | 4 => 958 | 5 => 661 | 7 => 493 | 8 => 1152 | _ => 0
    | 2 => match r % 9 with | 1 => 721 | 2 => 1343 | 4 => 905 | 5 => 575 | 7 => 467 | 8 => 1195 | _ => 0
    | 3 => match r % 9 with | 1 => 955 | 2 => 1018 | 4 => 679 | 5 => 650 | 7 => 444 | 8 => 855 | _ => 0
    | 4 => match r % 9 with | 1 => 968 | 2 => 1054 | 4 => 995 | 5 => 585 | 7 => 566 | 8 => 1282 | _ => 0
    | 5 => match r % 9 with | 1 => 770 | 2 => 1192 | 4 => 837 | 5 => 598 | 7 => 426 | 8 => 1009 | _ => 0
    | 6 => match r % 9 with | 1 => 750 | 2 => 1160 | 4 => 645 | 5 => 674 | 7 => 452 | 8 => 894 | _ => 0
    | 7 => match r % 9 with | 1 => 865 | 2 => 998 | 4 => 765 | 5 => 566 | 7 => 538 | 8 => 1190 | _ => 0
    | 8 => match r % 9 with | 1 => 776 | 2 => 1356 | 4 => 972 | 5 => 555 | 7 => 432 | 8 => 1130 | _ => 0
    | _ => 0
  | 6 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 864 | 2 => 1158 | 4 => 720 | 5 => 748 | 7 => 505 | 8 => 896 | _ => 0
    | 1 => match r % 9 with | 1 => 1020 | 2 => 1009 | 4 => 879 | 5 => 680 | 7 => 491 | 8 => 1113 | _ => 0
    | 2 => match r % 9 with | 1 => 828 | 2 => 1347 | 4 => 855 | 5 => 579 | 7 => 437 | 8 => 1147 | _ => 0
    | 3 => match r % 9 with | 1 => 907 | 2 => 1037 | 4 => 656 | 5 => 656 | 7 => 430 | 8 => 806 | _ => 0
    | 4 => match r % 9 with | 1 => 865 | 2 => 1129 | 4 => 805 | 5 => 662 | 7 => 531 | 8 => 1157 | _ => 0
    | 5 => match r % 9 with | 1 => 780 | 2 => 1231 | 4 => 820 | 5 => 560 | 7 => 432 | 8 => 940 | _ => 0
    | 6 => match r % 9 with | 1 => 782 | 2 => 1223 | 4 => 615 | 5 => 729 | 7 => 478 | 8 => 861 | _ => 0
    | 7 => match r % 9 with | 1 => 884 | 2 => 1031 | 4 => 774 | 5 => 600 | 7 => 480 | 8 => 1237 | _ => 0
    | 8 => match r % 9 with | 1 => 732 | 2 => 1123 | 4 => 1026 | 5 => 568 | 7 => 404 | 8 => 1103 | _ => 0
    | _ => 0
  | 7 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 877 | 2 => 1124 | 4 => 643 | 5 => 686 | 7 => 493 | 8 => 848 | _ => 0
    | 1 => match r % 9 with | 1 => 1000 | 2 => 1041 | 4 => 890 | 5 => 712 | 7 => 484 | 8 => 1073 | _ => 0
    | 2 => match r % 9 with | 1 => 785 | 2 => 1283 | 4 => 955 | 5 => 575 | 7 => 446 | 8 => 1386 | _ => 0
    | 3 => match r % 9 with | 1 => 864 | 2 => 1072 | 4 => 666 | 5 => 645 | 7 => 422 | 8 => 814 | _ => 0
    | 4 => match r % 9 with | 1 => 1010 | 2 => 1053 | 4 => 842 | 5 => 645 | 7 => 557 | 8 => 1263 | _ => 0
    | 5 => match r % 9 with | 1 => 752 | 2 => 1180 | 4 => 829 | 5 => 618 | 7 => 432 | 8 => 994 | _ => 0
    | 6 => match r % 9 with | 1 => 773 | 2 => 1202 | 4 => 601 | 5 => 645 | 7 => 493 | 8 => 888 | _ => 0
    | 7 => match r % 9 with | 1 => 917 | 2 => 996 | 4 => 700 | 5 => 584 | 7 => 543 | 8 => 1435 | _ => 0
    | 8 => match r % 9 with | 1 => 768 | 2 => 1277 | 4 => 922 | 5 => 546 | 7 => 423 | 8 => 1287 | _ => 0
    | _ => 0
  | 8 => match (r % 81) / 9 with
    | 0 => match r % 9 with | 1 => 837 | 2 => 1190 | 4 => 632 | 5 => 746 | 7 => 531 | 8 => 870 | _ => 0
    | 1 => match r % 9 with | 1 => 956 | 2 => 1042 | 4 => 1033 | 5 => 645 | 7 => 481 | 8 => 1100 | _ => 0
    | 2 => match r % 9 with | 1 => 785 | 2 => 1368 | 4 => 941 | 5 => 561 | 7 => 461 | 8 => 1324 | _ => 0
    | 3 => match r % 9 with | 1 => 896 | 2 => 1047 | 4 => 662 | 5 => 684 | 7 => 435 | 8 => 850 | _ => 0
    | 4 => match r % 9 with | 1 => 951 | 2 => 1006 | 4 => 959 | 5 => 624 | 7 => 556 | 8 => 1281 | _ => 0
    | 5 => match r % 9 with | 1 => 776 | 2 => 1250 | 4 => 820 | 5 => 586 | 7 => 418 | 8 => 1009 | _ => 0
    | 6 => match r % 9 with | 1 => 780 | 2 => 1187 | 4 => 633 | 5 => 709 | 7 => 465 | 8 => 848 | _ => 0
    | 7 => match r % 9 with | 1 => 931 | 2 => 1012 | 4 => 752 | 5 => 582 | 7 => 528 | 8 => 1356 | _ => 0
    | 8 => match r % 9 with | 1 => 754 | 2 => 1313 | 4 => 1011 | 5 => 563 | 7 => 420 | 8 => 1294 | _ => 0
    | _ => 0
  | _ => 0

private lemma alComp5Lb_grid_ok :
    allGrid (checkCompLb 243 81 53 40 400 1206 alComp5LbTab) 27 9 = true := rfl

private lemma alComp5Ub_grid_ok :
    allGrid (checkCompUb 243 81 337 250 401 1430 alComp5UbTab) 27 9 = true := rfl

private lemma alComp6Lb_grid_ok :
    allGrid (checkCompLb 729 243 166 125 500 1568 alComp6LbTab) 27 27 = true := rfl

private lemma alComp6Ub_grid_ok :
    allGrid (checkCompUb 729 243 1343 1000 401 1449 alComp6UbTab) 27 27 = true := rfl

private lemma alComp5Lb_cert (r : ℕ) (hr : r < 243) :
    checkCompLb 243 81 53 40 400 1206 alComp5LbTab r = true :=
  allGrid_spec alComp5Lb_grid_ok r (by omega)

private lemma alComp5Ub_cert (r : ℕ) (hr : r < 243) :
    checkCompUb 243 81 337 250 401 1430 alComp5UbTab r = true :=
  allGrid_spec alComp5Ub_grid_ok r (by omega)

private lemma alComp6Lb_cert (r : ℕ) (hr : r < 729) :
    checkCompLb 729 243 166 125 500 1568 alComp6LbTab r = true :=
  allGrid_spec alComp6Lb_grid_ok r (by omega)

private lemma alComp6Ub_cert (r : ℕ) (hr : r < 729) :
    checkCompUb 729 243 1343 1000 401 1449 alComp6UbTab r = true :=
  allGrid_spec alComp6Ub_grid_ok r (by omega)

private lemma alTab_bounds_of_compLb {M Mp P Q vmin vmax : ℕ} {v : ℕ → ℕ}
    (hcert : ∀ r, r < M → checkCompLb M Mp P Q vmin vmax v r = true)
    {r : ℕ} (hr : r < M) (h3 : r % 3 ≠ 0) : vmin ≤ v r ∧ v r ≤ vmax := by
  have h := hcert r hr
  unfold checkCompLb at h
  simp only [beq_iff_eq, h3, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h
  exact h.1

private lemma alTab_bounds_of_compUb {M Mp P Q wmin wmax : ℕ} {w : ℕ → ℕ}
    (hcert : ∀ r, r < M → checkCompUb M Mp P Q wmin wmax w r = true)
    {r : ℕ} (hr : r < M) (h3 : r % 3 ≠ 0) : wmin ≤ w r ∧ w r ≤ wmax := by
  have h := hcert r hr
  unfold checkCompUb at h
  simp only [beq_iff_eq, h3, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h
  exact h.1

/-- **Pure-`ℕ` `m = 5` Applegate–Lagarias Bounds for Compressed `3x + 1`** (`[53/40, 337/250]`,
beating Applegate–Lagarias 1995 `[1.30208, 1.35838]` on BOTH sides!). -/
theorem compPredCount_m5_bounds_nat (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    53 ^ k * 400 ≤ 40 ^ k * 1206 * compPredCount k a ∧
    250 ^ k * compPredCount k a ≤ 337 ^ k * 1430 := by
  have hr_lt : a % 243 < 243 := Nat.mod_lt a (by decide)
  have hr3 : (a % 243) % 3 ≠ 0 := by rw [mod_three_dvd_of_mul (show 243 = 3 * 81 by decide)]; omega
  have hlb := compPredCount_lb_of_cert (show 243 = 3 * 81 by decide) ⟨27, by decide⟩ (by decide) alComp5Lb_cert k ha h3
  have hub := compPredCount_ub_of_cert (show 243 = 3 * 81 by decide) ⟨27, by decide⟩ (by decide)
    (by decide : 250 ≤ 337) (by decide : 1 ≤ 401) alComp5Ub_cert k ha h3
  have hv := (alTab_bounds_of_compLb alComp5Lb_cert hr_lt hr3).1
  have hw := (alTab_bounds_of_compUb alComp5Ub_cert hr_lt hr3).2
  exact ⟨le_trans (Nat.mul_le_mul_left _ hv) hlb, le_trans hub (Nat.mul_le_mul_left _ hw)⟩

theorem compPredCount_m5_bounds (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    (200 / 603 : ℝ) * (53 / 40 : ℝ) ^ k ≤ (compPredCount k a : ℝ) ∧
    (compPredCount k a : ℝ) ≤ 1430 * (337 / 250 : ℝ) ^ k := by
  obtain ⟨hlb, hub⟩ := compPredCount_m5_bounds_nat k ha h3
  have h1 := real_lb_of_pure_nat (by decide : 0 < 40) (by decide : 0 < 1206) hlb
  have h2 := real_ub_of_pure_nat (by decide : 0 < 250) hub
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- **Pure-`ℕ` `m = 6` Sharper Applegate–Lagarias Bounds for Compressed `3x + 1`**
(`[166/125, 1343/1000] = [1.328, 1.343]`, `486` coprime states mod `729`). -/
theorem compPredCount_m6_bounds_nat (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    166 ^ k * 500 ≤ 125 ^ k * 1568 * compPredCount k a ∧
    1000 ^ k * compPredCount k a ≤ 1343 ^ k * 1449 := by
  have hr_lt : a % 729 < 729 := Nat.mod_lt a (by decide)
  have hr3 : (a % 729) % 3 ≠ 0 := by rw [mod_three_dvd_of_mul (show 729 = 3 * 243 by decide)]; omega
  have hlb := compPredCount_lb_of_cert (show 729 = 3 * 243 by decide) ⟨81, by decide⟩ (by decide) alComp6Lb_cert k ha h3
  have hub := compPredCount_ub_of_cert (show 729 = 3 * 243 by decide) ⟨81, by decide⟩ (by decide)
    (by decide : 1000 ≤ 1343) (by decide : 1 ≤ 401) alComp6Ub_cert k ha h3
  have hv := (alTab_bounds_of_compLb alComp6Lb_cert hr_lt hr3).1
  have hw := (alTab_bounds_of_compUb alComp6Ub_cert hr_lt hr3).2
  exact ⟨le_trans (Nat.mul_le_mul_left _ hv) hlb, le_trans hub (Nat.mul_le_mul_left _ hw)⟩

theorem compPredCount_m6_bounds (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    (125 / 392 : ℝ) * (166 / 125 : ℝ) ^ k ≤ (compPredCount k a : ℝ) ∧
    (compPredCount k a : ℝ) ≤ 1449 * (1343 / 1000 : ℝ) ^ k := by
  obtain ⟨hlb, hub⟩ := compPredCount_m6_bounds_nat k ha h3
  have h1 := real_lb_of_pure_nat (by decide : 0 < 125) (by decide : 0 < 1568) hlb
  have h2 := real_ub_of_pure_nat (by decide : 0 < 1000) hub
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- **Zero-Extra-Array `m = 5` Bounds for Compressed `3x - 1`** (`[53/40, 337/250]` via reflection `a ↦ 243 - a % 243`). -/
theorem compNegPredCount_m5_bounds_nat (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    53 ^ k * 400 ≤ 40 ^ k * 1206 * compNegPredCount k a ∧
    250 ^ k * compNegPredCount k a ≤ 337 ^ k * 1430 := by
  have hr_lt : a % 243 < 243 := Nat.mod_lt a (by decide)
  have hr3 : (a % 243) % 3 ≠ 0 := by rw [mod_three_dvd_of_mul (show 243 = 3 * 81 by decide)]; omega
  have href_lt : 243 - a % 243 < 243 := by omega
  have href3 : (243 - a % 243) % 3 ≠ 0 := by omega
  have hlb := compNegPredCount_lb_of_reflected_cert (show 243 = 3 * 81 by decide) (by decide)
    ⟨27, by decide⟩ (by decide) alComp5Lb_cert k ha h3
  have hub := compNegPredCount_ub_of_reflected_cert (show 243 = 3 * 81 by decide) (by decide)
    ⟨27, by decide⟩ (by decide) (by decide : 250 ≤ 337) (by decide : 1 ≤ 401) alComp5Ub_cert k ha h3
  have hv := (alTab_bounds_of_compLb alComp5Lb_cert href_lt href3).1
  have hw := (alTab_bounds_of_compUb alComp5Ub_cert href_lt href3).2
  exact ⟨le_trans (Nat.mul_le_mul_left _ hv) hlb, le_trans hub (Nat.mul_le_mul_left _ hw)⟩

theorem compNegPredCount_m5_bounds (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    (200 / 603 : ℝ) * (53 / 40 : ℝ) ^ k ≤ (compNegPredCount k a : ℝ) ∧
    (compNegPredCount k a : ℝ) ≤ 1430 * (337 / 250 : ℝ) ^ k := by
  obtain ⟨hlb, hub⟩ := compNegPredCount_m5_bounds_nat k ha h3
  have h1 := real_lb_of_pure_nat (by decide : 0 < 40) (by decide : 0 < 1206) hlb
  have h2 := real_ub_of_pure_nat (by decide : 0 < 250) hub
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- **Zero-Extra-Array `m = 6` Bounds for Compressed `3x - 1`** (`[166/125, 1343/1000]` via reflection `a ↦ 729 - a % 729`). -/
theorem compNegPredCount_m6_bounds_nat (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    166 ^ k * 500 ≤ 125 ^ k * 1568 * compNegPredCount k a ∧
    1000 ^ k * compNegPredCount k a ≤ 1343 ^ k * 1449 := by
  have hr_lt : a % 729 < 729 := Nat.mod_lt a (by decide)
  have hr3 : (a % 729) % 3 ≠ 0 := by rw [mod_three_dvd_of_mul (show 729 = 3 * 243 by decide)]; omega
  have href_lt : 729 - a % 729 < 729 := by omega
  have href3 : (729 - a % 729) % 3 ≠ 0 := by omega
  have hlb := compNegPredCount_lb_of_reflected_cert (show 729 = 3 * 243 by decide) (by decide)
    ⟨81, by decide⟩ (by decide) alComp6Lb_cert k ha h3
  have hub := compNegPredCount_ub_of_reflected_cert (show 729 = 3 * 243 by decide) (by decide)
    ⟨81, by decide⟩ (by decide) (by decide : 1000 ≤ 1343) (by decide : 1 ≤ 401) alComp6Ub_cert k ha h3
  have hv := (alTab_bounds_of_compLb alComp6Lb_cert href_lt href3).1
  have hw := (alTab_bounds_of_compUb alComp6Ub_cert href_lt href3).2
  exact ⟨le_trans (Nat.mul_le_mul_left _ hv) hlb, le_trans hub (Nat.mul_le_mul_left _ hw)⟩

theorem compNegPredCount_m6_bounds (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    (125 / 392 : ℝ) * (166 / 125 : ℝ) ^ k ≤ (compNegPredCount k a : ℝ) ∧
    (compNegPredCount k a : ℝ) ≤ 1449 * (1343 / 1000 : ℝ) ^ k := by
  obtain ⟨hlb, hub⟩ := compNegPredCount_m6_bounds_nat k ha h3
  have h1 := real_lb_of_pure_nat (by decide : 0 < 125) (by decide : 0 < 1568) hlb
  have h2 := real_ub_of_pure_nat (by decide : 0 < 1000) hub
  norm_num at h1 h2
  exact ⟨h1, h2⟩

end CompressedAndReflectionBounds

/-!
## §3. Pure-`ℕ` Bounds for Standard Collatz `C^{-k}(a)` (`m = 5`) & Expansive `5x + 1` `T_5^{-k}(a)` (`m = 4`)
-/

section StandardAndFiveXPlusOneBounds

/-!
### 3A. Standard Collatz `C^{-k}(a)` (`m = 5`, `324` coprime states mod `486`: `[1261/1000, 317/250]`)
-/

/-- Odd lift helper for standard Collatz modulo `2 * 3^m`: shifts an even candidate by `+ 3^m`. -/
def stdOddLift (M3 c : ℕ) : ℕ :=
  if c % 2 == 1 then c else c + M3

/-- Pure-kernel Boolean verifier for standard Collatz lower certificate on `mod 486`. -/
def checkStd5Lb (P Q vmin vmax : ℕ) (v : ℕ → ℕ) (r : ℕ) : Bool :=
  if r % 3 == 0 then true
  else
    let ev := v ((2 * r) % 486)
    let rhs :=
      if r % 6 == 4 && r % 18 != 10 then
        let b := ((r - 1) / 3) % 81
        let l0 := stdOddLift 243 b
        let l1 := stdOddLift 243 (b + 81)
        let l2 := stdOddLift 243 (b + 162)
        ev + min (v l0) (min (v l1) (v l2))
      else ev
    Nat.ble vmin (v r) && Nat.ble (v r) vmax && Nat.ble (P * v r) (Q * rhs)

/-- Pure-kernel Boolean verifier for standard Collatz `C = 1` upper certificate on `mod 486`. -/
def checkStd5Ub (P Q wmin wmax : ℕ) (w : ℕ → ℕ) (r : ℕ) : Bool :=
  if r % 3 == 0 then true
  else
    let ev := w ((2 * r) % 486)
    let ok :=
      if r % 18 == 10 then
        Nat.ble (Q * ev + Q) (P * w r)
      else if r % 6 == 4 then
        let b := ((r - 1) / 3) % 81
        let l0 := stdOddLift 243 b
        let l1 := stdOddLift 243 (b + 81)
        let l2 := stdOddLift 243 (b + 162)
        let mx := max (w l0) (max (w l1) (w l2))
        Nat.ble (Q * (ev + mx)) (P * w r)
      else
        Nat.ble (Q * ev) (P * w r)
    Nat.ble wmin (w r) && Nat.ble (w r) wmax && ok

private lemma std5_odd_lift_mem {a : ℕ} (h6 : a % 6 = 4) :
    let r := a % 486
    let b := ((r - 1) / 3) % 81
    let c := (a - 1) / 3
    c % 486 = stdOddLift 243 b ∨
    c % 486 = stdOddLift 243 (b + 81) ∨
    c % 486 = stdOddLift 243 (b + 162) := by
  dsimp only
  set r := a % 486
  have hr6 : r % 6 = 4 := by
    have : (a % 486) % 6 = a % 6 := Nat.mod_mod_of_dvd a ⟨81, by decide⟩
    omega
  have ha_dec : a = 486 * (a / 486) + r := (Nat.div_add_mod a 486).symm
  have hc_eq : (a - 1) / 3 = 162 * (a / 486) + (r - 1) / 3 := by
    have hnum : a - 1 = 3 * (162 * (a / 486)) + (r - 1) := by omega
    rw [hnum, Nat.mul_add_div (by decide : 0 < 3)]
  set c := (a - 1) / 3
  have hc_odd : c % 2 = 1 := by dsimp only [c]; omega
  have hc_mod81 : c % 81 = ((r - 1) / 3) % 81 := by
    rw [hc_eq, show 162 * (a / 486) = 81 * (2 * (a / 486)) by ring, Nat.mul_add_mod]
  set x := c % 486
  have hx_lt : x < 486 := Nat.mod_lt c (by decide)
  have hx_odd : x % 2 = 1 := by
    have : (c % 486) % 2 = c % 2 := Nat.mod_mod_of_dvd c ⟨243, by decide⟩
    omega
  set y := x % 243
  have hy_lt : y < 243 := Nat.mod_lt x (by decide)
  have hy_mod81 : y % 81 = ((r - 1) / 3) % 81 := by
    have h1 : (c % 486) % 81 = c % 81 := Nat.mod_mod_of_dvd c ⟨6, by decide⟩
    have h2 : (x % 243) % 81 = x % 81 := Nat.mod_mod_of_dvd x ⟨3, by decide⟩
    omega
  have hx_eq_lift : x = stdOddLift 243 y := by
    unfold stdOddLift
    have hxy : x = y ∨ x = y + 243 := by omega
    rcases hxy with h | h
    · have hy1 : y % 2 = 1 := by omega
      simp [hy1, h]
    · have hy0 : y % 2 = 0 := by omega
      simp [show ¬ (y % 2 = 1) by omega, h]
  have hy_div : y / 81 < 3 := by omega
  have hy_dec : y = 81 * (y / 81) + ((r - 1) / 3) % 81 := by
    rw [← hy_mod81]; exact (Nat.div_add_mod y 81).symm
  have hcases : y / 81 = 0 ∨ y / 81 = 1 ∨ y / 81 = 2 := by omega
  rw [hx_eq_lift]
  rcases hcases with h0 | h1 | h2
  · left; congr 1; rw [hy_dec, h0]; simp
  · right; left; congr 1; rw [hy_dec, h1]; ring
  · right; right; congr 1; rw [hy_dec, h2]; ring

/-- Pure-`ℕ` standard Collatz `m = 5` lower Perron certificate (`1261/1000 = 1.261`, `[2498, 7290]`) on `mod 486`. -/
def alStd5LbTab (r : ℕ) : ℕ :=
  match r / 54 with
  | 0 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 4327 | 2 => 5457 | 4 => 6882 | 5 => 3625 | 7 => 2721 | 8 => 4432 | _ => 0
    | 1 => match r % 9 with | 1 => 4572 | 2 => 5141 | 4 => 4219 | 5 => 3432 | 7 => 5590 | 8 => 5292 | _ => 0
    | 2 => match r % 9 with | 1 => 4119 | 2 => 5766 | 4 => 6483 | 5 => 3240 | 7 => 2574 | 8 => 5321 | _ => 0
    | 3 => match r % 9 with | 1 => 4329 | 2 => 5209 | 4 => 3486 | 5 => 3482 | 7 => 6674 | 8 => 4217 | _ => 0
    | 4 => match r % 9 with | 1 => 4383 | 2 => 5195 | 4 => 7271 | 5 => 3449 | 7 => 2828 | 8 => 5455 | _ => 0
    | 5 => match r % 9 with | 1 => 4086 | 2 => 5581 | 4 => 4128 | 5 => 3247 | 7 => 6710 | 8 => 4663 | _ => 0
    | _ => 0
  | 1 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 4123 | 2 => 5459 | 4 => 6569 | 5 => 3635 | 7 => 2720 | 8 => 4396 | _ => 0
    | 1 => match r % 9 with | 1 => 4391 | 2 => 5106 | 4 => 3811 | 5 => 3275 | 7 => 5318 | 8 => 5651 | _ => 0
    | 2 => match r % 9 with | 1 => 3973 | 2 => 5528 | 4 => 6551 | 5 => 3210 | 7 => 2498 | 8 => 4950 | _ => 0
    | 3 => match r % 9 with | 1 => 4350 | 2 => 5356 | 4 => 3486 | 5 => 3567 | 7 => 6879 | 8 => 4396 | _ => 0
    | 4 => match r % 9 with | 1 => 4502 | 2 => 5153 | 4 => 7038 | 5 => 3517 | 7 => 2782 | 8 => 5206 | _ => 0
    | 5 => match r % 9 with | 1 => 4095 | 2 => 5674 | 4 => 4475 | 5 => 3256 | 7 => 5881 | 8 => 5549 | _ => 0
    | _ => 0
  | 2 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 4383 | 2 => 5200 | 4 => 6885 | 5 => 3516 | 7 => 2599 | 8 => 4250 | _ => 0
    | 1 => match r % 9 with | 1 => 4584 | 2 => 5088 | 4 => 4047 | 5 => 3431 | 7 => 5544 | 8 => 5526 | _ => 0
    | 2 => match r % 9 with | 1 => 4076 | 2 => 5538 | 4 => 6439 | 5 => 3266 | 7 => 2569 | 8 => 4806 | _ => 0
    | 3 => match r % 9 with | 1 => 4130 | 2 => 5593 | 4 => 3344 | 5 => 3475 | 7 => 7126 | 8 => 4401 | _ => 0
    | 4 => match r % 9 with | 1 => 4425 | 2 => 5010 | 4 => 6971 | 5 => 3269 | 7 => 2882 | 8 => 5725 | _ => 0
    | 5 => match r % 9 with | 1 => 4049 | 2 => 5742 | 4 => 4481 | 5 => 3150 | 7 => 6243 | 8 => 5326 | _ => 0
    | _ => 0
  | 3 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 4247 | 2 => 5486 | 4 => 6755 | 5 => 3570 | 7 => 2789 | 8 => 4396 | _ => 0
    | 1 => match r % 9 with | 1 => 4499 | 2 => 5179 | 4 => 4400 | 5 => 3475 | 7 => 5544 | 8 => 5260 | _ => 0
    | 2 => match r % 9 with | 1 => 4034 | 2 => 5678 | 4 => 6499 | 5 => 3232 | 7 => 2590 | 8 => 5467 | _ => 0
    | 3 => match r % 9 with | 1 => 4435 | 2 => 5214 | 4 => 3490 | 5 => 3509 | 7 => 6565 | 8 => 4297 | _ => 0
    | 4 => match r % 9 with | 1 => 4553 | 2 => 5164 | 4 => 7155 | 5 => 3367 | 7 => 2831 | 8 => 5644 | _ => 0
    | 5 => match r % 9 with | 1 => 4107 | 2 => 5592 | 4 => 4171 | 5 => 3199 | 7 => 6998 | 8 => 4758 | _ => 0
    | _ => 0
  | 4 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 4134 | 2 => 5528 | 4 => 6558 | 5 => 3610 | 7 => 2670 | 8 => 4300 | _ => 0
    | 1 => match r % 9 with | 1 => 4434 | 2 => 5040 | 4 => 3773 | 5 => 3278 | 7 => 5360 | 8 => 5593 | _ => 0
    | 2 => match r % 9 with | 1 => 3996 | 2 => 5781 | 4 => 6416 | 5 => 3168 | 7 => 2512 | 8 => 5104 | _ => 0
    | 3 => match r % 9 with | 1 => 4327 | 2 => 5457 | 4 => 3514 | 5 => 3625 | 7 => 6969 | 8 => 4432 | _ => 0
    | 4 => match r % 9 with | 1 => 4572 | 2 => 5141 | 4 => 6984 | 5 => 3432 | 7 => 2761 | 8 => 5292 | _ => 0
    | 5 => match r % 9 with | 1 => 4119 | 2 => 5766 | 4 => 4325 | 5 => 3240 | 7 => 6061 | 8 => 5321 | _ => 0
    | _ => 0
  | 5 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 4329 | 2 => 5209 | 4 => 7053 | 5 => 3482 | 7 => 2597 | 8 => 4217 | _ => 0
    | 1 => match r % 9 with | 1 => 4383 | 2 => 5195 | 4 => 3925 | 5 => 3449 | 7 => 5550 | 8 => 5455 | _ => 0
    | 2 => match r % 9 with | 1 => 4086 | 2 => 5581 | 4 => 6318 | 5 => 3247 | 7 => 2582 | 8 => 4663 | _ => 0
    | 3 => match r % 9 with | 1 => 4123 | 2 => 5459 | 4 => 3370 | 5 => 3635 | 7 => 7220 | 8 => 4396 | _ => 0
    | 4 => match r % 9 with | 1 => 4391 | 2 => 5106 | 4 => 7241 | 5 => 3275 | 7 => 2755 | 8 => 5651 | _ => 0
    | 5 => match r % 9 with | 1 => 3973 | 2 => 5528 | 4 => 4540 | 5 => 3210 | 7 => 6717 | 8 => 4950 | _ => 0
    | _ => 0
  | 6 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 4350 | 2 => 5356 | 4 => 6919 | 5 => 3567 | 7 => 2755 | 8 => 4396 | _ => 0
    | 1 => match r % 9 with | 1 => 4502 | 2 => 5153 | 4 => 4335 | 5 => 3517 | 7 => 5544 | 8 => 5206 | _ => 0
    | 2 => match r % 9 with | 1 => 4095 | 2 => 5674 | 4 => 6531 | 5 => 3256 | 7 => 2536 | 8 => 5549 | _ => 0
    | 3 => match r % 9 with | 1 => 4383 | 2 => 5200 | 4 => 3409 | 5 => 3516 | 7 => 6634 | 8 => 4250 | _ => 0
    | 4 => match r % 9 with | 1 => 4584 | 2 => 5088 | 4 => 7160 | 5 => 3431 | 7 => 2874 | 8 => 5526 | _ => 0
    | 5 => match r % 9 with | 1 => 4076 | 2 => 5538 | 4 => 4196 | 5 => 3266 | 7 => 6895 | 8 => 4806 | _ => 0
    | _ => 0
  | 7 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 4130 | 2 => 5593 | 4 => 6576 | 5 => 3475 | 7 => 2735 | 8 => 4401 | _ => 0
    | 1 => match r % 9 with | 1 => 4425 | 2 => 5010 | 4 => 3697 | 5 => 3269 | 7 => 5419 | 8 => 5725 | _ => 0
    | 2 => match r % 9 with | 1 => 4049 | 2 => 5742 | 4 => 6513 | 5 => 3150 | 7 => 2545 | 8 => 5326 | _ => 0
    | 3 => match r % 9 with | 1 => 4247 | 2 => 5486 | 4 => 3486 | 5 => 3570 | 7 => 7118 | 8 => 4396 | _ => 0
    | 4 => match r % 9 with | 1 => 4499 | 2 => 5179 | 4 => 7052 | 5 => 3475 | 7 => 2788 | 8 => 5260 | _ => 0
    | 5 => match r % 9 with | 1 => 4034 | 2 => 5678 | 4 => 4382 | 5 => 3232 | 7 => 6000 | 8 => 5467 | _ => 0
    | _ => 0
  | 8 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 4435 | 2 => 5214 | 4 => 6972 | 5 => 3509 | 7 => 2592 | 8 => 4297 | _ => 0
    | 1 => match r % 9 with | 1 => 4553 | 2 => 5164 | 4 => 4223 | 5 => 3367 | 7 => 5423 | 8 => 5644 | _ => 0
    | 2 => match r % 9 with | 1 => 4107 | 2 => 5592 | 4 => 6356 | 5 => 3199 | 7 => 2563 | 8 => 4758 | _ => 0
    | 3 => match r % 9 with | 1 => 4134 | 2 => 5528 | 4 => 3407 | 5 => 3610 | 7 => 7053 | 8 => 4300 | _ => 0
    | 4 => match r % 9 with | 1 => 4434 | 2 => 5040 | 4 => 7290 | 5 => 3278 | 7 => 2862 | 8 => 5593 | _ => 0
    | 5 => match r % 9 with | 1 => 3996 | 2 => 5781 | 4 => 4435 | 5 => 3168 | 7 => 6437 | 8 => 5104 | _ => 0
    | _ => 0
  | _ => 0

/-- Pure-`ℕ` standard Collatz `m = 5` `C = 1` upper Perron certificate (`317/250 = 1.268`, `[501, 1558]`) on `mod 486`. -/
def alStd5UbTab (r : ℕ) : ℕ :=
  match r / 54 with
  | 0 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 889 | 2 => 1126 | 4 => 1427 | 5 => 749 | 7 => 564 | 8 => 913 | _ => 0
    | 1 => match r % 9 with | 1 => 949 | 2 => 1047 | 4 => 855 | 5 => 714 | 7 => 1157 | 8 => 1077 | _ => 0
    | 2 => match r % 9 with | 1 => 851 | 2 => 1202 | 4 => 1327 | 5 => 663 | 7 => 516 | 8 => 1084 | _ => 0
    | 3 => match r % 9 with | 1 => 905 | 2 => 1069 | 4 => 716 | 5 => 701 | 7 => 1365 | 8 => 850 | _ => 0
    | 4 => match r % 9 with | 1 => 889 | 2 => 1078 | 4 => 1523 | 5 => 707 | 7 => 579 | 8 => 1107 | _ => 0
    | 5 => match r % 9 with | 1 => 840 | 2 => 1161 | 4 => 840 | 5 => 654 | 7 => 1374 | 8 => 959 | _ => 0
    | _ => 0
  | 1 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 840 | 2 => 1146 | 4 => 1355 | 5 => 750 | 7 => 554 | 8 => 907 | _ => 0
    | 1 => match r % 9 with | 1 => 888 | 2 => 1047 | 4 => 771 | 5 => 666 | 7 => 1077 | 8 => 1163 | _ => 0
    | 2 => match r % 9 with | 1 => 804 | 2 => 1127 | 4 => 1366 | 5 => 653 | 7 => 501 | 8 => 1019 | _ => 0
    | 3 => match r % 9 with | 1 => 896 | 2 => 1095 | 4 => 711 | 5 => 733 | 7 => 1403 | 8 => 915 | _ => 0
    | 4 => match r % 9 with | 1 => 970 | 2 => 1064 | 4 => 1471 | 5 => 728 | 7 => 571 | 8 => 1065 | _ => 0
    | 5 => match r % 9 with | 1 => 829 | 2 => 1176 | 4 => 931 | 5 => 662 | 7 => 1216 | 8 => 1154 | _ => 0
    | _ => 0
  | 2 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 897 | 2 => 1065 | 4 => 1452 | 5 => 719 | 7 => 518 | 8 => 866 | _ => 0
    | 1 => match r % 9 with | 1 => 950 | 2 => 1052 | 4 => 865 | 5 => 702 | 7 => 1149 | 8 => 1151 | _ => 0
    | 2 => match r % 9 with | 1 => 826 | 2 => 1124 | 4 => 1327 | 5 => 672 | 7 => 523 | 8 => 977 | _ => 0
    | 3 => match r % 9 with | 1 => 844 | 2 => 1168 | 4 => 671 | 5 => 702 | 7 => 1474 | 8 => 910 | _ => 0
    | 4 => match r % 9 with | 1 => 916 | 2 => 1019 | 4 => 1428 | 5 => 664 | 7 => 592 | 8 => 1202 | _ => 0
    | 5 => match r % 9 with | 1 => 827 | 2 => 1187 | 4 => 918 | 5 => 635 | 7 => 1292 | 8 => 1113 | _ => 0
    | _ => 0
  | 3 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 864 | 2 => 1135 | 4 => 1388 | 5 => 766 | 7 => 575 | 8 => 901 | _ => 0
    | 1 => match r % 9 with | 1 => 929 | 2 => 1062 | 4 => 911 | 5 => 709 | 7 => 1159 | 8 => 1079 | _ => 0
    | 2 => match r % 9 with | 1 => 830 | 2 => 1229 | 4 => 1348 | 5 => 653 | 7 => 530 | 8 => 1147 | _ => 0
    | 3 => match r % 9 with | 1 => 922 | 2 => 1052 | 4 => 718 | 5 => 724 | 7 => 1350 | 8 => 885 | _ => 0
    | 4 => match r % 9 with | 1 => 937 | 2 => 1049 | 4 => 1491 | 5 => 683 | 7 => 605 | 8 => 1180 | _ => 0
    | 5 => match r % 9 with | 1 => 839 | 2 => 1153 | 4 => 851 | 5 => 656 | 7 => 1463 | 8 => 985 | _ => 0
    | _ => 0
  | 4 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 830 | 2 => 1137 | 4 => 1350 | 5 => 739 | 7 => 539 | 8 => 892 | _ => 0
    | 1 => match r % 9 with | 1 => 911 | 2 => 1040 | 4 => 777 | 5 => 656 | 7 => 1098 | 8 => 1174 | _ => 0
    | 2 => match r % 9 with | 1 => 821 | 2 => 1203 | 4 => 1333 | 5 => 648 | 7 => 512 | 8 => 1096 | _ => 0
    | 3 => match r % 9 with | 1 => 889 | 2 => 1126 | 4 => 721 | 5 => 749 | 7 => 1459 | 8 => 913 | _ => 0
    | 4 => match r % 9 with | 1 => 948 | 2 => 1047 | 4 => 1425 | 5 => 714 | 7 => 553 | 8 => 1077 | _ => 0
    | 5 => match r % 9 with | 1 => 851 | 2 => 1202 | 4 => 874 | 5 => 663 | 7 => 1238 | 8 => 1084 | _ => 0
    | _ => 0
  | 5 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 904 | 2 => 1069 | 4 => 1481 | 5 => 701 | 7 => 526 | 8 => 850 | _ => 0
    | 1 => match r % 9 with | 1 => 890 | 2 => 1078 | 4 => 804 | 5 => 707 | 7 => 1153 | 8 => 1107 | _ => 0
    | 2 => match r % 9 with | 1 => 840 | 2 => 1161 | 4 => 1291 | 5 => 654 | 7 => 523 | 8 => 959 | _ => 0
    | 3 => match r % 9 with | 1 => 841 | 2 => 1146 | 4 => 683 | 5 => 750 | 7 => 1523 | 8 => 907 | _ => 0
    | 4 => match r % 9 with | 1 => 887 | 2 => 1047 | 4 => 1505 | 5 => 666 | 7 => 554 | 8 => 1163 | _ => 0
    | 5 => match r % 9 with | 1 => 805 | 2 => 1127 | 4 => 948 | 5 => 653 | 7 => 1411 | 8 => 1019 | _ => 0
    | _ => 0
  | 6 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 896 | 2 => 1095 | 4 => 1438 | 5 => 733 | 7 => 560 | 8 => 915 | _ => 0
    | 1 => match r % 9 with | 1 => 971 | 2 => 1064 | 4 => 905 | 5 => 728 | 7 => 1142 | 8 => 1065 | _ => 0
    | 2 => match r % 9 with | 1 => 828 | 2 => 1176 | 4 => 1346 | 5 => 662 | 7 => 518 | 8 => 1154 | _ => 0
    | 3 => match r % 9 with | 1 => 898 | 2 => 1065 | 4 => 704 | 5 => 719 | 7 => 1368 | 8 => 866 | _ => 0
    | 4 => match r % 9 with | 1 => 949 | 2 => 1052 | 4 => 1558 | 5 => 702 | 7 => 591 | 8 => 1151 | _ => 0
    | 5 => match r % 9 with | 1 => 827 | 2 => 1124 | 4 => 850 | 5 => 672 | 7 => 1454 | 8 => 977 | _ => 0
    | _ => 0
  | 7 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 844 | 2 => 1168 | 4 => 1333 | 5 => 702 | 7 => 558 | 8 => 910 | _ => 0
    | 1 => match r % 9 with | 1 => 917 | 2 => 1019 | 4 => 757 | 5 => 664 | 7 => 1122 | 8 => 1202 | _ => 0
    | 2 => match r % 9 with | 1 => 826 | 2 => 1187 | 4 => 1330 | 5 => 635 | 7 => 515 | 8 => 1113 | _ => 0
    | 3 => match r % 9 with | 1 => 865 | 2 => 1135 | 4 => 722 | 5 => 766 | 7 => 1496 | 8 => 901 | _ => 0
    | 4 => match r % 9 with | 1 => 928 | 2 => 1062 | 4 => 1461 | 5 => 709 | 7 => 568 | 8 => 1079 | _ => 0
    | 5 => match r % 9 with | 1 => 831 | 2 => 1229 | 4 => 908 | 5 => 653 | 7 => 1248 | 8 => 1147 | _ => 0
    | _ => 0
  | 8 => match (r % 54) / 9 with
    | 0 => match r % 9 with | 1 => 922 | 2 => 1052 | 4 => 1441 | 5 => 724 | 7 => 524 | 8 => 885 | _ => 0
    | 1 => match r % 9 with | 1 => 937 | 2 => 1049 | 4 => 878 | 5 => 683 | 7 => 1130 | 8 => 1180 | _ => 0
    | 2 => match r % 9 with | 1 => 838 | 2 => 1153 | 4 => 1318 | 5 => 656 | 7 => 515 | 8 => 985 | _ => 0
    | 3 => match r % 9 with | 1 => 831 | 2 => 1137 | 4 => 698 | 5 => 739 | 7 => 1488 | 8 => 892 | _ => 0
    | 4 => match r % 9 with | 1 => 910 | 2 => 1040 | 4 => 1525 | 5 => 656 | 7 => 583 | 8 => 1174 | _ => 0
    | 5 => match r % 9 with | 1 => 821 | 2 => 1203 | 4 => 926 | 5 => 648 | 7 => 1389 | 8 => 1096 | _ => 0
    | _ => 0
  | _ => 0

private lemma alStd5Lb_grid_ok :
    allGrid (checkStd5Lb 1261 1000 2498 7290 alStd5LbTab) 27 18 = true := rfl

private lemma alStd5Ub_grid_ok :
    allGrid (checkStd5Ub 317 250 501 1558 alStd5UbTab) 27 18 = true := rfl

private lemma alStd5Lb_cert (r : ℕ) (hr : r < 486) :
    checkStd5Lb 1261 1000 2498 7290 alStd5LbTab r = true :=
  allGrid_spec alStd5Lb_grid_ok r (by omega)

private lemma alStd5Ub_cert (r : ℕ) (hr : r < 486) :
    checkStd5Ub 317 250 501 1558 alStd5UbTab r = true :=
  allGrid_spec alStd5Ub_grid_ok r (by omega)

/-- Pure-`ℕ` `m = 5` lower induction for standard Collatz `C^{-k}(a)`. -/
theorem stdPredCount_m5_lb_nat (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    1261 ^ k * alStd5LbTab (a % 486) ≤ 1000 ^ k * 7290 * stdPredCount k a := by
  induction k generalizing a with
  | zero =>
    have hr := alStd5Lb_cert (a % 486) (Nat.mod_lt a (by decide))
    have hr3 : (a % 486) % 3 ≠ 0 := by
      have : (a % 486) % 3 = a % 3 := Nat.mod_mod_of_dvd a ⟨162, by decide⟩; omega
    unfold checkStd5Lb at hr
    simp only [beq_iff_eq, hr3, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hr
    rw [pow_zero, pow_zero, one_mul, one_mul, stdPredCount_zero, mul_one]
    exact hr.1.2
  | succ k ih =>
    set r := a % 486
    have hr_lt : r < 486 := Nat.mod_lt a (by decide)
    have hr3 : r % 3 ≠ 0 := by
      have : (a % 486) % 3 = a % 3 := Nat.mod_mod_of_dvd a ⟨162, by decide⟩; omega
    have hr6 : r % 6 = a % 6 := Nat.mod_mod_of_dvd a ⟨81, by decide⟩
    have hr18 : r % 18 = a % 18 := Nat.mod_mod_of_dvd a ⟨27, by decide⟩
    have hr := alStd5Lb_cert r hr_lt
    unfold checkStd5Lb at hr
    simp only [beq_iff_eq, hr3, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hr
    have hev_mod : (2 * a) % 486 = (2 * r) % 486 := by
      rw [Nat.mul_mod, Nat.mul_mod 2 r, Nat.mod_mod]
    have hev_ih : 1261 ^ k * alStd5LbTab ((2 * r) % 486) ≤ 1000 ^ k * 7290 * stdPredCount k (2 * a) := by
      rw [← hev_mod]; exact ih (by omega) (by omega)
    by_cases hlive : r % 6 = 4 ∧ r % 18 ≠ 10
    · set b := ((r - 1) / 3) % 81
      have hstep_cert : 1261 * alStd5LbTab r ≤ 1000 * (alStd5LbTab ((2 * r) % 486) +
          min (alStd5LbTab (stdOddLift 243 b))
            (min (alStd5LbTab (stdOddLift 243 (b + 81))) (alStd5LbTab (stdOddLift 243 (b + 162))))) := by
        have h := hr.2
        have hcond : r % 6 = 4 ∧ (r % 18 != 10) = true := ⟨hlive.1, bne_iff_ne.mpr hlive.2⟩
        simp only [hcond] at h
        exact h
      have ha6 : a % 6 = 4 := by omega
      set c := (a - 1) / 3
      have hc_pos : 1 ≤ c := by dsimp only [c]; omega
      have hc_ndvd : ¬ (3 ∣ c) := by dsimp only [c]; omega
      have hodd_ih : 1261 ^ k * alStd5LbTab (c % 486) ≤ 1000 ^ k * 7290 * stdPredCount k c := ih hc_pos hc_ndvd
      have hmin_le : min (alStd5LbTab (stdOddLift 243 b))
          (min (alStd5LbTab (stdOddLift 243 (b + 81))) (alStd5LbTab (stdOddLift 243 (b + 162)))) ≤
          alStd5LbTab (c % 486) := by
        rcases std5_odd_lift_mem ha6 with h0 | h1 | h2
        · rw [h0]; exact min_le_left _ _
        · rw [h1]; exact le_trans (min_le_right _ _) (min_le_left _ _)
        · rw [h2]; exact le_trans (min_le_right _ _) (min_le_right _ _)
      have hrec : stdPredCount (k + 1) a = stdPredCount k (2 * a) + stdPredCount k c := by
        rw [stdPredCount_succ k ha]; simp only [ha6, ↓reduceIte]; rfl
      rw [hrec]
      calc 1261 ^ (k + 1) * alStd5LbTab r
          = 1261 ^ k * (1261 * alStd5LbTab r) := by rw [pow_succ']; ring
        _ ≤ 1261 ^ k * (1000 * (alStd5LbTab ((2 * r) % 486) + alStd5LbTab (c % 486))) :=
              Nat.mul_le_mul_left _ (le_trans hstep_cert (Nat.mul_le_mul_left _ (Nat.add_le_add_left hmin_le _)))
        _ = 1000 * (1261 ^ k * alStd5LbTab ((2 * r) % 486) + 1261 ^ k * alStd5LbTab (c % 486)) := by ring
        _ ≤ 1000 * (1000 ^ k * 7290 * stdPredCount k (2 * a) + 1000 ^ k * 7290 * stdPredCount k c) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add hev_ih hodd_ih)
        _ = 1000 ^ (k + 1) * 7290 * (stdPredCount k (2 * a) + stdPredCount k c) := by rw [pow_succ']; ring
    · have hstep_cert : 1261 * alStd5LbTab r ≤ 1000 * alStd5LbTab ((2 * r) % 486) := by
        have h := hr.2
        have hcond : ¬ (r % 6 = 4 ∧ (r % 18 != 10) = true) := fun ⟨h1, h2⟩ => hlive ⟨h1, bne_iff_ne.mp h2⟩
        simp only [hcond, ↓reduceIte] at h
        exact h
      have hle_rec : stdPredCount k (2 * a) ≤ stdPredCount (k + 1) a := by
        rw [stdPredCount_succ k ha]; omega
      calc 1261 ^ (k + 1) * alStd5LbTab r
          = 1261 ^ k * (1261 * alStd5LbTab r) := by rw [pow_succ']; ring
        _ ≤ 1261 ^ k * (1000 * alStd5LbTab ((2 * r) % 486)) := Nat.mul_le_mul_left _ hstep_cert
        _ = 1000 * (1261 ^ k * alStd5LbTab ((2 * r) % 486)) := by ring
        _ ≤ 1000 * (1000 ^ k * 7290 * stdPredCount k (2 * a)) := Nat.mul_le_mul_left _ hev_ih
        _ = 1000 ^ (k + 1) * 7290 * stdPredCount k (2 * a) := by rw [pow_succ']; ring
        _ ≤ 1000 ^ (k + 1) * 7290 * stdPredCount (k + 1) a := Nat.mul_le_mul_left _ hle_rec

/-- Pure-`ℕ` `m = 5` `C = 1` upper induction for standard Collatz `C^{-k}(a)`. -/
theorem stdPredCount_m5_ub_nat (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    250 ^ k * stdPredCount k a ≤ 317 ^ k * alStd5UbTab (a % 486) := by
  induction k generalizing a with
  | zero =>
    have hr := alStd5Ub_cert (a % 486) (Nat.mod_lt a (by decide))
    have hr3 : (a % 486) % 3 ≠ 0 := by
      have : (a % 486) % 3 = a % 3 := Nat.mod_mod_of_dvd a ⟨162, by decide⟩; omega
    unfold checkStd5Ub at hr
    simp only [beq_iff_eq, hr3, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hr
    rw [pow_zero, pow_zero, one_mul, one_mul, stdPredCount_zero]
    exact le_trans (by decide : 1 ≤ 501) hr.1.1
  | succ k ih =>
    set r := a % 486
    have hr_lt : r < 486 := Nat.mod_lt a (by decide)
    have hr3 : r % 3 ≠ 0 := by
      have : (a % 486) % 3 = a % 3 := Nat.mod_mod_of_dvd a ⟨162, by decide⟩; omega
    have hr6 : r % 6 = a % 6 := Nat.mod_mod_of_dvd a ⟨81, by decide⟩
    have hr18 : r % 18 = a % 18 := Nat.mod_mod_of_dvd a ⟨27, by decide⟩
    have hr := alStd5Ub_cert r hr_lt
    unfold checkStd5Ub at hr
    simp only [beq_iff_eq, hr3, ↓reduceIte, Bool.and_eq_true] at hr
    have hev_mod : (2 * a) % 486 = (2 * r) % 486 := by
      rw [Nat.mul_mod, Nat.mul_mod 2 r, Nat.mod_mod]
    have hev_ih : 250 ^ k * stdPredCount k (2 * a) ≤ 317 ^ k * alStd5UbTab ((2 * r) % 486) := by
      rw [← hev_mod]; exact ih (by omega) (by omega)
    by_cases hdead : r % 18 = 10
    · have hstep_cert : 250 * alStd5UbTab ((2 * r) % 486) + 250 ≤ 317 * alStd5UbTab r := by
        have h := hr.2
        simp only [hdead, ↓reduceIte, Nat.ble_eq] at h
        exact h
      have hrec : stdPredCount (k + 1) a = stdPredCount k (2 * a) + 1 :=
        stdPredCount_succ_dead k ha (by omega)
      have hpow_le : 250 ^ k ≤ 317 ^ k := Nat.pow_le_pow_left (by decide) k
      rw [hrec]
      calc 250 ^ (k + 1) * (stdPredCount k (2 * a) + 1)
          = 250 * (250 ^ k * stdPredCount k (2 * a)) + 250 * 250 ^ k := by rw [pow_succ']; ring
        _ ≤ 250 * (317 ^ k * alStd5UbTab ((2 * r) % 486)) + 250 * 317 ^ k :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hev_ih) (Nat.mul_le_mul_left _ hpow_le)
        _ = 317 ^ k * (250 * alStd5UbTab ((2 * r) % 486) + 250) := by ring
        _ ≤ 317 ^ k * (317 * alStd5UbTab r) := Nat.mul_le_mul_left _ hstep_cert
        _ = 317 ^ (k + 1) * alStd5UbTab r := by rw [pow_succ']; ring
    · by_cases hlive : r % 6 = 4
      · set b := ((r - 1) / 3) % 81
        have hstep_cert : 250 * (alStd5UbTab ((2 * r) % 486) +
            max (alStd5UbTab (stdOddLift 243 b))
              (max (alStd5UbTab (stdOddLift 243 (b + 81))) (alStd5UbTab (stdOddLift 243 (b + 162))))) ≤
            317 * alStd5UbTab r := by
          have h := hr.2
          simp only [hdead, hlive, ↓reduceIte, Nat.ble_eq] at h
          exact h
        have ha6 : a % 6 = 4 := by omega
        set c := (a - 1) / 3
        have hc_pos : 1 ≤ c := by dsimp only [c]; omega
        have hc_ndvd : ¬ (3 ∣ c) := by dsimp only [c]; omega
        have hodd_ih : 250 ^ k * stdPredCount k c ≤ 317 ^ k * alStd5UbTab (c % 486) := ih hc_pos hc_ndvd
        have hmax_ge : alStd5UbTab (c % 486) ≤ max (alStd5UbTab (stdOddLift 243 b))
            (max (alStd5UbTab (stdOddLift 243 (b + 81))) (alStd5UbTab (stdOddLift 243 (b + 162)))) := by
          rcases std5_odd_lift_mem ha6 with h0 | h1 | h2
          · rw [h0]; exact le_max_left _ _
          · rw [h1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
          · rw [h2]; exact le_trans (le_max_right _ _) (le_max_right _ _)
        have hrec : stdPredCount (k + 1) a = stdPredCount k (2 * a) + stdPredCount k c := by
          rw [stdPredCount_succ k ha]; simp only [ha6, ↓reduceIte]; rfl
        rw [hrec]
        calc 250 ^ (k + 1) * (stdPredCount k (2 * a) + stdPredCount k c)
            = 250 * (250 ^ k * stdPredCount k (2 * a) + 250 ^ k * stdPredCount k c) := by rw [pow_succ']; ring
          _ ≤ 250 * (317 ^ k * alStd5UbTab ((2 * r) % 486) + 317 ^ k * alStd5UbTab (c % 486)) :=
                Nat.mul_le_mul_left _ (Nat.add_le_add hev_ih hodd_ih)
          _ = 317 ^ k * (250 * (alStd5UbTab ((2 * r) % 486) + alStd5UbTab (c % 486))) := by ring
          _ ≤ 317 ^ k * (317 * alStd5UbTab r) :=
                Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hmax_ge _)) hstep_cert)
          _ = 317 ^ (k + 1) * alStd5UbTab r := by rw [pow_succ']; ring
      · have hstep_cert : 250 * alStd5UbTab ((2 * r) % 486) ≤ 317 * alStd5UbTab r := by
          have h := hr.2
          simp only [hdead, hlive, ↓reduceIte, Nat.ble_eq] at h
          exact h
        have ha6_ne : a % 6 ≠ 4 := by omega
        have hrec : stdPredCount (k + 1) a = stdPredCount k (2 * a) := by
          rw [stdPredCount_succ k ha]; simp only [ha6_ne, ↓reduceIte, add_zero]
        rw [hrec]
        calc 250 ^ (k + 1) * stdPredCount k (2 * a)
            = 250 * (250 ^ k * stdPredCount k (2 * a)) := by rw [pow_succ']; ring
          _ ≤ 250 * (317 ^ k * alStd5UbTab ((2 * r) % 486)) := Nat.mul_le_mul_left _ hev_ih
          _ = 317 ^ k * (250 * alStd5UbTab ((2 * r) % 486)) := by ring
          _ ≤ 317 ^ k * (317 * alStd5UbTab r) := Nat.mul_le_mul_left _ hstep_cert
          _ = 317 ^ (k + 1) * alStd5UbTab r := by rw [pow_succ']; ring

/-- **Two-Sided Pure-`ℕ` & `ℝ` Bounds for Standard Collatz `C^{-k}(a)`**
(`[1261/1000, 317/250] = [1.261, 1.268]`, bracketing `(3 + √21) / 6 ≈ 1.26376` to `±0.3%`!). -/
theorem stdPredCount_m5_bounds_nat (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    1261 ^ k * 2498 ≤ 1000 ^ k * 7290 * stdPredCount k a ∧
    250 ^ k * stdPredCount k a ≤ 317 ^ k * 1558 := by
  have hr_lt : a % 486 < 486 := Nat.mod_lt a (by decide)
  have hr3 : (a % 486) % 3 ≠ 0 := by
    have : (a % 486) % 3 = a % 3 := Nat.mod_mod_of_dvd a ⟨162, by decide⟩; omega
  have hv_ok := alStd5Lb_cert (a % 486) hr_lt
  unfold checkStd5Lb at hv_ok
  simp only [beq_iff_eq, hr3, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hv_ok
  have hw_ok := alStd5Ub_cert (a % 486) hr_lt
  unfold checkStd5Ub at hw_ok
  simp only [beq_iff_eq, hr3, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hw_ok
  exact ⟨le_trans (Nat.mul_le_mul_left _ hv_ok.1.1) (stdPredCount_m5_lb_nat k ha h3),
    le_trans (stdPredCount_m5_ub_nat k ha h3) (Nat.mul_le_mul_left _ hw_ok.1.2)⟩

theorem stdPredCount_m5_bounds (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    (1249 / 3645 : ℝ) * (1261 / 1000 : ℝ) ^ k ≤ (stdPredCount k a : ℝ) ∧
    (stdPredCount k a : ℝ) ≤ 1558 * (317 / 250 : ℝ) ^ k := by
  obtain ⟨hlb, hub⟩ := stdPredCount_m5_bounds_nat k ha h3
  have h1 := real_lb_of_pure_nat (by decide : 0 < 1000) (by decide : 0 < 7290) hlb
  have h2 := real_ub_of_pure_nat (by decide : 0 < 250) hub
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- Exact algebraic bracket around the linearized standard-Collatz average `(3 + √21) / 6`:
`1261 / 1000 < (3 + √21) / 6 < 317 / 250`. -/
theorem stdPredCount_m5_linearized_avg_bracket :
    (1261 / 1000 : ℝ) < (3 + Real.sqrt 21) / 6 ∧ (3 + Real.sqrt 21) / 6 < (317 / 250 : ℝ) := by
  have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith

/-!
### 3B. Expansive `5x + 1` `T_5^{-k}(a)` (`m = 4`, `500` coprime states mod `625`: `[47/40, 31/25]`)
-/

/-- Pure-kernel Boolean verifier for compressed `5x + 1` lower certificate on `mod 625`. -/
def checkFive4Lb (P Q vmin vmax : ℕ) (v : ℕ → ℕ) (r : ℕ) : Bool :=
  if r % 5 == 0 then true
  else
    let ev := v ((2 * r) % 625)
    let rhs :=
      if r % 5 == 3 && r % 25 != 13 then
        let b := ((2 * r - 1) / 5) % 125
        ev + min (v b) (min (v (b + 125)) (min (v (b + 250)) (min (v (b + 375)) (v (b + 500)))))
      else ev
    Nat.ble vmin (v r) && Nat.ble (v r) vmax && Nat.ble (P * v r) (Q * rhs)

/-- Pure-kernel Boolean verifier for compressed `5x + 1` `C = 1` upper certificate on `mod 625`. -/
def checkFive4Ub (P Q wmin wmax : ℕ) (w : ℕ → ℕ) (r : ℕ) : Bool :=
  if r % 5 == 0 then true
  else
    let ev := w ((2 * r) % 625)
    let ok :=
      if r % 25 == 13 then
        Nat.ble (Q * ev + Q) (P * w r)
      else if r % 5 == 3 then
        let b := ((2 * r - 1) / 5) % 125
        let mx := max (w b) (max (w (b + 125)) (max (w (b + 250)) (max (w (b + 375)) (w (b + 500)))))
        Nat.ble (Q * (ev + mx)) (P * w r)
      else
        Nat.ble (Q * ev) (P * w r)
    Nat.ble wmin (w r) && Nat.ble (w r) wmax && ok

private lemma five4_odd_lift_mem {a : ℕ} (h5 : a % 5 = 3) :
    let r := a % 625
    let b := ((2 * r - 1) / 5) % 125
    let c := (2 * a - 1) / 5
    c % 625 = b ∨ c % 625 = b + 125 ∨ c % 625 = b + 250 ∨ c % 625 = b + 375 ∨ c % 625 = b + 500 := by
  dsimp only
  set r := a % 625
  have hr5 : r % 5 = 3 := by
    have : (a % 625) % 5 = a % 5 := Nat.mod_mod_of_dvd a ⟨125, by decide⟩; omega
  have ha_dec : a = 625 * (a / 625) + r := (Nat.div_add_mod a 625).symm
  have hc_eq : (2 * a - 1) / 5 = 250 * (a / 625) + (2 * r - 1) / 5 := by
    have hnum : 2 * a - 1 = 5 * (250 * (a / 625)) + (2 * r - 1) := by omega
    rw [hnum, Nat.mul_add_div (by decide : 0 < 5)]
  have hc_mod : ((2 * a - 1) / 5) % 125 = ((2 * r - 1) / 5) % 125 := by
    rw [hc_eq, show 250 * (a / 625) = 125 * (2 * (a / 625)) by ring, Nat.mul_add_mod]
  set x := ((2 * a - 1) / 5) % 625
  have hx_lt : x < 625 := Nat.mod_lt _ (by decide)
  have hx_mod : x % 125 = ((2 * r - 1) / 5) % 125 := by
    have : (((2 * a - 1) / 5) % 625) % 125 = ((2 * a - 1) / 5) % 125 :=
      Nat.mod_mod_of_dvd _ ⟨5, by decide⟩
    omega
  have hx_div : x / 125 < 5 := by omega
  have hx_dec : x = 125 * (x / 125) + x % 125 := (Nat.div_add_mod x 125).symm
  have hcases : x / 125 = 0 ∨ x / 125 = 1 ∨ x / 125 = 2 ∨ x / 125 = 3 ∨ x / 125 = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · left; rw [hx_dec, h0, hx_mod]; simp
  · right; left; rw [hx_dec, h1, hx_mod]; ring
  · right; right; left; rw [hx_dec, h2, hx_mod]; ring
  · right; right; right; left; rw [hx_dec, h3, hx_mod]; ring
  · right; right; right; right; rw [hx_dec, h4, hx_mod]; ring

/-- Pure-`ℕ` compressed `5x + 1` `m = 4` lower Perron certificate (`47/40 = 1.175`, `[399, 2692]`) on `mod 625`. -/
def alFive4LbTab (r : ℕ) : ℕ :=
  match r / 125 with
  | 0 => match (r % 125) / 25 with
    | 0 => match r % 25 with | 1 => 1228 | 2 => 1444 | 3 => 1798 | 4 => 1697 | 6 => 885 | 7 => 1017 | 8 => 1994 | 9 => 1176 | 11 => 524 | 12 => 1040 | 13 => 1410 | 14 => 1196 | 16 => 893 | 17 => 1036 | 18 => 1382 | 19 => 790 | 21 => 926 | 22 => 616 | 23 => 1577 | 24 => 1223 | _ => 0
    | 1 => match r % 25 with | 1 => 1658 | 2 => 1332 | 3 => 1406 | 4 => 1809 | 6 => 1211 | 7 => 1050 | 8 => 1823 | 9 => 1218 | 11 => 675 | 12 => 1052 | 13 => 929 | 14 => 1657 | 16 => 1048 | 17 => 1089 | 18 => 1302 | 19 => 724 | 21 => 681 | 22 => 906 | 23 => 1438 | 24 => 1794 | _ => 0
    | 2 => match r % 25 with | 1 => 1025 | 2 => 1949 | 3 => 1708 | 4 => 1566 | 6 => 1254 | 7 => 1171 | 8 => 2126 | 9 => 1175 | 11 => 771 | 12 => 1424 | 13 => 1052 | 14 => 1234 | 16 => 1056 | 17 => 1029 | 18 => 1432 | 19 => 1154 | 21 => 751 | 22 => 794 | 23 => 2104 | 24 => 1237 | _ => 0
    | 3 => match r % 25 with | 1 => 1092 | 2 => 1731 | 3 => 1948 | 4 => 1382 | 6 => 971 | 7 => 1232 | 8 => 2075 | 9 => 1280 | 11 => 647 | 12 => 1149 | 13 => 851 | 14 => 1251 | 16 => 1067 | 17 => 801 | 18 => 1478 | 19 => 1065 | 21 => 900 | 22 => 933 | 23 => 2108 | 24 => 1342 | _ => 0
    | 4 => match r % 25 with | 1 => 1344 | 2 => 1205 | 3 => 1733 | 4 => 2291 | 6 => 1225 | 7 => 1159 | 8 => 1841 | 9 => 1341 | 11 => 834 | 12 => 1474 | 13 => 1112 | 14 => 1377 | 16 => 1045 | 17 => 1145 | 18 => 1382 | 19 => 948 | 21 => 889 | 22 => 906 | 23 => 1923 | 24 => 1674 | _ => 0
    | _ => 0
  | 1 => match (r % 125) / 25 with
    | 0 => match r % 25 with | 1 => 1237 | 2 => 1730 | 3 => 1451 | 4 => 1833 | 6 => 789 | 7 => 1242 | 8 => 2200 | 9 => 1210 | 11 => 399 | 12 => 1071 | 13 => 1356 | 14 => 1422 | 16 => 1049 | 17 => 883 | 18 => 1462 | 19 => 933 | 21 => 783 | 22 => 690 | 23 => 1454 | 24 => 1255 | _ => 0
    | 1 => match r % 25 with | 1 => 1516 | 2 => 1284 | 3 => 1712 | 4 => 2034 | 6 => 1252 | 7 => 1302 | 8 => 1625 | 9 => 1424 | 11 => 571 | 12 => 1142 | 13 => 964 | 14 => 1448 | 16 => 1200 | 17 => 942 | 18 => 1505 | 19 => 742 | 21 => 851 | 22 => 761 | 23 => 1531 | 24 => 1351 | _ => 0
    | 2 => match r % 25 with | 1 => 1000 | 2 => 1502 | 3 => 1470 | 4 => 1771 | 6 => 971 | 7 => 1254 | 8 => 2182 | 9 => 942 | 11 => 685 | 12 => 1392 | 13 => 1252 | 14 => 1497 | 16 => 1029 | 17 => 1058 | 18 => 1723 | 19 => 1097 | 21 => 1030 | 22 => 697 | 23 => 1578 | 24 => 1367 | _ => 0
    | 3 => match r % 25 with | 1 => 1282 | 2 => 1580 | 3 => 1769 | 4 => 1417 | 6 => 989 | 7 => 1280 | 8 => 2692 | 9 => 1180 | 11 => 709 | 12 => 1440 | 13 => 933 | 14 => 1362 | 16 => 891 | 17 => 998 | 18 => 1576 | 19 => 981 | 21 => 956 | 22 => 980 | 23 => 1989 | 24 => 1733 | _ => 0
    | 4 => match r % 25 with | 1 => 1307 | 2 => 1289 | 3 => 1619 | 4 => 2200 | 6 => 1201 | 7 => 1229 | 8 => 2094 | 9 => 1346 | 11 => 868 | 12 => 1615 | 13 => 1114 | 14 => 1232 | 16 => 1051 | 17 => 1045 | 18 => 1379 | 19 => 1065 | 21 => 909 | 22 => 827 | 23 => 1968 | 24 => 1600 | _ => 0
    | _ => 0
  | 2 => match (r % 125) / 25 with
    | 0 => match r % 25 with | 1 => 1355 | 2 => 1454 | 3 => 1813 | 4 => 2034 | 6 => 942 | 7 => 949 | 8 => 2154 | 9 => 1321 | 11 => 574 | 12 => 928 | 13 => 1354 | 14 => 1460 | 16 => 1116 | 17 => 1278 | 18 => 1422 | 19 => 840 | 21 => 885 | 22 => 469 | 23 => 1679 | 24 => 1259 | _ => 0
    | 1 => match r % 25 with | 1 => 1594 | 2 => 1365 | 3 => 1672 | 4 => 1805 | 6 => 1038 | 7 => 1234 | 8 => 1782 | 9 => 1038 | 11 => 670 | 12 => 1190 | 13 => 1097 | 14 => 1546 | 16 => 1052 | 17 => 921 | 18 => 1436 | 19 => 811 | 21 => 767 | 22 => 817 | 23 => 1475 | 24 => 1660 | _ => 0
    | 2 => match r % 25 with | 1 => 763 | 2 => 1782 | 3 => 1699 | 4 => 1509 | 6 => 1372 | 7 => 1194 | 8 => 2391 | 9 => 1029 | 11 => 640 | 12 => 1472 | 13 => 1045 | 14 => 1530 | 16 => 865 | 17 => 1000 | 18 => 1674 | 19 => 1200 | 21 => 881 | 22 => 672 | 23 => 2232 | 24 => 1342 | _ => 0
    | 3 => match r % 25 with | 1 => 1133 | 2 => 1539 | 3 => 1702 | 4 => 1551 | 6 => 895 | 7 => 1410 | 8 => 2588 | 9 => 1108 | 11 => 771 | 12 => 1526 | 13 => 872 | 14 => 1453 | 16 => 996 | 17 => 1000 | 18 => 1445 | 19 => 895 | 21 => 875 | 22 => 981 | 23 => 1588 | 24 => 1790 | _ => 0
    | 4 => match r % 25 with | 1 => 1472 | 2 => 1176 | 3 => 1586 | 4 => 1765 | 6 => 977 | 7 => 1064 | 8 => 2081 | 9 => 1257 | 11 => 794 | 12 => 1142 | 13 => 1143 | 14 => 1474 | 16 => 986 | 17 => 1141 | 18 => 1108 | 19 => 946 | 21 => 974 | 22 => 806 | 23 => 1685 | 24 => 1636 | _ => 0
    | _ => 0
  | 3 => match (r % 125) / 25 with
    | 0 => match r % 25 with | 1 => 1472 | 2 => 1560 | 3 => 1759 | 4 => 1872 | 6 => 911 | 7 => 1210 | 8 => 2009 | 9 => 1244 | 11 => 587 | 12 => 1068 | 13 => 1289 | 14 => 1456 | 16 => 1107 | 17 => 1211 | 18 => 1379 | 19 => 820 | 21 => 801 | 22 => 631 | 23 => 1607 | 24 => 1302 | _ => 0
    | 1 => match r % 25 with | 1 => 1278 | 2 => 1507 | 3 => 1312 | 4 => 1857 | 6 => 1184 | 7 => 1273 | 8 => 1666 | 9 => 1466 | 11 => 593 | 12 => 1163 | 13 => 1090 | 14 => 1505 | 16 => 1089 | 17 => 1004 | 18 => 1387 | 19 => 794 | 21 => 849 | 22 => 834 | 23 => 1283 | 24 => 1692 | _ => 0
    | 2 => match r % 25 with | 1 => 1097 | 2 => 1872 | 3 => 1601 | 4 => 1782 | 6 => 1374 | 7 => 1048 | 8 => 1986 | 9 => 1173 | 11 => 703 | 12 => 1361 | 13 => 1153 | 14 => 1542 | 16 => 807 | 17 => 1124 | 18 => 1766 | 19 => 1152 | 21 => 1087 | 22 => 714 | 23 => 2037 | 24 => 1428 | _ => 0
    | 3 => match r % 25 with | 1 => 1161 | 2 => 1536 | 3 => 1709 | 4 => 1516 | 6 => 1012 | 7 => 1315 | 8 => 2585 | 9 => 1222 | 11 => 695 | 12 => 1412 | 13 => 649 | 14 => 1445 | 16 => 1016 | 17 => 875 | 18 => 1582 | 19 => 889 | 21 => 851 | 22 => 1021 | 23 => 1800 | 24 => 1899 | _ => 0
    | 4 => match r % 25 with | 1 => 1309 | 2 => 1320 | 3 => 1448 | 4 => 2202 | 6 => 1298 | 7 => 1236 | 8 => 1885 | 9 => 1229 | 11 => 834 | 12 => 1523 | 13 => 1252 | 14 => 1349 | 16 => 905 | 17 => 1069 | 18 => 1247 | 19 => 972 | 21 => 971 | 22 => 805 | 23 => 1881 | 24 => 1434 | _ => 0
    | _ => 0
  | 4 => match (r % 125) / 25 with
    | 0 => match r % 25 with | 1 => 1327 | 2 => 1593 | 3 => 1704 | 4 => 1709 | 6 => 908 | 7 => 1239 | 8 => 2390 | 9 => 1173 | 11 => 537 | 12 => 1108 | 13 => 1087 | 14 => 1116 | 16 => 1083 | 17 => 1247 | 18 => 1553 | 19 => 927 | 21 => 854 | 22 => 675 | 23 => 1644 | 24 => 1091 | _ => 0
    | 1 => match r % 25 with | 1 => 1592 | 2 => 1516 | 3 => 1716 | 4 => 1690 | 6 => 1158 | 7 => 1312 | 8 => 1239 | 9 => 1502 | 11 => 607 | 12 => 1215 | 13 => 988 | 14 => 1454 | 16 => 1119 | 17 => 1040 | 18 => 1273 | 19 => 552 | 21 => 744 | 22 => 756 | 23 => 1480 | 24 => 1531 | _ => 0
    | 2 => match r % 25 with | 1 => 1122 | 2 => 1874 | 3 => 1827 | 4 => 1604 | 6 => 1296 | 7 => 1148 | 8 => 2121 | 9 => 1061 | 11 => 684 | 12 => 1220 | 13 => 1129 | 14 => 1450 | 16 => 1054 | 17 => 998 | 18 => 1220 | 19 => 925 | 21 => 1061 | 22 => 788 | 23 => 2228 | 24 => 1399 | _ => 0
    | 3 => match r % 25 with | 1 => 1289 | 2 => 1438 | 3 => 1817 | 4 => 1054 | 6 => 1034 | 7 => 1237 | 8 => 2462 | 9 => 1083 | 11 => 643 | 12 => 1302 | 13 => 954 | 14 => 1554 | 16 => 977 | 17 => 902 | 18 => 1554 | 19 => 960 | 21 => 849 | 22 => 787 | 23 => 1951 | 24 => 1896 | _ => 0
    | 4 => match r % 25 with | 1 => 1223 | 2 => 897 | 3 => 1650 | 4 => 2094 | 6 => 1108 | 7 => 1322 | 8 => 1774 | 9 => 1322 | 11 => 669 | 12 => 1613 | 13 => 1040 | 14 => 1404 | 16 => 1125 | 17 => 1125 | 18 => 1210 | 19 => 885 | 21 => 957 | 22 => 753 | 23 => 2034 | 24 => 1731 | _ => 0
    | _ => 0
  | _ => 0

/-- Pure-`ℕ` compressed `5x + 1` `m = 4` `C = 1` upper Perron certificate (`31/25 = 1.240`, `[101, 1441]`) on `mod 625`. -/
def alFive4UbTab (r : ℕ) : ℕ :=
  match r / 125 with
  | 0 => match (r % 125) / 25 with
    | 0 => match r % 25 with | 1 => 466 | 2 => 577 | 3 => 600 | 4 => 715 | 6 => 250 | 7 => 322 | 8 => 886 | 9 => 420 | 11 => 121 | 12 => 310 | 13 => 613 | 14 => 399 | 16 => 298 | 17 => 378 | 18 => 520 | 19 => 226 | 21 => 250 | 22 => 149 | 23 => 540 | 24 => 384 | _ => 0
    | 1 => match r % 25 with | 1 => 758 | 2 => 463 | 3 => 494 | 4 => 728 | 6 => 531 | 7 => 369 | 8 => 714 | 9 => 468 | 11 => 193 | 12 => 330 | 13 => 280 | 14 => 684 | 16 => 364 | 17 => 309 | 18 => 613 | 19 => 184 | 21 => 205 | 22 => 261 | 23 => 475 | 24 => 649 | _ => 0
    | 2 => match r % 25 with | 1 => 318 | 2 => 939 | 3 => 600 | 4 => 574 | 6 => 451 | 7 => 362 | 8 => 902 | 9 => 380 | 11 => 239 | 12 => 658 | 13 => 348 | 14 => 457 | 16 => 272 | 17 => 337 | 18 => 580 | 19 => 361 | 21 => 256 | 22 => 239 | 23 => 933 | 24 => 409 | _ => 0
    | 3 => match r % 25 with | 1 => 346 | 2 => 693 | 3 => 847 | 4 => 430 | 6 => 284 | 7 => 451 | 8 => 936 | 9 => 382 | 11 => 184 | 12 => 429 | 13 => 227 | 14 => 528 | 16 => 363 | 17 => 253 | 18 => 571 | 19 => 323 | 21 => 263 | 22 => 292 | 23 => 804 | 24 => 585 | _ => 0
    | 4 => match r % 25 with | 1 => 605 | 2 => 394 | 3 => 689 | 4 => 1163 | 6 => 421 | 7 => 353 | 8 => 711 | 9 => 509 | 11 => 280 | 12 => 559 | 13 => 394 | 14 => 448 | 16 => 343 | 17 => 435 | 18 => 471 | 19 => 310 | 21 => 273 | 22 => 296 | 23 => 766 | 24 => 815 | _ => 0
    | _ => 0
  | 1 => match (r % 125) / 25 with
    | 0 => match r % 25 with | 1 => 430 | 2 => 612 | 3 => 566 | 4 => 723 | 6 => 234 | 7 => 337 | 8 => 834 | 9 => 417 | 11 => 101 | 12 => 314 | 13 => 447 | 14 => 530 | 16 => 320 | 17 => 317 | 18 => 500 | 19 => 296 | 21 => 228 | 22 => 199 | 23 => 506 | 24 => 442 | _ => 0
    | 1 => match r % 25 with | 1 => 554 | 2 => 428 | 3 => 692 | 4 => 859 | 6 => 518 | 7 => 391 | 8 => 533 | 9 => 478 | 11 => 148 | 12 => 352 | 13 => 303 | 14 => 559 | 16 => 446 | 17 => 400 | 18 => 473 | 19 => 209 | 21 => 248 | 22 => 227 | 23 => 619 | 24 => 531 | _ => 0
    | 2 => match r % 25 with | 1 => 280 | 2 => 609 | 3 => 654 | 4 => 611 | 6 => 381 | 7 => 449 | 8 => 1150 | 9 => 313 | 11 => 202 | 12 => 499 | 13 => 400 | 14 => 646 | 16 => 346 | 17 => 326 | 18 => 734 | 19 => 362 | 21 => 312 | 22 => 198 | 23 => 725 | 24 => 625 | _ => 0
    | 3 => match r % 25 with | 1 => 398 | 2 => 749 | 3 => 655 | 4 => 488 | 6 => 408 | 7 => 427 | 8 => 1441 | 9 => 384 | 11 => 188 | 12 => 522 | 13 => 293 | 14 => 437 | 16 => 268 | 17 => 334 | 18 => 631 | 19 => 287 | 21 => 303 | 22 => 346 | 23 => 801 | 24 => 692 | _ => 0
    | 4 => match r % 25 with | 1 => 487 | 2 => 448 | 3 => 555 | 4 => 1006 | 6 => 400 | 7 => 425 | 8 => 860 | 9 => 539 | 11 => 323 | 12 => 530 | 13 => 384 | 14 => 411 | 16 => 316 | 17 => 338 | 18 => 513 | 19 => 366 | 21 => 300 | 22 => 319 | 23 => 1010 | 24 => 636 | _ => 0
    | _ => 0
  | 2 => match (r % 125) / 25 with
    | 0 => match r % 25 with | 1 => 439 | 2 => 532 | 3 => 721 | 4 => 758 | 6 => 326 | 7 => 313 | 8 => 896 | 9 => 464 | 11 => 155 | 12 => 289 | 13 => 530 | 14 => 417 | 16 => 380 | 17 => 575 | 18 => 516 | 19 => 326 | 21 => 296 | 22 => 125 | 23 => 681 | 24 => 389 | _ => 0
    | 1 => match r % 25 with | 1 => 553 | 2 => 618 | 3 => 657 | 4 => 747 | 6 => 329 | 7 => 396 | 8 => 688 | 9 => 392 | 11 => 170 | 12 => 402 | 13 => 366 | 14 => 546 | 16 => 394 | 17 => 282 | 18 => 564 | 19 => 246 | 21 => 213 | 22 => 249 | 23 => 548 | 24 => 614 | _ => 0
    | 2 => match r % 25 with | 1 => 237 | 2 => 686 | 3 => 652 | 4 => 530 | 6 => 600 | 7 => 370 | 8 => 1064 | 9 => 344 | 11 => 169 | 12 => 641 | 13 => 377 | 14 => 484 | 16 => 260 | 17 => 339 | 18 => 592 | 19 => 495 | 21 => 305 | 22 => 183 | 23 => 813 | 24 => 436 | _ => 0
    | 3 => match r % 25 with | 1 => 374 | 2 => 588 | 3 => 692 | 4 => 576 | 6 => 267 | 7 => 552 | 8 => 1051 | 9 => 495 | 11 => 211 | 12 => 524 | 13 => 258 | 14 => 484 | 16 => 292 | 17 => 307 | 18 => 519 | 19 => 281 | 21 => 272 | 22 => 292 | 23 => 658 | 24 => 753 | _ => 0
    | 4 => match r % 25 with | 1 => 560 | 2 => 347 | 3 => 569 | 4 => 755 | 6 => 346 | 7 => 426 | 8 => 757 | 9 => 461 | 11 => 236 | 12 => 472 | 13 => 489 | 14 => 556 | 16 => 285 | 17 => 411 | 18 => 387 | 19 => 318 | 21 => 351 | 22 => 250 | 23 => 624 | 24 => 618 | _ => 0
    | _ => 0
  | 3 => match (r % 125) / 25 with
    | 0 => match r % 25 with | 1 => 494 | 2 => 584 | 3 => 800 | 4 => 673 | 6 => 254 | 7 => 428 | 8 => 817 | 9 => 404 | 11 => 161 | 12 => 357 | 13 => 448 | 14 => 559 | 16 => 316 | 17 => 386 | 18 => 540 | 19 => 245 | 21 => 323 | 22 => 169 | 23 => 775 | 24 => 500 | _ => 0
    | 1 => match r % 25 with | 1 => 492 | 2 => 493 | 3 => 480 | 4 => 928 | 6 => 403 | 7 => 521 | 8 => 605 | 9 => 592 | 11 => 160 | 12 => 505 | 13 => 322 | 14 => 529 | 16 => 345 | 17 => 310 | 18 => 475 | 19 => 237 | 21 => 270 | 22 => 232 | 23 => 443 | 24 => 646 | _ => 0
    | 2 => match r % 25 with | 1 => 362 | 2 => 812 | 3 => 541 | 4 => 694 | 6 => 428 | 7 => 332 | 8 => 755 | 9 => 414 | 11 => 258 | 12 => 514 | 13 => 355 | 14 => 582 | 16 => 253 | 17 => 375 | 18 => 883 | 19 => 428 | 21 => 464 | 22 => 263 | 23 => 857 | 24 => 550 | _ => 0
    | 3 => match r % 25 with | 1 => 499 | 2 => 603 | 3 => 750 | 4 => 555 | 6 => 325 | 7 => 441 | 8 => 1246 | 9 => 455 | 11 => 201 | 12 => 496 | 13 => 192 | 14 => 526 | 16 => 299 | 17 => 278 | 18 => 667 | 19 => 305 | 21 => 274 | 22 => 400 | 23 => 767 | 24 => 656 | _ => 0
    | 4 => match r % 25 with | 1 => 475 | 2 => 465 | 3 => 509 | 4 => 849 | 6 => 423 | 7 => 391 | 8 => 948 | 9 => 419 | 11 => 236 | 12 => 608 | 13 => 453 | 14 => 459 | 16 => 344 | 17 => 372 | 18 => 403 | 19 => 395 | 21 => 332 | 22 => 257 | 23 => 788 | 24 => 504 | _ => 0
    | _ => 0
  | 4 => match (r % 125) / 25 with
    | 0 => match r % 25 with | 1 => 471 | 2 => 543 | 3 => 608 | 4 => 659 | 6 => 288 | 7 => 451 | 8 => 939 | 9 => 436 | 11 => 137 | 12 => 404 | 13 => 398 | 14 => 388 | 16 => 421 | 17 => 478 | 18 => 575 | 19 => 260 | 21 => 250 | 22 => 192 | 23 => 617 | 24 => 358 | _ => 0
    | 1 => match r % 25 with | 1 => 655 | 2 => 560 | 3 => 516 | 4 => 609 | 6 => 415 | 7 => 470 | 8 => 450 | 9 => 713 | 11 => 213 | 12 => 444 | 13 => 404 | 14 => 605 | 16 => 356 | 17 => 367 | 18 => 432 | 19 => 155 | 21 => 225 | 22 => 246 | 23 => 482 | 24 => 619 | _ => 0
    | 2 => match r % 25 with | 1 => 375 | 2 => 685 | 3 => 586 | 4 => 765 | 6 => 491 | 7 => 371 | 8 => 926 | 9 => 325 | 11 => 208 | 12 => 407 | 13 => 381 | 14 => 491 | 16 => 364 | 17 => 352 | 18 => 486 | 19 => 321 | 21 => 386 | 22 => 210 | 23 => 1140 | 24 => 498 | _ => 0
    | 3 => match r % 25 with | 1 => 452 | 2 => 492 | 3 => 676 | 4 => 363 | 6 => 359 | 7 => 488 | 8 => 1052 | 9 => 349 | 11 => 199 | 12 => 500 | 13 => 304 | 14 => 473 | 16 => 300 | 17 => 263 | 18 => 767 | 19 => 308 | 21 => 284 | 22 => 259 | 23 => 760 | 24 => 920 | _ => 0
    | 4 => match r % 25 with | 1 => 397 | 2 => 293 | 3 => 567 | 4 => 849 | 6 => 404 | 7 => 382 | 8 => 656 | 9 => 619 | 11 => 209 | 12 => 743 | 13 => 321 | 14 => 458 | 16 => 309 | 17 => 500 | 18 => 426 | 19 => 259 | 21 => 404 | 22 => 209 | 23 => 984 | 24 => 794 | _ => 0
    | _ => 0
  | _ => 0

private lemma alFive4Lb_grid_ok :
    allGrid (checkFive4Lb 47 40 399 2692 alFive4LbTab) 25 25 = true := rfl

private lemma alFive4Ub_grid_ok :
    allGrid (checkFive4Ub 31 25 101 1441 alFive4UbTab) 25 25 = true := rfl

private lemma alFive4Lb_cert (r : ℕ) (hr : r < 625) :
    checkFive4Lb 47 40 399 2692 alFive4LbTab r = true :=
  allGrid_spec alFive4Lb_grid_ok r (by omega)

private lemma alFive4Ub_cert (r : ℕ) (hr : r < 625) :
    checkFive4Ub 31 25 101 1441 alFive4UbTab r = true :=
  allGrid_spec alFive4Ub_grid_ok r (by omega)

/-- Pure-`ℕ` `m = 4` lower induction for compressed `5x + 1` `T_5^{-k}(a)`. -/
theorem comp5PredCount_m4_lb_nat (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h5 : ¬ (5 ∣ a)) :
    47 ^ k * alFive4LbTab (a % 625) ≤ 40 ^ k * 2692 * comp5PredCount k a := by
  induction k generalizing a with
  | zero =>
    have hr := alFive4Lb_cert (a % 625) (Nat.mod_lt a (by decide))
    have hr5 : (a % 625) % 5 ≠ 0 := by
      have : (a % 625) % 5 = a % 5 := Nat.mod_mod_of_dvd a ⟨125, by decide⟩; omega
    unfold checkFive4Lb at hr
    simp only [beq_iff_eq, hr5, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hr
    rw [pow_zero, pow_zero, one_mul, one_mul, comp5PredCount_zero, mul_one]
    exact hr.1.2
  | succ k ih =>
    set r := a % 625
    have hr_lt : r < 625 := Nat.mod_lt a (by decide)
    have hr5 : r % 5 ≠ 0 := by
      have : (a % 625) % 5 = a % 5 := Nat.mod_mod_of_dvd a ⟨125, by decide⟩; omega
    have hr5_eq : r % 5 = a % 5 := Nat.mod_mod_of_dvd a ⟨125, by decide⟩
    have hr25_eq : r % 25 = a % 25 := Nat.mod_mod_of_dvd a ⟨25, by decide⟩
    have hr := alFive4Lb_cert r hr_lt
    unfold checkFive4Lb at hr
    simp only [beq_iff_eq, hr5, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hr
    have hev_mod : (2 * a) % 625 = (2 * r) % 625 := by
      rw [Nat.mul_mod, Nat.mul_mod 2 r, Nat.mod_mod]
    have hev_ih : 47 ^ k * alFive4LbTab ((2 * r) % 625) ≤ 40 ^ k * 2692 * comp5PredCount k (2 * a) := by
      rw [← hev_mod]; exact ih (by omega) (by omega)
    by_cases hlive : r % 5 = 3 ∧ r % 25 ≠ 13
    · set b := ((2 * r - 1) / 5) % 125
      have hstep_cert : 47 * alFive4LbTab r ≤ 40 * (alFive4LbTab ((2 * r) % 625) +
          min (alFive4LbTab b) (min (alFive4LbTab (b + 125))
            (min (alFive4LbTab (b + 250)) (min (alFive4LbTab (b + 375)) (alFive4LbTab (b + 500)))))) := by
        have h := hr.2
        have hcond : r % 5 = 3 ∧ (r % 25 != 13) = true := ⟨hlive.1, bne_iff_ne.mpr hlive.2⟩
        simp only [hcond] at h
        exact h
      have ha5 : a % 5 = 3 := by omega
      set c := (2 * a - 1) / 5
      have hc_pos : 1 ≤ c := by dsimp only [c]; omega
      have hc_ndvd : ¬ (5 ∣ c) := by dsimp only [c]; omega
      have hodd_ih : 47 ^ k * alFive4LbTab (c % 625) ≤ 40 ^ k * 2692 * comp5PredCount k c := ih hc_pos hc_ndvd
      have hmin_le : min (alFive4LbTab b) (min (alFive4LbTab (b + 125))
          (min (alFive4LbTab (b + 250)) (min (alFive4LbTab (b + 375)) (alFive4LbTab (b + 500))))) ≤
          alFive4LbTab (c % 625) := by
        rcases five4_odd_lift_mem ha5 with h0 | h1 | h2 | h3 | h4
        · rw [h0]; exact min_le_left _ _
        · rw [h1]; exact le_trans (min_le_right _ _) (min_le_left _ _)
        · rw [h2]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        · rw [h3]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        · rw [h4]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hrec : comp5PredCount (k + 1) a = comp5PredCount k (2 * a) + comp5PredCount k c := by
        rw [comp5PredCount_succ k ha]; simp only [ha5, ↓reduceIte]; rfl
      rw [hrec]
      calc 47 ^ (k + 1) * alFive4LbTab r
          = 47 ^ k * (47 * alFive4LbTab r) := by rw [pow_succ']; ring
        _ ≤ 47 ^ k * (40 * (alFive4LbTab ((2 * r) % 625) + alFive4LbTab (c % 625))) :=
              Nat.mul_le_mul_left _ (le_trans hstep_cert (Nat.mul_le_mul_left _ (Nat.add_le_add_left hmin_le _)))
        _ = 40 * (47 ^ k * alFive4LbTab ((2 * r) % 625) + 47 ^ k * alFive4LbTab (c % 625)) := by ring
        _ ≤ 40 * (40 ^ k * 2692 * comp5PredCount k (2 * a) + 40 ^ k * 2692 * comp5PredCount k c) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add hev_ih hodd_ih)
        _ = 40 ^ (k + 1) * 2692 * (comp5PredCount k (2 * a) + comp5PredCount k c) := by rw [pow_succ']; ring
    · have hstep_cert : 47 * alFive4LbTab r ≤ 40 * alFive4LbTab ((2 * r) % 625) := by
        have h := hr.2
        have hcond : ¬ (r % 5 = 3 ∧ (r % 25 != 13) = true) := fun ⟨h1, h2⟩ => hlive ⟨h1, bne_iff_ne.mp h2⟩
        simp only [hcond, ↓reduceIte] at h
        exact h
      have hle_rec : comp5PredCount k (2 * a) ≤ comp5PredCount (k + 1) a := by
        rw [comp5PredCount_succ k ha]; omega
      calc 47 ^ (k + 1) * alFive4LbTab r
          = 47 ^ k * (47 * alFive4LbTab r) := by rw [pow_succ']; ring
        _ ≤ 47 ^ k * (40 * alFive4LbTab ((2 * r) % 625)) := Nat.mul_le_mul_left _ hstep_cert
        _ = 40 * (47 ^ k * alFive4LbTab ((2 * r) % 625)) := by ring
        _ ≤ 40 * (40 ^ k * 2692 * comp5PredCount k (2 * a)) := Nat.mul_le_mul_left _ hev_ih
        _ = 40 ^ (k + 1) * 2692 * comp5PredCount k (2 * a) := by rw [pow_succ']; ring
        _ ≤ 40 ^ (k + 1) * 2692 * comp5PredCount (k + 1) a := Nat.mul_le_mul_left _ hle_rec

/-- Pure-`ℕ` `m = 4` `C = 1` upper induction for compressed `5x + 1` `T_5^{-k}(a)`. -/
theorem comp5PredCount_m4_ub_nat (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h5 : ¬ (5 ∣ a)) :
    25 ^ k * comp5PredCount k a ≤ 31 ^ k * alFive4UbTab (a % 625) := by
  induction k generalizing a with
  | zero =>
    have hr := alFive4Ub_cert (a % 625) (Nat.mod_lt a (by decide))
    have hr5 : (a % 625) % 5 ≠ 0 := by
      have : (a % 625) % 5 = a % 5 := Nat.mod_mod_of_dvd a ⟨125, by decide⟩; omega
    unfold checkFive4Ub at hr
    simp only [beq_iff_eq, hr5, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hr
    rw [pow_zero, pow_zero, one_mul, one_mul, comp5PredCount_zero]
    exact le_trans (by decide : 1 ≤ 101) hr.1.1
  | succ k ih =>
    set r := a % 625
    have hr_lt : r < 625 := Nat.mod_lt a (by decide)
    have hr5 : r % 5 ≠ 0 := by
      have : (a % 625) % 5 = a % 5 := Nat.mod_mod_of_dvd a ⟨125, by decide⟩; omega
    have hr5_eq : r % 5 = a % 5 := Nat.mod_mod_of_dvd a ⟨125, by decide⟩
    have hr25_eq : r % 25 = a % 25 := Nat.mod_mod_of_dvd a ⟨25, by decide⟩
    have hr := alFive4Ub_cert r hr_lt
    unfold checkFive4Ub at hr
    simp only [beq_iff_eq, hr5, ↓reduceIte, Bool.and_eq_true] at hr
    have hev_mod : (2 * a) % 625 = (2 * r) % 625 := by
      rw [Nat.mul_mod, Nat.mul_mod 2 r, Nat.mod_mod]
    have hev_ih : 25 ^ k * comp5PredCount k (2 * a) ≤ 31 ^ k * alFive4UbTab ((2 * r) % 625) := by
      rw [← hev_mod]; exact ih (by omega) (by omega)
    by_cases hdead : r % 25 = 13
    · have hstep_cert : 25 * alFive4UbTab ((2 * r) % 625) + 25 ≤ 31 * alFive4UbTab r := by
        have h := hr.2
        simp only [hdead, ↓reduceIte, Nat.ble_eq] at h
        exact h
      have hrec : comp5PredCount (k + 1) a = comp5PredCount k (2 * a) + 1 :=
        comp5PredCount_succ_dead k ha (by omega)
      have hpow_le : 25 ^ k ≤ 31 ^ k := Nat.pow_le_pow_left (by decide) k
      rw [hrec]
      calc 25 ^ (k + 1) * (comp5PredCount k (2 * a) + 1)
          = 25 * (25 ^ k * comp5PredCount k (2 * a)) + 25 * 25 ^ k := by rw [pow_succ']; ring
        _ ≤ 25 * (31 ^ k * alFive4UbTab ((2 * r) % 625)) + 25 * 31 ^ k :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hev_ih) (Nat.mul_le_mul_left _ hpow_le)
        _ = 31 ^ k * (25 * alFive4UbTab ((2 * r) % 625) + 25) := by ring
        _ ≤ 31 ^ k * (31 * alFive4UbTab r) := Nat.mul_le_mul_left _ hstep_cert
        _ = 31 ^ (k + 1) * alFive4UbTab r := by rw [pow_succ']; ring
    · by_cases hlive : r % 5 = 3
      · set b := ((2 * r - 1) / 5) % 125
        have hstep_cert : 25 * (alFive4UbTab ((2 * r) % 625) +
            max (alFive4UbTab b) (max (alFive4UbTab (b + 125))
              (max (alFive4UbTab (b + 250)) (max (alFive4UbTab (b + 375)) (alFive4UbTab (b + 500)))))) ≤
            31 * alFive4UbTab r := by
          have h := hr.2
          simp only [hdead, hlive, ↓reduceIte, Nat.ble_eq] at h
          exact h
        have ha5 : a % 5 = 3 := by omega
        set c := (2 * a - 1) / 5
        have hc_pos : 1 ≤ c := by dsimp only [c]; omega
        have hc_ndvd : ¬ (5 ∣ c) := by dsimp only [c]; omega
        have hodd_ih : 25 ^ k * comp5PredCount k c ≤ 31 ^ k * alFive4UbTab (c % 625) := ih hc_pos hc_ndvd
        have hmax_ge : alFive4UbTab (c % 625) ≤ max (alFive4UbTab b) (max (alFive4UbTab (b + 125))
            (max (alFive4UbTab (b + 250)) (max (alFive4UbTab (b + 375)) (alFive4UbTab (b + 500))))) := by
          rcases five4_odd_lift_mem ha5 with h0 | h1 | h2 | h3 | h4
          · rw [h0]; exact le_max_left _ _
          · rw [h1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
          · rw [h2]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          · rw [h3]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          · rw [h4]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        have hrec : comp5PredCount (k + 1) a = comp5PredCount k (2 * a) + comp5PredCount k c := by
          rw [comp5PredCount_succ k ha]; simp only [ha5, ↓reduceIte]; rfl
        rw [hrec]
        calc 25 ^ (k + 1) * (comp5PredCount k (2 * a) + comp5PredCount k c)
            = 25 * (25 ^ k * comp5PredCount k (2 * a) + 25 ^ k * comp5PredCount k c) := by rw [pow_succ']; ring
          _ ≤ 25 * (31 ^ k * alFive4UbTab ((2 * r) % 625) + 31 ^ k * alFive4UbTab (c % 625)) :=
                Nat.mul_le_mul_left _ (Nat.add_le_add hev_ih hodd_ih)
          _ = 31 ^ k * (25 * (alFive4UbTab ((2 * r) % 625) + alFive4UbTab (c % 625))) := by ring
          _ ≤ 31 ^ k * (31 * alFive4UbTab r) :=
                Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hmax_ge _)) hstep_cert)
          _ = 31 ^ (k + 1) * alFive4UbTab r := by rw [pow_succ']; ring
      · have hstep_cert : 25 * alFive4UbTab ((2 * r) % 625) ≤ 31 * alFive4UbTab r := by
          have h := hr.2
          simp only [hdead, hlive, ↓reduceIte, Nat.ble_eq] at h
          exact h
        have ha5_ne : a % 5 ≠ 3 := by omega
        have hrec : comp5PredCount (k + 1) a = comp5PredCount k (2 * a) := by
          rw [comp5PredCount_succ k ha]; simp only [ha5_ne, ↓reduceIte, add_zero]
        rw [hrec]
        calc 25 ^ (k + 1) * comp5PredCount k (2 * a)
            = 25 * (25 ^ k * comp5PredCount k (2 * a)) := by rw [pow_succ']; ring
          _ ≤ 25 * (31 ^ k * alFive4UbTab ((2 * r) % 625)) := Nat.mul_le_mul_left _ hev_ih
          _ = 31 ^ k * (25 * alFive4UbTab ((2 * r) % 625)) := by ring
          _ ≤ 31 ^ k * (31 * alFive4UbTab r) := Nat.mul_le_mul_left _ hstep_cert
          _ = 31 ^ (k + 1) * alFive4UbTab r := by rw [pow_succ']; ring

/-- **Two-Sided Pure-`ℕ` & `ℝ` Bounds for Expansive `5x + 1` `T_5^{-k}(a)`**
(`[47/40, 31/25] = [1.175, 1.240]` for ALL `a ≥ 1, ¬ (5 ∣ a), k ≥ 0`). -/
theorem comp5PredCount_m4_bounds_nat (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h5 : ¬ (5 ∣ a)) :
    47 ^ k * 399 ≤ 40 ^ k * 2692 * comp5PredCount k a ∧
    25 ^ k * comp5PredCount k a ≤ 31 ^ k * 1441 := by
  have hr_lt : a % 625 < 625 := Nat.mod_lt a (by decide)
  have hr5 : (a % 625) % 5 ≠ 0 := by
    have : (a % 625) % 5 = a % 5 := Nat.mod_mod_of_dvd a ⟨125, by decide⟩; omega
  have hv_ok := alFive4Lb_cert (a % 625) hr_lt
  unfold checkFive4Lb at hv_ok
  simp only [beq_iff_eq, hr5, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hv_ok
  have hw_ok := alFive4Ub_cert (a % 625) hr_lt
  unfold checkFive4Ub at hw_ok
  simp only [beq_iff_eq, hr5, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hw_ok
  exact ⟨le_trans (Nat.mul_le_mul_left _ hv_ok.1.1) (comp5PredCount_m4_lb_nat k ha h5),
    le_trans (comp5PredCount_m4_ub_nat k ha h5) (Nat.mul_le_mul_left _ hw_ok.1.2)⟩

theorem comp5PredCount_m4_bounds (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (h5 : ¬ (5 ∣ a)) :
    (399 / 2692 : ℝ) * (47 / 40 : ℝ) ^ k ≤ (comp5PredCount k a : ℝ) ∧
    (comp5PredCount k a : ℝ) ≤ 1441 * (31 / 25 : ℝ) ^ k := by
  obtain ⟨hlb, hub⟩ := comp5PredCount_m4_bounds_nat k ha h5
  have h1 := real_lb_of_pure_nat (by decide : 0 < 40) (by decide : 0 < 2692) hlb
  have h2 := real_ub_of_pure_nat (by decide : 0 < 25) hub
  norm_num at h1 h2
  exact ⟨h1, h2⟩

end StandardAndFiveXPlusOneBounds

/-!
## §4. Master Three-Way Strict Exponential Separation Theorem & Wirsching `(4 / 3)^k` Comparison
-/

section ThreeWayExponentialSeparation

private lemma ratio_tendsto_zero_of_exp_bounds {f g : ℕ → ℕ} {C c α β : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α < β)
    (hf : ∀ k, (f k : ℝ) ≤ C * α ^ k) (hg : ∀ k, c * β ^ k ≤ (g k : ℝ)) :
    Filter.Tendsto (fun k : ℕ => (f k : ℝ) / (g k : ℝ)) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun k : ℕ => (C / c) * (α / β) ^ k) Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hα hβ.le) ((div_lt_one hβ).mpr hαβ)
    simpa [mul_zero] using h0.const_mul (C / c)
  refine squeeze_zero (fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun k => ?_) hlim
  have hgk_pos : 0 < (g k : ℝ) := lt_of_lt_of_le (mul_pos hc (pow_pos hβ k)) (hg k)
  rw [div_le_iff₀ hgk_pos]
  calc (f k : ℝ) ≤ C * α ^ k := hf k
    _ = (C / c) * (α / β) ^ k * (c * β ^ k) := by
          rw [div_pow]
          have hβk : β ^ k ≠ 0 := (pow_pos hβ k).ne'
          field_simp [hc.ne', hβk]
    _ ≤ (C / c) * (α / β) ^ k * (g k : ℝ) :=
          mul_le_mul_of_nonneg_left (hg k) (mul_nonneg (div_nonneg hC hc.le) (pow_nonneg (div_nonneg hα hβ.le) k))

/-- **Exponential Ratio Decay (`5x + 1` vs Standard `C`)**:
for EVERY `a ≥ 1` with `¬ (3 ∣ a)` and `¬ (5 ∣ a)`, `comp5PredCount k a / stdPredCount k a → 0`
at geometric rate `≤ (1240 / 1261)^k`! -/
theorem comp5_div_std_tendsto_zero {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) (h5 : ¬ (5 ∣ a)) :
    Filter.Tendsto (fun k : ℕ => (comp5PredCount k a : ℝ) / (stdPredCount k a : ℝ))
      Filter.atTop (nhds 0) :=
  ratio_tendsto_zero_of_exp_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun k => (comp5PredCount_m4_bounds k ha h5).2) (fun k => (stdPredCount_m5_bounds k ha h3).1)

/-- **Exponential Ratio Decay (Standard `C` vs Compressed `3x + 1`)**:
for EVERY `a ≥ 1` with `¬ (3 ∣ a)`, `stdPredCount k a / compPredCount k a → 0`
at geometric rate `≤ (317 / 332)^k`! -/
theorem std_div_comp_tendsto_zero {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    Filter.Tendsto (fun k : ℕ => (stdPredCount k a : ℝ) / (compPredCount k a : ℝ))
      Filter.atTop (nhds 0) :=
  ratio_tendsto_zero_of_exp_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun k => (stdPredCount_m5_bounds k ha h3).2) (fun k => (compPredCount_m6_bounds k ha h3).1)

/-- **Exponential Ratio Decay (Standard `C` vs Compressed `3x - 1`)**:
for EVERY `a ≥ 1` with `¬ (3 ∣ a)`, `stdPredCount k a / compNegPredCount k a → 0`
at geometric rate `≤ (317 / 332)^k`! -/
theorem std_div_compNeg_tendsto_zero {a : ℕ} (ha : 1 ≤ a) (h3 : ¬ (3 ∣ a)) :
    Filter.Tendsto (fun k : ℕ => (stdPredCount k a : ℝ) / (compNegPredCount k a : ℝ))
      Filter.atTop (nhds 0) :=
  ratio_tendsto_zero_of_exp_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun k => (stdPredCount_m5_bounds k ha h3).2) (fun k => (compNegPredCount_m6_bounds k ha h3).1)

/-- **Uniform Eventual Three-Way Strict Ordering**:
there exists a SINGLE threshold `K₀ : ℕ` (independent of `a`!) such that for EVERY `a ≥ 1`
with `¬ (3 ∣ a)` and `¬ (5 ∣ a)` and EVERY `k ≥ K₀`,
`comp5PredCount k a < stdPredCount k a < compPredCount k a` AND `stdPredCount k a < compNegPredCount k a`! -/
theorem applegate_lagarias_three_way_strict_order :
    ∃ K₀ : ℕ, ∀ a : ℕ, 1 ≤ a → ¬ (3 ∣ a) → ¬ (5 ∣ a) → ∀ k : ℕ, K₀ ≤ k →
      comp5PredCount k a < stdPredCount k a ∧
      stdPredCount k a < compPredCount k a ∧
      stdPredCount k a < compNegPredCount k a := by
  have hlim1 : Filter.Tendsto (fun k : ℕ => (1441 : ℝ) / (1249 / 3645) * ((31 / 25 : ℝ) / (1261 / 1000)) ^ k)
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (31 / 25) / (1261 / 1000)) (by norm_num)
    simpa [mul_zero] using h0.const_mul ((1441 : ℝ) / (1249 / 3645))
  have hlim2 : Filter.Tendsto (fun k : ℕ => (1558 : ℝ) / (125 / 392) * ((317 / 250 : ℝ) / (166 / 125)) ^ k)
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (317 / 250) / (166 / 125)) (by norm_num)
    simpa [mul_zero] using h0.const_mul ((1558 : ℝ) / (125 / 392))
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hlim1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (hlim2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max K₁ K₂, fun a ha h3 h5 k hk => ?_⟩
  have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : K₂ ≤ k := le_trans (le_max_right _ _) hk
  have hgap1 : (1441 : ℝ) * (31 / 25 : ℝ) ^ k < (1249 / 3645 : ℝ) * (1261 / 1000 : ℝ) ^ k := by
    have hlt := hK₁ k hk1
    have hpos : (0 : ℝ) < (1249 / 3645 : ℝ) * (1261 / 1000 : ℝ) ^ k := by positivity
    have hmul := mul_lt_mul_of_pos_right hlt hpos
    rw [one_mul, div_pow] at hmul
    have hne1 : (1249 / 3645 : ℝ) ≠ 0 := by norm_num
    have hne2 : (1261 / 1000 : ℝ) ^ k ≠ 0 := (by positivity : (0 : ℝ) < (1261 / 1000 : ℝ) ^ k).ne'
    have hsimp : (1441 : ℝ) / (1249 / 3645) * ((31 / 25 : ℝ) ^ k / (1261 / 1000 : ℝ) ^ k) *
        ((1249 / 3645 : ℝ) * (1261 / 1000 : ℝ) ^ k) = 1441 * (31 / 25 : ℝ) ^ k := by
      field_simp [hne1, hne2]
    linarith
  have hgap2 : (1558 : ℝ) * (317 / 250 : ℝ) ^ k < (125 / 392 : ℝ) * (166 / 125 : ℝ) ^ k := by
    have hlt := hK₂ k hk2
    have hpos : (0 : ℝ) < (125 / 392 : ℝ) * (166 / 125 : ℝ) ^ k := by positivity
    have hmul := mul_lt_mul_of_pos_right hlt hpos
    rw [one_mul, div_pow] at hmul
    have hne1 : (125 / 392 : ℝ) ≠ 0 := by norm_num
    have hne2 : (166 / 125 : ℝ) ^ k ≠ 0 := (by positivity : (0 : ℝ) < (166 / 125 : ℝ) ^ k).ne'
    have hsimp : (1558 : ℝ) / (125 / 392) * ((317 / 250 : ℝ) ^ k / (166 / 125 : ℝ) ^ k) *
        ((125 / 392 : ℝ) * (166 / 125 : ℝ) ^ k) = 1558 * (317 / 250 : ℝ) ^ k := by
      field_simp [hne1, hne2]
    linarith
  have h5_std : (comp5PredCount k a : ℝ) < (stdPredCount k a : ℝ) :=
    lt_of_le_of_lt (comp5PredCount_m4_bounds k ha h5).2 (lt_of_lt_of_le hgap1 (stdPredCount_m5_bounds k ha h3).1)
  have hstd_comp : (stdPredCount k a : ℝ) < (compPredCount k a : ℝ) :=
    lt_of_le_of_lt (stdPredCount_m5_bounds k ha h3).2 (lt_of_lt_of_le hgap2 (compPredCount_m6_bounds k ha h3).1)
  have hstd_neg : (stdPredCount k a : ℝ) < (compNegPredCount k a : ℝ) :=
    lt_of_le_of_lt (stdPredCount_m5_bounds k ha h3).2 (lt_of_lt_of_le hgap2 (compNegPredCount_m6_bounds k ha h3).1)
  exact ⟨Nat.cast_lt.mp h5_std, Nat.cast_lt.mp hstd_comp, Nat.cast_lt.mp hstd_neg⟩

/-- **Exact Comparison with Wirsching's `(4 / 3)^k` Predecessor Average**:
ties `compPredCount` verbatim to `WirschingPredecessorTree.avg_wirschingPredSet_card_exact`,
showing our `m = 6` pointwise bracket `[166/125, 1343/1000]` strictly straddles `4 / 3`
(`166/125 < 4/3 < 1343/1000`), while both `stdPredCount k a / (4 / 3)^k → 0` and
`comp5PredCount k a / (4 / 3)^k → 0` exponentially fast! -/
theorem applegate_lagarias_wirsching_comparison :
    (∀ k : ℕ, ((∑ r : Fin (3 ^ k), compPredCount k (r.val + 1) : ℕ) : ℝ) / ((3 : ℝ) ^ k) = (4 / 3 : ℝ) ^ k) ∧
    ((166 / 125 : ℝ) < (4 / 3 : ℝ) ∧ (4 / 3 : ℝ) < (1343 / 1000 : ℝ)) ∧
    (∀ a : ℕ, 1 ≤ a → ¬ (3 ∣ a) →
      Filter.Tendsto (fun k : ℕ => (stdPredCount k a : ℝ) / (4 / 3 : ℝ) ^ k) Filter.atTop (nhds 0)) ∧
    (∀ a : ℕ, 1 ≤ a → ¬ (5 ∣ a) →
      Filter.Tendsto (fun k : ℕ => (comp5PredCount k a : ℝ) / (4 / 3 : ℝ) ^ k) Filter.atTop (nhds 0)) := by
  refine ⟨fun k => avg_wirschingPredSet_card_exact k, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro a ha h3
    have hlim : Filter.Tendsto (fun k : ℕ => (1558 : ℝ) * ((317 / 250 : ℝ) / (4 / 3 : ℝ)) ^ k) Filter.atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (317 / 250) / (4 / 3)) (by norm_num)
      simpa [mul_zero] using h0.const_mul (1558 : ℝ)
    refine squeeze_zero (fun k => div_nonneg (Nat.cast_nonneg _) (by positivity)) (fun k => ?_) hlim
    rw [div_pow (317 / 250 : ℝ) (4 / 3 : ℝ) k, mul_div_assoc']
    exact div_le_div_of_nonneg_right (stdPredCount_m5_bounds k ha h3).2 (by positivity)
  · intro a ha h5
    have hlim : Filter.Tendsto (fun k : ℕ => (1441 : ℝ) * ((31 / 25 : ℝ) / (4 / 3 : ℝ)) ^ k) Filter.atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (31 / 25) / (4 / 3)) (by norm_num)
      simpa [mul_zero] using h0.const_mul (1441 : ℝ)
    refine squeeze_zero (fun k => div_nonneg (Nat.cast_nonneg _) (by positivity)) (fun k => ?_) hlim
    rw [div_pow (31 / 25 : ℝ) (4 / 3 : ℝ) k, mul_div_assoc']
    exact div_le_div_of_nonneg_right (comp5PredCount_m4_bounds k ha h5).2 (by positivity)

/-- **Master Theorem — Applegate–Lagarias Three-Way Strict Exponential Separation (`a ≥ 5, Nat.Coprime a 30`)**:
bundles ALL four pillars of `ApplegateLagariasTreeGrowth`:
1. Cycle-free backward-tree root avoidance (`3 ≤ m` for `T`, `m ∉ {1, 2, 4}` for `C`),
2. Exact two-sided exponential growth brackets beating Applegate–Lagarias (1995) `[1.30208, 1.35838]`
   on BOTH sides for BOTH `3x + 1` and `3x - 1` (`[166/125, 1343/1000]`), plus sharp `[1261/1000, 317/250]`
   for standard `C` and `[47/40, 31/25]` for expansive `5x + 1`,
3. Strict exponential ratio decay `comp5PredCount / stdPredCount → 0`, `stdPredCount / compPredCount → 0`,
   `stdPredCount / compNegPredCount → 0`,
4. Eventual strict ordering `comp5PredCount k a < stdPredCount k a < compPredCount k a` (and `< compNegPredCount k a`),
   plus exact Wirsching `(4 / 3)^k` average comparison! -/
theorem applegate_lagarias_three_way_separation {a : ℕ} (ha : 5 ≤ a) (hcop : Nat.Coprime a 30) :
    -- 1. Cycle-free backward trees (`T` avoids `{1, 2}`; `C` avoids `{1, 2, 4}`)
    (∀ k m, m ∈ wirschingPredSet k a → 3 ≤ m) ∧
    (∀ k m, m ∈ stdPredSetAt k a → m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4) ∧
    -- 2. All four sharp two-sided exponential brackets (uniform for all `k ≥ 0`)
    (∀ k, (125 / 392 : ℝ) * (166 / 125 : ℝ) ^ k ≤ (compPredCount k a : ℝ) ∧
          (compPredCount k a : ℝ) ≤ 1449 * (1343 / 1000 : ℝ) ^ k) ∧
    (∀ k, (125 / 392 : ℝ) * (166 / 125 : ℝ) ^ k ≤ (compNegPredCount k a : ℝ) ∧
          (compNegPredCount k a : ℝ) ≤ 1449 * (1343 / 1000 : ℝ) ^ k) ∧
    (∀ k, (1249 / 3645 : ℝ) * (1261 / 1000 : ℝ) ^ k ≤ (stdPredCount k a : ℝ) ∧
          (stdPredCount k a : ℝ) ≤ 1558 * (317 / 250 : ℝ) ^ k) ∧
    (∀ k, (399 / 2692 : ℝ) * (47 / 40 : ℝ) ^ k ≤ (comp5PredCount k a : ℝ) ∧
          (comp5PredCount k a : ℝ) ≤ 1441 * (31 / 25 : ℝ) ^ k) ∧
    -- 3. Strict exponential ratio decay
    Filter.Tendsto (fun k : ℕ => (comp5PredCount k a : ℝ) / (stdPredCount k a : ℝ)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k : ℕ => (stdPredCount k a : ℝ) / (compPredCount k a : ℝ)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k : ℕ => (stdPredCount k a : ℝ) / (compNegPredCount k a : ℝ)) Filter.atTop (nhds 0) ∧
    -- 4. Eventual strict three-way ordering
    (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      comp5PredCount k a < stdPredCount k a ∧
      stdPredCount k a < compPredCount k a ∧
      stdPredCount k a < compNegPredCount k a) ∧
    -- 5. Exact Wirsching `(4 / 3)^k` average comparison
    (∀ k : ℕ, ((∑ r : Fin (3 ^ k), compPredCount k (r.val + 1) : ℕ) : ℝ) / ((3 : ℝ) ^ k) = (4 / 3 : ℝ) ^ k) := by
  have h3 : ¬ (3 ∣ a) := fun h => by
    have hgcd : 3 ∣ Nat.gcd a 30 := Nat.dvd_gcd h ⟨10, by decide⟩
    rw [hcop.gcd_eq_one] at hgcd; omega
  have h5 : ¬ (5 ∣ a) := fun h => by
    have hgcd : 5 ∣ Nat.gcd a 30 := Nat.dvd_gcd h ⟨6, by decide⟩
    rw [hcop.gcd_eq_one] at hgcd; omega
  obtain ⟨K₀, hK₀⟩ := applegate_lagarias_three_way_strict_order
  refine ⟨fun k m hm => wirschingPredSet_ge_three k (by omega) hm,
    fun k m hm => stdPredSetAt_avoid_cycle k ha hm,
    fun k => compPredCount_m6_bounds k (by omega) h3,
    fun k => compNegPredCount_m6_bounds k (by omega) h3,
    fun k => stdPredCount_m5_bounds k (by omega) h3,
    fun k => comp5PredCount_m4_bounds k (by omega) h5,
    comp5_div_std_tendsto_zero (by omega) h3 h5,
    std_div_comp_tendsto_zero (by omega) h3,
    std_div_compNeg_tendsto_zero (by omega) h3,
    ⟨K₀, fun k hk => hK₀ a (by omega) h3 h5 k hk⟩,
    fun k => avg_wirschingPredSet_card_exact k⟩

end ThreeWayExponentialSeparation

end
