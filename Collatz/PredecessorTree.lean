module

public import Collatz.Coalescence
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collatz Predecessor Tree Combinatorics (OEIS A005186)

This standalone module formalizes the combinatorial structure and two-sided exponential growth
theory of the standard, compressed, and Syracuse Collatz predecessor trees (Crandall 1978,
Lagarias 1985, Wirsching 1998), using strictly standard Lean foundations:

1. **Part 1 — Exact Predecessor-Tree Fibers (`stdPredSet`, `compPredSet`) & OEIS A005186**:
   - Duplicate-free computable predecessor lists `stdPredList`, `compPredList` lifting to exact
     `Finset ℕ` fibers `stdPredSet k` (OEIS A005186) and `compPredSet k`.
   - Exact characterizations `mem_stdPredSet_iff`, `mem_stdPredSet_iff_totalStoppingTime`,
     `mem_compPredSet_iff`, pairwise disjointness, exact exhaustion of `ReachesOne` and
     `CompReachesOne`, and exact branching recurrences for `k ≥ 3` (standard) and `k ≥ 2`
     (compressed).
   - Pure-kernel `rfl` verifications of exact OEIS A005186 cardinalities for `k = 0..18` and
     compressed fiber cardinalities for `k = 0..16`.
2. **Part 2 — Sharp Upper Bounds (Exact Fibonacci & `mod 54` / `mod 27` Perron Bounds)**:
   - Exact Fibonacci recurrence `(stdPredSet (k + 2)).card ≤ (stdPredSet (k + 1)).card + (stdPredSet k).card`
     (`k ≥ 2`) and bound `(stdPredSet k).card ≤ Nat.fib k` (`k ≥ 1`).
   - Strictly tighter `mod 54` Perron upper bound `((stdPredSet k).card : ℝ) ≤ 43 * (9 / 7) ^ k`
     (beating both the golden ratio `φ ≈ 1.618` and `4 / 3 ≈ 1.333`) and `mod 27` upper bound
     `((compPredSet k).card : ℝ) ≤ 8 * (7 / 5) ^ k`.
3. **Part 3 — Sharp Exponential Lower Bounds, Cumulative Growth, & `0 mod 3` Leaf Chains**:
   - `mod 54` Perron lower bound `(1 / 4) * (5 / 4) ^ k ≤ ((stdPredSet k).card : ℝ)` (`k ≥ 1`)
     and `mod 27` compressed lower bound `(1 / 4) * (13 / 10) ^ k ≤ ((compPredSet k).card : ℝ)`
     (`k ≥ 1`).
   - Cumulative predecessor-tree exponential lower bounds for `stdPredCumulative K` and
     `compPredCumulative K`.
   - Explicit `7`-step injection (with left-inverse `collatzIter 7`) from alive nodes (`3 ∤ m`)
     in `stdPredSet k` into dead `0 mod 3` leaf-chain nodes in `stdPredSet (k + 7)`, proving
     exponential `0 mod 3` leaf-chain growth `(1 / 20) * (5 / 4) ^ k` for all `k ≥ 7`.
4. **Part 4 — Syracuse Predecessor Tree Exact Dichotomy**:
   - For every odd `n`: if `3 ∣ n` then `syracusePredSet n = ∅`; if `¬ (3 ∣ n)` then
     `syracusePredParam n : ℕ → ℕ` is a constructive bijection onto `syracusePredSet n`, hence
     `(syracusePredSet n).Infinite`.
-/

@[expose] public section

open scoped BigOperators

/-!
## Part 1: Exact Predecessor-Tree Fibers (`stdPredSet`, `compPredSet`) & OEIS A005186
-/

section Part1PredecessorFibers

/-- Direct standard-Collatz predecessors of `m` excluding `1` (`2 * m`, plus `(m - 1) / 3`
whenever `m % 6 = 4` and `4 < m`). -/
def stdPredChildren (m : ℕ) : List ℕ :=
  if m % 6 = 4 ∧ 4 < m then [2 * m, (m - 1) / 3] else [2 * m]

/-- Computable duplicate-free list of all `n ≥ 1` whose first hit of `1` under `collatzStep`
occurs at step `k` (OEIS A005186). -/
def stdPredList : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => (stdPredList k).flatMap stdPredChildren

private lemma mem_stdPredChildren_iff (m n : ℕ) :
    n ∈ stdPredChildren m ↔ n = 2 * m ∨ (m % 6 = 4 ∧ 4 < m ∧ n = (m - 1) / 3) := by
  unfold stdPredChildren
  split_ifs with h
  · simp [h]
  · simp only [List.mem_singleton]
    constructor
    · exact Or.inl
    · rintro (rfl | ⟨h1, h2, _⟩)
      · rfl
      · exact (h ⟨h1, h2⟩).elim

private lemma collatzStep_of_mem_stdPredChildren {m n : ℕ} (h : n ∈ stdPredChildren m) :
    collatzStep n = m := by
  rw [mem_stdPredChildren_iff] at h
  rcases h with rfl | ⟨hmod, hgt, rfl⟩
  · rw [collatzStep_even (by omega)]
    omega
  · have hodd : ((m - 1) / 3) % 2 = 1 := by omega
    rw [collatzStep_odd hodd]
    omega

private lemma ne_one_of_mem_stdPredChildren {m n : ℕ} (h : n ∈ stdPredChildren m) :
    n ≠ 1 := by
  rw [mem_stdPredChildren_iff] at h
  rcases h with rfl | ⟨_, _, rfl⟩ <;> omega

private lemma pos_of_mem_stdPredChildren {m n : ℕ} (hm : 0 < m) (h : n ∈ stdPredChildren m) :
    0 < n := by
  rw [mem_stdPredChildren_iff] at h
  rcases h with rfl | ⟨hmod, hgt, rfl⟩ <;> omega

private lemma stdPredChildren_nodup (m : ℕ) : (stdPredChildren m).Nodup := by
  unfold stdPredChildren
  split_ifs with h
  · rw [List.nodup_cons]
    refine ⟨?_, List.nodup_singleton _⟩
    rw [List.mem_singleton]
    rcases h with ⟨h1, h2⟩
    intro heq
    omega
  · exact List.nodup_singleton _

/-- Every list `stdPredList k` is duplicate-free (`List.Nodup`). -/
theorem stdPredList_nodup (k : ℕ) : (stdPredList k).Nodup := by
  induction k with
  | zero => simp [stdPredList]
  | succ k ih =>
    simp only [stdPredList]
    rw [List.nodup_flatMap]
    refine ⟨fun m _ => stdPredChildren_nodup m, ?_⟩
    exact ih.imp_of_mem fun {m₁ m₂} _ _ hne n hn₁ hn₂ =>
      hne ((collatzStep_of_mem_stdPredChildren hn₁).symm.trans
        (collatzStep_of_mem_stdPredChildren hn₂))

/-- Exact `Finset ℕ` of all `n ≥ 1` whose first hit of `1` under `collatzStep` occurs at step `k`
(OEIS A005186). By construction, `(stdPredSet k).card = (stdPredList k).length` definitionally. -/
def stdPredSet (k : ℕ) : Finset ℕ :=
  ⟨Multiset.ofList (stdPredList k), stdPredList_nodup k⟩

theorem mem_stdPredSet_iff_mem_list (k n : ℕ) : n ∈ stdPredSet k ↔ n ∈ stdPredList k :=
  Iff.rfl

theorem stdPredSet_card_eq_length (k : ℕ) : (stdPredSet k).card = (stdPredList k).length :=
  rfl

theorem pos_of_mem_stdPredSet {k n : ℕ} (hn : n ∈ stdPredSet k) : 0 < n := by
  rw [mem_stdPredSet_iff_mem_list] at hn
  induction k generalizing n with
  | zero =>
    simp only [stdPredList, List.mem_singleton] at hn
    omega
  | succ k ih =>
    simp only [stdPredList, List.mem_flatMap] at hn
    rcases hn with ⟨m, hm, hchild⟩
    exact pos_of_mem_stdPredChildren (ih hm) hchild

/-- Exact characterization of `stdPredSet k`: `n ∈ stdPredSet k` if and only if
`collatzIter k n = 1` and `collatzIter j n ≠ 1` for all `j < k`. -/
theorem mem_stdPredSet_iff (k n : ℕ) :
    n ∈ stdPredSet k ↔ collatzIter k n = 1 ∧ ∀ j < k, collatzIter j n ≠ 1 := by
  rw [mem_stdPredSet_iff_mem_list]
  induction k generalizing n with
  | zero =>
    simp [stdPredList]
  | succ k ih =>
    simp only [stdPredList, List.mem_flatMap]
    constructor
    · rintro ⟨m, hm, hchild⟩
      have ⟨hm_hit, hm_min⟩ := (ih m).mp hm
      have hstep : collatzStep n = m := collatzStep_of_mem_stdPredChildren hchild
      refine ⟨by rw [collatzIter_succ, hstep, hm_hit], ?_⟩
      intro j hj
      cases j with
      | zero =>
        simpa using ne_one_of_mem_stdPredChildren hchild
      | succ j' =>
        rw [collatzIter_succ, hstep]
        exact hm_min j' (by omega)
    · rintro ⟨hhit, hmin⟩
      have hn_ne1 : n ≠ 1 := by simpa using hmin 0 (Nat.zero_lt_succ k)
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        have hzero : ∀ t, collatzIter t 0 = 0 := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht => rw [collatzIter_succ', iht]; rfl
        rw [hzero] at hhit
        omega
      refine ⟨collatzStep n, ?_, ?_⟩
      · rw [ih]
        refine ⟨by rwa [← collatzIter_succ], ?_⟩
        intro j hj
        rw [← collatzIter_succ]
        exact hmin (j + 1) (by omega)
      · rw [mem_stdPredChildren_iff]
        by_cases heven : n % 2 = 0
        · left
          rw [collatzStep_even heven]
          omega
        · right
          have hodd : n % 2 = 1 := by omega
          rw [collatzStep_odd hodd]
          omega

/-- Exact connection between `stdPredSet k` and `totalStoppingTime`:
`n ∈ stdPredSet k ↔ ReachesOne n ∧ totalStoppingTime n = k`. -/
theorem mem_stdPredSet_iff_totalStoppingTime (k n : ℕ) :
    n ∈ stdPredSet k ↔ ReachesOne n ∧ totalStoppingTime n = k := by
  rw [mem_stdPredSet_iff]
  constructor
  · rintro ⟨hhit, hmin⟩
    have hr : ReachesOne n := ⟨k, hhit⟩
    refine ⟨hr, ?_⟩
    unfold totalStoppingTime
    rw [dite_eq_left hr]
    exact le_antisymm (Nat.find_min' hr hhit)
      (Nat.le_of_not_lt fun hlt => hmin (Nat.find hr) hlt (Nat.find_spec hr))
  · rintro ⟨hr, htst⟩
    unfold totalStoppingTime at htst
    rw [dite_eq_left hr] at htst
    subst htst
    exact ⟨Nat.find_spec hr, fun j hj => Nat.find_min hr hj⟩

/-- Distinct standard predecessor fibers `stdPredSet k₁` and `stdPredSet k₂` are disjoint. -/
theorem stdPredSet_disjoint {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (stdPredSet k₁) (stdPredSet k₂) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  rw [mem_stdPredSet_iff_totalStoppingTime] at h1 h2
  exact hne (h1.2.symm.trans h2.2)

/-- Exact exhaustion of `ReachesOne` by the predecessor fibers `stdPredSet k`. -/
theorem reachesOne_iff_exists_mem_stdPredSet (n : ℕ) :
    ReachesOne n ↔ ∃ k : ℕ, n ∈ stdPredSet k := by
  constructor
  · intro hr
    exact ⟨totalStoppingTime n, (mem_stdPredSet_iff_totalStoppingTime _ _).mpr ⟨hr, rfl⟩⟩
  · rintro ⟨k, hk⟩
    exact ((mem_stdPredSet_iff_totalStoppingTime k n).mp hk).1

theorem four_mem_stdPredSet_two : 4 ∈ stdPredSet 2 := by
  decide

theorem four_not_mem_stdPredSet_of_ge_three {k : ℕ} (hk : 3 ≤ k) : 4 ∉ stdPredSet k := by
  intro h4
  have hdisj := stdPredSet_disjoint (show 2 ≠ k by omega)
  exact Finset.disjoint_left.mp hdisj four_mem_stdPredSet_two h4

/-- Exact disjoint-union branching recurrence for `stdPredSet (k + 1)` when `k ≥ 3`:
every `m ∈ stdPredSet k` spawns `2 * m`, plus `(m - 1) / 3` whenever `m % 6 = 4`. -/
theorem stdPredSet_succ_eq_union {k : ℕ} (hk : 3 ≤ k) :
    stdPredSet (k + 1) =
      (stdPredSet k).image (2 * ·) ∪
        ((stdPredSet k).filter (fun m => m % 6 = 4)).image (fun m => (m - 1) / 3) := by
  ext n
  simp only [mem_stdPredSet_iff_mem_list, stdPredList, List.mem_flatMap,
    Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨m, hm, hchild⟩
    rw [mem_stdPredChildren_iff] at hchild
    rcases hchild with rfl | ⟨hmod, _, rfl⟩
    · exact Or.inl ⟨m, hm, rfl⟩
    · exact Or.inr ⟨m, ⟨hm, hmod⟩, rfl⟩
  · rintro (⟨m, hm, rfl⟩ | ⟨m, ⟨hm, hmod⟩, rfl⟩)
    · exact ⟨m, hm, (mem_stdPredChildren_iff m (2 * m)).mpr (Or.inl rfl)⟩
    · have hm_ne4 : m ≠ 4 := fun h =>
        four_not_mem_stdPredSet_of_ge_three hk (h ▸ (mem_stdPredSet_iff_mem_list k m).mpr hm)
      have hgt4 : 4 < m := by omega
      exact ⟨m, hm, (mem_stdPredChildren_iff m ((m - 1) / 3)).mpr (Or.inr ⟨hmod, hgt4, rfl⟩)⟩

/-- The even-child and odd-child branches of `stdPredSet (k + 1)` are disjoint. -/
theorem stdPredSet_even_odd_disjoint (k : ℕ) :
    Disjoint ((stdPredSet k).image (2 * ·))
      (((stdPredSet k).filter (fun m => m % 6 = 4)).image (fun m => (m - 1) / 3)) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  rcases Finset.mem_image.mp h1 with ⟨m₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨m₂, hm₂, heq⟩
  have hmod : m₂ % 6 = 4 := (Finset.mem_filter.mp hm₂).2
  omega

/-- Exact cardinality recurrence for `stdPredSet` when `k ≥ 3`. -/
theorem stdPredSet_card_succ {k : ℕ} (hk : 3 ≤ k) :
    (stdPredSet (k + 1)).card =
      (stdPredSet k).card + ((stdPredSet k).filter (fun m => m % 6 = 4)).card := by
  rw [stdPredSet_succ_eq_union hk, Finset.card_union_of_disjoint (stdPredSet_even_odd_disjoint k)]
  have hinj_even : Function.Injective (fun m : ℕ => 2 * m) := fun _ _ h => by dsimp only at h; omega
  have hinj_odd : Set.InjOn (fun m : ℕ => (m - 1) / 3)
      ((stdPredSet k).filter (fun m => m % 6 = 4) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    dsimp only at heq
    have h1 : m₁ % 6 = 4 := (Finset.mem_filter.mp hm₁).2
    have h2 : m₂ % 6 = 4 := (Finset.mem_filter.mp hm₂).2
    omega
  rw [Finset.card_image_of_injective _ hinj_even, Finset.card_image_of_injOn hinj_odd]

/-- Exact weighted-sum identity on `stdPredSet (k + 1)` for `k ≥ 3`. -/
theorem stdPredSet_sum_succ {k : ℕ} (hk : 3 ≤ k) (w : ℕ → ℕ) :
    ∑ n ∈ stdPredSet (k + 1), w n =
      ∑ m ∈ stdPredSet k, (w (2 * m) + if m % 6 = 4 then w ((m - 1) / 3) else 0) := by
  rw [stdPredSet_succ_eq_union hk, Finset.sum_union (stdPredSet_even_odd_disjoint k)]
  have hinj_even : Function.Injective (fun m : ℕ => 2 * m) := fun _ _ h => by dsimp only at h; omega
  have hinj_odd : Set.InjOn (fun m : ℕ => (m - 1) / 3)
      ((stdPredSet k).filter (fun m => m % 6 = 4) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    dsimp only at heq
    have h1 : m₁ % 6 = 4 := (Finset.mem_filter.mp hm₁).2
    have h2 : m₂ % 6 = 4 := (Finset.mem_filter.mp hm₂).2
    omega
  rw [Finset.sum_image (fun _ _ _ _ h => hinj_even h), Finset.sum_image hinj_odd,
    Finset.sum_filter, Finset.sum_add_distrib]

/-- Pure-kernel `rfl` verification of exact OEIS A005186 cardinalities for `k = 0..18`. -/
theorem stdPredSet_card_oeis_A005186 :
    (stdPredSet 0).card = 1 ∧
    (stdPredSet 1).card = 1 ∧
    (stdPredSet 2).card = 1 ∧
    (stdPredSet 3).card = 1 ∧
    (stdPredSet 4).card = 1 ∧
    (stdPredSet 5).card = 2 ∧
    (stdPredSet 6).card = 2 ∧
    (stdPredSet 7).card = 4 ∧
    (stdPredSet 8).card = 4 ∧
    (stdPredSet 9).card = 6 ∧
    (stdPredSet 10).card = 6 ∧
    (stdPredSet 11).card = 8 ∧
    (stdPredSet 12).card = 10 ∧
    (stdPredSet 13).card = 14 ∧
    (stdPredSet 14).card = 18 ∧
    (stdPredSet 15).card = 24 ∧
    (stdPredSet 16).card = 29 ∧
    (stdPredSet 17).card = 36 ∧
    (stdPredSet 18).card = 44 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-!
### Compressed Collatz Predecessor-Tree Fibers (`compPredSet k`)
-/

/-- Direct compressed-Collatz predecessors of `m` excluding `1` (`2 * m`, plus `(2 * m - 1) / 3`
whenever `m % 3 = 2` and `2 < m`). -/
def compPredChildren (m : ℕ) : List ℕ :=
  if m % 3 = 2 ∧ 2 < m then [2 * m, (2 * m - 1) / 3] else [2 * m]

/-- Computable duplicate-free list of all `n ≥ 1` whose first hit of `1` under `compStep`
occurs at step `k`. -/
def compPredList : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => (compPredList k).flatMap compPredChildren

private lemma mem_compPredChildren_iff (m n : ℕ) :
    n ∈ compPredChildren m ↔ n = 2 * m ∨ (m % 3 = 2 ∧ 2 < m ∧ n = (2 * m - 1) / 3) := by
  unfold compPredChildren
  split_ifs with h
  · simp [h]
  · simp only [List.mem_singleton]
    constructor
    · exact Or.inl
    · rintro (rfl | ⟨h1, h2, _⟩)
      · rfl
      · exact (h ⟨h1, h2⟩).elim

private lemma compStep_of_mem_compPredChildren {m n : ℕ} (h : n ∈ compPredChildren m) :
    compStep n = m := by
  rw [mem_compPredChildren_iff] at h
  rcases h with rfl | ⟨hmod, hgt, rfl⟩
  · unfold compStep
    simp only [Nat.mul_mod_right, ↓reduceIte]
    omega
  · have hodd : ((2 * m - 1) / 3) % 2 = 1 := by omega
    unfold compStep
    simp only [show ((2 * m - 1) / 3) % 2 ≠ 0 by omega, ↓reduceIte]
    omega

private lemma ne_one_of_mem_compPredChildren {m n : ℕ} (h : n ∈ compPredChildren m) :
    n ≠ 1 := by
  rw [mem_compPredChildren_iff] at h
  rcases h with rfl | ⟨_, _, rfl⟩ <;> omega

private lemma pos_of_mem_compPredChildren {m n : ℕ} (hm : 0 < m) (h : n ∈ compPredChildren m) :
    0 < n := by
  rw [mem_compPredChildren_iff] at h
  rcases h with rfl | ⟨hmod, hgt, rfl⟩ <;> omega

private lemma compPredChildren_nodup (m : ℕ) : (compPredChildren m).Nodup := by
  unfold compPredChildren
  split_ifs with h
  · rw [List.nodup_cons]
    refine ⟨?_, List.nodup_singleton _⟩
    rw [List.mem_singleton]
    rcases h with ⟨h1, h2⟩
    intro heq
    omega
  · exact List.nodup_singleton _

/-- Every list `compPredList k` is duplicate-free (`List.Nodup`). -/
theorem compPredList_nodup (k : ℕ) : (compPredList k).Nodup := by
  induction k with
  | zero => simp [compPredList]
  | succ k ih =>
    simp only [compPredList]
    rw [List.nodup_flatMap]
    refine ⟨fun m _ => compPredChildren_nodup m, ?_⟩
    exact ih.imp_of_mem fun {m₁ m₂} _ _ hne n hn₁ hn₂ =>
      hne ((compStep_of_mem_compPredChildren hn₁).symm.trans
        (compStep_of_mem_compPredChildren hn₂))

/-- Exact `Finset ℕ` of all `n ≥ 1` whose first hit of `1` under `compStep` occurs at step `k`. -/
def compPredSet (k : ℕ) : Finset ℕ :=
  ⟨Multiset.ofList (compPredList k), compPredList_nodup k⟩

theorem mem_compPredSet_iff_mem_list (k n : ℕ) : n ∈ compPredSet k ↔ n ∈ compPredList k :=
  Iff.rfl

theorem compPredSet_card_eq_length (k : ℕ) : (compPredSet k).card = (compPredList k).length :=
  rfl

theorem pos_of_mem_compPredSet {k n : ℕ} (hn : n ∈ compPredSet k) : 0 < n := by
  rw [mem_compPredSet_iff_mem_list] at hn
  induction k generalizing n with
  | zero =>
    simp only [compPredList, List.mem_singleton] at hn
    omega
  | succ k ih =>
    simp only [compPredList, List.mem_flatMap] at hn
    rcases hn with ⟨m, hm, hchild⟩
    exact pos_of_mem_compPredChildren (ih hm) hchild

/-- Exact characterization of `compPredSet k`: `n ∈ compPredSet k` if and only if
`compIter k n = 1` and `compIter j n ≠ 1` for all `j < k`. -/
theorem mem_compPredSet_iff (k n : ℕ) :
    n ∈ compPredSet k ↔ compIter k n = 1 ∧ ∀ j < k, compIter j n ≠ 1 := by
  rw [mem_compPredSet_iff_mem_list]
  induction k generalizing n with
  | zero =>
    simp [compPredList, compIter]
  | succ k ih =>
    simp only [compPredList, List.mem_flatMap]
    constructor
    · rintro ⟨m, hm, hchild⟩
      have ⟨hm_hit, hm_min⟩ := (ih m).mp hm
      have hstep : compStep n = m := compStep_of_mem_compPredChildren hchild
      refine ⟨by rw [compIter, Function.iterate_succ_apply, hstep]; exact hm_hit, ?_⟩
      intro j hj
      cases j with
      | zero =>
        simpa [compIter] using ne_one_of_mem_compPredChildren hchild
      | succ j' =>
        rw [compIter, Function.iterate_succ_apply, hstep]
        exact hm_min j' (by omega)
    · rintro ⟨hhit, hmin⟩
      have hn_ne1 : n ≠ 1 := by simpa [compIter] using hmin 0 (Nat.zero_lt_succ k)
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        have hzero : ∀ t, compIter t 0 = 0 := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht => rw [compIter, Function.iterate_succ_apply', ← compIter, iht]; rfl
        rw [hzero] at hhit
        omega
      refine ⟨compStep n, ?_, ?_⟩
      · rw [ih]
        refine ⟨by rwa [compIter, ← Function.iterate_succ_apply], ?_⟩
        intro j hj
        rw [compIter, ← Function.iterate_succ_apply]
        exact hmin (j + 1) (by omega)
      · rw [mem_compPredChildren_iff]
        by_cases heven : n % 2 = 0
        · left
          unfold compStep
          simp only [heven, ↓reduceIte]
          omega
        · right
          unfold compStep
          simp only [heven, ↓reduceIte]
          omega

/-- Distinct compressed predecessor fibers `compPredSet k₁` and `compPredSet k₂` are disjoint. -/
theorem compPredSet_disjoint {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (compPredSet k₁) (compPredSet k₂) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  have ⟨hh1, hm1⟩ := (mem_compPredSet_iff k₁ n).mp h1
  have ⟨hh2, hm2⟩ := (mem_compPredSet_iff k₂ n).mp h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hm2 k₁ hlt hh1
  · exact hm1 k₂ hgt hh2

/-- Exact exhaustion of `CompReachesOne` by the compressed predecessor fibers `compPredSet k`. -/
theorem compReachesOne_iff_exists_mem_compPredSet (n : ℕ) :
    CompReachesOne n ↔ ∃ k : ℕ, n ∈ compPredSet k := by
  classical
  constructor
  · intro hr
    exact ⟨Nat.find hr, (mem_compPredSet_iff _ _).mpr
      ⟨Nat.find_spec hr, fun j hj => Nat.find_min hr hj⟩⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, ((mem_compPredSet_iff k n).mp hk).1⟩

theorem two_mem_compPredSet_one : 2 ∈ compPredSet 1 := by
  decide

theorem two_not_mem_compPredSet_of_ge_two {k : ℕ} (hk : 2 ≤ k) : 2 ∉ compPredSet k := by
  intro h2
  exact Finset.disjoint_left.mp (compPredSet_disjoint (show 1 ≠ k by omega)) two_mem_compPredSet_one h2

/-- Exact disjoint-union branching recurrence for `compPredSet (k + 1)` when `k ≥ 2`. -/
theorem compPredSet_succ_eq_union {k : ℕ} (hk : 2 ≤ k) :
    compPredSet (k + 1) =
      (compPredSet k).image (2 * ·) ∪
        ((compPredSet k).filter (fun m => m % 3 = 2)).image (fun m => (2 * m - 1) / 3) := by
  ext n
  simp only [mem_compPredSet_iff_mem_list, compPredList, List.mem_flatMap,
    Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨m, hm, hchild⟩
    rw [mem_compPredChildren_iff] at hchild
    rcases hchild with rfl | ⟨hmod, _, rfl⟩
    · exact Or.inl ⟨m, hm, rfl⟩
    · exact Or.inr ⟨m, ⟨hm, hmod⟩, rfl⟩
  · rintro (⟨m, hm, rfl⟩ | ⟨m, ⟨hm, hmod⟩, rfl⟩)
    · exact ⟨m, hm, (mem_compPredChildren_iff m (2 * m)).mpr (Or.inl rfl)⟩
    · have hm_ne2 : m ≠ 2 := fun h =>
        two_not_mem_compPredSet_of_ge_two hk (h ▸ (mem_compPredSet_iff_mem_list k m).mpr hm)
      have hgt2 : 2 < m := by omega
      exact ⟨m, hm, (mem_compPredChildren_iff m ((2 * m - 1) / 3)).mpr (Or.inr ⟨hmod, hgt2, rfl⟩)⟩

/-- The even-child and odd-child branches of `compPredSet (k + 1)` are disjoint. -/
theorem compPredSet_even_odd_disjoint (k : ℕ) :
    Disjoint ((compPredSet k).image (2 * ·))
      (((compPredSet k).filter (fun m => m % 3 = 2)).image (fun m => (2 * m - 1) / 3)) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  rcases Finset.mem_image.mp h1 with ⟨m₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨m₂, hm₂, heq⟩
  have hmod : m₂ % 3 = 2 := (Finset.mem_filter.mp hm₂).2
  omega

/-- Exact cardinality recurrence for `compPredSet` when `k ≥ 2`. -/
theorem compPredSet_card_succ {k : ℕ} (hk : 2 ≤ k) :
    (compPredSet (k + 1)).card =
      (compPredSet k).card + ((compPredSet k).filter (fun m => m % 3 = 2)).card := by
  rw [compPredSet_succ_eq_union hk, Finset.card_union_of_disjoint (compPredSet_even_odd_disjoint k)]
  have hinj_even : Function.Injective (fun m : ℕ => 2 * m) := fun _ _ h => by dsimp only at h; omega
  have hinj_odd : Set.InjOn (fun m : ℕ => (2 * m - 1) / 3)
      ((compPredSet k).filter (fun m => m % 3 = 2) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    dsimp only at heq
    have h1 : m₁ % 3 = 2 := (Finset.mem_filter.mp hm₁).2
    have h2 : m₂ % 3 = 2 := (Finset.mem_filter.mp hm₂).2
    omega
  rw [Finset.card_image_of_injective _ hinj_even, Finset.card_image_of_injOn hinj_odd]

/-- Exact weighted-sum identity on `compPredSet (k + 1)` for `k ≥ 2`. -/
theorem compPredSet_sum_succ {k : ℕ} (hk : 2 ≤ k) (w : ℕ → ℕ) :
    ∑ n ∈ compPredSet (k + 1), w n =
      ∑ m ∈ compPredSet k, (w (2 * m) + if m % 3 = 2 then w ((2 * m - 1) / 3) else 0) := by
  rw [compPredSet_succ_eq_union hk, Finset.sum_union (compPredSet_even_odd_disjoint k)]
  have hinj_even : Function.Injective (fun m : ℕ => 2 * m) := fun _ _ h => by dsimp only at h; omega
  have hinj_odd : Set.InjOn (fun m : ℕ => (2 * m - 1) / 3)
      ((compPredSet k).filter (fun m => m % 3 = 2) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    dsimp only at heq
    have h1 : m₁ % 3 = 2 := (Finset.mem_filter.mp hm₁).2
    have h2 : m₂ % 3 = 2 := (Finset.mem_filter.mp hm₂).2
    omega
  rw [Finset.sum_image (fun _ _ _ _ h => hinj_even h), Finset.sum_image hinj_odd,
    Finset.sum_filter, Finset.sum_add_distrib]

/-- Pure-kernel `rfl` verification of exact compressed predecessor fiber sizes for `k = 0..16`. -/
theorem compPredSet_card_exact_0_16 :
    (compPredSet 0).card = 1 ∧
    (compPredSet 1).card = 1 ∧
    (compPredSet 2).card = 1 ∧
    (compPredSet 3).card = 1 ∧
    (compPredSet 4).card = 2 ∧
    (compPredSet 5).card = 3 ∧
    (compPredSet 6).card = 4 ∧
    (compPredSet 7).card = 5 ∧
    (compPredSet 8).card = 6 ∧
    (compPredSet 9).card = 8 ∧
    (compPredSet 10).card = 12 ∧
    (compPredSet 11).card = 18 ∧
    (compPredSet 12).card = 24 ∧
    (compPredSet 13).card = 31 ∧
    (compPredSet 14).card = 39 ∧
    (compPredSet 15).card = 50 ∧
    (compPredSet 16).card = 68 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Part1PredecessorFibers

/-!
## Part 2: Sharp Upper Bounds — Exact Fibonacci & Tighter `mod 54` / `mod 27` Perron Bounds
-/

section Part2UpperBounds

/-- Exact Fibonacci recurrence inequality for `stdPredSet`: for all `k ≥ 2`,
`(stdPredSet (k + 2)).card ≤ (stdPredSet (k + 1)).card + (stdPredSet k).card`,
because every branching node `m ≡ 4 (mod 6)` is even and therefore has a unique parent `m / 2`
in `stdPredSet k`. -/
theorem stdPredSet_card_fib_recurrence {k : ℕ} (hk : 2 ≤ k) :
    (stdPredSet (k + 2)).card ≤ (stdPredSet (k + 1)).card + (stdPredSet k).card := by
  have hsucc := stdPredSet_card_succ (k := k + 1) (by omega)
  rw [hsucc]
  apply Nat.add_le_add_left
  have hinj : Set.InjOn (fun m : ℕ => m / 2)
      ((stdPredSet (k + 1)).filter (fun m => m % 6 = 4) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    dsimp only at heq
    have h1 : m₁ % 6 = 4 := (Finset.mem_filter.mp hm₁).2
    have h2 : m₂ % 6 = 4 := (Finset.mem_filter.mp hm₂).2
    omega
  have hsub : ((stdPredSet (k + 1)).filter (fun m => m % 6 = 4)).image (fun m => m / 2) ⊆
      stdPredSet k := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
    have hm_mem : m ∈ stdPredSet (k + 1) := (Finset.mem_filter.mp hm).1
    have hm_mod : m % 6 = 4 := (Finset.mem_filter.mp hm).2
    have ⟨hhit, hmin⟩ := (mem_stdPredSet_iff (k + 1) m).mp hm_mem
    have hstep : collatzStep m = m / 2 := collatzStep_even (by omega)
    rw [mem_stdPredSet_iff]
    refine ⟨?_, ?_⟩
    · rw [← hstep, ← collatzIter_succ]
      exact hhit
    · intro j hj
      rw [← hstep, ← collatzIter_succ]
      exact hmin (j + 1) (by omega)
  calc ((stdPredSet (k + 1)).filter (fun m => m % 6 = 4)).card
      = (((stdPredSet (k + 1)).filter (fun m => m % 6 = 4)).image (fun m => m / 2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (stdPredSet k).card := Finset.card_le_card hsub

/-- Exact Fibonacci upper bound on OEIS A005186: `(stdPredSet k).card ≤ Nat.fib k` for all
`k ≥ 1`. -/
theorem stdPredSet_card_le_fib (k : ℕ) (hk : 1 ≤ k) :
    (stdPredSet k).card ≤ Nat.fib k := by
  by_cases hk1 : k = 1
  · subst hk1; decide
  · suffices h : ∀ n : ℕ, (stdPredSet (n + 2)).card ≤ Nat.fib (n + 2) ∧
        (stdPredSet (n + 3)).card ≤ Nat.fib (n + 3) by
      have hk' : k = (k - 2) + 2 := by omega
      rw [hk']
      exact (h (k - 2)).1
    intro n
    induction n with
    | zero =>
      constructor <;> decide
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : (stdPredSet (n + 2 + 2)).card ≤
          (stdPredSet (n + 2 + 1)).card + (stdPredSet (n + 2)).card :=
        stdPredSet_card_fib_recurrence (k := n + 2) (by omega)
      have hfib : Nat.fib (n + 2 + 2) = Nat.fib (n + 2) + Nat.fib (n + 2 + 1) := Nat.fib_add_two
      have h1 : n + 1 + 3 = n + 2 + 2 := by omega
      have h2 : n + 2 + 1 = n + 3 := by omega
      rw [h1, hfib]
      rw [h2] at hrec ⊢
      omega

/-- `mod 54` Perron upper-bound weight vector proving growth base `≤ 9 / 7 ≈ 1.2857`
(strictly tighter than both `φ ≈ 1.618` and `4 / 3 ≈ 1.333`). -/
def stdUpperWeight54 (r : Fin 54) : ℕ :=
  #[20, 1737, 2228, 20, 2858, 1474, 20, 1065, 1791,
    20, 1891, 2091, 20, 1693, 1366, 20, 2298, 2292,
    20, 1630, 2406, 20, 2682, 1283, 20, 1000, 2172,
    20, 1753, 2228, 20, 1397, 1474, 20, 2940, 1791,
    20, 1875, 2091, 20, 3086, 1366, 20, 1149, 2292,
    20, 1646, 2406, 20, 1787, 1283, 20, 2787, 2172].getD r.1 0

private lemma stdUpperWeight54_min : ∀ r : Fin 54, 20 ≤ stdUpperWeight54 r := by
  decide

private lemma stdUpperWeight54_step :
    ∀ (r : Fin 54) (q : Fin 3),
      7 * (stdUpperWeight54 ⟨(2 * r.1) % 54, Nat.mod_lt _ (by decide)⟩ +
        if r.1 % 6 = 4 then
          stdUpperWeight54 ⟨((r.1 - 1) / 3 + 18 * q.1) % 54, Nat.mod_lt _ (by decide)⟩
        else 0) ≤ 9 * stdUpperWeight54 r := by
  decide

private lemma nat_mod54_odd_child {m : ℕ} (hm : m % 6 = 4) :
    ((m - 1) / 3) % 54 = ((m % 54 - 1) / 3 + 18 * ((m / 54) % 3)) % 54 := by
  omega

/-- Strictly tighter `mod 54` exponential upper bound on OEIS A005186:
for all `k : ℕ`, `((stdPredSet k).card : ℝ) ≤ 43 * (9 / 7 : ℝ) ^ k`
(with base `9 / 7 ≈ 1.2857 < 4 / 3 < 3 / 2 < φ`). -/
theorem stdPredSet_card_upper_mod54 (k : ℕ) :
    ((stdPredSet k).card : ℝ) ≤ 43 * (9 / 7 : ℝ) ^ k := by
  let w : ℕ → ℕ := fun m => stdUpperWeight54 ⟨m % 54, Nat.mod_lt _ (by decide)⟩
  let Φ : ℕ → ℕ := fun j => ∑ m ∈ stdPredSet j, w m
  have hstep : ∀ j ≥ 3, 7 * Φ (j + 1) ≤ 9 * Φ j := by
    intro j hj
    dsimp [Φ]
    rw [stdPredSet_sum_succ hj w, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    set r : Fin 54 := ⟨m % 54, Nat.mod_lt _ (by decide)⟩
    set q : Fin 3 := ⟨(m / 54) % 3, Nat.mod_lt _ (by decide)⟩
    have h2 : w (2 * m) = stdUpperWeight54 ⟨(2 * r.1) % 54, Nat.mod_lt _ (by decide)⟩ := by
      dsimp [w, r]
      congr 1
      ext
      dsimp only
      omega
    have hmod6 : m % 6 = 4 ↔ r.1 % 6 = 4 := by dsimp [r]; omega
    have hbranch : (if m % 6 = 4 then w ((m - 1) / 3) else 0) =
        if r.1 % 6 = 4 then
          stdUpperWeight54 ⟨((r.1 - 1) / 3 + 18 * q.1) % 54, Nat.mod_lt _ (by decide)⟩
        else 0 := by
      by_cases hm6 : m % 6 = 4
      · have hr6 : r.1 % 6 = 4 := hmod6.mp hm6
        simp only [hm6, hr6, ↓reduceIte]
        dsimp [w, r, q]
        congr 1
        ext
        exact nat_mod54_odd_child hm6
      · have hr6 : r.1 % 6 ≠ 4 := fun h => hm6 (hmod6.mpr h)
        simp [hm6, hr6]
    rw [h2, hbranch]
    exact stdUpperWeight54_step r q
  have hpow : ∀ t : ℕ, (Φ (t + 3) : ℝ) ≤ (Φ 3 : ℝ) * (9 / 7 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h7 : (7 : ℝ) * (Φ (t + 4) : ℝ) ≤ (9 : ℝ) * (Φ (t + 3) : ℝ) := by
        exact_mod_cast hstep (t + 3) (by omega)
      have hdiv : (Φ (t + 4) : ℝ) ≤ (9 / 7 : ℝ) * (Φ (t + 3) : ℝ) := by linarith
      calc (Φ (t + 4) : ℝ)
          ≤ (9 / 7 : ℝ) * (Φ (t + 3) : ℝ) := hdiv
        _ ≤ (9 / 7 : ℝ) * ((Φ 3 : ℝ) * (9 / 7 : ℝ) ^ t) := by
            exact mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (Φ 3 : ℝ) * (9 / 7 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
  have hΦ3 : Φ 3 = 1791 := rfl
  by_cases hk : k < 3
  · have hcard : (stdPredSet k).card = 1 := by
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    rw [hcard]
    have hpow1 : (1 : ℝ) ≤ (9 / 7 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast
    linarith
  · have hge : 3 ≤ k := by omega
    have hcard_le : 20 * (stdPredSet k).card ≤ Φ k := by
      calc 20 * (stdPredSet k).card
          = ∑ _m ∈ stdPredSet k, 20 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ m ∈ stdPredSet k, w m := Finset.sum_le_sum fun m _ =>
            stdUpperWeight54_min ⟨m % 54, Nat.mod_lt _ (by decide)⟩
    have hcard_real : (20 : ℝ) * ((stdPredSet k).card : ℝ) ≤ (Φ k : ℝ) := by
      exact_mod_cast hcard_le
    have hbound := hpow (k - 3)
    rw [Nat.sub_add_cancel hge, hΦ3] at hbound
    have hpow_split : (9 / 7 : ℝ) ^ k = (9 / 7 : ℝ) ^ (k - 3) * (9 / 7 : ℝ) ^ 3 := by
      rw [← pow_add, Nat.sub_add_cancel hge]
    have hpos_pow : 0 ≤ (9 / 7 : ℝ) ^ (k - 3) := by positivity
    rw [hpow_split]
    have hconst : (1791 : ℝ) / 20 ≤ 43 * (9 / 7 : ℝ) ^ 3 := by norm_num
    calc ((stdPredSet k).card : ℝ)
        ≤ (1791 : ℝ) / 20 * (9 / 7 : ℝ) ^ (k - 3) := by linarith
      _ ≤ (43 * (9 / 7 : ℝ) ^ 3) * (9 / 7 : ℝ) ^ (k - 3) :=
          mul_le_mul_of_nonneg_right hconst hpos_pow
      _ = 43 * ((9 / 7 : ℝ) ^ (k - 3) * (9 / 7 : ℝ) ^ 3) := by ring

/-- `mod 27` Perron upper-bound weight vector for `compPredSet` proving growth base `≤ 7 / 5`. -/
def compUpperWeight27 (r : Fin 27) : ℕ :=
  #[50, 1000, 1383, 50, 774, 859, 50, 549, 1071,
    50, 1138, 1252, 50, 1065, 760, 50, 621, 1535,
    50, 906, 1573, 50, 1110, 691, 50, 500, 1472].getD r.1 0

private lemma compUpperWeight27_min : ∀ r : Fin 27, 50 ≤ compUpperWeight27 r := by
  decide

private lemma compUpperWeight27_step :
    ∀ (r : Fin 27) (q : Fin 3),
      5 * (compUpperWeight27 ⟨(2 * r.1) % 27, Nat.mod_lt _ (by decide)⟩ +
        if r.1 % 3 = 2 then
          compUpperWeight27 ⟨((2 * r.1 - 1) / 3 + 9 * q.1) % 27, Nat.mod_lt _ (by decide)⟩
        else 0) ≤ 7 * compUpperWeight27 r := by
  decide

private lemma nat_mod27_odd_child {m : ℕ} (hm : m % 3 = 2) :
    ((2 * m - 1) / 3) % 27 = ((2 * (m % 27) - 1) / 3 + 9 * ((2 * (m / 27)) % 3)) % 27 := by
  omega

/-- `mod 27` exponential upper bound on compressed predecessor fibers:
`((compPredSet k).card : ℝ) ≤ 8 * (7 / 5 : ℝ) ^ k` for all `k : ℕ`. -/
theorem compPredSet_card_upper_mod27 (k : ℕ) :
    ((compPredSet k).card : ℝ) ≤ 8 * (7 / 5 : ℝ) ^ k := by
  let w : ℕ → ℕ := fun m => compUpperWeight27 ⟨m % 27, Nat.mod_lt _ (by decide)⟩
  let Φ : ℕ → ℕ := fun j => ∑ m ∈ compPredSet j, w m
  have hstep : ∀ j ≥ 2, 5 * Φ (j + 1) ≤ 7 * Φ j := by
    intro j hj
    dsimp [Φ]
    rw [compPredSet_sum_succ hj w, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    set r : Fin 27 := ⟨m % 27, Nat.mod_lt _ (by decide)⟩
    set q : Fin 3 := ⟨(2 * (m / 27)) % 3, Nat.mod_lt _ (by decide)⟩
    have h2 : w (2 * m) = compUpperWeight27 ⟨(2 * r.1) % 27, Nat.mod_lt _ (by decide)⟩ := by
      dsimp [w, r]
      congr 1
      ext
      dsimp only
      omega
    have hmod3 : m % 3 = 2 ↔ r.1 % 3 = 2 := by dsimp [r]; omega
    have hbranch : (if m % 3 = 2 then w ((2 * m - 1) / 3) else 0) =
        if r.1 % 3 = 2 then
          compUpperWeight27 ⟨((2 * r.1 - 1) / 3 + 9 * q.1) % 27, Nat.mod_lt _ (by decide)⟩
        else 0 := by
      by_cases hm3 : m % 3 = 2
      · have hr3 : r.1 % 3 = 2 := hmod3.mp hm3
        simp only [hm3, hr3, ↓reduceIte]
        dsimp [w, r, q]
        congr 1
        ext
        exact nat_mod27_odd_child hm3
      · have hr3 : r.1 % 3 ≠ 2 := fun h => hm3 (hmod3.mpr h)
        simp [hm3, hr3]
    rw [h2, hbranch]
    exact compUpperWeight27_step r q
  have hpow : ∀ t : ℕ, (Φ (t + 2) : ℝ) ≤ (Φ 2 : ℝ) * (7 / 5 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h5 : (5 : ℝ) * (Φ (t + 3) : ℝ) ≤ (7 : ℝ) * (Φ (t + 2) : ℝ) := by
        exact_mod_cast hstep (t + 2) (by omega)
      have hdiv : (Φ (t + 3) : ℝ) ≤ (7 / 5 : ℝ) * (Φ (t + 2) : ℝ) := by linarith
      calc (Φ (t + 3) : ℝ)
          ≤ (7 / 5 : ℝ) * (Φ (t + 2) : ℝ) := hdiv
        _ ≤ (7 / 5 : ℝ) * ((Φ 2 : ℝ) * (7 / 5 : ℝ) ^ t) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (Φ 2 : ℝ) * (7 / 5 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
  have hΦ2 : Φ 2 = 774 := rfl
  by_cases hk : k < 2
  · have hcard : (compPredSet k).card = 1 := by
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [hcard]
    have hpow1 : (1 : ℝ) ≤ (7 / 5 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast
    linarith
  · have hge : 2 ≤ k := by omega
    have hcard_le : 50 * (compPredSet k).card ≤ Φ k := by
      calc 50 * (compPredSet k).card
          = ∑ _m ∈ compPredSet k, 50 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ m ∈ compPredSet k, w m := Finset.sum_le_sum fun m _ =>
            compUpperWeight27_min ⟨m % 27, Nat.mod_lt _ (by decide)⟩
    have hcard_real : (50 : ℝ) * ((compPredSet k).card : ℝ) ≤ (Φ k : ℝ) := by
      exact_mod_cast hcard_le
    have hbound := hpow (k - 2)
    rw [Nat.sub_add_cancel hge, hΦ2] at hbound
    have hpow_split : (7 / 5 : ℝ) ^ k = (7 / 5 : ℝ) ^ (k - 2) * (7 / 5 : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hge]
    have hpos_pow : 0 ≤ (7 / 5 : ℝ) ^ (k - 2) := by positivity
    rw [hpow_split]
    have hconst : (774 : ℝ) / 50 ≤ 8 * (7 / 5 : ℝ) ^ 2 := by norm_num
    calc ((compPredSet k).card : ℝ)
        ≤ (774 : ℝ) / 50 * (7 / 5 : ℝ) ^ (k - 2) := by linarith
      _ ≤ (8 * (7 / 5 : ℝ) ^ 2) * (7 / 5 : ℝ) ^ (k - 2) :=
          mul_le_mul_of_nonneg_right hconst hpos_pow
      _ = 8 * ((7 / 5 : ℝ) ^ (k - 2) * (7 / 5 : ℝ) ^ 2) := by ring

end Part2UpperBounds

/-!
## Part 3: Sharp Exponential Lower Bounds, Cumulative Tree Growth, & `0 mod 3` Leaf Chains
-/

section Part3LowerBounds

/-- `mod 54` Perron lower-bound weight vector (vanishing on `0 mod 3`, positive on `3 ∤ r`),
proving alive-node and total-fiber growth base `≥ 5 / 4 = 1.25`. -/
def stdLowerWeight54 (r : Fin 54) : ℕ :=
  #[0, 1617, 2024, 0, 2534, 1264, 0, 1031, 1605,
    0, 1582, 1962, 0, 1456, 1291, 0, 2009, 2076,
    0, 1567, 1981, 0, 2457, 1252, 0, 1000, 1823,
    0, 1617, 2024, 0, 1282, 1264, 0, 2599, 1605,
    0, 1582, 1962, 0, 2480, 1291, 0, 1009, 2076,
    0, 1567, 1981, 0, 1658, 1252, 0, 2282, 1823].getD r.1 0

private lemma stdLowerWeight54_max : ∀ r : Fin 54, stdLowerWeight54 r ≤ 2599 := by
  decide

private lemma stdLowerWeight54_zero_of_mod3 :
    ∀ r : Fin 54, r.1 % 3 = 0 → stdLowerWeight54 r = 0 := by
  decide

private lemma stdLowerWeight54_step :
    ∀ (r : Fin 54) (q : Fin 3),
      5 * stdLowerWeight54 r ≤
        4 * (stdLowerWeight54 ⟨(2 * r.1) % 54, Nat.mod_lt _ (by decide)⟩ +
          if r.1 % 6 = 4 then
            stdLowerWeight54 ⟨((r.1 - 1) / 3 + 18 * q.1) % 54, Nat.mod_lt _ (by decide)⟩
          else 0) := by
  decide

/-- Sharp `mod 54` exponential lower bound on alive (`3 ∤ m`) nodes in `stdPredSet k`:
`(1 / 4 : ℝ) * (5 / 4 : ℝ) ^ k ≤ (((stdPredSet k).filter (fun m => m % 3 ≠ 0)).card : ℝ)`
for EVERY `k : ℕ`. -/
theorem stdPredSet_alive_card_lower (k : ℕ) :
    (1 / 4 : ℝ) * (5 / 4 : ℝ) ^ k ≤
      (((stdPredSet k).filter (fun m => m % 3 ≠ 0)).card : ℝ) := by
  let w : ℕ → ℕ := fun m => stdLowerWeight54 ⟨m % 54, Nat.mod_lt _ (by decide)⟩
  let Φ : ℕ → ℕ := fun j => ∑ m ∈ stdPredSet j, w m
  have hstep : ∀ j ≥ 3, 5 * Φ j ≤ 4 * Φ (j + 1) := by
    intro j hj
    dsimp [Φ]
    rw [stdPredSet_sum_succ hj w, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    set r : Fin 54 := ⟨m % 54, Nat.mod_lt _ (by decide)⟩
    set q : Fin 3 := ⟨(m / 54) % 3, Nat.mod_lt _ (by decide)⟩
    have h2 : w (2 * m) = stdLowerWeight54 ⟨(2 * r.1) % 54, Nat.mod_lt _ (by decide)⟩ := by
      dsimp [w, r]
      congr 1
      ext
      dsimp only
      omega
    have hmod6 : m % 6 = 4 ↔ r.1 % 6 = 4 := by dsimp [r]; omega
    have hbranch : (if m % 6 = 4 then w ((m - 1) / 3) else 0) =
        if r.1 % 6 = 4 then
          stdLowerWeight54 ⟨((r.1 - 1) / 3 + 18 * q.1) % 54, Nat.mod_lt _ (by decide)⟩
        else 0 := by
      by_cases hm6 : m % 6 = 4
      · have hr6 : r.1 % 6 = 4 := hmod6.mp hm6
        simp only [hm6, hr6, ↓reduceIte]
        dsimp [w, r, q]
        congr 1
        ext
        exact nat_mod54_odd_child hm6
      · have hr6 : r.1 % 6 ≠ 4 := fun h => hm6 (hmod6.mpr h)
        simp [hm6, hr6]
    rw [h2, hbranch]
    exact stdLowerWeight54_step r q
  have hpow : ∀ t : ℕ, (Φ 3 : ℝ) * (5 / 4 : ℝ) ^ t ≤ (Φ (t + 3) : ℝ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h5 : (5 : ℝ) * (Φ (t + 3) : ℝ) ≤ (4 : ℝ) * (Φ (t + 4) : ℝ) := by
        exact_mod_cast hstep (t + 3) (by omega)
      have hdiv : (5 / 4 : ℝ) * (Φ (t + 3) : ℝ) ≤ (Φ (t + 4) : ℝ) := by linarith
      calc (Φ 3 : ℝ) * (5 / 4 : ℝ) ^ (t + 1)
          = (5 / 4 : ℝ) * ((Φ 3 : ℝ) * (5 / 4 : ℝ) ^ t) := by rw [pow_succ]; ring
        _ ≤ (5 / 4 : ℝ) * (Φ (t + 3) : ℝ) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ (Φ (t + 4) : ℝ) := hdiv
  have hΦ3 : Φ 3 = 1605 := rfl
  by_cases hk : k < 3
  · match k, hk with
    | 0, _ =>
      have hcard : ((stdPredSet 0).filter (fun m => m % 3 ≠ 0)).card = 1 := by decide
      rw [hcard]; norm_num
    | 1, _ =>
      have hcard : ((stdPredSet 1).filter (fun m => m % 3 ≠ 0)).card = 1 := by decide
      rw [hcard]; norm_num
    | 2, _ =>
      have hcard : ((stdPredSet 2).filter (fun m => m % 3 ≠ 0)).card = 1 := by decide
      rw [hcard]; norm_num
  · have hge : 3 ≤ k := by omega
    have hΦ_le : Φ k ≤ 2599 * ((stdPredSet k).filter (fun m => m % 3 ≠ 0)).card := by
      calc Φ k
          = ∑ m ∈ stdPredSet k, if m % 3 ≠ 0 then w m else 0 := by
            apply Finset.sum_congr rfl
            intro m _
            by_cases h3 : m % 3 = 0
            · simp only [h3, ne_eq, not_true_eq_false, ↓reduceIte]
              exact stdLowerWeight54_zero_of_mod3 ⟨m % 54, Nat.mod_lt _ (by decide)⟩
                (by dsimp only; omega)
            · simp [h3]
        _ = ∑ m ∈ (stdPredSet k).filter (fun m => m % 3 ≠ 0), w m := (Finset.sum_filter _ _).symm
        _ ≤ ∑ _m ∈ (stdPredSet k).filter (fun m => m % 3 ≠ 0), 2599 :=
            Finset.sum_le_sum fun m _ => stdLowerWeight54_max ⟨m % 54, Nat.mod_lt _ (by decide)⟩
        _ = 2599 * ((stdPredSet k).filter (fun m => m % 3 ≠ 0)).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hΦ_real : (Φ k : ℝ) ≤ 2599 * (((stdPredSet k).filter (fun m => m % 3 ≠ 0)).card : ℝ) := by
      exact_mod_cast hΦ_le
    have hbound := hpow (k - 3)
    rw [Nat.sub_add_cancel hge, hΦ3] at hbound
    have hpow_split : (5 / 4 : ℝ) ^ k = (5 / 4 : ℝ) ^ (k - 3) * (5 / 4 : ℝ) ^ 3 := by
      rw [← pow_add, Nat.sub_add_cancel hge]
    have hpos_pow : 0 ≤ (5 / 4 : ℝ) ^ (k - 3) := by positivity
    have hconst : (1 / 4 : ℝ) * (5 / 4 : ℝ) ^ 3 ≤ (1605 : ℝ) / 2599 := by norm_num
    rw [hpow_split]
    calc (1 / 4 : ℝ) * ((5 / 4 : ℝ) ^ (k - 3) * (5 / 4 : ℝ) ^ 3)
        = ((1 / 4 : ℝ) * (5 / 4 : ℝ) ^ 3) * (5 / 4 : ℝ) ^ (k - 3) := by ring
      _ ≤ ((1605 : ℝ) / 2599) * (5 / 4 : ℝ) ^ (k - 3) :=
          mul_le_mul_of_nonneg_right hconst hpos_pow
      _ ≤ (((stdPredSet k).filter (fun m => m % 3 ≠ 0)).card : ℝ) := by linarith

/-- **Sharp Exponential Lower Bound on OEIS A005186 (`stdPredSet k`)**:
`(1 / 4 : ℝ) * (5 / 4 : ℝ) ^ k ≤ ((stdPredSet k).card : ℝ)` for every `k : ℕ`
(improving Wirsching/Lagarias exponential growth cleanly past `5 / 4 = 1.25`). -/
theorem stdPredSet_card_lower (k : ℕ) :
    (1 / 4 : ℝ) * (5 / 4 : ℝ) ^ k ≤ ((stdPredSet k).card : ℝ) := by
  have hle : ((stdPredSet k).filter (fun m => m % 3 ≠ 0)).card ≤ (stdPredSet k).card :=
    Finset.card_filter_le _ _
  have hle_real : (((stdPredSet k).filter (fun m => m % 3 ≠ 0)).card : ℝ) ≤
      ((stdPredSet k).card : ℝ) := by exact_mod_cast hle
  exact le_trans (stdPredSet_alive_card_lower k) hle_real

/-- Cumulative standard predecessor tree up to depth `K`: all `n ≥ 1` with `totalStoppingTime n ≤ K`. -/
def stdPredCumulative (K : ℕ) : Finset ℕ :=
  (Finset.range (K + 1)).biUnion stdPredSet

theorem mem_stdPredCumulative_iff (K n : ℕ) :
    n ∈ stdPredCumulative K ↔ ∃ k ≤ K, collatzIter k n = 1 := by
  simp only [stdPredCumulative, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, hk, hn⟩
    exact ⟨k, hk, ((mem_stdPredSet_iff k n).mp hn).1⟩
  · rintro ⟨k, hk, hhit⟩
    have hr : ReachesOne n := ⟨k, hhit⟩
    refine ⟨totalStoppingTime n, ?_, (mem_stdPredSet_iff_totalStoppingTime _ _).mpr ⟨hr, rfl⟩⟩
    unfold totalStoppingTime
    rw [dite_eq_left hr]
    exact le_trans (Nat.find_min' hr hhit) hk

theorem stdPredCumulative_card_eq_sum (K : ℕ) :
    (stdPredCumulative K).card = ∑ k ∈ Finset.range (K + 1), (stdPredSet k).card := by
  unfold stdPredCumulative
  rw [Finset.card_biUnion]
  intro a _ b _ hne
  exact stdPredSet_disjoint hne

/-- Cumulative standard predecessor tree exponential lower bound:
`(1 / 4 : ℝ) * (5 / 4 : ℝ) ^ K ≤ ((stdPredCumulative K).card : ℝ)` for all `K : ℕ`. -/
theorem stdPredCumulative_card_lower (K : ℕ) :
    (1 / 4 : ℝ) * (5 / 4 : ℝ) ^ K ≤ ((stdPredCumulative K).card : ℝ) := by
  have hsub : stdPredSet K ⊆ stdPredCumulative K := by
    intro n hn
    exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_range.mpr (Nat.lt_succ_self K), hn⟩
  have hle : ((stdPredSet K).card : ℝ) ≤ ((stdPredCumulative K).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans (stdPredSet_card_lower K) hle

/-!
### Exact `7`-Step Injection into `0 mod 3` Leaf Chains & Exponential Leaf-Chain Growth
-/

/-- Number of doublings `j ≤ 6` sending any `m` with `3 ∤ m` into the residue class `10 (mod 18)`. -/
def shiftToTenMod18 (m : ℕ) : ℕ :=
  #[0, 6, 5, 0, 4, 1, 0, 2, 3, 0, 0, 5, 0, 4, 1, 0, 2, 3].getD (m % 18) 0

private lemma shiftToTenMod18_le_six (m : ℕ) : shiftToTenMod18 m ≤ 6 := by
  have h : ∀ r : Fin 18,
      #[0, 6, 5, 0, 4, 1, 0, 2, 3, 0, 0, 5, 0, 4, 1, 0, 2, 3].getD r.1 0 ≤ 6 := by decide
  exact h ⟨m % 18, Nat.mod_lt _ (by decide)⟩

private lemma shiftToTenMod18_spec {m : ℕ} (hm : m % 3 ≠ 0) :
    (2 ^ shiftToTenMod18 m * m) % 18 = 10 := by
  have htab : ∀ r : Fin 18, r.1 % 3 ≠ 0 →
      (2 ^ (#[0, 6, 5, 0, 4, 1, 0, 2, 3, 0, 0, 5, 0, 4, 1, 0, 2, 3].getD r.1 0) * r.1) % 18 = 10 := by
    decide
  have hr3 : (m % 18) % 3 ≠ 0 := by omega
  have hr := htab ⟨m % 18, Nat.mod_lt _ (by decide)⟩ hr3
  dsimp only [shiftToTenMod18]
  rw [Nat.mul_mod]
  simpa [Nat.mul_mod] using hr

/-- Explicit `7`-step map sending an alive node `m ∈ stdPredSet k` (`3 ∤ m`) to a dead `0 mod 3`
leaf-chain descendant `2^(6 - j) * ((2^j * m - 1) / 3) ∈ stdPredSet (k + 7)`. -/
def deadLeafMap (m : ℕ) : ℕ :=
  2 ^ (6 - shiftToTenMod18 m) * ((2 ^ shiftToTenMod18 m * m - 1) / 3)

private lemma collatzIter_two_pow_mul (t x : ℕ) : collatzIter t (2 ^ t * x) = x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [collatzIter_succ, pow_succ', mul_assoc, collatzStep_even (by omega),
      Nat.mul_div_cancel_left _ (by decide), ih]

private lemma two_pow_mul_mem_stdPredSet {k m : ℕ} (hm : m ∈ stdPredSet k) (t : ℕ) :
    2 ^ t * m ∈ stdPredSet (k + t) := by
  induction t with
  | zero => simpa using hm
  | succ t ih =>
    rw [mem_stdPredSet_iff_mem_list, show k + (t + 1) = (k + t) + 1 by omega,
      stdPredList, List.mem_flatMap]
    refine ⟨2 ^ t * m, (mem_stdPredSet_iff_mem_list _ _).mp ih, ?_⟩
    rw [mem_stdPredChildren_iff]
    left
    rw [pow_succ', mul_assoc]

/-- Left-inverse identity: `collatzIter 7 (deadLeafMap m) = m` for every `m` with `3 ∤ m`. -/
theorem collatzIter_seven_deadLeafMap {m : ℕ} (hm : m % 3 ≠ 0) :
    collatzIter 7 (deadLeafMap m) = m := by
  set j := shiftToTenMod18 m
  have hj6 : j ≤ 6 := shiftToTenMod18_le_six m
  have h10 : (2 ^ j * m) % 18 = 10 := shiftToTenMod18_spec hm
  set u := (2 ^ j * m - 1) / 3
  have hu_odd : u % 2 = 1 := by omega
  have hu_step : collatzStep u = 2 ^ j * m := by
    rw [collatzStep_odd hu_odd]
    omega
  have htot : 7 = j + (1 + (6 - j)) := by omega
  rw [htot, collatzIter_add, collatzIter_add, deadLeafMap]
  change collatzIter j (collatzIter 1 (collatzIter (6 - j) (2 ^ (6 - j) * u))) = m
  rw [collatzIter_two_pow_mul, collatzIter_succ, collatzIter_zero, hu_step,
    collatzIter_two_pow_mul]

/-- Exact injection from alive nodes (`3 ∤ m`) in `stdPredSet k` into dead `0 mod 3` leaf-chain
nodes in `stdPredSet (k + 7)` (for every `k : ℕ`). -/
theorem stdPredSet_alive_le_dead_shift7 (k : ℕ) :
    ((stdPredSet k).filter (fun m => m % 3 ≠ 0)).card ≤
      ((stdPredSet (k + 7)).filter (fun m => m % 3 = 0)).card := by
  have hinj : Set.InjOn deadLeafMap ((stdPredSet k).filter (fun m => m % 3 ≠ 0) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 : m₁ % 3 ≠ 0 := (Finset.mem_filter.mp hm₁).2
    have h2 : m₂ % 3 ≠ 0 := (Finset.mem_filter.mp hm₂).2
    calc m₁ = collatzIter 7 (deadLeafMap m₁) := (collatzIter_seven_deadLeafMap h1).symm
      _ = collatzIter 7 (deadLeafMap m₂) := by rw [heq]
      _ = m₂ := collatzIter_seven_deadLeafMap h2
  have hsub : ((stdPredSet k).filter (fun m => m % 3 ≠ 0)).image deadLeafMap ⊆
      (stdPredSet (k + 7)).filter (fun m => m % 3 = 0) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
    have hm_mem : m ∈ stdPredSet k := (Finset.mem_filter.mp hm).1
    have hm3 : m % 3 ≠ 0 := (Finset.mem_filter.mp hm).2
    set j := shiftToTenMod18 m
    have hj6 : j ≤ 6 := shiftToTenMod18_le_six m
    have h10 : (2 ^ j * m) % 18 = 10 := shiftToTenMod18_spec hm3
    have h1 : 2 ^ j * m ∈ stdPredSet (k + j) := two_pow_mul_mem_stdPredSet hm_mem j
    set u := (2 ^ j * m - 1) / 3
    have hu_mem : u ∈ stdPredSet (k + j + 1) := by
      rw [mem_stdPredSet_iff_mem_list, stdPredList, List.mem_flatMap]
      refine ⟨2 ^ j * m, (mem_stdPredSet_iff_mem_list _ _).mp h1, ?_⟩
      rw [mem_stdPredChildren_iff]
      right
      refine ⟨by omega, by omega, rfl⟩
    have h2 : 2 ^ (6 - j) * u ∈ stdPredSet (k + 7) := by
      have htmp := two_pow_mul_mem_stdPredSet hu_mem (6 - j)
      have hidx : k + j + 1 + (6 - j) = k + 7 := by omega
      rwa [hidx] at htmp
    have hu3 : u % 3 = 0 := by omega
    rw [Finset.mem_filter]
    refine ⟨h2, ?_⟩
    change (2 ^ (6 - j) * u) % 3 = 0
    rw [Nat.mul_mod, hu3, mul_zero, Nat.zero_mod]
  calc ((stdPredSet k).filter (fun m => m % 3 ≠ 0)).card
      = (((stdPredSet k).filter (fun m => m % 3 ≠ 0)).image deadLeafMap).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((stdPredSet (k + 7)).filter (fun m => m % 3 = 0)).card := Finset.card_le_card hsub

/-- **Exponential Growth of `0 mod 3` Leaf Chains**: for every `k ≥ 7`, the dead (`3 ∣ m`)
predecessor chains in `stdPredSet k` grow at the same exponential rate `5 / 4`:
`(1 / 20 : ℝ) * (5 / 4 : ℝ) ^ k ≤ (((stdPredSet k).filter (fun m => m % 3 = 0)).card : ℝ)`. -/
theorem stdPredSet_dead_card_lower {k : ℕ} (hk : 7 ≤ k) :
    (1 / 20 : ℝ) * (5 / 4 : ℝ) ^ k ≤
      (((stdPredSet k).filter (fun m => m % 3 = 0)).card : ℝ) := by
  have hinj := stdPredSet_alive_le_dead_shift7 (k - 7)
  rw [Nat.sub_add_cancel (by omega)] at hinj
  have hinj_real : (((stdPredSet (k - 7)).filter (fun m => m % 3 ≠ 0)).card : ℝ) ≤
      (((stdPredSet k).filter (fun m => m % 3 = 0)).card : ℝ) := by exact_mod_cast hinj
  have halive := stdPredSet_alive_card_lower (k - 7)
  have hpow_split : (5 / 4 : ℝ) ^ k = (5 / 4 : ℝ) ^ (k - 7) * (5 / 4 : ℝ) ^ 7 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hconst : (1 / 20 : ℝ) * (5 / 4 : ℝ) ^ 7 ≤ (1 / 4 : ℝ) := by norm_num
  have hpos_pow : 0 ≤ (5 / 4 : ℝ) ^ (k - 7) := by positivity
  rw [hpow_split]
  calc (1 / 20 : ℝ) * ((5 / 4 : ℝ) ^ (k - 7) * (5 / 4 : ℝ) ^ 7)
      = ((1 / 20 : ℝ) * (5 / 4 : ℝ) ^ 7) * (5 / 4 : ℝ) ^ (k - 7) := by ring
    _ ≤ (1 / 4 : ℝ) * (5 / 4 : ℝ) ^ (k - 7) := mul_le_mul_of_nonneg_right hconst hpos_pow
    _ ≤ (((stdPredSet (k - 7)).filter (fun m => m % 3 ≠ 0)).card : ℝ) := halive
    _ ≤ (((stdPredSet k).filter (fun m => m % 3 = 0)).card : ℝ) := hinj_real

/-!
### Sharp `mod 27` Exponential Lower Bound on Compressed Predecessor Fibers (`compPredSet k`)
-/

/-- `mod 27` Perron lower-bound weight vector for `compPredSet` proving growth base `≥ 13 / 10`. -/
def compLowerWeight27 (r : Fin 27) : ℕ :=
  #[0, 899, 1175, 0, 682, 669, 0, 526, 891,
    0, 875, 1118, 0, 814, 687, 0, 512, 1257,
    0, 855, 1144, 0, 961, 654, 0, 500, 1064].getD r.1 0

private lemma compLowerWeight27_max : ∀ r : Fin 27, compLowerWeight27 r ≤ 1257 := by
  decide

private lemma compLowerWeight27_step :
    ∀ (r : Fin 27) (q : Fin 3),
      13 * compLowerWeight27 r ≤
        10 * (compLowerWeight27 ⟨(2 * r.1) % 27, Nat.mod_lt _ (by decide)⟩ +
          if r.1 % 3 = 2 then
            compLowerWeight27 ⟨((2 * r.1 - 1) / 3 + 9 * q.1) % 27, Nat.mod_lt _ (by decide)⟩
          else 0) := by
  decide

/-- **Sharp Exponential Lower Bound on Compressed Predecessor Fibers (`compPredSet k`)**:
`(1 / 4 : ℝ) * (13 / 10 : ℝ) ^ k ≤ ((compPredSet k).card : ℝ)` for every `k : ℕ`. -/
theorem compPredSet_card_lower (k : ℕ) :
    (1 / 4 : ℝ) * (13 / 10 : ℝ) ^ k ≤ ((compPredSet k).card : ℝ) := by
  let w : ℕ → ℕ := fun m => compLowerWeight27 ⟨m % 27, Nat.mod_lt _ (by decide)⟩
  let Φ : ℕ → ℕ := fun j => ∑ m ∈ compPredSet j, w m
  have hstep : ∀ j ≥ 2, 13 * Φ j ≤ 10 * Φ (j + 1) := by
    intro j hj
    dsimp [Φ]
    rw [compPredSet_sum_succ hj w, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    set r : Fin 27 := ⟨m % 27, Nat.mod_lt _ (by decide)⟩
    set q : Fin 3 := ⟨(2 * (m / 27)) % 3, Nat.mod_lt _ (by decide)⟩
    have h2 : w (2 * m) = compLowerWeight27 ⟨(2 * r.1) % 27, Nat.mod_lt _ (by decide)⟩ := by
      dsimp [w, r]
      congr 1
      ext
      dsimp only
      omega
    have hmod3 : m % 3 = 2 ↔ r.1 % 3 = 2 := by dsimp [r]; omega
    have hbranch : (if m % 3 = 2 then w ((2 * m - 1) / 3) else 0) =
        if r.1 % 3 = 2 then
          compLowerWeight27 ⟨((2 * r.1 - 1) / 3 + 9 * q.1) % 27, Nat.mod_lt _ (by decide)⟩
        else 0 := by
      by_cases hm3 : m % 3 = 2
      · have hr3 : r.1 % 3 = 2 := hmod3.mp hm3
        simp only [hm3, hr3, ↓reduceIte]
        dsimp [w, r, q]
        congr 1
        ext
        exact nat_mod27_odd_child hm3
      · have hr3 : r.1 % 3 ≠ 2 := fun h => hm3 (hmod3.mpr h)
        simp [hm3, hr3]
    rw [h2, hbranch]
    exact compLowerWeight27_step r q
  have hpow : ∀ t : ℕ, (Φ 2 : ℝ) * (13 / 10 : ℝ) ^ t ≤ (Φ (t + 2) : ℝ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h13 : (13 : ℝ) * (Φ (t + 2) : ℝ) ≤ (10 : ℝ) * (Φ (t + 3) : ℝ) := by
        exact_mod_cast hstep (t + 2) (by omega)
      have hdiv : (13 / 10 : ℝ) * (Φ (t + 2) : ℝ) ≤ (Φ (t + 3) : ℝ) := by linarith
      calc (Φ 2 : ℝ) * (13 / 10 : ℝ) ^ (t + 1)
          = (13 / 10 : ℝ) * ((Φ 2 : ℝ) * (13 / 10 : ℝ) ^ t) := by rw [pow_succ]; ring
        _ ≤ (13 / 10 : ℝ) * (Φ (t + 2) : ℝ) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ (Φ (t + 3) : ℝ) := hdiv
  have hΦ2 : Φ 2 = 682 := rfl
  by_cases hk : k < 2
  · match k, hk with
    | 0, _ =>
      have hcard : (compPredSet 0).card = 1 := rfl
      rw [hcard]; norm_num
    | 1, _ =>
      have hcard : (compPredSet 1).card = 1 := rfl
      rw [hcard]; norm_num
  · have hge : 2 ≤ k := by omega
    have hΦ_le : Φ k ≤ 1257 * (compPredSet k).card := by
      calc Φ k
          ≤ ∑ _m ∈ compPredSet k, 1257 :=
            Finset.sum_le_sum fun m _ => compLowerWeight27_max ⟨m % 27, Nat.mod_lt _ (by decide)⟩
        _ = 1257 * (compPredSet k).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hΦ_real : (Φ k : ℝ) ≤ 1257 * ((compPredSet k).card : ℝ) := by exact_mod_cast hΦ_le
    have hbound := hpow (k - 2)
    rw [Nat.sub_add_cancel hge, hΦ2] at hbound
    have hpow_split : (13 / 10 : ℝ) ^ k = (13 / 10 : ℝ) ^ (k - 2) * (13 / 10 : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hge]
    have hpos_pow : 0 ≤ (13 / 10 : ℝ) ^ (k - 2) := by positivity
    have hconst : (1 / 4 : ℝ) * (13 / 10 : ℝ) ^ 2 ≤ (682 : ℝ) / 1257 := by norm_num
    rw [hpow_split]
    calc (1 / 4 : ℝ) * ((13 / 10 : ℝ) ^ (k - 2) * (13 / 10 : ℝ) ^ 2)
        = ((1 / 4 : ℝ) * (13 / 10 : ℝ) ^ 2) * (13 / 10 : ℝ) ^ (k - 2) := by ring
      _ ≤ ((682 : ℝ) / 1257) * (13 / 10 : ℝ) ^ (k - 2) :=
          mul_le_mul_of_nonneg_right hconst hpos_pow
      _ ≤ ((compPredSet k).card : ℝ) := by linarith

/-- Cumulative compressed predecessor tree up to depth `K`: all `n ≥ 1` reaching `1` under
`compStep` in at most `K` steps. -/
def compPredCumulative (K : ℕ) : Finset ℕ :=
  (Finset.range (K + 1)).biUnion compPredSet

theorem compPredCumulative_card_eq_sum (K : ℕ) :
    (compPredCumulative K).card = ∑ k ∈ Finset.range (K + 1), (compPredSet k).card := by
  unfold compPredCumulative
  rw [Finset.card_biUnion]
  intro a _ b _ hne
  exact compPredSet_disjoint hne

/-- Cumulative compressed predecessor tree exponential lower bound:
`(1 / 4 : ℝ) * (13 / 10 : ℝ) ^ K ≤ ((compPredCumulative K).card : ℝ)` for all `K : ℕ`. -/
theorem compPredCumulative_card_lower (K : ℕ) :
    (1 / 4 : ℝ) * (13 / 10 : ℝ) ^ K ≤ ((compPredCumulative K).card : ℝ) := by
  have hsub : compPredSet K ⊆ compPredCumulative K := by
    intro n hn
    exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_range.mpr (Nat.lt_succ_self K), hn⟩
  have hle : ((compPredSet K).card : ℝ) ≤ ((compPredCumulative K).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans (compPredSet_card_lower K) hle

end Part3LowerBounds

/-!
## Part 4: Syracuse Predecessor Tree Exact Dichotomy
-/

section Part4SyracusePredecessorTree

/-- The set of direct odd Syracuse predecessors of `n`: `{m : ℕ | Odd m ∧ syracuseStep m = n}`. -/
def syracusePredSet (n : ℕ) : Set ℕ :=
  {m : ℕ | Odd m ∧ syracuseStep m = n}

/-- **Empty Fiber for Multiples of `3`**: no natural number maps to a multiple of `3` under
`syracuseStep`. -/
theorem syracusePredSet_eq_empty_of_three_dvd {n : ℕ} (h3 : 3 ∣ n) :
    syracusePredSet n = ∅ := by
  ext m
  simp only [syracusePredSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hstep
  have hmul := syracuseVal_mul_syracuseStep m
  rw [hstep] at hmul
  have h3dvd : 3 ∣ 2 ^ syracuseVal m * n := dvd_mul_of_dvd_right h3 _
  rw [hmul] at h3dvd
  omega

/-- Constructive exponent `a(n, j)` for the `j`-th direct Syracuse predecessor of `n` (`3 ∤ n`):
`2 * j + 2` when `n % 3 = 1`, and `2 * j + 1` when `n % 3 = 2`. -/
def syracusePredExp (n j : ℕ) : ℕ :=
  if n % 3 = 1 then 2 * j + 2 else 2 * j + 1

/-- Constructive enumeration of all direct odd Syracuse predecessors of an odd `n` with `3 ∤ n`:
`m(j) = (2 ^ syracusePredExp n j * n - 1) / 3`. -/
def syracusePredParam (n j : ℕ) : ℕ :=
  (2 ^ syracusePredExp n j * n - 1) / 3

private lemma two_pow_mod_three (a : ℕ) :
    2 ^ a % 3 = if a % 2 = 0 then 1 else 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases ha : a % 2 = 0
    · have ha1 : (a + 1) % 2 ≠ 0 := by omega
      simp [ha, ha1]
    · have ha1 : (a + 1) % 2 = 0 := by omega
      simp [ha, ha1]

private lemma stripTwos_two_pow_mul_odd {n : ℕ} (hodd : n % 2 = 1) (a : ℕ) :
    stripTwos (2 ^ a * n) = n := by
  induction a with
  | zero =>
    simpa using stripTwos_odd_self hodd
  | succ a ih =>
    have hpos : 0 < 2 ^ (a + 1) * n := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    rw [stripTwos_even (by omega) (by rw [pow_succ', mul_assoc]; omega),
      pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide), ih]

private lemma syracusePredParam_three_mul_add_one {n : ℕ} (hodd : Odd n) (hndvd : ¬ 3 ∣ n) (j : ℕ) :
    3 * syracusePredParam n j + 1 = 2 ^ syracusePredExp n j * n := by
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hpos : 1 ≤ 2 ^ syracusePredExp n j * n := by
    have hn1 : 1 ≤ n := by rcases hodd with ⟨t, rfl⟩; omega
    exact Nat.mul_pos (Nat.two_pow_pos _) hn1
  have hmul_mod : (2 ^ syracusePredExp n j * n) % 3 = 1 := by
    rw [Nat.mul_mod, two_pow_mod_three]
    unfold syracusePredExp
    rcases hmod with h1 | h2
    · simp [h1, show (2 * j + 2) % 2 = 0 by omega]
    · simp [h2, show (2 * j + 1) % 2 = 1 by omega]
  unfold syracusePredParam
  omega

/-- Strict monotonicity of the constructive Syracuse predecessor parametrization `j ↦ m(j)`. -/
theorem syracusePredParam_strictMono {n : ℕ} (hodd : Odd n) (hndvd : ¬ 3 ∣ n) :
    StrictMono (syracusePredParam n) := by
  intro j₁ j₂ hlt
  have h1 := syracusePredParam_three_mul_add_one hodd hndvd j₁
  have h2 := syracusePredParam_three_mul_add_one hodd hndvd j₂
  have hexp_lt : syracusePredExp n j₁ < syracusePredExp n j₂ := by
    unfold syracusePredExp
    split_ifs <;> omega
  have hn_pos : 0 < n := by rcases hodd with ⟨t, rfl⟩; omega
  have hpow_lt : 2 ^ syracusePredExp n j₁ < 2 ^ syracusePredExp n j₂ :=
    Nat.pow_lt_pow_right (by decide) hexp_lt
  have hmul_lt : 2 ^ syracusePredExp n j₁ * n < 2 ^ syracusePredExp n j₂ * n :=
    Nat.mul_lt_mul_of_pos_right hpow_lt hn_pos
  omega

/-- **Constructive Bijection onto the Syracuse Predecessor Fiber**: for every odd `n` with `3 ∤ n`,
`syracusePredParam n` is a bijection from `ℕ` onto `syracusePredSet n`. -/
theorem syracusePredParam_bij {n : ℕ} (hodd : Odd n) (hndvd : ¬ 3 ∣ n) :
    Set.BijOn (syracusePredParam n) Set.univ (syracusePredSet n) := by
  have hn_mod2 : n % 2 = 1 := by rcases hodd with ⟨t, rfl⟩; omega
  refine ⟨?_, ?_, ?_⟩
  · intro j _
    have hmul := syracusePredParam_three_mul_add_one hodd hndvd j
    have hexp_pos : 1 ≤ syracusePredExp n j := by
      unfold syracusePredExp; split_ifs <;> omega
    have heven_rhs : (2 ^ syracusePredExp n j * n) % 2 = 0 := by
      have hrew : syracusePredExp n j = (syracusePredExp n j - 1) + 1 := by omega
      rw [hrew, pow_succ', mul_assoc]
      omega
    have hm_odd : Odd (syracusePredParam n j) := by
      have : syracusePredParam n j % 2 = 1 := by omega
      exact ⟨syracusePredParam n j / 2, by omega⟩
    have hstep : syracuseStep (syracusePredParam n j) = n := by
      unfold syracuseStep
      rw [hmul]
      exact stripTwos_two_pow_mul_odd hn_mod2 (syracusePredExp n j)
    exact ⟨hm_odd, hstep⟩
  · intro j₁ _ j₂ _ heq
    exact (syracusePredParam_strictMono hodd hndvd).injective heq
  · intro m hm
    rcases hm with ⟨hm_odd, hm_step⟩
    have hm_mod2 : m % 2 = 1 := by rcases hm_odd with ⟨t, rfl⟩; omega
    have ha_pos : 0 < syracuseVal m := syracuseVal_pos hm_mod2
    have hmul := syracuseVal_mul_syracuseStep m
    rw [hm_step] at hmul
    have hmul_mod : (2 ^ syracuseVal m * n) % 3 = 1 := by rw [hmul]; omega
    rw [Nat.mul_mod, two_pow_mod_three] at hmul_mod
    by_cases h1 : n % 3 = 1
    · have ha_even : syracuseVal m % 2 = 0 := by
        by_contra hne
        simp only [hne, ↓reduceIte, h1] at hmul_mod
        omega
      refine ⟨syracuseVal m / 2 - 1, Set.mem_univ _, ?_⟩
      have hexp_eq : syracusePredExp n (syracuseVal m / 2 - 1) = syracuseVal m := by
        unfold syracusePredExp
        simp only [h1, ↓reduceIte]
        omega
      have hparam := syracusePredParam_three_mul_add_one hodd hndvd (syracuseVal m / 2 - 1)
      rw [hexp_eq, hmul] at hparam
      omega
    · have h2 : n % 3 = 2 := by omega
      have ha_odd : syracuseVal m % 2 = 1 := by
        by_contra hne
        have hev : syracuseVal m % 2 = 0 := by omega
        simp only [hev, ↓reduceIte, h2] at hmul_mod
        omega
      refine ⟨syracuseVal m / 2, Set.mem_univ _, ?_⟩
      have hexp_eq : syracusePredExp n (syracuseVal m / 2) = syracuseVal m := by
        unfold syracusePredExp
        simp only [h1, ↓reduceIte]
        omega
      have hparam := syracusePredParam_three_mul_add_one hodd hndvd (syracuseVal m / 2)
      rw [hexp_eq, hmul] at hparam
      omega

/-- Every odd `n` not divisible by `3` has infinitely many direct odd Syracuse predecessors. -/
theorem syracusePredSet_infinite_of_not_three_dvd {n : ℕ} (hodd : Odd n) (hndvd : ¬ 3 ∣ n) :
    (syracusePredSet n).Infinite := by
  have hbij := syracusePredParam_bij hodd hndvd
  have hrange : Set.range (syracusePredParam n) = syracusePredSet n := by
    rw [← Set.image_univ]
    exact hbij.image_eq
  rw [← hrange]
  exact Set.infinite_range_of_injective (syracusePredParam_strictMono hodd hndvd).injective

/-- **Syracuse Predecessor Tree Exact Dichotomy**: for every odd natural number `n`,
its direct odd Syracuse predecessor fiber is empty when `3 ∣ n` and infinite when `¬ (3 ∣ n)`. -/
theorem syracusePredSet_dichotomy {n : ℕ} (hodd : Odd n) :
    (3 ∣ n → syracusePredSet n = ∅) ∧ (¬ 3 ∣ n → (syracusePredSet n).Infinite) :=
  ⟨syracusePredSet_eq_empty_of_three_dvd, syracusePredSet_infinite_of_not_three_dvd hodd⟩

end Part4SyracusePredecessorTree
