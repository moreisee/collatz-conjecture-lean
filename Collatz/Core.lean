module

public import Collatz.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pigeonhole

import Mathlib.Tactic.Ring

/-!
# Core Structural Theorems for the Collatz (3n + 1) Problem

This file proves foundational theorems used by both descent and cycle analyses:

1. Well-ordering / drop reductions (`collatz_of_drop`, `syracuse_of_drop`,
   `exists_minimal_counterexample`).
2. Bounded-orbit / periodicity dichotomy (`collatzConjecture_iff_bounded_and_periodic`,
   `syracuseConjecture_iff_bounded_and_unique_cycle`,
   `collatzConjecture_iff_syracuse_bounded_and_unique_cycle`).
3. Compressed Collatz map (`compStep`), equivalence with `collatzStep`, and the exact Terras
   parity-vector affine formula and `mod 2^k` periodicity theorem.
4. Exact Syracuse affine identity (`syracuse_affine`) and Syracuse cycle equation
   (`syracuse_cycle_equation`).
-/

@[expose] public section

/-!
## 1. Descent and Well-Ordering Reductions
-/

section DescentReduction

theorem syracuseIter_mod_two {n : ℕ} (hodd : n % 2 = 1) (k : ℕ) :
    syracuseIter k n % 2 = 1 := by
  induction k generalizing n with
  | zero => exact hodd
  | succ k ih =>
    rw [syracuseIter_succ]
    exact ih (syracuseStep_mod_two n)

theorem syracuseIter_odd {n : ℕ} (hodd : Odd n) (k : ℕ) :
    Odd (syracuseIter k n) :=
  Nat.odd_iff.mpr (syracuseIter_mod_two (Nat.odd_iff.mp hodd) k)

theorem syracuseIter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < syracuseIter k n := by
  cases k with
  | zero => exact hn
  | succ k =>
    rw [syracuseIter_succ']
    exact syracuseStep_pos _

theorem syracuseReachesOne_one : SyracuseReachesOne 1 :=
  ⟨0, rfl⟩

theorem syracuseReachesOne_of_syracuseIter {k n : ℕ}
    (h : SyracuseReachesOne (syracuseIter k n)) : SyracuseReachesOne n := by
  rcases h with ⟨j, hj⟩
  exact ⟨j + k, by rw [syracuseIter_add, hj]⟩

/-- If every `n > 1` strictly drops under some iterate of `collatzStep`, then
`CollatzConjecture` holds. -/
theorem collatz_of_drop (hdrop : ∀ n, 1 < n → ∃ k, collatzIter k n < n) :
    CollatzConjecture := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hgt
    · exact reachesOne_one
    · rcases hdrop n hgt with ⟨k, hk⟩
      exact reachesOne_of_collatzIter (ih (collatzIter k n) hk (collatzIter_pos hn k))

/-- If every odd `n > 1` strictly drops under some iterate of `syracuseStep`, then
`CollatzConjecture` holds. -/
theorem syracuse_of_drop (hdrop : ∀ n, 1 < n → Odd n → ∃ k, syracuseIter k n < n) :
    CollatzConjecture := by
  rw [collatzConjecture_iff_syracuseConjecture]
  intro n hodd
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1
      exact syracuseReachesOne_one
    · have hgt : 1 < n := by omega
      rcases hdrop n hgt (Nat.odd_iff.mpr hodd) with ⟨k, hk⟩
      exact syracuseReachesOne_of_syracuseIter
        (ih (syracuseIter k n) hk (syracuseIter_mod_two hodd k))

/-- If `CollatzConjecture` fails, there is a minimal counterexample `n > 1`, which must be odd
and can never drop below `n` along its `collatzStep` orbit. -/
theorem exists_minimal_counterexample (hfail : ¬ CollatzConjecture) :
    ∃ n : ℕ, 1 < n ∧ n % 2 = 1 ∧ ¬ ReachesOne n ∧
      (∀ m, 0 < m → m < n → ReachesOne m) ∧
      (∀ k, n ≤ collatzIter k n) := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ¬ ReachesOne n := by
    by_contra hall
    push Not at hall
    exact hfail hall
  let n := Nat.find hex
  have hn_spec : 0 < n ∧ ¬ ReachesOne n := Nat.find_spec hex
  have hmin : ∀ m, 0 < m → m < n → ReachesOne m := by
    intro m hm hlt
    by_contra hnr
    exact Nat.find_min hex hlt ⟨hm, hnr⟩
  have hgt : 1 < n := by
    by_contra hle
    have h1 : n = 1 := by omega
    exact hn_spec.2 (h1 ▸ reachesOne_one)
  have hnodrop : ∀ k, n ≤ collatzIter k n := by
    intro k
    by_contra hlt
    push Not at hlt
    have hreach : ReachesOne (collatzIter k n) :=
      hmin (collatzIter k n) (collatzIter_pos hn_spec.1 k) hlt
    exact hn_spec.2 (reachesOne_of_collatzIter hreach)
  have hodd : n % 2 = 1 := by
    by_contra hne
    have heven : n % 2 = 0 := by omega
    have hstep := hnodrop 1
    rw [collatzIter_succ, collatzIter_zero, collatzStep_even heven] at hstep
    omega
  exact ⟨n, hgt, hodd, hn_spec.2, hmin, hnodrop⟩

end DescentReduction

/-!
## 2. Bounded Orbits, Periodicity, and the No-Divergence / No-Cycle Dichotomy
-/

section Dichotomy

/-- The `collatzStep` orbit of `n` is bounded above. -/
def IsBoundedOrbit (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, collatzIter k n ≤ B

/-- `n` lies on a cycle of `collatzStep` of positive length. -/
def IsPeriodic (n : ℕ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ collatzIter p n = n

/-- Some iterate of `n` under `collatzStep` is periodic. -/
def IsEventuallyPeriodic (n : ℕ) : Prop :=
  ∃ m : ℕ, IsPeriodic (collatzIter m n)

/-- The `syracuseStep` orbit of `n` is bounded above. -/
def SyracuseBoundedOrbit (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, syracuseIter k n ≤ B

/-- `n` lies on a cycle of `syracuseStep` of positive length. -/
def SyracusePeriodic (n : ℕ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ syracuseIter p n = n

/-- Some iterate of `n` under `syracuseStep` is periodic. -/
def SyracuseEventuallyPeriodic (n : ℕ) : Prop :=
  ∃ m : ℕ, SyracusePeriodic (syracuseIter m n)

private theorem bounded_prefix (f : ℕ → ℕ) (n N : ℕ) :
    ∃ B : ℕ, ∀ k ≤ N, (f^[k]) n ≤ B := by
  induction N with
  | zero =>
    refine ⟨n, fun k hk => ?_⟩
    have h0 : k = 0 := Nat.le_zero.mp hk
    subst h0
    exact le_rfl
  | succ N ih =>
    rcases ih with ⟨B, hB⟩
    refine ⟨max B ((f^[N + 1]) n), fun k hk => ?_⟩
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_max_right _ _
    · exact le_trans (hB k (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)

private theorem iterate_mul_eq_self {f : ℕ → ℕ} {p n : ℕ} (hp : (f^[p]) n = n) (m : ℕ) :
    (f^[m * p]) n = n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hp, ih]

/-- Pigeonhole principle: any bounded orbit of a map `f : ℕ → ℕ` is eventually periodic. -/
theorem eventually_periodic_of_bounded (f : ℕ → ℕ) (n : ℕ)
    (h : ∃ B : ℕ, ∀ k : ℕ, (f^[k]) n ≤ B) :
    ∃ m p : ℕ, 0 < p ∧ (f^[p]) ((f^[m]) n) = (f^[m]) n := by
  rcases h with ⟨B, hB⟩
  let g : Fin (B + 2) → Fin (B + 1) :=
    fun i => ⟨(f^[i.val]) n, Nat.lt_succ_of_le (hB i.val)⟩
  have hcard : Fintype.card (Fin (B + 1)) < Fintype.card (Fin (B + 2)) := by
    simp
  rcases Fintype.exists_ne_map_eq_of_card_lt g hcard with ⟨i, j, hne, heq⟩
  have hval : (f^[i.val]) n = (f^[j.val]) n := congrArg Fin.val heq
  have hlt_or : i.val < j.val ∨ j.val < i.val :=
    Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
  rcases hlt_or with hij | hji
  · refine ⟨i.val, j.val - i.val, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hij), ← hval]
  · refine ⟨j.val, i.val - j.val, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hji), hval]

theorem isEventuallyPeriodic_of_isBoundedOrbit {n : ℕ} (h : IsBoundedOrbit n) :
    IsEventuallyPeriodic n := by
  rcases eventually_periodic_of_bounded collatzStep n h with ⟨m, p, hp, heq⟩
  exact ⟨m, p, hp, heq⟩

theorem syracuseEventuallyPeriodic_of_syracuseBoundedOrbit {n : ℕ}
    (h : SyracuseBoundedOrbit n) : SyracuseEventuallyPeriodic n := by
  rcases eventually_periodic_of_bounded syracuseStep n h with ⟨m, p, hp, heq⟩
  exact ⟨m, p, hp, heq⟩

theorem collatzIter_one_mem (k : ℕ) :
    collatzIter k 1 = 1 ∨ collatzIter k 1 = 4 ∨ collatzIter k 1 = 2 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [collatzIter_succ']
    rcases ih with h | h | h
    · right; left; rw [h]; rfl
    · right; right; rw [h]; rfl
    · left; rw [h]; rfl

theorem collatzIter_one_le_four (k : ℕ) : collatzIter k 1 ≤ 4 := by
  rcases collatzIter_one_mem k with h | h | h <;> omega

theorem isBoundedOrbit_of_reachesOne {n : ℕ} (h : ReachesOne n) : IsBoundedOrbit n := by
  rcases h with ⟨k₀, hk₀⟩
  rcases bounded_prefix collatzStep n k₀ with ⟨B, hB⟩
  refine ⟨max B 4, fun k => ?_⟩
  by_cases hle : k ≤ k₀
  · exact le_trans (hB k hle) (le_max_left _ _)
  · have hge : k₀ ≤ k := by omega
    have hsplit : collatzIter k n = collatzIter (k - k₀) 1 := by
      rw [← hk₀, ← collatzIter_add, Nat.sub_add_cancel hge]
    rw [hsplit]
    exact le_trans (collatzIter_one_le_four (k - k₀)) (le_max_right _ _)

theorem isPeriodic_reachesOne_iff {n : ℕ} (hper : IsPeriodic n) :
    ReachesOne n ↔ n = 1 ∨ n = 2 ∨ n = 4 := by
  constructor
  · intro hreach
    rcases hper with ⟨p, hp, hpeq⟩
    rcases hreach with ⟨k, hk⟩
    have hmul : collatzIter (k * p) n = n := iterate_mul_eq_self hpeq k
    have hle : k ≤ k * p := Nat.le_mul_of_pos_right k hp
    have heq : n = collatzIter (k * p - k) 1 := by
      rw [← hk, ← collatzIter_add, Nat.sub_add_cancel hle, hmul]
    rw [heq]
    rcases collatzIter_one_mem (k * p - k) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Dichotomy for the standard Collatz map: `CollatzConjecture` holds iff every positive
orbit is bounded and every positive periodic orbit reaches `1` (i.e., is the `{1, 2, 4}` cycle). -/
theorem collatzConjecture_iff_bounded_and_periodic :
    CollatzConjecture ↔
      (∀ n, 0 < n → IsBoundedOrbit n) ∧
      (∀ n, 0 < n → IsPeriodic n → ReachesOne n) := by
  constructor
  · intro h
    exact ⟨fun n hn => isBoundedOrbit_of_reachesOne (h n hn), fun n hn _ => h n hn⟩
  · rintro ⟨hbdd, hper⟩ n hn
    rcases isEventuallyPeriodic_of_isBoundedOrbit (hbdd n hn) with ⟨m, hmper⟩
    exact reachesOne_of_collatzIter (hper (collatzIter m n) (collatzIter_pos hn m) hmper)

theorem syracuseIter_one (k : ℕ) : syracuseIter k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [syracuseIter_succ', ih, syracuseStep_one]

theorem syracusePeriodic_one : SyracusePeriodic 1 :=
  ⟨1, by omega, syracuseStep_one⟩

theorem syracuseBoundedOrbit_of_syracuseReachesOne {n : ℕ} (h : SyracuseReachesOne n) :
    SyracuseBoundedOrbit n := by
  rcases h with ⟨k₀, hk₀⟩
  rcases bounded_prefix syracuseStep n k₀ with ⟨B, hB⟩
  refine ⟨max B 1, fun k => ?_⟩
  by_cases hle : k ≤ k₀
  · exact le_trans (hB k hle) (le_max_left _ _)
  · have hge : k₀ ≤ k := by omega
    have hsplit : syracuseIter k n = syracuseIter (k - k₀) 1 := by
      rw [← hk₀, ← syracuseIter_add, Nat.sub_add_cancel hge]
    rw [hsplit, syracuseIter_one]
    exact le_max_right _ _

/-- `1` is the unique trivial cycle of `syracuseStep`: a periodic point reaches `1` iff it
equals `1`. -/
theorem syracusePeriodic_reachesOne_iff {n : ℕ} (hper : SyracusePeriodic n) :
    SyracuseReachesOne n ↔ n = 1 := by
  constructor
  · intro hreach
    rcases hper with ⟨p, hp, hpeq⟩
    rcases hreach with ⟨k, hk⟩
    have hmul : syracuseIter (k * p) n = n := iterate_mul_eq_self hpeq k
    have hle : k ≤ k * p := Nat.le_mul_of_pos_right k hp
    calc
      n = syracuseIter (k * p) n := hmul.symm
      _ = syracuseIter (k * p - k) (syracuseIter k n) := by
          rw [← syracuseIter_add, Nat.sub_add_cancel hle]
      _ = syracuseIter (k * p - k) 1 := by rw [hk]
      _ = 1 := syracuseIter_one _
  · rintro rfl
    exact syracuseReachesOne_one

/-- Dichotomy for the accelerated Syracuse map on odd naturals: `SyracuseConjecture` holds iff
every odd orbit is bounded and `1` is the unique odd periodic point. -/
theorem syracuseConjecture_iff_bounded_and_unique_cycle :
    SyracuseConjecture ↔
      (∀ n, n % 2 = 1 → SyracuseBoundedOrbit n) ∧
      (∀ n, n % 2 = 1 → SyracusePeriodic n → n = 1) := by
  constructor
  · intro h
    refine ⟨fun n hodd => syracuseBoundedOrbit_of_syracuseReachesOne (h n hodd), ?_⟩
    intro n hodd hper
    exact (syracusePeriodic_reachesOne_iff hper).mp (h n hodd)
  · rintro ⟨hbdd, hper⟩ n hodd
    rcases syracuseEventuallyPeriodic_of_syracuseBoundedOrbit (hbdd n hodd) with ⟨m, hmper⟩
    have hm1 : syracuseIter m n = 1 := hper (syracuseIter m n) (syracuseIter_mod_two hodd m) hmper
    exact ⟨m, hm1⟩

/-- Dichotomy relating `CollatzConjecture` directly to Syracuse boundedness and uniqueness
of the fixed point `1` among odd naturals. -/
theorem collatzConjecture_iff_syracuse_bounded_and_unique_cycle :
    CollatzConjecture ↔
      (∀ n, Odd n → SyracuseBoundedOrbit n) ∧
      (∀ n, Odd n → SyracusePeriodic n → n = 1) := by
  rw [collatzConjecture_iff_syracuseConjecture, syracuseConjecture_iff_bounded_and_unique_cycle]
  simp only [Nat.odd_iff]

end Dichotomy

/-!
## 3. Compressed Collatz Map and Exact Terras Parity-Vector / Mod-2^k Theorem
-/

/-- One step of the compressed Collatz (Terras) map: `n / 2` if even, `(3n + 1) / 2` if odd. -/
def compStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The `k`-th iterate of `compStep` starting from `n`. -/
def compIter (k n : ℕ) : ℕ :=
  (compStep^[k]) n

/-- `n` reaches `1` under finitely many iterations of `compStep`. -/
def CompReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, compIter k n = 1

/-- The compressed-map formulation of the Collatz conjecture. -/
def CompConjecture : Prop :=
  ∀ n : ℕ, 0 < n → CompReachesOne n

/-- Number of odd iterates among `n, compStep n, ..., compStep^[k - 1] n`. -/
def compOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 0 else 1) + compOddCount k (compStep n)

/-- Affine additive constant `C_k(n)` satisfying
`2^k * (compStep^[k] n) = 3^(compOddCount k n) * n + compConst k n`. -/
def compConst : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n =>
      if n % 2 = 0 then 2 * compConst k (compStep n)
      else 3 ^ compOddCount k (compStep n) + 2 * compConst k (compStep n)

section CompressedCollatz

theorem compStep_even {n : ℕ} (h : n % 2 = 0) : compStep n = n / 2 := by
  simp [compStep, h]

theorem compStep_odd {n : ℕ} (h : n % 2 = 1) : compStep n = (3 * n + 1) / 2 := by
  simp [compStep, h]

theorem compStep_pos {n : ℕ} (hn : 0 < n) : 0 < compStep n := by
  unfold compStep
  split <;> omega

@[simp]
theorem compIter_zero (n : ℕ) : compIter 0 n = n :=
  rfl

theorem compIter_succ (k n : ℕ) : compIter (k + 1) n = compIter k (compStep n) :=
  Function.iterate_succ_apply compStep k n

theorem compIter_succ' (k n : ℕ) : compIter (k + 1) n = compStep (compIter k n) :=
  Function.iterate_succ_apply' compStep k n

theorem compIter_add (j k n : ℕ) : compIter (j + k) n = compIter j (compIter k n) :=
  Function.iterate_add_apply compStep j k n

theorem compStep_eq_collatzStep_of_even {n : ℕ} (h : n % 2 = 0) :
    compStep n = collatzStep n := by
  rw [compStep_even h, collatzStep_even h]

theorem compStep_eq_collatzIter_two_of_odd {n : ℕ} (h : n % 2 = 1) :
    compStep n = collatzIter 2 n := by
  rw [compStep_odd h, collatzIter_succ, collatzIter_succ, collatzIter_zero,
    collatzStep_odd h, collatzStep_even (by omega)]

theorem compOddCount_le (k n : ℕ) : compOddCount k n ≤ k := by
  induction k generalizing n with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [compOddCount]
    have hih := ih (compStep n)
    split <;> omega

/-- `k` iterations of `compStep` equal `k + compOddCount k n` iterations of `collatzStep`
(each even step is 1 Collatz step, each odd step is 2 Collatz steps). -/
theorem collatzIter_compIter (k n : ℕ) :
    collatzIter (k + compOddCount k n) n = compIter k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [compOddCount, compIter_succ]
    by_cases heven : n % 2 = 0
    · simp only [heven, ↓reduceIte, zero_add]
      rw [show k + 1 + compOddCount k (compStep n) =
            (k + compOddCount k (compStep n)) + 1 by omega,
          collatzIter_succ, ← compStep_eq_collatzStep_of_even heven]
      exact ih (compStep n)
    · have hodd : n % 2 = 1 := by omega
      simp only [heven, ↓reduceIte]
      rw [show k + 1 + (1 + compOddCount k (compStep n)) =
            (k + compOddCount k (compStep n)) + 2 by omega,
          collatzIter_add, ← compStep_eq_collatzIter_two_of_odd hodd]
      exact ih (compStep n)

theorem reachesOne_iff_compReachesOne {n : ℕ} (hn : 0 < n) :
    ReachesOne n ↔ CompReachesOne n := by
  constructor
  · rintro ⟨k, hk⟩
    induction k using Nat.strongRecOn generalizing n with
    | ind k ih =>
      cases k with
      | zero =>
        have h1 : n = 1 := hk
        subst h1
        exact ⟨0, rfl⟩
      | succ k =>
        by_cases heven : n % 2 = 0
        · rw [collatzIter_succ, ← compStep_eq_collatzStep_of_even heven] at hk
          rcases ih k (Nat.lt_succ_self k) (compStep_pos hn) hk with ⟨j, hj⟩
          exact ⟨j + 1, by rw [compIter_succ, hj]⟩
        · have hodd : n % 2 = 1 := by omega
          cases k with
          | zero =>
            rw [collatzIter_succ, collatzIter_zero, collatzStep_odd hodd] at hk
            omega
          | succ k =>
            rw [show k + 1 + 1 = k + 2 by omega, collatzIter_add,
                ← compStep_eq_collatzIter_two_of_odd hodd] at hk
            rcases ih k (by omega) (compStep_pos hn) hk with ⟨j, hj⟩
            exact ⟨j + 1, by rw [compIter_succ, hj]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + compOddCount k n, by rw [collatzIter_compIter, hk]⟩

theorem collatzConjecture_iff_compConjecture : CollatzConjecture ↔ CompConjecture := by
  constructor
  · intro h n hn
    exact (reachesOne_iff_compReachesOne hn).mp (h n hn)
  · intro h n hn
    exact (reachesOne_iff_compReachesOne hn).mpr (h n hn)

/-- Exact Terras parity-vector affine identity for the compressed Collatz map:
`2^k * (compStep^[k] n) = 3^(compOddCount k n) * n + compConst k n`. -/
theorem comp_affine (k n : ℕ) :
    2 ^ k * (compStep^[k] n) = 3 ^ compOddCount k n * n + compConst k n := by
  induction k generalizing n with
  | zero => simp [compOddCount, compConst]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hih := ih (compStep n)
    simp only [compOddCount, compConst]
    by_cases heven : n % 2 = 0
    · simp only [heven, ↓reduceIte, zero_add]
      have h2step : 2 * compStep n = n := by
        rw [compStep_even heven]; omega
      calc
        2 ^ (k + 1) * (compStep^[k] (compStep n))
            = 2 * (2 ^ k * (compStep^[k] (compStep n))) := by ring
        _ = 2 * (3 ^ compOddCount k (compStep n) * compStep n + compConst k (compStep n)) := by
            rw [hih]
        _ = 3 ^ compOddCount k (compStep n) * (2 * compStep n) + 2 * compConst k (compStep n) := by
            ring
        _ = 3 ^ compOddCount k (compStep n) * n + 2 * compConst k (compStep n) := by
            rw [h2step]
    · have hodd : n % 2 = 1 := by omega
      simp only [heven, ↓reduceIte]
      have h2step : 2 * compStep n = 3 * n + 1 := by
        rw [compStep_odd hodd]; omega
      calc
        2 ^ (k + 1) * (compStep^[k] (compStep n))
            = 2 * (2 ^ k * (compStep^[k] (compStep n))) := by ring
        _ = 2 * (3 ^ compOddCount k (compStep n) * compStep n + compConst k (compStep n)) := by
            rw [hih]
        _ = 3 ^ compOddCount k (compStep n) * (2 * compStep n) + 2 * compConst k (compStep n) := by
            ring
        _ = 3 ^ compOddCount k (compStep n) * (3 * n + 1) + 2 * compConst k (compStep n) := by
            rw [h2step]
        _ = 3 ^ (1 + compOddCount k (compStep n)) * n +
              (3 ^ compOddCount k (compStep n) + 2 * compConst k (compStep n)) := by
            rw [pow_add, pow_one]; ring

private theorem compStep_add_two_mul_even {n t : ℕ} (heven : n % 2 = 0) :
    compStep (n + 2 * t) = compStep n + t := by
  have heven' : (n + 2 * t) % 2 = 0 := by omega
  rw [compStep_even heven', compStep_even heven]
  omega

private theorem compStep_add_two_mul_odd {n t : ℕ} (hodd : n % 2 = 1) :
    compStep (n + 2 * t) = compStep n + 3 * t := by
  have hodd' : (n + 2 * t) % 2 = 1 := by omega
  rw [compStep_odd hodd', compStep_odd hodd]
  omega

/-- Modular invariance of the parity-vector odd count mod `2^k`. -/
theorem compOddCount_add_pow_two (k n q : ℕ) :
    compOddCount k (n + 2 ^ k * q) = compOddCount k n := by
  induction k generalizing n q with
  | zero => rfl
  | succ k ih =>
    have hsplit : n + 2 ^ (k + 1) * q = n + 2 * (2 ^ k * q) := by ring
    rw [hsplit]
    simp only [compOddCount]
    by_cases heven : n % 2 = 0
    · have heven' : (n + 2 * (2 ^ k * q)) % 2 = 0 := by omega
      simp only [heven, heven', ↓reduceIte, zero_add]
      rw [compStep_add_two_mul_even heven]
      exact ih (compStep n) q
    · have hodd : n % 2 = 1 := by omega
      have hne' : ¬ (n + 2 * (2 ^ k * q)) % 2 = 0 := by omega
      simp only [heven, hne', ↓reduceIte]
      rw [compStep_add_two_mul_odd hodd, show 3 * (2 ^ k * q) = 2 ^ k * (3 * q) by ring]
      rw [ih (compStep n) (3 * q)]

/-- Modular invariance of the Terras affine constant mod `2^k`. -/
theorem compConst_add_pow_two (k n q : ℕ) :
    compConst k (n + 2 ^ k * q) = compConst k n := by
  induction k generalizing n q with
  | zero => rfl
  | succ k ih =>
    have hsplit : n + 2 ^ (k + 1) * q = n + 2 * (2 ^ k * q) := by ring
    rw [hsplit]
    simp only [compConst]
    by_cases heven : n % 2 = 0
    · have heven' : (n + 2 * (2 ^ k * q)) % 2 = 0 := by omega
      simp only [heven, heven', ↓reduceIte]
      rw [compStep_add_two_mul_even heven, ih (compStep n) q]
    · have hodd : n % 2 = 1 := by omega
      have hne' : ¬ (n + 2 * (2 ^ k * q)) % 2 = 0 := by omega
      simp only [heven, hne', ↓reduceIte]
      rw [compStep_add_two_mul_odd hodd, show 3 * (2 ^ k * q) = 2 ^ k * (3 * q) by ring,
          compOddCount_add_pow_two k (compStep n) (3 * q), ih (compStep n) (3 * q)]

/-- Exact Terras periodicity theorem for the `k`-th iterate of `compStep` on residue classes
mod `2^k`. -/
theorem compIter_add_pow_two (k n q : ℕ) :
    (compStep^[k]) (n + 2 ^ k * q) = (compStep^[k]) n + 3 ^ compOddCount k n * q := by
  induction k generalizing n q with
  | zero => simp [compOddCount]
  | succ k ih =>
    have hsplit : n + 2 ^ (k + 1) * q = n + 2 * (2 ^ k * q) := by ring
    rw [hsplit, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [compOddCount]
    by_cases heven : n % 2 = 0
    · simp only [heven, ↓reduceIte, zero_add]
      rw [compStep_add_two_mul_even heven]
      exact ih (compStep n) q
    · have hodd : n % 2 = 1 := by omega
      simp only [heven, ↓reduceIte]
      rw [compStep_add_two_mul_odd hodd, show 3 * (2 ^ k * q) = 2 ^ k * (3 * q) by ring,
          ih (compStep n) (3 * q), pow_add, pow_one]
      ring

theorem compOddCount_mod (k n : ℕ) : compOddCount k (n % 2 ^ k) = compOddCount k n := by
  conv_rhs => rw [← Nat.mod_add_div n (2 ^ k)]
  exact (compOddCount_add_pow_two k (n % 2 ^ k) (n / 2 ^ k)).symm

theorem compConst_mod (k n : ℕ) : compConst k (n % 2 ^ k) = compConst k n := by
  conv_rhs => rw [← Nat.mod_add_div n (2 ^ k)]
  exact (compConst_add_pow_two k (n % 2 ^ k) (n / 2 ^ k)).symm

end CompressedCollatz

/-!
## 4. Exact Syracuse Affine Identity and Syracuse Cycle Equation
-/

/-- Cumulative 2-adic valuation sum `S_k(n) = ∑_{j < k} v₂(3 * S^j(n) + 1)`. -/
def syracuseExpSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => syracuseExpSum k n + syracuseVal (syracuseIter k n)

/-- Affine numerator `C_k(n) = ∑_{j < k} 3^(k - 1 - j) * 2^(S_j(n))` satisfying
`2^(S_k(n)) * S^k(n) = 3^k * n + C_k(n)`. -/
def syracuseNum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => 3 * syracuseNum k n + 2 ^ syracuseExpSum k n

section SyracuseCycleEquation

theorem syracuseExpSum_eq_sum (k n : ℕ) :
    syracuseExpSum k n = ∑ j ∈ Finset.range k, syracuseVal (syracuseIter j n) := by
  induction k with
  | zero => simp [syracuseExpSum]
  | succ k ih =>
    rw [syracuseExpSum, ih, Finset.sum_range_succ]

theorem syracuseNum_eq_sum (k n : ℕ) :
    syracuseNum k n = ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ syracuseExpSum j n := by
  induction k with
  | zero => simp [syracuseNum]
  | succ k ih =>
    rw [syracuseNum, ih, Finset.sum_range_succ, Finset.mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hlt : j < k := Finset.mem_range.mp hj
    have hexp : k - j = (k - 1 - j) + 1 := by omega
    rw [hexp, pow_succ']
    ring

theorem syracuseExpSum_ge_of_odd {n : ℕ} (hodd : Odd n) (k : ℕ) :
    k ≤ syracuseExpSum k n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [syracuseExpSum]
    have hv : 0 < syracuseVal (syracuseIter k n) :=
      syracuseVal_pos (syracuseIter_mod_two (Nat.odd_iff.mp hodd) k)
    omega

theorem syracuseExpSum_strictMono_of_odd {n : ℕ} (hodd : Odd n) :
    StrictMono (fun k => syracuseExpSum k n) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [syracuseExpSum]
  have hv : 0 < syracuseVal (syracuseIter k n) :=
    syracuseVal_pos (syracuseIter_mod_two (Nat.odd_iff.mp hodd) k)
  omega

theorem syracuseNum_pos {k n : ℕ} (hk : 0 < k) : 0 < syracuseNum k n := by
  cases k with
  | zero => omega
  | succ k =>
    rw [syracuseNum]
    have hpow : 0 < 2 ^ syracuseExpSum k n := Nat.two_pow_pos _
    omega

/-- Exact Syracuse affine identity:
`2^(syracuseExpSum k n) * syracuseIter k n = 3^k * n + syracuseNum k n`. -/
theorem syracuse_affine (k n : ℕ) :
    2 ^ syracuseExpSum k n * syracuseIter k n = 3 ^ k * n + syracuseNum k n := by
  induction k with
  | zero => simp [syracuseExpSum, syracuseNum]
  | succ k ih =>
    rw [syracuseExpSum, syracuseNum, syracuseIter_succ', pow_add, mul_assoc,
      syracuseVal_mul_syracuseStep]
    calc
      2 ^ syracuseExpSum k n * (3 * syracuseIter k n + 1)
          = 3 * (2 ^ syracuseExpSum k n * syracuseIter k n) + 2 ^ syracuseExpSum k n := by ring
      _ = 3 * (3 ^ k * n + syracuseNum k n) + 2 ^ syracuseExpSum k n := by rw [ih]
      _ = 3 ^ (k + 1) * n + (3 * syracuseNum k n + 2 ^ syracuseExpSum k n) := by ring

theorem syracuse_cycle_pow_lt {k n : ℕ} (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    3 ^ k < 2 ^ syracuseExpSum k n := by
  have haff := syracuse_affine k n
  rw [hcyc] at haff
  have hnum : 0 < syracuseNum k n := syracuseNum_pos hk
  have hmul : 3 ^ k * n < 2 ^ syracuseExpSum k n * n := by omega
  exact Nat.lt_of_mul_lt_mul_right hmul

theorem syracuse_cycle_eq {k n : ℕ} (hcyc : syracuseIter k n = n) :
    n * (2 ^ syracuseExpSum k n - 3 ^ k) = syracuseNum k n := by
  have haff := syracuse_affine k n
  rw [hcyc] at haff
  rw [Nat.mul_sub_left_distrib, mul_comm n (2 ^ syracuseExpSum k n),
    mul_comm n (3 ^ k), haff, Nat.add_sub_cancel_left]

/-- The **Syracuse Cycle Equation**: for any odd `n > 0` lying on a `k`-cycle (`k > 0`) of
`syracuseStep`, we have `3^k < 2^(syracuseExpSum k n)` and
`n * (2^(syracuseExpSum k n) - 3^k) = syracuseNum k n`. -/
theorem syracuse_cycle_equation {k n : ℕ} (_hn : 0 < n) (_hodd : Odd n) (hk : 0 < k)
    (hcyc : syracuseIter k n = n) :
    3 ^ k < 2 ^ syracuseExpSum k n ∧
      n * (2 ^ syracuseExpSum k n - 3 ^ k) = syracuseNum k n :=
  ⟨syracuse_cycle_pow_lt hk hcyc, syracuse_cycle_eq hcyc⟩

theorem syracuse_cycle_dvd {k n : ℕ} (hcyc : syracuseIter k n = n) :
    (2 ^ syracuseExpSum k n - 3 ^ k) ∣ syracuseNum k n :=
  ⟨n, by rw [mul_comm, syracuse_cycle_eq hcyc]⟩

end SyracuseCycleEquation

end
