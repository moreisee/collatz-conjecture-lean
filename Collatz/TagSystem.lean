module

public import Collatz.Core

/-!
# De Mol (2008) 3-Symbol 2-Tag System Equivalence for Collatz

This module formalizes Liesbeth De Mol's (2008) exact simulation of the compressed Collatz map
`compStep` by a 3-symbol 2-tag system over `{a, b, c}` with productions:
- `a ↦ bc`
- `b ↦ a`
- `c ↦ aaa`

At each step, a 2-tag system halts if the word has length `< 2`; otherwise it deletes the first
two symbols and appends `tagProd` of the first symbol to the end of the word.

## Main Theorems

- `tagRun_even`: `tagRun (2 * k) (repA (2 * k)) = some (repA k)` for all `k : ℕ`.
- `tagRun_odd`: `tagRun (2 * k + 2) (repA (2 * k + 1)) = some (repA (3 * k + 2))` for `1 ≤ k`.
- `tagRun_compStep`: for `2 ≤ n`, `tagRun (tagMacroSteps n) (repA n) = some (repA (compStep n))`
  (with every intermediate word having length `≥ 2`, zero premature halts).
- `tagRun_compIter_exact`: exact closed-form tag-step count `tagTotalSteps k n` matching
  `compIter k n` whenever no intermediate iterate equals `1`.
- `reachesOne_iff_tagHalts`: for all `0 < n`, `ReachesOne n ↔ TagHalts (List.replicate n TagSym.a)`.
- `collatzConjecture_iff_tagHalts`:
  `CollatzConjecture ↔ ∀ n : ℕ, 0 < n → TagHalts (List.replicate n TagSym.a)`.

Reference: L. De Mol (2008), *Tag systems and Collatz-like functions*,
Theoretical Computer Science 390(1), 92–101.
-/

@[expose] public section

/-!
## 1. 3-Symbol 2-Tag System Definitions
-/

/-- The 3-symbol alphabet `{a, b, c}` of De Mol's (2008) Collatz 2-tag system. -/
inductive TagSym
  | a
  | b
  | c
  deriving DecidableEq, Repr

/-- Production rules of De Mol's (2008) 2-tag system: `a ↦ bc`, `b ↦ a`, `c ↦ aaa`. -/
def tagProd : TagSym → List TagSym
  | .a => [.b, .c]
  | .b => [.a]
  | .c => [.a, .a, .a]

/-- Single step of the 2-tag system: returns `none` (halted) iff the word has length `< 2`;
otherwise deletes the first two symbols and appends `tagProd head`. -/
def tagStep : List TagSym → Option (List TagSym)
  | x :: _ :: rest => some (rest ++ tagProd x)
  | _ => none

/-- Iterated `t`-step execution of the 2-tag system, propagating `none` once halted. -/
def tagRun : ℕ → List TagSym → Option (List TagSym)
  | 0, w => some w
  | t + 1, w => (tagStep w).bind (tagRun t)

/-- The 2-tag system halts from word `w` iff it reaches a halting state (`tagRun t w = none`
for some `t`, equivalently reaches a word of length `< 2`). -/
def TagHalts (w : List TagSym) : Prop :=
  ∃ t : ℕ, tagRun t w = none

/-- Exact tag steps required for one compressed Collatz macro-step on `a^n` (`n ≥ 2`):
`n` steps if `n` is even, `n + 1` steps if `n` is odd. -/
def tagMacroSteps (n : ℕ) : ℕ :=
  if n % 2 = 0 then n else n + 1

/-- Exact cumulative tag steps simulating `k` compressed Collatz steps from `n`. -/
def tagTotalSteps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => tagMacroSteps n + tagTotalSteps k (compStep n)

/-!
## 2. Basic Properties of `tagStep`, `tagRun`, and `TagHalts`
-/

section TagBasics

theorem tagStep_eq_none_iff (w : List TagSym) : tagStep w = none ↔ w.length < 2 := by
  cases w with
  | nil => simp [tagStep]
  | cons x rest =>
    cases rest with
    | nil => simp [tagStep]
    | cons y tl => simp [tagStep]

theorem tagRun_zero (w : List TagSym) : tagRun 0 w = some w := rfl

theorem tagRun_succ (t : ℕ) (w : List TagSym) :
    tagRun (t + 1) w = (tagStep w).bind (tagRun t) := rfl

theorem tagRun_one (w : List TagSym) : tagRun 1 w = tagStep w := by
  cases h : tagStep w <;> simp [tagRun, h]

theorem tagRun_add (t₁ t₂ : ℕ) (w : List TagSym) :
    tagRun (t₁ + t₂) w = (tagRun t₁ w).bind (tagRun t₂) := by
  induction t₁ generalizing w with
  | zero => simp [tagRun]
  | succ t₁ ih =>
    rw [Nat.succ_add, tagRun_succ, tagRun_succ]
    cases h : tagStep w with
    | none => rfl
    | some w' =>
      simp only [Option.bind_some]
      exact ih w'

theorem tagRun_eq_none_of_le {t₁ t₂ : ℕ} {w : List TagSym}
    (hle : t₁ ≤ t₂) (h : tagRun t₁ w = none) : tagRun t₂ w = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [tagRun_add, h]
  rfl

theorem tagRun_some_ne_none_of_le {t₁ t₂ : ℕ} {w w' : List TagSym}
    (hle : t₁ ≤ t₂) (h : tagRun t₂ w = some w') : tagRun t₁ w ≠ none := by
  intro hnone
  have := tagRun_eq_none_of_le hle hnone
  rw [this] at h
  cases h

/-- Any intermediate configuration strictly before a `some` result has length `≥ 2`. -/
theorem tagRun_intermediate_length_ge_two {t i : ℕ} {w w' wi : List TagSym}
    (hlt : i < t) (hrun : tagRun t w = some w') (hi : tagRun i w = some wi) :
    2 ≤ wi.length := by
  have hne : tagRun (i + 1) w ≠ none := tagRun_some_ne_none_of_le hlt hrun
  rw [tagRun_add, hi, Option.bind_some, tagRun_one] at hne
  have hnotlt : ¬ wi.length < 2 := by
    intro hlt2
    exact hne ((tagStep_eq_none_iff wi).mpr hlt2)
  omega

/-- Equivalent characterization of `TagHalts`: reaching a word of length `< 2`. -/
theorem tagHalts_iff_exists_short (w : List TagSym) :
    TagHalts w ↔ ∃ t : ℕ, ∃ w' : List TagSym, tagRun t w = some w' ∧ w'.length < 2 := by
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing w with
    | zero => simp [tagRun] at ht
    | succ t ih =>
      rw [tagRun_succ] at ht
      cases hstep : tagStep w with
      | none =>
        exact ⟨0, w, rfl, (tagStep_eq_none_iff w).mp hstep⟩
      | some w₁ =>
        rw [hstep, Option.bind_some] at ht
        rcases ih w₁ ht with ⟨t', w', ht', hlen⟩
        refine ⟨t' + 1, w', ?_, hlen⟩
        rw [tagRun_succ, hstep, Option.bind_some]
        exact ht'
  · rintro ⟨t, w', hrun, hlen⟩
    refine ⟨t + 1, ?_⟩
    rw [tagRun_add, hrun, Option.bind_some, tagRun_one]
    exact (tagStep_eq_none_iff w').mpr hlen

theorem tagHalts_of_length_lt_two {w : List TagSym} (h : w.length < 2) : TagHalts w :=
  ⟨1, by rw [tagRun_one]; exact (tagStep_eq_none_iff w).mpr h⟩

theorem tagHalts_iff_of_tagRun_some {t : ℕ} {w w' : List TagSym}
    (h : tagRun t w = some w') : TagHalts w ↔ TagHalts w' := by
  constructor
  · rintro ⟨u, hu⟩
    have hlt : t < u := by
      by_contra hle
      have hge : u ≤ t := Nat.le_of_not_lt hle
      have := tagRun_eq_none_of_le hge hu
      rw [this] at h
      cases h
    refine ⟨u - t, ?_⟩
    have hsplit : t + (u - t) = u := Nat.add_sub_of_le (Nat.le_of_lt hlt)
    rw [← hsplit, tagRun_add, h, Option.bind_some] at hu
    exact hu
  · rintro ⟨u, hu⟩
    refine ⟨t + u, ?_⟩
    rw [tagRun_add, h, Option.bind_some]
    exact hu

end TagBasics

/-!
## 3. Word Helpers and Exact Macro-Step Lemmas
-/

section MacroSteps

/-- `repA n` is the unary word `a^n` encoding `n : ℕ`. -/
def repA (n : ℕ) : List TagSym :=
  List.replicate n .a

/-- `repBC k` is `(bc)^k`. -/
def repBC : ℕ → List TagSym
  | 0 => []
  | k + 1 => .b :: .c :: repBC k

/-- `repCB k` is `(cb)^k`. -/
def repCB : ℕ → List TagSym
  | 0 => []
  | k + 1 => .c :: .b :: repCB k

theorem repA_eq_replicate (n : ℕ) : repA n = List.replicate n .a := rfl

theorem repA_zero : repA 0 = [] := rfl

theorem repA_succ (n : ℕ) : repA (n + 1) = .a :: repA n := rfl

theorem repA_add (m n : ℕ) : repA (m + n) = repA m ++ repA n :=
  List.replicate_add (m := m) (n := n) (a := TagSym.a)

/-- Consuming `k` pairs of `a` at the front turns `a^(2k) ++ w` into `w ++ (bc)^k` in `k` steps. -/
theorem tagRun_repA_even_append (k : ℕ) (w : List TagSym) :
    tagRun k (repA (2 * k) ++ w) = some (w ++ repBC k) := by
  induction k generalizing w with
  | zero => simp [repA, repBC, tagRun]
  | succ k ih =>
    have hrew : repA (2 * (k + 1)) ++ w = .a :: .a :: (repA (2 * k) ++ w) := by
      have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h2, repA_succ, repA_succ]
      rfl
    rw [hrew, tagRun_succ]
    simp only [tagStep, tagProd, Option.bind_some, List.append_assoc]
    rw [ih (w ++ [TagSym.b, TagSym.c])]
    simp [repBC, List.append_assoc]

/-- Consuming `(bc)^k` at the front turns `(bc)^k ++ w` into `w ++ a^k` in `k` steps. -/
theorem tagRun_repBC_append (k : ℕ) (w : List TagSym) :
    tagRun k (repBC k ++ w) = some (w ++ repA k) := by
  induction k generalizing w with
  | zero => simp [repBC, repA, tagRun]
  | succ k ih =>
    rw [show repBC (k + 1) ++ w = .b :: .c :: (repBC k ++ w) from rfl, tagRun_succ]
    simp only [tagStep, tagProd, Option.bind_some, List.append_assoc]
    rw [ih (w ++ [TagSym.a])]
    simp [repA_succ, List.append_assoc]

/-- Consuming `(cb)^k` at the front turns `(cb)^k ++ w` into `w ++ a^(3k)` in `k` steps. -/
theorem tagRun_repCB_append (k : ℕ) (w : List TagSym) :
    tagRun k (repCB k ++ w) = some (w ++ repA (3 * k)) := by
  induction k generalizing w with
  | zero => simp [repCB, repA, tagRun]
  | succ k ih =>
    rw [show repCB (k + 1) ++ w = .c :: .b :: (repCB k ++ w) from rfl, tagRun_succ]
    simp only [tagStep, tagProd, Option.bind_some, List.append_assoc]
    rw [ih (w ++ [TagSym.a, TagSym.a, TagSym.a])]
    have h3 : 3 * (k + 1) = 3 * k + 1 + 1 + 1 := by omega
    rw [h3, repA_succ, repA_succ, repA_succ]
    simp [List.append_assoc]

/-- Structural identity `c :: (bc)^k ++ [b, c] = (cb)^(k+1) ++ [c]`. -/
theorem c_cons_repBC_append_bc (k : ℕ) :
    (.c :: repBC k) ++ [.b, .c] = repCB (k + 1) ++ [.c] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change .c :: .b :: ((.c :: repBC k) ++ [.b, .c]) = .c :: .b :: (repCB (k + 1) ++ [.c])
    rw [ih]

/-- **Exact Even Macro-Step**: `a^(2k)` transitions to `a^k` in `2k` tag steps without halting. -/
theorem tagRun_even (k : ℕ) :
    tagRun (2 * k) (repA (2 * k)) = some (repA k) := by
  have h1 : tagRun k (repA (2 * k)) = some (repBC k) := by
    simpa using tagRun_repA_even_append k []
  have h2 : tagRun k (repBC k) = some (repA k) := by
    simpa using tagRun_repBC_append k []
  calc
    tagRun (2 * k) (repA (2 * k))
        = tagRun (k + k) (repA (2 * k)) := by congr 1; omega
    _   = (tagRun k (repA (2 * k))).bind (tagRun k) := tagRun_add k k _
    _   = some (repA k) := by rw [h1, Option.bind_some, h2]

/-- **Exact Odd Macro-Step**: for `k ≥ 1`, `a^(2k + 1)` transitions to `a^(3k + 2)` in `2k + 2`
tag steps without halting. -/
theorem tagRun_odd (k : ℕ) (hk : 1 ≤ k) :
    tagRun (2 * k + 2) (repA (2 * k + 1)) = some (repA (3 * k + 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsteps : 2 * (1 + m) + 2 = (1 + m) + (1 + ((1 + m) + 1)) := by omega
  rw [hsteps]
  -- Phase 1: `a^(2*(1+m)+1) = a^(2*(1+m)) ++ [a]` → `a :: (bc)^(1+m)` in `1 + m` steps
  have h1 : tagRun (1 + m) (repA (2 * (1 + m) + 1)) = some (.a :: repBC (1 + m)) := by
    rw [repA_add]
    simpa [repA] using tagRun_repA_even_append (1 + m) [.a]
  -- Phase 2: `a :: (bc)^(1+m)` → `(cb)^(1+m) ++ [c]` in 1 step
  have h2 : tagRun 1 (.a :: repBC (1 + m)) = some (repCB (1 + m) ++ [.c]) := by
    rw [tagRun_one, show 1 + m = m + 1 by omega]
    simp only [repBC, tagStep, tagProd]
    exact congrArg some (c_cons_repBC_append_bc m)
  -- Phase 3: `(cb)^(1+m) ++ [c]` → `c :: a^(3*(1+m))` in `1 + m` steps
  have h3 : tagRun (1 + m) (repCB (1 + m) ++ [.c]) = some (.c :: repA (3 * (1 + m))) := by
    simpa using tagRun_repCB_append (1 + m) [.c]
  -- Phase 4: `c :: a^(3*(1+m))` → `a^(3*(1+m) + 2)` in 1 step
  have h4 : tagRun 1 (.c :: repA (3 * (1 + m))) = some (repA (3 * (1 + m) + 2)) := by
    rw [tagRun_one]
    have hsplit : 3 * (1 + m) = (3 * m + 2) + 1 := by omega
    have htarget : 3 * (1 + m) + 2 = (3 * m + 2) + 3 := by omega
    conv_lhs => rw [hsplit, repA_succ]
    simp only [tagStep, tagProd]
    rw [htarget, repA_add (3 * m + 2) 3]
    rfl
  rw [tagRun_add, h1, Option.bind_some, tagRun_add, h2, Option.bind_some,
      tagRun_add, h3, Option.bind_some, h4]

/-- **Unified Macro-Step Theorem**: for every `n ≥ 2`, `a^n` transitions cleanly in
`tagMacroSteps n` steps to `a^(compStep n)` without halting prematurely. -/
theorem tagRun_compStep {n : ℕ} (hn : 2 ≤ n) :
    tagRun (tagMacroSteps n) (repA n) = some (repA (compStep n)) := by
  by_cases heven : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have hms : tagMacroSteps (2 * k) = 2 * k := by simp [tagMacroSteps]
    have hcs : compStep (2 * k) = k := by rw [compStep_even (by omega)]; omega
    rw [hms, hcs]
    exact tagRun_even k
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hms : tagMacroSteps (2 * k + 1) = 2 * k + 2 := by
      simp [tagMacroSteps]
    have hcs : compStep (2 * k + 1) = 3 * k + 2 := by
      rw [compStep_odd (by omega)]; omega
    rw [hms, hcs]
    exact tagRun_odd k hk1

theorem tagMacroSteps_pos {n : ℕ} (hn : 2 ≤ n) : 0 < tagMacroSteps n := by
  unfold tagMacroSteps
  split <;> omega

/-- **Exact Iterated Simulation**: if `compIter j n ≥ 2` for all `j < k`, then `a^n` transitions
in exactly `tagTotalSteps k n` tag steps to `a^(compIter k n)` without halting early. -/
theorem tagRun_compIter_exact (k n : ℕ) (hge : ∀ j < k, 2 ≤ compIter j n) :
    tagRun (tagTotalSteps k n) (repA n) = some (repA (compIter k n)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have hn2 : 2 ≤ n := by simpa [compIter_zero] using hge 0 (Nat.zero_lt_succ k)
    have hge' : ∀ j < k, 2 ≤ compIter j (compStep n) := by
      intro j hj
      have := hge (j + 1) (Nat.succ_lt_succ hj)
      simpa [compIter_succ] using this
    rw [tagTotalSteps, tagRun_add, tagRun_compStep hn2, Option.bind_some, compIter_succ]
    exact ih (compStep n) hge'

end MacroSteps

/-!
## 4. De Mol (2008) Halting Equivalence Theorems
-/

section HaltingEquivalence

/-- Base halting case: `a^1 = [a]` halts immediately (`length = 1 < 2`). -/
theorem tagHalts_repA_one : TagHalts (repA 1) :=
  tagHalts_of_length_lt_two (by decide)

/-- Forward direction: `CompReachesOne n → TagHalts (repA n)` for all `n > 0`. -/
theorem tagHalts_of_compReachesOne {n : ℕ} (hn : 0 < n) (h : CompReachesOne n) :
    TagHalts (repA n) := by
  rcases h with ⟨k, hk⟩
  induction k generalizing n with
  | zero =>
    rw [compIter_zero] at hk
    rw [hk]
    exact tagHalts_repA_one
  | succ k ih =>
    by_cases hn1 : n = 1
    · rw [hn1]; exact tagHalts_repA_one
    · have hn2 : 2 ≤ n := by omega
      rw [compIter_succ] at hk
      exact (tagHalts_iff_of_tagRun_some (tagRun_compStep hn2)).mpr
        (ih (compStep_pos hn) hk)

/-- Backward direction: `TagHalts (repA n) → CompReachesOne n` for all `n > 0`
(proved by strong induction on the halting step count `t`). -/
theorem compReachesOne_of_tagHalts {n : ℕ} (hn : 0 < n) (h : TagHalts (repA n)) :
    CompReachesOne n := by
  rcases h with ⟨t, ht⟩
  induction t using Nat.strong_induction_on generalizing n with
  | ind t ih =>
    by_cases hn1 : n = 1
    · exact ⟨0, by simp [compIter_zero, hn1]⟩
    · have hn2 : 2 ≤ n := by omega
      have hstep := tagRun_compStep hn2
      have hspos : 0 < tagMacroSteps n := tagMacroSteps_pos hn2
      have hlt : tagMacroSteps n < t := by
        by_contra hle
        have hge : t ≤ tagMacroSteps n := Nat.le_of_not_lt hle
        have hnone := tagRun_eq_none_of_le hge ht
        rw [hnone] at hstep
        cases hstep
      have hrem_lt : t - tagMacroSteps n < t := Nat.sub_lt (by omega) hspos
      have hrem : tagRun (t - tagMacroSteps n) (repA (compStep n)) = none := by
        have hsplit : tagMacroSteps n + (t - tagMacroSteps n) = t :=
          Nat.add_sub_of_le (Nat.le_of_lt hlt)
        rw [← hsplit, tagRun_add, hstep, Option.bind_some] at ht
        exact ht
      rcases ih (t - tagMacroSteps n) hrem_lt (compStep_pos hn) hrem with ⟨k, hk⟩
      exact ⟨k + 1, by rw [compIter_succ]; exact hk⟩

/-- **De Mol (2008) Compressed Equivalence**: for every `n > 0`,
`CompReachesOne n ↔ TagHalts (List.replicate n TagSym.a)`. -/
theorem compReachesOne_iff_tagHalts (n : ℕ) (hn : 0 < n) :
    CompReachesOne n ↔ TagHalts (List.replicate n TagSym.a) :=
  ⟨tagHalts_of_compReachesOne hn, compReachesOne_of_tagHalts hn⟩

/-- **De Mol (2008) Pointwise Halting Equivalence**: for every `n > 0`,
`ReachesOne n ↔ TagHalts (List.replicate n TagSym.a)`. -/
theorem reachesOne_iff_tagHalts (n : ℕ) (hn : 0 < n) :
    ReachesOne n ↔ TagHalts (List.replicate n TagSym.a) :=
  (reachesOne_iff_compReachesOne hn).trans (compReachesOne_iff_tagHalts n hn)

/-- **De Mol (2008) Global Collatz Equivalence**: the Collatz conjecture is equivalent to the
halting of De Mol's 3-symbol 2-tag system on every nonempty unary input `a^n` (`n > 0`). -/
theorem collatzConjecture_iff_tagHalts :
    CollatzConjecture ↔ ∀ n : ℕ, 0 < n → TagHalts (List.replicate n TagSym.a) := by
  constructor
  · intro h n hn
    exact (reachesOne_iff_tagHalts n hn).mp (h n hn)
  · intro h n hn
    exact (reachesOne_iff_tagHalts n hn).mpr (h n hn)

/-- Concrete halting-word guarantee: whenever `ReachesOne n` (`n > 0`), the 2-tag system reaches
the exact 1-symbol halting word `[TagSym.a]` (never the empty word `[]`). -/
theorem tagRun_reaches_singleton_a_of_reachesOne {n : ℕ} (hn : 0 < n) (h : ReachesOne n) :
    ∃ t : ℕ, tagRun t (List.replicate n TagSym.a) = some [.a] := by
  rcases (reachesOne_iff_compReachesOne hn).mp h with ⟨k, hk⟩
  clear h
  induction k generalizing n with
  | zero =>
    rw [compIter_zero] at hk
    exact ⟨0, by rw [hk]; rfl⟩
  | succ k ih =>
    by_cases hn1 : n = 1
    · exact ⟨0, by rw [hn1]; rfl⟩
    · have hn2 : 2 ≤ n := by omega
      rw [compIter_succ] at hk
      rcases ih (compStep_pos hn) hk with ⟨t, ht⟩
      refine ⟨tagMacroSteps n + t, ?_⟩
      rw [tagRun_add, ← repA_eq_replicate, tagRun_compStep hn2, Option.bind_some]
      exact ht

end HaltingEquivalence
