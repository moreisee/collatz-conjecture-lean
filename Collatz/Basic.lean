module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Canonical Collatz (3n + 1) Definitions and Syracuse Equivalence

This file defines the canonical Collatz step function, its iterates, the `ReachesOne` predicate,
and the target proposition `CollatzConjecture : Prop`, together with the accelerated Syracuse map
and basic equivalence lemmas.
-/

@[expose] public section

/-- One step of the standard Collatz (`3n + 1`) map on `ℕ`. -/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The `k`-th iterate of `collatzStep` starting from `n`. -/
def collatzIter (k n : ℕ) : ℕ :=
  (collatzStep^[k]) n

/-- `n` reaches `1` under finitely many iterations of `collatzStep`. -/
def ReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, collatzIter k n = 1

/-- The Collatz conjecture: every positive natural number reaches `1`. -/
def CollatzConjecture : Prop :=
  ∀ n : ℕ, 0 < n → ReachesOne n

section CollatzBasic

theorem collatzStep_even {n : ℕ} (h : n % 2 = 0) : collatzStep n = n / 2 := by
  simp [collatzStep, h]

theorem collatzStep_odd {n : ℕ} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  simp [collatzStep, h]

theorem collatzStep_pos {n : ℕ} (hn : 0 < n) : 0 < collatzStep n := by
  unfold collatzStep
  split <;> omega

@[simp]
theorem collatzIter_zero (n : ℕ) : collatzIter 0 n = n :=
  rfl

theorem collatzIter_succ (k n : ℕ) :
    collatzIter (k + 1) n = collatzIter k (collatzStep n) :=
  Function.iterate_succ_apply collatzStep k n

theorem collatzIter_succ' (k n : ℕ) :
    collatzIter (k + 1) n = collatzStep (collatzIter k n) :=
  Function.iterate_succ_apply' collatzStep k n

theorem collatzIter_add (j k n : ℕ) :
    collatzIter (j + k) n = collatzIter j (collatzIter k n) :=
  Function.iterate_add_apply collatzStep j k n

theorem collatzIter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < collatzIter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [collatzIter_succ]
    exact ih (collatzStep_pos hn)

theorem reachesOne_one : ReachesOne 1 :=
  ⟨0, rfl⟩

theorem reachesOne_of_collatzStep {n : ℕ} (h : ReachesOne (collatzStep n)) : ReachesOne n := by
  rcases h with ⟨k, hk⟩
  exact ⟨k + 1, by rw [collatzIter_succ, hk]⟩

theorem reachesOne_of_collatzIter {k n : ℕ} (h : ReachesOne (collatzIter k n)) : ReachesOne n := by
  rcases h with ⟨j, hj⟩
  exact ⟨j + k, by rw [collatzIter_add, hj]⟩

end CollatzBasic

/-!
## 2-adic Valuation, Odd Part, and Accelerated Syracuse Map
-/

/-- Fuel-bounded structural helper computing the 2-adic valuation of `n`. -/
def twoValAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 0 then twoValAux fuel (n / 2) + 1 else 0

/-- Fuel-bounded structural helper computing the odd part of `n`. -/
def stripTwosAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then stripTwosAux fuel (n / 2) else n

/-- The 2-adic valuation of `n` (number of factors of `2` dividing `n`; `0` when `n = 0`). -/
def twoVal (n : ℕ) : ℕ :=
  twoValAux n n

/-- The odd part of `n`, obtained by dividing out all factors of `2` (`0` when `n = 0`). -/
def stripTwos (n : ℕ) : ℕ :=
  stripTwosAux n n

/-- The exponent `v₂(3n + 1)` of `2` removed in one accelerated Syracuse step. -/
def syracuseVal (n : ℕ) : ℕ :=
  twoVal (3 * n + 1)

/-- The accelerated Syracuse map `S(n) = (3n + 1) / 2^{v₂(3n + 1)}`. -/
def syracuseStep (n : ℕ) : ℕ :=
  stripTwos (3 * n + 1)

/-- The `k`-th iterate of `syracuseStep` starting from `n`. -/
def syracuseIter (k n : ℕ) : ℕ :=
  (syracuseStep^[k]) n

/-- `n` reaches `1` under finitely many iterations of `syracuseStep`. -/
def SyracuseReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, syracuseIter k n = 1

/-- The Syracuse formulation of the Collatz conjecture on odd natural numbers. -/
def SyracuseConjecture : Prop :=
  ∀ n : ℕ, n % 2 = 1 → SyracuseReachesOne n

/-- The exact number of `collatzStep` steps corresponding to `k` iterations of `syracuseStep`
starting from an odd number `n`. -/
def syracuseCollatzSteps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => syracuseCollatzSteps k (syracuseStep n) + (syracuseVal n + 1)

section TwoValAndStripTwos

private theorem twoValAux_eq_of_le {fuel₁ fuel₂ n : ℕ} (hn : 0 < n)
    (h₁ : n ≤ fuel₁) (h₂ : n ≤ fuel₂) :
    twoValAux fuel₁ n = twoValAux fuel₂ n := by
  induction fuel₁ generalizing fuel₂ n with
  | zero => omega
  | succ f₁ ih =>
    cases fuel₂ with
    | zero => omega
    | succ f₂ =>
      simp only [twoValAux]
      split
      · congr 1
        exact ih (by omega) (by omega) (by omega)
      · rfl

private theorem stripTwosAux_eq_of_le {fuel₁ fuel₂ n : ℕ} (hn : 0 < n)
    (h₁ : n ≤ fuel₁) (h₂ : n ≤ fuel₂) :
    stripTwosAux fuel₁ n = stripTwosAux fuel₂ n := by
  induction fuel₁ generalizing fuel₂ n with
  | zero => omega
  | succ f₁ ih =>
    cases fuel₂ with
    | zero => omega
    | succ f₂ =>
      simp only [stripTwosAux]
      split
      · exact ih (by omega) (by omega) (by omega)
      · rfl

@[simp]
theorem twoVal_zero : twoVal 0 = 0 :=
  rfl

@[simp]
theorem stripTwos_zero : stripTwos 0 = 0 :=
  rfl

theorem twoVal_even {n : ℕ} (hn : n ≠ 0) (heven : n % 2 = 0) :
    twoVal n = twoVal (n / 2) + 1 := by
  cases n with
  | zero => contradiction
  | succ m =>
    unfold twoVal
    simp only [twoValAux, heven, ↓reduceIte]
    congr 1
    exact twoValAux_eq_of_le (by omega) (by omega) (le_refl _)

theorem twoVal_odd {n : ℕ} (hodd : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    unfold twoVal
    simp [twoValAux, hodd]

theorem stripTwos_even {n : ℕ} (hn : n ≠ 0) (heven : n % 2 = 0) :
    stripTwos n = stripTwos (n / 2) := by
  cases n with
  | zero => contradiction
  | succ m =>
    unfold stripTwos
    simp only [stripTwosAux, heven, ↓reduceIte]
    exact stripTwosAux_eq_of_le (by omega) (by omega) (le_refl _)

theorem stripTwos_odd_self {n : ℕ} (hodd : n % 2 = 1) : stripTwos n = n := by
  cases n with
  | zero => omega
  | succ m =>
    unfold stripTwos
    simp [stripTwosAux, hodd]

theorem twoVal_mul_stripTwos (n : ℕ) : 2 ^ twoVal n * stripTwos n = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases heven : n % 2 = 0
      · rw [twoVal_even h0 heven, stripTwos_even h0 heven, pow_succ', mul_assoc]
        have hih := ih (n / 2) (by omega)
        rw [hih]
        omega
      · have hodd : n % 2 = 1 := by omega
        rw [twoVal_odd hodd, stripTwos_odd_self hodd]
        simp

theorem stripTwos_eq_div (n : ℕ) : stripTwos n = n / 2 ^ twoVal n := by
  have h := twoVal_mul_stripTwos n
  have hpos : 0 < 2 ^ twoVal n := Nat.two_pow_pos (twoVal n)
  calc
    stripTwos n = (2 ^ twoVal n * stripTwos n) / 2 ^ twoVal n :=
      (Nat.mul_div_cancel_left (stripTwos n) hpos).symm
    _ = n / 2 ^ twoVal n := by rw [h]

theorem stripTwos_mod_two {n : ℕ} (hn : 0 < n) : stripTwos n % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases heven : n % 2 = 0
    · have hne : n ≠ 0 := by omega
      rw [stripTwos_even hne heven]
      exact ih (n / 2) (by omega) (by omega)
    · have hodd : n % 2 = 1 := by omega
      rw [stripTwos_odd_self hodd]
      exact hodd

theorem stripTwos_pos {n : ℕ} (hn : 0 < n) : 0 < stripTwos n := by
  have h := stripTwos_mod_two hn
  omega

theorem twoVal_eq_factorization (n : ℕ) : twoVal n = n.factorization 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases heven : n % 2 = 0
      · have hne2 : n / 2 ≠ 0 := by omega
        have hmul : 2 * (n / 2) = n := by omega
        rw [twoVal_even h0 heven, ih (n / 2) (by omega)]
        conv_rhs => rw [← hmul]
        rw [Nat.factorization_mul (by decide) hne2, Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two, Nat.add_comm]
      · have hodd : n % 2 = 1 := by omega
        rw [twoVal_odd hodd]
        have hndvd : ¬ (2 ∣ n) := by omega
        exact (Nat.factorization_eq_zero_of_not_dvd hndvd).symm

theorem collatzIter_twoVal (n : ℕ) : collatzIter (twoVal n) n = stripTwos n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases heven : n % 2 = 0
      · rw [twoVal_even h0 heven, stripTwos_even h0 heven, collatzIter_succ,
          collatzStep_even heven]
        exact ih (n / 2) (by omega)
      · have hodd : n % 2 = 1 := by omega
        rw [twoVal_odd hodd, stripTwos_odd_self hodd, collatzIter_zero]

end TwoValAndStripTwos

section SyracuseEquivalence

@[simp]
theorem syracuseIter_zero (n : ℕ) : syracuseIter 0 n = n :=
  rfl

theorem syracuseIter_succ (k n : ℕ) :
    syracuseIter (k + 1) n = syracuseIter k (syracuseStep n) :=
  Function.iterate_succ_apply syracuseStep k n

theorem syracuseIter_succ' (k n : ℕ) :
    syracuseIter (k + 1) n = syracuseStep (syracuseIter k n) :=
  Function.iterate_succ_apply' syracuseStep k n

theorem syracuseIter_add (j k n : ℕ) :
    syracuseIter (j + k) n = syracuseIter j (syracuseIter k n) :=
  Function.iterate_add_apply syracuseStep j k n

theorem syracuseVal_eq_factorization (n : ℕ) :
    syracuseVal n = (3 * n + 1).factorization 2 :=
  twoVal_eq_factorization (3 * n + 1)

theorem syracuseVal_mul_syracuseStep (n : ℕ) :
    2 ^ syracuseVal n * syracuseStep n = 3 * n + 1 :=
  twoVal_mul_stripTwos (3 * n + 1)

theorem syracuseStep_eq_div (n : ℕ) :
    syracuseStep n = (3 * n + 1) / 2 ^ syracuseVal n :=
  stripTwos_eq_div (3 * n + 1)

theorem syracuseStep_mod_two (n : ℕ) : syracuseStep n % 2 = 1 :=
  stripTwos_mod_two (by omega)

theorem syracuseStep_pos (n : ℕ) : 0 < syracuseStep n :=
  stripTwos_pos (by omega)

theorem syracuseVal_pos {n : ℕ} (hodd : n % 2 = 1) : 0 < syracuseVal n := by
  unfold syracuseVal
  rw [twoVal_even (by omega) (by omega)]
  omega

theorem syracuseVal_one : syracuseVal 1 = 2 :=
  rfl

theorem syracuseStep_one : syracuseStep 1 = 1 :=
  rfl

/-- One accelerated Syracuse step on an odd natural `n` equals `syracuseVal n + 1` steps of
`collatzStep`: one odd step (`n ↦ 3n + 1`) followed by `syracuseVal n` halving steps. -/
theorem collatzIter_syracuseStep {n : ℕ} (hodd : n % 2 = 1) :
    collatzIter (syracuseVal n + 1) n = syracuseStep n := by
  rw [collatzIter_succ, collatzStep_odd hodd]
  exact collatzIter_twoVal (3 * n + 1)

/-- `k` iterations of `syracuseStep` from an odd natural `n` coincide with
`syracuseCollatzSteps k n` iterations of `collatzStep`. -/
theorem collatzIter_syracuseCollatzSteps {n : ℕ} (hodd : n % 2 = 1) (k : ℕ) :
    collatzIter (syracuseCollatzSteps k n) n = syracuseIter k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [syracuseCollatzSteps, syracuseIter_succ]
    rw [collatzIter_add, collatzIter_syracuseStep hodd]
    exact ih (syracuseStep_mod_two n)

theorem reachesOne_of_syracuseReachesOne_stripTwos {n : ℕ} (hn : 0 < n)
    (h : SyracuseReachesOne (stripTwos n)) : ReachesOne n := by
  rcases h with ⟨k, hk⟩
  refine ⟨syracuseCollatzSteps k (stripTwos n) + twoVal n, ?_⟩
  rw [collatzIter_add, collatzIter_twoVal,
    collatzIter_syracuseCollatzSteps (stripTwos_mod_two hn), hk]

theorem syracuseReachesOne_stripTwos_of_reachesOne {n : ℕ} (hn : 0 < n)
    (h : ReachesOne n) : SyracuseReachesOne (stripTwos n) := by
  rcases h with ⟨k, hk⟩
  induction k generalizing n with
  | zero =>
    have h1 : n = 1 := hk
    subst h1
    exact ⟨0, rfl⟩
  | succ k ih =>
    rw [collatzIter_succ] at hk
    have hstep := ih (collatzStep_pos hn) hk
    by_cases heven : n % 2 = 0
    · rw [collatzStep_even heven] at hstep
      rwa [stripTwos_even (by omega) heven]
    · have hodd : n % 2 = 1 := by omega
      rw [collatzStep_odd hodd] at hstep
      rcases hstep with ⟨j, hj⟩
      refine ⟨j + 1, ?_⟩
      rw [stripTwos_odd_self hodd, syracuseIter_succ]
      exact hj

/-- A positive natural reaches `1` under `collatzStep` iff its odd part reaches `1` under
`syracuseStep`. -/
theorem reachesOne_iff_syracuseReachesOne_stripTwos {n : ℕ} (hn : 0 < n) :
    ReachesOne n ↔ SyracuseReachesOne (stripTwos n) :=
  ⟨syracuseReachesOne_stripTwos_of_reachesOne hn,
   reachesOne_of_syracuseReachesOne_stripTwos hn⟩

/-- An odd natural reaches `1` under `collatzStep` iff it reaches `1` under `syracuseStep`. -/
theorem reachesOne_iff_syracuseReachesOne {n : ℕ} (hodd : n % 2 = 1) :
    ReachesOne n ↔ SyracuseReachesOne n := by
  have hn : 0 < n := by omega
  simpa [stripTwos_odd_self hodd] using reachesOne_iff_syracuseReachesOne_stripTwos hn

/-- The standard Collatz conjecture is equivalent to the accelerated Syracuse conjecture on odd
natural numbers. -/
theorem collatzConjecture_iff_syracuseConjecture :
    CollatzConjecture ↔ SyracuseConjecture := by
  constructor
  · intro h n hodd
    exact (reachesOne_iff_syracuseReachesOne hodd).mp (h n (by omega))
  · intro h n hn
    exact (reachesOne_iff_syracuseReachesOne_stripTwos hn).mpr
      (h (stripTwos n) (stripTwos_mod_two hn))

end SyracuseEquivalence

end
