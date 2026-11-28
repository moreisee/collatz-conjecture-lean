module

public import Collatz.Log23CF
public import Collatz.EffectiveLog235AndFiveXOneCycles
public import Collatz.EffectiveLog2357AndSevenXOneCycles
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Complete Unconditional `2`-Cycle and `3`-Cycle Classification for `5x ± 1` and `7x ± 1`

This module establishes the complete **ZERO-PNT**, **ZERO-Baker**, **100% unconditional**
classification of ALL positive `2`-cycles and `3`-cycles in `ℕ⁺` of ALL FOUR generalized
Collatz maps `5x + 1`, `5x - 1`, `7x + 1`, and `7x - 1` (and bundles them with the
unconditional `1`-cycle classifications from `EffectiveLog235AndFiveXOneCycles` and
`EffectiveLog2357AndSevenXOneCycles`).

## Main Results

- **`5x + 1`**:
  - Primitive `1`-cycles: ONLY `{1}` (`k = 2, S = 5`) and `{13}` (`k = 3, S = 7`).
  - Primitive `2`-cycles: **UNIQUE** `{17, 43, 27}` (`K = 3, S = 7`, valleys `{17, 27}`).
  - Primitive `3`-cycles: **NONE (`∅`)** (every `AxbMCycle 5 1 3` is a `3`-fold winding of `{1}` or `{13}`).
- **`5x - 1`**:
  - Primitive `1`-cycles: ONLY `{1}` (`k = 1, S = 2`).
  - Primitive `2`-cycles and `3`-cycles: **NONE (`∅`)** (every `AxbMCycle 5 (-1) m` for `m ∈ {2, 3}` is an `m`-fold winding of `{1}`).
- **`7x + 1`**:
  - Primitive `1`-cycles: ONLY `{1}` (`k = 1, S = 3`).
  - Primitive `2`-cycles and `3`-cycles: **NONE (`∅`)** (every `AxbMCycle 7 1 m` for `m ∈ {2, 3}` is an `m`-fold winding of `{1}`).
- **`7x - 1`**:
  - Positive `1`-cycles, `2`-cycles, and `3`-cycles: **NONE (`∅`)** (not even non-primitive windings exist).

## Proof Architecture

1. **Part 1 — General `ax + b` (`a ∈ {5, 7}`, `b ∈ {1, -1}`) `m`-Cycle Framework**:
   Exact dynamical definition `AxbMCycle a b m` directly over `compIterPM a b` (with exact
   identification `sevenStepPM b = compStepPM 7 b`), algebraic rising/descending invariants,
   inter-valley chain bound `2^{k_i} u_{i+1} < a^{k_i} u_i`, universal valley-minimum
   exponential lower bound `K log 2 < (∑_{j=0}^{m-1} (log_2 a)^j) log u_0`, pure-`ℕ`
   product inequalities, and exact linear-form gaps (`m / (u_0 - 1)` for `b = +1` and
   `m / u_0` for `b = -1`).
2. **Part 2 — ZERO-PNT 15-Digit Log Bounds, `K_max` Cutoffs & Side-Split Farey Elimination**:
   15-digit `atanh` rational bounds on `log 2, log 5, log 7`, unconditional `K_max` cutoffs
   from `effective_linear_form_log2_log5_ge10` (`K ≤ 1730` for `m = 2`, `K ≤ 4828` for `m = 3`)
   and `log2357_effective_linear_form_log2_log7` (`K ≤ 223057` for `m = 2`, `K ≤ 724317` for `m = 3`),
   plus a unified Side-Split Unimodular Farey Elimination Lemma instantiated on 10 brackets
   reducing to `K ≤ 34` (`5x ± 1, 7x ± 1` for `m = 2`), `K ≤ 78` (`5x ± 1` for `m = 3`),
   and `K ≤ 115` (`7x ± 1` for `m = 3`).
3. **Part 3 — Pure-`ℕ` Monotone Valley-Minimum Certificate & Finite Syracuse Classification**:
   Pure-`ℕ` incremental product certificates certifying `t_min ≤ T_max` (`47, 68, 65, 20, 230, 103, 98, 513`),
   balanced-binary Syracuse orbit elimination proving `t_min ∈ {1, 13, 17}` (`5x + 1`),
   `t_min = 1` (`5x - 1`, `7x + 1`), and `False` (`7x - 1`), plus deterministic valley-to-valley
   uniqueness.
4. **Part 4 — Complete Unconditional `1, 2, 3`-Cycle Classification Theorems** for all four maps.
5. **Part 5 — Master Capstone**: `five_and_seven_x_one_two_and_three_cycles_master`.
-/

@[expose] public section

namespace FiveAndSevenXOneTwoAndThreeCycles

/-! ============================================================================
# Part 1: General `ax + b` (`a ∈ {5, 7}`, `b ∈ {1, -1}`) `m`-Cycle Framework
============================================================================ -/

/-- Cyclic successor on `Fin m` for `1 ≤ m`. -/
def nextIdx {m : ℕ} (hm : 1 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Cyclic `r`-step advance on `Fin m`. -/
def shiftIdx {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (r : ℕ) : Fin m :=
  ⟨(i.1 + r) % m, Nat.mod_lt _ (by omega)⟩

theorem shiftIdx_zero {m : ℕ} (hm : 1 ≤ m) (i : Fin m) :
    shiftIdx hm i 0 = i := by
  ext
  simp [shiftIdx, Nat.mod_eq_of_lt i.2]

theorem shiftIdx_succ {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (r : ℕ) :
    shiftIdx hm i (r + 1) = nextIdx hm (shiftIdx hm i r) := by
  ext
  simp only [shiftIdx, nextIdx]
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem shiftIdx_m {m : ℕ} (hm : 1 ≤ m) (i : Fin m) :
    shiftIdx hm i m = i := by
  ext
  simp [shiftIdx, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

theorem shiftIdx_bijective {m : ℕ} (hm : 1 ≤ m) (i₀ : Fin m) :
    Function.Bijective (fun r : Fin m => shiftIdx hm i₀ r.1) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro r₁ r₂ h
  have hval : (i₀.1 + r₁.1) % m = (i₀.1 + r₂.1) % m := congrArg Fin.val h
  have hr1 : r₁.1 < m := r₁.2
  have hr2 : r₂.1 < m := r₂.2
  have hi0 : i₀.1 < m := i₀.2
  ext
  by_cases h1 : i₀.1 + r₁.1 < m <;> by_cases h2 : i₀.1 + r₂.1 < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hval; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega

theorem nextIdx_bijective {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (nextIdx hm) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro i j h
  have hval : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val h
  have hi : i.1 < m := i.2
  have hj : j.1 < m := j.2
  ext
  by_cases h1 : i.1 + 1 < m <;> by_cases h2 : j.1 + 1 < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hval; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega

theorem nextIdx_iterate_eq_shiftIdx {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (r : ℕ) :
    (nextIdx hm)^[r] i = shiftIdx hm i r := by
  induction r with
  | zero => exact (shiftIdx_zero hm i).symm
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, shiftIdx_succ]

/-- Exact equality between `sevenStepPM` and `compStepPM 7` for `b ∈ {1, -1}`. -/
theorem sevenStepPM_eq_compStepPM {b : ℤ} (hb : b = 1 ∨ b = -1) (n : ℕ) :
    sevenStepPM b n = compStepPM 7 b n := by
  unfold sevenStepPM compStepPM
  by_cases he : n % 2 = 0
  · simp [he]
  · have hn1 : 1 ≤ n := by omega
    rcases hb with rfl | rfl
    · simp only [he, ↓reduceIte, show (0 : ℤ) ≤ 1 by decide]
      have h1 : (7 * (n : ℤ) + 1).toNat = 7 * n + 1 := by omega
      simp [h1]
    · simp only [he, ↓reduceIte, show ¬((0 : ℤ) ≤ -1) by decide]
      have h1 : (7 * (n : ℤ) + -1).toNat = 7 * n - 1 := by omega
      simp [h1]

/-- Exact equality of iterates `(sevenStepPM b)^[t] n = compIterPM 7 b t n`. -/
theorem sevenStepPM_iter_eq_compIterPM {b : ℤ} (hb : b = 1 ∨ b = -1) (t n : ℕ) :
    (sevenStepPM b)^[t] n = compIterPM 7 b t n := by
  unfold compIterPM
  have hfn : sevenStepPM b = compStepPM 7 b := funext (sevenStepPM_eq_compStepPM hb)
  rw [hfn]

/-- A positive `m`-cycle of the compressed `ax + b` map `compStepPM a b`:
`m ≥ 1` positive odd valleys `t : Fin m → ℕ`, each ascending for `k i ≥ 1` consecutive
odd steps and then descending for `l i ≥ 1` consecutive even steps to the next odd valley
`t (nextIdx hm i)`. -/
structure AxbMCycle (a : ℕ) (b : ℤ) (m : ℕ) where
  hm : 1 ≤ m
  t : Fin m → ℕ
  k : Fin m → ℕ
  l : Fin m → ℕ
  ht_pos : ∀ i, 1 ≤ t i
  ht_odd : ∀ i, t i % 2 = 1
  hk_pos : ∀ i, 1 ≤ k i
  hl_pos : ∀ i, 1 ≤ l i
  hodd : ∀ i, ∀ j < k i, compIterPM a b j (t i) % 2 = 1
  heven : ∀ i, ∀ j, k i ≤ j → j < k i + l i → compIterPM a b j (t i) % 2 = 0
  hclose : ∀ i, compIterPM a b (k i + l i) (t i) = t (nextIdx hm i)

namespace AxbMCycle

/-- Total number of odd (ascending) steps in the `m`-cycle. -/
def K {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) : ℕ :=
  ∑ i : Fin m, C.k i

/-- Total number of even (descending) steps in the `m`-cycle. -/
def L {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) : ℕ :=
  ∑ i : Fin m, C.l i

/-- Total compressed cycle length `S = K + L` (number of halvings in the Syracuse form). -/
def S {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) : ℕ :=
  C.K + C.L

/-- An `m`-cycle is **primitive** if its `m` valleys are pairwise distinct (`Function.Injective C.t`).
For prime `m ∈ {2, 3}`, this excludes `m`-fold windings of `1`-cycles. -/
def IsPrimitive {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) : Prop :=
  Function.Injective C.t

/-- Shifted valley quantity `u i = (a - 2) * t i + b` as a natural number (valid for `a ≥ 5, b = ±1`). -/
def u {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i : Fin m) : ℕ :=
  (((a - 2 : ℕ) : ℤ) * (C.t i : ℤ) + b).toNat

theorem m_le_K {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) : m ≤ C.K := by
  unfold K
  calc m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, C.k i := Finset.sum_le_sum (fun i _ => C.hk_pos i)

theorem K_pos {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) : 1 ≤ C.K :=
  le_trans C.hm C.m_le_K

theorem m_le_L {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) : m ≤ C.L := by
  unfold L
  calc m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, C.l i := Finset.sum_le_sum (fun i _ => C.hl_pos i)

theorem S_eq_sum {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) :
    C.S = ∑ i : Fin m, (C.k i + C.l i) := by
  unfold S K L
  rw [Finset.sum_add_distrib]

/-- Iterating `compIterPM a b` over the first `n` blocks advances `t i₀` to `t (shiftIdx i₀ n)`. -/
theorem compIterPM_blocks {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i₀ : Fin m) :
    ∀ n : ℕ,
      compIterPM a b (∑ j ∈ Finset.range n, (C.k (shiftIdx C.hm i₀ j) + C.l (shiftIdx C.hm i₀ j)))
        (C.t i₀) = C.t (shiftIdx C.hm i₀ n) := by
  intro n
  induction n with
  | zero => simp [shiftIdx_zero, compIterPM_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, compIterPM_add, ih, C.hclose, ← shiftIdx_succ]

/-- Every valley `C.t i₀` of an `AxbMCycle a b m` is a periodic point of period `C.S`
under the compressed `ax + b` map `compIterPM a b`. -/
theorem compIterPM_S {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i₀ : Fin m) :
    compIterPM a b C.S (C.t i₀) = C.t i₀ := by
  have hS_eq : C.S = ∑ j ∈ Finset.range m, (C.k (shiftIdx C.hm i₀ j) + C.l (shiftIdx C.hm i₀ j)) := by
    rw [C.S_eq_sum]
    have hbij := shiftIdx_bijective C.hm i₀
    have h1 : ∑ i : Fin m, (C.k i + C.l i) =
        ∑ r : Fin m, (C.k (shiftIdx C.hm i₀ r.1) + C.l (shiftIdx C.hm i₀ r.1)) :=
      (Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => C.k (shiftIdx C.hm i₀ j) + C.l (shiftIdx C.hm i₀ j))]
  rw [hS_eq, C.compIterPM_blocks i₀ m, shiftIdx_m]

/-- Exact bridge from `AxbMCycle a b 1` to `IsOneCyclePM a b`. -/
theorem to_isOneCyclePM {a : ℕ} {b : ℤ} (C : AxbMCycle a b 1) :
    IsOneCyclePM a b C.K C.S (C.t 0) := by
  have hK : C.K = C.k 0 := by unfold K; simp
  have hL : C.L = C.l 0 := by unfold L; simp
  have hS : C.S = C.k 0 + C.l 0 := by unfold S; rw [hK, hL]
  refine ⟨by rw [hK]; exact C.hk_pos 0, by rw [hK, hS]; omega, C.ht_pos 0, ?_, ?_, C.compIterPM_S 0⟩
  · intro j hj; rw [hK] at hj; exact C.hodd 0 j hj
  · intro j h1 h2; rw [hK] at h1; rw [hS] at h2; exact C.heven 0 j h1 h2

/-- Exact bridge from `AxbMCycle 7 b 1` (`b = ±1`) to `IsSevenOneCycle b`. -/
theorem to_isSevenOneCycle {b : ℤ} (hb : b = 1 ∨ b = -1) (C : AxbMCycle 7 b 1) :
    IsSevenOneCycle b C.K C.S (C.t 0) := by
  have h1 := C.to_isOneCyclePM
  refine ⟨h1.2.2.1, h1.1, h1.2.1, ?_, ?_, ?_⟩
  · intro j hj
    rw [sevenStepPM_iter_eq_compIterPM hb]
    exact Nat.odd_iff.mpr (h1.2.2.2.1 j hj)
  · intro j hj1 hj2
    rw [sevenStepPM_iter_eq_compIterPM hb]
    exact Nat.even_iff.mpr (h1.2.2.2.2.1 j hj1 hj2)
  · rw [sevenStepPM_iter_eq_compIterPM hb]
    exact h1.2.2.2.2.2

theorem u_cast {a m : ℕ} {b : ℤ} (ha : 5 ≤ a) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i : Fin m) :
    (C.u i : ℤ) = ((a - 2 : ℕ) : ℤ) * (C.t i : ℤ) + b := by
  unfold u
  have ha3 : (3 : ℤ) ≤ ((a - 2 : ℕ) : ℤ) := by omega
  have ht1 : (1 : ℤ) ≤ (C.t i : ℤ) := by exact_mod_cast C.ht_pos i
  have hmul : (3 : ℤ) ≤ ((a - 2 : ℕ) : ℤ) * (C.t i : ℤ) := by nlinarith
  have hnn : 0 ≤ ((a - 2 : ℕ) : ℤ) * (C.t i : ℤ) + b := by
    rcases hb with rfl | rfl <;> omega
  exact Int.toNat_of_nonneg hnn

theorem u_ge_two {a m : ℕ} {b : ℤ} (ha : 5 ≤ a) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i : Fin m) : 2 ≤ C.u i := by
  have hcast := C.u_cast ha hb i
  have ha3 : (3 : ℤ) ≤ ((a - 2 : ℕ) : ℤ) := by omega
  have ht1 : (1 : ℤ) ≤ (C.t i : ℤ) := by exact_mod_cast C.ht_pos i
  have hmul : (3 : ℤ) ≤ ((a - 2 : ℕ) : ℤ) * (C.t i : ℤ) := by nlinarith
  rcases hb with rfl | rfl <;> omega

theorem u_plus_eq {a m : ℕ} (ha : 5 ≤ a) (C : AxbMCycle a 1 m) (i : Fin m) :
    C.u i = (a - 2) * C.t i + 1 := by
  have h := C.u_cast ha (Or.inl rfl) i
  omega

theorem u_minus_eq {a m : ℕ} (ha : 5 ≤ a) (C : AxbMCycle a (-1) m) (i : Fin m) :
    C.u i = (a - 2) * C.t i - 1 := by
  have h := C.u_cast ha (Or.inr rfl) i
  have ht := C.ht_pos i
  omega

/-- Ascending step invariant: after `j ≤ k i` odd steps from `t i`,
`2^j * ((a - 2) * x_j + b) = a^j * ((a - 2) * t i + b)`. -/
theorem ascending_invariant {a m : ℕ} {b : ℤ} (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (hb : b = 1 ∨ b = -1) (C : AxbMCycle a b m) (i : Fin m) :
    ∀ j ≤ C.k i,
      (2 : ℤ) ^ j * (((a - 2 : ℕ) : ℤ) * (compIterPM a b j (C.t i) : ℤ) + b) =
        (a : ℤ) ^ j * (C.u i : ℤ) := by
  intro j hj
  induction j with
  | zero =>
    simp [compIterPM_zero, C.u_cast ha hb i]
  | succ j ih =>
    have hj_lt : j < C.k i := by omega
    have hodd_j : compIterPM a b j (C.t i) % 2 = 1 := C.hodd i j hj_lt
    have hstep := compStepPM_odd_int ha_odd hodd_j hb
    have hih := ih (by omega)
    rw [compIterPM_succ]
    have ha2 : ((a - 2 : ℕ) : ℤ) = (a : ℤ) - 2 := by omega
    calc (2 : ℤ) ^ (j + 1) *
          (((a - 2 : ℕ) : ℤ) * (compStepPM a b (compIterPM a b j (C.t i)) : ℤ) + b)
        = (2 : ℤ) ^ j *
          (((a - 2 : ℕ) : ℤ) * (2 * (compStepPM a b (compIterPM a b j (C.t i)) : ℤ)) + 2 * b) := by
            ring
      _ = (2 : ℤ) ^ j *
          (((a - 2 : ℕ) : ℤ) * ((a : ℤ) * (compIterPM a b j (C.t i) : ℤ) + b) + 2 * b) := by
            rw [hstep]
      _ = (a : ℤ) * ((2 : ℤ) ^ j * (((a - 2 : ℕ) : ℤ) * (compIterPM a b j (C.t i) : ℤ) + b)) := by
            rw [ha2]; ring
      _ = (a : ℤ) * ((a : ℤ) ^ j * (C.u i : ℤ)) := by rw [hih]
      _ = (a : ℤ) ^ (j + 1) * (C.u i : ℤ) := by ring

/-- Descending step invariant: for `d ≤ l i`,
`compIterPM a b (k i) (t i) = 2^d * compIterPM a b (k i + d) (t i)`. -/
theorem descending_invariant {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i : Fin m) :
    ∀ d ≤ C.l i,
      compIterPM a b (C.k i) (C.t i) =
        2 ^ d * compIterPM a b (C.k i + d) (C.t i) := by
  intro d hd
  induction d with
  | zero => simp
  | succ d ih =>
    have hd_lt : C.k i + d < C.k i + C.l i := by omega
    have heven := C.heven i (C.k i + d) (by omega) hd_lt
    have hstep : compIterPM a b (C.k i + (d + 1)) (C.t i) =
        compIterPM a b (C.k i + d) (C.t i) / 2 := by
      rw [show C.k i + (d + 1) = (C.k i + d) + 1 by omega, compIterPM_succ, compStepPM_even _ heven]
    have hmul : 2 * compIterPM a b (C.k i + (d + 1)) (C.t i) =
        compIterPM a b (C.k i + d) (C.t i) := by
      rw [hstep]; omega
    calc compIterPM a b (C.k i) (C.t i)
        = 2 ^ d * compIterPM a b (C.k i + d) (C.t i) := ih (by omega)
      _ = 2 ^ d * (2 * compIterPM a b (C.k i + (d + 1)) (C.t i)) := by rw [hmul]
      _ = 2 ^ (d + 1) * compIterPM a b (C.k i + (d + 1)) (C.t i) := by ring

/-- Exact peak-to-valley equation: `compIterPM a b (k i) (t i) = 2^{l i} * t (nextIdx i)`. -/
theorem peak_eq_pow_mul_next {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i : Fin m) :
    compIterPM a b (C.k i) (C.t i) = 2 ^ C.l i * C.t (nextIdx C.hm i) := by
  have h := C.descending_invariant i (C.l i) (le_refl _)
  rw [C.hclose i] at h
  exact h

/-- Fundamental integer transition equation for block `i`:
`2^{k i} * ((a - 2) * 2^{l i} * t (nextIdx i) + b) = a^{k i} * u i`. -/
theorem block_equation {a m : ℕ} {b : ℤ} (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (hb : b = 1 ∨ b = -1) (C : AxbMCycle a b m) (i : Fin m) :
    (2 : ℤ) ^ C.k i *
      (((a - 2 : ℕ) : ℤ) * (2 : ℤ) ^ C.l i * (C.t (nextIdx C.hm i) : ℤ) + b) =
      (a : ℤ) ^ C.k i * (C.u i : ℤ) := by
  have hasc := C.ascending_invariant ha ha_odd hb i (C.k i) (le_refl _)
  rw [C.peak_eq_pow_mul_next i] at hasc
  push_cast at hasc
  linarith [hasc]

/-- Exact divisibility `2^{k i} ∣ u i` (hence `2^{k i} ≤ u i` since `u i ≥ 2`). -/
theorem pow_two_dvd_u {a m : ℕ} {b : ℤ} (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (hb : b = 1 ∨ b = -1) (C : AxbMCycle a b m) (i : Fin m) :
    2 ^ C.k i ∣ C.u i := by
  have heq := C.block_equation ha ha_odd hb i
  have hdvdZ : ((2 ^ C.k i : ℕ) : ℤ) ∣ ((a ^ C.k i * C.u i : ℕ) : ℤ) := by
    refine ⟨((a - 2 : ℕ) : ℤ) * (2 : ℤ) ^ C.l i * (C.t (nextIdx C.hm i) : ℤ) + b, ?_⟩
    push_cast
    exact heq.symm
  have hdvdN : 2 ^ C.k i ∣ a ^ C.k i * C.u i := Int.ofNat_dvd.mp hdvdZ
  have hcop : Nat.Coprime (2 ^ C.k i) (a ^ C.k i) := by
    apply Nat.Coprime.pow
    rw [Nat.coprime_two_left]
    exact Nat.odd_iff.mpr ha_odd
  exact hcop.dvd_of_dvd_mul_left hdvdN

/-- Every block satisfies `2^{k i} ≤ u i`. -/
theorem pow_two_le_u {a m : ℕ} {b : ℤ} (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (hb : b = 1 ∨ b = -1) (C : AxbMCycle a b m) (i : Fin m) :
    2 ^ C.k i ≤ C.u i := by
  have hu2 := C.u_ge_two ha hb i
  exact Nat.le_of_dvd (by omega) (C.pow_two_dvd_u ha ha_odd hb i)

/-- **Unified Inter-Valley Chain Step (BOTH `b = +1` AND `b = -1`)**:
`2^{k i} * u (nextIdx i) < a^{k i} * u i`. -/
theorem inter_valley_step {a m : ℕ} {b : ℤ} (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (hb : b = 1 ∨ b = -1) (C : AxbMCycle a b m) (i : Fin m) :
    2 ^ C.k i * C.u (nextIdx C.hm i) < a ^ C.k i * C.u i := by
  have heq := C.block_equation ha ha_odd hb i
  have huc := C.u_cast ha hb (nextIdx C.hm i)
  have hl1 : 1 ≤ C.l i := C.hl_pos i
  have h2l : (2 : ℤ) ≤ (2 : ℤ) ^ C.l i := by
    have : 2 ^ 1 ≤ 2 ^ C.l i := Nat.pow_le_pow_right (by decide) hl1
    exact_mod_cast this
  have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ C.k i := by positivity
  have ht_pos : (1 : ℤ) ≤ (C.t (nextIdx C.hm i) : ℤ) := by exact_mod_cast C.ht_pos _
  have hd_pos : (3 : ℤ) ≤ ((a - 2 : ℕ) : ℤ) := by omega
  have hZ : (2 : ℤ) ^ C.k i * (C.u (nextIdx C.hm i) : ℤ) <
      (a : ℤ) ^ C.k i * (C.u i : ℤ) := by
    rw [← heq, huc]
    apply mul_lt_mul_of_pos_left _ h2k_pos
    have hdt : (3 : ℤ) ≤ ((a - 2 : ℕ) : ℤ) * (C.t (nextIdx C.hm i) : ℤ) := by nlinarith
    have hre : ((a - 2 : ℕ) : ℤ) * (2 : ℤ) ^ C.l i * (C.t (nextIdx C.hm i) : ℤ) =
        (2 : ℤ) ^ C.l i * (((a - 2 : ℕ) : ℤ) * (C.t (nextIdx C.hm i) : ℤ)) := by ring
    nlinarith
  exact_mod_cast hZ

/-- Logarithmic single-step bound: `log (u (nextIdx i)) < (log a / log 2) * log (u i)`. -/
theorem log_u_next_lt {a m : ℕ} {b : ℤ} (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (hb : b = 1 ∨ b = -1) (C : AxbMCycle a b m) (i : Fin m) :
    Real.log (C.u (nextIdx C.hm i) : ℝ) <
      (Real.log (a : ℝ) / Real.log 2) * Real.log (C.u i : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu_i_pos : (0 : ℝ) < (C.u i : ℝ) := by
    have := C.u_ge_two ha hb i; positivity
  have hu_nxt_pos : (0 : ℝ) < (C.u (nextIdx C.hm i) : ℝ) := by
    have := C.u_ge_two ha hb (nextIdx C.hm i); positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_le : ((2 ^ C.k i : ℕ) : ℝ) ≤ (C.u i : ℝ) := by
    exact_mod_cast C.pow_two_le_u ha ha_odd hb i
  have hk_log : (C.k i : ℝ) * Real.log 2 ≤ Real.log (C.u i : ℝ) := by
    have := Real.log_le_log (by positivity) h2_le
    simpa [Real.log_pow] using this
  have hstepR : ((2 ^ C.k i * C.u (nextIdx C.hm i) : ℕ) : ℝ) <
      ((a ^ C.k i * C.u i : ℕ) : ℝ) := by
    exact_mod_cast C.inter_valley_step ha ha_odd hb i
  have hlog_step : (C.k i : ℝ) * Real.log 2 + Real.log (C.u (nextIdx C.hm i) : ℝ) <
      (C.k i : ℝ) * Real.log (a : ℝ) + Real.log (C.u i : ℝ) := by
    have h1 := Real.log_lt_log (by push_cast; positivity) hstepR
    push_cast at h1
    rw [Real.log_mul (by positivity) (ne_of_gt hu_nxt_pos),
        Real.log_mul (by positivity) (ne_of_gt hu_i_pos),
        Real.log_pow, Real.log_pow] at h1
    exact h1
  have hdiff_pos : 0 < Real.log (a : ℝ) / Real.log 2 - 1 := by
    rw [sub_pos, one_lt_div hlog2_pos]
    exact Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : (2 : ℕ) < a))
  have hmul : (C.k i : ℝ) * (Real.log (a : ℝ) - Real.log 2) ≤
      (Real.log (a : ℝ) / Real.log 2 - 1) * Real.log (C.u i : ℝ) := by
    have hfact : (C.k i : ℝ) * (Real.log (a : ℝ) - Real.log 2) =
        (Real.log (a : ℝ) / Real.log 2 - 1) * ((C.k i : ℝ) * Real.log 2) := by
      field_simp [ne_of_gt hlog2_pos]
    rw [hfact]
    exact mul_le_mul_of_nonneg_left hk_log (le_of_lt hdiff_pos)
  linarith

/-- Iterated logarithmic bound along the cycle starting from `i₀`:
`log (u (shiftIdx i₀ j)) ≤ (log a / log 2)^j * log (u i₀)` (strict for `j ≥ 1`). -/
theorem log_u_shift_le {a m : ℕ} {b : ℤ} (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (hb : b = 1 ∨ b = -1) (C : AxbMCycle a b m) (i₀ : Fin m) :
    ∀ j : ℕ,
      Real.log (C.u (shiftIdx C.hm i₀ j) : ℝ) ≤
        (Real.log (a : ℝ) / Real.log 2) ^ j * Real.log (C.u i₀ : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hth_pos : 0 < Real.log (a : ℝ) / Real.log 2 :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : (1 : ℕ) < a))) hlog2_pos
  intro j
  induction j with
  | zero =>
    rw [shiftIdx_zero, pow_zero, one_mul]
  | succ j ih =>
    rw [shiftIdx_succ]
    have hstep := C.log_u_next_lt ha ha_odd hb (shiftIdx C.hm i₀ j)
    calc Real.log (C.u (nextIdx C.hm (shiftIdx C.hm i₀ j)) : ℝ)
        ≤ (Real.log (a : ℝ) / Real.log 2) * Real.log (C.u (shiftIdx C.hm i₀ j) : ℝ) := le_of_lt hstep
      _ ≤ (Real.log (a : ℝ) / Real.log 2) *
            ((Real.log (a : ℝ) / Real.log 2) ^ j * Real.log (C.u i₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (le_of_lt hth_pos)
      _ = (Real.log (a : ℝ) / Real.log 2) ^ (j + 1) * Real.log (C.u i₀ : ℝ) := by ring

/-- **Universal Exponential Valley-Minimum Lower Bound**:
For ANY `m ≥ 2` and ANY index `i₀ : Fin m`:
`K * log 2 < (∑_{j=0}^{m-1} (log a / log 2)^j) * log (u i₀)`.
(Strict inequality holds for every `m ≥ 2` since the `j = 1` term is strictly bounded!) -/
theorem K_mul_log2_lt_sum_geom_mul_log_u {a m : ℕ} {b : ℤ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (hm2 : 2 ≤ m) (C : AxbMCycle a b m) (i₀ : Fin m) :
    (C.K : ℝ) * Real.log 2 <
      (∑ j ∈ Finset.range m, (Real.log (a : ℝ) / Real.log 2) ^ j) * Real.log (C.u i₀ : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_eq : (C.K : ℝ) = ∑ j ∈ Finset.range m, (C.k (shiftIdx C.hm i₀ j) : ℝ) := by
    unfold K
    rw [Nat.cast_sum]
    have hbij := shiftIdx_bijective C.hm i₀
    have h1 : ∑ i : Fin m, (C.k i : ℝ) = ∑ r : Fin m, (C.k (shiftIdx C.hm i₀ r.1) : ℝ) :=
      (Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => (C.k (shiftIdx C.hm i₀ j) : ℝ))]
  rw [hK_eq, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_lt_sum ?_ ?_
  · intro j _
    have h2le : ((2 ^ C.k (shiftIdx C.hm i₀ j) : ℕ) : ℝ) ≤
        (C.u (shiftIdx C.hm i₀ j) : ℝ) := by
      exact_mod_cast C.pow_two_le_u ha ha_odd hb (shiftIdx C.hm i₀ j)
    have hkl : (C.k (shiftIdx C.hm i₀ j) : ℝ) * Real.log 2 ≤
        Real.log (C.u (shiftIdx C.hm i₀ j) : ℝ) := by
      have := Real.log_le_log (by positivity) h2le
      simpa [Real.log_pow] using this
    exact le_trans hkl (C.log_u_shift_le ha ha_odd hb i₀ j)
  · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    have h2le : ((2 ^ C.k (shiftIdx C.hm i₀ 1) : ℕ) : ℝ) ≤
        (C.u (shiftIdx C.hm i₀ 1) : ℝ) := by
      exact_mod_cast C.pow_two_le_u ha ha_odd hb (shiftIdx C.hm i₀ 1)
    have hkl : (C.k (shiftIdx C.hm i₀ 1) : ℝ) * Real.log 2 ≤
        Real.log (C.u (shiftIdx C.hm i₀ 1) : ℝ) := by
      have := Real.log_le_log (by positivity) h2le
      simpa [Real.log_pow] using this
    have hshift1 : shiftIdx C.hm i₀ 1 = nextIdx C.hm i₀ := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, shiftIdx_succ, shiftIdx_zero]
    have hlt := C.log_u_next_lt ha ha_odd hb i₀
    rw [← hshift1] at hlt
    simpa [pow_one] using lt_of_le_of_lt hkl hlt

/-- Existence of a minimum-valley index `i₀ : Fin m` with `∀ i, C.t i₀ ≤ C.t i`. -/
theorem exists_min_valley {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) :
    ∃ i₀ : Fin m, ∀ i : Fin m, C.t i₀ ≤ C.t i := by
  have hm := C.hm
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ C.t hne
  exact ⟨i₀, fun i => hmin i (Finset.mem_univ i)⟩

/-- Strict product monotonicity on `ℕ` for nonempty `Finset`. -/
private theorem finset_prod_lt_prod_nat {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f g : ι → ℕ} (hne : s.Nonempty) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hne.ne_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_lt : f a < g a := hlt a (Finset.mem_insert_self a s)
    by_cases hs : s.Nonempty
    · have hs_lt := ih hs (fun i hi => hlt i (Finset.mem_insert_of_mem hi))
      have hprod_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := le_of_lt hs_lt
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (f a) hprod_le)
        (Nat.mul_lt_mul_of_pos_right ha_lt (lt_of_le_of_lt (Nat.zero_le _) hs_lt))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simpa using ha_lt

/-- **Exact Pure-`ℕ` Product Inequalities & Linear-Form Bounds for `b = +1`**:
- `a^K < 2^S`
- `2^S * ((a - 2) * t i₀)^m < a^K * ((a - 2) * t i₀ + 1)^m` (for minimum valley `i₀`)
- `0 < S * log 2 - K * log a < m / (u i₀ - 1)`. -/
theorem plus_product_and_linear_form {a m : ℕ} (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (C : AxbMCycle a 1 m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    a ^ C.K < 2 ^ C.S ∧
    2 ^ C.S * ((a - 2) * C.t i₀) ^ m < a ^ C.K * ((a - 2) * C.t i₀ + 1) ^ m ∧
    0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) ∧
    (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) <
      (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
  set d := a - 2
  have hd3 : 3 ≤ d := by omega
  have hblock_nat : ∀ i : Fin m,
      2 ^ (C.k i + C.l i) * (d * C.t (nextIdx C.hm i)) + 2 ^ C.k i =
        a ^ C.k i * (d * C.t i + 1) := by
    intro i
    have heq := C.block_equation ha ha_odd (Or.inl rfl) i
    have hu := C.u_plus_eq ha i
    have hZ : (2 : ℤ) ^ (C.k i + C.l i) * ((d : ℤ) * (C.t (nextIdx C.hm i) : ℤ)) +
        (2 : ℤ) ^ C.k i = (a : ℤ) ^ C.k i * ((d : ℤ) * (C.t i : ℤ) + 1) := by
      rw [pow_add]
      have : (C.u i : ℤ) = (d : ℤ) * (C.t i : ℤ) + 1 := by exact_mod_cast hu
      rw [this] at heq
      linarith [heq]
    exact_mod_cast hZ
  have hstep_lo : ∀ i : Fin m,
      a ^ C.k i * (d * C.t i) < 2 ^ (C.k i + C.l i) * (d * C.t (nextIdx C.hm i)) := by
    intro i
    have hb := hblock_nat i
    have h2lt : 2 ^ C.k i < a ^ C.k i :=
      Nat.pow_lt_pow_left (by omega) (by have := C.hk_pos i; omega)
    nlinarith
  have hstep_hi : ∀ i : Fin m,
      2 ^ (C.k i + C.l i) * (d * C.t (nextIdx C.hm i)) < a ^ C.k i * (d * C.t i + 1) := by
    intro i
    have hb := hblock_nat i
    have h2pos : 0 < 2 ^ C.k i := by positivity
    omega
  have hprod_t_eq : ∏ i : Fin m, (d * C.t (nextIdx C.hm i)) = ∏ i : Fin m, (d * C.t i) :=
    Fintype.prod_bijective (nextIdx C.hm) (nextIdx_bijective C.hm) _ _ (fun _ => rfl)
  have hprod_t_pos : 0 < ∏ i : Fin m, (d * C.t i) :=
    Finset.prod_pos (fun i _ => Nat.mul_pos (by omega) (by have := C.ht_pos i; omega))
  have hm_pos : 1 ≤ m := C.hm
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  -- 1) a^K < 2^S
  have hprod_lo : ∏ i : Fin m, (a ^ C.k i * (d * C.t i)) <
      ∏ i : Fin m, (2 ^ (C.k i + C.l i) * (d * C.t (nextIdx C.hm i))) :=
    finset_prod_lt_prod_nat hne (fun i _ => hstep_lo i)
  have hprod_lo' : a ^ C.K * (∏ i : Fin m, (d * C.t i)) <
      2 ^ C.S * (∏ i : Fin m, (d * C.t i)) := by
    have hL : ∏ i : Fin m, (a ^ C.k i * (d * C.t i)) =
        a ^ C.K * (∏ i : Fin m, (d * C.t i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
    have hR : ∏ i : Fin m, (2 ^ (C.k i + C.l i) * (d * C.t (nextIdx C.hm i))) =
        2 ^ C.S * (∏ i : Fin m, (d * C.t i)) := by
      rw [Finset.prod_mul_distrib, hprod_t_eq, Finset.prod_pow_eq_pow_sum, ← C.S_eq_sum]
    rw [hL, hR] at hprod_lo
    exact hprod_lo
  have haK_lt_2S : a ^ C.K < 2 ^ C.S := lt_of_mul_lt_mul_right hprod_lo' (Nat.zero_le _)
  -- 2) 2^S * (d * t i0)^m < a^K * (d * t i0 + 1)^m
  have hprod_hi : ∏ i : Fin m, (2 ^ (C.k i + C.l i) * (d * C.t (nextIdx C.hm i))) <
      ∏ i : Fin m, (a ^ C.k i * (d * C.t i + 1)) :=
    finset_prod_lt_prod_nat hne (fun i _ => hstep_hi i)
  have hprod_hi' : 2 ^ C.S * (∏ i : Fin m, (d * C.t i)) <
      a ^ C.K * (∏ i : Fin m, (d * C.t i + 1)) := by
    have hL : ∏ i : Fin m, (2 ^ (C.k i + C.l i) * (d * C.t (nextIdx C.hm i))) =
        2 ^ C.S * (∏ i : Fin m, (d * C.t i)) := by
      rw [Finset.prod_mul_distrib, hprod_t_eq, Finset.prod_pow_eq_pow_sum, ← C.S_eq_sum]
    have hR : ∏ i : Fin m, (a ^ C.k i * (d * C.t i + 1)) =
        a ^ C.K * (∏ i : Fin m, (d * C.t i + 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
    rw [hL, hR] at hprod_hi
    exact hprod_hi
  have hratio_le : ∀ i : Fin m,
      (d * C.t i₀) * (d * C.t i + 1) ≤ (d * C.t i) * (d * C.t i₀ + 1) := by
    intro i
    have := hmin i
    nlinarith
  have hprod_ratio :
      ∏ i : Fin m, ((d * C.t i₀) * (d * C.t i + 1)) ≤
        ∏ i : Fin m, ((d * C.t i) * (d * C.t i₀ + 1)) :=
    Finset.prod_le_prod (fun i _ => hratio_le i)
  have hprod_ratio' : (d * C.t i₀) ^ m * (∏ i : Fin m, (d * C.t i + 1)) ≤
      (∏ i : Fin m, (d * C.t i)) * (d * C.t i₀ + 1) ^ m := by
    have hL : ∏ i : Fin m, ((d * C.t i₀) * (d * C.t i + 1)) =
        (d * C.t i₀) ^ m * (∏ i : Fin m, (d * C.t i + 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hR : ∏ i : Fin m, ((d * C.t i) * (d * C.t i₀ + 1)) =
        (∏ i : Fin m, (d * C.t i)) * (d * C.t i₀ + 1) ^ m := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hL, hR] at hprod_ratio
    exact hprod_ratio
  have hprod_nat : 2 ^ C.S * (d * C.t i₀) ^ m < a ^ C.K * (d * C.t i₀ + 1) ^ m := by
    have hmul1 : 2 ^ C.S * (∏ i : Fin m, (d * C.t i)) * (d * C.t i₀) ^ m <
        a ^ C.K * (∏ i : Fin m, (d * C.t i + 1)) * (d * C.t i₀) ^ m :=
      Nat.mul_lt_mul_of_pos_right hprod_hi' (by have := C.ht_pos i₀; positivity)
    have hmul2 : a ^ C.K * ((d * C.t i₀) ^ m * ∏ i : Fin m, (d * C.t i + 1)) ≤
        a ^ C.K * ((∏ i : Fin m, (d * C.t i)) * (d * C.t i₀ + 1) ^ m) :=
      Nat.mul_le_mul_left _ hprod_ratio'
    have hcomb : (2 ^ C.S * (d * C.t i₀) ^ m) * (∏ i : Fin m, (d * C.t i)) <
        (a ^ C.K * (d * C.t i₀ + 1) ^ m) * (∏ i : Fin m, (d * C.t i)) := by
      linarith [hmul1, hmul2]
    exact lt_of_mul_lt_mul_right hcomb (Nat.zero_le _)
  -- 3) Real linear-form bounds
  have hpos_gap : 0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) := by
    have hR : ((a ^ C.K : ℕ) : ℝ) < ((2 ^ C.S : ℕ) : ℝ) := by exact_mod_cast haK_lt_2S
    have hlog := Real.log_lt_log (by positivity) hR
    push_cast at hlog
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hub_gap : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) <
      (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    have hu_eq : C.u i₀ = d * C.t i₀ + 1 := C.u_plus_eq ha i₀
    have hdt_pos : (0 : ℝ) < (d * C.t i₀ : ℝ) := by
      have := C.ht_pos i₀; positivity
    have hR : ((2 ^ C.S * (d * C.t i₀) ^ m : ℕ) : ℝ) <
        ((a ^ C.K * (d * C.t i₀ + 1) ^ m : ℕ) : ℝ) := by exact_mod_cast hprod_nat
    have hlog := Real.log_lt_log (by have := C.ht_pos i₀; positivity) hR
    push_cast at hlog
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have hdiff : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) <
        (m : ℝ) * Real.log (((d : ℝ) * (C.t i₀ : ℝ) + 1) / ((d : ℝ) * (C.t i₀ : ℝ))) := by
      rw [Real.log_div (by positivity) (by positivity)]
      linarith
    have hlog_ub : Real.log (((d : ℝ) * (C.t i₀ : ℝ) + 1) / ((d : ℝ) * (C.t i₀ : ℝ))) ≤
        1 / ((d : ℝ) * (C.t i₀ : ℝ)) := by
      set x : ℝ := (d : ℝ) * (C.t i₀ : ℝ)
      have hx_pos : 0 < x := hdt_pos
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + 1) hx_pos)
      have h2 : (x + 1) / x - 1 = 1 / x := by
        field_simp [ne_of_gt hx_pos]
        ring
      linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmul_ub : (m : ℝ) *
        Real.log (((d : ℝ) * (C.t i₀ : ℝ) + 1) / ((d : ℝ) * (C.t i₀ : ℝ))) ≤
        (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
      have hu_sub : (C.u i₀ : ℝ) - 1 = (d : ℝ) * (C.t i₀ : ℝ) := by
        have : (C.u i₀ : ℝ) = (d : ℝ) * (C.t i₀ : ℝ) + 1 := by exact_mod_cast hu_eq
        linarith
      have hdiv : (m : ℝ) / ((C.u i₀ : ℝ) - 1) = (m : ℝ) * (1 / ((d : ℝ) * (C.t i₀ : ℝ))) := by
        rw [hu_sub, div_eq_mul_one_div]
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left hlog_ub hm_nn
    exact lt_of_lt_of_le hdiff hmul_ub
  exact ⟨haK_lt_2S, hprod_nat, hpos_gap, hub_gap⟩

/-- **Exact Pure-`ℕ` Product Inequalities & Linear-Form Bounds for `b = -1`**:
- `2^S < a^K`
- `a^K * ((a - 2) * t i₀ - 1)^m < 2^S * ((a - 2) * t i₀)^m` (for minimum valley `i₀`)
- `0 < K * log a - S * log 2 < m / u i₀`. -/
theorem minus_product_and_linear_form {a m : ℕ} (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (C : AxbMCycle a (-1) m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    2 ^ C.S < a ^ C.K ∧
    a ^ C.K * ((a - 2) * C.t i₀ - 1) ^ m < 2 ^ C.S * ((a - 2) * C.t i₀) ^ m ∧
    0 < (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 ∧
    (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 <
      (m : ℝ) / (C.u i₀ : ℝ) := by
  set d := a - 2
  have hd3 : 3 ≤ d := by omega
  have hblock_nat : ∀ i : Fin m,
      2 ^ (C.k i + C.l i) * (d * C.t (nextIdx C.hm i)) =
        a ^ C.k i * (d * C.t i - 1) + 2 ^ C.k i := by
    intro i
    have heq := C.block_equation ha ha_odd (Or.inr rfl) i
    have hu := C.u_minus_eq ha i
    have hdt : 1 ≤ d * C.t i := by have := C.ht_pos i; nlinarith
    have hZ : (2 : ℤ) ^ (C.k i + C.l i) * ((d : ℤ) * (C.t (nextIdx C.hm i) : ℤ)) =
        (a : ℤ) ^ C.k i * ((d * C.t i - 1 : ℕ) : ℤ) + (2 : ℤ) ^ C.k i := by
      rw [pow_add]
      have : (C.u i : ℤ) = ((d * C.t i - 1 : ℕ) : ℤ) := by exact_mod_cast hu
      rw [this] at heq
      linarith [heq]
    exact_mod_cast hZ
  have hstep_lo : ∀ i : Fin m,
      a ^ C.k i * (d * C.t i - 1) < 2 ^ (C.k i + C.l i) * (d * C.t (nextIdx C.hm i)) := by
    intro i
    have hb := hblock_nat i
    have h2pos : 0 < 2 ^ C.k i := by positivity
    omega
  have hstep_hi : ∀ i : Fin m,
      2 ^ (C.k i + C.l i) * (d * C.t (nextIdx C.hm i)) < a ^ C.k i * (d * C.t i) := by
    intro i
    have hb := hblock_nat i
    have h2lt : 2 ^ C.k i < a ^ C.k i :=
      Nat.pow_lt_pow_left (by omega) (by have := C.hk_pos i; omega)
    have hdt : 1 ≤ d * C.t i := by have := C.ht_pos i; nlinarith
    have hsub : a ^ C.k i * (d * C.t i - 1) + a ^ C.k i = a ^ C.k i * (d * C.t i) := by
      have h1 : d * C.t i - 1 + 1 = d * C.t i := by omega
      calc a ^ C.k i * (d * C.t i - 1) + a ^ C.k i
          = a ^ C.k i * (d * C.t i - 1 + 1) := by ring
        _ = a ^ C.k i * (d * C.t i) := by rw [h1]
    omega
  have hprod_t_eq : ∏ i : Fin m, (d * C.t (nextIdx C.hm i)) = ∏ i : Fin m, (d * C.t i) :=
    Fintype.prod_bijective (nextIdx C.hm) (nextIdx_bijective C.hm) _ _ (fun _ => rfl)
  have hprod_t_pos : 0 < ∏ i : Fin m, (d * C.t i) :=
    Finset.prod_pos (fun i _ => Nat.mul_pos (by omega) (by have := C.ht_pos i; omega))
  have hm_pos : 1 ≤ m := C.hm
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  -- 1) 2^S < a^K
  have hprod_hi : ∏ i : Fin m, (2 ^ (C.k i + C.l i) * (d * C.t (nextIdx C.hm i))) <
      ∏ i : Fin m, (a ^ C.k i * (d * C.t i)) :=
    finset_prod_lt_prod_nat hne (fun i _ => hstep_hi i)
  have hprod_hi' : 2 ^ C.S * (∏ i : Fin m, (d * C.t i)) <
      a ^ C.K * (∏ i : Fin m, (d * C.t i)) := by
    have hL : ∏ i : Fin m, (2 ^ (C.k i + C.l i) * (d * C.t (nextIdx C.hm i))) =
        2 ^ C.S * (∏ i : Fin m, (d * C.t i)) := by
      rw [Finset.prod_mul_distrib, hprod_t_eq, Finset.prod_pow_eq_pow_sum, ← C.S_eq_sum]
    have hR : ∏ i : Fin m, (a ^ C.k i * (d * C.t i)) =
        a ^ C.K * (∏ i : Fin m, (d * C.t i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
    rw [hL, hR] at hprod_hi
    exact hprod_hi
  have h2S_lt_aK : 2 ^ C.S < a ^ C.K := lt_of_mul_lt_mul_right hprod_hi' (Nat.zero_le _)
  -- 2) a^K * (d * t i0 - 1)^m < 2^S * (d * t i0)^m
  have hprod_lo : ∏ i : Fin m, (a ^ C.k i * (d * C.t i - 1)) <
      ∏ i : Fin m, (2 ^ (C.k i + C.l i) * (d * C.t (nextIdx C.hm i))) :=
    finset_prod_lt_prod_nat hne (fun i _ => hstep_lo i)
  have hprod_lo' : a ^ C.K * (∏ i : Fin m, (d * C.t i - 1)) <
      2 ^ C.S * (∏ i : Fin m, (d * C.t i)) := by
    have hL : ∏ i : Fin m, (a ^ C.k i * (d * C.t i - 1)) =
        a ^ C.K * (∏ i : Fin m, (d * C.t i - 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
    have hR : ∏ i : Fin m, (2 ^ (C.k i + C.l i) * (d * C.t (nextIdx C.hm i))) =
        2 ^ C.S * (∏ i : Fin m, (d * C.t i)) := by
      rw [Finset.prod_mul_distrib, hprod_t_eq, Finset.prod_pow_eq_pow_sum, ← C.S_eq_sum]
    rw [hL, hR] at hprod_lo
    exact hprod_lo
  have hratio_le : ∀ i : Fin m,
      (d * C.t i) * (d * C.t i₀ - 1) ≤ (d * C.t i₀) * (d * C.t i - 1) := by
    intro i
    have hti := C.ht_pos i
    have hti0 := C.ht_pos i₀
    have hm := hmin i
    have h1 : 1 ≤ d * C.t i := by nlinarith
    have h0 : 1 ≤ d * C.t i₀ := by nlinarith
    zify [h1, h0]
    nlinarith
  have hprod_ratio :
      ∏ i : Fin m, ((d * C.t i) * (d * C.t i₀ - 1)) ≤
        ∏ i : Fin m, ((d * C.t i₀) * (d * C.t i - 1)) :=
    Finset.prod_le_prod (fun i _ => hratio_le i)
  have hprod_ratio' : (∏ i : Fin m, (d * C.t i)) * (d * C.t i₀ - 1) ^ m ≤
      (d * C.t i₀) ^ m * (∏ i : Fin m, (d * C.t i - 1)) := by
    have hL : ∏ i : Fin m, ((d * C.t i) * (d * C.t i₀ - 1)) =
        (∏ i : Fin m, (d * C.t i)) * (d * C.t i₀ - 1) ^ m := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hR : ∏ i : Fin m, ((d * C.t i₀) * (d * C.t i - 1)) =
        (d * C.t i₀) ^ m * (∏ i : Fin m, (d * C.t i - 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hL, hR] at hprod_ratio
    exact hprod_ratio
  have hprod_nat : a ^ C.K * (d * C.t i₀ - 1) ^ m < 2 ^ C.S * (d * C.t i₀) ^ m := by
    have hmul1 : a ^ C.K * (∏ i : Fin m, (d * C.t i - 1)) * (d * C.t i₀) ^ m <
        2 ^ C.S * (∏ i : Fin m, (d * C.t i)) * (d * C.t i₀) ^ m :=
      Nat.mul_lt_mul_of_pos_right hprod_lo' (by have := C.ht_pos i₀; positivity)
    have hmul2 : a ^ C.K * ((∏ i : Fin m, (d * C.t i)) * (d * C.t i₀ - 1) ^ m) ≤
        a ^ C.K * ((d * C.t i₀) ^ m * ∏ i : Fin m, (d * C.t i - 1)) :=
      Nat.mul_le_mul_left _ hprod_ratio'
    have hcomb : (a ^ C.K * (d * C.t i₀ - 1) ^ m) * (∏ i : Fin m, (d * C.t i)) <
        (2 ^ C.S * (d * C.t i₀) ^ m) * (∏ i : Fin m, (d * C.t i)) := by
      linarith [hmul1, hmul2]
    exact lt_of_mul_lt_mul_right hcomb (Nat.zero_le _)
  -- 3) Real linear-form bounds
  have hpos_gap : 0 < (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 := by
    have hR : ((2 ^ C.S : ℕ) : ℝ) < ((a ^ C.K : ℕ) : ℝ) := by exact_mod_cast h2S_lt_aK
    have hlog := Real.log_lt_log (by positivity) hR
    push_cast at hlog
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hub_gap : (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 <
      (m : ℝ) / (C.u i₀ : ℝ) := by
    have hu_eq : C.u i₀ = d * C.t i₀ - 1 := C.u_minus_eq ha i₀
    have hu_pos : (0 : ℝ) < (C.u i₀ : ℝ) := by have := C.u_ge_two ha (Or.inr rfl) i₀; positivity
    have hdt_eq : (d * C.t i₀ : ℝ) = (C.u i₀ : ℝ) + 1 := by
      have h1 : 1 ≤ d * C.t i₀ := by have := C.ht_pos i₀; nlinarith
      have : C.u i₀ + 1 = d * C.t i₀ := by omega
      exact_mod_cast this.symm
    have hR : ((a ^ C.K * (C.u i₀) ^ m : ℕ) : ℝ) <
        ((2 ^ C.S * (d * C.t i₀) ^ m : ℕ) : ℝ) := by
      rw [hu_eq]; exact_mod_cast hprod_nat
    have hdt_pos : (0 : ℝ) < (d : ℝ) * (C.t i₀ : ℝ) := by
      have : 1 ≤ C.t i₀ := C.ht_pos i₀; positivity
    have hlog := Real.log_lt_log (by have := C.u_ge_two ha (Or.inr rfl) i₀; positivity) hR
    push_cast at hlog
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (ne_of_gt (pow_pos hdt_pos m)),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, hdt_eq] at hlog
    have hdiff : (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 <
        (m : ℝ) * Real.log (((C.u i₀ : ℝ) + 1) / (C.u i₀ : ℝ)) := by
      rw [Real.log_div (by positivity) (ne_of_gt hu_pos)]
      linarith
    have hlog_ub : Real.log (((C.u i₀ : ℝ) + 1) / (C.u i₀ : ℝ)) ≤ 1 / (C.u i₀ : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos
        (div_pos (by positivity : (0 : ℝ) < (C.u i₀ : ℝ) + 1) hu_pos)
      have h2 : ((C.u i₀ : ℝ) + 1) / (C.u i₀ : ℝ) - 1 = 1 / (C.u i₀ : ℝ) := by
        field_simp [ne_of_gt hu_pos]
        ring
      linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmul_ub : (m : ℝ) * Real.log (((C.u i₀ : ℝ) + 1) / (C.u i₀ : ℝ)) ≤
        (m : ℝ) / (C.u i₀ : ℝ) := by
      have hdiv : (m : ℝ) / (C.u i₀ : ℝ) = (m : ℝ) * (1 / (C.u i₀ : ℝ)) := div_eq_mul_one_div _ _
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left hlog_ub hm_nn
    exact lt_of_lt_of_le hdiff hmul_ub
  exact ⟨h2S_lt_aK, hprod_nat, hpos_gap, hub_gap⟩

/-- Unified absolute linear-form upper bound (BOTH `b = +1` AND `b = -1`):
`|(C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log a| < m / (u i₀ - 1)`. -/
theorem abs_linear_form_lt {a m : ℕ} {b : ℤ} (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (hb : b = 1 ∨ b = -1) (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    |(C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ)| <
      (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
  rcases hb with rfl | rfl
  · obtain ⟨_, _, hpos, hub⟩ := C.plus_product_and_linear_form ha ha_odd i₀ hmin
    rw [abs_of_pos hpos]
    exact hub
  · obtain ⟨_, _, hpos, hub⟩ := C.minus_product_and_linear_form ha ha_odd i₀ hmin
    have hneg : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) < 0 := by linarith
    rw [abs_of_neg hneg]
    have hu2 : (2 : ℝ) ≤ (C.u i₀ : ℝ) := by exact_mod_cast C.u_ge_two ha (Or.inr rfl) i₀
    have hle : (m : ℝ) / (C.u i₀ : ℝ) ≤ (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by linarith) (by linarith)
    linarith

end AxbMCycle

/-- Explicit certified `2`-cycle `{17, 27}` (`17 → 43 → 108 → 54 → 27 → 68 → 34 → 17`)
of `5x + 1` as an `AxbMCycle 5 1 2` structure (`K = 3, S = 7`, primitive). -/
def fiveXPlusOneTwoCycle17 : AxbMCycle 5 1 2 where
  hm := by omega
  t := ![17, 27]
  k := ![2, 1]
  l := ![2, 2]
  ht_pos := by intro i; fin_cases i <;> decide
  ht_odd := by intro i; fin_cases i <;> decide
  hk_pos := by intro i; fin_cases i <;> decide
  hl_pos := by intro i; fin_cases i <;> decide
  hodd := by
    intro i j hj
    fin_cases i
    · change j < 2 at hj; interval_cases j <;> decide
    · change j < 1 at hj; interval_cases j; decide
  heven := by
    intro i j hj1 hj2
    fin_cases i
    · change 2 ≤ j at hj1; change j < 2 + 2 at hj2; interval_cases j <;> decide
    · change 1 ≤ j at hj1; change j < 1 + 2 at hj2; interval_cases j <;> decide
  hclose := by intro i; fin_cases i <;> decide

theorem fiveXPlusOneTwoCycle17_props :
    fiveXPlusOneTwoCycle17.K = 3 ∧
    fiveXPlusOneTwoCycle17.S = 7 ∧
    fiveXPlusOneTwoCycle17.IsPrimitive := by
  refine ⟨by decide, by decide, ?_⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [fiveXPlusOneTwoCycle17] at h ⊢

/-! ============================================================================
# Part 2: ZERO-PNT 15-Digit Log Bounds, Unconditional `K_max` Cutoffs &
#         Side-Split Unimodular Farey Bracket Elimination
============================================================================ -/

/-- **15-Digit Elementary Rational Bounds on `log 2`, `log 5`, `log 7`**
derived strictly from `Log23CF` (50-digit `log 2`) and `log2357_atanh_rat_bounds`
(`x = 1/9, N = 8` for `log(5/4)` and `x = 1/15, N = 7` for `log(8/7)`). -/
theorem log257_bounds_15 :
    ((693147180559945 : ℚ) / 10 ^ 15 : ℝ) < Real.log 2 ∧
      Real.log 2 < ((693147180559946 : ℚ) / 10 ^ 15 : ℝ) ∧
    ((1609437912434099 : ℚ) / 10 ^ 15 : ℝ) < Real.log 5 ∧
      Real.log 5 < ((1609437912434102 : ℚ) / 10 ^ 15 : ℝ) ∧
    ((1945910149055312 : ℚ) / 10 ^ 15 : ℝ) < Real.log 7 ∧
      Real.log 7 < ((1945910149055316 : ℚ) / 10 ^ 15 : ℝ) := by
  -- 15-digit log 2 from 50-digit Log23CF
  have h2lo50 := log2_gt_lo
  have h2hi50 := log2_lt_hi
  have h2lo : ((693147180559945 : ℚ) / 10 ^ 15 : ℝ) < Real.log 2 := by
    refine lt_trans ?_ h2lo50
    unfold log2NumLo
    push_cast
    norm_num
  have h2hi : Real.log 2 < ((693147180559946 : ℚ) / 10 ^ 15 : ℝ) := by
    refine lt_trans h2hi50 ?_
    unfold log2NumHi
    push_cast
    norm_num
  -- 15-digit log(5/4) from atanh(1/9), N = 8
  have h54 := log2357_atanh_rat_bounds (x := 1 / 9) (by norm_num) (by norm_num) 8
    (lo := 223143551314209 / 10 ^ 15) (hi := 223143551314210 / 10 ^ 15)
    (by norm_num [log2357AtanhSumRec]) (by norm_num [log2357AtanhSumRec])
  have h54_arg : (1 + ((1 / 9 : ℚ) : ℝ)) / (1 - ((1 / 9 : ℚ) : ℝ)) = 5 / 4 := by
    push_cast; norm_num
  rw [h54_arg, Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h54
  have h5lo : ((1609437912434099 : ℚ) / 10 ^ 15 : ℝ) < Real.log 5 := by
    push_cast at h2lo h54 ⊢; linarith [h2lo, h54.1]
  have h5hi : Real.log 5 < ((1609437912434102 : ℚ) / 10 ^ 15 : ℝ) := by
    push_cast at h2hi h54 ⊢; linarith [h2hi, h54.2]
  -- 15-digit log(8/7) from atanh(1/15), N = 7
  have h87 := log2357_atanh_rat_bounds (x := 1 / 15) (by norm_num) (by norm_num) 7
    (lo := 133531392624522 / 10 ^ 15) (hi := 133531392624523 / 10 ^ 15)
    (by norm_num [log2357AtanhSumRec]) (by norm_num [log2357AtanhSumRec])
  have h87_arg : (1 + ((1 / 15 : ℚ) : ℝ)) / (1 - ((1 / 15 : ℚ) : ℝ)) = 8 / 7 := by
    push_cast; norm_num
  rw [h87_arg, Real.log_div (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h87
  have h7lo : ((1945910149055312 : ℚ) / 10 ^ 15 : ℝ) < Real.log 7 := by
    push_cast at h2lo h87 ⊢; linarith [h2lo, h87.2]
  have h7hi : Real.log 7 < ((1945910149055316 : ℚ) / 10 ^ 15 : ℝ) := by
    push_cast at h2hi h87 ⊢; linarith [h2hi, h87.1]
  exact ⟨h2lo, h2hi, h5lo, h5hi, h7lo, h7hi⟩

/-- Clean rational upper bounds on the geometric valley-exponent sums
`D(a, m) = ∑_{j=0}^{m-1} (log a / log 2)^j` for `(a, m) ∈ {5, 7} × {2, 3}`. -/
theorem geom_sum_bounds :
    (∑ j ∈ Finset.range 2, (Real.log 5 / Real.log 2) ^ j) < (332193 : ℝ) / 100000 ∧
    (∑ j ∈ Finset.range 3, (Real.log 5 / Real.log 2) ^ j) < (871333 : ℝ) / 100000 ∧
    (∑ j ∈ Finset.range 2, (Real.log 7 / Real.log 2) ^ j) < (380736 : ℝ) / 100000 ∧
    (∑ j ∈ Finset.range 3, (Real.log 7 / Real.log 2) ^ j) < (1168860 : ℝ) / 100000 := by
  obtain ⟨h2lo, _, _, h5hi, _, h7hi⟩ := log257_bounds_15
  push_cast at h2lo h5hi h7hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hth5_pos : 0 < Real.log 5 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth7_pos : 0 < Real.log 7 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth5 : Real.log 5 / Real.log 2 < (2321929 : ℝ) / 1000000 := by
    rw [div_lt_iff₀ hlog2_pos]; nlinarith
  have hth7 : Real.log 7 / Real.log 2 < (2807355 : ℝ) / 1000000 := by
    rw [div_lt_iff₀ hlog2_pos]; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Finset.sum_range_succ]; linarith
  · simp [Finset.sum_range_succ]; nlinarith
  · simp [Finset.sum_range_succ]; linarith
  · simp [Finset.sum_range_succ]; nlinarith

/-- Helper: From `K * log 2 < D * log u` (`D > 0, u ≥ 2`) and `p * D ≤ q * K` (`q ≥ 1`),
deduce `2^p < u^q` (as real numbers, ZERO `rpow`!). -/
theorem pow_two_lt_u_pow_of_K_log {K p q u : ℕ} {D : ℝ}
    (hD : 0 < D) (hu : 2 ≤ u) (hq : 1 ≤ q)
    (hKlog : (K : ℝ) * Real.log 2 < D * Real.log (u : ℝ))
    (hpq : (p : ℝ) * D ≤ (q : ℝ) * (K : ℝ)) :
    ((2 : ℝ) ^ p) < (u : ℝ) ^ q := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
  have h1 : (p : ℝ) * Real.log 2 < (q : ℝ) * Real.log (u : ℝ) := by
    have hmul : (p : ℝ) * D * Real.log 2 ≤ (q : ℝ) * ((K : ℝ) * Real.log 2) := by
      nlinarith
    have hlt : (q : ℝ) * ((K : ℝ) * Real.log 2) < (q : ℝ) * (D * Real.log (u : ℝ)) :=
      mul_lt_mul_of_pos_left hKlog hq_pos
    have hcomb : D * ((p : ℝ) * Real.log 2) < D * ((q : ℝ) * Real.log (u : ℝ)) := by
      linarith
    exact lt_of_mul_lt_mul_left hcomb (le_of_lt hD)
  have hlog : Real.log ((2 : ℝ) ^ p) < Real.log ((u : ℝ) ^ q) := by
    rw [Real.log_pow, Real.log_pow]; exact h1
  exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog

/-- Helper: Exponential form of the valley lower bound:
`Real.exp ((K : ℝ) * Real.log 2 / D) < (u : ℝ)` whenever `K * log 2 < D * log u` (`D > 0, u ≥ 2`). -/
theorem exp_lt_u_of_K_log {K u : ℕ} {D : ℝ}
    (hD : 0 < D) (hu : 2 ≤ u)
    (hKlog : (K : ℝ) * Real.log 2 < D * Real.log (u : ℝ)) :
    Real.exp ((K : ℝ) * Real.log 2 / D) < (u : ℝ) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
  have hlt : (K : ℝ) * Real.log 2 / D < Real.log (u : ℝ) := (div_lt_iff₀ hD).mpr (by linarith)
  calc Real.exp ((K : ℝ) * Real.log 2 / D)
      < Real.exp (Real.log (u : ℝ)) := Real.exp_lt_exp.mpr hlt
    _ = (u : ℝ) := Real.exp_log hu_pos

/-- Helper: Tangent-line upper bound for `log K` at base point `K₀`:
for `0 < K₀ ≤ K`, `log K ≤ log K₀ + (K - K₀) / K₀`. -/
theorem log_le_tangent {K₀ K : ℝ} (hK0 : 0 < K₀) (hle : K₀ ≤ K) :
    Real.log K ≤ Real.log K₀ + (K - K₀) / K₀ := by
  have hK : 0 < K := lt_of_lt_of_le hK0 hle
  have h1 := Real.log_le_sub_one_of_pos (div_pos hK hK0)
  rw [Real.log_div (ne_of_gt hK) (ne_of_gt hK0)] at h1
  have h2 : K / K₀ - 1 = (K - K₀) / K₀ := by field_simp [ne_of_gt hK0]
  linarith

/-- Generic `K_max` cutoff lemma via the tangent line at `K₀`:
if `exp(-A) / K^B ≤ m / (u - 1)` with `K * log 2 < D * log u` and `u ≥ 10`,
and at `K₀` both the slope `(log 2)/D ≥ B / K₀` and the base inequality
`A + B * log K₀ + logCm < K₀ * log 2 / D` hold (where `log((10/9) * m) ≤ logCm`),
then `K < K₀`! -/
theorem K_lt_of_exp_cutoff {K m u : ℕ} {A B D K₀ logCm : ℝ}
    (hD : 0 < D) (hm : 1 ≤ m) (hK0 : 0 < K₀) (hu10 : (10 : ℝ) ≤ (u : ℝ))
    (hB : 0 ≤ B)
    (hKlog : (K : ℝ) * Real.log 2 < D * Real.log (u : ℝ))
    (hbound : Real.exp (-A) / (K : ℝ) ^ B ≤ (m : ℝ) / ((u : ℝ) - 1))
    (hlogCm : Real.log ((10 : ℝ) / 9 * (m : ℝ)) ≤ logCm)
    (hslope : B / K₀ ≤ Real.log 2 / D)
    (hbase : A + B * Real.log K₀ + logCm ≤ K₀ * Real.log 2 / D) :
    (K : ℝ) < K₀ := by
  by_contra hge
  push Not at hge
  have hK_pos : 0 < (K : ℝ) := lt_of_lt_of_le hK0 hge
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  have hu_sub : (9 : ℝ) / 10 * (u : ℝ) ≤ (u : ℝ) - 1 := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hstep1 : (m : ℝ) / ((u : ℝ) - 1) ≤ (10 : ℝ) / 9 * (m : ℝ) / (u : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) hu_pos]
    nlinarith
  have hstep2 : Real.exp (-A) / (K : ℝ) ^ B ≤ (10 : ℝ) / 9 * (m : ℝ) / (u : ℝ) :=
    le_trans hbound hstep1
  -- Take logs of both sides
  have hlog_ineq : Real.log (Real.exp (-A) / (K : ℝ) ^ B) ≤
      Real.log ((10 : ℝ) / 9 * (m : ℝ) / (u : ℝ)) :=
    Real.log_le_log (by positivity) hstep2
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_rpow hK_pos,
      Real.log_div (by positivity) (ne_of_gt hu_pos)] at hlog_ineq
  have hu_log : (K : ℝ) * Real.log 2 / D < Real.log (u : ℝ) := (div_lt_iff₀ hD).mpr (by linarith)
  have htan := log_le_tangent hK0 hge
  have hB_tan : B * Real.log (K : ℝ) ≤ B * Real.log K₀ + B / K₀ * ((K : ℝ) - K₀) := by
    have hmul := mul_le_mul_of_nonneg_left htan hB
    have heq : B * (Real.log K₀ + ((K : ℝ) - K₀) / K₀) =
        B * Real.log K₀ + B / K₀ * ((K : ℝ) - K₀) := by ring
    linarith
  have hslope_mul : B / K₀ * ((K : ℝ) - K₀) ≤ Real.log 2 / D * ((K : ℝ) - K₀) :=
    mul_le_mul_of_nonneg_right hslope (by linarith)
  have hlin : K₀ * Real.log 2 / D + Real.log 2 / D * ((K : ℝ) - K₀) =
      (K : ℝ) * Real.log 2 / D := by ring
  linarith

/-- **ZERO-PNT Unconditional `K ≤ 1730` Cutoff for `5x ± 1` `2`-Cycles**
(using `effective_linear_form_log2_log5_ge10`). -/
theorem five_x_two_cycle_K_le_1730 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 5 b 2) : C.K ≤ 1730 := by
  by_contra hgt
  have hK : 1731 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds).1
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((332193 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (1731 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := effective_linear_form_log2_log5_ge10 (k := C.K) (by omega) C.S
  have hgap := C.abs_linear_form_lt (by omega) (by decide) hb i₀ hmin
  have h10_exp : (10 : ℝ) ^ (-85 : ℤ) = Real.exp (-(85 * Real.log 10)) := by
    rw [zpow_neg, show (85 : ℤ) = ((85 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
        show (85 : ℝ) * Real.log 10 = ((85 : ℕ) : ℝ) * Real.log 10 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hbound : Real.exp (-(85 * Real.log 10)) / (C.K : ℝ) ^ (22 : ℝ) ≤
      (2 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    rw [← h10_exp, show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle := le_trans hlf (le_of_lt hgap)
    simpa only [Nat.cast_ofNat] using hle
  obtain ⟨h2lo, h2hi, h5lo, h5hi, _, h7hi⟩ := log257_bounds_15
  push_cast at h2lo h2hi h5lo h5hi h7hi
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  -- Upper bound on log(1731) via R = 2^6 * 5^(-4) * 7^5 = 1075648 / 625
  have hlog1731 : Real.log 1731 ≤
      6 * Real.log 2 - 4 * Real.log 5 + 5 * Real.log 7 + ((1731 : ℝ) * 625 / 1075648 - 1) := by
    have harg : (1731 : ℝ) = ((2 : ℝ) ^ 6 * (7 : ℝ) ^ 5 / (5 : ℝ) ^ 4) * ((1731 : ℝ) * 625 / 1075648) := by
      norm_num
    rw [harg, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    have htan := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1731 : ℝ) * 625 / 1075648)
    push_cast; linarith
  have hlogCm : Real.log ((10 : ℝ) / 9 * (2 : ℝ)) ≤ Real.log 5 - Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 2) (u := C.u i₀)
    (A := 85 * Real.log 10) (B := 22) (D := (332193 : ℝ) / 100000)
    (K₀ := 1731) (logCm := Real.log 5 - Real.log 2)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num)
    hKlog hbound hlogCm
    (by linarith)
    (by rw [hlog10]; linarith)
  have hKR : (1731 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

/-- **ZERO-PNT Unconditional `K ≤ 4828` Cutoff for `5x ± 1` `3`-Cycles**
(using `effective_linear_form_log2_log5_ge10`). -/
theorem five_x_three_cycle_K_le_4828 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 5 b 3) : C.K ≤ 4828 := by
  by_contra hgt
  have hK : 4829 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds).2.1
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((871333 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (4829 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := effective_linear_form_log2_log5_ge10 (k := C.K) (by omega) C.S
  have hgap := C.abs_linear_form_lt (by omega) (by decide) hb i₀ hmin
  have h10_exp : (10 : ℝ) ^ (-85 : ℤ) = Real.exp (-(85 * Real.log 10)) := by
    rw [zpow_neg, show (85 : ℤ) = ((85 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
        show (85 : ℝ) * Real.log 10 = ((85 : ℕ) : ℝ) * Real.log 10 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hbound : Real.exp (-(85 * Real.log 10)) / (C.K : ℝ) ^ (22 : ℝ) ≤
      (3 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    rw [← h10_exp, show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle := le_trans hlf (le_of_lt hgap)
    simpa only [Nat.cast_ofNat] using hle
  obtain ⟨h2lo, h2hi, h5lo, h5hi, _, h7hi⟩ := log257_bounds_15
  push_cast at h2lo h2hi h5lo h5hi h7hi
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  -- Upper bound on log(4829) via R = 2^7 * 5^(-5) * 7^6 = 15059072 / 3125
  have hlog4829 : Real.log 4829 ≤
      7 * Real.log 2 - 5 * Real.log 5 + 6 * Real.log 7 + ((4829 : ℝ) * 3125 / 15059072 - 1) := by
    have harg : (4829 : ℝ) = ((2 : ℝ) ^ 7 * (7 : ℝ) ^ 6 / (5 : ℝ) ^ 5) * ((4829 : ℝ) * 3125 / 15059072) := by
      norm_num
    rw [harg, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    have htan := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (4829 : ℝ) * 3125 / 15059072)
    push_cast; linarith
  have hlogCm : Real.log ((10 : ℝ) / 9 * (3 : ℝ)) ≤ Real.log 7 - Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 3) (u := C.u i₀)
    (A := 85 * Real.log 10) (B := 22) (D := (871333 : ℝ) / 100000)
    (K₀ := 4829) (logCm := Real.log 7 - Real.log 2)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num)
    hKlog hbound hlogCm
    (by linarith)
    (by rw [hlog10]; linarith)
  have hKR : (4829 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

/-- **ZERO-PNT Unconditional `K ≤ 223057` Cutoff for `7x ± 1` `2`-Cycles**
(using `log2357_effective_linear_form_log2_log7`). -/
theorem seven_x_two_cycle_K_le_223057 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 7 b 2) : C.K ≤ 223057 := by
  by_contra hgt
  have hK : 223058 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds).2.2.1
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((380736 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (223058 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := log2357_effective_linear_form_log2_log7 (k := C.K) (by omega) C.S
  have hgap := C.abs_linear_form_lt (by omega) (by decide) hb i₀ hmin
  have hbound : Real.exp (-(16100 : ℝ)) / (C.K : ℝ) ^ (1990 : ℝ) ≤
      (2 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    have hK_nn : (0 : ℝ) ≤ (C.K : ℝ) := Nat.cast_nonneg _
    rw [div_eq_mul_inv, ← Real.rpow_neg hK_nn]
    have hle := le_trans hlf (le_of_lt hgap)
    simpa only [Nat.cast_ofNat] using hle
  obtain ⟨h2lo, h2hi, _, h5hi, h7lo, _⟩ := log257_bounds_15
  push_cast at h2lo h2hi h5hi h7lo
  -- Upper bound on log(223058) via R = 2^2 * 5^8 * 7^(-1) = 1562500 / 7
  have hlog223058 : Real.log 223058 ≤
      2 * Real.log 2 + 8 * Real.log 5 - Real.log 7 + ((223058 : ℝ) * 7 / 1562500 - 1) := by
    have harg : (223058 : ℝ) = ((2 : ℝ) ^ 2 * (5 : ℝ) ^ 8 / 7) * ((223058 : ℝ) * 7 / 1562500) := by
      norm_num
    rw [harg, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
    have htan := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (223058 : ℝ) * 7 / 1562500)
    push_cast; linarith
  have hlogCm : Real.log ((10 : ℝ) / 9 * (2 : ℝ)) ≤ Real.log 5 - Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 2) (u := C.u i₀)
    (A := 16100) (B := 1990) (D := (380736 : ℝ) / 100000)
    (K₀ := 223058) (logCm := Real.log 5 - Real.log 2)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num)
    hKlog hbound hlogCm
    (by linarith)
    (by linarith)
  have hKR : (223058 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

/-- **ZERO-PNT Unconditional `K ≤ 724317` Cutoff for `7x ± 1` `3`-Cycles**
(using `log2357_effective_linear_form_log2_log7`). -/
theorem seven_x_three_cycle_K_le_724317 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 7 b 3) : C.K ≤ 724317 := by
  by_contra hgt
  have hK : 724318 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD := (geom_sum_bounds).2.2.2
  have hKlog0 := C.K_mul_log2_lt_sum_geom_mul_log_u (by omega) (by decide) hb (by omega) i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < C.u i₀ by have := C.u_ge_two (by omega) hb i₀; omega))
  have hKlog : (C.K : ℝ) * Real.log 2 < ((1168860 : ℝ) / 100000) * Real.log (C.u i₀ : ℝ) :=
    lt_trans hKlog0 (mul_lt_mul_of_pos_right hD hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (724318 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hKlog
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := log2357_effective_linear_form_log2_log7 (k := C.K) (by omega) C.S
  have hgap := C.abs_linear_form_lt (by omega) (by decide) hb i₀ hmin
  have hbound : Real.exp (-(16100 : ℝ)) / (C.K : ℝ) ^ (1990 : ℝ) ≤
      (3 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    have hK_nn : (0 : ℝ) ≤ (C.K : ℝ) := Nat.cast_nonneg _
    rw [div_eq_mul_inv, ← Real.rpow_neg hK_nn]
    have hle := le_trans hlf (le_of_lt hgap)
    simpa only [Nat.cast_ofNat] using hle
  obtain ⟨h2lo, h2hi, _, h5hi, h7lo, h7hi⟩ := log257_bounds_15
  push_cast at h2lo h2hi h5hi h7lo h7hi
  -- Upper bound on log(724318) via R = 2^7 * 5^9 * 7^(-3) = 250000000 / 343
  have hlog724318 : Real.log 724318 ≤
      7 * Real.log 2 + 9 * Real.log 5 - 3 * Real.log 7 + ((724318 : ℝ) * 343 / 250000000 - 1) := by
    have harg : (724318 : ℝ) = ((2 : ℝ) ^ 7 * (5 : ℝ) ^ 9 / (7 : ℝ) ^ 3) * ((724318 : ℝ) * 343 / 250000000) := by
      norm_num
    rw [harg, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    have htan := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (724318 : ℝ) * 343 / 250000000)
    push_cast; linarith
  have hlogCm : Real.log ((10 : ℝ) / 9 * (3 : ℝ)) ≤ Real.log 7 - Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 3) (u := C.u i₀)
    (A := 16100) (B := 1990) (D := (1168860 : ℝ) / 100000)
    (K₀ := 724318) (logCm := Real.log 7 - Real.log 2)
    (by norm_num) (by omega) (by norm_num) hu10 (by norm_num)
    hKlog hbound hlogCm
    (by linarith)
    (by linarith)
  have hKR : (724318 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

/-- **Universal Side-Split Unimodular Farey Elimination Lemma**:
Given a unimodular bracket `pR * qL = pL * qR + 1` with `pL / qL < log_2 a < pR / qR`,
eliminates ALL `AxbMCycle a b m` (`b = ±1`, `2 ≤ m`) with `lo ≤ C.K ≤ qL + qR - 1`,
provided:
1. Non-endpoint (`S / K ≠ pL / qL` and `S / K ≠ pR / qR`):
   `1 + m * max(qL, qR) / log 2 ≤ M_non` and `M_non < u` (certified via `2^{p_n} < u^{q_n}`),
2. Left endpoint (`S / K = pL / qL`, **EXCLUSIVELY `b = -1`**!):
   `K = t * qL ≥ lo ⇒ t ≥ tL`, and `m / (tL * (qL * log a - pL * log 2)) ≤ M_L < u`,
3. Right endpoint (`S / K = pR / qR`, **EXCLUSIVELY `b = +1`**!):
   `K = t * qR ≥ lo ⇒ t ≥ tR`, and `1 + m / (tR * (pR * log 2 - qR * log a)) ≤ M_R < u`. -/
theorem side_split_farey_elim {a m : ℕ} {b : ℤ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1) (hm2 : 2 ≤ m)
    (C : AxbMCycle a b m) {D : ℝ} (hD_pos : 0 < D)
    (hD_ub : (∑ j ∈ Finset.range m, (Real.log (a : ℝ) / Real.log 2) ^ j) < D)
    {lo pL qL pR qR tL tR pNon qNon pLe qLe pRe qRe : ℕ}
    (hqL_pos : 1 ≤ qL) (hqR_pos : 1 ≤ qR)
    (hunimod : pR * qL = pL * qR + 1)
    (hK_lo : lo ≤ C.K) (hK_hi : C.K ≤ qL + qR - 1)
    (hgapL_pos : 0 < (qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2)
    (hgapR_pos : 0 < (pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ))
    (htL : 1 ≤ tL) (htL_lo : (tL - 1) * qL < lo)
    (htR : 1 ≤ tR) (htR_lo : (tR - 1) * qR < lo)
    -- Non-endpoint power certificate
    (hqNon : 1 ≤ qNon)
    (hpNon_exp : (pNon : ℝ) * D ≤ (qNon : ℝ) * (lo : ℝ))
    (hnon_cert : (1 + (m : ℝ) * (max qL qR : ℝ) / Real.log 2) ^ qNon ≤ (2 : ℝ) ^ pNon)
    -- Left-endpoint power certificate (b = -1 only!)
    (hqLe : 1 ≤ qLe)
    (hpLe_exp : (pLe : ℝ) * D ≤ (qLe : ℝ) * ((tL * qL : ℕ) : ℝ))
    (hL_cert : ((m : ℝ) / ((tL : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2))) ^ qLe ≤
      (2 : ℝ) ^ pLe)
    -- Right-endpoint power certificate (b = +1 only!)
    (hqRe : 1 ≤ qRe)
    (hpRe_exp : (pRe : ℝ) * D ≤ (qRe : ℝ) * ((tR * qR : ℕ) : ℝ))
    (hR_cert : (1 + (m : ℝ) / ((tR : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)))) ^ qRe ≤
      (2 : ℝ) ^ pRe) :
    False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hu2 : 2 ≤ C.u i₀ := C.u_ge_two ha hb i₀
  have hu_pos : (0 : ℝ) < (C.u i₀ : ℝ) := by positivity
  have hu_log_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < C.u i₀))
  have hKlog : (C.K : ℝ) * Real.log 2 < D * Real.log (C.u i₀ : ℝ) :=
    lt_trans (C.K_mul_log2_lt_sum_geom_mul_log_u ha ha_odd hb hm2 i₀)
      (mul_lt_mul_of_pos_right hD_ub hu_log_pos)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap_abs := C.abs_linear_form_lt ha ha_odd hb i₀ hmin
  -- Helper: from M^q <= 2^p < u^q (with M >= 0, q >= 1), deduce M < u
  have pow_cancel : ∀ (M : ℝ) (p q : ℕ), 0 ≤ M → 1 ≤ q → M ^ q ≤ (2 : ℝ) ^ p →
      (2 : ℝ) ^ p < (C.u i₀ : ℝ) ^ q → M < (C.u i₀ : ℝ) := by
    intro M p q hM hq h1 h2
    have hlt : M ^ q < (C.u i₀ : ℝ) ^ q := lt_of_le_of_lt h1 h2
    by_contra hge
    push Not at hge
    have : (C.u i₀ : ℝ) ^ q ≤ M ^ q := pow_le_pow_left₀ (le_of_lt hu_pos) hge q
    linarith
  -- Dichotomy on S/K relative to [pL/qL, pR/qR]
  by_cases hltL : C.S * qL < C.K * pL
  · -- Case 1a: S / K < pL / qL => K*pL - S*qL >= 1 => |S*log2 - K*loga| > log2 / qL
    have hdiff1 : (1 : ℝ) ≤ (C.K : ℝ) * (pL : ℝ) - (C.S : ℝ) * (qL : ℝ) := by
      have : C.S * qL + 1 ≤ C.K * pL := by omega
      have hR : ((C.S * qL + 1 : ℕ) : ℝ) ≤ ((C.K * pL : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    have hqL_R : (0 : ℝ) < (qL : ℝ) := by exact_mod_cast hqL_pos
    have hK_nn : (0 : ℝ) ≤ (C.K : ℝ) := Nat.cast_nonneg _
    have hqL_lf : Real.log 2 <
        (qL : ℝ) * ((C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2) := by
      have hid : (qL : ℝ) * ((C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2) =
          ((C.K : ℝ) * (pL : ℝ) - (C.S : ℝ) * (qL : ℝ)) * Real.log 2 +
          (C.K : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) := by ring
      rw [hid]
      have h1 : Real.log 2 ≤ ((C.K : ℝ) * (pL : ℝ) - (C.S : ℝ) * (qL : ℝ)) * Real.log 2 := by
        nlinarith
      have h2 : 0 < (C.K : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) :=
        mul_pos (by exact_mod_cast C.K_pos) hgapL_pos
      linarith
    have hlf_gt : Real.log 2 / (max qL qR : ℝ) <
        |(C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ)| := by
      have hmax_ge : (qL : ℝ) ≤ (max qL qR : ℝ) := by exact_mod_cast le_max_left qL qR
      have h1 : Real.log 2 / (max qL qR : ℝ) ≤ Real.log 2 / (qL : ℝ) :=
        div_le_div_of_nonneg_left (le_of_lt hlog2_pos) hqL_R hmax_ge
      have h2 : Real.log 2 / (qL : ℝ) <
          (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 :=
        (div_lt_iff₀ hqL_R).mpr (by linarith)
      have h3 : (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 ≤
          |(C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    have hu_gt : 1 + (m : ℝ) * (max qL qR : ℝ) / Real.log 2 < (C.u i₀ : ℝ) := by
      apply pow_cancel _ pNon qNon (by positivity) hqNon hnon_cert
      exact pow_two_lt_u_pow_of_K_log hD_pos hu2 hqNon hKlog
        (le_trans hpNon_exp (mul_le_mul_of_nonneg_left (by exact_mod_cast hK_lo) (Nat.cast_nonneg _)))
    have hmax_pos : (0 : ℝ) < (max qL qR : ℝ) := by
      have : 1 ≤ max qL qR := le_trans hqL_pos (le_max_left _ _)
      exact_mod_cast this
    have hu1_pos : (0 : ℝ) < (C.u i₀ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (C.u i₀ : ℝ) := by exact_mod_cast hu2
      linarith
    have hcontr : (m : ℝ) / ((C.u i₀ : ℝ) - 1) < Real.log 2 / (max qL qR : ℝ) := by
      rw [div_lt_div_iff₀ hu1_pos hmax_pos]
      have h1 : (m : ℝ) * (max qL qR : ℝ) / Real.log 2 < (C.u i₀ : ℝ) - 1 := by linarith
      exact (div_lt_iff₀ hlog2_pos).mp h1 |>.trans_eq (by ring)
    linarith
  · by_cases hgtR : C.K * pR < C.S * qR
    · -- Case 1b: S / K > pR / qR => S*qR - K*pR >= 1 => |S*log2 - K*loga| > log2 / qR
      have hdiff1 : (1 : ℝ) ≤ (C.S : ℝ) * (qR : ℝ) - (C.K : ℝ) * (pR : ℝ) := by
        have : C.K * pR + 1 ≤ C.S * qR := by omega
        have hR : ((C.K * pR + 1 : ℕ) : ℝ) ≤ ((C.S * qR : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hR; linarith
      have hqR_R : (0 : ℝ) < (qR : ℝ) := by exact_mod_cast hqR_pos
      have hqR_lf : Real.log 2 <
          (qR : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ)) := by
        have hid : (qR : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ)) =
            ((C.S : ℝ) * (qR : ℝ) - (C.K : ℝ) * (pR : ℝ)) * Real.log 2 +
            (C.K : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) := by ring
        rw [hid]
        have h1 : Real.log 2 ≤ ((C.S : ℝ) * (qR : ℝ) - (C.K : ℝ) * (pR : ℝ)) * Real.log 2 := by
          nlinarith
        have h2 : 0 < (C.K : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) :=
          mul_pos (by exact_mod_cast C.K_pos) hgapR_pos
        linarith
      have hlf_gt : Real.log 2 / (max qL qR : ℝ) <
          |(C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ)| := by
        have hmax_ge : (qR : ℝ) ≤ (max qL qR : ℝ) := by exact_mod_cast le_max_right qL qR
        have h1 : Real.log 2 / (max qL qR : ℝ) ≤ Real.log 2 / (qR : ℝ) :=
          div_le_div_of_nonneg_left (le_of_lt hlog2_pos) hqR_R hmax_ge
        have h2 : Real.log 2 / (qR : ℝ) <
            (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) :=
          (div_lt_iff₀ hqR_R).mpr (by linarith)
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (le_abs_self _))
      have hu_gt : 1 + (m : ℝ) * (max qL qR : ℝ) / Real.log 2 < (C.u i₀ : ℝ) := by
        apply pow_cancel _ pNon qNon (by positivity) hqNon hnon_cert
        exact pow_two_lt_u_pow_of_K_log hD_pos hu2 hqNon hKlog
          (le_trans hpNon_exp (mul_le_mul_of_nonneg_left (by exact_mod_cast hK_lo) (Nat.cast_nonneg _)))
      have hmax_pos : (0 : ℝ) < (max qL qR : ℝ) := by
        have : 1 ≤ max qL qR := le_trans hqR_pos (le_max_right _ _)
        exact_mod_cast this
      have hu1_pos : (0 : ℝ) < (C.u i₀ : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (C.u i₀ : ℝ) := by exact_mod_cast hu2
        linarith
      have hcontr : (m : ℝ) / ((C.u i₀ : ℝ) - 1) < Real.log 2 / (max qL qR : ℝ) := by
        rw [div_lt_div_iff₀ hu1_pos hmax_pos]
        have h1 : (m : ℝ) * (max qL qR : ℝ) / Real.log 2 < (C.u i₀ : ℝ) - 1 := by linarith
        exact (div_lt_iff₀ hlog2_pos).mp h1 |>.trans_eq (by ring)
      linarith
    · -- Now C.K * pL ≤ C.S * qL and C.S * qR ≤ C.K * pR
      by_cases heqL : C.S * qL = C.K * pL
      · -- Case 2: Left endpoint S / K = pL / qL => EXCLUSIVELY b = -1!
        -- Get qL ∣ C.K directly from unimodularity:
        have hqL_dvd : qL ∣ C.K := by
          apply Int.ofNat_dvd.mp
          refine ⟨(C.K : ℤ) * (pR : ℤ) - (C.S : ℤ) * (qR : ℤ), ?_⟩
          have huZ : (pR : ℤ) * (qL : ℤ) = (pL : ℤ) * (qR : ℤ) + 1 := by exact_mod_cast hunimod
          have heqZ : (C.S : ℤ) * (qL : ℤ) = (C.K : ℤ) * (pL : ℤ) := by exact_mod_cast heqL
          calc (C.K : ℤ) = (C.K : ℤ) * ((pR : ℤ) * (qL : ℤ) - (pL : ℤ) * (qR : ℤ)) := by rw [huZ]; ring
            _ = (qL : ℤ) * ((C.K : ℤ) * (pR : ℤ)) - ((C.K : ℤ) * (pL : ℤ)) * (qR : ℤ) := by ring
            _ = (qL : ℤ) * ((C.K : ℤ) * (pR : ℤ)) - ((C.S : ℤ) * (qL : ℤ)) * (qR : ℤ) := by rw [← heqZ]
            _ = (qL : ℤ) * ((C.K : ℤ) * (pR : ℤ) - (C.S : ℤ) * (qR : ℤ)) := by ring
        obtain ⟨t, ht_eq⟩ := hqL_dvd
        have ht_ge : tL ≤ t := by
          by_contra hlt
          have h1 : t ≤ tL - 1 := by omega
          have h2 : qL * t ≤ qL * (tL - 1) := Nat.mul_le_mul_left qL h1
          have h3 : C.K < lo := lt_of_le_of_lt (ht_eq ▸ h2) (by rw [Nat.mul_comm]; exact htL_lo)
          omega
        have hS_eq : C.S = pL * t := by
          have : C.S * qL = (pL * t) * qL := by rw [heqL, ht_eq]; ring
          exact Nat.eq_of_mul_eq_mul_right (by omega) this
        -- Exact linear form at left endpoint: K*log a - S*log 2 = t*(qL*log a - pL*log 2) > 0
        have hlf_eq : (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 =
            (t : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) := by
          rw [ht_eq, hS_eq]; push_cast; ring
        have hlf_pos : 0 < (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 := by
          rw [hlf_eq]
          exact mul_pos (by exact_mod_cast (show 1 ≤ t by omega)) hgapL_pos
        rcases hb with rfl | rfl
        · -- b = +1 is IMPOSSIBLE at the left endpoint!
          obtain ⟨_, _, hpos, _⟩ := C.plus_product_and_linear_form ha ha_odd i₀ hmin
          linarith only [hlf_pos, hpos]
        · -- b = -1 uses sharp bound m / u i0!
          obtain ⟨_, _, _, hub⟩ := C.minus_product_and_linear_form ha ha_odd i₀ hmin
          have hK_ge_tL : tL * qL ≤ C.K := by
            rw [ht_eq, Nat.mul_comm tL qL]; exact Nat.mul_le_mul_left qL ht_ge
          have hu_gt : (m : ℝ) / ((tL : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2)) <
              (C.u i₀ : ℝ) := by
            apply pow_cancel _ pLe qLe (by positivity) hqLe hL_cert
            exact pow_two_lt_u_pow_of_K_log hD_pos hu2 hqLe hKlog
              (le_trans hpLe_exp (mul_le_mul_of_nonneg_left (by exact_mod_cast hK_ge_tL) (Nat.cast_nonneg _)))
          have ht_le_t : (tL : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
          have hdenom_pos : 0 < (tL : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) :=
            mul_pos (by exact_mod_cast htL) hgapL_pos
          have hmul_u : (m : ℝ) < (C.u i₀ : ℝ) *
              ((tL : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2)) := by
            have h := (div_lt_iff₀ hdenom_pos).mp hu_gt
            linarith only [h]
          have hmul_u2 : (C.u i₀ : ℝ) *
              ((tL : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2)) ≤
              (C.u i₀ : ℝ) * ((t : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hu_pos)
            exact mul_le_mul_of_nonneg_right ht_le_t (le_of_lt hgapL_pos)
          have hub_mul : (C.u i₀ : ℝ) *
              ((C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2) < (m : ℝ) := by
            have h := (lt_div_iff₀ hu_pos).mp hub
            linarith only [h]
          rw [hlf_eq] at hub_mul
          linarith only [hmul_u, hmul_u2, hub_mul]
      · by_cases heqR : C.S * qR = C.K * pR
        · -- Case 3: Right endpoint S / K = pR / qR => EXCLUSIVELY b = +1!
          have hqR_dvd : qR ∣ C.K := by
            apply Int.ofNat_dvd.mp
            refine ⟨(C.S : ℤ) * (qL : ℤ) - (C.K : ℤ) * (pL : ℤ), ?_⟩
            have huZ : (pR : ℤ) * (qL : ℤ) = (pL : ℤ) * (qR : ℤ) + 1 := by exact_mod_cast hunimod
            have heqZ : (C.S : ℤ) * (qR : ℤ) = (C.K : ℤ) * (pR : ℤ) := by exact_mod_cast heqR
            calc (C.K : ℤ) = (C.K : ℤ) * ((pR : ℤ) * (qL : ℤ) - (pL : ℤ) * (qR : ℤ)) := by rw [huZ]; ring
              _ = ((C.K : ℤ) * (pR : ℤ)) * (qL : ℤ) - (qR : ℤ) * ((C.K : ℤ) * (pL : ℤ)) := by ring
              _ = ((C.S : ℤ) * (qR : ℤ)) * (qL : ℤ) - (qR : ℤ) * ((C.K : ℤ) * (pL : ℤ)) := by rw [← heqZ]
              _ = (qR : ℤ) * ((C.S : ℤ) * (qL : ℤ) - (C.K : ℤ) * (pL : ℤ)) := by ring
          obtain ⟨t, ht_eq⟩ := hqR_dvd
          have ht_ge : tR ≤ t := by
            by_contra hlt
            have h1 : t ≤ tR - 1 := by omega
            have h2 : qR * t ≤ qR * (tR - 1) := Nat.mul_le_mul_left qR h1
            have h3 : C.K < lo := lt_of_le_of_lt (ht_eq ▸ h2) (by rw [Nat.mul_comm]; exact htR_lo)
            omega
          have hS_eq : C.S = pR * t := by
            have : C.S * qR = (pR * t) * qR := by rw [heqR, ht_eq]; ring
            exact Nat.eq_of_mul_eq_mul_right (by omega) this
          have hlf_eq : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) =
              (t : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) := by
            rw [ht_eq, hS_eq]; push_cast; ring
          have hlf_pos : 0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) := by
            rw [hlf_eq]
            exact mul_pos (by exact_mod_cast (show 1 ≤ t by omega)) hgapR_pos
          rcases hb with rfl | rfl
          · -- b = +1 uses sharp bound m / (u i0 - 1)!
            obtain ⟨_, _, _, hub⟩ := C.plus_product_and_linear_form ha ha_odd i₀ hmin
            have hK_ge_tR : tR * qR ≤ C.K := by
              rw [ht_eq, Nat.mul_comm tR qR]; exact Nat.mul_le_mul_left qR ht_ge
            have hu_gt : 1 + (m : ℝ) / ((tR : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ))) <
                (C.u i₀ : ℝ) := by
              apply pow_cancel _ pRe qRe (by positivity) hqRe hR_cert
              exact pow_two_lt_u_pow_of_K_log hD_pos hu2 hqRe hKlog
                (le_trans hpRe_exp (mul_le_mul_of_nonneg_left (by exact_mod_cast hK_ge_tR) (Nat.cast_nonneg _)))
            have ht_le_t : (tR : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
            have hdenom_pos : 0 < (tR : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) :=
              mul_pos (by exact_mod_cast htR) hgapR_pos
            have hu1_pos : (0 : ℝ) < (C.u i₀ : ℝ) - 1 := by
              have h2 : (2 : ℝ) ≤ (C.u i₀ : ℝ) := by exact_mod_cast hu2
              linarith only [h2]
            have hmul_u : (m : ℝ) < ((C.u i₀ : ℝ) - 1) *
                ((tR : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ))) := by
              have h1 : (m : ℝ) / ((tR : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ))) <
                  (C.u i₀ : ℝ) - 1 := by linarith only [hu_gt]
              have h := (div_lt_iff₀ hdenom_pos).mp h1
              linarith only [h]
            have hmul_u2 : ((C.u i₀ : ℝ) - 1) *
                ((tR : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ))) ≤
                ((C.u i₀ : ℝ) - 1) * ((t : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hu1_pos)
              exact mul_le_mul_of_nonneg_right ht_le_t (le_of_lt hgapR_pos)
            have hub_mul : ((C.u i₀ : ℝ) - 1) *
                ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ)) < (m : ℝ) := by
              have h := (lt_div_iff₀ hu1_pos).mp hub
              linarith only [h]
            rw [hlf_eq] at hub_mul
            linarith only [hmul_u, hmul_u2, hub_mul]
          · -- b = -1 is IMPOSSIBLE at the right endpoint!
            obtain ⟨_, _, hpos, _⟩ := C.minus_product_and_linear_form ha ha_odd i₀ hmin
            linarith only [hlf_pos, hpos]
        · -- Case 4: Strict interior pL / qL < S / K < pR / qR => K >= qL + qR (contradiction!)
          have hA : 1 ≤ C.S * qL - C.K * pL := by omega
          have hB : 1 ≤ C.K * pR - C.S * qR := by omega
          have hK_ident : C.K = (C.S * qL - C.K * pL) * qR + (C.K * pR - C.S * qR) * qL := by
            have hZ : (C.K : ℤ) =
                ((C.S : ℤ) * (qL : ℤ) - (C.K : ℤ) * (pL : ℤ)) * (qR : ℤ) +
                ((C.K : ℤ) * (pR : ℤ) - (C.S : ℤ) * (qR : ℤ)) * (qL : ℤ) := by
              have huZ : (pR : ℤ) * (qL : ℤ) = (pL : ℤ) * (qR : ℤ) + 1 := by exact_mod_cast hunimod
              calc (C.K : ℤ) = (C.K : ℤ) * ((pR : ℤ) * (qL : ℤ) - (pL : ℤ) * (qR : ℤ)) := by rw [huZ]; ring
                _ = ((C.S : ℤ) * (qL : ℤ) - (C.K : ℤ) * (pL : ℤ)) * (qR : ℤ) +
                    ((C.K : ℤ) * (pR : ℤ) - (C.S : ℤ) * (qR : ℤ)) * (qL : ℤ) := by ring
            have hle1 : C.K * pL ≤ C.S * qL := by omega
            have hle2 : C.S * qR ≤ C.K * pR := by omega
            zify [hle1, hle2]
            exact hZ
          have hge_sum : qL + qR ≤ C.K := by
            calc qL + qR = 1 * qR + 1 * qL := by ring
              _ ≤ (C.S * qL - C.K * pL) * qR + (C.K * pR - C.S * qR) * qL :=
                  Nat.add_le_add (Nat.mul_le_mul_right qR hA) (Nat.mul_le_mul_right qL hB)
              _ = C.K := hK_ident.symm
          omega

/-- **Part 2A**: Every `AxbMCycle 5 b 2` (`b = ±1`) satisfies **`C.K ≤ 34`**
(2 side-split Farey brackets covering `[35..2074] > 1730`). -/
theorem five_x_two_cycle_K_le_34 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 5 b 2) : C.K ≤ 34 := by
  have hK1730 := five_x_two_cycle_K_le_1730 hb C
  obtain ⟨h2lo, h2hi, h5lo, h5hi, _, _⟩ := log257_bounds_15
  push_cast at h2lo h2hi h5lo h5hi
  have hD := (geom_sum_bounds).1
  by_contra hgt
  by_cases h58 : C.K ≤ 58
  · -- Bracket 1: [35..58], (65/28, 72/31)
    have hgapL : (9694811758282 : ℝ) / 10 ^ 15 < 28 * Real.log 5 - 65 * Real.log 2 := by linarith
    have hgapR : (14021714858878 : ℝ) / 10 ^ 15 < 72 * Real.log 2 - 31 * Real.log 5 := by linarith
    exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
      (lo := 35) (pL := 65) (qL := 28) (pR := 72) (qR := 31)
      (tL := 2) (tR := 2) (pNon := 7) (qNon := 1) (pLe := 7) (qLe := 1) (pRe := 7) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by simp only [Nat.cast_ofNat]; linarith) (by simp only [Nat.cast_ofNat]; linarith)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (by
        simp only [pow_one, Nat.cast_ofNat]
        have h1 : (2 : ℝ) * 31 / Real.log 2 ≤ (2 : ℝ) * 31 / ((693147180559945 : ℝ) / 10 ^ 15) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt h2lo)
        norm_num at h1 ⊢; linarith)
      (by omega) (by norm_num)
      (by
        simp only [Nat.cast_ofNat, pow_one]
        have h1 : (2 : ℝ) / (2 * (28 * Real.log 5 - 65 * Real.log 2)) ≤
            (2 : ℝ) / (2 * ((9694811758282 : ℝ) / 10 ^ 15)) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        norm_num at h1 ⊢; linarith)
      (by omega) (by norm_num)
      (by
        simp only [Nat.cast_ofNat, pow_one]
        have h1 : (2 : ℝ) / (2 * (72 * Real.log 2 - 31 * Real.log 5)) ≤
            (2 : ℝ) / (2 * ((14021714858878 : ℝ) / 10 ^ 15)) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        norm_num at h1 ⊢; linarith)
  · -- Bracket 2: [59..2074], (3325/1432, 1493/643)
    have hgapL : (715243809318 : ℝ) / 10 ^ 15 < 1432 * Real.log 5 - 3325 * Real.log 2 := by linarith
    have hgapR : (162880870299 : ℝ) / 10 ^ 15 < 1493 * Real.log 2 - 643 * Real.log 5 := by linarith
    exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
      (lo := 59) (pL := 3325) (qL := 1432) (pR := 1493) (qR := 643)
      (tL := 1) (tR := 1) (pNon := 13) (qNon := 1) (pLe := 12) (qLe := 1) (pRe := 14) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by simp only [Nat.cast_ofNat]; linarith) (by simp only [Nat.cast_ofNat]; linarith)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (by
        simp only [pow_one, Nat.cast_ofNat]
        have h1 : (2 : ℝ) * 1432 / Real.log 2 ≤ (2 : ℝ) * 1432 / ((693147180559945 : ℝ) / 10 ^ 15) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt h2lo)
        norm_num at h1 ⊢; linarith)
      (by omega) (by norm_num)
      (by
        simp only [Nat.cast_ofNat, Nat.cast_one, pow_one, one_mul]
        have h1 : (2 : ℝ) / (1432 * Real.log 5 - 3325 * Real.log 2) ≤
            (2 : ℝ) / ((715243809318 : ℝ) / 10 ^ 15) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hgapL)
        norm_num at h1 ⊢; linarith)
      (by omega) (by norm_num)
      (by
        simp only [Nat.cast_ofNat, Nat.cast_one, pow_one, one_mul]
        have h1 : (2 : ℝ) / (1493 * Real.log 2 - 643 * Real.log 5) ≤
            (2 : ℝ) / ((162880870299 : ℝ) / 10 ^ 15) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hgapR)
        norm_num at h1 ⊢; linarith)

/-- **Part 2B**: Every `AxbMCycle 7 b 2` (`b = ±1`) satisfies **`C.K ≤ 34`**
(2 side-split Farey brackets covering `[35..270974] > 223057`). -/
theorem seven_x_two_cycle_K_le_34 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 7 b 2) : C.K ≤ 34 := by
  have hK223 := seven_x_two_cycle_K_le_223057 hb C
  obtain ⟨h2lo, h2hi, _, _, h7lo, h7hi⟩ := log257_bounds_15
  push_cast at h2lo h2hi h7lo h7hi
  have hD := (geom_sum_bounds).2.2.1
  by_contra hgt
  by_cases h82 : C.K ≤ 82
  · -- Bracket 1: [35..82], (160/57, 73/26)
    have hgapL : (13329606561424 : ℝ) / 10 ^ 15 < 57 * Real.log 7 - 160 * Real.log 2 := by linarith
    have hgapR : (6080305437769 : ℝ) / 10 ^ 15 < 73 * Real.log 2 - 26 * Real.log 7 := by linarith
    exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
      (lo := 35) (pL := 160) (qL := 57) (pR := 73) (qR := 26)
      (tL := 1) (tR := 2) (pNon := 8) (qNon := 1) (pLe := 8) (qLe := 1) (pRe := 8) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by simp only [Nat.cast_ofNat]; linarith) (by simp only [Nat.cast_ofNat]; linarith)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (by
        simp only [pow_one, Nat.cast_ofNat]
        have h1 : (2 : ℝ) * 57 / Real.log 2 ≤ (2 : ℝ) * 57 / ((693147180559945 : ℝ) / 10 ^ 15) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt h2lo)
        norm_num at h1 ⊢; linarith)
      (by omega) (by norm_num)
      (by
        simp only [Nat.cast_ofNat, Nat.cast_one, pow_one, one_mul]
        have h1 : (2 : ℝ) / (57 * Real.log 7 - 160 * Real.log 2) ≤
            (2 : ℝ) / ((13329606561424 : ℝ) / 10 ^ 15) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hgapL)
        norm_num at h1 ⊢; linarith)
      (by omega) (by norm_num)
      (by
        simp only [Nat.cast_ofNat, pow_one]
        have h1 : (2 : ℝ) / (2 * (73 * Real.log 2 - 26 * Real.log 7)) ≤
            (2 : ℝ) / (2 * ((6080305437769 : ℝ) / 10 ^ 15)) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        norm_num at h1 ⊢; linarith)
  · -- Bracket 2: [83..270974], (504375/179662, 256348/91313)
    have hgapL : (4652700794 : ℝ) / 10 ^ 15 < 179662 * Real.log 7 - 504375 * Real.log 2 := by linarith
    have hgapR : (1492710952 : ℝ) / 10 ^ 15 < 256348 * Real.log 2 - 91313 * Real.log 7 := by linarith
    exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
      (lo := 83) (pL := 504375) (qL := 179662) (pR := 256348) (qR := 91313)
      (tL := 1) (tR := 1) (pNon := 19) (qNon := 1) (pLe := 19) (qLe := 1) (pRe := 21) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by simp only [Nat.cast_ofNat]; linarith) (by simp only [Nat.cast_ofNat]; linarith)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (by
        simp only [pow_one, Nat.cast_ofNat]
        have h1 : (2 : ℝ) * 179662 / Real.log 2 ≤ (2 : ℝ) * 179662 / ((693147180559945 : ℝ) / 10 ^ 15) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt h2lo)
        norm_num at h1 ⊢; linarith)
      (by omega) (by norm_num)
      (by
        simp only [Nat.cast_ofNat, Nat.cast_one, pow_one, one_mul]
        have h1 : (2 : ℝ) / (179662 * Real.log 7 - 504375 * Real.log 2) ≤
            (2 : ℝ) / ((4652700794 : ℝ) / 10 ^ 15) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hgapL)
        norm_num at h1 ⊢; linarith)
      (by omega) (by norm_num)
      (by
        simp only [Nat.cast_ofNat, Nat.cast_one, pow_one, one_mul]
        have h1 : (2 : ℝ) / (256348 * Real.log 2 - 91313 * Real.log 7) ≤
            (2 : ℝ) / ((1492710952 : ℝ) / 10 ^ 15) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hgapR)
        norm_num at h1 ⊢; linarith)

/-- **Part 2C**: Every `AxbMCycle 5 b 3` (`b = ±1`) satisfies **`C.K ≤ 78`**
(3 side-split Farey brackets covering `[79..8650] > 4828`). -/
theorem five_x_three_cycle_K_le_78 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 5 b 3) : C.K ≤ 78 := by
  have hK4828 := five_x_three_cycle_K_le_4828 hb C
  obtain ⟨h2lo, h2hi, h5lo, h5hi, _, _⟩ := log257_bounds_15
  push_cast at h2lo h2hi h5lo h5hi
  have hD := (geom_sum_bounds).2.1
  by_contra hgt
  by_cases h86 : C.K ≤ 86
  · -- Bracket 1: [79..86], (65/28, 137/59)
    have hgapL : (9694811758282 : ℝ) / 10 ^ 15 < 28 * Real.log 5 - 65 * Real.log 2 := by linarith
    have hgapR : (4326903100447 : ℝ) / 10 ^ 15 < 137 * Real.log 2 - 59 * Real.log 5 := by linarith
    exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
      (lo := 79) (pL := 65) (qL := 28) (pR := 137) (qR := 59)
      (tL := 3) (tR := 2) (pNon := 9) (qNon := 1) (pLe := 7) (qLe := 1) (pRe := 9) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by simp only [Nat.cast_ofNat]; linarith) (by simp only [Nat.cast_ofNat]; linarith)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (by
        simp only [pow_one, Nat.cast_ofNat]
        have h1 : (3 : ℝ) * 59 / Real.log 2 ≤ (3 : ℝ) * 59 / ((693147180559945 : ℝ) / 10 ^ 15) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt h2lo)
        norm_num at h1 ⊢; linarith)
      (by omega) (by norm_num)
      (by
        simp only [Nat.cast_ofNat, pow_one]
        have h1 : (3 : ℝ) / (3 * (28 * Real.log 5 - 65 * Real.log 2)) ≤
            (3 : ℝ) / (3 * ((9694811758282 : ℝ) / 10 ^ 15)) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        norm_num at h1 ⊢; linarith)
      (by omega) (by norm_num)
      (by
        simp only [Nat.cast_ofNat, pow_one]
        have h1 : (3 : ℝ) / (2 * (137 * Real.log 2 - 59 * Real.log 5)) ≤
            (3 : ℝ) / (2 * ((4326903100447 : ℝ) / 10 ^ 15)) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        norm_num at h1 ⊢; linarith)
  · by_cases h145 : C.K ≤ 145
    · -- Bracket 2: [87..145], (202/87, 137/59), note L uses (pLe=19, qLe=2)
      have hgapL : (5367908657521 : ℝ) / 10 ^ 15 < 87 * Real.log 5 - 202 * Real.log 2 := by linarith
      have hgapR : (4326903100447 : ℝ) / 10 ^ 15 < 137 * Real.log 2 - 59 * Real.log 5 := by linarith
      exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
        (lo := 87) (pL := 202) (qL := 87) (pR := 137) (qR := 59)
        (tL := 1) (tR := 2) (pNon := 9) (qNon := 1) (pLe := 19) (qLe := 2) (pRe := 9) (qRe := 1)
        (by omega) (by omega) (by decide) (by omega) (by omega)
        (by simp only [Nat.cast_ofNat]; linarith) (by simp only [Nat.cast_ofNat]; linarith)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by norm_num)
        (by
          simp only [pow_one, Nat.cast_ofNat]
          have h1 : (3 : ℝ) * 87 / Real.log 2 ≤ (3 : ℝ) * 87 / ((693147180559945 : ℝ) / 10 ^ 15) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt h2lo)
          norm_num at h1 ⊢; linarith)
        (by omega) (by norm_num)
        (by
          simp only [Nat.cast_ofNat, Nat.cast_one, one_mul]
          have h1 : (3 : ℝ) / (87 * Real.log 5 - 202 * Real.log 2) ≤
              (3 : ℝ) / ((5367908657521 : ℝ) / 10 ^ 15) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hgapL)
          have h2 : ((3 : ℝ) / (87 * Real.log 5 - 202 * Real.log 2)) ^ 2 ≤
              ((3 : ℝ) / ((5367908657521 : ℝ) / 10 ^ 15)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          norm_num at h2 ⊢; linarith)
        (by omega) (by norm_num)
        (by
          simp only [Nat.cast_ofNat, pow_one]
          have h1 : (3 : ℝ) / (2 * (137 * Real.log 2 - 59 * Real.log 5)) ≤
              (3 : ℝ) / (2 * ((4326903100447 : ℝ) / 10 ^ 15)) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
          norm_num at h1 ⊢; linarith)
    · -- Bracket 3: [146..8650], (9297/4004, 10790/4647)
      have hgapL : (63720314434 : ℝ) / 10 ^ 15 < 4004 * Real.log 5 - 9297 * Real.log 2 := by linarith
      have hgapR : (99160534556 : ℝ) / 10 ^ 15 < 10790 * Real.log 2 - 4647 * Real.log 5 := by linarith
      exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
        (lo := 146) (pL := 9297) (qL := 4004) (pR := 10790) (qR := 4647)
        (tL := 1) (tR := 1) (pNon := 15) (qNon := 1) (pLe := 16) (qLe := 1) (pRe := 15) (qRe := 1)
        (by omega) (by omega) (by decide) (by omega) (by omega)
        (by simp only [Nat.cast_ofNat]; linarith) (by simp only [Nat.cast_ofNat]; linarith)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by norm_num)
        (by
          simp only [pow_one, Nat.cast_ofNat]
          have h1 : (3 : ℝ) * 4647 / Real.log 2 ≤ (3 : ℝ) * 4647 / ((693147180559945 : ℝ) / 10 ^ 15) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt h2lo)
          norm_num at h1 ⊢; linarith)
        (by omega) (by norm_num)
        (by
          simp only [Nat.cast_ofNat, Nat.cast_one, pow_one, one_mul]
          have h1 : (3 : ℝ) / (4004 * Real.log 5 - 9297 * Real.log 2) ≤
              (3 : ℝ) / ((63720314434 : ℝ) / 10 ^ 15) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hgapL)
          norm_num at h1 ⊢; linarith)
        (by omega) (by norm_num)
        (by
          simp only [Nat.cast_ofNat, Nat.cast_one, pow_one, one_mul]
          have h1 : (3 : ℝ) / (10790 * Real.log 2 - 4647 * Real.log 5) ≤
              (3 : ℝ) / ((99160534556 : ℝ) / 10 ^ 15) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hgapR)
          norm_num at h1 ⊢; linarith)

/-- **Part 2D**: Every `AxbMCycle 7 b 3` (`b = ±1`) satisfies **`C.K ≤ 115`**
(3 side-split Farey brackets covering `[116..998514] > 724317`). -/
theorem seven_x_three_cycle_K_le_115 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 7 b 3) : C.K ≤ 115 := by
  have hK724 := seven_x_three_cycle_K_le_724317 hb C
  obtain ⟨h2lo, h2hi, _, _, h7lo, h7hi⟩ := log257_bounds_15
  push_cast at h2lo h2hi h7lo h7hi
  have hD := (geom_sum_bounds).2.2.2
  by_contra hgt
  by_cases h134 : C.K ≤ 134
  · -- Bracket 1: [116..134], (306/109, 73/26)
    have hgapL : (1168995685532 : ℝ) / 10 ^ 15 < 109 * Real.log 7 - 306 * Real.log 2 := by linarith
    have hgapR : (6080305437769 : ℝ) / 10 ^ 15 < 73 * Real.log 2 - 26 * Real.log 7 := by linarith
    exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
      (lo := 116) (pL := 306) (qL := 109) (pR := 73) (qR := 26)
      (tL := 2) (tR := 5) (pNon := 9) (qNon := 1) (pLe := 11) (qLe := 1) (pRe := 7) (qRe := 1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by simp only [Nat.cast_ofNat]; linarith) (by simp only [Nat.cast_ofNat]; linarith)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
      (by
        simp only [pow_one, Nat.cast_ofNat]
        have h1 : (3 : ℝ) * 109 / Real.log 2 ≤ (3 : ℝ) * 109 / ((693147180559945 : ℝ) / 10 ^ 15) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt h2lo)
        norm_num at h1 ⊢; linarith)
      (by omega) (by norm_num)
      (by
        simp only [Nat.cast_ofNat, pow_one]
        have h1 : (3 : ℝ) / (2 * (109 * Real.log 7 - 306 * Real.log 2)) ≤
            (3 : ℝ) / (2 * ((1168995685532 : ℝ) / 10 ^ 15)) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        norm_num at h1 ⊢; linarith)
      (by omega) (by norm_num)
      (by
        simp only [Nat.cast_ofNat, pow_one]
        have h1 : (3 : ℝ) / (5 * (73 * Real.log 2 - 26 * Real.log 7)) ≤
            (3 : ℝ) / (5 * ((6080305437769 : ℝ) / 10 ^ 15)) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        norm_num at h1 ⊢; linarith)
  · by_cases h352 : C.K ≤ 352
    · -- Bracket 2: [135..352], (306/109, 685/244)
      have hgapL : (1168995685532 : ℝ) / 10 ^ 15 < 109 * Real.log 7 - 306 * Real.log 2 := by linarith
      have hgapR : (3742314065221 : ℝ) / 10 ^ 15 < 685 * Real.log 2 - 244 * Real.log 7 := by linarith
      exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
        (lo := 135) (pL := 306) (qL := 109) (pR := 685) (qR := 244)
        (tL := 2) (tR := 1) (pNon := 11) (qNon := 1) (pLe := 11) (qLe := 1) (pRe := 10) (qRe := 1)
        (by omega) (by omega) (by decide) (by omega) (by omega)
        (by simp only [Nat.cast_ofNat]; linarith) (by simp only [Nat.cast_ofNat]; linarith)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by norm_num)
        (by
          simp only [pow_one, Nat.cast_ofNat]
          have h1 : (3 : ℝ) * 244 / Real.log 2 ≤ (3 : ℝ) * 244 / ((693147180559945 : ℝ) / 10 ^ 15) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt h2lo)
          norm_num at h1 ⊢; linarith)
        (by omega) (by norm_num)
        (by
          simp only [Nat.cast_ofNat, pow_one]
          have h1 : (3 : ℝ) / (2 * (109 * Real.log 7 - 306 * Real.log 2)) ≤
              (3 : ℝ) / (2 * ((1168995685532 : ℝ) / 10 ^ 15)) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
          norm_num at h1 ⊢; linarith)
        (by omega) (by norm_num)
        (by
          simp only [Nat.cast_ofNat, Nat.cast_one, pow_one, one_mul]
          have h1 : (3 : ℝ) / (685 * Real.log 2 - 244 * Real.log 7) ≤
              (3 : ℝ) / ((3742314065221 : ℝ) / 10 ^ 15) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hgapR)
          norm_num at h1 ⊢; linarith)
    · -- Bracket 3: [353..998514], (1273419/453601, 1529767/544914)
      have hgapL : (172703138 : ℝ) / 10 ^ 15 < 453601 * Real.log 7 - 1273419 * Real.log 2 := by linarith
      have hgapR : (1316919991 : ℝ) / 10 ^ 15 < 1529767 * Real.log 2 - 544914 * Real.log 7 := by linarith
      exact side_split_farey_elim (by omega) (by decide) hb (by omega) C (by norm_num) hD
        (lo := 353) (pL := 1273419) (qL := 453601) (pR := 1529767) (qR := 544914)
        (tL := 1) (tR := 1) (pNon := 22) (qNon := 1) (pLe := 25) (qLe := 1) (pRe := 22) (qRe := 1)
        (by omega) (by omega) (by decide) (by omega) (by omega)
        (by simp only [Nat.cast_ofNat]; linarith) (by simp only [Nat.cast_ofNat]; linarith)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by norm_num)
        (by
          simp only [pow_one, Nat.cast_ofNat]
          have h1 : (3 : ℝ) * 544914 / Real.log 2 ≤ (3 : ℝ) * 544914 / ((693147180559945 : ℝ) / 10 ^ 15) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt h2lo)
          norm_num at h1 ⊢; linarith)
        (by omega) (by norm_num)
        (by
          simp only [Nat.cast_ofNat, Nat.cast_one, pow_one, one_mul]
          have h1 : (3 : ℝ) / (453601 * Real.log 7 - 1273419 * Real.log 2) ≤
              (3 : ℝ) / ((172703138 : ℝ) / 10 ^ 15) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hgapL)
          norm_num at h1 ⊢; linarith)
        (by omega) (by norm_num)
        (by
          simp only [Nat.cast_ofNat, Nat.cast_one, pow_one, one_mul]
          have h1 : (3 : ℝ) / (1529767 * Real.log 2 - 544914 * Real.log 7) ≤
              (3 : ℝ) / ((1316919991 : ℝ) / 10 ^ 15) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hgapR)
          norm_num at h1 ⊢; linarith)

/-! ============================================================================
# Part 3: Pure-`ℕ` Monotone Valley-Minimum Certificate & Exhaustive Small-`K`
#         Syracuse Classification
============================================================================ -/

/-- Incremental pure-`ℕ` checker for `b = +1`:
verifies for every `K ∈ [k, k + steps)` with `m ≤ K` that the minimal `p2 = 2^s > a^K`
satisfies `a^K * (d * Tcert + 1)^m ≤ 2^s * (d * Tcert)^m`. -/
def checkTMaxPlusAux (a d m Tcert : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | steps + 1, k, aK, p2 =>
    let p2' :=
      if aK < p2 then p2
      else if aK < 2 * p2 then 2 * p2
      else if aK < 4 * p2 then 4 * p2
      else 8 * p2
    let ok :=
      decide (aK < p2') && decide (p2' ≤ 2 * aK) &&
      (if k < m then true else decide (aK * (d * Tcert + 1) ^ m ≤ p2' * (d * Tcert) ^ m))
    if ok then checkTMaxPlusAux a d m Tcert steps (k + 1) (a * aK) p2'
    else false

/-- Incremental pure-`ℕ` checker for `b = -1`:
verifies for every `K ∈ [k, k + steps)` with `m ≤ K` that the maximal `p2 = 2^s < a^K`
satisfies `2^s * (d * Tcert)^m ≤ a^K * (d * Tcert - 1)^m`. -/
def checkTMaxMinusAux (a d m Tcert : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | steps + 1, k, aK, p2 =>
    let p2' :=
      if aK ≤ 2 * p2 then p2
      else if aK ≤ 4 * p2 then 2 * p2
      else if aK ≤ 8 * p2 then 4 * p2
      else 8 * p2
    let ok :=
      decide (p2' < aK) && decide (aK ≤ 2 * p2') &&
      (if k < m then true else decide (p2' * (d * Tcert) ^ m ≤ aK * (d * Tcert - 1) ^ m))
    if ok then checkTMaxMinusAux a d m Tcert steps (k + 1) (a * aK) p2'
    else false

theorem checkTMaxPlusAux_sound (a d m Tcert : ℕ) :
    ∀ steps k s,
      checkTMaxPlusAux a d m Tcert steps k (a ^ k) (2 ^ s) = true →
      ∀ K, k ≤ K → K < k + steps → m ≤ K →
        ∃ s', a ^ K < 2 ^ s' ∧ 2 ^ s' ≤ 2 * a ^ K ∧
          a ^ K * (d * Tcert + 1) ^ m ≤ 2 ^ s' * (d * Tcert) ^ m := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ h1 h2 _; omega
  | succ steps ih =>
    intro k s htrue K hKlo hKhi hKm
    unfold checkTMaxPlusAux at htrue
    dsimp only at htrue
    set p2' :=
      if a ^ k < 2 ^ s then 2 ^ s
      else if a ^ k < 2 * 2 ^ s then 2 * 2 ^ s
      else if a ^ k < 4 * 2 ^ s then 4 * 2 ^ s
      else 8 * 2 ^ s
    have hp2'_pow : ∃ s', p2' = 2 ^ s' := by
      dsimp only [p2']
      split_ifs
      · exact ⟨s, rfl⟩
      · exact ⟨s + 1, by ring⟩
      · exact ⟨s + 2, by ring⟩
      · exact ⟨s + 3, by ring⟩
    obtain ⟨s', hs'⟩ := hp2'_pow
    rw [hs'] at htrue
    have hsplit : (decide (a ^ k < 2 ^ s') && decide (2 ^ s' ≤ 2 * a ^ k) &&
        (if k < m then true else decide (a ^ k * (d * Tcert + 1) ^ m ≤ 2 ^ s' * (d * Tcert) ^ m))) = true ∧
        checkTMaxPlusAux a d m Tcert steps (k + 1) (a * a ^ k) (2 ^ s') = true := by
      revert htrue
      cases (decide (a ^ k < 2 ^ s') && decide (2 ^ s' ≤ 2 * a ^ k) &&
        (if k < m then true else decide (a ^ k * (d * Tcert + 1) ^ m ≤ 2 ^ s' * (d * Tcert) ^ m)))
      · intro h; simp at h
      · intro h; simp only [↓reduceIte] at h; exact ⟨rfl, h⟩
    have hok := hsplit.1
    have hrec := hsplit.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases eq_or_lt_of_le hKlo with hEq | hlt
    · subst hEq
      have hnot : ¬(k < m) := by omega
      have hle3 : a ^ k * (d * Tcert + 1) ^ m ≤ 2 ^ s' * (d * Tcert) ^ m := by
        have := hok.2
        simp only [hnot, ↓reduceIte, decide_eq_true_eq] at this
        exact this
      exact ⟨s', hok.1.1, hok.1.2, hle3⟩
    · rw [show a * a ^ k = a ^ (k + 1) by rw [pow_succ']] at hrec
      exact ih (k + 1) s' hrec K (by omega) (by omega) hKm

theorem checkTMaxMinusAux_sound (a d m Tcert : ℕ) :
    ∀ steps k s,
      checkTMaxMinusAux a d m Tcert steps k (a ^ k) (2 ^ s) = true →
      ∀ K, k ≤ K → K < k + steps → m ≤ K →
        ∃ s', 2 ^ s' < a ^ K ∧ a ^ K ≤ 2 * 2 ^ s' ∧
          2 ^ s' * (d * Tcert) ^ m ≤ a ^ K * (d * Tcert - 1) ^ m := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ h1 h2 _; omega
  | succ steps ih =>
    intro k s htrue K hKlo hKhi hKm
    unfold checkTMaxMinusAux at htrue
    dsimp only at htrue
    set p2' :=
      if a ^ k ≤ 2 * 2 ^ s then 2 ^ s
      else if a ^ k ≤ 4 * 2 ^ s then 2 * 2 ^ s
      else if a ^ k ≤ 8 * 2 ^ s then 4 * 2 ^ s
      else 8 * 2 ^ s
    have hp2'_pow : ∃ s', p2' = 2 ^ s' := by
      dsimp only [p2']
      split_ifs
      · exact ⟨s, rfl⟩
      · exact ⟨s + 1, by ring⟩
      · exact ⟨s + 2, by ring⟩
      · exact ⟨s + 3, by ring⟩
    obtain ⟨s', hs'⟩ := hp2'_pow
    rw [hs'] at htrue
    have hsplit : (decide (2 ^ s' < a ^ k) && decide (a ^ k ≤ 2 * 2 ^ s') &&
        (if k < m then true else decide (2 ^ s' * (d * Tcert) ^ m ≤ a ^ k * (d * Tcert - 1) ^ m))) = true ∧
        checkTMaxMinusAux a d m Tcert steps (k + 1) (a * a ^ k) (2 ^ s') = true := by
      revert htrue
      cases (decide (2 ^ s' < a ^ k) && decide (a ^ k ≤ 2 * 2 ^ s') &&
        (if k < m then true else decide (2 ^ s' * (d * Tcert) ^ m ≤ a ^ k * (d * Tcert - 1) ^ m)))
      · intro h; simp at h
      · intro h; simp only [↓reduceIte] at h; exact ⟨rfl, h⟩
    have hok := hsplit.1
    have hrec := hsplit.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases eq_or_lt_of_le hKlo with hEq | hlt
    · subst hEq
      have hnot : ¬(k < m) := by omega
      have hle3 : 2 ^ s' * (d * Tcert) ^ m ≤ a ^ k * (d * Tcert - 1) ^ m := by
        have := hok.2
        simp only [hnot, ↓reduceIte, decide_eq_true_eq] at this
        exact this
      exact ⟨s', hok.1.1, hok.1.2, hle3⟩
    · rw [show a * a ^ k = a ^ (k + 1) by rw [pow_succ']] at hrec
      exact ih (k + 1) s' hrec K (by omega) (by omega) hKm

/-- Monotone valley-minimum bound for `b = +1` from `checkTMaxPlusAux`. -/
theorem t_min_lt_of_checkTMaxPlus {a m Ksm Tcert : ℕ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1) (hTcert : 1 ≤ Tcert)
    (C : AxbMCycle a 1 m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hKsm : C.K ≤ Ksm)
    (hcert : checkTMaxPlusAux a (a - 2) m Tcert (Ksm + 1) 0 1 1 = true) :
    C.t i₀ < Tcert := by
  have hcert' : checkTMaxPlusAux a (a - 2) m Tcert (Ksm + 1) 0 (a ^ 0) (2 ^ 0) = true := hcert
  obtain ⟨s', hs_gt, hs_le, hprod_cert⟩ :=
    checkTMaxPlusAux_sound a (a - 2) m Tcert (Ksm + 1) 0 0 hcert' C.K
      (Nat.zero_le _) (by omega) C.m_le_K
  obtain ⟨haK_lt_2S, hprod_C, _, _⟩ := C.plus_product_and_linear_form ha ha_odd i₀ hmin
  -- Since a^K < 2^S and 2^s' ≤ 2 * a^K, we must have s' ≤ S, hence 2^s' ≤ 2^S!
  have hs'_le_S : s' ≤ C.S := by
    by_contra hlt
    have h1 : C.S + 1 ≤ s' := by omega
    have h2 : 2 ^ (C.S + 1) ≤ 2 ^ s' := Nat.pow_le_pow_right (by decide) h1
    rw [pow_succ'] at h2
    omega
  have h2_le : 2 ^ s' ≤ 2 ^ C.S := Nat.pow_le_pow_right (by decide) hs'_le_S
  -- Suppose Tcert ≤ t i0; monotonicity gives a^K * (d*t+1)^m ≤ 2^S * (d*t)^m, contradicting hprod_C!
  by_contra hge
  have ht_ge : Tcert ≤ C.t i₀ := by omega
  set d := a - 2
  have hd_pos : 1 ≤ d := by omega
  have hratio : (d * Tcert) * (d * C.t i₀ + 1) ≤ (d * C.t i₀) * (d * Tcert + 1) := by nlinarith
  have hratio_pow : (d * Tcert) ^ m * (d * C.t i₀ + 1) ^ m ≤
      (d * C.t i₀) ^ m * (d * Tcert + 1) ^ m := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hratio m
  have hchain : (a ^ C.K * (d * C.t i₀ + 1) ^ m) * (d * Tcert) ^ m ≤
      (2 ^ C.S * (d * C.t i₀) ^ m) * (d * Tcert) ^ m := by
    calc (a ^ C.K * (d * C.t i₀ + 1) ^ m) * (d * Tcert) ^ m
        = a ^ C.K * ((d * Tcert) ^ m * (d * C.t i₀ + 1) ^ m) := by ring
      _ ≤ a ^ C.K * ((d * C.t i₀) ^ m * (d * Tcert + 1) ^ m) := Nat.mul_le_mul_left _ hratio_pow
      _ = (a ^ C.K * (d * Tcert + 1) ^ m) * (d * C.t i₀) ^ m := by ring
      _ ≤ (2 ^ s' * (d * Tcert) ^ m) * (d * C.t i₀) ^ m := Nat.mul_le_mul_right _ hprod_cert
      _ ≤ (2 ^ C.S * (d * Tcert) ^ m) * (d * C.t i₀) ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2_le)
      _ = (2 ^ C.S * (d * C.t i₀) ^ m) * (d * Tcert) ^ m := by ring
  have hdT_pos : 0 < (d * Tcert) ^ m := by positivity
  have hle := Nat.le_of_mul_le_mul_right hchain hdT_pos
  omega

/-- Monotone valley-minimum bound for `b = -1` from `checkTMaxMinusAux`. -/
theorem t_min_lt_of_checkTMaxMinus {a m Ksm Tcert : ℕ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1) (hTcert : 1 ≤ Tcert)
    (C : AxbMCycle a (-1) m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hKsm : C.K ≤ Ksm)
    (hcert : checkTMaxMinusAux a (a - 2) m Tcert Ksm 1 a 1 = true) :
    C.t i₀ < Tcert := by
  have hcert' : checkTMaxMinusAux a (a - 2) m Tcert Ksm 1 (a ^ 1) (2 ^ 0) = true := by
    simpa [pow_one, pow_zero] using hcert
  obtain ⟨s', hs_lt, hs_ge, hprod_cert⟩ :=
    checkTMaxMinusAux_sound a (a - 2) m Tcert Ksm 1 0 hcert' C.K
      C.K_pos (by omega) C.m_le_K
  obtain ⟨h2S_lt_aK, hprod_C, _, _⟩ := C.minus_product_and_linear_form ha ha_odd i₀ hmin
  -- Since 2^S < a^K ≤ 2 * 2^s', we must have S ≤ s', hence 2^S ≤ 2^s'!
  have hS_le_s' : C.S ≤ s' := by
    by_contra hgt
    have h1 : s' + 1 ≤ C.S := by omega
    have h2 : 2 ^ (s' + 1) ≤ 2 ^ C.S := Nat.pow_le_pow_right (by decide) h1
    rw [pow_succ'] at h2
    omega
  have h2_le : 2 ^ C.S ≤ 2 ^ s' := Nat.pow_le_pow_right (by decide) hS_le_s'
  by_contra hge
  have ht_ge : Tcert ≤ C.t i₀ := by omega
  set d := a - 2
  have hd_pos : 3 ≤ d := by omega
  have hdT1 : 1 ≤ d * Tcert := by nlinarith
  have hdt1 : 1 ≤ d * C.t i₀ := by nlinarith
  have hratio : (d * C.t i₀) * (d * Tcert - 1) ≤ (d * Tcert) * (d * C.t i₀ - 1) := by
    zify [hdT1, hdt1]; nlinarith
  have hratio_pow : (d * C.t i₀) ^ m * (d * Tcert - 1) ^ m ≤
      (d * Tcert) ^ m * (d * C.t i₀ - 1) ^ m := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hratio m
  have hchain : (2 ^ C.S * (d * C.t i₀) ^ m) * (d * Tcert) ^ m ≤
      (a ^ C.K * (d * C.t i₀ - 1) ^ m) * (d * Tcert) ^ m := by
    calc (2 ^ C.S * (d * C.t i₀) ^ m) * (d * Tcert) ^ m
        ≤ (2 ^ s' * (d * C.t i₀) ^ m) * (d * Tcert) ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2_le)
      _ = (2 ^ s' * (d * Tcert) ^ m) * (d * C.t i₀) ^ m := by ring
      _ ≤ (a ^ C.K * (d * Tcert - 1) ^ m) * (d * C.t i₀) ^ m :=
          Nat.mul_le_mul_right _ hprod_cert
      _ = a ^ C.K * ((d * C.t i₀) ^ m * (d * Tcert - 1) ^ m) := by ring
      _ ≤ a ^ C.K * ((d * Tcert) ^ m * (d * C.t i₀ - 1) ^ m) :=
          Nat.mul_le_mul_left _ hratio_pow
      _ = (a ^ C.K * (d * C.t i₀ - 1) ^ m) * (d * Tcert) ^ m := by ring
  have hdT_pos : 0 < (d * Tcert) ^ m := by positivity
  have hle := Nat.le_of_mul_le_mul_right hchain hdT_pos
  omega

-- Pure-kernel certificates for all 8 `(a, b, m)` monotone valley-minimum bounds!
theorem cert_Tmax_5p1_m2 : checkTMaxPlusAux 5 3 2 48 35 0 1 1 = true := by decide
theorem cert_Tmax_5m1_m2 : checkTMaxMinusAux 5 3 2 69 34 1 5 1 = true := by decide
theorem cert_Tmax_7p1_m2 : checkTMaxPlusAux 7 5 2 66 35 0 1 1 = true := by decide
theorem cert_Tmax_7m1_m2 : checkTMaxMinusAux 7 5 2 21 34 1 7 1 = true := by decide
theorem cert_Tmax_5p1_m3 : checkTMaxPlusAux 5 3 3 231 79 0 1 1 = true := by decide
theorem cert_Tmax_5m1_m3 : checkTMaxMinusAux 5 3 3 104 78 1 5 1 = true := by decide
theorem cert_Tmax_7p1_m3 : checkTMaxPlusAux 7 5 3 99 116 0 1 1 = true := by decide
theorem cert_Tmax_7m1_m3 : checkTMaxMinusAux 7 5 3 514 115 1 7 1 = true := by decide

/-! ### Exact Odd-Iterate Syracuse Sequence & Depth-7 Balanced-Binary Finite Checker -/

/-- Strip one factor of 2 if even. -/
def strip2One (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else n

/-- Strip up to 4 factors of 2 in a flat non-recursive step. -/
def strip2Quad (n : ℕ) : ℕ :=
  strip2One (strip2One (strip2One (strip2One n)))

/-- Structural-recursion halving stripping up to `4 * f` factors of 2 in recursion depth `f`
(stops immediately once `n` is odd). -/
def strip2Fast : ℕ → ℕ → ℕ
  | 0, n => n
  | f + 1, n => if n % 2 = 0 then strip2Fast f (strip2Quad n) else n

theorem strip2One_preserves {y z : ℕ} (hz : z % 2 = 1) (h : ∃ v, y = 2 ^ v * z) :
    ∃ v', strip2One y = 2 ^ v' * z := by
  obtain ⟨v, hy⟩ := h
  unfold strip2One
  by_cases he : y % 2 = 0
  · simp only [he, ↓reduceIte]
    cases v with
    | zero => rw [pow_zero, one_mul] at hy; omega
    | succ v =>
      refine ⟨v, ?_⟩
      rw [hy, pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
  · simp only [he, ↓reduceIte]; exact ⟨v, hy⟩

theorem strip2Quad_preserves {y z : ℕ} (hz : z % 2 = 1) (h : ∃ v, y = 2 ^ v * z) :
    ∃ v', strip2Quad y = 2 ^ v' * z :=
  strip2One_preserves hz (strip2One_preserves hz (strip2One_preserves hz (strip2One_preserves hz h)))

theorem strip2Fast_preserves (z : ℕ) (hz : z % 2 = 1) :
    ∀ fuel y, (∃ v, y = 2 ^ v * z) → ∃ v', strip2Fast fuel y = 2 ^ v' * z := by
  intro fuel
  induction fuel with
  | zero => intro y h; exact h
  | succ f ih =>
    intro y h
    unfold strip2Fast
    by_cases he : y % 2 = 0
    · simp only [he, ↓reduceIte]
      exact ih (strip2Quad y) (strip2Quad_preserves hz h)
    · simp only [he, ↓reduceIte]; exact h

/-- Uniqueness of `strip2Fast`: whenever `y = 2^v * z` with `z` odd and `strip2Fast fuel y` odd,
we have `strip2Fast fuel y = z`! -/
theorem strip2Fast_eq_of_odd {fuel y v z : ℕ}
    (hy : y = 2 ^ v * z) (hz : z % 2 = 1) (hodd : strip2Fast fuel y % 2 = 1) :
    strip2Fast fuel y = z := by
  obtain ⟨v', hv'⟩ := strip2Fast_preserves z hz fuel y ⟨v, hy⟩
  cases v' with
  | zero => simpa using hv'
  | succ v' =>
    exfalso
    rw [hv', pow_succ', mul_assoc] at hodd
    omega

/-- State of the balanced binary-tree Syracuse orbit checker. -/
inductive SyrState where
  | done : SyrState
  | fail : SyrState
  | running (cur : ℕ) : SyrState
  deriving DecidableEq

/-- Single Syracuse step checking drop `< x0` (`.done`) or return `= x0` / fuel fail (`.fail`). -/
def syrStep1 (a : ℕ) (isPlus : Bool) (x0 : ℕ) : SyrState → SyrState
  | .done => .done
  | .fail => .fail
  | .running cur =>
    let y := if isPlus then a * cur + 1 else a * cur - 1
    let nxt := strip2Fast 5 y
    if nxt % 2 = 0 then .fail
    else if nxt < x0 then .done
    else if nxt == x0 then .fail
    else .running nxt

/-- Execute `2 ^ k` Syracuse steps in recursion depth `k` (short-circuiting on `.done`/`.fail`). -/
def syrRunPow (a : ℕ) (isPlus : Bool) (x0 : ℕ) : ℕ → SyrState → SyrState
  | 0, st => syrStep1 a isPlus x0 st
  | k + 1, st =>
    match syrRunPow a isPlus x0 k st with
    | .running cur' => syrRunPow a isPlus x0 k (.running cur')
    | other => other

/-- Boolean predicate: `2 ^ depth` Syracuse steps from `x0` do not fail (i.e., either drop `< x0`
before returning or do not return to `x0` within `2 ^ depth` steps). -/
def syrCheckPow (a : ℕ) (isPlus : Bool) (depth x0 : ℕ) : Bool :=
  syrRunPow a isPlus x0 depth (.running x0) != .fail

theorem syrStep1_sound (a : ℕ) (isPlus : Bool) (x0 : ℕ)
    (seq : ℕ → ℕ)
    (hstep : ∀ r, seq (r + 1) % 2 = 1 ∧
      ∃ v, (if isPlus then a * seq r + 1 else a * seq r - 1) = 2 ^ v * seq (r + 1))
    (hge : ∀ r, x0 ≤ seq r)
    (d : ℕ) (hnotfail : syrStep1 a isPlus x0 (.running (seq d)) ≠ .fail) :
    seq (d + 1) ≠ x0 ∧ syrStep1 a isPlus x0 (.running (seq d)) = .running (seq (d + 1)) := by
  unfold syrStep1 at hnotfail ⊢
  dsimp only at hnotfail ⊢
  set y := if isPlus then a * seq d + 1 else a * seq d - 1
  set nxt := strip2Fast 5 y
  have hnxt_odd : nxt % 2 = 1 := by
    by_contra hne
    have he : nxt % 2 = 0 := by omega
    simp [he] at hnotfail
  have hnot_even : ¬(nxt % 2 = 0) := by omega
  simp only [hnot_even, ↓reduceIte] at hnotfail ⊢
  obtain ⟨hseq_odd, v, hv⟩ := hstep d
  have hnxt_eq : nxt = seq (d + 1) := strip2Fast_eq_of_odd hv hseq_odd hnxt_odd
  have hnot_lt : ¬(nxt < x0) := by rw [hnxt_eq]; have := hge (d + 1); omega
  simp only [hnot_lt, ↓reduceIte] at hnotfail ⊢
  have hneq_x0 : nxt ≠ x0 := by
    intro heq
    simp [heq] at hnotfail
  have hbeq_false : (nxt == x0) = false := beq_false_of_ne hneq_x0
  simp only [hbeq_false, Bool.false_eq_true, ↓reduceIte]
  rw [hnxt_eq] at hneq_x0 ⊢
  exact ⟨hneq_x0, rfl⟩

/-- Abstract soundness of `syrRunPow` (`2 ^ depth` steps in depth `depth`) for ANY Syracuse
odd-iterate sequence `seq : ℕ → ℕ` staying `≥ x0`. -/
theorem syrRunPow_sound (a : ℕ) (isPlus : Bool) (x0 : ℕ)
    (seq : ℕ → ℕ)
    (hstep : ∀ r, seq (r + 1) % 2 = 1 ∧
      ∃ v, (if isPlus then a * seq r + 1 else a * seq r - 1) = 2 ^ v * seq (r + 1))
    (hge : ∀ r, x0 ≤ seq r) :
    ∀ depth d, syrRunPow a isPlus x0 depth (.running (seq d)) ≠ .fail →
      (∀ r, 1 ≤ r → r ≤ 2 ^ depth → seq (d + r) ≠ x0) ∧
      syrRunPow a isPlus x0 depth (.running (seq d)) = .running (seq (d + 2 ^ depth)) := by
  intro depth
  induction depth with
  | zero =>
    intro d hnf
    have h1 := syrStep1_sound a isPlus x0 seq hstep hge d hnf
    refine ⟨?_, h1.2⟩
    intro r hr1 hr2
    have hr : r = 1 := by omega
    subst hr
    exact h1.1
  | succ k ih =>
    intro d hnf
    unfold syrRunPow at hnf ⊢
    have hnf1 : syrRunPow a isPlus x0 k (.running (seq d)) ≠ .fail := by
      intro hfail
      rw [hfail] at hnf
      exact hnf rfl
    obtain ⟨hrange1, heq1⟩ := ih d hnf1
    rw [heq1] at hnf ⊢
    dsimp only at hnf ⊢
    obtain ⟨hrange2, heq2⟩ := ih (d + 2 ^ k) hnf
    refine ⟨?_, ?_⟩
    · intro r hr1 hr2
      by_cases hle : r ≤ 2 ^ k
      · exact hrange1 r hr1 hle
      · have hr' := hrange2 (r - 2 ^ k) (by omega) (by rw [pow_succ'] at hr2; omega)
        have hidx : d + 2 ^ k + (r - 2 ^ k) = d + r := by omega
        rwa [hidx] at hr'
    · rw [heq2]
      have hidx : d + 2 ^ k + 2 ^ k = d + 2 ^ (k + 1) := by rw [pow_succ']; omega
      rw [hidx]

/-- Balanced-binary checker over odd integers `2 * j + 1` for `j ∈ [lo, hi]`
skipping an explicit finite exclusion predicate `isExcl`, running `2 ^ depth` steps per start. -/
def checkOddRange (a : ℕ) (isPlus : Bool) (depth : ℕ) (isExcl : ℕ → Bool)
    (lo hi : ℕ) : ℕ → Bool
  | 0 =>
    if lo > hi then true
    else if lo == hi then
      let x := 2 * lo + 1
      if isExcl x then true else syrCheckPow a isPlus depth x
    else false
  | f + 1 =>
    if lo > hi then true
    else if lo == hi then
      let x := 2 * lo + 1
      if isExcl x then true else syrCheckPow a isPlus depth x
    else
      let mid := (lo + hi) / 2
      checkOddRange a isPlus depth isExcl lo mid f &&
      checkOddRange a isPlus depth isExcl (mid + 1) hi f

theorem checkOddRange_sound (a : ℕ) (isPlus : Bool) (depth : ℕ) (isExcl : ℕ → Bool) :
    ∀ fuel lo hi,
      checkOddRange a isPlus depth isExcl lo hi fuel = true →
      ∀ j, lo ≤ j → j ≤ hi → isExcl (2 * j + 1) = false →
        syrRunPow a isPlus (2 * j + 1) depth (.running (2 * j + 1)) ≠ .fail := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi htrue j hlo hhi hexcl
    unfold checkOddRange at htrue
    have hnotgt : ¬(lo > hi) := by omega
    simp only [hnotgt, ↓reduceIte] at htrue
    by_cases heq : lo = hi
    · subst heq
      have hj : j = lo := by omega
      subst hj
      simp only [beq_self_eq_true, ↓reduceIte, hexcl, Bool.false_eq_true] at htrue
      unfold syrCheckPow at htrue
      simpa using htrue
    · have hb : (lo == hi) = false := beq_false_of_ne heq
      simp [hb] at htrue
  | succ f ih =>
    intro lo hi htrue j hlo hhi hexcl
    unfold checkOddRange at htrue
    have hnotgt : ¬(lo > hi) := by omega
    simp only [hnotgt, ↓reduceIte] at htrue
    by_cases heq : lo = hi
    · subst heq
      have hj : j = lo := by omega
      subst hj
      simp only [beq_self_eq_true, ↓reduceIte, hexcl, Bool.false_eq_true] at htrue
      unfold syrCheckPow at htrue
      simpa using htrue
    · have hb : (lo == hi) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at htrue
      set mid := (lo + hi) / 2
      by_cases hjm : j ≤ mid
      · exact ih lo mid htrue.1 j hlo hjm hexcl
      · exact ih (mid + 1) hi htrue.2 j (by omega) hhi hexcl

/-- Single odd-iterate step along `C : AxbMCycle a b m` tracking `(block, offset)`. -/
def cycleOddStep {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (st : Fin m × ℕ) : Fin m × ℕ :=
  if st.2 + 1 < C.k st.1 then (st.1, st.2 + 1)
  else (nextIdx C.hm st.1, 0)

/-- The `r`-th odd-step state `(block, offset)` of `C` starting at valley `i₀`. -/
def cycleOddState {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i₀ : Fin m) (r : ℕ) : Fin m × ℕ :=
  (cycleOddStep C)^[r] (i₀, 0)

/-- The `r`-th odd iterate of `C` starting at valley `i₀`. -/
def cycleOddSeq {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i₀ : Fin m) (r : ℕ) : ℕ :=
  compIterPM a b (cycleOddState C i₀ r).2 (C.t (cycleOddState C i₀ r).1)

theorem cycleOddState_lt {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i₀ : Fin m) :
    ∀ r, (cycleOddState C i₀ r).2 < C.k (cycleOddState C i₀ r).1 := by
  intro r
  induction r with
  | zero =>
    change 0 < C.k i₀
    have := C.hk_pos i₀; omega
  | succ r _ =>
    have hst : cycleOddState C i₀ (r + 1) = cycleOddStep C (cycleOddState C i₀ r) :=
      Function.iterate_succ_apply' (cycleOddStep C) r (i₀, 0)
    rw [hst]
    unfold cycleOddStep
    split_ifs with h
    · exact h
    · dsimp only; have := C.hk_pos (nextIdx C.hm (cycleOddState C i₀ r).1); omega

theorem cycleOddStep_advance_within {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i : Fin m) :
    ∀ d < C.k i, (cycleOddStep C)^[d] (i, 0) = (i, d) := by
  intro d hd
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    unfold cycleOddStep
    simp [hd]

theorem cycleOddStep_block {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i : Fin m) :
    (cycleOddStep C)^[C.k i] (i, 0) = (nextIdx C.hm i, 0) := by
  have hk := C.hk_pos i
  have h1 : C.k i = (C.k i - 1) + 1 := by omega
  rw [h1, Function.iterate_succ_apply', cycleOddStep_advance_within C i (C.k i - 1) (by omega)]
  unfold cycleOddStep
  have hnot : ¬((C.k i - 1) + 1 < C.k i) := by omega
  simp [hnot]

theorem cycleOddStep_blocks {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i₀ : Fin m) :
    ∀ n : ℕ,
      (cycleOddStep C)^[∑ j ∈ Finset.range n, C.k (shiftIdx C.hm i₀ j)] (i₀, 0) =
        (shiftIdx C.hm i₀ n, 0) := by
  intro n
  induction n with
  | zero => simp [shiftIdx_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_comm, Function.iterate_add_apply, ih,
        cycleOddStep_block, ← shiftIdx_succ]

theorem cycleOddSeq_K {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i₀ : Fin m) :
    cycleOddSeq C i₀ C.K = C.t i₀ := by
  have hK_eq : C.K = ∑ j ∈ Finset.range m, C.k (shiftIdx C.hm i₀ j) := by
    unfold AxbMCycle.K
    have hbij := shiftIdx_bijective C.hm i₀
    have h1 : ∑ i : Fin m, C.k i = ∑ r : Fin m, C.k (shiftIdx C.hm i₀ r.1) :=
      (Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => C.k (shiftIdx C.hm i₀ j))]
  unfold cycleOddSeq cycleOddState
  rw [hK_eq, cycleOddStep_blocks C i₀ m, shiftIdx_m]
  rfl

theorem cycleOddSeq_ge_min {a m : ℕ} {b : ℤ} (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (hb : b = 1 ∨ b = -1) (C : AxbMCycle a b m) (i₀ : Fin m)
    (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    ∀ r, C.t i₀ ≤ cycleOddSeq C i₀ r := by
  intro r
  unfold cycleOddSeq
  set i := (cycleOddState C i₀ r).1
  set j := (cycleOddState C i₀ r).2
  have hj : j < C.k i := cycleOddState_lt C i₀ r
  have hmono : ∀ d ≤ C.k i, C.t i ≤ compIterPM a b d (C.t i) := by
    intro d hd
    induction d with
    | zero => exact le_refl _
    | succ d ih =>
      have hodd := C.hodd i d (by omega)
      have hstep := compStepPM_odd_int ha_odd hodd hb
      have hge1 : 1 ≤ compIterPM a b d (C.t i) := le_trans (C.ht_pos i) (ih (by omega))
      rw [compIterPM_succ]
      have ha5 : (5 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
      have hx1 : (1 : ℤ) ≤ (compIterPM a b d (C.t i) : ℤ) := by exact_mod_cast hge1
      have hincZ : (compIterPM a b d (C.t i) : ℤ) ≤
          (compStepPM a b (compIterPM a b d (C.t i)) : ℤ) := by
        rcases hb with rfl | rfl <;> nlinarith
      have hinc : compIterPM a b d (C.t i) ≤ compStepPM a b (compIterPM a b d (C.t i)) := by
        exact_mod_cast hincZ
      exact le_trans (ih (by omega)) hinc
  exact le_trans (hmin i) (hmono j (le_of_lt hj))

theorem cycleOddSeq_step {a m : ℕ} {b : ℤ} (ha_odd : a % 2 = 1)
    (hb : b = 1 ∨ b = -1) (C : AxbMCycle a b m) (i₀ : Fin m) :
    ∀ r, cycleOddSeq C i₀ (r + 1) % 2 = 1 ∧
      ∃ v, (if b == 1 then a * cycleOddSeq C i₀ r + 1 else a * cycleOddSeq C i₀ r - 1) =
        2 ^ v * cycleOddSeq C i₀ (r + 1) := by
  intro r
  have hr_lt := cycleOddState_lt C i₀ r
  set i := (cycleOddState C i₀ r).1
  set j := (cycleOddState C i₀ r).2
  have hodd_r : compIterPM a b j (C.t i) % 2 = 1 := C.hodd i j hr_lt
  have hstep_int := compStepPM_odd_int ha_odd hodd_r hb
  have hx_pos : 1 ≤ compIterPM a b j (C.t i) := by omega
  have hax_eq : (if b == 1 then a * compIterPM a b j (C.t i) + 1
      else a * compIterPM a b j (C.t i) - 1) =
      2 * compStepPM a b (compIterPM a b j (C.t i)) := by
    rcases hb with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte]; omega
    · simp only [show ((-1 : ℤ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]; omega
  have hst_succ : cycleOddState C i₀ (r + 1) = cycleOddStep C (i, j) := by
    change (cycleOddStep C)^[r + 1] (i₀, 0) = cycleOddStep C (cycleOddState C i₀ r)
    rw [Function.iterate_succ_apply']; rfl
  unfold cycleOddSeq
  rw [hst_succ]
  unfold cycleOddStep
  by_cases hinc : j + 1 < C.k i
  · simp only [hinc, ↓reduceIte]
    refine ⟨C.hodd i (j + 1) hinc, 1, ?_⟩
    rw [pow_one, compIterPM_succ]
    exact hax_eq
  · simp only [hinc, ↓reduceIte, compIterPM_zero]
    have hjk : j + 1 = C.k i := by omega
    refine ⟨C.ht_odd (nextIdx C.hm i), C.l i + 1, ?_⟩
    have hpeak : compStepPM a b (compIterPM a b j (C.t i)) =
        2 ^ C.l i * C.t (nextIdx C.hm i) := by
      rw [← compIterPM_succ, hjk]
      exact C.peak_eq_pow_mul_next i
    rw [hax_eq, hpeak, pow_succ', mul_assoc]

/-- Master bridge from `checkOddRange` (depth `depth`, i.e., `2 ^ depth` steps) to the
minimum valley `C.t i₀` of ANY `AxbMCycle a b m`! -/
theorem min_valley_excluded_of_checkOddRange {a m depth Tmax fuel : ℕ} {b : ℤ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (isExcl : ℕ → Bool)
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hKsm : C.K ≤ 2 ^ depth) (hTmax : C.t i₀ ≤ 2 * Tmax + 1)
    (hcert : checkOddRange a (b == 1) depth isExcl 0 Tmax fuel = true) :
    isExcl (C.t i₀) = true := by
  by_contra hfalse
  have hexcl : isExcl (C.t i₀) = false := by cases h : isExcl (C.t i₀) <;> simp_all
  have hodd := C.ht_odd i₀
  set j := C.t i₀ / 2
  have hj_eq : 2 * j + 1 = C.t i₀ := by omega
  have hj_le : j ≤ Tmax := by omega
  rw [← hj_eq] at hexcl
  have hsyr := checkOddRange_sound a (b == 1) depth isExcl fuel 0 Tmax hcert j (Nat.zero_le _) hj_le hexcl
  rw [hj_eq] at hsyr
  have hseq0 : cycleOddSeq C i₀ 0 = C.t i₀ := rfl
  rw [← hseq0] at hsyr
  have hne := (syrRunPow_sound a (b == 1) (C.t i₀) (cycleOddSeq C i₀)
    (cycleOddSeq_step ha_odd hb C i₀)
    (cycleOddSeq_ge_min ha ha_odd hb C i₀ hmin)
    depth 0 hsyr).1 C.K C.K_pos hKsm
  rw [Nat.zero_add, cycleOddSeq_K C i₀] at hne
  exact hne rfl

-- Pure-kernel depth-7 (2^7 = 128 steps!) balanced-binary Syracuse orbit certificates for all 4 maps!
/-- Exclusion predicate for `5x + 1`: `{1, 13, 17}`. -/
def isExcl5p1 (x : ℕ) : Bool := (x == 1) || (x == 13) || (x == 17)
/-- Exclusion predicate for `5x - 1` and `7x + 1`: `{1}`. -/
def isExcl1 (x : ℕ) : Bool := x == 1
/-- Empty exclusion predicate for `7x - 1`. -/
def isExclNone (_ : ℕ) : Bool := false

theorem cert_syr_5p1 : checkOddRange 5 true 7 isExcl5p1 0 114 7 = true := by decide
theorem cert_syr_5m1 : checkOddRange 5 false 7 isExcl1 0 51 6 = true := by decide
theorem cert_syr_7p1 : checkOddRange 7 true 7 isExcl1 0 48 6 = true := by decide
theorem cert_syr_7m1_0 : checkOddRange 7 false 7 isExclNone 0 63 6 = true := by decide
theorem cert_syr_7m1_1 : checkOddRange 7 false 7 isExclNone 64 127 6 = true := by decide
theorem cert_syr_7m1_2 : checkOddRange 7 false 7 isExclNone 128 191 6 = true := by decide
theorem cert_syr_7m1_3 : checkOddRange 7 false 7 isExclNone 192 256 7 = true := by decide

theorem cert_syr_7m1_full :
    ∀ j ≤ 256, syrRunPow 7 false (2 * j + 1) 7 (.running (2 * j + 1)) ≠ .fail := by
  intro j hj
  by_cases h1 : j ≤ 63
  · exact checkOddRange_sound 7 false 7 isExclNone 6 0 63 cert_syr_7m1_0 j (by omega) h1 rfl
  · by_cases h2 : j ≤ 127
    · exact checkOddRange_sound 7 false 7 isExclNone 6 64 127 cert_syr_7m1_1 j (by omega) h2 rfl
    · by_cases h3 : j ≤ 191
      · exact checkOddRange_sound 7 false 7 isExclNone 6 128 191 cert_syr_7m1_2 j (by omega) h3 rfl
      · exact checkOddRange_sound 7 false 7 isExclNone 7 192 256 cert_syr_7m1_3 j (by omega) hj rfl

/-! ### Determinism Lemma for `AxbMCycle` (Valley-to-Valley Uniqueness) -/

/-- **Determinism of One Block of `AxbMCycle`**:
If valley `C.t i = x`, and starting from `x` we know the exact ascending length `k₀ ≥ 1`
and descending length `l₀ ≥ 1` (i.e., `compIterPM a b j x` is odd for `j < k₀`, even for
`k₀ ≤ j < k₀ + l₀`, and odd at `k₀ + l₀`), then `C.k i = k₀`, `C.l i = l₀`, and
`C.t (nextIdx C.hm i) = compIterPM a b (k₀ + l₀) x`! -/
theorem axbMCycle_step_det {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i : Fin m)
    {x k₀ l₀ : ℕ} (hx : C.t i = x) (hl₀ : 1 ≤ l₀)
    (hodd₀ : ∀ j < k₀, compIterPM a b j x % 2 = 1)
    (heven₀ : ∀ j, k₀ ≤ j → j < k₀ + l₀ → compIterPM a b j x % 2 = 0)
    (hnext_odd : compIterPM a b (k₀ + l₀) x % 2 = 1) :
    C.k i = k₀ ∧ C.l i = l₀ ∧ C.t (nextIdx C.hm i) = compIterPM a b (k₀ + l₀) x := by
  have hk_eq : C.k i = k₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he := C.heven i (C.k i) (le_refl _) (by have := C.hl_pos i; omega)
      rw [hx] at he; have ho := hodd₀ (C.k i) hlt; omega
    · have ho := C.hodd i k₀ hgt
      rw [hx] at ho; have he := heven₀ k₀ (le_refl _) (by omega); omega
  have hl_eq : C.l i = l₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcl := C.hclose i
      rw [hx, hk_eq] at hcl
      have ho : compIterPM a b (k₀ + C.l i) x % 2 = 1 := by
        rw [hcl]; exact C.ht_odd (nextIdx C.hm i)
      have he := heven₀ (k₀ + C.l i) (by omega) (by omega)
      omega
    · have he := C.heven i (k₀ + l₀) (by omega) (by omega)
      rw [hx] at he; omega
  have ht_eq : C.t (nextIdx C.hm i) = compIterPM a b (k₀ + l₀) x := by
    have hcl := C.hclose i
    rw [hx, hk_eq, hl_eq] at hcl
    exact hcl.symm
  exact ⟨hk_eq, hl_eq, ht_eq⟩

-- Deterministic block transitions for each of the surviving valleys!
theorem step_5p1_1 {m : ℕ} (C : AxbMCycle 5 1 m) (i : Fin m) (hx : C.t i = 1) :
    C.k i = 2 ∧ C.l i = 3 ∧ C.t (nextIdx C.hm i) = 1 := by
  have h := axbMCycle_step_det C i hx (k₀ := 2) (l₀ := 3) (by omega)
    (by intro j hj; interval_cases j <;> decide)
    (by intro j h1 h2; interval_cases j <;> decide)
    (by decide)
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem step_5p1_13 {m : ℕ} (C : AxbMCycle 5 1 m) (i : Fin m) (hx : C.t i = 13) :
    C.k i = 3 ∧ C.l i = 4 ∧ C.t (nextIdx C.hm i) = 13 := by
  have h := axbMCycle_step_det C i hx (k₀ := 3) (l₀ := 4) (by omega)
    (by intro j hj; interval_cases j <;> decide)
    (by intro j h1 h2; interval_cases j <;> decide)
    (by decide)
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem step_5p1_17 {m : ℕ} (C : AxbMCycle 5 1 m) (i : Fin m) (hx : C.t i = 17) :
    C.k i = 2 ∧ C.l i = 2 ∧ C.t (nextIdx C.hm i) = 27 := by
  have h := axbMCycle_step_det C i hx (k₀ := 2) (l₀ := 2) (by omega)
    (by intro j hj; interval_cases j <;> decide)
    (by intro j h1 h2; interval_cases j <;> decide)
    (by decide)
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem step_5p1_27 {m : ℕ} (C : AxbMCycle 5 1 m) (i : Fin m) (hx : C.t i = 27) :
    C.k i = 1 ∧ C.l i = 2 ∧ C.t (nextIdx C.hm i) = 17 := by
  have h := axbMCycle_step_det C i hx (k₀ := 1) (l₀ := 2) (by omega)
    (by intro j hj; interval_cases j; decide)
    (by intro j h1 h2; interval_cases j <;> decide)
    (by decide)
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem step_5m1_1 {m : ℕ} (C : AxbMCycle 5 (-1) m) (i : Fin m) (hx : C.t i = 1) :
    C.k i = 1 ∧ C.l i = 1 ∧ C.t (nextIdx C.hm i) = 1 := by
  have h := axbMCycle_step_det C i hx (k₀ := 1) (l₀ := 1) (by omega)
    (by intro j hj; interval_cases j; decide)
    (by intro j h1 h2; interval_cases j; decide)
    (by decide)
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem step_7p1_1 {m : ℕ} (C : AxbMCycle 7 1 m) (i : Fin m) (hx : C.t i = 1) :
    C.k i = 1 ∧ C.l i = 2 ∧ C.t (nextIdx C.hm i) = 1 := by
  have h := axbMCycle_step_det C i hx (k₀ := 1) (l₀ := 2) (by omega)
    (by intro j hj; interval_cases j; decide)
    (by intro j h1 h2; interval_cases j <;> decide)
    (by decide)
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- Helper: if a fixed point `x` repeats at `nextIdx`, then ALL valleys equal `x`! -/
theorem all_valleys_eq_of_fixed {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m)
    {x : ℕ} (i₀ : Fin m) (h0 : C.t i₀ = x)
    (hstep : ∀ i, C.t i = x → C.t (nextIdx C.hm i) = x) :
    ∀ i : Fin m, C.t i = x := by
  have hshift : ∀ r, C.t (shiftIdx C.hm i₀ r) = x := by
    intro r
    induction r with
    | zero => rw [shiftIdx_zero]; exact h0
    | succ r ih => rw [shiftIdx_succ]; exact hstep _ ih
  intro i
  obtain ⟨r, hr⟩ := (shiftIdx_bijective C.hm i₀).2 i
  rw [← hr]
  exact hshift r.1

/-- A constant valley map on `Fin m` (`m ≥ 2`) is NOT primitive. -/
theorem not_primitive_of_all_eq {a m : ℕ} {b : ℤ} (hm2 : 2 ≤ m)
    (C : AxbMCycle a b m) {x : ℕ} (hall : ∀ i, C.t i = x) :
    ¬ C.IsPrimitive := by
  intro hinj
  have h01 : C.t ⟨0, by omega⟩ = C.t ⟨1, by omega⟩ := by rw [hall, hall]
  have heq := hinj h01
  have hval : (0 : ℕ) = 1 := congrArg Fin.val heq
  omega

/-! ============================================================================
# Part 4: Complete Unconditional `1, 2, 3`-Cycle Classification Theorems
#         for ALL FOUR Maps `5x + 1`, `5x - 1`, `7x + 1`, `7x - 1`
============================================================================ -/

/-! ### 4A. `5x + 1` Complete `2`-Cycle and `3`-Cycle Classification -/

/-- **Theorem 4A.1 (`five_x_plus_one_two_cycles_complete`)**:
Complete unconditional classification of EVERY `AxbMCycle 5 1 2` in `ℕ⁺` (including non-primitive
windings): either `∀ i, C.t i = 1` (`2×{1}`), or `∀ i, C.t i = 13` (`2×{13}`), or
`{C.t 0, C.t 1} = {17, 27}` (the UNIQUE primitive `2`-cycle `{17, 43, 27}` with `K = 3, S = 7`). -/
theorem five_x_plus_one_two_cycles_complete (C : AxbMCycle 5 1 2) :
    (∀ i, C.t i = 1) ∨
    (∀ i, C.t i = 13) ∨
    (((C.t 0 = 17 ∧ C.t 1 = 27) ∨ (C.t 0 = 27 ∧ C.t 1 = 17)) ∧ C.K = 3 ∧ C.S = 7) := by
  have hK34 := five_x_two_cycle_K_le_34 (Or.inl rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have ht48 := t_min_lt_of_checkTMaxPlus (by omega) (by decide) (by omega) C i₀ hmin hK34 cert_Tmax_5p1_m2
  have hexcl := min_valley_excluded_of_checkOddRange (by omega) (by decide) (Or.inl rfl)
    isExcl5p1 C i₀ hmin (by omega : C.K ≤ 2 ^ 7) (by omega : C.t i₀ ≤ 2 * 114 + 1) cert_syr_5p1
  have hcases : C.t i₀ = 1 ∨ C.t i₀ = 13 ∨ C.t i₀ = 17 := by
    unfold isExcl5p1 at hexcl
    simp only [Bool.or_eq_true, beq_iff_eq] at hexcl
    rcases hexcl with (h1 | h13) | h17
    · exact Or.inl h1
    · exact Or.inr (Or.inl h13)
    · exact Or.inr (Or.inr h17)
  rcases hcases with h1 | h13 | h17
  · exact Or.inl (all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_5p1_1 C i hi).2.2))
  · exact Or.inr (Or.inl (all_valleys_eq_of_fixed C i₀ h13 (fun i hi => (step_5p1_13 C i hi).2.2)))
  · right; right
    fin_cases i₀
    · obtain ⟨hk0, hl0, ht1⟩ := step_5p1_17 C 0 h17
      have hnxt0 : nextIdx C.hm 0 = (1 : Fin 2) := by ext; rfl
      rw [hnxt0] at ht1
      obtain ⟨hk1, hl1, _⟩ := step_5p1_27 C 1 ht1
      refine ⟨Or.inl ⟨h17, ht1⟩, ?_, ?_⟩
      · unfold AxbMCycle.K; simp [Fin.sum_univ_two, hk0, hk1]
      · unfold AxbMCycle.S AxbMCycle.K AxbMCycle.L; simp [Fin.sum_univ_two, hk0, hk1, hl0, hl1]
    · obtain ⟨hk1, hl1, ht0⟩ := step_5p1_17 C 1 h17
      have hnxt1 : nextIdx C.hm 1 = (0 : Fin 2) := by ext; rfl
      rw [hnxt1] at ht0
      obtain ⟨hk0, hl0, _⟩ := step_5p1_27 C 0 ht0
      refine ⟨Or.inr ⟨ht0, h17⟩, ?_, ?_⟩
      · unfold AxbMCycle.K; simp [Fin.sum_univ_two, hk0, hk1]
      · unfold AxbMCycle.S AxbMCycle.K AxbMCycle.L; simp [Fin.sum_univ_two, hk0, hk1, hl0, hl1]

/-- **Theorem 4A.2 (`five_x_plus_one_primitive_two_cycles`)**:
`{17, 43, 27}` (`K = 3, S = 7`, valleys `{17, 27}`) is the **UNIQUE** primitive positive
`2`-cycle of `5x + 1` in all of `ℕ⁺`! -/
theorem five_x_plus_one_primitive_two_cycles (C : AxbMCycle 5 1 2) (hprim : C.IsPrimitive) :
    ((C.t 0 = 17 ∧ C.t 1 = 27) ∨ (C.t 0 = 27 ∧ C.t 1 = 17)) ∧ C.K = 3 ∧ C.S = 7 := by
  rcases five_x_plus_one_two_cycles_complete C with h1 | h13 | h17
  · exact absurd hprim (not_primitive_of_all_eq (by omega) C h1)
  · exact absurd hprim (not_primitive_of_all_eq (by omega) C h13)
  · exact h17

/-- **Theorem 4A.3 (`five_x_plus_one_three_cycles_complete`)**:
Every `AxbMCycle 5 1 3` in `ℕ⁺` is a `3`-fold winding of `{1}` or `{13}`! -/
theorem five_x_plus_one_three_cycles_complete (C : AxbMCycle 5 1 3) :
    (∀ i, C.t i = 1) ∨ (∀ i, C.t i = 13) := by
  have hK78 := five_x_three_cycle_K_le_78 (Or.inl rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have ht231 := t_min_lt_of_checkTMaxPlus (by omega) (by decide) (by omega) C i₀ hmin hK78 cert_Tmax_5p1_m3
  have hodd0 := C.ht_odd i₀
  have hexcl := min_valley_excluded_of_checkOddRange (by omega) (by decide) (Or.inl rfl)
    isExcl5p1 C i₀ hmin (by omega : C.K ≤ 2 ^ 7) (by omega : C.t i₀ ≤ 2 * 114 + 1) cert_syr_5p1
  have hcases : C.t i₀ = 1 ∨ C.t i₀ = 13 ∨ C.t i₀ = 17 := by
    unfold isExcl5p1 at hexcl
    simp only [Bool.or_eq_true, beq_iff_eq] at hexcl
    rcases hexcl with (h1 | h13) | h17
    · exact Or.inl h1
    · exact Or.inr (Or.inl h13)
    · exact Or.inr (Or.inr h17)
  rcases hcases with h1 | h13 | h17
  · exact Or.inl (all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_5p1_1 C i hi).2.2))
  · exact Or.inr (all_valleys_eq_of_fixed C i₀ h13 (fun i hi => (step_5p1_13 C i hi).2.2))
  · -- Impossible: 17 → 27 → 17 → 27 contradicts shiftIdx i₀ 3 = i₀!
    exfalso
    have ht1 : C.t (shiftIdx C.hm i₀ 1) = 27 := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, shiftIdx_succ, shiftIdx_zero]
      exact (step_5p1_17 C i₀ h17).2.2
    have ht2 : C.t (shiftIdx C.hm i₀ 2) = 17 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, shiftIdx_succ]
      exact (step_5p1_27 C (shiftIdx C.hm i₀ 1) ht1).2.2
    have ht3 : C.t (shiftIdx C.hm i₀ 3) = 27 := by
      have h3 : shiftIdx C.hm i₀ 3 = nextIdx C.hm (shiftIdx C.hm i₀ 2) := shiftIdx_succ C.hm i₀ 2
      rw [h3]
      exact (step_5p1_17 C (shiftIdx C.hm i₀ 2) ht2).2.2
    have hm3 : shiftIdx C.hm i₀ 3 = i₀ := shiftIdx_m C.hm i₀
    rw [hm3] at ht3
    omega

/-- **Theorem 4A.4 (`five_x_plus_one_no_primitive_three_cycle`)**:
There are **ZERO (`∅`)** primitive positive `3`-cycles of `5x + 1` in all of `ℕ⁺`! -/
theorem five_x_plus_one_no_primitive_three_cycle (C : AxbMCycle 5 1 3) :
    ¬ C.IsPrimitive := by
  rcases five_x_plus_one_three_cycles_complete C with h1 | h13
  · exact not_primitive_of_all_eq (by omega) C h1
  · exact not_primitive_of_all_eq (by omega) C h13

/-! ### 4B. `5x - 1` Complete `2`-Cycle and `3`-Cycle Classification -/

/-- **Theorem 4B.1 (`five_x_minus_one_two_cycles_complete`)**:
Every `AxbMCycle 5 (-1) 2` in `ℕ⁺` is the `2`-fold winding of `{1}` (`∀ i, C.t i = 1`). -/
theorem five_x_minus_one_two_cycles_complete (C : AxbMCycle 5 (-1) 2) :
    ∀ i, C.t i = 1 := by
  have hK34 := five_x_two_cycle_K_le_34 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have ht69 := t_min_lt_of_checkTMaxMinus (by omega) (by decide) (by omega) C i₀ hmin hK34 cert_Tmax_5m1_m2
  have hexcl := min_valley_excluded_of_checkOddRange (by omega) (by decide) (Or.inr rfl)
    isExcl1 C i₀ hmin (by omega : C.K ≤ 2 ^ 7) (by omega : C.t i₀ ≤ 2 * 51 + 1) cert_syr_5m1
  have h1 : C.t i₀ = 1 := by unfold isExcl1 at hexcl; simpa using hexcl
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_5m1_1 C i hi).2.2)

/-- **Theorem 4B.2 (`five_x_minus_one_no_primitive_two_cycle`)**:
There are **ZERO (`∅`)** primitive positive `2`-cycles of `5x - 1` in all of `ℕ⁺`! -/
theorem five_x_minus_one_no_primitive_two_cycle (C : AxbMCycle 5 (-1) 2) :
    ¬ C.IsPrimitive :=
  not_primitive_of_all_eq (by omega) C (five_x_minus_one_two_cycles_complete C)

/-- **Theorem 4B.3 (`five_x_minus_one_three_cycles_complete`)**:
Every `AxbMCycle 5 (-1) 3` in `ℕ⁺` is the `3`-fold winding of `{1}` (`∀ i, C.t i = 1`). -/
theorem five_x_minus_one_three_cycles_complete (C : AxbMCycle 5 (-1) 3) :
    ∀ i, C.t i = 1 := by
  have hK78 := five_x_three_cycle_K_le_78 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have ht104 := t_min_lt_of_checkTMaxMinus (by omega) (by decide) (by omega) C i₀ hmin hK78 cert_Tmax_5m1_m3
  have hexcl := min_valley_excluded_of_checkOddRange (by omega) (by decide) (Or.inr rfl)
    isExcl1 C i₀ hmin (by omega : C.K ≤ 2 ^ 7) (by omega : C.t i₀ ≤ 2 * 51 + 1) cert_syr_5m1
  have h1 : C.t i₀ = 1 := by unfold isExcl1 at hexcl; simpa using hexcl
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_5m1_1 C i hi).2.2)

/-- **Theorem 4B.4 (`five_x_minus_one_no_primitive_three_cycle`)**:
There are **ZERO (`∅`)** primitive positive `3`-cycles of `5x - 1` in all of `ℕ⁺`! -/
theorem five_x_minus_one_no_primitive_three_cycle (C : AxbMCycle 5 (-1) 3) :
    ¬ C.IsPrimitive :=
  not_primitive_of_all_eq (by omega) C (five_x_minus_one_three_cycles_complete C)

/-! ### 4C. `7x + 1` Complete `2`-Cycle and `3`-Cycle Classification -/

/-- **Theorem 4C.1 (`seven_x_plus_one_two_cycles_complete`)**:
Every `AxbMCycle 7 1 2` in `ℕ⁺` is the `2`-fold winding of `{1}` (`∀ i, C.t i = 1`). -/
theorem seven_x_plus_one_two_cycles_complete (C : AxbMCycle 7 1 2) :
    ∀ i, C.t i = 1 := by
  have hK34 := seven_x_two_cycle_K_le_34 (Or.inl rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have ht66 := t_min_lt_of_checkTMaxPlus (by omega) (by decide) (by omega) C i₀ hmin hK34 cert_Tmax_7p1_m2
  have hexcl := min_valley_excluded_of_checkOddRange (by omega) (by decide) (Or.inl rfl)
    isExcl1 C i₀ hmin (by omega : C.K ≤ 2 ^ 7) (by omega : C.t i₀ ≤ 2 * 48 + 1) cert_syr_7p1
  have h1 : C.t i₀ = 1 := by unfold isExcl1 at hexcl; simpa using hexcl
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_7p1_1 C i hi).2.2)

/-- **Theorem 4C.2 (`seven_x_plus_one_no_primitive_two_cycle`)**:
There are **ZERO (`∅`)** primitive positive `2`-cycles of `7x + 1` in all of `ℕ⁺`! -/
theorem seven_x_plus_one_no_primitive_two_cycle (C : AxbMCycle 7 1 2) :
    ¬ C.IsPrimitive :=
  not_primitive_of_all_eq (by omega) C (seven_x_plus_one_two_cycles_complete C)

/-- **Theorem 4C.3 (`seven_x_plus_one_three_cycles_complete`)**:
Every `AxbMCycle 7 1 3` in `ℕ⁺` is the `3`-fold winding of `{1}` (`∀ i, C.t i = 1`). -/
theorem seven_x_plus_one_three_cycles_complete (C : AxbMCycle 7 1 3) :
    ∀ i, C.t i = 1 := by
  have hK115 := seven_x_three_cycle_K_le_115 (Or.inl rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have ht99 := t_min_lt_of_checkTMaxPlus (by omega) (by decide) (by omega) C i₀ hmin hK115 cert_Tmax_7p1_m3
  have hodd0 := C.ht_odd i₀
  have hexcl := min_valley_excluded_of_checkOddRange (by omega) (by decide) (Or.inl rfl)
    isExcl1 C i₀ hmin (by omega : C.K ≤ 2 ^ 7) (by omega : C.t i₀ ≤ 2 * 48 + 1) cert_syr_7p1
  have h1 : C.t i₀ = 1 := by unfold isExcl1 at hexcl; simpa using hexcl
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_7p1_1 C i hi).2.2)

/-- **Theorem 4C.4 (`seven_x_plus_one_no_primitive_three_cycle`)**:
There are **ZERO (`∅`)** primitive positive `3`-cycles of `7x + 1` in all of `ℕ⁺`! -/
theorem seven_x_plus_one_no_primitive_three_cycle (C : AxbMCycle 7 1 3) :
    ¬ C.IsPrimitive :=
  not_primitive_of_all_eq (by omega) C (seven_x_plus_one_three_cycles_complete C)

/-! ### 4D. `7x - 1` Complete `2`-Cycle and `3`-Cycle Elimination (NO Cycles At All!) -/

/-- **Theorem 4D.1 (`seven_x_minus_one_no_two_cycle`)**:
There are **ZERO (`∅`)** positive `2`-cycles of `7x - 1` in all of `ℕ⁺`
(not even non-primitive windings exist!). -/
theorem seven_x_minus_one_no_two_cycle (C : AxbMCycle 7 (-1) 2) : False := by
  have hK34 := seven_x_two_cycle_K_le_34 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have ht21 := t_min_lt_of_checkTMaxMinus (by omega) (by decide) (by omega) C i₀ hmin hK34 cert_Tmax_7m1_m2
  have hodd := C.ht_odd i₀
  set j := C.t i₀ / 2
  have hj_eq : 2 * j + 1 = C.t i₀ := by omega
  have hsyr := cert_syr_7m1_full j (by omega)
  rw [hj_eq] at hsyr
  have hseq0 : cycleOddSeq C i₀ 0 = C.t i₀ := rfl
  rw [← hseq0] at hsyr
  have hne := (syrRunPow_sound 7 false (C.t i₀) (cycleOddSeq C i₀)
    (cycleOddSeq_step (by decide) (Or.inr rfl) C i₀)
    (cycleOddSeq_ge_min (by omega) (by decide) (Or.inr rfl) C i₀ hmin)
    7 0 hsyr).1 C.K C.K_pos (by omega)
  rw [Nat.zero_add, cycleOddSeq_K C i₀] at hne
  exact hne rfl

/-- **Theorem 4D.2 (`seven_x_minus_one_no_three_cycle`)**:
There are **ZERO (`∅`)** positive `3`-cycles of `7x - 1` in all of `ℕ⁺`
(not even non-primitive windings exist!). -/
theorem seven_x_minus_one_no_three_cycle (C : AxbMCycle 7 (-1) 3) : False := by
  have hK115 := seven_x_three_cycle_K_le_115 (Or.inr rfl) C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have ht514 := t_min_lt_of_checkTMaxMinus (by omega) (by decide) (by omega) C i₀ hmin hK115 cert_Tmax_7m1_m3
  have hodd := C.ht_odd i₀
  set j := C.t i₀ / 2
  have hj_eq : 2 * j + 1 = C.t i₀ := by omega
  have hsyr := cert_syr_7m1_full j (by omega)
  rw [hj_eq] at hsyr
  have hseq0 : cycleOddSeq C i₀ 0 = C.t i₀ := rfl
  rw [← hseq0] at hsyr
  have hne := (syrRunPow_sound 7 false (C.t i₀) (cycleOddSeq C i₀)
    (cycleOddSeq_step (by decide) (Or.inr rfl) C i₀)
    (cycleOddSeq_ge_min (by omega) (by decide) (Or.inr rfl) C i₀ hmin)
    7 0 hsyr).1 C.K C.K_pos (by omega)
  rw [Nat.zero_add, cycleOddSeq_K C i₀] at hne
  exact hne rfl

/-! ============================================================================
# Part 5: Master Capstone — Complete Unconditional `1, 2, 3`-Cycle
#         Classification of ALL FOUR Maps `5x + 1`, `5x - 1`, `7x + 1`, `7x - 1`
============================================================================ -/

/-- **Master Capstone (`five_and_seven_x_one_two_and_three_cycles_master`)**:
Complete **ZERO-PNT**, **ZERO-Baker**, **100% unconditional** classification of ALL positive
`1`-cycles, `2`-cycles, and `3`-cycles in `ℕ⁺` of ALL FOUR generalized Collatz maps
`5x + 1`, `5x - 1`, `7x + 1`, and `7x - 1`:

1. **`5x + 1`**:
   - Primitive `1`-cycles: ONLY `(k = 2, S = 5, x₀ = 1)` and `(k = 3, S = 7, x₀ = 13)`.
   - Primitive `2`-cycles: **UNIQUE** `{17, 43, 27}` (`K = 3, S = 7`, valleys `{17, 27}`),
     witnessed explicitly by `fiveXPlusOneTwoCycle17` and `five_x_plus_one_two_cycle_17`.
   - Primitive `3`-cycles: **NONE (`∅`)**.
2. **`5x - 1`**:
   - Primitive `1`-cycles: ONLY `(k = 1, S = 2, x₀ = 1)`.
   - Primitive `2`-cycles & `3`-cycles: **NONE (`∅`)**.
3. **`7x + 1`**:
   - Positive `1`-cycles: ONLY `(k = 1, S = 3, x₀ = 1)`.
   - Primitive `2`-cycles & `3`-cycles: **NONE (`∅`)**.
4. **`7x - 1`**:
   - Positive `1`-cycles, `2`-cycles, and `3`-cycles: **NONE (`∅`)** (not even non-primitive). -/
theorem five_and_seven_x_one_two_and_three_cycles_master :
    -- 1. 5x + 1: 1-cycles, unique primitive 2-cycle {17, 27}, zero primitive 3-cycles
    (∀ k S x₀, IsPrimitiveOneCyclePM 5 1 k S x₀ ↔
      (k = 2 ∧ S = 5 ∧ x₀ = 1) ∨ (k = 3 ∧ S = 7 ∧ x₀ = 13)) ∧
    (fiveXPlusOneTwoCycle17.K = 3 ∧ fiveXPlusOneTwoCycle17.S = 7 ∧
      fiveXPlusOneTwoCycle17.IsPrimitive) ∧
    (∀ C : AxbMCycle 5 1 2, C.IsPrimitive →
      ((C.t 0 = 17 ∧ C.t 1 = 27) ∨ (C.t 0 = 27 ∧ C.t 1 = 17)) ∧ C.K = 3 ∧ C.S = 7) ∧
    (∀ C : AxbMCycle 5 1 3, ¬ C.IsPrimitive) ∧
    -- 2. 5x - 1: 1-cycles, zero primitive 2-cycles, zero primitive 3-cycles
    (∀ k S x₀, IsPrimitiveOneCyclePM 5 (-1) k S x₀ ↔ k = 1 ∧ S = 2 ∧ x₀ = 1) ∧
    (∀ C : AxbMCycle 5 (-1) 2, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 5 (-1) 3, ¬ C.IsPrimitive) ∧
    -- 3. 7x + 1: 1-cycles, zero primitive 2-cycles, zero primitive 3-cycles
    (∀ k S x₀, IsSevenOneCycle 1 k S x₀ ↔ k = 1 ∧ S = 3 ∧ x₀ = 1) ∧
    (∀ C : AxbMCycle 7 1 2, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 7 1 3, ¬ C.IsPrimitive) ∧
    -- 4. 7x - 1: zero positive 1-cycles, zero positive 2-cycles, zero positive 3-cycles
    (∀ k S x₀, ¬ IsSevenOneCycle (-1) k S x₀) ∧
    (AxbMCycle 7 (-1) 2 → False) ∧
    (AxbMCycle 7 (-1) 3 → False) ∧
    -- 5. Exact bridge between sevenStepPM and compStepPM 7
    (∀ b : ℤ, (b = 1 ∨ b = -1) → ∀ t n, (sevenStepPM b)^[t] n = compIterPM 7 b t n) :=
  ⟨five_x_plus_one_primitive_one_cycles,
   fiveXPlusOneTwoCycle17_props,
   five_x_plus_one_primitive_two_cycles,
   five_x_plus_one_no_primitive_three_cycle,
   five_x_minus_one_primitive_one_cycles,
   five_x_minus_one_no_primitive_two_cycle,
   five_x_minus_one_no_primitive_three_cycle,
   sevenPlusOne_complete_one_cycle_classification,
   seven_x_plus_one_no_primitive_two_cycle,
   seven_x_plus_one_no_primitive_three_cycle,
   sevenMinusOne_no_positive_one_cycle,
   seven_x_minus_one_no_two_cycle,
   seven_x_minus_one_no_three_cycle,
   fun _ hb => sevenStepPM_iter_eq_compIterPM hb⟩

end FiveAndSevenXOneTwoAndThreeCycles

end
