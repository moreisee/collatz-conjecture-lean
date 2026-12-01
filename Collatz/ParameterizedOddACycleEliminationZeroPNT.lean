module

public import Collatz.EffectiveLog2357AndSevenXOneCycles
public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.Log23CF
public import Collatz.RealInterpDet
public import Collatz.ZeroEstimate
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Uniform Parameterized Route-C Linear Form (`∀` odd `a ≥ 3`) & Complete Unconditional ZERO-PNT Classification of `78` Odd-`a` `m`-Cycle Cases (`a ∈ {11..29}`)

This standalone module proves **completely unconditionally** — with **ZERO PNT**, **ZERO Baker**,
**ZERO complex analysis**, **ZERO integration library**, and standard Lean foundations only —
the first uniform parameterized real-variable Schneider–Rolle–Resultant linear form lower bound
across **all odd `a ≥ 3`** together with **`78` complete unconditional `m`-cycle classifications**
across `a ∈ {11, 13, 15, 17, 19, 21, 23, 25, 27, 29}`:

1. **Part 1 — Exact `{1}`-Cycle Dichotomy & Uniform Pure-`ℕ` Parameterized Route-C (`∀` odd `a ≥ 3`)**:
   - Exact singleton `{1}`-cycle characterization: for every odd `a ≥ 3`,
     `a x + 1` has a `K = 1` cycle at `{1}` iff `∃ s ≥ 2, a = 2 ^ s - 1` (`3, 7, 15, ...`), and
     `a x - 1` has a `K = 1` cycle at `{1}` iff `∃ s ≥ 2, a = 2 ^ s + 1` (`5, 9, 17, ...`);
     equivalently in Syracuse form `a * 1 + 1 = 2^s` (`s ≥ 2`) vs `a * 1 - 1 = 2^s` (`s ≥ 1`).
   - Generalized `ZeroEstimate(a)` and two-sided `RealInterpDet(a)` reusing the committed
     bivariate resultant, shift-non-associate, Hadamard, Chebyshev–Vandermonde, and Newton–Rolle
     infrastructure, yielding the **uniform two-sided linear form theorem**:
     for every odd `a ≥ 3` (`B := Nat.log2 a + 1`) and all coprime `(S, k)` with
     `2 ^ (40 + 3 * B - 1) ≤ k` and `1 ≤ S`:
     `Real.exp (-15000 * B ^ 2 * (Nat.log2 k + 1) ^ 4) ≤ |S * Real.log 2 - k * Real.log a|`.
   - Generic 1-step `gcd`-reduced cutoff `routeC_Kprime_lt_two_pow` certifying `K / gcd(S, K) < 2 ^ E`
     (`E = 52` for `B = 4`, `E = 55` for `B = 5`).
2. **Part 2 — Complete Unconditional `m = 1, 2, 3` Classification for ALL `10` Odd `a ∈ {11..29}` (`60` sign-cases)**:
   - `15x + 1` and `17x - 1`: **ONLY `{1}`** (explicit `1`-cycle witnesses `fifteenXPlusOneCycle1`,
     `seventeenXMinusOneCycle1`; every `m`-cycle for `m ∈ {1, 2, 3}` has `∀ i, C.t i = 1`, hence
     ZERO primitive `2`-cycles or `3`-cycles).
   - ALL OTHER `18` signs (`11±, 13±, 15⁻, 17⁺, 19±, 21±, 23±, 25±, 27±, 29±`) for `m = 1, 2, 3`:
     **100% EMPTY (`AxbMCycle a b m → False`)**!
3. **Part 3 — Higher-`m` Unconditional ZERO-PNT Classifications: `m = 4` (`11..23`, `14` sign-cases) & `m = 5` (`11, 13`, `4` sign-cases)**:
   - `15x + 1` and `17x - 1` (`m = 4`): **ONLY `{1}`** (`∀ i, C.t i = 1`, ZERO primitive `4`-cycles).
   - ALL OTHER `12` `m = 4` sign-cases (`11±, 13±, 15⁻, 17⁺, 19±, 21±, 23±`) and ALL `4` `m = 5`
     sign-cases (`11±, 13±`): **100% EMPTY (`AxbMCycle a b m → False`)**!
4. **Part 4 — Master Capstone**: `parameterized_odd_a_cycle_elimination_zero_pnt_master`.
-/

@[expose] public section

open scoped BigOperators
open Polynomial
open FiveAndSevenXOneTwoAndThreeCycles

namespace ParameterizedOddACycleEliminationZeroPNT

/-! ============================================================================
# Part 1: Exact `{1}`-Cycle Dichotomy & Uniform Parameterized Route-C (`∀` odd `a ≥ 3`)
============================================================================ -/

section OneCycleDichotomy

/-- Exact Syracuse singleton `{1}`-cycle dichotomy for `a x + 1` (`a ≥ 3`). -/
theorem syracuse_fixed_one_plus_iff {a : ℕ} (ha : 3 ≤ a) :
    (∃ s : ℕ, 1 ≤ s ∧ a * 1 + 1 = 2 ^ s) ↔ ∃ s : ℕ, 2 ≤ s ∧ a = 2 ^ s - 1 := by
  constructor
  · rintro ⟨s, hs1, heq⟩
    have hs2 : 2 ≤ s := by
      by_contra hlt
      have hs_eq : s = 1 := by omega
      subst hs_eq
      omega
    exact ⟨s, hs2, by omega⟩
  · rintro ⟨s, hs2, rfl⟩
    have hpow : 4 ≤ 2 ^ s := by
      have : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs2
      omega
    exact ⟨s, by omega, by omega⟩

/-- Exact Syracuse singleton `{1}`-cycle dichotomy for `a x - 1` (`a ≥ 3`). -/
theorem syracuse_fixed_one_minus_iff {a : ℕ} (ha : 3 ≤ a) :
    (∃ s : ℕ, 1 ≤ s ∧ a * 1 - 1 = 2 ^ s) ↔ ∃ s : ℕ, 1 ≤ s ∧ a = 2 ^ s + 1 := by
  constructor
  · rintro ⟨s, hs1, heq⟩
    exact ⟨s, hs1, by omega⟩
  · rintro ⟨s, hs1, rfl⟩
    exact ⟨s, hs1, by omega⟩

private theorem compIterPM_pow2_descent (a : ℕ) (b : ℤ) (s : ℕ) :
    ∀ j ≤ s, compIterPM a b j (2 ^ s) = 2 ^ (s - j) := by
  intro j hj
  induction j with
  | zero => simp [compIterPM_zero]
  | succ j ih =>
    have hj_lt : j < s := by omega
    have hstep : compIterPM a b (j + 1) (2 ^ s) = compStepPM a b (2 ^ (s - j)) := by
      rw [compIterPM_succ, ih (by omega)]
    rw [hstep]
    have hpow : 2 ^ (s - j) = 2 * 2 ^ (s - (j + 1)) := by
      have hsub : s - j = (s - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ']
    have heven : 2 ^ (s - j) % 2 = 0 := by rw [hpow]; omega
    rw [compStepPM_even _ heven, hpow]
    omega

private theorem compIterPM_one_step_pow2_sub {s : ℕ} (hs : 2 ≤ s) :
    compIterPM (2 ^ s - 1) 1 1 1 = 2 ^ (s - 1) := by
  have hpow4 : 4 ≤ 2 ^ s := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hs)
  have h2s : 2 ^ s = 2 * 2 ^ (s - 1) := by
    have hsub : s = (s - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ']
  change compStepPM (2 ^ s - 1) 1 1 = 2 ^ (s - 1)
  have ha_odd : (2 ^ s - 1) % 2 = 1 := by omega
  have hst := compStepPM_odd_int ha_odd (rfl : 1 % 2 = 1) (Or.inl rfl)
  omega

private theorem compIterPM_one_step_pow2_add {s : ℕ} (hs : 2 ≤ s) :
    compIterPM (2 ^ s + 1) (-1) 1 1 = 2 ^ (s - 1) := by
  have hpow4 : 4 ≤ 2 ^ s := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hs)
  have h2s : 2 ^ s = 2 * 2 ^ (s - 1) := by
    have hsub : s = (s - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ']
  change compStepPM (2 ^ s + 1) (-1) 1 = 2 ^ (s - 1)
  have ha_odd : (2 ^ s + 1) % 2 = 1 := by omega
  have hst := compStepPM_odd_int ha_odd (rfl : 1 % 2 = 1) (Or.inr rfl)
  omega

/-- Explicit `K = 1` cycle `{1}` for `a x + 1` whenever `a = 2 ^ s - 1` (`s ≥ 2`). -/
def mkOneCycleAtOnePlus (s : ℕ) (hs : 2 ≤ s) : AxbMCycle (2 ^ s - 1) 1 1 where
  hm := le_refl 1
  t := fun _ => 1
  k := fun _ => 1
  l := fun _ => s - 1
  ht_pos := fun _ => le_refl 1
  ht_odd := fun _ => rfl
  hk_pos := fun _ => le_refl 1
  hl_pos := fun _ => by omega
  hodd := fun _ j hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp [compIterPM_zero]
  heven := fun _ j h1 h2 => by
    have hrew : j = 1 + (j - 1) := by omega
    rw [hrew, compIterPM_add, compIterPM_one_step_pow2_sub hs,
      compIterPM_pow2_descent _ _ (s - 1) (j - 1) (by omega)]
    have h2e : 2 ^ (s - 1 - (j - 1)) = 2 * 2 ^ (s - 1 - (j - 1) - 1) := by
      have hsub : s - 1 - (j - 1) = (s - 1 - (j - 1) - 1) + 1 := by omega
      conv_lhs => rw [hsub, pow_succ']
    rw [h2e]; omega
  hclose := fun _ => by
    rw [compIterPM_add, compIterPM_one_step_pow2_sub hs,
      compIterPM_pow2_descent _ _ (s - 1) (s - 1) (le_refl _)]
    simp

/-- Explicit `K = 1` cycle `{1}` for `a x - 1` whenever `a = 2 ^ s + 1` (`s ≥ 2`). -/
def mkOneCycleAtOneMinus (s : ℕ) (hs : 2 ≤ s) : AxbMCycle (2 ^ s + 1) (-1) 1 where
  hm := le_refl 1
  t := fun _ => 1
  k := fun _ => 1
  l := fun _ => s - 1
  ht_pos := fun _ => le_refl 1
  ht_odd := fun _ => rfl
  hk_pos := fun _ => le_refl 1
  hl_pos := fun _ => by omega
  hodd := fun _ j hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp [compIterPM_zero]
  heven := fun _ j h1 h2 => by
    have hrew : j = 1 + (j - 1) := by omega
    rw [hrew, compIterPM_add, compIterPM_one_step_pow2_add hs,
      compIterPM_pow2_descent _ _ (s - 1) (j - 1) (by omega)]
    have h2e : 2 ^ (s - 1 - (j - 1)) = 2 * 2 ^ (s - 1 - (j - 1) - 1) := by
      have hsub : s - 1 - (j - 1) = (s - 1 - (j - 1) - 1) + 1 := by omega
      conv_lhs => rw [hsub, pow_succ']
    rw [h2e]; omega
  hclose := fun _ => by
    rw [compIterPM_add, compIterPM_one_step_pow2_add hs,
      compIterPM_pow2_descent _ _ (s - 1) (s - 1) (le_refl _)]
    simp

/-- **Exact `AxbMCycle` `{1}`-Cycle Dichotomy for `a x + 1`**:
for every odd `a ≥ 3`, `a x + 1` has a `K = 1` cycle at `1` iff `∃ s ≥ 2, a = 2 ^ s - 1`. -/
theorem one_cycle_K1_at_one_plus_iff {a : ℕ} (ha : 3 ≤ a) (ha_odd : a % 2 = 1) :
    (∃ C : AxbMCycle a 1 1, C.t 0 = 1 ∧ C.K = 1) ↔ ∃ s : ℕ, 2 ≤ s ∧ a = 2 ^ s - 1 := by
  constructor
  · rintro ⟨C, ht1, hK1⟩
    have hk0 : C.k 0 = 1 := by
      have : C.K = C.k 0 := by unfold AxbMCycle.K; simp
      omega
    have hpeak : compIterPM a 1 1 1 = 2 ^ C.l 0 := by
      have hp := C.peak_eq_pow_mul_next 0
      rw [hk0, ht1] at hp
      have hnxt : nextIdx C.hm 0 = 0 := Fin.ext (by simp [nextIdx])
      rw [hnxt, ht1, mul_one] at hp
      exact hp
    have hstep1 : compIterPM a 1 1 1 = (a + 1) / 2 := by
      change compStepPM a 1 1 = (a + 1) / 2
      have hst := compStepPM_odd_int ha_odd (rfl : 1 % 2 = 1) (Or.inl rfl)
      omega
    have heq : a + 1 = 2 ^ (C.l 0 + 1) := by
      rw [pow_succ']; omega
    exact ⟨C.l 0 + 1, by have := C.hl_pos 0; omega, by omega⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨mkOneCycleAtOnePlus s hs, rfl, ?_⟩
    unfold AxbMCycle.K mkOneCycleAtOnePlus
    simp

/-- **Exact `AxbMCycle` `{1}`-Cycle Dichotomy for `a x - 1`**:
for every odd `a ≥ 3`, `a x - 1` has a `K = 1` cycle at `1` iff `∃ s ≥ 2, a = 2 ^ s + 1`. -/
theorem one_cycle_K1_at_one_minus_iff {a : ℕ} (ha : 3 ≤ a) (ha_odd : a % 2 = 1) :
    (∃ C : AxbMCycle a (-1) 1, C.t 0 = 1 ∧ C.K = 1) ↔ ∃ s : ℕ, 2 ≤ s ∧ a = 2 ^ s + 1 := by
  constructor
  · rintro ⟨C, ht1, hK1⟩
    have hk0 : C.k 0 = 1 := by
      have : C.K = C.k 0 := by unfold AxbMCycle.K; simp
      omega
    have hpeak : compIterPM a (-1) 1 1 = 2 ^ C.l 0 := by
      have hp := C.peak_eq_pow_mul_next 0
      rw [hk0, ht1] at hp
      have hnxt : nextIdx C.hm 0 = 0 := Fin.ext (by simp [nextIdx])
      rw [hnxt, ht1, mul_one] at hp
      exact hp
    have hstep1 : compIterPM a (-1) 1 1 = (a - 1) / 2 := by
      change compStepPM a (-1) 1 = (a - 1) / 2
      have hst := compStepPM_odd_int ha_odd (rfl : 1 % 2 = 1) (Or.inr rfl)
      omega
    have heq : a - 1 = 2 ^ (C.l 0 + 1) := by
      rw [pow_succ']; omega
    exact ⟨C.l 0 + 1, by have := C.hl_pos 0; omega, by omega⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨mkOneCycleAtOneMinus s hs, rfl, ?_⟩
    unfold AxbMCycle.K mkOneCycleAtOneMinus
    simp

/-- Valley determinism at `1` when `a = 2 ^ s - 1` (`s ≥ 2`, `b = +1`):
if one valley of an `m`-cycle is `1`, then EVERY valley of the `m`-cycle is `1`! -/
theorem one_valley_propagates_all_one_plus {s m : ℕ} (hs : 2 ≤ s)
    (C : AxbMCycle (2 ^ s - 1) 1 m) {i₀ : Fin m} (h1 : C.t i₀ = 1) :
    ∀ i : Fin m, C.t i = 1 := by
  have hstep1 := compIterPM_one_step_pow2_sub hs
  have hnext : ∀ i : Fin m, C.t i = 1 → C.t (nextIdx C.hm i) = 1 := by
    intro i hi
    have hk1 : C.k i = 1 := by
      by_contra hne
      have hgt : 1 < C.k i := by have := C.hk_pos i; omega
      have hodd := C.hodd i 1 hgt
      rw [hi, hstep1] at hodd
      have h2e : 2 ^ (s - 1) = 2 * 2 ^ (s - 2) := by
        have hsub : s - 1 = (s - 2) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ']
      rw [h2e] at hodd; omega
    have hpeak := C.peak_eq_pow_mul_next i
    rw [hk1, hi, hstep1] at hpeak
    have hdiv : C.t (nextIdx C.hm i) ∣ 2 ^ (s - 1) := ⟨2 ^ C.l i, by rw [mul_comm, hpeak]⟩
    have hcop : Nat.Coprime (C.t (nextIdx C.hm i)) (2 ^ (s - 1)) := by
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_two_right).mpr (Nat.odd_iff.mpr (C.ht_odd (nextIdx C.hm i)))
    have hdvd1 : C.t (nextIdx C.hm i) ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa using hdiv)
    exact Nat.dvd_one.mp hdvd1
  have hshift : ∀ r : ℕ, C.t (shiftIdx C.hm i₀ r) = 1 := by
    intro r
    induction r with
    | zero => rw [shiftIdx_zero]; exact h1
    | succ r ih => rw [shiftIdx_succ]; exact hnext _ ih
  intro i
  obtain ⟨r, hr⟩ := (shiftIdx_bijective C.hm i₀).surjective i
  rw [← hr]
  exact hshift r.1

/-- Valley determinism at `1` when `a = 2 ^ s + 1` (`s ≥ 2`, `b = -1`):
if one valley of an `m`-cycle is `1`, then EVERY valley of the `m`-cycle is `1`! -/
theorem one_valley_propagates_all_one_minus {s m : ℕ} (hs : 2 ≤ s)
    (C : AxbMCycle (2 ^ s + 1) (-1) m) {i₀ : Fin m} (h1 : C.t i₀ = 1) :
    ∀ i : Fin m, C.t i = 1 := by
  have hstep1 := compIterPM_one_step_pow2_add hs
  have hnext : ∀ i : Fin m, C.t i = 1 → C.t (nextIdx C.hm i) = 1 := by
    intro i hi
    have hk1 : C.k i = 1 := by
      by_contra hne
      have hgt : 1 < C.k i := by have := C.hk_pos i; omega
      have hodd := C.hodd i 1 hgt
      rw [hi, hstep1] at hodd
      have h2e : 2 ^ (s - 1) = 2 * 2 ^ (s - 2) := by
        have hsub : s - 1 = (s - 2) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ']
      rw [h2e] at hodd; omega
    have hpeak := C.peak_eq_pow_mul_next i
    rw [hk1, hi, hstep1] at hpeak
    have hdiv : C.t (nextIdx C.hm i) ∣ 2 ^ (s - 1) := ⟨2 ^ C.l i, by rw [mul_comm, hpeak]⟩
    have hcop : Nat.Coprime (C.t (nextIdx C.hm i)) (2 ^ (s - 1)) := by
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_two_right).mpr (Nat.odd_iff.mpr (C.ht_odd (nextIdx C.hm i)))
    have hdvd1 : C.t (nextIdx C.hm i) ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa using hdiv)
    exact Nat.dvd_one.mp hdvd1
  have hshift : ∀ r : ℕ, C.t (shiftIdx C.hm i₀ r) = 1 := by
    intro r
    induction r with
    | zero => rw [shiftIdx_zero]; exact h1
    | succ r ih => rw [shiftIdx_succ]; exact hnext _ ih
  intro i
  obtain ⟨r, hr⟩ := (shiftIdx_bijective C.hm i₀).surjective i
  rw [← hr]
  exact hshift r.1

/-- Non-primitivity of any constant-`1` `m`-cycle when `2 ≤ m`. -/
theorem not_isPrimitive_of_all_one {a m : ℕ} {b : ℤ} (hm : 2 ≤ m) (C : AxbMCycle a b m)
    (hall : ∀ i, C.t i = 1) : ¬ C.IsPrimitive := by
  intro hprim
  have h01 : C.t ⟨0, by omega⟩ = C.t ⟨1, by omega⟩ := by rw [hall, hall]
  have heq := hprim h01
  have : (0 : ℕ) = 1 := congrArg Fin.val heq
  omega

/-- Explicit `1`-cycle `{1}` of `15x + 1` (`K = 1, S = 4`, `1 → 8 → 4 → 2 → 1`). -/
def fifteenXPlusOneCycle1 : AxbMCycle 15 1 1 :=
  mkOneCycleAtOnePlus 4 (by decide)

/-- Explicit `1`-cycle `{1}` of `17x - 1` (`K = 1, S = 4`, `1 → 8 → 4 → 2 → 1`). -/
def seventeenXMinusOneCycle1 : AxbMCycle 17 (-1) 1 :=
  mkOneCycleAtOneMinus 4 (by decide)

end OneCycleDichotomy

/-! ### 1.2 Parameterized `ZeroEstimate(a)` for ALL Odd `a ≥ 3` -/

section ParameterizedZeroEstimate

/-- Parameterized multiplicative grid coordinate `y_a(r, s) = 2 ^ r * a ^ s`. -/
def gridYParam (a : ℕ) {R S₀ : ℕ} (p : Fin R × Fin S₀) : ℤ :=
  (2 : ℤ) ^ p.1.val * (a : ℤ) ^ p.2.val

private theorem gridYParam_pos {a R S₀ : ℕ} (ha : 2 ≤ a) (p : Fin R × Fin S₀) :
    (0 : ℚ) < (gridYParam a p : ℚ) := by
  unfold gridYParam
  have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  push_cast
  positivity

private theorem gridYParam_injective {a R S₀ : ℕ} (ha : 2 ≤ a) (ha_odd : a % 2 = 1) :
    Function.Injective (fun p : Fin R × Fin S₀ => (gridYParam a p : ℚ)) := by
  intro p₁ p₂ h
  have hZ : gridYParam a p₁ = gridYParam a p₂ := Int.cast_injective h
  have hN : 2 ^ p₁.1.val * a ^ p₁.2.val = 2 ^ p₂.1.val * a ^ p₂.2.val := by
    unfold gridYParam at hZ
    exact_mod_cast hZ
  have ha_pow_odd : ∀ s, a ^ s % 2 = 1 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => rw [pow_succ, Nat.mul_mod, ih, ha_odd]
  have hr_eq : p₁.1.val = p₂.1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : 2 ^ p₁.1.val * a ^ p₁.2.val =
          2 ^ p₁.1.val * (2 ^ (p₂.1.val - p₁.1.val) * a ^ p₂.2.val) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hN
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos p₁.1.val) hmul
      have h2dvd : 2 ∣ 2 ^ (p₂.1.val - p₁.1.val) := dvd_pow_self 2 (by omega)
      have h2dvda : 2 ∣ a ^ p₁.2.val := by
        rw [hcancel]; exact dvd_mul_of_dvd_left h2dvd _
      have := ha_pow_odd p₁.2.val
      omega
    · have hmul : 2 ^ p₂.1.val * (2 ^ (p₁.1.val - p₂.1.val) * a ^ p₁.2.val) =
          2 ^ p₂.1.val * a ^ p₂.2.val := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        exact hN
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos p₂.1.val) hmul
      have h2dvd : 2 ∣ 2 ^ (p₁.1.val - p₂.1.val) := dvd_pow_self 2 (by omega)
      have h2dvda : 2 ∣ a ^ p₂.2.val := by
        rw [← hcancel]; exact dvd_mul_of_dvd_left h2dvd _
      have := ha_pow_odd p₂.2.val
      omega
  rw [hr_eq] at hN
  have haeq : a ^ p₁.2.val = a ^ p₂.2.val := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hN
  have hs_eq : p₁.2.val = p₂.2.val := Nat.pow_right_injective ha haeq
  exact Prod.ext (Fin.ext hr_eq) (Fin.ext hs_eq)

private theorem prime_dvd_finset_prod_exists_p {α ι : Type*} [CommRing α]
    {p : α} (hp : Prime p) (s : Finset ι) (g : ι → α) (h : p ∣ ∏ i ∈ s, g i) :
    ∃ i ∈ s, p ∣ g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd (isUnit_of_dvd_one h) hp.not_isUnit
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_or_dvd h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨b, hb, hpb⟩ := ih hps
      exact ⟨b, Finset.mem_insert_of_mem hb, hpb⟩

private theorem prime_prod_dvd_of_pairwise_not_associated_p {α ι : Type*}
    [CommRing α] [IsDomain α] (s : Finset ι) (g : ι → α) (P : α)
    (hprime : ∀ i ∈ s, Prime (g i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Associated (g i) (g j))
    (hdvd : ∀ i ∈ s, g i ∣ P) :
    (∏ i ∈ s, g i) ∣ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod_dvd : (∏ i ∈ s, g i) ∣ P :=
      ih (fun i hi => hprime i (Finset.mem_insert_of_mem hi))
         (fun i hi j hj hne => hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)
         (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    rcases hprod_dvd with ⟨Q, hQ⟩
    have hga_dvd : g a ∣ (∏ i ∈ s, g i) * Q := hQ ▸ hdvd a (Finset.mem_insert_self a s)
    have hga_prime : Prime (g a) := hprime a (Finset.mem_insert_self a s)
    rcases hga_prime.dvd_or_dvd hga_dvd with hga_prod | hga_Q
    · exfalso
      obtain ⟨b, hb, hgab⟩ := prime_dvd_finset_prod_exists_p hga_prime s g hga_prod
      have hgb_irr : Irreducible (g b) := (hprime b (Finset.mem_insert_of_mem hb)).irreducible
      rcases hgab with ⟨c, hc⟩
      rcases hgb_irr.isUnit_or_isUnit hc with huga | huc
      · exact hga_prime.not_isUnit huga
      · obtain ⟨u, hu⟩ := huc
        have hassoc : Associated (g a) (g b) := ⟨u, by rw [hu, hc]⟩
        have hne : a ≠ b := fun h => ha (h ▸ hb)
        exact hpair a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) hne hassoc
    · rcases hga_Q with ⟨R, rfl⟩
      exact ⟨R, by rw [hQ]; ring⟩

private theorem natDegree_sum_le_of_le_p {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

private theorem coeff_finset_sum_p {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- **Parameterized UFD Zero Estimate on `𝔾_a × 𝔾_m` (`∀` odd `a ≥ 3`)**:
reuses all bivariate resultant & shift-non-associate machinery from `Collatz.ZeroEstimate`. -/
theorem schneider_zero_estimate_param {a k S K L R S₀ R₁ R₂ S₁ S₂ : ℕ}
    (ha : 2 ≤ a) (ha_odd : a % 2 = 1)
    (hk : 2 ≤ k) (_hS : 1 ≤ S) (hcop : Nat.Coprime S k)
    (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hR : R₁ + R₂ - 1 ≤ R) (hS₀ : S₁ + S₂ - 1 ≤ S₀)
    (hgrid₁ : 2 * K * L ≤ R₁ * S₁) (hgrid₂ : max L K ≤ R₂ * S₂)
    (hS₁ : S₁ ≤ k) (hS₂ : S₂ ≤ k)
    {P : Polynomial (Polynomial ℚ)} (hdegX : degX P < L) (hdegY : degY P < K)
    (hvanish : ∀ p : Fin R × Fin S₀, bivarEval (gridX k S p : ℚ) (gridYParam a p : ℚ) P = 0) :
    P = 0 := by
  classical
  by_contra hP0
  have hR₁_pos : 1 ≤ R₁ := by
    by_contra h; have : R₁ = 0 := by omega
    rw [this, zero_mul] at hgrid₁; nlinarith
  have hS₁_pos : 1 ≤ S₁ := by
    by_contra h; have : S₁ = 0 := by omega
    rw [this, mul_zero] at hgrid₁; nlinarith
  have hR₂_pos : 1 ≤ R₂ := by
    by_contra h; have : R₂ = 0 := by omega
    rw [this, zero_mul] at hgrid₂; omega
  have hS₂_pos : 1 ≤ S₂ := by
    by_contra h; have : S₂ = 0 := by omega
    rw [this, mul_zero] at hgrid₂; omega
  obtain ⟨fs, hfs_prime, hfs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors P hP0
  let fs_nonY : Finset (Polynomial (Polynomial ℚ)) :=
    fs.toFinset.filter (fun f => ¬ (Polynomial.X ∣ f))
  have hfs_nonY_prime : ∀ f ∈ fs_nonY, Prime f := fun f hf =>
    hfs_prime f (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hf).1)
  have hfs_nonY_ne0 : ∀ f ∈ fs_nonY, f ≠ 0 := fun f hf => (hfs_nonY_prime f hf).ne_zero
  have hprod_dvd_P : (∏ f ∈ fs_nonY, f) ∣ P := by
    have hsub : fs_nonY.val ≤ fs :=
      le_trans (Multiset.filter_le (fun f => ¬ (Polynomial.X ∣ f)) fs.toFinset.val) (Multiset.dedup_le fs)
    have hdiv_fs : (∏ f ∈ fs_nonY, f) ∣ fs.prod := by
      change (fs_nonY.val.map (fun f => f)).prod ∣ fs.prod
      rw [Multiset.map_id']
      exact Multiset.prod_dvd_prod_of_le hsub
    exact dvd_trans hdiv_fs hfs_assoc.dvd
  have hsum_degX : ∑ f ∈ fs_nonY, degX f < L := by
    rw [← degX_prod fs_nonY (fun f => f) hfs_nonY_ne0]
    exact lt_of_le_of_lt (degX_dvd_le hP0 hprod_dvd_P) hdegX
  have hsum_degY : ∑ f ∈ fs_nonY, degY f < K := by
    rw [← degY_prod fs_nonY (fun f => f) hfs_nonY_ne0]
    exact lt_of_le_of_lt (degY_dvd_le hP0 hprod_dvd_P) hdegY
  let x₁ : Fin R₁ × Fin S₁ → ℚ := fun p => (gridX k S p : ℚ)
  let y₁ : Fin R₁ × Fin S₁ → ℚ := fun p => (gridYParam a p : ℚ)
  let x₂ : Fin R₂ × Fin S₂ → ℚ := fun p => (gridX k S p : ℚ)
  let y₂ : Fin R₂ × Fin S₂ → ℚ := fun p => (gridYParam a p : ℚ)
  have hx₁_inj : Function.Injective x₁ := gridX_injective hk hcop hS₁
  have hx₂_inj : Function.Injective x₂ := gridX_injective hk hcop hS₂
  have hy₂_inj : Function.Injective y₂ := gridYParam_injective ha ha_odd
  have hcover : (Finset.univ : Finset (Fin R₁ × Fin S₁)) ⊆
      fs_nonY.biUnion (fun f => Finset.univ.filter (fun p₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)) := by
    intro p₁ _
    have hp₁_in : p₁.1.val < R ∧ p₁.2.val < S₀ := ⟨by omega, by omega⟩
    let p_big : Fin R × Fin S₀ := (⟨p₁.1.val, hp₁_in.1⟩, ⟨p₁.2.val, hp₁_in.2⟩)
    have hP_zero : bivarEval (x₁ p₁) (y₁ p₁) P = 0 := by
      simpa [x₁, y₁, p_big, gridX, gridYParam] using hvanish p_big
    obtain ⟨u, hu⟩ := hfs_assoc
    obtain ⟨c, hc0, huc⟩ := isUnit_bivar_iff.mp u.isUnit
    have hprod_zero : bivarEval (x₁ p₁) (y₁ p₁) fs.prod = 0 := by
      have hev := congrArg (bivarEval (x₁ p₁) (y₁ p₁)) hu
      rw [bivarEval_mul, huc, bivarEval_C, Polynomial.eval_C, hP_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_right hc0
    have hprod_map : (fs.map (bivarEvalHom (x₁ p₁) (y₁ p₁))).prod = 0 := by
      rw [← map_multiset_prod]; exact hprod_zero
    obtain ⟨f, hf_mem, hf_zero⟩ : ∃ f ∈ fs, bivarEval (x₁ p₁) (y₁ p₁) f = 0 := by
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod_map) with ⟨f, hf, hfeq⟩
      exact ⟨f, hf, hfeq⟩
    have hf_notY : ¬ (Polynomial.X ∣ f) := by
      intro hXdvd
      rcases hXdvd with ⟨q, hq⟩
      have hf_irr : Irreducible f := (hfs_prime f hf_mem).irreducible
      rcases hf_irr.isUnit_or_isUnit hq with huX | huq
      · have hXdeg : (Polynomial.X : Polynomial (Polynomial ℚ)).natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit huX
        simp at hXdeg
      · obtain ⟨cq, hcq0, rfl⟩ := isUnit_bivar_iff.mp huq
        rw [hq, bivarEval_mul, bivarEval_X, bivarEval_C, Polynomial.eval_C] at hf_zero
        exact mul_ne_zero (ne_of_gt (gridYParam_pos ha p₁)) hcq0 hf_zero
    refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hf_mem, hf_notY⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, hf_zero⟩
  have hper_f : ∀ f ∈ fs_nonY,
      (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).card ≤
        degX f * K + degY f * L := by
    intro f hf
    have hf_prime : Prime f := hfs_nonY_prime f hf
    have hf_irr : Irreducible f := hf_prime.irreducible
    have hf_notY : ¬ (Polynomial.X ∣ f) := (Finset.mem_filter.mp hf).2
    have hex_shift : ∃ p₂ : Fin R₂ × Fin S₂, ¬ (f ∣ bivarShift (x₂ p₂) (y₂ p₂) P) := by
      by_contra hall
      push Not at hall
      let g : Fin R₂ × Fin S₂ → Polynomial (Polynomial ℚ) :=
        fun p₂ => bivarShift (-x₂ p₂) (y₂ p₂)⁻¹ f
      have hg_prime : ∀ p₂ : Fin R₂ × Fin S₂, Prime (g p₂) := fun p₂ =>
        (MulEquiv.prime_iff
          (e := (bivarShiftEquiv (-x₂ p₂) (y₂ p₂)⁻¹ (inv_ne_zero (ne_of_gt (gridYParam_pos ha p₂)))).toMulEquiv)).mpr hf_prime
      have hg_dvd : ∀ p₂ : Fin R₂ × Fin S₂, g p₂ ∣ P := by
        intro p₂
        have hyne : y₂ p₂ ≠ 0 := ne_of_gt (gridYParam_pos ha p₂)
        have hd := map_dvd (bivarShift (-x₂ p₂) (y₂ p₂)⁻¹) (hall p₂)
        rw [bivarShift_comp, neg_add_cancel, inv_mul_cancel₀ hyne, bivarShift_zero_one] at hd
        exact hd
      have hg_pair : ∀ p₂ ∈ (Finset.univ : Finset (Fin R₂ × Fin S₂)),
          ∀ p₂' ∈ (Finset.univ : Finset (Fin R₂ × Fin S₂)),
          p₂ ≠ p₂' → ¬ Associated (g p₂) (g p₂') := by
        intro p₂ _ p₂' _ hne
        exact not_associated_bivarShift_inv hf_irr hf_notY
          (gridYParam_pos ha p₂) (gridYParam_pos ha p₂')
          (fun h => hne (hx₂_inj h)) (fun h => hne (hy₂_inj h))
      have hprod_g_dvd : (∏ p₂ : Fin R₂ × Fin S₂, g p₂) ∣ P :=
        prime_prod_dvd_of_pairwise_not_associated_p Finset.univ g P
          (fun p₂ _ => hg_prime p₂) hg_pair (fun p₂ _ => hg_dvd p₂)
      have hg_ne0 : ∀ p₂ ∈ (Finset.univ : Finset (Fin R₂ × Fin S₂)), g p₂ ≠ 0 :=
        fun p₂ _ => (hg_prime p₂).ne_zero
      have hg_degX : ∀ p₂ : Fin R₂ × Fin S₂, degX (g p₂) = degX f := fun p₂ =>
        degX_bivarShift (-x₂ p₂) (y₂ p₂)⁻¹ (inv_ne_zero (ne_of_gt (gridYParam_pos ha p₂))) f
      have hg_degY : ∀ p₂ : Fin R₂ × Fin S₂, degY (g p₂) = degY f := fun p₂ =>
        degY_bivarShift (-x₂ p₂) (y₂ p₂)⁻¹ (inv_ne_zero (ne_of_gt (gridYParam_pos ha p₂))) f
      rcases degX_or_degY_pos_of_not_isUnit hf_irr.ne_zero hf_irr.not_isUnit with hX1 | hY1
      · have hle := degX_dvd_le hP0 hprod_g_dvd
        rw [degX_prod Finset.univ g hg_ne0] at hle
        have hsum : ∑ p₂ : Fin R₂ × Fin S₂, degX (g p₂) = R₂ * S₂ * degX f := by simp [hg_degX]
        rw [hsum] at hle
        have h1 : R₂ * S₂ ≤ R₂ * S₂ * degX f := Nat.le_mul_of_pos_right _ hX1
        have h2 : L ≤ R₂ * S₂ := le_trans (le_max_left L K) hgrid₂
        omega
      · have hle := degY_dvd_le hP0 hprod_g_dvd
        rw [degY_prod Finset.univ g hg_ne0] at hle
        have hsum : ∑ p₂ : Fin R₂ × Fin S₂, degY (g p₂) = R₂ * S₂ * degY f := by simp [hg_degY]
        rw [hsum] at hle
        have h1 : R₂ * S₂ ≤ R₂ * S₂ * degY f := Nat.le_mul_of_pos_right _ hY1
        have h2 : K ≤ R₂ * S₂ := le_trans (le_max_right L K) hgrid₂
        omega
    obtain ⟨p₂, hndvd⟩ := hex_shift
    let Q := bivarShift (x₂ p₂) (y₂ p₂) P
    have hy₂_ne : y₂ p₂ ≠ 0 := ne_of_gt (gridYParam_pos ha p₂)
    have hQ_degX : degX Q < L := by rw [degX_bivarShift _ _ hy₂_ne]; exact hdegX
    have hQ_degY : degY Q < K := by rw [degY_bivarShift _ _ hy₂_ne]; exact hdegY
    have hQ_vanish : ∀ p₁ : Fin R₁ × Fin S₁, bivarEval (x₁ p₁) (y₁ p₁) Q = 0 := by
      intro p₁
      dsimp only [Q]
      rw [bivarEval_bivarShift]
      have hr_lt : p₁.1.val + p₂.1.val < R := by have := p₁.1.isLt; have := p₂.1.isLt; omega
      have hs_lt : p₁.2.val + p₂.2.val < S₀ := by have := p₁.2.isLt; have := p₂.2.isLt; omega
      let p_sum : Fin R × Fin S₀ := (⟨p₁.1.val + p₂.1.val, hr_lt⟩, ⟨p₁.2.val + p₂.2.val, hs_lt⟩)
      have hx_add : x₁ p₁ + x₂ p₂ = (gridX k S p_sum : ℚ) := by
        dsimp only [x₁, x₂, p_sum, gridX]; push_cast; ring
      have hy_mul : y₂ p₂ * y₁ p₁ = (gridYParam a p_sum : ℚ) := by
        dsimp only [y₁, y₂, p_sum, gridYParam]; push_cast; rw [pow_add, pow_add]; ring
      rw [hx_add, hy_mul]
      exact hvanish p_sum
    by_cases hfY : f.natDegree = 0
    · let h : Polynomial ℚ := f.coeff 0
      have hf_eq : f = C h := Polynomial.eq_C_of_natDegree_eq_zero hfY
      have hh_ne : h ≠ 0 := by intro h0; apply hf_irr.ne_zero; rw [hf_eq, h0, map_zero]
      have hsub_roots :
          (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).image x₁ ⊆
            h.roots.toFinset := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨p₁, hp₁, rfl⟩
        have hev := (Finset.mem_filter.mp hp₁).2
        rw [hf_eq, bivarEval_C] at hev
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hh_ne, Polynomial.IsRoot.def]
        exact hev
      have hcard_eq := Finset.card_image_of_injective
        (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)) hx₁_inj
      have hdeg_h : h.natDegree = degX f := by rw [hf_eq, degX_C]
      calc (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).card
          = ((Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).image x₁).card := hcard_eq.symm
        _ ≤ h.roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ h.roots.card := Multiset.toFinset_card_le _
        _ ≤ h.natDegree := Polynomial.card_roots' h
        _ = degX f := hdeg_h
        _ ≤ degX f * K + degY f * L := by
            have : degX f ≤ degX f * K := Nat.le_mul_of_pos_right _ hK
            omega
    · have hfY_pos : 0 < f.natDegree := Nat.pos_of_ne_zero hfY
      let Res := bivarResultant f Q
      have hRes_ne : Res ≠ 0 := bivarResultant_ne_zero_of_irreducible_not_dvd hf_irr hfY_pos hndvd
      have hsub_roots :
          (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).image x₁ ⊆
            Res.roots.toFinset := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨p₁, hp₁, rfl⟩
        have hf0 := (Finset.mem_filter.mp hp₁).2
        have hQ0 := hQ_vanish p₁
        have hRes0 : Res.eval (x₁ p₁) = 0 := bivarResultant_eval_eq_zero (Or.inl hfY) hf0 hQ0
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hRes_ne, Polynomial.IsRoot.def]
        exact hRes0
      have hcard_eq := Finset.card_image_of_injective
        (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)) hx₁_inj
      have hbez := natDegree_bivarResultant_le f Q
      calc (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).card
          = ((Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).image x₁).card := hcard_eq.symm
        _ ≤ Res.roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ Res.roots.card := Multiset.toFinset_card_le _
        _ ≤ Res.natDegree := Polynomial.card_roots' Res
        _ ≤ degX f * degY Q + degY f * degX Q := hbez
        _ ≤ degX f * K + degY f * L := by
            have h1 : degX f * degY Q ≤ degX f * K := Nat.mul_le_mul_left _ (le_of_lt hQ_degY)
            have h2 : degY f * degX Q ≤ degY f * L := Nat.mul_le_mul_left _ (le_of_lt hQ_degX)
            omega
  have htotal : R₁ * S₁ ≤ (∑ f ∈ fs_nonY, degX f) * K + (∑ f ∈ fs_nonY, degY f) * L := by
    calc R₁ * S₁ = (Finset.univ : Finset (Fin R₁ × Fin S₁)).card := by simp
      _ ≤ (fs_nonY.biUnion (fun f =>
            Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ f ∈ fs_nonY,
            (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ f ∈ fs_nonY, (degX f * K + degY f * L) := Finset.sum_le_sum hper_f
      _ = (∑ f ∈ fs_nonY, degX f) * K + (∑ f ∈ fs_nonY, degY f) * L := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
  have hstrict : (∑ f ∈ fs_nonY, degX f) * K + (∑ f ∈ fs_nonY, degY f) * L < 2 * K * L := by
    have h1 : (∑ f ∈ fs_nonY, degX f) * K + K ≤ L * K := by
      have : ∑ f ∈ fs_nonY, degX f + 1 ≤ L := hsum_degX
      nlinarith
    have h2 : (∑ f ∈ fs_nonY, degY f) * L + L ≤ K * L := by
      have : ∑ f ∈ fs_nonY, degY f + 1 ≤ K := hsum_degY
      nlinarith
    nlinarith
  omega

/-- Parameterized integer Schneider matrix with pair-indexed columns. -/
def schneiderMatrixPairParam (a k S L K R S₀ : ℕ) :
    Matrix (Fin R × Fin S₀) (Fin L × Fin K) ℤ :=
  fun p q => gridX k S p ^ q.1.val * gridYParam a p ^ q.2.val

/-- Parameterized integer Schneider matrix with `Fin (K * L)`-indexed columns. -/
def schneiderMatrixParam (a k S K L R S₀ : ℕ) :
    Matrix (Fin R × Fin S₀) (Fin (K * L)) ℤ :=
  fun p j => gridX k S p ^ (j.val % L) * gridYParam a p ^ (j.val / L)

theorem schneiderMatrixPairParam_mulVec_injective {a k S K L R S₀ R₁ R₂ S₁ S₂ : ℕ}
    (ha : 2 ≤ a) (ha_odd : a % 2 = 1)
    (hk : 2 ≤ k) (hS : 1 ≤ S) (hcop : Nat.Coprime S k)
    (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hR : R₁ + R₂ - 1 ≤ R) (hS₀ : S₁ + S₂ - 1 ≤ S₀)
    (hgrid₁ : 2 * K * L ≤ R₁ * S₁) (hgrid₂ : max L K ≤ R₂ * S₂)
    (hS₁ : S₁ ≤ k) (hS₂ : S₂ ≤ k) :
    Function.Injective ((schneiderMatrixPairParam a k S L K R S₀).map (Int.castRingHom ℚ)).mulVec := by
  classical
  let A_Q := (schneiderMatrixPairParam a k S L K R S₀).map (Int.castRingHom ℚ)
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  let P : Polynomial (Polynomial ℚ) :=
    ∑ q : Fin L × Fin K, C (C (v q) * X ^ q.1.val) * X ^ q.2.val
  have hdegX_P : degX P < L := by
    have hle : degX P ≤ L - 1 := by
      apply degX_sum_le
      intro q _
      rw [degX_le_iff]
      intro j
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_X_pow]
        have := q.1.isLt; omega
      · simp
    omega
  have hdegY_P : degY P < K := by
    have hle : degY P ≤ K - 1 := by
      unfold degY
      apply natDegree_sum_le_of_le_p
      intro q _
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [Polynomial.natDegree_X_pow]
      have := q.2.isLt; omega
    omega
  have hvanish : ∀ p : Fin R × Fin S₀, bivarEval (gridX k S p : ℚ) (gridYParam a p : ℚ) P = 0 := by
    intro p
    have hvp := congrFun hv p
    rw [Matrix.mulVec, dotProduct] at hvp
    have hev : bivarEval (gridX k S p : ℚ) (gridYParam a p : ℚ) P =
        ∑ q : Fin L × Fin K, A_Q p q * v q := by
      dsimp only [P]
      rw [bivarEval, map_sum]
      apply Finset.sum_congr rfl
      intro q _
      change bivarEval (gridX k S p : ℚ) (gridYParam a p : ℚ)
          (C (C (v q) * X ^ q.1.val) * X ^ q.2.val) = A_Q p q * v q
      simp only [bivarEval_mul, bivarEval_pow, bivarEval_C, bivarEval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        A_Q, schneiderMatrixPairParam, Matrix.map_apply, eq_intCast, Int.cast_mul, Int.cast_pow]
      ring
    rw [hev]
    exact hvp
  have hP0 : P = 0 :=
    schneider_zero_estimate_param ha ha_odd hk hS hcop hK hL hR hS₀ hgrid₁ hgrid₂ hS₁ hS₂ hdegX_P hdegY_P hvanish
  funext q₀
  have hcoeff0 : ((P.coeff q₀.2.val).coeff q₀.1.val) = 0 := by rw [hP0]; simp
  have hcoeff_val : ((P.coeff q₀.2.val).coeff q₀.1.val) = v q₀ := by
    dsimp only [P]
    rw [coeff_finset_sum_p, coeff_finset_sum_p]
    rw [Finset.sum_eq_single q₀]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp
    · intro q _ hqne
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h2
      · rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h1
        · exfalso; exact hqne (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
        · rfl
      · simp
    · intro hnot; exact absurd (Finset.mem_univ q₀) hnot
  rw [← hcoeff_val, hcoeff0]
  rfl

/-- Parameterized real determinant lower bound `1 ≤ |Δ|` for ANY odd `a ≥ 3`. -/
theorem schneider_exists_real_det_ge_one_param {a k S K L R S₀ R₁ R₂ S₁ S₂ : ℕ}
    (ha : 2 ≤ a) (ha_odd : a % 2 = 1)
    (hk : 2 ≤ k) (hS : 1 ≤ S) (hcop : Nat.Coprime S k)
    (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hR : R₁ + R₂ - 1 ≤ R) (hS₀ : S₁ + S₂ - 1 ≤ S₀)
    (hgrid₁ : 2 * K * L ≤ R₁ * S₁) (hgrid₂ : max L K ≤ R₂ * S₂)
    (hS₁ : S₁ ≤ k) (hS₂ : S₂ ≤ k) :
    ∃ sel : Fin (K * L) → Fin R × Fin S₀,
      Function.Injective sel ∧
      (1 : ℝ) ≤ |((Matrix.det (fun i j : Fin (K * L) =>
        schneiderMatrixParam a k S K L R S₀ (sel i) j) : ℤ) : ℝ)| := by
  have hinj := schneiderMatrixPairParam_mulVec_injective ha ha_odd hk hS hcop hK hL hR hS₀ hgrid₁ hgrid₂ hS₁ hS₂
  obtain ⟨selP, hselP_inj, hdet_Q⟩ := exists_submatrix_det_ne_zero_of_mulVec_injective _ hinj
  have hdetP : Matrix.det (fun i j : Fin L × Fin K => schneiderMatrixPairParam a k S L K R S₀ (selP i) j) ≠ 0 := by
    intro hdet_Z
    apply hdet_Q
    let M : Matrix (Fin L × Fin K) (Fin L × Fin K) ℤ :=
      fun i j => schneiderMatrixPairParam a k S L K R S₀ (selP i) j
    have hsub_map :
        ((schneiderMatrixPairParam a k S L K R S₀).map (Int.castRingHom ℚ)).submatrix selP id =
          (Int.castRingHom ℚ).mapMatrix M := by
      ext i j; rfl
    rw [hsub_map, ← RingHom.map_det]
    change (Int.castRingHom ℚ) M.det = 0
    rw [hdet_Z, map_zero]
  let e : Fin (K * L) ≃ Fin L × Fin K :=
    { toFun := fun j =>
        (⟨j.val % L, Nat.mod_lt j.val hL⟩,
         ⟨j.val / L, (Nat.div_lt_iff_lt_mul hL).mpr j.isLt⟩)
      invFun := fun q =>
        ⟨q.2.val * L + q.1.val, by
          have h1 : q.2.val + 1 ≤ K := q.2.isLt
          have h2 : q.1.val < L := q.1.isLt
          nlinarith⟩
      left_inv := fun j => by
        apply Fin.ext
        dsimp only
        have := Nat.div_add_mod j.val L
        linarith [mul_comm L (j.val / L)]
      right_inv := fun q => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.1.isLt]
        · rw [mul_comm q.2.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt q.1.isLt, add_zero] }
  have hdetKL : Matrix.det (fun i j : Fin (K * L) => schneiderMatrixParam a k S K L R S₀ (selP (e i)) j) ≠ 0 := by
    have hsub :
        (fun i j : Fin (K * L) => schneiderMatrixParam a k S K L R S₀ (selP (e i)) j) =
          (Matrix.of (fun i j : Fin L × Fin K => schneiderMatrixPairParam a k S L K R S₀ (selP i) j)).submatrix e e := by
      ext i j; rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact hdetP
  refine ⟨fun i => selP (e i), hselP_inj.comp e.injective, ?_⟩
  have hZ : (1 : ℤ) ≤ |Matrix.det (fun i j : Fin (K * L) =>
      schneiderMatrixParam a k S K L R S₀ (selP (e i)) j)| := Int.one_le_abs hdetKL
  exact_mod_cast hZ

end ParameterizedZeroEstimate

/-! ### 1.3 Parameterized Two-Sided `RealInterpDet(a)` & Uniform Route-C Theorem (`∀` odd `a ≥ 3`) -/

section ParameterizedRouteC

/-- Parameterized real Schneider evaluation matrix for arbitrary base `a : ℕ`. -/
noncomputable def schneiderRealMatrixParam (a k S K L : ℕ) (pts : Fin (K * L) → ℕ × ℕ) :
    Matrix (Fin (K * L)) (Fin (K * L)) ℝ :=
  Matrix.of fun i j =>
    let p := finProdFinEquiv.symm j
    (((pts i).1 * k + (pts i).2 * S : ℕ) : ℝ) ^ p.2.1 *
      ((2 : ℝ) ^ (pts i).1 * (a : ℝ) ^ (pts i).2) ^ p.1.1

/-- Parameterized centered perturbed matrix `B` for arbitrary base `a : ℕ`. -/
noncomputable def schneiderPerturbedCenteredMatrixParam (a k S K L : ℕ)
    (pts : Fin (K * L) → ℕ × ℕ) (t : Fin (K * L) → ℝ) :
    Matrix (Fin (K * L)) (Fin (K * L)) ℝ :=
  Matrix.of fun i j =>
    let p := finProdFinEquiv.symm j
    let Λ : ℝ := (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)
    (t i) ^ p.2.1 * Real.exp ((p.1.1 : ℝ) * Real.log 2 * t i) *
      Real.exp (-((p.1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) * Λ))

private theorem sum_fin_range_eq_p (M : ℕ) :
    (∑ i : Fin M, i.1) = M * (M - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => n) M]
  have h := Finset.sum_range_id_mul_two M
  omega

private theorem sum_finProd_fst_p (K L : ℕ) :
    (∑ j : Fin (K * L), (finProdFinEquiv.symm j).1.1) = L * (K * (K - 1) / 2) := by
  rw [Fintype.sum_equiv (finProdFinEquiv.symm) _ (fun p : Fin K × Fin L => p.1.1) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Finset.mul_sum, sum_fin_range_eq_p K]

private theorem sum_finProd_snd_p (K L : ℕ) :
    (∑ j : Fin (K * L), (finProdFinEquiv.symm j).2.1) = K * (L * (L - 1) / 2) := by
  rw [Fintype.sum_equiv (finProdFinEquiv.symm) _ (fun p : Fin K × Fin L => p.2.1) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [sum_fin_range_eq_p L, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact column-shift determinant identity for arbitrary positive base `a`. -/
theorem schneiderRealMatrixParam_det_eq {a k S K L : ℕ} (ha : 0 < a) (hk : 0 < k) (X : ℝ)
    (pts : Fin (K * L) → ℕ × ℕ) :
    let t : Fin (K * L) → ℝ := fun i =>
      ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2
    (schneiderRealMatrixParam a k S K L pts).det =
      (k : ℝ) ^ (K * (L * (L - 1) / 2)) *
        Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (schneiderPerturbedCenteredMatrixParam a k S K L pts t).det := by
  intro t
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  let U : Matrix (Fin (K * L)) (Fin (K * L)) ℝ :=
    Matrix.of fun u v =>
      let pa := finProdFinEquiv.symm u
      let pb := finProdFinEquiv.symm v
      if pa.1 = pb.1 ∧ pa.2.1 ≤ pb.2.1 then
        (k : ℝ) ^ pb.2.1 * Real.exp ((pb.1.1 : ℝ) * Real.log 2 * (X / 2)) *
          ((pb.2.1.choose pa.2.1 : ℝ) * (X / 2) ^ (pb.2.1 - pa.2.1))
      else 0
  have hmul : schneiderRealMatrixParam a k S K L pts =
      schneiderPerturbedCenteredMatrixParam a k S K L pts t * U := by
    ext i j
    simp only [Matrix.mul_apply, schneiderRealMatrixParam, schneiderPerturbedCenteredMatrixParam, U,
      Matrix.of_apply]
    set pj := finProdFinEquiv.symm j
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Fintype.sum_equiv (finProdFinEquiv.symm) _ (fun pa : Fin K × Fin L =>
      (t i ^ pa.2.1 * Real.exp ((pa.1.1 : ℝ) * Real.log 2 * t i) *
        Real.exp (-((pa.1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) *
          ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ))))) *
      (if pa.1 = pj.1 ∧ pa.2.1 ≤ pj.2.1 then
        (k : ℝ) ^ pj.2.1 * Real.exp ((pj.1.1 : ℝ) * Real.log 2 * (X / 2)) *
          ((pj.2.1.choose pa.2.1 : ℝ) * (X / 2) ^ (pj.2.1 - pa.2.1))
      else 0)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single pj.1]
    · have hexp_eq :
          Real.exp ((pj.1.1 : ℝ) * Real.log 2 * t i) *
            Real.exp (-((pj.1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) *
              ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)))) *
            Real.exp ((pj.1.1 : ℝ) * Real.log 2 * (X / 2)) =
          ((2 : ℝ) ^ (pts i).1 * (a : ℝ) ^ (pts i).2) ^ pj.1.1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have harg :
            (pj.1.1 : ℝ) * Real.log 2 * t i +
              -((pj.1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) *
                ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ))) +
              (pj.1.1 : ℝ) * Real.log 2 * (X / 2) =
            (pj.1.1 : ℝ) * (((pts i).1 : ℝ) * Real.log 2 + ((pts i).2 : ℝ) * Real.log (a : ℝ)) := by
          dsimp only [t]
          field_simp
          ring
        rw [harg, Real.exp_nat_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log haR]
      have hbinom :
          (∑ u : Fin L,
            (if u.1 ≤ pj.2.1 then t i ^ u.1 * ((pj.2.1.choose u.1 : ℝ) * (X / 2) ^ (pj.2.1 - u.1))
             else 0)) =
          (t i + X / 2) ^ pj.2.1 := by
        rw [add_pow]
        rw [Fin.sum_univ_eq_sum_range (fun u =>
          if u ≤ pj.2.1 then t i ^ u * ((pj.2.1.choose u : ℝ) * (X / 2) ^ (pj.2.1 - u)) else 0) L]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : pj.2.1 + 1 ≤ L))]
        · apply Finset.sum_congr rfl
          intro u hu
          have hle : u ≤ pj.2.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
          simp only [hle, ite_true]; ring
        · intro u _ hnot
          have hgt : ¬ u ≤ pj.2.1 := by simp only [Finset.mem_range, not_lt] at hnot; omega
          simp only [hgt, ite_false]
      have hfactor :
          (∑ u : Fin L,
            (t i ^ u.1 * Real.exp ((pj.1.1 : ℝ) * Real.log 2 * t i) *
              Real.exp (-((pj.1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) *
                ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ))))) *
            (if pj.1 = pj.1 ∧ u.1 ≤ pj.2.1 then
              (k : ℝ) ^ pj.2.1 * Real.exp ((pj.1.1 : ℝ) * Real.log 2 * (X / 2)) *
                ((pj.2.1.choose u.1 : ℝ) * (X / 2) ^ (pj.2.1 - u.1))
            else 0)) =
          ((k : ℝ) ^ pj.2.1 *
            (Real.exp ((pj.1.1 : ℝ) * Real.log 2 * t i) *
              Real.exp (-((pj.1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) *
                ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)))) *
              Real.exp ((pj.1.1 : ℝ) * Real.log 2 * (X / 2)))) *
          ∑ u : Fin L,
            (if u.1 ≤ pj.2.1 then t i ^ u.1 * ((pj.2.1.choose u.1 : ℝ) * (X / 2) ^ (pj.2.1 - u.1))
             else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        by_cases hle : u.1 ≤ pj.2.1
        · simp only [true_and, hle, ite_true]; ring
        · simp only [true_and, hle, ite_false, mul_zero]
      rw [hfactor, hexp_eq, hbinom]
      have hlin : (k : ℝ) * (t i + X / 2) = (((pts i).1 * k + (pts i).2 * S : ℕ) : ℝ) := by
        dsimp only [t]; push_cast; field_simp; ring
      calc (((pts i).1 * k + (pts i).2 * S : ℕ) : ℝ) ^ pj.2.1 *
            ((2 : ℝ) ^ (pts i).1 * (a : ℝ) ^ (pts i).2) ^ pj.1.1
          = ((k : ℝ) * (t i + X / 2)) ^ pj.2.1 *
              ((2 : ℝ) ^ (pts i).1 * (a : ℝ) ^ (pts i).2) ^ pj.1.1 := by rw [hlin]
        _ = (k : ℝ) ^ pj.2.1 * ((2 : ℝ) ^ (pts i).1 * (a : ℝ) ^ (pts i).2) ^ pj.1.1 *
              (t i + X / 2) ^ pj.2.1 := by rw [mul_pow]; ring
    · intro c _ hc
      apply Finset.sum_eq_zero; intro u _; simp only [hc, false_and, ite_false, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hU_tri : U.IsUpperTriangular := by
    intro u v hlt
    simp only [U, Matrix.of_apply]
    have hnot : ¬ ((finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1 ∧
        (finProdFinEquiv.symm u).2.1 ≤ (finProdFinEquiv.symm v).2.1) := by
      rintro ⟨h1, h2⟩
      have hu_val : u.1 = (finProdFinEquiv.symm u).1.1 * L + (finProdFinEquiv.symm u).2.1 := by
        set p := finProdFinEquiv.symm u
        have h1' : finProdFinEquiv p = u := finProdFinEquiv.apply_symm_apply u
        have h2' : (finProdFinEquiv p).1 = p.2.1 + L * p.1.1 := rfl
        have h3' : (finProdFinEquiv p).1 = u.1 := congrArg Fin.val h1'
        linarith
      have hv_val : v.1 = (finProdFinEquiv.symm v).1.1 * L + (finProdFinEquiv.symm v).2.1 := by
        set p := finProdFinEquiv.symm v
        have h1' : finProdFinEquiv p = v := finProdFinEquiv.apply_symm_apply v
        have h2' : (finProdFinEquiv p).1 = p.2.1 + L * p.1.1 := rfl
        have h3' : (finProdFinEquiv p).1 = v.1 := congrArg Fin.val h1'
        linarith
      have hvu : v.1 < u.1 := hlt
      rw [h1] at hu_val
      omega
    simp only [hnot, ite_false]
  have hU_det : U.det =
      (k : ℝ) ^ (K * (L * (L - 1) / 2)) *
        Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    have hdiag : ∀ j : Fin (K * L), U j j =
        (k : ℝ) ^ (finProdFinEquiv.symm j).2.1 *
          Real.exp (((finProdFinEquiv.symm j).1.1 : ℝ) * Real.log 2 * (X / 2)) := by
      intro j
      simp only [U, Matrix.of_apply, le_refl, and_self, ite_true, Nat.choose_self, Nat.sub_self,
        pow_zero, Nat.cast_one, mul_one]
    rw [Finset.prod_congr rfl (fun j _ => hdiag j), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, sum_finProd_snd_p K L, ← Real.exp_sum]
    congr 2
    have hsum_exp :
        (∑ j : Fin (K * L), ((finProdFinEquiv.symm j).1.1 : ℝ) * Real.log 2 * (X / 2)) =
        (X / 2) * Real.log 2 * ((∑ j : Fin (K * L), (finProdFinEquiv.symm j).1.1 : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hsum_exp, sum_finProd_fst_p K L]
  rw [hmul, Matrix.det_mul, hU_det]
  ring

private theorem exp_le_two_of_le_half {w : ℝ} (hw : w ≤ 1 / 2) : Real.exp w ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
  have hpos : (0 : ℝ) < Real.exp w := Real.exp_pos w
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

private theorem abs_exp_sub_one_le_two_mul {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |Real.exp w - 1| ≤ 2 * |w| := by
  have hbounds := abs_le.mp hw
  by_cases hw0 : 0 ≤ w
  · have hge1 : 1 ≤ Real.exp w := Real.one_le_exp hw0
    have hle2 : Real.exp w ≤ 2 := exp_le_two_of_le_half hbounds.2
    have h1 : 1 - w ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos w))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hw0]
    nlinarith
  · have hw_neg : w ≤ 0 := le_of_not_ge hw0
    have hle1 : Real.exp w ≤ 1 := Real.exp_le_one_iff.mpr hw_neg
    have h1 : w + 1 ≤ Real.exp w := Real.add_one_le_exp w
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hw_neg]
    linarith

/-- **Two-Sided Parameterized Schneider Determinant Upper Bound (`∀ a > 0`)**:
handles BOTH signs of `Λ = S * log 2 - k * log a` simultaneously whenever
`((K - 1) * S₀ / k) * |Λ| ≤ 1 / 2`. -/
theorem schneider_det_abs_le_param {a k S K L S₀ : ℕ}
    (ha : 0 < a) (hk : 0 < k) (hK : 1 ≤ K) (hL : 1 ≤ L)
    {X : ℝ} (hX : 0 < X)
    (pts : Fin (K * L) → ℕ × ℕ)
    (hS₀ : ∀ i, (pts i).2 ≤ S₀)
    (hε_half : ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) *
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)| ≤ 1 / 2)
    (ht_inj : Function.Injective (fun i : Fin (K * L) =>
      ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2))
    (ht_bnd : ∀ i : Fin (K * L),
      |((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2| ≤ X / 2) :
    let M := K * L
    let α := ((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4
    let Λ := (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)
    |(schneiderRealMatrixParam a k S K L pts).det| ≤
      (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
        (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (∏ i : Fin M, rowMax α L i.1) +
      (2 : ℝ) ^ M * (M : ℝ) * Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * |Λ|) := by
  intro M α Λ
  let t : Fin M → ℝ := fun i =>
    ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2
  let P : ℝ :=
    (k : ℝ) ^ (K * (L * (L - 1) / 2)) *
      Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ))
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  let B := schneiderPerturbedCenteredMatrixParam a k S K L pts t
  let B₀ := schneiderCenteredMatrix K L t
  have hdetA : (schneiderRealMatrixParam a k S K L pts).det = P * B.det :=
    schneiderRealMatrixParam_det_eq ha hk X pts
  have htri : |(schneiderRealMatrixParam a k S K L pts).det| ≤ P * |B₀.det| + P * |B.det - B₀.det| := by
    rw [hdetA, abs_mul, abs_of_pos hP_pos, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hP_pos)
    have : B.det = B₀.det + (B.det - B₀.det) := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  have hpart1 : P * |B₀.det| ≤
      (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
        (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (∏ i : Fin M, rowMax α L i.1) := by
    have hb0 := schneider_centered_det_bound hK hL hX t ht_inj ht_bnd
    have hmul := mul_le_mul_of_nonneg_left hb0 (le_of_lt hP_pos)
    have hpow_comb : (k : ℝ) ^ (K * (L * (L - 1) / 2)) *
        (3 * X / 4) ^ (K * (L * (L - 1) / 2)) =
        (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) := by
      rw [← mul_pow]; congr 1; ring
    have hexp_comb :
        Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
          Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) =
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc P * |B₀.det| ≤ _ := hmul
      _ = (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
            ((k : ℝ) ^ (K * (L * (L - 1) / 2)) * (3 * X / 4) ^ (K * (L * (L - 1) / 2))) *
            (Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
              Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ))) *
            (∏ i : Fin M, rowMax α L i.1) := by dsimp only [P]; ring
      _ = _ := by rw [hpow_comb, hexp_comb]
  let C₀ : Fin M → ℝ := fun j =>
    let p := finProdFinEquiv.symm j
    (X / 2) ^ p.2.1 * Real.exp ((p.1.1 : ℝ) * Real.log 2 * (X / 2))
  let C : Fin M → ℝ := fun j => 2 * C₀ j
  let ε : ℝ := ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * |Λ|
  have hC₀_nn : ∀ j, 0 ≤ C₀ j := fun j => by dsimp only [C₀]; positivity
  have hC_nn : ∀ j, 0 ≤ C j := fun j => by dsimp only [C]; linarith [hC₀_nn j]
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
  have hB₀_C₀ : ∀ i j : Fin M, |B₀ i j| ≤ C₀ j := by
    intro i j
    simp only [B₀, schneiderCenteredMatrix, C₀, Matrix.of_apply, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)]
    have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
    apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ht_bnd i) _)
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (abs_le.mp (ht_bnd i)).2 (by positivity)
    · exact le_of_lt (Real.exp_pos _)
    · positivity
  have hB₀_bnd : ∀ i j : Fin M, |B₀ i j| ≤ C j := fun i j => by
    dsimp only [C]; linarith [hB₀_C₀ i j, hC₀_nn j]
  have hz_abs_le : ∀ (i j : Fin M),
      |-(((finProdFinEquiv.symm j).1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) * Λ)| ≤ ε := by
    intro i j
    rw [abs_neg, abs_mul, abs_div, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _)]
    dsimp only [ε]
    have hp1 : ((finProdFinEquiv.symm j).1.1 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := (finProdFinEquiv.symm j).1.2; omega :
        (finProdFinEquiv.symm j).1.1 ≤ K - 1)
    have hs : ((pts i).2 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀ i
    have hmul1 : ((finProdFinEquiv.symm j).1.1 : ℝ) * ((pts i).2 : ℝ) ≤
        ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) :=
      mul_le_mul hp1 hs (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul1 (Nat.cast_nonneg k)) (abs_nonneg _)
  have hB_bnd : ∀ i j : Fin M, |B i j| ≤ C j := by
    intro i j
    set w : ℝ := -(((finProdFinEquiv.symm j).1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) * Λ)
    have heq : B i j = B₀ i j * Real.exp w := rfl
    rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hw_le : w ≤ 1 / 2 := le_trans (le_abs_self w) (le_trans (hz_abs_le i j) hε_half)
    have hexp2 : Real.exp w ≤ 2 := exp_le_two_of_le_half hw_le
    calc |B₀ i j| * Real.exp w ≤ C₀ j * 2 := mul_le_mul (hB₀_C₀ i j) hexp2 (le_of_lt (Real.exp_pos _)) (hC₀_nn j)
      _ = C j := by dsimp only [C]; ring
  have hdiff_bnd : ∀ i j : Fin M, |B i j - B₀ i j| ≤ ε * C j := by
    intro i j
    set w : ℝ := -(((finProdFinEquiv.symm j).1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) * Λ)
    have heq : B i j - B₀ i j = B₀ i j * (Real.exp w - 1) := by
      change B₀ i j * Real.exp w - B₀ i j = _; ring
    rw [heq, abs_mul]
    have hw_abs : |w| ≤ ε := hz_abs_le i j
    have hdiff_w : |Real.exp w - 1| ≤ 2 * |w| := abs_exp_sub_one_le_two_mul (le_trans hw_abs hε_half)
    calc |B₀ i j| * |Real.exp w - 1|
        ≤ C₀ j * (2 * |w|) := mul_le_mul (hB₀_C₀ i j) hdiff_w (abs_nonneg _) (hC₀_nn j)
      _ = |w| * C j := by dsimp only [C]; ring
      _ ≤ ε * C j := mul_le_mul_of_nonneg_right hw_abs (hC_nn j)
  have hpert_B := abs_det_sub_le_of_col_perturbation B B₀ C ε hC_nn hε_nn hB_bnd hB₀_bnd hdiff_bnd
  have hC_prod : (∏ j : Fin M, C j) =
      (2 : ℝ) ^ M * (X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) := by
    dsimp only [C, C₀]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_finProd_snd_p K L, ← Real.exp_sum,
      mul_assoc]
    congr 3
    have hsum :
        (∑ j : Fin M, ((finProdFinEquiv.symm j).1.1 : ℝ) * Real.log 2 * (X / 2)) =
        (X / 2) * Real.log 2 * ((∑ j : Fin M, (finProdFinEquiv.symm j).1.1 : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hsum, sum_finProd_fst_p K L]
  have hpart2 : P * |B.det - B₀.det| ≤
      (2 : ℝ) ^ M * (M : ℝ) * Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * ε := by
    have hmul := mul_le_mul_of_nonneg_left hpert_B (le_of_lt hP_pos)
    rw [hC_prod] at hmul
    have hpow_comb : (k : ℝ) ^ (K * (L * (L - 1) / 2)) *
        (X / 2) ^ (K * (L * (L - 1) / 2)) =
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) := by
      rw [← mul_pow]; congr 1; ring
    have hexp_comb :
        Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
          Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) =
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc P * |B.det - B₀.det| ≤ _ := hmul
      _ = (2 : ℝ) ^ M * (M : ℝ) * Real.sqrt (M : ℝ) ^ M *
            ((k : ℝ) ^ (K * (L * (L - 1) / 2)) * (X / 2) ^ (K * (L * (L - 1) / 2))) *
            (Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
              Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ))) * ε := by
        dsimp only [P]; ring
      _ = _ := by rw [hpow_comb, hexp_comb]
  exact le_trans htri (add_le_add hpart1 hpart2)

/-! #### Elementary Numeric & 3-Piece `rowMax` Bounds for Parameterized Route-C -/

private theorem p_log2_gt_69314 : (69314 : ℝ) / 100000 < Real.log 2 := by
  have h := log2_gt_lo; unfold log2NumLo at h; linarith

private theorem p_log2_lt_69315 : Real.log 2 < (69315 : ℝ) / 100000 := by
  have h := log2_lt_hi; unfold log2NumHi at h; linarith

private theorem p_exp_one_gt_27182 : (27182 : ℝ) / 10000 < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private theorem p_exp_one_lt_27183 : Real.exp 1 < (27183 : ℝ) / 10000 := by
  linarith [Real.exp_one_lt_d9]

private theorem p_exp_neg_one_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem p_real_prod_le_prod_fin {M : ℕ} {f g : Fin M → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    ∏ i : Fin M, f i ≤ ∏ i : Fin M, g i := by
  suffices h : ∀ s : Finset (Fin M), ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact mul_le_mul (hfg x) ih (Finset.prod_nonneg (fun i _ => hf i)) (le_trans (hf x) (hfg x))

private theorem p_pow_div_factorial_le_exp {A : ℝ} (hA : 0 ≤ A) (m : ℕ) :
    A ^ m / (m.factorial : ℝ) ≤ Real.exp A := by
  have hsum := Real.sum_le_exp_of_nonneg hA (m + 1)
  have hsingle : A ^ m / (m.factorial : ℝ) ≤
      ∑ j ∈ Finset.range (m + 1), A ^ j / (j.factorial : ℝ) :=
    Finset.single_le_sum (f := fun j => A ^ j / (j.factorial : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  exact le_trans hsingle hsum

private theorem p_pow_div_factorial_le_stirling {A : ℝ} (hA : 0 ≤ A) {m : ℕ} (hm : 1 ≤ m) :
    A ^ m / (m.factorial : ℝ) ≤ (Real.exp 1 * A / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hself : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    p_pow_div_factorial_le_exp (le_of_lt hm_pos) m
  rw [show Real.exp (m : ℝ) = (Real.exp 1) ^ m by rw [← Real.exp_nat_mul, mul_one]] at hself
  have hmul := mul_le_mul_of_nonneg_left hself (by positivity : 0 ≤ (A / (m : ℝ)) ^ m)
  have hlhs : (A / (m : ℝ)) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) = A ^ m / (m.factorial : ℝ) := by
    rw [div_pow]; have hmp : (m : ℝ) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hm_pos); field_simp [hmp]
  have hrhs : (A / (m : ℝ)) ^ m * (Real.exp 1) ^ m = (Real.exp 1 * A / (m : ℝ)) ^ m := by
    rw [← mul_pow]; congr 1; ring
  rw [hlhs, hrhs] at hmul; exact hmul

private theorem p_two_mul_sum_Ico_id {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) :
    2 * ∑ d ∈ Finset.Ico N₁ N₂, d = N₂ * (N₂ - 1) - N₁ * (N₁ - 1) := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun d : ℕ => d) hle
  have h1 := Finset.sum_range_id_mul_two N₁
  have h2 := Finset.sum_range_id_mul_two N₂
  omega

private theorem p_exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos x))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hstep := mul_le_mul_of_nonneg_left hmul (le_of_lt (inv_pos.mpr hpos))
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul, mul_one] at hstep
  exact hstep

private theorem p_cut_mid_le_exp :
    Real.exp 1 * (69315 / 10000 : ℝ) / 55 ≤ Real.exp (-(106 / 100 : ℝ)) := by
  have h206 : Real.exp (206 / 100 : ℝ) ≤ 550000 / 69315 := by
    have hsplit : (206 / 100 : ℝ) = (1 + 1) + (6 / 100) := by norm_num
    rw [hsplit, Real.exp_add, Real.exp_add]
    have he1 : Real.exp 1 ≤ 27183 / 10000 := le_of_lt p_exp_one_lt_27183
    have h06 : Real.exp (6 / 100 : ℝ) ≤ 100 / 94 := by
      have := p_exp_le_inv_one_sub (by norm_num : (6 / 100 : ℝ) < 1)
      norm_num at this ⊢; exact this
    have h12 : Real.exp 1 * Real.exp 1 ≤ (27183 / 10000 : ℝ) * (27183 / 10000 : ℝ) :=
      mul_le_mul he1 he1 (le_of_lt (Real.exp_pos _)) (by norm_num)
    have h123 := mul_le_mul h12 h06 (le_of_lt (Real.exp_pos _)) (by norm_num)
    exact le_trans h123 (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left h206 (by norm_num : (0 : ℝ) ≤ 69315 / 550000)
  rw [show (69315 / 550000 : ℝ) * (550000 / 69315 : ℝ) = 1 by norm_num] at hmul
  have hpos : (0 : ℝ) < Real.exp (106 / 100 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg]
  have hmul2 : Real.exp 1 * (69315 / 10000 : ℝ) / 55 * Real.exp (106 / 100 : ℝ) ≤ 1 := by
    calc Real.exp 1 * (69315 / 10000 : ℝ) / 55 * Real.exp (106 / 100 : ℝ)
        = (69315 / 550000 : ℝ) * (Real.exp 1 * Real.exp (106 / 100 : ℝ)) := by ring
      _ = (69315 / 550000 : ℝ) * Real.exp (1 + 106 / 100) := by rw [← Real.exp_add]
      _ = (69315 / 550000 : ℝ) * Real.exp (206 / 100) := by norm_num
      _ ≤ 1 := hmul
  have hstep := mul_le_mul_of_nonneg_right hmul2 (le_of_lt (inv_pos.mpr hpos))
  rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), mul_one, one_mul] at hstep
  exact hstep

private theorem p_cut_hi_le_exp :
    Real.exp 1 * (69315 / 10000 : ℝ) / 100 ≤ Real.exp (-(165 / 100 : ℝ)) := by
  have he_half : Real.exp (1 / 2 : ℝ) ≤ 16488 / 10000 := by
    by_contra hlt
    push Not at hlt
    have hsq : (16488 / 10000 : ℝ) ^ 2 < (Real.exp (1 / 2 : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h2] at hsq
    have := p_exp_one_lt_27183
    norm_num at hsq; linarith
  have h265 : Real.exp (265 / 100 : ℝ) ≤ 1000000 / 69315 := by
    have hsplit : (265 / 100 : ℝ) = (1 + 1) + (1 / 2) + (15 / 100) := by norm_num
    rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_add]
    have he1 : Real.exp 1 ≤ 27183 / 10000 := le_of_lt p_exp_one_lt_27183
    have h15 : Real.exp (15 / 100 : ℝ) ≤ 100 / 85 := by
      have := p_exp_le_inv_one_sub (by norm_num : (15 / 100 : ℝ) < 1)
      norm_num at this ⊢; exact this
    have h12 := mul_le_mul he1 he1 (le_of_lt (Real.exp_pos _)) (by norm_num)
    have h123 := mul_le_mul h12 he_half (le_of_lt (Real.exp_pos _)) (by norm_num)
    have h1234 := mul_le_mul h123 h15 (le_of_lt (Real.exp_pos _)) (by norm_num)
    exact le_trans h1234 (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left h265 (by norm_num : (0 : ℝ) ≤ 69315 / 1000000)
  rw [show (69315 / 1000000 : ℝ) * (1000000 / 69315 : ℝ) = 1 by norm_num] at hmul
  have hpos : (0 : ℝ) < Real.exp (165 / 100 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg]
  have hmul2 : Real.exp 1 * (69315 / 10000 : ℝ) / 100 * Real.exp (165 / 100 : ℝ) ≤ 1 := by
    calc Real.exp 1 * (69315 / 10000 : ℝ) / 100 * Real.exp (165 / 100 : ℝ)
        = (69315 / 1000000 : ℝ) * (Real.exp 1 * Real.exp (165 / 100 : ℝ)) := by ring
      _ = (69315 / 1000000 : ℝ) * Real.exp (1 + 165 / 100) := by rw [← Real.exp_add]
      _ = (69315 / 1000000 : ℝ) * Real.exp (265 / 100) := by norm_num
      _ ≤ 1 := hmul
  have hstep := mul_le_mul_of_nonneg_right hmul2 (le_of_lt (inv_pos.mpr hpos))
  rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), mul_one, one_mul] at hstep
  exact hstep

private theorem p_poly5_le_two_pow_sub_one :
    ∀ K : ℕ, 46 ≤ K → 2134 * K ^ 5 ≤ 2 ^ (K - 1) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpow : (n + 1) ^ 5 ≤ 2 * n ^ 5 := by
      have hn2 : 46 * n ≤ n ^ 2 := by nlinarith
      have hn3 : 46 * n ^ 2 ≤ n ^ 3 := by nlinarith
      have hn4 : 46 * n ^ 3 ≤ n ^ 4 := by nlinarith
      have hn5 : 46 * n ^ 4 ≤ n ^ 5 := by nlinarith
      nlinarith
    have h2 : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hsub, pow_succ']
    calc 2134 * (n + 1) ^ 5 ≤ 2134 * (2 * n ^ 5) := Nat.mul_le_mul_left _ hpow
      _ = 2 * (2134 * n ^ 5) := by ring
      _ ≤ 2 * 2 ^ (n - 1) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (n + 1 - 1) := by rw [h2]

private theorem p_bound_54K3_le_exp :
    ∀ K : ℕ, 46 ≤ K → (54 : ℝ) * (K : ℝ) ^ 3 ≤ Real.exp ((35 / 100 : ℝ) * (K : ℝ)) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    have hsplit : (35 / 100 : ℝ) * (46 : ℕ) = (16 : ℕ) + (1 / 10 : ℝ) := by norm_num
    rw [hsplit, Real.exp_add, ← mul_one ((16 : ℕ) : ℝ), Real.exp_nat_mul]
    have h16 : (27182 / 10000 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt p_exp_one_gt_27182) 16
    have hrem : (1 + 1 / 10 : ℝ) ≤ Real.exp (1 / 10 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
    have hmul := mul_le_mul h16 hrem (by norm_num) (by positivity)
    have hnum : (54 : ℝ) * ((46 : ℕ) : ℝ) ^ 3 ≤ (27182 / 10000 : ℝ) ^ 16 * (1 + 1 / 10 : ℝ) := by norm_num
    linarith
  | succ n hn ih =>
    have hstep : (1 + 35 / 100 : ℝ) ≤ Real.exp (35 / 100 : ℝ) := by
      linarith [Real.add_one_le_exp (35 / 100 : ℝ)]
    have hmul := mul_le_mul ih hstep (by norm_num) (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    rw [show (35 / 100 : ℝ) * (n : ℝ) + (35 / 100 : ℝ) =
      (35 / 100 : ℝ) * ((n + 1 : ℕ) : ℝ) by push_cast; ring] at hmul
    have hnR : (46 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hlin : (54 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 3 ≤ (54 : ℝ) * (n : ℝ) ^ 3 * (1 + 35 / 100 : ℝ) := by
      push_cast; nlinarith [sq_nonneg ((n : ℝ) - 46)]
    exact le_trans hlin hmul

private theorem p_bound_30BK_step_le_exp :
    ∀ K : ℕ, 46 ≤ K →
      (10 : ℝ) * ((K : ℝ) - 40) * (K : ℝ) ≤ Real.exp ((18185 / 100000 : ℝ) * (K : ℝ)) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    have hsplit : (18185 / 100000 : ℝ) * (46 : ℕ) = (8 : ℕ) + (3651 / 10000 : ℝ) := by norm_num
    rw [hsplit, Real.exp_add, ← mul_one ((8 : ℕ) : ℝ), Real.exp_nat_mul]
    have h8 : (27182 / 10000 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt p_exp_one_gt_27182) 8
    have hrem : ∑ j ∈ Finset.range 3, (3651 / 10000 : ℝ) ^ j / (j.factorial : ℝ) ≤
        Real.exp (3651 / 10000 : ℝ) := Real.sum_le_exp_of_nonneg (by norm_num) 3
    have hrem_val : (1 + 3651 / 10000 + (3651 / 10000) ^ 2 / 2 : ℝ) ≤
        ∑ j ∈ Finset.range 3, (3651 / 10000 : ℝ) ^ j / (j.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    have hmul := mul_le_mul h8 (le_trans hrem_val hrem) (by norm_num) (by positivity)
    have hnum : (10 : ℝ) * (((46 : ℕ) : ℝ) - 40) * ((46 : ℕ) : ℝ) ≤
        (27182 / 10000 : ℝ) ^ 8 * (1 + 3651 / 10000 + (3651 / 10000) ^ 2 / 2 : ℝ) := by norm_num
    linarith
  | succ n hn ih =>
    have hstep_sum : ∑ j ∈ Finset.range 3, (18185 / 100000 : ℝ) ^ j / (j.factorial : ℝ) ≤
        Real.exp (18185 / 100000 : ℝ) := Real.sum_le_exp_of_nonneg (by norm_num) 3
    have hstep : (1 + 18185 / 100000 + (18185 / 100000) ^ 2 / 2 : ℝ) ≤
        Real.exp (18185 / 100000 : ℝ) := by
      have hv : (1 + 18185 / 100000 + (18185 / 100000) ^ 2 / 2 : ℝ) ≤
          ∑ j ∈ Finset.range 3, (18185 / 100000 : ℝ) ^ j / (j.factorial : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        norm_num [Nat.factorial]
      exact le_trans hv hstep_sum
    have hmul := mul_le_mul ih hstep (by norm_num) (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    rw [show (18185 / 100000 : ℝ) * (n : ℝ) + (18185 / 100000 : ℝ) =
      (18185 / 100000 : ℝ) * ((n + 1 : ℕ) : ℝ) by push_cast; ring] at hmul
    have hnR : (46 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hlin : (10 : ℝ) * (((n + 1 : ℕ) : ℝ) - 40) * ((n + 1 : ℕ) : ℝ) ≤
        (10 : ℝ) * ((n : ℝ) - 40) * (n : ℝ) *
          (1 + 18185 / 100000 + (18185 / 100000) ^ 2 / 2 : ℝ) := by
      push_cast
      nlinarith [sq_nonneg ((n : ℝ) - 46)]
    exact le_trans hlin hmul

private noncomputable def rowMaxExpG (B K : ℕ) (n : ℕ) : ℝ :=
  if n < (160 * B * K - 1) + 19 * B * K ^ 2 then (69315 / 10000 : ℝ) * (B : ℝ) * (K : ℝ) ^ 2
  else if n < (160 * B * K - 1) + 55 * B * K ^ 2 then 0
  else if n < (160 * B * K - 1) + 100 * B * K ^ 2 then -(106 / 100 : ℝ) * ((n - (160 * B * K - 1) : ℕ) : ℝ)
  else -(165 / 100 : ℝ) * ((n - (160 * B * K - 1) : ℕ) : ℝ)

private theorem rowMax_param_pointwise {B K : ℕ} (hB : 2 ≤ B) (hK : 46 ≤ K) (i : ℕ) :
    let L := 160 * B * K
    let α := ((K - 1 : ℕ) : ℝ) * ((40 * B * K : ℕ) : ℝ) * Real.log 2 / 4
    rowMax α L i ≤ Real.exp (rowMaxExpG B K i) := by
  intro L α
  let A : ℝ := (69315 / 10000 : ℝ) * (B : ℝ) * (K : ℝ) ^ 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hα_le_A : α ≤ A := by
    dsimp only [α, A]
    have hK1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    rw [show ((40 * B * K : ℕ) : ℝ) = 40 * (B : ℝ) * (K : ℝ) by push_cast; rfl]
    have h1 := mul_le_mul_of_nonneg_right hK1 (by positivity : 0 ≤ 40 * (B : ℝ) * (K : ℝ))
    have h2 := mul_le_mul h1 (le_of_lt p_log2_lt_69315) (le_of_lt hlog2_pos) (by positivity)
    linarith
  have heA_le_19 : Real.exp 1 * A ≤ 19 * (B : ℝ) * (K : ℝ) ^ 2 := by
    dsimp only [A]
    have hBK2 : (0 : ℝ) ≤ (B : ℝ) * (K : ℝ) ^ 2 := by positivity
    nlinarith [p_exp_one_lt_27183]
  have hBK2_pos : (0 : ℝ) < (B : ℝ) * (K : ℝ) ^ 2 := by
    have : 0 < B := by omega
    have : 0 < K := by omega
    positivity
  unfold rowMax
  apply Finset.sup'_le
  intro m hm
  have hm_lo : i - (L - 1) ≤ m := (Finset.mem_Icc.mp hm).1
  have hpow_mono : α ^ m / (m.factorial : ℝ) ≤ A ^ m / (m.factorial : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hα_nn hα_le_A m) (by positivity)
  unfold rowMaxExpG
  by_cases h1 : i < (160 * B * K - 1) + 19 * B * K ^ 2
  · simp only [h1, ↓reduceIte]
    exact le_trans hpow_mono (p_pow_div_factorial_le_exp hA_nn m)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i < (160 * B * K - 1) + 55 * B * K ^ 2
    · simp only [h2, ↓reduceIte, Real.exp_zero]
      have hm_ge : 19 * B * K ^ 2 ≤ m := by dsimp only [L] at hm_lo; omega
      have hm1 : 1 ≤ m := by
        have h19 : 1 ≤ 19 * B * K ^ 2 := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by positivity)
        omega
      have hstir := p_pow_div_factorial_le_stirling hA_nn hm1
      have hfrac_le1 : Real.exp 1 * A / (m : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]
        have hmR : 19 * (B : ℝ) * (K : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm_ge
        linarith
      exact le_trans hpow_mono (le_trans hstir (pow_le_one₀ (by positivity) hfrac_le1))
    · simp only [h2, ↓reduceIte]
      set d : ℕ := i - (160 * B * K - 1)
      have hm_lo' : d ≤ m := hm_lo
      by_cases h3 : i < (160 * B * K - 1) + 100 * B * K ^ 2
      · simp only [h3, ↓reduceIte]
        have hd_ge : 55 * B * K ^ 2 ≤ d := by dsimp only [d]; omega
        have hm1 : 1 ≤ m := by
          have h55 : 1 ≤ 55 * B * K ^ 2 := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by positivity)
          omega
        have hstir := p_pow_div_factorial_le_stirling hA_nn hm1
        have hbase_le : Real.exp 1 * A / (m : ℝ) ≤ Real.exp (-(106 / 100 : ℝ)) := by
          have hmR : 55 * (B : ℝ) * (K : ℝ) ^ 2 ≤ (m : ℝ) := by
            have : 55 * B * K ^ 2 ≤ m := le_trans hd_ge hm_lo'
            exact_mod_cast this
          have hstep1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.exp 1 * A) (by positivity) hmR
          have hstep2 : Real.exp 1 * A / (55 * (B : ℝ) * (K : ℝ) ^ 2) =
              Real.exp 1 * (69315 / 10000 : ℝ) / 55 := by
            dsimp only [A]; field_simp [ne_of_gt hBK2_pos]
          rw [hstep2] at hstep1
          exact le_trans hstep1 p_cut_mid_le_exp
        have hpow1 := pow_le_pow_left₀ (by positivity) hbase_le m
        have hpow2 := pow_le_pow_of_le_one (le_of_lt (Real.exp_pos _))
          (Real.exp_le_one_iff.mpr (by norm_num : -(106 / 100 : ℝ) ≤ 0)) hm_lo'
        have hpow_eq : (Real.exp (-(106 / 100 : ℝ))) ^ d = Real.exp (-(106 / 100 : ℝ) * (d : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [hpow_eq] at hpow2
        exact le_trans hpow_mono (le_trans hstir (le_trans hpow1 hpow2))
      · simp only [h3, ↓reduceIte]
        have hd_ge : 100 * B * K ^ 2 ≤ d := by dsimp only [d]; omega
        have hm1 : 1 ≤ m := by
          have h100 : 1 ≤ 100 * B * K ^ 2 := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by positivity)
          omega
        have hstir := p_pow_div_factorial_le_stirling hA_nn hm1
        have hbase_le : Real.exp 1 * A / (m : ℝ) ≤ Real.exp (-(165 / 100 : ℝ)) := by
          have hmR : 100 * (B : ℝ) * (K : ℝ) ^ 2 ≤ (m : ℝ) := by
            have : 100 * B * K ^ 2 ≤ m := le_trans hd_ge hm_lo'
            exact_mod_cast this
          have hstep1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.exp 1 * A) (by positivity) hmR
          have hstep2 : Real.exp 1 * A / (100 * (B : ℝ) * (K : ℝ) ^ 2) =
              Real.exp 1 * (69315 / 10000 : ℝ) / 100 := by
            dsimp only [A]; field_simp [ne_of_gt hBK2_pos]
          rw [hstep2] at hstep1
          exact le_trans hstep1 p_cut_hi_le_exp
        have hpow1 := pow_le_pow_left₀ (by positivity) hbase_le m
        have hpow2 := pow_le_pow_of_le_one (le_of_lt (Real.exp_pos _))
          (Real.exp_le_one_iff.mpr (by norm_num : -(165 / 100 : ℝ) ≤ 0)) hm_lo'
        have hpow_eq : (Real.exp (-(165 / 100 : ℝ))) ^ d = Real.exp (-(165 / 100 : ℝ) * (d : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [hpow_eq] at hpow2
        exact le_trans hpow_mono (le_trans hstir (le_trans hpow1 hpow2))

/-- **3-Piece Zero-Integral `rowMax` Product Bound** (`L = 160 B K`, `X = 40 B K`, `B ≥ 2`, `K ≥ 46`). -/
private theorem prod_rowMax_param_le {B K : ℕ} (hB : 2 ≤ B) (hK : 46 ≤ K) :
    let L := 160 * B * K
    let M := K * L
    let X : ℝ := ((40 * B * K : ℕ) : ℝ)
    let α := ((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4
    ∏ i : Fin M, rowMax α L i.1 ≤
      Real.exp (
        ((19 * (B : ℝ) * (K : ℝ) ^ 2 + 160 * (B : ℝ) * (K : ℝ)) *
          ((69315 / 10000 : ℝ) * (B : ℝ) * (K : ℝ) ^ 2)) -
        (106 / 100 : ℝ) *
          ((((100 : ℝ) ^ 2 - (55 : ℝ) ^ 2) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4 -
            45 * (B : ℝ) * (K : ℝ) ^ 2) / 2) -
        (165 / 100 : ℝ) *
          (((160 * (B : ℝ) * (K : ℝ) ^ 2 - 160 * (B : ℝ) * (K : ℝ)) ^ 2 -
            (100 * (B : ℝ) * (K : ℝ) ^ 2) ^ 2) / 2)) := by
  intro L M X α
  have hM_eq : M = 160 * B * K ^ 2 := by dsimp only [M, L]; ring
  have hα_nn : 0 ≤ α := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [α, X]; positivity
  let A : ℝ := (69315 / 10000 : ℝ) * (B : ℝ) * (K : ℝ) ^ 2
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hBK2_ge : 46 * (B * K) ≤ B * K ^ 2 := by
    have hK2 : 46 * K ≤ K ^ 2 := by nlinarith
    have := Nat.mul_le_mul_left B hK2
    have h1 : B * (46 * K) = 46 * (B * K) := by ring
    have h2 : B * K ^ 2 = B * K ^ 2 := rfl
    omega
  have hL_le_60 : L ≤ 60 * B * K ^ 2 := by
    dsimp only [L]
    have h1 : 160 * B * K = 160 * (B * K) := by ring
    have h2 : 60 * B * K ^ 2 = 60 * (B * K ^ 2) := by ring
    omega
  let c1 : ℕ := (L - 1) + 19 * B * K ^ 2
  let c2 : ℕ := (L - 1) + 55 * B * K ^ 2
  let c3 : ℕ := (L - 1) + 100 * B * K ^ 2
  have hc1_le_c2 : c1 ≤ c2 := by
    dsimp only [c1, c2]
    have : 19 * (B * K ^ 2) ≤ 55 * (B * K ^ 2) := Nat.mul_le_mul_right _ (by decide)
    have h1 : 19 * B * K ^ 2 = 19 * (B * K ^ 2) := by ring
    have h2 : 55 * B * K ^ 2 = 55 * (B * K ^ 2) := by ring
    omega
  have hc2_le_c3 : c2 ≤ c3 := by
    dsimp only [c2, c3]
    have : 55 * (B * K ^ 2) ≤ 100 * (B * K ^ 2) := Nat.mul_le_mul_right _ (by decide)
    have h1 : 55 * B * K ^ 2 = 55 * (B * K ^ 2) := by ring
    have h2 : 100 * B * K ^ 2 = 100 * (B * K ^ 2) := by ring
    omega
  have hc3_le_M : c3 ≤ M := by
    dsimp only [c3]; rw [hM_eq]
    have h1 : 160 * B * K ^ 2 = 60 * B * K ^ 2 + 100 * B * K ^ 2 := by ring
    omega
  have hprod_le : ∏ i : Fin M, rowMax α L i.1 ≤ Real.exp (∑ n ∈ Finset.range M, rowMaxExpG B K n) := by
    calc ∏ i : Fin M, rowMax α L i.1
        ≤ ∏ i : Fin M, Real.exp (rowMaxExpG B K i.1) :=
          p_real_prod_le_prod_fin (fun i => rowMax_nonneg hα_nn L i.1) (fun i => rowMax_param_pointwise hB hK i.1)
      _ = Real.exp (∑ i : Fin M, rowMaxExpG B K i.1) := (Real.exp_sum _ _).symm
      _ = Real.exp (∑ n ∈ Finset.range M, rowMaxExpG B K n) := by rw [Fin.sum_univ_eq_sum_range]
  apply le_trans hprod_le
  apply Real.exp_le_exp.mpr
  rw [(Finset.sum_range_add_sum_Ico (rowMaxExpG B K) hc3_le_M).symm,
      (Finset.sum_range_add_sum_Ico (rowMaxExpG B K) hc2_le_c3).symm,
      (Finset.sum_range_add_sum_Ico (rowMaxExpG B K) hc1_le_c2).symm]
  have hsum1 : ∑ n ∈ Finset.range c1, rowMaxExpG B K n = (c1 : ℝ) * A := by
    have hcongr : ∑ n ∈ Finset.range c1, rowMaxExpG B K n = ∑ _n ∈ Finset.range c1, A := by
      apply Finset.sum_congr rfl; intro n hn
      have hlt : n < c1 := Finset.mem_range.mp hn
      unfold rowMaxExpG; simp only [show n < (160 * B * K - 1) + 19 * B * K ^ 2 from hlt, ↓reduceIte]; rfl
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum2 : ∑ n ∈ Finset.Ico c1 c2, rowMaxExpG B K n = 0 := by
    apply Finset.sum_eq_zero; intro n hn
    have hge : c1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hlt : n < c2 := (Finset.mem_Ico.mp hn).2
    unfold rowMaxExpG
    simp only [show ¬ n < (160 * B * K - 1) + 19 * B * K ^ 2 by dsimp only [c1, L] at hge; omega,
      show n < (160 * B * K - 1) + 55 * B * K ^ 2 from hlt, ↓reduceIte]
  let N₁ : ℕ := 55 * B * K ^ 2
  let N₂ : ℕ := 100 * B * K ^ 2
  let N₃ : ℕ := M - (L - 1)
  have hL1_le_M : L - 1 ≤ M := by omega
  have hN1_le_N2 : N₁ ≤ N₂ := by dsimp only [N₁, N₂]; dsimp only [c2, c3] at hc2_le_c3; omega
  have hN2_le_N3 : N₂ ≤ N₃ := by dsimp only [N₂, N₃]; dsimp only [c3] at hc3_le_M; omega
  have hsum3 : ∑ n ∈ Finset.Ico c2 c3, rowMaxExpG B K n =
      -(106 / 100 : ℝ) * ((∑ d ∈ Finset.Ico N₁ N₂, d : ℕ) : ℝ) := by
    have hc2_eq : c2 = N₁ + (L - 1) := by dsimp only [c2, N₁]; omega
    have hc3_eq : c3 = N₂ + (L - 1) := by dsimp only [c3, N₂]; omega
    have hcongr : ∑ n ∈ Finset.Ico c2 c3, rowMaxExpG B K n =
        ∑ n ∈ Finset.Ico (N₁ + (L - 1)) (N₂ + (L - 1)), -(106 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ) := by
      rw [← hc2_eq, ← hc3_eq]
      apply Finset.sum_congr rfl; intro n hn
      have hge2 := (Finset.mem_Ico.mp hn).1
      have hlt3 := (Finset.mem_Ico.mp hn).2
      unfold rowMaxExpG
      simp only [show ¬ n < (160 * B * K - 1) + 19 * B * K ^ 2 by dsimp only [c1, c2, L] at hge2 hc1_le_c2; omega,
        show ¬ n < (160 * B * K - 1) + 55 * B * K ^ 2 by dsimp only [c2, L] at hge2; omega,
        show n < (160 * B * K - 1) + 100 * B * K ^ 2 from hlt3, ↓reduceIte]; rfl
    rw [hcongr, ← Finset.sum_Ico_add' (fun n => -(106 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ)) N₁ N₂ (L - 1)]
    have hsub_id : ∀ d ∈ Finset.Ico N₁ N₂,
        -(106 / 100 : ℝ) * (((d + (L - 1)) - (L - 1) : ℕ) : ℝ) = -(106 / 100 : ℝ) * (d : ℝ) := by
      intro d _; rw [Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hsub_id, ← Finset.mul_sum, Nat.cast_sum]
  have hsum4 : ∑ n ∈ Finset.Ico c3 M, rowMaxExpG B K n =
      -(165 / 100 : ℝ) * ((∑ d ∈ Finset.Ico N₂ N₃, d : ℕ) : ℝ) := by
    have hc3_eq : c3 = N₂ + (L - 1) := by dsimp only [c3, N₂]; omega
    have hM_add : M = N₃ + (L - 1) := (Nat.sub_add_cancel hL1_le_M).symm
    have hcongr : ∑ n ∈ Finset.Ico c3 M, rowMaxExpG B K n =
        ∑ n ∈ Finset.Ico (N₂ + (L - 1)) (N₃ + (L - 1)), -(165 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ) := by
      rw [← hc3_eq, ← hM_add]
      apply Finset.sum_congr rfl; intro n hn
      have hge3 := (Finset.mem_Ico.mp hn).1
      unfold rowMaxExpG
      simp only [show ¬ n < (160 * B * K - 1) + 19 * B * K ^ 2 by dsimp only [c1, c2, c3, L] at hge3 hc1_le_c2 hc2_le_c3; omega,
        show ¬ n < (160 * B * K - 1) + 55 * B * K ^ 2 by dsimp only [c2, c3, L] at hge3 hc2_le_c3; omega,
        show ¬ n < (160 * B * K - 1) + 100 * B * K ^ 2 by dsimp only [c3, L] at hge3; omega, ↓reduceIte]; rfl
    rw [hcongr, ← Finset.sum_Ico_add' (fun n => -(165 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ)) N₂ N₃ (L - 1)]
    have hsub_id : ∀ d ∈ Finset.Ico N₂ N₃,
        -(165 / 100 : ℝ) * (((d + (L - 1)) - (L - 1) : ℕ) : ℝ) = -(165 / 100 : ℝ) * (d : ℝ) := by
      intro d _; rw [Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hsub_id, ← Finset.mul_sum, Nat.cast_sum]
  rw [hsum1, hsum2, add_zero, hsum3, hsum4]
  have hc1_le : (c1 : ℝ) ≤ 19 * (B : ℝ) * (K : ℝ) ^ 2 + 160 * (B : ℝ) * (K : ℝ) := by
    have hc1_nat : c1 ≤ 19 * B * K ^ 2 + 160 * B * K := by dsimp only [c1, L]; omega
    exact_mod_cast hc1_nat
  have hpart1 := mul_le_mul_of_nonneg_right hc1_le hA_nn
  have hBK2_pos : 1 ≤ B * K ^ 2 := Nat.mul_pos (by omega) (by positivity)
  have hsum_mid_ge :
      (((100 : ℝ) ^ 2 - (55 : ℝ) ^ 2) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4 - 45 * (B : ℝ) * (K : ℝ) ^ 2) / 2 ≤
        ((∑ d ∈ Finset.Ico N₁ N₂, d : ℕ) : ℝ) := by
    have h2sum := p_two_mul_sum_Ico_id hN1_le_N2
    have hN1_pos : 1 ≤ N₁ := by
      dsimp only [N₁]
      have : 55 * B * K ^ 2 = 55 * (B * K ^ 2) := by ring
      omega
    have hN2_pos : 1 ≤ N₂ := by omega
    have hZ : ((2 * ∑ d ∈ Finset.Ico N₁ N₂, d : ℕ) : ℤ) =
        (N₂ : ℤ) * ((N₂ : ℤ) - 1) - (N₁ : ℤ) * ((N₁ : ℤ) - 1) := by
      have hle_mul : N₁ * (N₁ - 1) ≤ N₂ * (N₂ - 1) := Nat.mul_le_mul hN1_le_N2 (Nat.sub_le_sub_right hN1_le_N2 1)
      rw [h2sum]; zify [hle_mul, hN1_pos, hN2_pos]
    have hR : (2 : ℝ) * ((∑ d ∈ Finset.Ico N₁ N₂, d : ℕ) : ℝ) =
        ((N₂ : ℝ) * ((N₂ : ℝ) - 1) - (N₁ : ℝ) * ((N₁ : ℝ) - 1)) := by
      have hR' : (((2 * ∑ d ∈ Finset.Ico N₁ N₂, d : ℕ) : ℤ) : ℝ) =
          (((N₂ : ℤ) * ((N₂ : ℤ) - 1) - (N₁ : ℤ) * ((N₁ : ℤ) - 1) : ℤ) : ℝ) := by exact_mod_cast hZ
      push_cast at hR'
      rw [← Nat.cast_sum] at hR'
      exact hR'
    have hN1R : (N₁ : ℝ) = 55 * (B : ℝ) * (K : ℝ) ^ 2 := by dsimp only [N₁]; push_cast; ring
    have hN2R : (N₂ : ℝ) = 100 * (B : ℝ) * (K : ℝ) ^ 2 := by dsimp only [N₂]; push_cast; ring
    rw [hN1R, hN2R] at hR
    linarith
  have hsum_hi_ge :
      ((160 * (B : ℝ) * (K : ℝ) ^ 2 - 160 * (B : ℝ) * (K : ℝ)) ^ 2 - (100 * (B : ℝ) * (K : ℝ) ^ 2) ^ 2) / 2 ≤
        ((∑ d ∈ Finset.Ico N₂ N₃, d : ℕ) : ℝ) := by
    have h2sum := p_two_mul_sum_Ico_id hN2_le_N3
    have hL_pos : 1 ≤ L := by dsimp only [L]; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
    have hsub1 : 160 * B * K ≤ 160 * B * K ^ 2 := by
      have h1 : 160 * B * K ^ 2 = 60 * B * K ^ 2 + 100 * B * K ^ 2 := by ring
      dsimp only [L] at hL_le_60; omega
    have hN3_sub1 : N₃ - 1 = 160 * B * K ^ 2 - 160 * B * K := by dsimp only [N₃, L]; rw [hM_eq]; omega
    have hN3_eq : N₃ = (160 * B * K ^ 2 - 160 * B * K) + 1 := by dsimp only [N₃, L]; rw [hM_eq]; omega
    have hsq_le_N3 : (160 * B * K ^ 2 - 160 * B * K) ^ 2 ≤ N₃ * (N₃ - 1) := by
      rw [hN3_sub1, hN3_eq]; nlinarith
    have hN2_le_sq : N₂ * (N₂ - 1) ≤ (100 * B * K ^ 2) ^ 2 := by
      dsimp only [N₂]; nlinarith [Nat.sub_le (100 * B * K ^ 2) 1]
    have hnat_le : (160 * B * K ^ 2 - 160 * B * K) ^ 2 - (100 * B * K ^ 2) ^ 2 ≤
        2 * ∑ d ∈ Finset.Ico N₂ N₃, d := by omega
    have hcast_le : (((160 * B * K ^ 2 - 160 * B * K) ^ 2 - (100 * B * K ^ 2) ^ 2 : ℕ) : ℝ) ≤
        ((2 * ∑ d ∈ Finset.Ico N₂ N₃, d : ℕ) : ℝ) := Nat.cast_le.mpr hnat_le
    have hsub2_base : 100 * B * K ^ 2 ≤ 160 * B * K ^ 2 - 160 * B * K := by
      have h1 : 160 * B * K ^ 2 = 60 * B * K ^ 2 + 100 * B * K ^ 2 := by ring
      dsimp only [L] at hL_le_60; omega
    have hsub2 : (100 * B * K ^ 2) ^ 2 ≤ (160 * B * K ^ 2 - 160 * B * K) ^ 2 :=
      Nat.pow_le_pow_left hsub2_base 2
    rw [Nat.cast_sub hsub2, Nat.cast_pow, Nat.cast_sub hsub1] at hcast_le
    push_cast at hcast_le
    rw [← Nat.cast_sum] at hcast_le
    linarith
  dsimp only [A] at hpart1 ⊢
  linarith

private theorem param_chooseL_le (B K : ℕ) :
    ((K * (160 * B * K * (160 * B * K - 1) / 2) : ℕ) : ℝ) ≤ 12800 * (B : ℝ) ^ 2 * (K : ℝ) ^ 3 := by
  have hdiv : 160 * B * K * (160 * B * K - 1) / 2 ≤ 12800 * B ^ 2 * K ^ 2 := by
    apply Nat.div_le_of_le_mul
    have hle : 160 * B * K * (160 * B * K - 1) ≤ 160 * B * K * (160 * B * K) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    have heq : 160 * B * K * (160 * B * K) = 2 * (12800 * B ^ 2 * K ^ 2) := by ring
    omega
  have hnat : K * (160 * B * K * (160 * B * K - 1) / 2) ≤ 12800 * B ^ 2 * K ^ 3 := by
    calc K * (160 * B * K * (160 * B * K - 1) / 2) ≤ K * (12800 * B ^ 2 * K ^ 2) := Nat.mul_le_mul_left K hdiv
      _ = 12800 * B ^ 2 * K ^ 3 := by ring
  exact_mod_cast hnat

private theorem param_chooseK_le (B K : ℕ) :
    ((160 * B * K * (K * (K - 1) / 2) : ℕ) : ℝ) ≤ 80 * (B : ℝ) * (K : ℝ) ^ 3 := by
  have hdiv : 2 * (K * (K - 1) / 2) ≤ K ^ 2 := by
    have h1 := Nat.mul_div_le (K * (K - 1)) 2
    have h2 : K * (K - 1) ≤ K * K := Nat.mul_le_mul_left K (Nat.sub_le K 1)
    have h3 : K * K = K ^ 2 := (sq K).symm
    omega
  have hnat : 160 * B * K * (K * (K - 1) / 2) ≤ 80 * B * K ^ 3 := by
    calc 160 * B * K * (K * (K - 1) / 2) = 80 * B * K * (2 * (K * (K - 1) / 2)) := by ring
      _ ≤ 80 * B * K * K ^ 2 := Nat.mul_le_mul_left _ hdiv
      _ = 80 * B * K ^ 3 := by ring
  exact_mod_cast hnat

private theorem param_exp_copy_le (B K : ℕ) :
    Real.exp (((40 * B * K : ℕ) : ℝ) * Real.log 2 * ((160 * B * K * (K * (K - 1) / 2) : ℕ) : ℝ)) ≤
      Real.exp (3200 * (69315 / 100000 : ℝ) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4) := by
  apply Real.exp_le_exp.mpr
  have hX : ((40 * B * K : ℕ) : ℝ) = 40 * (B : ℝ) * (K : ℝ) := by push_cast; rfl
  rw [hX]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 40 * (B : ℝ) * (K : ℝ) * Real.log 2 ≤ 40 * (B : ℝ) * (K : ℝ) * (69315 / 100000 : ℝ) := by
    have hBK : 0 ≤ (B : ℝ) * (K : ℝ) := by positivity
    nlinarith [p_log2_lt_69315]
  have h2 := mul_le_mul h1 (param_chooseK_le B K) (by positivity) (by positivity)
  linarith

private theorem param_u0_exp_neg1 {B K : ℝ} (hB : 2 ≤ B) (hK : 46 ≤ K) :
    160 * (69315 / 100000 : ℝ) * B * K ^ 2 +
    160 * (35 / 100 : ℝ) * B * K ^ 3 +
    11200 * B ^ 2 * K ^ 4 +
    3200 * (69315 / 100000 : ℝ) * B ^ 2 * K ^ 4 +
    (((19 * B * K ^ 2 + 160 * B * K) * ((69315 / 10000 : ℝ) * B * K ^ 2)) -
      (106 / 100 : ℝ) * ((((100 : ℝ) ^ 2 - (55 : ℝ) ^ 2) * B ^ 2 * K ^ 4 - 45 * B * K ^ 2) / 2) -
      (165 / 100 : ℝ) * (((160 * B * K ^ 2 - 160 * B * K) ^ 2 - (100 * B * K ^ 2) ^ 2) / 2)) ≤ -1 := by
  have hpoly :
      160 * (69315 / 100000 : ℝ) * B * K ^ 2 +
      160 * (35 / 100 : ℝ) * B * K ^ 3 +
      11200 * B ^ 2 * K ^ 4 +
      3200 * (69315 / 100000 : ℝ) * B ^ 2 * K ^ 4 +
      (((19 * B * K ^ 2 + 160 * B * K) * ((69315 / 10000 : ℝ) * B * K ^ 2)) -
        (106 / 100 : ℝ) * ((((100 : ℝ) ^ 2 - (55 : ℝ) ^ 2) * B ^ 2 * K ^ 4 - 45 * B * K ^ 2) / 2) -
        (165 / 100 : ℝ) * (((160 * B * K ^ 2 - 160 * B * K) ^ 2 - (100 * B * K ^ 2) ^ 2) / 2)) =
      (B * K ^ 3) * (B * (-(6033943 / 2000 : ℝ) * K + (1083726 / 25 : ℝ)) + 56) +
      (B * K ^ 2) * (-(21120 : ℝ) * B + (67377 / 500 : ℝ)) := by ring
  rw [hpoly]
  have hK3 : (46 : ℝ) ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ (by norm_num) hK 3
  have hBK3 : (1 : ℝ) ≤ B * K ^ 3 := by nlinarith
  have hBK2_nn : 0 ≤ B * K ^ 2 := by positivity
  have h1 : -(6033943 / 2000 : ℝ) * K + (1083726 / 25 : ℝ) ≤ -90000 := by linarith
  have h2 : B * (-(6033943 / 2000 : ℝ) * K + (1083726 / 25 : ℝ)) + 56 ≤ -1 := by nlinarith
  have h3 : -(21120 : ℝ) * B + (67377 / 500 : ℝ) ≤ 0 := by linarith
  have hterm1 : (B * K ^ 3) * (B * (-(6033943 / 2000 : ℝ) * K + (1083726 / 25 : ℝ)) + 56) ≤ -1 := by nlinarith
  have hterm2 : (B * K ^ 2) * (-(21120 : ℝ) * B + (67377 / 500 : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hBK2_nn h3
  linarith

private theorem param_upert_exp_neg1 {B K : ℝ} (hB : 2 ≤ B) (hK : 46 ≤ K) :
    160 * (69315 / 100000 : ℝ) * B * K ^ 2 +
    56 * B * K ^ 3 +
    11200 * B ^ 2 * K ^ 4 +
    3200 * (69315 / 100000 : ℝ) * B ^ 2 * K ^ 4 +
    -(15000 : ℝ) * B ^ 2 * K ^ 4 ≤ -1 := by
  have hpoly :
      160 * (69315 / 100000 : ℝ) * B * K ^ 2 +
      56 * B * K ^ 3 +
      11200 * B ^ 2 * K ^ 4 +
      3200 * (69315 / 100000 : ℝ) * B ^ 2 * K ^ 4 +
      -(15000 : ℝ) * B ^ 2 * K ^ 4 =
      (B * K ^ 2) * (-(39548 / 25 : ℝ) * B * K ^ 2 + 56 * K + (13863 / 125 : ℝ)) := by ring
  rw [hpoly]
  have hK2 : (46 : ℝ) * K ≤ K ^ 2 := by nlinarith
  have hBK2 : (1 : ℝ) ≤ B * K ^ 2 := by nlinarith
  have hlin : -(39548 / 25 : ℝ) * B * K ^ 2 + 56 * K + (13863 / 125 : ℝ) ≤ -1 := by nlinarith
  nlinarith

private theorem param_u0_lt_half {B K k : ℕ} (hB : 2 ≤ B) (hK : 40 + 3 * B ≤ K) (hk_lt : k < 2 ^ K) :
    let L := 160 * B * K
    let M := K * L
    let X : ℝ := ((40 * B * K : ℕ) : ℝ)
    (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
      (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) *
      Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
      (∏ i : Fin M, rowMax (((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4) L i.1) < 1 / 2 := by
  intro L M X
  have hK46 : 46 ≤ K := by omega
  have hBR : (2 : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hB
  have hKR : (46 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK46
  have h3B : (3 : ℝ) * (B : ℝ) ≤ (K : ℝ) - 40 := by
    have hR : (40 : ℝ) + 3 * (B : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hM_eq_R : (M : ℝ) = 160 * (B : ℝ) * (K : ℝ) ^ 2 := by dsimp only [M, L]; push_cast; ring
  have hX_eq_R : X = 40 * (B : ℝ) * (K : ℝ) := by dsimp only [X]; push_cast; rfl
  have hk_le_exp : (k : ℝ) ≤ Real.exp ((69315 / 100000 : ℝ) * (K : ℝ)) := by
    have hk_le_2K : (k : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast le_of_lt hk_lt
    rw [show (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]] at hk_le_2K
    exact le_trans hk_le_2K (Real.exp_le_exp.mpr (by nlinarith [p_log2_lt_69315]))
  have hM_le_exp : (M : ℝ) ≤ Real.exp ((35 / 100 : ℝ) * (K : ℝ)) := by
    rw [hM_eq_R]
    have h1 : 160 * (B : ℝ) * (K : ℝ) ^ 2 ≤ 54 * (K : ℝ) ^ 3 := by
      have : 160 * (B : ℝ) ≤ 54 * (K : ℝ) := by linarith
      nlinarith [sq_nonneg (K : ℝ)]
    exact le_trans h1 (p_bound_54K3_le_exp K hK46)
  have h30BK_le : 30 * (B : ℝ) * (K : ℝ) ≤ Real.exp ((18185 / 100000 : ℝ) * (K : ℝ)) :=
    le_trans (by nlinarith) (p_bound_30BK_step_le_exp K hK46)
  have hF1 : (2 : ℝ) ^ (M - 1) ≤ Real.exp (160 * (69315 / 100000 : ℝ) * (B : ℝ) * (K : ℝ) ^ 2) := by
    have hpow_le : (2 : ℝ) ^ (M - 1) ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) (Nat.sub_le M 1)
    rw [show (2 : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]] at hpow_le
    refine le_trans hpow_le (Real.exp_le_exp.mpr ?_)
    rw [hM_eq_R]
    have hBK2 : 0 ≤ (B : ℝ) * (K : ℝ) ^ 2 := by positivity
    nlinarith [p_log2_lt_69315]
  have hF2 : (M : ℝ) ^ M ≤ Real.exp (160 * (35 / 100 : ℝ) * (B : ℝ) * (K : ℝ) ^ 3) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_exp M
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    rw [hM_eq_R]; ring_nf; exact le_rfl
  have hF3 : (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) ≤
      Real.exp (11200 * (B : ℝ) ^ 2 * (K : ℝ) ^ 4) := by
    have hbase : 3 * (k : ℝ) * X / 4 ≤ Real.exp ((7 / 8 : ℝ) * (K : ℝ)) := by
      have hrew : 3 * (k : ℝ) * X / 4 = (k : ℝ) * (30 * (B : ℝ) * (K : ℝ)) := by rw [hX_eq_R]; ring
      rw [hrew]
      have hmul := mul_le_mul hk_le_exp h30BK_le (by positivity) (le_of_lt (Real.exp_pos _))
      rw [← Real.exp_add] at hmul
      exact le_trans hmul (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl))
    have h1 := pow_le_pow_left₀ (by positivity) hbase (K * (L * (L - 1) / 2))
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 := mul_le_mul_of_nonneg_right (param_chooseL_le B K)
      (by positivity : 0 ≤ (7 / 8 : ℝ) * (K : ℝ))
    linarith
  have hF4 := param_exp_copy_le B K
  have hF5 := prod_rowMax_param_le hB hK46
  have h12 := mul_le_mul hF1 hF2 (by positivity) (le_of_lt (Real.exp_pos _))
  have h123 := mul_le_mul h12 hF3 (by positivity) (by positivity)
  have h1234 := mul_le_mul h123 hF4 (by positivity) (by positivity)
  have hα_nn : 0 ≤ ((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num); dsimp only [X]; positivity
  have hrow_nn : 0 ≤ ∏ i : Fin M, rowMax (((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4) L i.1 :=
    Finset.prod_nonneg (fun i _ => rowMax_nonneg hα_nn L i.1)
  have h12345 := mul_le_mul h1234 hF5 hrow_nn (by positivity)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at h12345
  exact lt_of_le_of_lt (le_trans h12345 (Real.exp_le_exp.mpr (param_u0_exp_neg1 hBR hKR)))
    p_exp_neg_one_lt_half

private theorem param_upert_lt_half {B K k : ℕ} {Λ : ℝ}
    (hB : 2 ≤ B) (hK : 40 + 3 * B ≤ K) (h2_le_k : 2 ^ (K - 1) ≤ k) (hk_lt : k < 2 ^ K)
    (hΛ_lt : |Λ| < Real.exp (-(15000 : ℝ) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4)) :
    let L := 160 * B * K
    let M := K * L
    let S₀ := 20 * K
    let X : ℝ := ((40 * B * K : ℕ) : ℝ)
    (2 : ℝ) ^ M * (M : ℝ) * Real.sqrt (M : ℝ) ^ M *
      ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
      Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
      (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * |Λ|) < 1 / 2 := by
  intro L M S₀ X
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos _) h2_le_k
  have hK46 : 46 ≤ K := by omega
  have hBR : (2 : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hB
  have hKR : (46 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK46
  have h3B : (3 : ℝ) * (B : ℝ) ≤ (K : ℝ) - 40 := by
    have hR : (40 : ℝ) + 3 * (B : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hM_eq_R : (M : ℝ) = 160 * (B : ℝ) * (K : ℝ) ^ 2 := by dsimp only [M, L]; push_cast; ring
  have hX_eq_R : X = 40 * (B : ℝ) * (K : ℝ) := by dsimp only [X]; push_cast; rfl
  have hk_le_exp : (k : ℝ) ≤ Real.exp ((69315 / 100000 : ℝ) * (K : ℝ)) := by
    have hk_le_2K : (k : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast le_of_lt hk_lt
    rw [show (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]] at hk_le_2K
    exact le_trans hk_le_2K (Real.exp_le_exp.mpr (by nlinarith [p_log2_lt_69315]))
  have hM_le_exp : (M : ℝ) ≤ Real.exp ((35 / 100 : ℝ) * (K : ℝ)) := by
    rw [hM_eq_R]
    have h1 : 160 * (B : ℝ) * (K : ℝ) ^ 2 ≤ 54 * (K : ℝ) ^ 3 := by
      have : 160 * (B : ℝ) ≤ 54 * (K : ℝ) := by linarith
      nlinarith [sq_nonneg (K : ℝ)]
    exact le_trans h1 (p_bound_54K3_le_exp K hK46)
  have hMKS_le_1 : (M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ)) ≤ 1 := by
    have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    rw [show (M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ)) =
      ((M * (K - 1) * S₀ : ℕ) : ℝ) / (k : ℝ) by push_cast; ring, div_le_one hkR_pos]
    have hpoly5 := p_poly5_le_two_pow_sub_one K hK46
    have hnat : M * (K - 1) * S₀ ≤ k := by
      have h1 : M * (K - 1) * S₀ ≤ 3200 * B * K ^ 4 := by
        dsimp only [M, L, S₀]
        have hsub : K * (160 * B * K) * (K - 1) ≤ K * (160 * B * K) * K :=
          Nat.mul_le_mul_left _ (Nat.sub_le K 1)
        have hmul := Nat.mul_le_mul_right (20 * K) hsub
        have heq : K * (160 * B * K) * K * (20 * K) = 3200 * B * K ^ 4 := by ring
        omega
      have h2 : 3200 * B * K ^ 4 ≤ 2134 * K ^ 5 := by
        have h3BK : 3 * B ≤ K := by omega
        have h3mul : 3 * (3200 * B * K ^ 4) ≤ 3 * (2134 * K ^ 5) := by
          have hL : 3 * (3200 * B * K ^ 4) = 3200 * (3 * B) * K ^ 4 := by ring
          have h4 : 3200 * (3 * B) * K ^ 4 ≤ 3200 * K * K ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3BK)
          have h5 : 3200 * K * K ^ 4 = 3200 * K ^ 5 := by ring
          have h6 : 3200 * K ^ 5 ≤ 3 * (2134 * K ^ 5) := by
            have : 3 * (2134 * K ^ 5) = 6402 * K ^ 5 := by ring
            omega
          omega
        omega
      exact le_trans h1 (le_trans h2 (le_trans hpoly5 h2_le_k))
    exact_mod_cast hnat
  have h2M_le : (2 : ℝ) ^ M ≤ Real.exp (160 * (69315 / 100000 : ℝ) * (B : ℝ) * (K : ℝ) ^ 2) := by
    rw [show (2 : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
    apply Real.exp_le_exp.mpr
    rw [hM_eq_R]
    have hBK2 : 0 ≤ (B : ℝ) * (K : ℝ) ^ 2 := by positivity
    nlinarith [p_log2_lt_69315]
  have hsqrt_le : Real.sqrt (M : ℝ) ^ M ≤ Real.exp (56 * (B : ℝ) * (K : ℝ) ^ 3) := by
    have h1M : (1 : ℝ) ≤ (M : ℝ) := by
      have : 1 ≤ M := Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
      exact_mod_cast this
    have hsq : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
      calc Real.sqrt (M : ℝ) ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (M : ℝ) := Real.sqrt_sq (by linarith)
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_trans hsq hM_le_exp) M
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    rw [hM_eq_R]; ring_nf; exact le_rfl
  have hkX2_le : ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) ≤
      Real.exp (11200 * (B : ℝ) ^ 2 * (K : ℝ) ^ 4) := by
    have hbase : (k : ℝ) * X / 2 ≤ Real.exp ((7 / 8 : ℝ) * (K : ℝ)) := by
      have hhalf : (k : ℝ) * X / 2 ≤ (k : ℝ) * (30 * (B : ℝ) * (K : ℝ)) := by
        rw [hX_eq_R]
        have hBKk : 0 ≤ (k : ℝ) * (B : ℝ) * (K : ℝ) := by positivity
        linarith
      have h30 : 30 * (B : ℝ) * (K : ℝ) ≤ Real.exp ((18185 / 100000 : ℝ) * (K : ℝ)) :=
        le_trans (by nlinarith) (p_bound_30BK_step_le_exp K hK46)
      have hmul := mul_le_mul hk_le_exp h30 (by positivity) (le_of_lt (Real.exp_pos _))
      rw [← Real.exp_add] at hmul
      exact le_trans hhalf (le_trans hmul (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl)))
    have h1 := pow_le_pow_left₀ (by positivity) hbase (K * (L * (L - 1) / 2))
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 := mul_le_mul_of_nonneg_right (param_chooseL_le B K)
      (by positivity : 0 ≤ (7 / 8 : ℝ) * (K : ℝ))
    linarith
  have hrearr :
      (2 : ℝ) ^ M * (M : ℝ) * Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * |Λ|) =
      ((M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ))) *
        ((2 : ℝ) ^ M * Real.sqrt (M : ℝ) ^ M *
          ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
          Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * |Λ|) := by ring
  rw [hrearr]
  have hcore_nn :
      0 ≤ (2 : ℝ) ^ M * Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * |Λ| := by
    have h1 : 0 ≤ (2 : ℝ) ^ M := by positivity
    have h2 : 0 ≤ Real.sqrt (M : ℝ) ^ M := pow_nonneg (Real.sqrt_nonneg _) _
    have h3 : 0 ≤ ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) := by apply pow_nonneg; dsimp only [X]; positivity
    have h4 : 0 ≤ Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) := le_of_lt (Real.exp_pos _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) (abs_nonneg _)
  have hdrop :
      ((M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ))) *
        ((2 : ℝ) ^ M * Real.sqrt (M : ℝ) ^ M *
          ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
          Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * |Λ|) ≤
      (2 : ℝ) ^ M * Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * |Λ| := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hMKS_le_1 hcore_nn
  have h12 := mul_le_mul h2M_le hsqrt_le (pow_nonneg (Real.sqrt_nonneg _) _) (le_of_lt (Real.exp_pos _))
  have h123 := mul_le_mul h12 hkX2_le (pow_nonneg (by dsimp only [X]; positivity) _)
    (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
  have h1234 := mul_le_mul h123 (param_exp_copy_le B K) (le_of_lt (Real.exp_pos _))
    (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
      (le_of_lt (Real.exp_pos _)))
  have h12345 := mul_le_mul h1234 (le_of_lt hΛ_lt) (abs_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
      (le_of_lt (Real.exp_pos _))) (le_of_lt (Real.exp_pos _)))
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at h12345
  exact lt_of_le_of_lt (le_trans hdrop (le_trans h12345 (Real.exp_le_exp.mpr (param_upert_exp_neg1 hBR hKR))))
    p_exp_neg_one_lt_half

private theorem param_Sk_le_B {a B k S : ℕ}
    (ha : 3 ≤ a) (ha_lt_2B : a < 2 ^ B) (h2B_le_k : 2 ^ B ≤ k) (hk_pos : 0 < k)
    (hΛ_half : |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)| < 1 / 2) :
    (S : ℝ) / (k : ℝ) ≤ (B : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have haR_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ B - 1 := by
    have : a + 1 ≤ 2 ^ B := ha_lt_2B
    have hR : (a : ℝ) + 1 ≤ (2 : ℝ) ^ B := by exact_mod_cast this
    linarith
  have hloga_le : Real.log (a : ℝ) ≤ (B : ℝ) * Real.log 2 - 1 / (2 : ℝ) ^ B := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos haR_pos h2B_pos)
    rw [Real.log_div (ne_of_gt haR_pos) (ne_of_gt h2B_pos), Real.log_pow] at h1
    have hdiv_le : (a : ℝ) / (2 : ℝ) ^ B - 1 ≤ -(1 / (2 : ℝ) ^ B) := by
      rw [div_sub_one (ne_of_gt h2B_pos), ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h2B_pos)
    linarith
  have hk2B : (1 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ B := by
    rw [one_le_div h2B_pos]; exact_mod_cast h2B_le_k
  have hSlog : (S : ℝ) * Real.log 2 ≤ (k : ℝ) * (B : ℝ) * Real.log 2 := by
    have hΛ_ub : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ) ≤
        |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)| := le_abs_self _
    have hk_mul := mul_le_mul_of_nonneg_left hloga_le (le_of_lt hkR_pos)
    rw [show (k : ℝ) * ((B : ℝ) * Real.log 2 - 1 / (2 : ℝ) ^ B) =
      (k : ℝ) * (B : ℝ) * Real.log 2 - (k : ℝ) / (2 : ℝ) ^ B by ring] at hk_mul
    linarith
  rw [div_le_iff₀ hkR_pos]; nlinarith

private theorem param_t_inj_and_bnd {B K k S R S₀ M : ℕ}
    (hk_ge2 : 2 ≤ k) (hcop : Nat.Coprime S k) (hS₀_le_k : S₀ ≤ k)
    (hSk_le_B : (S : ℝ) / (k : ℝ) ≤ (B : ℝ))
    (sel : Fin M → Fin R × Fin S₀) (hsel_inj : Function.Injective sel)
    (hX_eq : (R : ℝ) + (S₀ : ℝ) * (B : ℝ) = ((40 * B * K : ℕ) : ℝ)) :
    let pts : Fin M → ℕ × ℕ := fun i => ((sel i).1.1, (sel i).2.1)
    let X : ℝ := ((40 * B * K : ℕ) : ℝ)
    Function.Injective (fun i : Fin M => ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2) ∧
    ∀ i : Fin M, |((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2| ≤ X / 2 := by
  intro pts X
  have hkR_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro i₁ i₂ heq
    have h1 : ((pts i₁).1 : ℝ) + ((pts i₁).2 : ℝ) * (S : ℝ) / (k : ℝ) =
        ((pts i₂).1 : ℝ) + ((pts i₂).2 : ℝ) * (S : ℝ) / (k : ℝ) := by linarith
    have h2 := congrArg (· * (k : ℝ)) h1
    have hL' : (((pts i₁).1 : ℝ) + ((pts i₁).2 : ℝ) * (S : ℝ) / (k : ℝ)) * (k : ℝ) =
        (((pts i₁).1 * k + (pts i₁).2 * S : ℕ) : ℝ) := by
      push_cast; rw [add_mul, div_mul_cancel₀ _ hkR_ne]
    have hR' : (((pts i₂).1 : ℝ) + ((pts i₂).2 : ℝ) * (S : ℝ) / (k : ℝ)) * (k : ℝ) =
        (((pts i₂).1 * k + (pts i₂).2 * S : ℕ) : ℝ) := by
      push_cast; rw [add_mul, div_mul_cancel₀ _ hkR_ne]
    have hN : (pts i₁).1 * k + (pts i₁).2 * S = (pts i₂).1 * k + (pts i₂).2 * S :=
      Nat.cast_injective (hL'.symm.trans (h2.trans hR'))
    have hgx : (gridX k S (sel i₁) : ℚ) = (gridX k S (sel i₂) : ℚ) := by
      rw [gridX_nat, gridX_nat]; exact_mod_cast hN
    exact hsel_inj (gridX_injective hk_ge2 hcop hS₀_le_k hgx)
  · intro i
    rw [abs_le]
    have hr_nn : (0 : ℝ) ≤ ((pts i).1 : ℝ) := Nat.cast_nonneg _
    have hs_nn : (0 : ℝ) ≤ ((pts i).2 : ℝ) := Nat.cast_nonneg _
    have hr_le : ((pts i).1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_of_lt (sel i).1.isLt
    have hs_le : ((pts i).2 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast le_of_lt (sel i).2.isLt
    have hSk_nn : (0 : ℝ) ≤ (S : ℝ) / (k : ℝ) := by positivity
    have hprod := mul_le_mul hs_le hSk_le_B hSk_nn (Nat.cast_nonneg _)
    have hmul_rew : ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) = ((pts i).2 : ℝ) * ((S : ℝ) / (k : ℝ)) := by ring
    constructor
    · rw [hmul_rew]; nlinarith
    · rw [hmul_rew]; linarith

private theorem parameterized_routeC_linear_form_core {a B k K S : ℕ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hB2 : 2 ≤ B) (ha_lt_2B : a < 2 ^ B)
    (hK_ge : 40 + 3 * B ≤ K) (h2_le_k : 2 ^ (K - 1) ≤ k) (hk_lt_2K : k < 2 ^ K)
    (hS : 1 ≤ S) (hcop : Nat.Coprime S k) :
    Real.exp (-(15000 : ℝ) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)| := by
  by_contra hlt
  push Not at hlt
  set L : ℕ := 160 * B * K
  set R : ℕ := 20 * B * K
  set S₀ : ℕ := 20 * K
  set R₁ : ℕ := 18 * B * K
  set R₂ : ℕ := 2 * B * K + 1
  set S₁ : ℕ := 18 * K
  set S₂ : ℕ := 2 * K + 1
  set M : ℕ := K * L
  set X : ℝ := ((40 * B * K : ℕ) : ℝ)
  set Λ : ℝ := (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)
  have hK46 : 46 ≤ K := by omega
  have hpoly5 := p_poly5_le_two_pow_sub_one K hK46
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos _) h2_le_k
  have hk_ge2 : 2 ≤ k := by
    have h21 : 2 ^ 1 ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2B_le_k : 2 ^ B ≤ k :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega : B ≤ K - 1)) h2_le_k
  have hS₀_le_k : S₀ ≤ k := by
    have hK5 : K ≤ K ^ 5 := by
      have : K ^ 1 ≤ K ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      simpa using this
    have h1 : S₀ ≤ 2134 * K ^ 5 := by dsimp only [S₀]; nlinarith
    exact le_trans h1 (le_trans hpoly5 h2_le_k)
  have hS₁_le_k : S₁ ≤ k := by omega
  have hS₂_le_k : S₂ ≤ k := by omega
  have hL_pos : 1 ≤ L := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hR_ok : R₁ + R₂ - 1 ≤ R := by
    have hsum : R₁ + R₂ = R + 1 := by dsimp only [R₁, R₂, R]; ring
    omega
  have hS_ok : S₁ + S₂ - 1 ≤ S₀ := by dsimp only [S₁, S₂, S₀]; omega
  have hgrid1 : 2 * K * L ≤ R₁ * S₁ := by
    dsimp only [L, R₁, S₁]
    have h1 : 2 * K * (160 * B * K) = 320 * (B * K ^ 2) := by ring
    have h2 : 18 * B * K * (18 * K) = 324 * (B * K ^ 2) := by ring
    omega
  have hgrid2 : max L K ≤ R₂ * S₂ := by
    have hKL : K ≤ L := by
      dsimp only [L]
      have : 1 ≤ 160 * B := by omega
      nlinarith
    rw [max_eq_left hKL]
    dsimp only [L, R₂, S₂]
    have h1 : (2 * B * K + 1) * (2 * K + 1) = 4 * B * K ^ 2 + 2 * B * K + 2 * K + 1 := by ring
    have h2 : 160 * B * K ≤ 4 * B * K ^ 2 := by
      have hK40 : 40 * K ≤ K ^ 2 := by nlinarith
      have hmul := Nat.mul_le_mul_left (4 * B) hK40
      have hL' : 4 * B * (40 * K) = 160 * B * K := by ring
      omega
    omega
  obtain ⟨sel, hsel_inj, hdet_ge1⟩ :=
    schneider_exists_real_det_ge_one_param (a := a) (k := k) (S := S) (K := K) (L := L)
      (R := R) (S₀ := S₀) (R₁ := R₁) (R₂ := R₂) (S₁ := S₁) (S₂ := S₂)
      (by omega) ha_odd hk_ge2 hS hcop (by omega) hL_pos hR_ok hS_ok hgrid1 hgrid2 hS₁_le_k hS₂_le_k
  let pts : Fin M → ℕ × ℕ := fun i => ((sel i).1.1, (sel i).2.1)
  have hdet_match :
      ((Matrix.det (fun i j : Fin (K * L) =>
        schneiderMatrixParam a k S K L R S₀ (sel i) j) : ℤ) : ℝ) =
      (schneiderRealMatrixParam a k S K L pts).det := by
    have hmap := RingHom.map_det (Int.castRingHom ℝ)
      (fun i j : Fin (K * L) => schneiderMatrixParam a k S K L R S₀ (sel i) j)
    change (Int.castRingHom ℝ) _ = _
    rw [hmap]
    congr 1
    ext i j
    change ((schneiderMatrixParam a k S K L R S₀ (sel i) j : ℤ) : ℝ) =
      schneiderRealMatrixParam a k S K L pts i j
    simp only [schneiderMatrixParam, gridX, gridYParam, schneiderRealMatrixParam, Matrix.of_apply, pts]
    have hp1 : (finProdFinEquiv.symm j).1.1 = j.1 / L := rfl
    have hp2 : (finProdFinEquiv.symm j).2.1 = j.1 % L := rfl
    rw [hp1, hp2]; push_cast; rfl
  rw [hdet_match] at hdet_ge1
  have hΛ_lt_half : |Λ| < 1 / 2 := by
    have hexp_le : Real.exp (-(15000 : ℝ) * (B : ℝ) ^ 2 * (K : ℝ) ^ 4) ≤ Real.exp (-1) := by
      apply Real.exp_le_exp.mpr
      have hB2R : (1 : ℝ) ≤ (B : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hB2; nlinarith
      have hK4R : (1 : ℝ) ≤ (K : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K))
      nlinarith
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt hexp_le) (le_of_lt p_exp_neg_one_lt_half)
  have hSk_le_B : (S : ℝ) / (k : ℝ) ≤ (B : ℝ) :=
    param_Sk_le_B ha ha_lt_2B h2B_le_k hk_pos hΛ_lt_half
  have hε_half : ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * |Λ| ≤ 1 / 2 := by
    have hKS_le_k : ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) ≤ (k : ℝ) := by
      have hnat : (K - 1) * S₀ ≤ k := by
        have h1 : (K - 1) * S₀ ≤ 20 * K ^ 2 := by
          dsimp only [S₀]; have : K - 1 ≤ K := Nat.sub_le K 1; nlinarith
        have hK2 : K ^ 2 ≤ K ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
        exact le_trans h1 (le_trans (by nlinarith) (le_trans hpoly5 h2_le_k))
      exact_mod_cast hnat
    have hfac_le1 : ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hk_pos)).mpr hKS_le_k
    linarith [mul_le_mul_of_nonneg_right hfac_le1 (abs_nonneg Λ)]
  have hX_pos : (0 : ℝ) < X :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
  have hX_eq : (R : ℝ) + (S₀ : ℝ) * (B : ℝ) = X := by dsimp only [R, S₀, X]; push_cast; ring
  obtain ⟨ht_inj, ht_bnd⟩ := param_t_inj_and_bnd hk_ge2 hcop hS₀_le_k hSk_le_B sel hsel_inj hX_eq
  have hdet_ub := schneider_det_abs_le_param (by omega) hk_pos (by omega) hL_pos
    hX_pos pts (fun i => le_of_lt (sel i).2.isLt) hε_half ht_inj ht_bnd
  have hu0 := param_u0_lt_half hB2 hK_ge hk_lt_2K
  have hupert := param_upert_lt_half hB2 hK_ge h2_le_k hk_lt_2K hlt
  linarith

/-- **Uniform Pure-`ℕ` Parameterized Route-C Two-Sided Linear Form Theorem (`∀` odd `a ≥ 3`)**:
For EVERY odd `a ≥ 3` (with `B := Nat.log2 a + 1 ≥ 2`) and ALL coprime `(S, k)` with
`2 ^ (40 + 3 * B - 1) ≤ k` and `1 ≤ S`:
`Real.exp (-15000 * B ^ 2 * (Nat.log2 k + 1) ^ 4) ≤ |S * Real.log 2 - k * Real.log a|`. -/
theorem parameterized_routeC_linear_form {a k S : ℕ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1)
    (hk : 2 ^ (40 + 3 * (Nat.log2 a + 1) - 1) ≤ k)
    (hS : 1 ≤ S) (hcop : Nat.Coprime S k) :
    Real.exp (-(15000 : ℝ) * ((Nat.log2 a + 1 : ℕ) : ℝ) ^ 2 *
        ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)| := by
  have ha_lt : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
  have hB2 : 2 ≤ Nat.log2 a + 1 := by
    by_contra hlt
    have hle1 : Nat.log2 a + 1 ≤ 1 := by omega
    have hpow : 2 ^ (Nat.log2 a + 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle1
    omega
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos _) hk
  have h2_le_k : 2 ^ (Nat.log2 k + 1 - 1) ≤ k := by
    simpa using Nat.log2_self_le (by omega : k ≠ 0)
  have hk_lt : k < 2 ^ (Nat.log2 k + 1) := Nat.lt_log2_self
  have hK_ge : 40 + 3 * (Nat.log2 a + 1) ≤ Nat.log2 k + 1 := by
    have hlt2 : 2 ^ (40 + 3 * (Nat.log2 a + 1) - 1) < 2 ^ (Nat.log2 k + 1) :=
      lt_of_le_of_lt hk hk_lt
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
    omega
  exact parameterized_routeC_linear_form_core ha ha_odd hB2 ha_lt hK_ge h2_le_k hk_lt hS hcop

end ParameterizedRouteC

/-! ============================================================================
# Part 2: 45-Digit `atanh` Log Bounds & Generic Pure-`ℕ` Elimination Engine
============================================================================ -/

section Log45AndEliminationEngine

/-- Scale `10 ^ 45` for certified 45-digit natural-number log brackets (opaque `def` for fast elaboration). -/
def SCALE45 : ℕ := 1000000000000000000000000000000000000000000000

/-- Fixed-point scale `10 ^ 12` for 64-bit `gcd`-weighted fractional-gap checks. -/
def FP_SCALE : ℕ := 1000000000000

/-- Chunked `2 ^ e = 65536 ^ (e / 16) * 2 ^ (e % 16)` keeping all exponents `< 256` for fast kernel `rfl`. -/
def pow2Chunk (e : ℕ) : ℕ := 65536 ^ (e / 16) * 2 ^ (e % 16)

private theorem pow2Chunk_eq (e : ℕ) : pow2Chunk e = 2 ^ e := by
  unfold pow2Chunk
  have h6 : (65536 : ℕ) = 2 ^ 16 := by decide
  rw [h6, ← pow_mul, ← pow_add, Nat.div_add_mod]

private theorem log_ratio_from_atanh {num den xd N lo hi : ℕ}
    (hnum : 0 < num) (hden : 0 < den)
    (hratio : ((num : ℝ) / (den : ℝ)) =
      (1 + (((1 : ℚ) / (xd : ℚ) : ℚ) : ℝ)) / (1 - (((1 : ℚ) / (xd : ℚ) : ℚ) : ℝ)))
    (hx0 : (0 : ℚ) < (1 : ℚ) / (xd : ℚ)) (hx1 : (1 : ℚ) / (xd : ℚ) < 1)
    (hlo : ((lo : ℚ) / (SCALE45 : ℚ)) ≤ log2357AtanhSumRec ((1 : ℚ) / (xd : ℚ)) N)
    (hhi : log2357AtanhSumRec ((1 : ℚ) / (xd : ℚ)) N +
      2 * ((1 : ℚ) / (xd : ℚ)) ^ (2 * N + 1) /
        (((2 * N + 1 : ℕ) : ℚ) * (1 - ((1 : ℚ) / (xd : ℚ)) ^ 2)) ≤ ((hi : ℚ) / (SCALE45 : ℚ))) :
    ((lo : ℝ) / (SCALE45 : ℝ)) < Real.log (num : ℝ) - Real.log (den : ℝ) ∧
      Real.log (num : ℝ) - Real.log (den : ℝ) < ((hi : ℝ) / (SCALE45 : ℝ)) := by
  have hb := log2357_atanh_rat_bounds hx0 hx1 N hlo hhi
  rw [← hratio, Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))] at hb
  push_cast at hb
  exact hb

theorem log2_45 :
    ((693147180559945309417232121458176568075500134 : ℝ) / (SCALE45 : ℝ)) < Real.log 2 ∧
      Real.log 2 < ((693147180559945309417232121458176568075500135 : ℝ) / (SCALE45 : ℝ)) := by
  have hlo := log2_gt_lo; unfold log2NumLo at hlo
  have hhi := log2_lt_hi; unfold log2NumHi at hhi
  unfold SCALE45
  constructor <;> linarith

theorem log3_45 :
    ((1098612288668109691395245236922525704647490557 : ℝ) / (SCALE45 : ℝ)) < Real.log 3 ∧
      Real.log 3 < ((1098612288668109691395245236922525704647490558 : ℝ) / (SCALE45 : ℝ)) := by
  have hlo := log3_gt_lo; unfold log3NumLo at hlo
  have hhi := log3_lt_hi; unfold log3NumHi at hhi
  unfold SCALE45
  constructor <;> linarith

theorem log5_45 :
    ((1609437912434100374600759333226187639525601348 : ℝ) / (SCALE45 : ℝ)) < Real.log 5 ∧
      Real.log 5 < ((1609437912434100374600759333226187639525601357 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log_ratio_from_atanh (num := 81) (den := 80) (xd := 161) (N := 10)
    (lo := 12422519998557153311293128631208906762360339) (hi := 12422519998557153311293128631208906762360340) (by decide) (by decide)
    (by push_cast; norm_num) (by norm_num) (by norm_num)
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have h81 : Real.log (81 : ℝ) = 4 * Real.log 3 := by rw [show (81 : ℝ) = (3 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
  have h80 : Real.log (80 : ℝ) = 4 * Real.log 2 + Real.log 5 := by rw [show (80 : ℝ) = (2 : ℝ) ^ 4 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h_log2_45 := log2_45
  have h_log3_45 := log3_45
  unfold SCALE45 at hr h_log2_45 h_log3_45 ⊢
  constructor <;> linarith [hr.1, hr.2, h_log2_45.1, h_log2_45.2, h_log3_45.1, h_log3_45.2]

theorem log7_45 :
    ((1945910149055313305105352743443179729637084725 : ℝ) / (SCALE45 : ℝ)) < Real.log 7 ∧
      Real.log 7 < ((1945910149055313305105352743443179729637084732 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log_ratio_from_atanh (num := 2401) (den := 2400) (xd := 4801) (N := 6)
    (lo := 416579885216232738486463106935094472144980) (hi := 416579885216232738486463106935094472144981) (by decide) (by decide)
    (by push_cast; norm_num) (by norm_num) (by norm_num)
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have h2401 : Real.log (2401 : ℝ) = 4 * Real.log 7 := by rw [show (2401 : ℝ) = (7 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
  have h2400 : Real.log (2400 : ℝ) = 5 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by rw [show (2400 : ℝ) = (2 : ℝ) ^ 5 * 3 * (5 : ℝ) ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h_log2_45 := log2_45
  have h_log3_45 := log3_45
  have h_log5_45 := log5_45
  unfold SCALE45 at hr h_log2_45 h_log3_45 h_log5_45 ⊢
  constructor <;> linarith [hr.1, hr.2, h_log2_45.1, h_log2_45.2, h_log3_45.1, h_log3_45.2, h_log5_45.1, h_log5_45.2]

theorem log11_45 :
    ((2397895272798370544061943577965129299821706849 : ℝ) / (SCALE45 : ℝ)) < Real.log 11 ∧
      Real.log 11 < ((2397895272798370544061943577965129299821706857 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log_ratio_from_atanh (num := 121) (den := 120) (xd := 241) (N := 10)
    (lo := 8298802814695093876186221407015551243821392) (hi := 8298802814695093876186221407015551243821393) (by decide) (by decide)
    (by push_cast; norm_num) (by norm_num) (by norm_num)
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have h121 : Real.log (121 : ℝ) = 2 * Real.log 11 := by rw [show (121 : ℝ) = (11 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have h120 : Real.log (120 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 := by rw [show (120 : ℝ) = (2 : ℝ) ^ 3 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h_log2_45 := log2_45
  have h_log3_45 := log3_45
  have h_log5_45 := log5_45
  unfold SCALE45 at hr h_log2_45 h_log3_45 h_log5_45 ⊢
  constructor <;> linarith [hr.1, hr.2, h_log2_45.1, h_log2_45.2, h_log3_45.1, h_log3_45.2, h_log5_45.1, h_log5_45.2]

theorem log13_45 :
    ((2564949357461536736053487441565318604805267941 : ℝ) / (SCALE45 : ℝ)) < Real.log 13 ∧
      Real.log 13 < ((2564949357461536736053487441565318604805267948 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log_ratio_from_atanh (num := 169) (den := 168) (xd := 337) (N := 9)
    (lo := 5934735519814547354680538390402071099460199) (hi := 5934735519814547354680538390402071099460200) (by decide) (by decide)
    (by push_cast; norm_num) (by norm_num) (by norm_num)
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have h169 : Real.log (169 : ℝ) = 2 * Real.log 13 := by rw [show (169 : ℝ) = (13 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have h168 : Real.log (168 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 7 := by rw [show (168 : ℝ) = (2 : ℝ) ^ 3 * 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h_log2_45 := log2_45
  have h_log3_45 := log3_45
  have h_log7_45 := log7_45
  unfold SCALE45 at hr h_log2_45 h_log3_45 h_log7_45 ⊢
  constructor <;> linarith [hr.1, hr.2, h_log2_45.1, h_log2_45.2, h_log3_45.1, h_log3_45.2, h_log7_45.1, h_log7_45.2]

theorem log17_45 :
    ((2833213344056216080249534617873126535588203010 : ℝ) / (SCALE45 : ℝ)) < Real.log 17 ∧
      Real.log 17 < ((2833213344056216080249534617873126535588203015 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log_ratio_from_atanh (num := 289) (den := 288) (xd := 577) (N := 9)
    (lo := 3466207976486230622418154610318821503924237) (hi := 3466207976486230622418154610318821503924238) (by decide) (by decide)
    (by push_cast; norm_num) (by norm_num) (by norm_num)
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have h289 : Real.log (289 : ℝ) = 2 * Real.log 17 := by rw [show (289 : ℝ) = (17 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have h288 : Real.log (288 : ℝ) = 5 * Real.log 2 + 2 * Real.log 3 := by rw [show (288 : ℝ) = (2 : ℝ) ^ 5 * (3 : ℝ) ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h_log2_45 := log2_45
  have h_log3_45 := log3_45
  unfold SCALE45 at hr h_log2_45 h_log3_45 ⊢
  constructor <;> linarith [hr.1, hr.2, h_log2_45.1, h_log2_45.2, h_log3_45.1, h_log3_45.2]

theorem log19_45 :
    ((2944438979166440460009027431887853537237379256 : ℝ) / (SCALE45 : ℝ)) < Real.log 19 ∧
      Real.log 19 < ((2944438979166440460009027431887853537237379264 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log_ratio_from_atanh (num := 361) (den := 360) (xd := 721) (N := 8)
    (lo := 2773926882725234375108692329938321427675649) (hi := 2773926882725234375108692329938321427675650) (by decide) (by decide)
    (by push_cast; norm_num) (by norm_num) (by norm_num)
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have h361 : Real.log (361 : ℝ) = 2 * Real.log 19 := by rw [show (361 : ℝ) = (19 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have h360 : Real.log (360 : ℝ) = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by rw [show (360 : ℝ) = (2 : ℝ) ^ 3 * (3 : ℝ) ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h_log2_45 := log2_45
  have h_log3_45 := log3_45
  have h_log5_45 := log5_45
  unfold SCALE45 at hr h_log2_45 h_log3_45 h_log5_45 ⊢
  constructor <;> linarith [hr.1, hr.2, h_log2_45.1, h_log2_45.2, h_log3_45.1, h_log3_45.2, h_log5_45.1, h_log5_45.2]

theorem log23_45 :
    ((3135494215929149690806752831810196118442380311 : ℝ) / (SCALE45 : ℝ)) < Real.log 23 ∧
      Real.log 23 < ((3135494215929149690806752831810196118442380318 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log_ratio_from_atanh (num := 529) (den := 528) (xd := 1057) (N := 8)
    (lo := 1892148152037908487388362900030960113562680) (hi := 1892148152037908487388362900030960113562681) (by decide) (by decide)
    (by push_cast; norm_num) (by norm_num) (by norm_num)
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have h529 : Real.log (529 : ℝ) = 2 * Real.log 23 := by rw [show (529 : ℝ) = (23 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have h528 : Real.log (528 : ℝ) = 4 * Real.log 2 + Real.log 3 + Real.log 11 := by rw [show (528 : ℝ) = (2 : ℝ) ^ 4 * 3 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h_log2_45 := log2_45
  have h_log3_45 := log3_45
  have h_log11_45 := log11_45
  unfold SCALE45 at hr h_log2_45 h_log3_45 h_log11_45 ⊢
  constructor <;> linarith [hr.1, hr.2, h_log2_45.1, h_log2_45.2, h_log3_45.1, h_log3_45.2, h_log11_45.1, h_log11_45.2]

theorem log29_45 :
    ((3367295829986474027183272032361911605494512907 : ℝ) / (SCALE45 : ℝ)) < Real.log 29 ∧
      Real.log 29 < ((3367295829986474027183272032361911605494512918 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log_ratio_from_atanh (num := 841) (den := 840) (xd := 1681) (N := 7)
    (lo := 1189768135588755013490386757400432952348783) (hi := 1189768135588755013490386757400432952348784) (by decide) (by decide)
    (by push_cast; norm_num) (by norm_num) (by norm_num)
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have h841 : Real.log (841 : ℝ) = 2 * Real.log 29 := by rw [show (841 : ℝ) = (29 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have h840 : Real.log (840 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by rw [show (840 : ℝ) = (2 : ℝ) ^ 3 * 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h_log2_45 := log2_45
  have h_log3_45 := log3_45
  have h_log5_45 := log5_45
  have h_log7_45 := log7_45
  unfold SCALE45 at hr h_log2_45 h_log3_45 h_log5_45 h_log7_45 ⊢
  constructor <;> linarith [hr.1, hr.2, h_log2_45.1, h_log2_45.2, h_log3_45.1, h_log3_45.2, h_log5_45.1, h_log5_45.2, h_log7_45.1, h_log7_45.2]

theorem log15_45 :
    ((2708050201102210065996004570148713344173091905 : ℝ) / (SCALE45 : ℝ)) < Real.log 15 ∧
      Real.log 15 < ((2708050201102210065996004570148713344173091915 : ℝ) / (SCALE45 : ℝ)) := by
  have h15 : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h3 := log3_45; have h5 := log5_45
  unfold SCALE45 at h3 h5 ⊢; constructor <;> linarith

theorem log21_45 :
    ((3044522437723422996500597980365705434284575282 : ℝ) / (SCALE45 : ℝ)) < Real.log 21 ∧
      Real.log 21 < ((3044522437723422996500597980365705434284575290 : ℝ) / (SCALE45 : ℝ)) := by
  have h21 : Real.log (21 : ℝ) = Real.log 3 + Real.log 7 := by
    rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h3 := log3_45; have h7 := log7_45
  unfold SCALE45 at h3 h7 ⊢; constructor <;> linarith

theorem log25_45 :
    ((3218875824868200749201518666452375279051202696 : ℝ) / (SCALE45 : ℝ)) < Real.log 25 ∧
      Real.log 25 < ((3218875824868200749201518666452375279051202714 : ℝ) / (SCALE45 : ℝ)) := by
  have h25 : Real.log (25 : ℝ) = 2 * Real.log 5 := by
    rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have h5 := log5_45
  unfold SCALE45 at h5 ⊢; constructor <;> linarith

theorem log27_45 :
    ((3295836866004329074185735710767577113942471671 : ℝ) / (SCALE45 : ℝ)) < Real.log 27 ∧
      Real.log 27 < ((3295836866004329074185735710767577113942471674 : ℝ) / (SCALE45 : ℝ)) := by
  have h27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
  have h3 := log3_45
  unfold SCALE45 at h3 ⊢; constructor <;> linarith

/-! ### 2.2 Generic `D(a, m)` Valley Bound & Route-C `K' < 2 ^ E` Cutoff -/

private theorem Kprime_pos_of_cycle {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) :
    1 ≤ C.K / Nat.gcd C.S C.K := by
  have hK_pos : 1 ≤ C.K := C.K_pos
  have hmul : C.K = Nat.gcd C.S C.K * (C.K / Nat.gcd C.S C.K) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right C.S C.K)).symm
  exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)

private theorem Sprime_pos_of_cycle {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) :
    1 ≤ C.S / Nat.gcd C.S C.K := by
  have hS_pos : 1 ≤ C.S := by unfold AxbMCycle.S; have := C.K_pos; omega
  have hmul : C.S = Nat.gcd C.S C.K * (C.S / Nat.gcd C.S C.K) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left C.S C.K)).symm
  exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)

/-- Unified `K * log 2 < (Dnum / 100) * log (u i₀)` bound for ALL `m ≥ 1` (`b = ±1`). -/
theorem axb_K_log2_lt_D_log_u {a m Dnum La Ua : ℕ} {b : ℤ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i₀ : Fin m)
    (hloga : ((La : ℝ) / (SCALE45 : ℝ)) < Real.log (a : ℝ) ∧
      Real.log (a : ℝ) < ((Ua : ℝ) / (SCALE45 : ℝ)))
    (hD : if m = 1 then 101 ≤ Dnum
          else ∑ j ∈ Finset.range m, ((Ua : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ (Dnum : ℝ) / 100) :
    (C.K : ℝ) * Real.log 2 < ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu2 : 2 ≤ C.u i₀ := C.u_ge_two ha hb i₀
  have hlogu_pos : 0 < Real.log (C.u i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < C.u i₀))
  by_cases hm1 : m = 1
  · subst hm1
    simp only [↓reduceIte] at hD
    have hi0 : i₀ = 0 := Fin.ext (by have := i₀.2; omega)
    subst hi0
    have hK_eq : C.K = C.k 0 := by unfold AxbMCycle.K; simp
    have h2le : ((2 ^ C.K : ℕ) : ℝ) ≤ (C.u 0 : ℝ) := by
      rw [hK_eq]; exact_mod_cast C.pow_two_le_u ha ha_odd hb 0
    have hkl : (C.K : ℝ) * Real.log 2 ≤ Real.log (C.u 0 : ℝ) := by
      have := Real.log_le_log (by positivity) h2le
      simpa [Real.log_pow] using this
    have hD_gt1 : (1 : ℝ) < (Dnum : ℝ) / 100 := by
      have : (101 : ℝ) ≤ (Dnum : ℝ) := by exact_mod_cast hD
      linarith
    nlinarith
  · simp only [hm1, ↓reduceIte] at hD
    have hm2 : 2 ≤ m := by have := C.hm; omega
    have hgeom := C.K_mul_log2_lt_sum_geom_mul_log_u ha ha_odd hb hm2 i₀
    have hlog2_lo : ((693147180559945309417232121458176568075500134 : ℝ) / (SCALE45 : ℝ)) < Real.log 2 := log2_45.1
    have hth_le : Real.log (a : ℝ) / Real.log 2 ≤ (Ua : ℝ) / (693147180559945309417232121458176568075500134 : ℝ) := by
      have hL2_pos : (0 : ℝ) < (693147180559945309417232121458176568075500134 : ℝ) := by norm_num
      rw [div_le_div_iff₀ hlog2_pos hL2_pos]
      have h1 : Real.log (a : ℝ) * (693147180559945309417232121458176568075500134 : ℝ) ≤
          ((Ua : ℝ) / (SCALE45 : ℝ)) * (693147180559945309417232121458176568075500134 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_of_lt hloga.2) (le_of_lt hL2_pos)
      have h2 : ((Ua : ℝ) / (SCALE45 : ℝ)) * (693147180559945309417232121458176568075500134 : ℝ) =
          (Ua : ℝ) * ((693147180559945309417232121458176568075500134 : ℝ) / (SCALE45 : ℝ)) := by ring
      have h3 : (Ua : ℝ) * ((693147180559945309417232121458176568075500134 : ℝ) / (SCALE45 : ℝ)) ≤ (Ua : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (le_of_lt hlog2_lo) (Nat.cast_nonneg _)
      linarith
    have hsum_le : ∑ j ∈ Finset.range m, (Real.log (a : ℝ) / Real.log 2) ^ j ≤
        ∑ j ∈ Finset.range m, ((Ua : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j := by
      apply Finset.sum_le_sum
      intro j _
      have hth_nn : 0 ≤ Real.log (a : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))) (le_of_lt hlog2_pos)
      exact pow_le_pow_left₀ hth_nn hth_le j
    have hmul := mul_le_mul_of_nonneg_right (le_trans hsum_le hD) (le_of_lt hlogu_pos)
    exact lt_of_lt_of_le hgeom hmul

private theorem routeC_ind_step {B Dnum E : ℕ} (hE : 10 ≤ E)
    (hbase : Dnum * (15000 * B ^ 2 * (E + 1) ^ 4 + 4) * 1000 < 2 ^ E * 69314) :
    ∀ t : ℕ, E + 1 ≤ t → Dnum * (15000 * B ^ 2 * t ^ 4 + 4) * 1000 < 2 ^ (t - 1) * 69314 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => simpa using hbase
  | succ n hn ih =>
    have hn10 : 10 ≤ n := by omega
    have hpow4 : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by
      have hn2 : 10 * n ≤ n ^ 2 := by nlinarith
      have hn3 : 10 * n ^ 2 ≤ n ^ 3 := by nlinarith
      have hn4 : 10 * n ^ 3 ≤ n ^ 4 := by nlinarith
      nlinarith
    have hstep : 15000 * B ^ 2 * (n + 1) ^ 4 + 4 ≤ 2 * (15000 * B ^ 2 * n ^ 4 + 4) := by
      have hmul := Nat.mul_le_mul_left (15000 * B ^ 2) hpow4
      have hrew : 15000 * B ^ 2 * (2 * n ^ 4) = 2 * (15000 * B ^ 2 * n ^ 4) := by ring
      omega
    have h2 : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hsub, pow_succ']
    calc Dnum * (15000 * B ^ 2 * (n + 1) ^ 4 + 4) * 1000
        ≤ Dnum * (2 * (15000 * B ^ 2 * n ^ 4 + 4)) * 1000 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep)
      _ = 2 * (Dnum * (15000 * B ^ 2 * n ^ 4 + 4) * 1000) := by ring
      _ < 2 * (2 ^ (n - 1) * 69314) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (n + 1 - 1) * 69314 := by rw [h2]; ring

/-- **Generic 1-Step Parameterized Route-C `gcd`-Reduced Cutoff**:
For ANY `C : AxbMCycle a b m` (`a ≥ 5` odd, `b = ±1`, `1 ≤ m ≤ 27`), certifies
`C.K / Nat.gcd C.S C.K < 2 ^ E` from a single pure-`ℕ` inequality! -/
theorem routeC_Kprime_lt_two_pow {a m Dnum E : ℕ} {b : ℤ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1) (hm27 : 2 * m ≤ 54)
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hD_bound : (C.K : ℝ) * Real.log 2 < ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ))
    (hE_ge : 40 + 3 * (Nat.log2 a + 1) ≤ E)
    (hcut : Dnum * (15000 * (Nat.log2 a + 1) ^ 2 * (E + 1) ^ 4 + 4) * 1000 < 2 ^ E * 69314) :
    C.K / Nat.gcd C.S C.K < 2 ^ E := by
  set B : ℕ := Nat.log2 a + 1
  set g : ℕ := Nat.gcd C.S C.K
  set S' : ℕ := C.S / g
  set K' : ℕ := C.K / g
  have hK_pos : 1 ≤ C.K := C.K_pos
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right C.S (by omega)
  have hS_eq : C.S = g * S' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left C.S C.K)).symm
  have hK_eq : C.K = g * K' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right C.S C.K)).symm
  have hS'_pos : 1 ≤ S' := Sprime_pos_of_cycle C
  have hK'_pos : 1 ≤ K' := Kprime_pos_of_cycle C
  have hK'_le_K : K' ≤ C.K := Nat.div_le_self C.K g
  have hcop : Nat.Coprime S' K' := Nat.coprime_div_gcd_div_gcd (by omega : 0 < g)
  by_contra hge
  have h2E_le_K' : 2 ^ E ≤ K' := by omega
  set t : ℕ := Nat.log2 K' + 1
  have hK'_lt_2t : K' < 2 ^ t := Nat.lt_log2_self
  have h2t1_le_K' : 2 ^ (t - 1) ≤ K' := by
    have h := Nat.log2_self_le (by omega : K' ≠ 0)
    simpa [t] using h
  have ht_ge : E + 1 ≤ t := by
    have hlt2 : 2 ^ E < 2 ^ t := lt_of_le_of_lt h2E_le_K' hK'_lt_2t
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
    omega
  have hK0_le_K' : 2 ^ (40 + 3 * B - 1) ≤ K' :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega : 40 + 3 * B - 1 ≤ E)) h2E_le_K'
  have hrc := parameterized_routeC_linear_form (by omega) ha_odd hK0_le_K' hS'_pos hcop
  have hu2 : 2 ≤ C.u i₀ := C.u_ge_two ha hb i₀
  have huR_pos : (0 : ℝ) < (C.u i₀ : ℝ) := by positivity
  have hu1_pos : (0 : ℝ) < (C.u i₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (C.u i₀ : ℝ) := by exact_mod_cast hu2
    linarith
  have hgap_ub : |(S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ)| <
      (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hscale : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) =
        (g : ℝ) * ((S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ)) := by
      have hSR : (C.S : ℝ) = (g : ℝ) * (S' : ℝ) := by exact_mod_cast hS_eq
      have hKR : (C.K : ℝ) = (g : ℝ) * (K' : ℝ) := by exact_mod_cast hK_eq
      rw [hSR, hKR]; ring
    have hscale_m : (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 =
        (g : ℝ) * ((K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2) := by linarith [hscale]
    rcases hb with rfl | rfl
    · have hp := C.plus_product_and_linear_form ha ha_odd i₀ hmin
      have hpos' : 0 < (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) := by
        rw [hscale] at hp; nlinarith
      rw [abs_of_pos hpos']
      have hle_g : (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) ≤
          (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) := by
        rw [hscale]; nlinarith
      exact lt_of_le_of_lt hle_g hp.2.2.2
    · have hm := C.minus_product_and_linear_form ha ha_odd i₀ hmin
      have hpos_m : 0 < (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 := by
        rw [hscale_m] at hm; nlinarith
      rw [abs_of_neg (by linarith)]
      have hle_g : -((S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ)) ≤
          (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 := by
        rw [hscale_m]; nlinarith
      have hdiv_lt : (m : ℝ) / (C.u i₀ : ℝ) ≤ (m : ℝ) / ((C.u i₀ : ℝ) - 1) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg m) hu1_pos (by linarith)
      exact lt_of_le_of_lt hle_g (lt_of_lt_of_le hm.2.2.2 hdiv_lt)
  have h2m_div : (m : ℝ) / ((C.u i₀ : ℝ) - 1) ≤ (2 * (m : ℝ)) / (C.u i₀ : ℝ) := by
    rw [div_le_div_iff₀ hu1_pos huR_pos]
    have huR2 : (2 : ℝ) ≤ (C.u i₀ : ℝ) := by exact_mod_cast hu2
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have h2m_lt_e4 : (2 : ℝ) * (m : ℝ) < Real.exp 4 := by
    have he4 : (54 : ℝ) < Real.exp 4 := by
      have h1 : (27182 / 10000 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ p_exp_one_gt_27182 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul, mul_one] at h1
      have hnum : (54 : ℝ) ≤ (27182 / 10000 : ℝ) ^ 4 := by norm_num
      linarith
    have hmR : (2 : ℝ) * (m : ℝ) ≤ 54 := by exact_mod_cast hm27
    linarith
  have hdiv_lt_e4 : (2 * (m : ℝ)) / (C.u i₀ : ℝ) < Real.exp 4 / (C.u i₀ : ℝ) :=
    div_lt_div_of_pos_right h2m_lt_e4 huR_pos
  have hexp_lt : Real.exp (-(15000 : ℝ) * (B : ℝ) ^ 2 * (t : ℝ) ^ 4) < Real.exp 4 / (C.u i₀ : ℝ) :=
    lt_of_le_of_lt hrc (lt_trans (lt_of_lt_of_le hgap_ub h2m_div) hdiv_lt_e4)
  have hu_lt_exp : (C.u i₀ : ℝ) < Real.exp (15000 * (B : ℝ) ^ 2 * (t : ℝ) ^ 4 + 4) := by
    have hmul := mul_lt_mul_of_pos_right hexp_lt huR_pos
    rw [div_mul_cancel₀ _ (ne_of_gt huR_pos)] at hmul
    have hpos_e := Real.exp_pos (15000 * (B : ℝ) ^ 2 * (t : ℝ) ^ 4)
    have hmul2 := mul_lt_mul_of_pos_left hmul hpos_e
    rw [← mul_assoc, ← Real.exp_add, show (15000 : ℝ) * (B : ℝ) ^ 2 * (t : ℝ) ^ 4 +
      -(15000 : ℝ) * (B : ℝ) ^ 2 * (t : ℝ) ^ 4 = 0 by ring, Real.exp_zero, one_mul,
      ← Real.exp_add] at hmul2
    exact hmul2
  have hlogu_lt : Real.log (C.u i₀ : ℝ) < 15000 * (B : ℝ) ^ 2 * (t : ℝ) ^ 4 + 4 := by
    have := Real.log_lt_log huR_pos hu_lt_exp
    rwa [Real.log_exp] at this
  have hK'_log : ((2 ^ (t - 1) : ℕ) : ℝ) * (69314 / 100000 : ℝ) < (C.K : ℝ) * Real.log 2 := by
    have h1 : ((2 ^ (t - 1) : ℕ) : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast le_trans h2t1_le_K' hK'_le_K
    have h2 : ((2 ^ (t - 1) : ℕ) : ℝ) * (69314 / 100000 : ℝ) < ((2 ^ (t - 1) : ℕ) : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left p_log2_gt_69314 (by positivity)
    have h3 : ((2 ^ (t - 1) : ℕ) : ℝ) * Real.log 2 ≤ (C.K : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.log_pos (by norm_num)))
    exact lt_of_lt_of_le h2 h3
  have hD_pos : (0 : ℝ) < (Dnum : ℝ) / 100 := by
    have hK_log_pos : 0 < (C.K : ℝ) * Real.log 2 :=
      mul_pos (by exact_mod_cast hK_pos) (Real.log_pos (by norm_num))
    have hlogu_pos : 0 < Real.log (C.u i₀ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < C.u i₀))
    by_contra hle
    have hle' : (Dnum : ℝ) / 100 ≤ 0 := not_lt.mp hle
    have : ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle' (le_of_lt hlogu_pos)
    linarith
  have hcombR : ((2 ^ (t - 1) : ℕ) : ℝ) * (69314 / 100000 : ℝ) <
      ((Dnum : ℝ) / 100) * (15000 * (B : ℝ) ^ 2 * (t : ℝ) ^ 4 + 4) :=
    lt_trans hK'_log (lt_trans hD_bound (mul_lt_mul_of_pos_left hlogu_lt hD_pos))
  have hcombN : 2 ^ (t - 1) * 69314 < Dnum * (15000 * B ^ 2 * t ^ 4 + 4) * 1000 := by
    have hmul := mul_lt_mul_of_pos_right hcombR (by norm_num : (0 : ℝ) < 100000)
    have hR : ((2 ^ (t - 1) * 69314 : ℕ) : ℝ) < ((Dnum * (15000 * B ^ 2 * t ^ 4 + 4) * 1000 : ℕ) : ℝ) := by
      push_cast at hmul ⊢; ring_nf at hmul ⊢; linarith
    exact_mod_cast hR
  have hcontra := routeC_ind_step (by omega : 10 ≤ E) hcut t ht_ge
  omega

/-! ### 2.3 Pure-`ℕ` Unimodular Farey Chain Verifier (`checkFareyChain`) -/

/-- Pure-`ℕ` 7-tuple Farey bracket check eliminating `K' ∈ [lo, curHi]` for BOTH `b = ±1`. -/
def checkFareyBracket (m Dnum L2 U2 La Ua curHi lo pL qL pR qR eL eR : ℕ) : Bool :=
  let gL := qL * La - pL * U2
  let gR := pR * L2 - qR * Ua
  decide (1 ≤ lo) && decide (1 ≤ qL) && decide (1 ≤ qR) &&
  decide (pR * qL = pL * qR + 1) &&
  decide (curHi ≤ qL + qR - 1) && decide (lo ≤ curHi) &&
  decide (pL * U2 < qL * La) && decide (qR * Ua < pR * L2) &&
  decide ((m * qL * SCALE45) ^ 4 ≤ pow2Chunk eL * (lo * gL) ^ 4) &&
  decide ((lo * gR + m * qR * SCALE45) ^ 4 ≤ pow2Chunk eR * (lo * gR) ^ 4) &&
  decide (eL * Dnum ≤ 400 * lo) && decide (eR * Dnum ≤ 400 * lo)

/-- Recursive pure-`ℕ` Farey chain verifier reducing `curHi` down to `targetLo`. -/
def checkFareyChain (m Dnum L2 U2 La Ua : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | curHi, targetLo, [] => decide (curHi ≤ targetLo)
  | curHi, targetLo, (lo, pL, qL, pR, qR, eL, eR) :: rest =>
      checkFareyBracket m Dnum L2 U2 La Ua curHi lo pL qL pR qR eL eR &&
      checkFareyChain m Dnum L2 U2 La Ua (lo - 1) targetLo rest

private theorem farey_bracket_elim_plus {a m Dnum La Ua curHi lo pL qL pR qR eR : ℕ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (C : AxbMCycle a 1 m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hloga : ((La : ℝ) / (SCALE45 : ℝ)) < Real.log (a : ℝ) ∧
      Real.log (a : ℝ) < ((Ua : ℝ) / (SCALE45 : ℝ)))
    (hD_bound : (C.K : ℝ) * Real.log 2 < ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ))
    (hlo1 : 1 ≤ lo) (hqL1 : 1 ≤ qL) (hqR1 : 1 ≤ qR)
    (huni : pR * qL = pL * qR + 1) (hcurHi_le : curHi ≤ qL + qR - 1)
    (hL_ok : pL * 693147180559945309417232121458176568075500135 < qL * La)
    (hR_ok : qR * Ua < pR * 693147180559945309417232121458176568075500134)
    (heR_pow : (lo * (pR * 693147180559945309417232121458176568075500134 - qR * Ua) + m * qR * SCALE45) ^ 4 ≤
      2 ^ eR * (lo * (pR * 693147180559945309417232121458176568075500134 - qR * Ua)) ^ 4)
    (heR_D : eR * Dnum ≤ 400 * lo)
    (hK'_lo : lo ≤ C.K / Nat.gcd C.S C.K) (hK'_hi : C.K / Nat.gcd C.S C.K ≤ curHi) : False := by
  set g : ℕ := Nat.gcd C.S C.K
  set S' : ℕ := C.S / g
  set K' : ℕ := C.K / g
  have hK_pos : 1 ≤ C.K := C.K_pos
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right C.S (by omega)
  have hS_eq : C.S = g * S' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left C.S C.K)).symm
  have hK_eq : C.K = g * K' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right C.S C.K)).symm
  have hK'_le_K : K' ≤ C.K := Nat.div_le_self C.K g
  have hK'_lt_sum : K' < qL + qR := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS45_pos : (0 : ℝ) < (SCALE45 : ℝ) := by unfold SCALE45; norm_num
  have hL2 := log2_45.1; have hU2 := log2_45.2
  have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hgR_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hscale : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) =
      (g : ℝ) * ((S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ)) := by
    have hSR : (C.S : ℝ) = (g : ℝ) * (S' : ℝ) := by exact_mod_cast hS_eq
    have hKR : (C.K : ℝ) = (g : ℝ) * (K' : ℝ) := by exact_mod_cast hK_eq
    rw [hSR, hKR]; ring
  have hlo_log2 : (lo : ℝ) * Real.log 2 < ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ) := by
    have h1 : (lo : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast le_trans hK'_lo hK'_le_K
    have h2 : (lo : ℝ) * Real.log 2 ≤ (C.K : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
    exact lt_of_le_of_lt h2 hD_bound
  have hu2 : 2 ≤ C.u i₀ := C.u_ge_two ha (Or.inl rfl) i₀
  have huR_pos : (0 : ℝ) < (C.u i₀ : ℝ) := by positivity
  have hp := C.plus_product_and_linear_form ha ha_odd i₀ hmin
  have hpos' : 0 < (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) := by
    have h1 := hp.2.2.1; rw [hscale] at h1
    exact (mul_pos_iff_of_pos_left hgR_pos).mp h1
  have hgap' : (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) < (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    have hle : (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) ≤
        (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) := by
      rw [hscale]
      have := mul_le_mul_of_nonneg_right hgR (le_of_lt hpos')
      linarith
    exact lt_of_le_of_lt hle hp.2.2.2
  have hL_real : (pL : ℝ) * Real.log 2 < (qL : ℝ) * Real.log (a : ℝ) := by
    have h1 : (pL : ℝ) * Real.log 2 ≤ (pL : ℝ) * ((693147180559945309417232121458176568075500135 : ℝ) / (SCALE45 : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hU2) (Nat.cast_nonneg _)
    have h2 : (qL : ℝ) * ((La : ℝ) / (SCALE45 : ℝ)) ≤ (qL : ℝ) * Real.log (a : ℝ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hloga.1) (Nat.cast_nonneg _)
    have h3 : ((pL * 693147180559945309417232121458176568075500135 : ℕ) : ℝ) < ((qL * La : ℕ) : ℝ) := by exact_mod_cast hL_ok
    push_cast at h3
    have h4 : (pL : ℝ) * ((693147180559945309417232121458176568075500135 : ℝ) / (SCALE45 : ℝ)) <
        (qL : ℝ) * ((La : ℝ) / (SCALE45 : ℝ)) := by
      rw [← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right h3 hS45_pos
    linarith
  have hS'qL_gt : pL * K' < S' * qL := by
    have hR : ((pL * K' : ℕ) : ℝ) * Real.log 2 < ((S' * qL : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      have h1 : (K' : ℝ) * ((pL : ℝ) * Real.log 2) < (K' : ℝ) * ((qL : ℝ) * Real.log (a : ℝ)) :=
        mul_lt_mul_of_pos_left hL_real (by exact_mod_cast (by omega : 0 < K'))
      have h2 : (qL : ℝ) * ((K' : ℝ) * Real.log (a : ℝ)) < (qL : ℝ) * ((S' : ℝ) * Real.log 2) :=
        mul_lt_mul_of_pos_left (by linarith) (by exact_mod_cast (by omega : 0 < qL))
      linarith
    have hR' : ((pL * K' : ℕ) : ℝ) < ((S' * qL : ℕ) : ℝ) := lt_of_mul_lt_mul_right hR (le_of_lt hlog2_pos)
    exact_mod_cast hR'
  have hS'qR_ge : pR * K' ≤ S' * qR := by
    by_contra hlt
    have h1 : pL * K' + 1 ≤ S' * qL := by omega
    have h2 : S' * qR + 1 ≤ pR * K' := by omega
    have hm1 : qR * (pL * K' + 1) ≤ qR * (S' * qL) := Nat.mul_le_mul_left qR h1
    have hm2 : qL * (S' * qR + 1) ≤ qL * (pR * K') := Nat.mul_le_mul_left qL h2
    have hcomb : qR * pL * K' + qR + qL ≤ qL * pR * K' := by
      have he1 : qR * (pL * K' + 1) = qR * pL * K' + qR := by ring
      have he2 : qR * (S' * qL) = qL * (S' * qR) := by ring
      have he3 : qL * (S' * qR + 1) = qL * (S' * qR) + qL := by ring
      have he4 : qL * (pR * K') = qL * pR * K' := by ring
      omega
    have hdiff : qL * pR * K' = qR * pL * K' + K' := by
      calc qL * pR * K' = (pR * qL) * K' := by ring
        _ = (pL * qR + 1) * K' := by rw [huni]
        _ = qR * pL * K' + K' := by ring
    omega
  set gR := pR * 693147180559945309417232121458176568075500134 - qR * Ua
  have hgR_pos : 0 < gR := by omega
  have hR_gap : ((gR : ℝ) / (SCALE45 : ℝ)) < (pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ) := by
    have h1 : (pR : ℝ) * ((693147180559945309417232121458176568075500134 : ℝ) / (SCALE45 : ℝ)) ≤ (pR : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hL2) (Nat.cast_nonneg _)
    have h2 : (qR : ℝ) * Real.log (a : ℝ) < (qR : ℝ) * ((Ua : ℝ) / (SCALE45 : ℝ)) :=
      mul_lt_mul_of_pos_left hloga.2 (by exact_mod_cast (by omega : 0 < qR))
    have hsub : (gR : ℝ) = (pR : ℝ) * (693147180559945309417232121458176568075500134 : ℝ) - (qR : ℝ) * (Ua : ℝ) := by
      have hle : qR * Ua ≤ pR * 693147180559945309417232121458176568075500134 := le_of_lt hR_ok
      have hZ : ((gR : ℕ) : ℝ) = ((pR * 693147180559945309417232121458176568075500134 - qR * Ua : ℕ) : ℝ) := rfl
      rw [hZ, Nat.cast_sub hle]; push_cast; ring
    rw [hsub, sub_div, mul_div_assoc, mul_div_assoc]; linarith
  have hqR_pos : (0 : ℝ) < (qR : ℝ) := by exact_mod_cast (by omega : 0 < qR)
  have hlo_gap : ((lo : ℝ) * (gR : ℝ)) / ((qR : ℝ) * (SCALE45 : ℝ)) <
      (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) := by
    have hS'_ge : (pR : ℝ) * (K' : ℝ) ≤ (S' : ℝ) * (qR : ℝ) := by exact_mod_cast hS'qR_ge
    have h1 : (K' : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) ≤
        (qR : ℝ) * ((S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ)) := by
      have hmul2 := mul_le_mul_of_nonneg_right hS'_ge (le_of_lt hlog2_pos)
      linarith
    have h2 : (lo : ℝ) * ((gR : ℝ) / (SCALE45 : ℝ)) <
        (K' : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) := by
      have hloK : (lo : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'_lo
      have h2a := mul_lt_mul_of_pos_left hR_gap (by exact_mod_cast (by omega : 0 < lo) : (0 : ℝ) < (lo : ℝ))
      have h2b := mul_le_mul_of_nonneg_right hloK (le_of_lt (lt_trans (by positivity) hR_gap))
      exact lt_of_lt_of_le h2a h2b
    rw [div_lt_iff₀ (mul_pos hqR_pos hS45_pos)]
    have h3 := mul_lt_mul_of_pos_right (lt_of_lt_of_le h2 h1) hS45_pos
    rw [mul_div_assoc', div_mul_cancel₀ _ (ne_of_gt hS45_pos)] at h3
    linarith
  have hu1_pos : (0 : ℝ) < (C.u i₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (C.u i₀ : ℝ) := by exact_mod_cast hu2
    linarith
  have hu_lt : (C.u i₀ : ℝ) < ((lo : ℝ) * (gR : ℝ) + (m : ℝ) * (qR : ℝ) * (SCALE45 : ℝ)) /
      ((lo : ℝ) * (gR : ℝ)) := by
    have hlt := lt_trans hlo_gap hgap'
    rw [div_lt_div_iff₀ (mul_pos hqR_pos hS45_pos) hu1_pos] at hlt
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (lo : ℝ) * (gR : ℝ))]
    linarith
  have hu4_lt : (C.u i₀ : ℝ) ^ 4 < (2 : ℝ) ^ eR := by
    have hpow4 := pow_lt_pow_left₀ hu_lt (le_of_lt huR_pos) (by decide : 4 ≠ 0)
    rw [div_pow] at hpow4
    have hleR : (((lo : ℝ) * (gR : ℝ) + (m : ℝ) * (qR : ℝ) * (SCALE45 : ℝ)) ^ 4) /
        ((lo : ℝ) * (gR : ℝ)) ^ 4 ≤ (2 : ℝ) ^ eR := by
      rw [div_le_iff₀ (by positivity)]
      have hN : (((lo * gR + m * qR * SCALE45) ^ 4 : ℕ) : ℝ) ≤
          ((2 ^ eR * (lo * gR) ^ 4 : ℕ) : ℝ) := by exact_mod_cast heR_pow
      push_cast at hN; linarith
    exact lt_of_lt_of_le hpow4 hleR
  have h4log : 4 * Real.log (C.u i₀ : ℝ) < (eR : ℝ) * Real.log 2 := by
    have := Real.log_lt_log (by positivity) hu4_lt
    rw [Real.log_pow, Real.log_pow] at this; push_cast at this; linarith
  have heR_D_R : (eR : ℝ) * (Dnum : ℝ) ≤ 400 * (lo : ℝ) := by exact_mod_cast heR_D
  have hmul := mul_le_mul_of_nonneg_right heR_D_R (le_of_lt hlog2_pos)
  have h1 : ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ) ≤
      ((Dnum : ℝ) / 100) * (((eR : ℝ) / 4) * Real.log 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : ((Dnum : ℝ) / 100) * (((eR : ℝ) / 4) * Real.log 2) =
      (((eR : ℝ) * (Dnum : ℝ)) * Real.log 2) / 400 := by ring
  have h3 : (((eR : ℝ) * (Dnum : ℝ)) * Real.log 2) / 400 ≤ (lo : ℝ) * Real.log 2 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 400)]; linarith
  linarith

private theorem farey_bracket_elim_minus {a m Dnum La Ua curHi lo pL qL pR qR eL : ℕ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (C : AxbMCycle a (-1) m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hloga : ((La : ℝ) / (SCALE45 : ℝ)) < Real.log (a : ℝ) ∧
      Real.log (a : ℝ) < ((Ua : ℝ) / (SCALE45 : ℝ)))
    (hD_bound : (C.K : ℝ) * Real.log 2 < ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ))
    (hlo1 : 1 ≤ lo) (hqL1 : 1 ≤ qL) (hqR1 : 1 ≤ qR)
    (huni : pR * qL = pL * qR + 1) (hcurHi_le : curHi ≤ qL + qR - 1)
    (hL_ok : pL * 693147180559945309417232121458176568075500135 < qL * La)
    (hR_ok : qR * Ua < pR * 693147180559945309417232121458176568075500134)
    (heL_pow : (m * qL * SCALE45) ^ 4 ≤
      2 ^ eL * (lo * (qL * La - pL * 693147180559945309417232121458176568075500135)) ^ 4)
    (heL_D : eL * Dnum ≤ 400 * lo)
    (hK'_lo : lo ≤ C.K / Nat.gcd C.S C.K) (hK'_hi : C.K / Nat.gcd C.S C.K ≤ curHi) : False := by
  set g : ℕ := Nat.gcd C.S C.K
  set S' : ℕ := C.S / g
  set K' : ℕ := C.K / g
  have hK_pos : 1 ≤ C.K := C.K_pos
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right C.S (by omega)
  have hS_eq : C.S = g * S' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left C.S C.K)).symm
  have hK_eq : C.K = g * K' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right C.S C.K)).symm
  have hK'_le_K : K' ≤ C.K := Nat.div_le_self C.K g
  have hK'_lt_sum : K' < qL + qR := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS45_pos : (0 : ℝ) < (SCALE45 : ℝ) := by unfold SCALE45; norm_num
  have hL2 := log2_45.1; have hU2 := log2_45.2
  have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hgR_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hscale_m : (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 =
      (g : ℝ) * ((K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2) := by
    have hSR : (C.S : ℝ) = (g : ℝ) * (S' : ℝ) := by exact_mod_cast hS_eq
    have hKR : (C.K : ℝ) = (g : ℝ) * (K' : ℝ) := by exact_mod_cast hK_eq
    rw [hSR, hKR]; ring
  have hlo_log2 : (lo : ℝ) * Real.log 2 < ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ) := by
    have h1 : (lo : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast le_trans hK'_lo hK'_le_K
    have h2 : (lo : ℝ) * Real.log 2 ≤ (C.K : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
    exact lt_of_le_of_lt h2 hD_bound
  have hu2 : 2 ≤ C.u i₀ := C.u_ge_two ha (Or.inr rfl) i₀
  have huR_pos : (0 : ℝ) < (C.u i₀ : ℝ) := by positivity
  have hm := C.minus_product_and_linear_form ha ha_odd i₀ hmin
  have hpos' : 0 < (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 := by
    have h1 := hm.2.2.1; rw [hscale_m] at h1
    exact (mul_pos_iff_of_pos_left hgR_pos).mp h1
  have hgap' : (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 < (m : ℝ) / (C.u i₀ : ℝ) := by
    have hle : (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 ≤
        (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 := by
      rw [hscale_m]
      have := mul_le_mul_of_nonneg_right hgR (le_of_lt hpos')
      linarith
    exact lt_of_le_of_lt hle hm.2.2.2
  have hR_real : (qR : ℝ) * Real.log (a : ℝ) < (pR : ℝ) * Real.log 2 := by
    have h1 : (qR : ℝ) * Real.log (a : ℝ) ≤ (qR : ℝ) * ((Ua : ℝ) / (SCALE45 : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hloga.2) (Nat.cast_nonneg _)
    have h2 : (pR : ℝ) * ((693147180559945309417232121458176568075500134 : ℝ) / (SCALE45 : ℝ)) ≤ (pR : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hL2) (Nat.cast_nonneg _)
    have h3 : ((qR * Ua : ℕ) : ℝ) < ((pR * 693147180559945309417232121458176568075500134 : ℕ) : ℝ) := by exact_mod_cast hR_ok
    push_cast at h3
    have h4 : (qR : ℝ) * ((Ua : ℝ) / (SCALE45 : ℝ)) <
        (pR : ℝ) * ((693147180559945309417232121458176568075500134 : ℝ) / (SCALE45 : ℝ)) := by
      rw [← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right h3 hS45_pos
    linarith
  have hS'qR_lt : S' * qR < pR * K' := by
    have hR : ((S' * qR : ℕ) : ℝ) * Real.log 2 < ((pR * K' : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      have h1 : (qR : ℝ) * ((S' : ℝ) * Real.log 2) < (qR : ℝ) * ((K' : ℝ) * Real.log (a : ℝ)) :=
        mul_lt_mul_of_pos_left (by linarith) (by exact_mod_cast (by omega : 0 < qR))
      have h2 : (K' : ℝ) * ((qR : ℝ) * Real.log (a : ℝ)) < (K' : ℝ) * ((pR : ℝ) * Real.log 2) :=
        mul_lt_mul_of_pos_left hR_real (by exact_mod_cast (by omega : 0 < K'))
      linarith
    have hR' : ((S' * qR : ℕ) : ℝ) < ((pR * K' : ℕ) : ℝ) := lt_of_mul_lt_mul_right hR (le_of_lt hlog2_pos)
    exact_mod_cast hR'
  have hS'qL_le : S' * qL ≤ pL * K' := by
    by_contra hgt
    have h1 : pL * K' + 1 ≤ S' * qL := by omega
    have h2 : S' * qR + 1 ≤ pR * K' := by omega
    have hm1 : qR * (pL * K' + 1) ≤ qR * (S' * qL) := Nat.mul_le_mul_left qR h1
    have hm2 : qL * (S' * qR + 1) ≤ qL * (pR * K') := Nat.mul_le_mul_left qL h2
    have hcomb : qR * pL * K' + qR + qL ≤ qL * pR * K' := by
      have he1 : qR * (pL * K' + 1) = qR * pL * K' + qR := by ring
      have he2 : qR * (S' * qL) = qL * (S' * qR) := by ring
      have he3 : qL * (S' * qR + 1) = qL * (S' * qR) + qL := by ring
      have he4 : qL * (pR * K') = qL * pR * K' := by ring
      omega
    have hdiff : qL * pR * K' = qR * pL * K' + K' := by
      calc qL * pR * K' = (pR * qL) * K' := by ring
        _ = (pL * qR + 1) * K' := by rw [huni]
        _ = qR * pL * K' + K' := by ring
    omega
  set gL := qL * La - pL * 693147180559945309417232121458176568075500135
  have hgL_pos : 0 < gL := by omega
  have hL_gap : ((gL : ℝ) / (SCALE45 : ℝ)) < (qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2 := by
    have h1 : (qL : ℝ) * ((La : ℝ) / (SCALE45 : ℝ)) < (qL : ℝ) * Real.log (a : ℝ) :=
      mul_lt_mul_of_pos_left hloga.1 (by exact_mod_cast (by omega : 0 < qL))
    have h2 : (pL : ℝ) * Real.log 2 ≤ (pL : ℝ) * ((693147180559945309417232121458176568075500135 : ℝ) / (SCALE45 : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hU2) (Nat.cast_nonneg _)
    have hsub : (gL : ℝ) = (qL : ℝ) * (La : ℝ) - (pL : ℝ) * (693147180559945309417232121458176568075500135 : ℝ) := by
      have hle : pL * 693147180559945309417232121458176568075500135 ≤ qL * La := le_of_lt hL_ok
      have hZ : ((gL : ℕ) : ℝ) = ((qL * La - pL * 693147180559945309417232121458176568075500135 : ℕ) : ℝ) := rfl
      rw [hZ, Nat.cast_sub hle]; push_cast; ring
    rw [hsub, sub_div, mul_div_assoc, mul_div_assoc]; linarith
  have hqL_pos : (0 : ℝ) < (qL : ℝ) := by exact_mod_cast (by omega : 0 < qL)
  have hlo_gap : ((lo : ℝ) * (gL : ℝ)) / ((qL : ℝ) * (SCALE45 : ℝ)) <
      (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 := by
    have hS'_le : (S' : ℝ) * (qL : ℝ) ≤ (pL : ℝ) * (K' : ℝ) := by exact_mod_cast hS'qL_le
    have h1 : (K' : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) ≤
        (qL : ℝ) * ((K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2) := by
      have hmul2 := mul_le_mul_of_nonneg_right hS'_le (le_of_lt hlog2_pos)
      linarith
    have h2 : (lo : ℝ) * ((gL : ℝ) / (SCALE45 : ℝ)) <
        (K' : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) := by
      have hloK : (lo : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'_lo
      have h2a := mul_lt_mul_of_pos_left hL_gap (by exact_mod_cast (by omega : 0 < lo) : (0 : ℝ) < (lo : ℝ))
      have h2b := mul_le_mul_of_nonneg_right hloK (le_of_lt (lt_trans (by positivity) hL_gap))
      exact lt_of_lt_of_le h2a h2b
    rw [div_lt_iff₀ (mul_pos hqL_pos hS45_pos)]
    have h3 := mul_lt_mul_of_pos_right (lt_of_lt_of_le h2 h1) hS45_pos
    rw [mul_div_assoc', div_mul_cancel₀ _ (ne_of_gt hS45_pos)] at h3
    linarith
  have hu_lt : (C.u i₀ : ℝ) < ((m : ℝ) * (qL : ℝ) * (SCALE45 : ℝ)) / ((lo : ℝ) * (gL : ℝ)) := by
    have hlt := lt_trans hlo_gap hgap'
    rw [div_lt_div_iff₀ (mul_pos hqL_pos hS45_pos) huR_pos] at hlt
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (lo : ℝ) * (gL : ℝ))]
    linarith
  have hu4_lt : (C.u i₀ : ℝ) ^ 4 < (2 : ℝ) ^ eL := by
    have hpow4 := pow_lt_pow_left₀ hu_lt (le_of_lt huR_pos) (by decide : 4 ≠ 0)
    rw [div_pow] at hpow4
    have hleL : (((m : ℝ) * (qL : ℝ) * (SCALE45 : ℝ)) ^ 4) / ((lo : ℝ) * (gL : ℝ)) ^ 4 ≤ (2 : ℝ) ^ eL := by
      rw [div_le_iff₀ (by positivity)]
      have hN : (((m * qL * SCALE45) ^ 4 : ℕ) : ℝ) ≤ ((2 ^ eL * (lo * gL) ^ 4 : ℕ) : ℝ) := by
        exact_mod_cast heL_pow
      push_cast at hN; linarith
    exact lt_of_lt_of_le hpow4 hleL
  have h4log : 4 * Real.log (C.u i₀ : ℝ) < (eL : ℝ) * Real.log 2 := by
    have := Real.log_lt_log (by positivity) hu4_lt
    rw [Real.log_pow, Real.log_pow] at this; push_cast at this; linarith
  have heL_D_R : (eL : ℝ) * (Dnum : ℝ) ≤ 400 * (lo : ℝ) := by exact_mod_cast heL_D
  have hmul := mul_le_mul_of_nonneg_right heL_D_R (le_of_lt hlog2_pos)
  have h1 : ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ) ≤
      ((Dnum : ℝ) / 100) * (((eL : ℝ) / 4) * Real.log 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : ((Dnum : ℝ) / 100) * (((eL : ℝ) / 4) * Real.log 2) =
      (((eL : ℝ) * (Dnum : ℝ)) * Real.log 2) / 400 := by ring
  have h3 : (((eL : ℝ) * (Dnum : ℝ)) * Real.log 2) / 400 ≤ (lo : ℝ) * Real.log 2 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 400)]; linarith
  linarith

private theorem farey_bracket_elim_one {a m Dnum La Ua curHi lo pL qL pR qR eL eR : ℕ} {b : ℤ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hloga : ((La : ℝ) / (SCALE45 : ℝ)) < Real.log (a : ℝ) ∧
      Real.log (a : ℝ) < ((Ua : ℝ) / (SCALE45 : ℝ)))
    (hD_bound : (C.K : ℝ) * Real.log 2 < ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ))
    (hchk : checkFareyBracket m Dnum 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 La Ua curHi lo pL qL pR qR eL eR = true)
    (hK'_lo : lo ≤ C.K / Nat.gcd C.S C.K) (hK'_hi : C.K / Nat.gcd C.S C.K ≤ curHi) : False := by
  unfold checkFareyBracket at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo1, hqL1⟩, hqR1⟩, huni⟩, hcurHi_le⟩, _⟩, hL_ok⟩, hR_ok⟩, heL_pow⟩, heR_pow⟩, heL_D⟩, heR_D⟩
  rw [pow2Chunk_eq] at heL_pow heR_pow
  rcases hb with rfl | rfl
  · exact farey_bracket_elim_plus ha ha_odd C i₀ hmin hloga hD_bound hlo1 hqL1 hqR1 huni
      hcurHi_le hL_ok hR_ok heR_pow heR_D hK'_lo hK'_hi
  · exact farey_bracket_elim_minus ha ha_odd C i₀ hmin hloga hD_bound hlo1 hqL1 hqR1 huni
      hcurHi_le hL_ok hR_ok heL_pow heL_D hK'_lo hK'_hi

/-- Soundness of `checkFareyChain`: reduces `K' ≤ curHi` all the way down to `K' ≤ targetLo`! -/
theorem Kprime_le_of_checkFareyChain {a m Dnum La Ua : ℕ} {b : ℤ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hloga : ((La : ℝ) / (SCALE45 : ℝ)) < Real.log (a : ℝ) ∧
      Real.log (a : ℝ) < ((Ua : ℝ) / (SCALE45 : ℝ)))
    (hD_bound : (C.K : ℝ) * Real.log 2 < ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ))
    (chain : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (curHi targetLo : ℕ)
    (hchk : checkFareyChain m Dnum 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 La Ua curHi targetLo chain = true)
    (hK'_hi : C.K / Nat.gcd C.S C.K ≤ curHi) :
    C.K / Nat.gcd C.S C.K ≤ targetLo := by
  induction chain generalizing curHi with
  | nil =>
    simp only [checkFareyChain, decide_eq_true_eq] at hchk
    omega
  | cons hd rest ih =>
    rcases hd with ⟨lo, pL, qL, pR, qR, eL, eR⟩
    simp only [checkFareyChain, Bool.and_eq_true] at hchk
    by_cases hge : lo ≤ C.K / Nat.gcd C.S C.K
    · exact False.elim (farey_bracket_elim_one ha ha_odd hb C i₀ hmin hloga hD_bound hchk.1 hge hK'_hi)
    · exact ih (lo - 1) hchk.2 (by omega)

/-! ### 2.4 Structural-Tree `gcd`-Weighted 64-Bit Fixed-Point Fractional-Gap Verifier -/

/-- Single-`k` `gcd`-weighted fractional-gap predicate (`b = +1`). -/
def checkFPPlusOne (m L U cgap k : ℕ) : Bool :=
  let gmin := (m + k - 1) / k
  let q := (k * L) / FP_SCALE + 1
  decide (k * U ≤ FP_SCALE * q) && decide (cgap ≤ gmin * (FP_SCALE * q - k * U))

/-- Single-`k` `gcd`-weighted fractional-gap predicate (`b = -1`). -/
def checkFPMinusOne (m L U cgap k : ℕ) : Bool :=
  let gmin := (m + k - 1) / k
  let q := (k * U) / FP_SCALE
  decide (FP_SCALE * q ≤ k * L) && decide (cgap ≤ gmin * (k * L - FP_SCALE * q))

/-- Structurally recursive balanced-binary tree verifier (`O(depth)` stack depth, `rfl`-reducible!). -/
def checkFPPlusTree (m L U cgap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, start, count => if count = 0 then true else checkFPPlusOne m L U cgap start
  | d + 1, start, count =>
      if count ≤ 1 then
        if count = 0 then true else checkFPPlusOne m L U cgap start
      else
        let half := count / 2
        checkFPPlusTree m L U cgap d start half &&
        checkFPPlusTree m L U cgap d (start + half) (count - half)

/-- Structurally recursive balanced-binary tree verifier (`b = -1`, `rfl`-reducible!). -/
def checkFPMinusTree (m L U cgap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, start, count => if count = 0 then true else checkFPMinusOne m L U cgap start
  | d + 1, start, count =>
      if count ≤ 1 then
        if count = 0 then true else checkFPMinusOne m L U cgap start
      else
        let half := count / 2
        checkFPMinusTree m L U cgap d start half &&
        checkFPMinusTree m L U cgap d (start + half) (count - half)

private theorem checkFPPlusTree_mem {m L U cgap : ℕ} :
    ∀ (d start count k : ℕ),
      count ≤ 2 ^ d →
      checkFPPlusTree m L U cgap d start count = true →
      start ≤ k → k < start + count →
      k * U ≤ FP_SCALE * ((k * L) / FP_SCALE + 1) ∧
      cgap ≤ ((m + k - 1) / k) * (FP_SCALE * ((k * L) / FP_SCALE + 1) - k * U) := by
  intro d
  induction d with
  | zero =>
    intro start count k hcnt hchk hlo hhi
    have hc1 : count = 1 := by omega
    have hk : k = start := by omega
    subst hc1; subst hk
    simp only [checkFPPlusTree, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      checkFPPlusOne, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk
  | succ d ih =>
    intro start count k hcnt hchk hlo hhi
    simp only [checkFPPlusTree] at hchk
    by_cases hc1 : count ≤ 1
    · have hceq : count = 1 := by omega
      have hk : k = start := by omega
      subst hceq; subst hk
      simp only [le_refl, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
        checkFPPlusOne, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact hchk
    · simp only [hc1, ↓reduceIte, Bool.and_eq_true] at hchk
      set half := count / 2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      by_cases hlt : k < start + half
      · exact ih start half k (by omega) hchk.1 hlo hlt
      · exact ih (start + half) (count - half) k (by omega) hchk.2 (by omega) (by omega)

private theorem checkFPMinusTree_mem {m L U cgap : ℕ} :
    ∀ (d start count k : ℕ),
      count ≤ 2 ^ d →
      checkFPMinusTree m L U cgap d start count = true →
      start ≤ k → k < start + count →
      FP_SCALE * ((k * U) / FP_SCALE) ≤ k * L ∧
      cgap ≤ ((m + k - 1) / k) * (k * L - FP_SCALE * ((k * U) / FP_SCALE)) := by
  intro d
  induction d with
  | zero =>
    intro start count k hcnt hchk hlo hhi
    have hc1 : count = 1 := by omega
    have hk : k = start := by omega
    subst hc1; subst hk
    simp only [checkFPMinusTree, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      checkFPMinusOne, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk
  | succ d ih =>
    intro start count k hcnt hchk hlo hhi
    simp only [checkFPMinusTree] at hchk
    by_cases hc1 : count ≤ 1
    · have hceq : count = 1 := by omega
      have hk : k = start := by omega
      subst hceq; subst hk
      simp only [le_refl, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
        checkFPMinusOne, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact hchk
    · simp only [hc1, ↓reduceIte, Bool.and_eq_true] at hchk
      set half := count / 2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      by_cases hlt : k < start + half
      · exact ih start half k (by omega) hchk.1 hlo hlt
      · exact ih (start + half) (count - half) k (by omega) hchk.2 (by omega) (by omega)

private theorem log2_gt_15 : (693147180559945 : ℝ) / 1000000000000000 < Real.log 2 := by
  have h := log2_gt_lo; unfold log2NumLo at h; linarith

private theorem fp_ratio_of_45 {a La Ua L U : ℕ}
    (hloga : ((La : ℝ) / (SCALE45 : ℝ)) < Real.log (a : ℝ) ∧
      Real.log (a : ℝ) < ((Ua : ℝ) / (SCALE45 : ℝ)))
    (hL : L * 693147180559945309417232121458176568075500135 < FP_SCALE * La)
    (hU : FP_SCALE * Ua < U * 693147180559945309417232121458176568075500134) :
    ((L : ℝ) / (FP_SCALE : ℝ)) < Real.log (a : ℝ) / Real.log 2 ∧
      Real.log (a : ℝ) / Real.log 2 < ((U : ℝ) / (FP_SCALE : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hFP_pos : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
  have hS45_pos : (0 : ℝ) < (SCALE45 : ℝ) := by unfold SCALE45; norm_num
  have hL2 := log2_45.1; have hU2 := log2_45.2
  constructor
  · rw [div_lt_div_iff₀ hFP_pos hlog2_pos]
    have h1 : (L : ℝ) * Real.log 2 ≤ (L : ℝ) * ((693147180559945309417232121458176568075500135 : ℝ) / (SCALE45 : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hU2) (Nat.cast_nonneg _)
    have h2 : (FP_SCALE : ℝ) * ((La : ℝ) / (SCALE45 : ℝ)) < (FP_SCALE : ℝ) * Real.log (a : ℝ) :=
      mul_lt_mul_of_pos_left hloga.1 hFP_pos
    have h3 : ((L * 693147180559945309417232121458176568075500135 : ℕ) : ℝ) < ((FP_SCALE * La : ℕ) : ℝ) := by exact_mod_cast hL
    push_cast at h3
    have h4 : (L : ℝ) * ((693147180559945309417232121458176568075500135 : ℝ) / (SCALE45 : ℝ)) <
        (FP_SCALE : ℝ) * ((La : ℝ) / (SCALE45 : ℝ)) := by
      rw [← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right h3 hS45_pos
    linarith
  · rw [div_lt_div_iff₀ hlog2_pos hFP_pos]
    have h1 : Real.log (a : ℝ) * (FP_SCALE : ℝ) < ((Ua : ℝ) / (SCALE45 : ℝ)) * (FP_SCALE : ℝ) :=
      mul_lt_mul_of_pos_right hloga.2 hFP_pos
    have h2 : (U : ℝ) * ((693147180559945309417232121458176568075500134 : ℝ) / (SCALE45 : ℝ)) ≤ (U : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hL2) (Nat.cast_nonneg _)
    have h3 : ((FP_SCALE * Ua : ℕ) : ℝ) < ((U * 693147180559945309417232121458176568075500134 : ℕ) : ℝ) := by exact_mod_cast hU
    push_cast at h3
    have h4 : ((Ua : ℝ) / (SCALE45 : ℝ)) * (FP_SCALE : ℝ) <
        (U : ℝ) * ((693147180559945309417232121458176568075500134 : ℝ) / (SCALE45 : ℝ)) := by
      rw [mul_comm, ← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right h3 hS45_pos
    linarith

private theorem gmin_le_gcd_of_cycle {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) :
    (m + (C.K / Nat.gcd C.S C.K) - 1) / (C.K / Nat.gcd C.S C.K) ≤ Nat.gcd C.S C.K := by
  set g := Nat.gcd C.S C.K
  set K' := C.K / g
  have hK_pos : 1 ≤ C.K := C.K_pos
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right C.S (by omega)
  have hK_eq : C.K = g * K' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right C.S C.K)).symm
  have hK'_pos : 1 ≤ K' := Kprime_pos_of_cycle C
  have hm_le : m ≤ g * K' := by rw [← hK_eq]; exact C.m_le_K
  have hmul : K' * ((m + K' - 1) / K') ≤ m + K' - 1 := Nat.mul_div_le (m + K' - 1) K'
  have hlt : K' * ((m + K' - 1) / K') < K' * (g + 1) := by
    have hmul_eq : K' * (g + 1) = g * K' + K' := by ring
    omega
  have hlt' : (m + K' - 1) / K' < g + 1 := lt_of_mul_lt_mul_left hlt (Nat.zero_le K')
  omega

/-- Soundness of `gcd`-weighted FP gap bound (`b = +1`): proves `C.t i₀ < Tcert`! -/
theorem t_min_lt_of_fpGapGcd_plus {a m L U cgap Tcert : ℕ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (C : AxbMCycle a 1 m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hfp : ((L : ℝ) / (FP_SCALE : ℝ)) < Real.log (a : ℝ) / Real.log 2 ∧
      Real.log (a : ℝ) / Real.log 2 < ((U : ℝ) / (FP_SCALE : ℝ)))
    (hgap_k : let K' := C.K / Nat.gcd C.S C.K
      K' * U ≤ FP_SCALE * ((K' * L) / FP_SCALE + 1) ∧
      cgap ≤ ((m + K' - 1) / K') * (FP_SCALE * ((K' * L) / FP_SCALE + 1) - K' * U))
    (hcert : m * FP_SCALE * 1000000000000000 ≤ (a - 2) * Tcert * cgap * 693147180559945) :
    C.t i₀ < Tcert := by
  set g := Nat.gcd C.S C.K
  set S' := C.S / g
  set K' := C.K / g
  have hK_pos : 1 ≤ C.K := C.K_pos
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right C.S (by omega)
  have hS_eq : C.S = g * S' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left C.S C.K)).symm
  have hK_eq : C.K = g * K' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right C.S C.K)).symm
  have hK'_pos : 1 ≤ K' := Kprime_pos_of_cycle C
  have hp := C.plus_product_and_linear_form ha ha_odd i₀ hmin
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hFP_pos : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
  have hscale : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) =
      (g : ℝ) * ((S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ)) := by
    have hSR : (C.S : ℝ) = (g : ℝ) * (S' : ℝ) := by exact_mod_cast hS_eq
    have hKR : (C.K : ℝ) = (g : ℝ) * (K' : ℝ) := by exact_mod_cast hK_eq
    rw [hSR, hKR]; ring
  have hpos' : 0 < (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) := by
    rw [hscale] at hp; nlinarith [show (1 : ℝ) ≤ (g : ℝ) by exact_mod_cast hg_pos]
  have hKL_lt : K' * L < FP_SCALE * S' := by
    have h1 : (K' : ℝ) * ((L : ℝ) / (FP_SCALE : ℝ)) < (K' : ℝ) * (Real.log (a : ℝ) / Real.log 2) :=
      mul_lt_mul_of_pos_left hfp.1 (by exact_mod_cast hK'_pos)
    have h2 : (K' : ℝ) * (Real.log (a : ℝ) / Real.log 2) < (S' : ℝ) := by
      have : (K' : ℝ) * Real.log (a : ℝ) < (S' : ℝ) * Real.log 2 := by linarith
      rw [← mul_div_assoc, div_lt_iff₀ hlog2_pos]; exact this
    have h3 : ((K' * L : ℕ) : ℝ) < ((FP_SCALE * S' : ℕ) : ℝ) := by
      have := lt_trans h1 h2
      rw [← mul_div_assoc, div_lt_iff₀ hFP_pos] at this
      push_cast; linarith
    exact_mod_cast h3
  have hS'_ge : (K' * L) / FP_SCALE + 1 ≤ S' := by
    have hdiv_le : FP_SCALE * ((K' * L) / FP_SCALE) ≤ K' * L := Nat.mul_div_le (K' * L) FP_SCALE
    have hlt_mul : FP_SCALE * ((K' * L) / FP_SCALE) < FP_SCALE * S' := lt_of_le_of_lt hdiv_le hKL_lt
    have hlt_div : (K' * L) / FP_SCALE < S' := lt_of_mul_lt_mul_left hlt_mul (Nat.zero_le _)
    omega
  have hg_gap : cgap ≤ g * (FP_SCALE * S' - K' * U) := by
    have h1 : FP_SCALE * ((K' * L) / FP_SCALE + 1) ≤ FP_SCALE * S' := Nat.mul_le_mul_left _ hS'_ge
    have h2 : FP_SCALE * ((K' * L) / FP_SCALE + 1) - K' * U ≤ FP_SCALE * S' - K' * U :=
      Nat.sub_le_sub_right h1 (K' * U)
    exact le_trans hgap_k.2 (Nat.mul_le_mul (gmin_le_gcd_of_cycle C) h2)
  have hKU_le : K' * U ≤ FP_SCALE * S' := le_trans hgap_k.1 (Nat.mul_le_mul_left _ hS'_ge)
  have hgap_lo : ((cgap : ℝ) / (FP_SCALE : ℝ)) * Real.log 2 <
      (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) := by
    have h1 : (K' : ℝ) * Real.log (a : ℝ) < (K' : ℝ) * (((U : ℝ) / (FP_SCALE : ℝ)) * Real.log 2) := by
      have := mul_lt_mul_of_pos_right hfp.2 hlog2_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at this
      exact mul_lt_mul_of_pos_left this (by exact_mod_cast hK'_pos)
    have h2 : ((FP_SCALE * S' - K' * U : ℕ) : ℝ) / (FP_SCALE : ℝ) * Real.log 2 <
        (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) := by
      rw [Nat.cast_sub hKU_le]; push_cast
      rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hFP_pos), sub_mul]
      have hrew : (K' : ℝ) * (U : ℝ) / (FP_SCALE : ℝ) * Real.log 2 =
          (K' : ℝ) * (((U : ℝ) / (FP_SCALE : ℝ)) * Real.log 2) := by ring
      rw [hrew]; linarith
    have h3 : (g : ℝ) * (((FP_SCALE * S' - K' * U : ℕ) : ℝ) / (FP_SCALE : ℝ) * Real.log 2) <
        (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) := by
      rw [hscale]; exact mul_lt_mul_of_pos_left h2 (by exact_mod_cast hg_pos)
    have h4 : (cgap : ℝ) ≤ (g : ℝ) * ((FP_SCALE * S' - K' * U : ℕ) : ℝ) := by exact_mod_cast hg_gap
    have h5 : ((cgap : ℝ) / (FP_SCALE : ℝ)) * Real.log 2 ≤
        (g : ℝ) * (((FP_SCALE * S' - K' * U : ℕ) : ℝ) / (FP_SCALE : ℝ) * Real.log 2) := by
      rw [show (g : ℝ) * (((FP_SCALE * S' - K' * U : ℕ) : ℝ) / (FP_SCALE : ℝ) * Real.log 2) =
        (((g : ℝ) * ((FP_SCALE * S' - K' * U : ℕ) : ℝ)) / (FP_SCALE : ℝ)) * Real.log 2 by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4 (le_of_lt hFP_pos)) (le_of_lt hlog2_pos)
    exact lt_of_le_of_lt h5 h3
  have hu_eq : (C.u i₀ : ℝ) - 1 = ((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ) := by
    have := C.u_plus_eq ha i₀
    have hR : (C.u i₀ : ℝ) = ((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hdt_pos : (0 : ℝ) < ((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ) := by
    have ha2 : 0 < a - 2 := by omega
    have ht := C.ht_pos i₀
    positivity
  have hlt_comb : ((cgap : ℝ) / (FP_SCALE : ℝ)) * Real.log 2 <
      (m : ℝ) / (((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ)) := by
    rw [← hu_eq]; exact lt_trans hgap_lo hp.2.2.2
  have hprod_lt : ((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ) * (cgap : ℝ) * Real.log 2 < (m : ℝ) * (FP_SCALE : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hlt_comb hdt_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hdt_pos)] at h1
    have h2 := mul_lt_mul_of_pos_right h1 hFP_pos
    have hL : ((cgap : ℝ) / (FP_SCALE : ℝ)) * Real.log 2 * (((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ)) * (FP_SCALE : ℝ) =
        ((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ) * (cgap : ℝ) * Real.log 2 := by
      field_simp [ne_of_gt hFP_pos]
    linarith
  have hdt_cgap_lt : ((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ) * (cgap : ℝ) * (693147180559945 / 1000000000000000 : ℝ) <
      (m : ℝ) * (FP_SCALE : ℝ) := by
    have hnn : 0 ≤ ((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ) * (cgap : ℝ) := by positivity
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt log2_gt_15) hnn) hprod_lt
  have hN_lt : (a - 2) * C.t i₀ * cgap * 693147180559945 < m * FP_SCALE * 1000000000000000 := by
    have hmul := mul_lt_mul_of_pos_right hdt_cgap_lt (by norm_num : (0 : ℝ) < 1000000000000000)
    have hR : (((a - 2) * C.t i₀ * cgap * 693147180559945 : ℕ) : ℝ) <
        ((m * FP_SCALE * 1000000000000000 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  by_contra hge
  have hle_t : Tcert ≤ C.t i₀ := by omega
  have hle_prod : (a - 2) * Tcert * cgap * 693147180559945 ≤ (a - 2) * C.t i₀ * cgap * 693147180559945 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle_t))
  omega

/-- Soundness of `gcd`-weighted FP gap bound (`b = -1`): proves `C.t i₀ < Tcert`! -/
theorem t_min_lt_of_fpGapGcd_minus {a m L U cgap Tcert : ℕ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (C : AxbMCycle a (-1) m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hfp : ((L : ℝ) / (FP_SCALE : ℝ)) < Real.log (a : ℝ) / Real.log 2 ∧
      Real.log (a : ℝ) / Real.log 2 < ((U : ℝ) / (FP_SCALE : ℝ)))
    (hgap_k : let K' := C.K / Nat.gcd C.S C.K
      FP_SCALE * ((K' * U) / FP_SCALE) ≤ K' * L ∧
      cgap ≤ ((m + K' - 1) / K') * (K' * L - FP_SCALE * ((K' * U) / FP_SCALE)))
    (hcert : m * FP_SCALE * 1000000000000000 ≤ ((a - 2) * Tcert - 1) * cgap * 693147180559945) :
    C.t i₀ < Tcert := by
  set g := Nat.gcd C.S C.K
  set S' := C.S / g
  set K' := C.K / g
  have hK_pos : 1 ≤ C.K := C.K_pos
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right C.S (by omega)
  have hS_eq : C.S = g * S' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left C.S C.K)).symm
  have hK_eq : C.K = g * K' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right C.S C.K)).symm
  have hK'_pos : 1 ≤ K' := Kprime_pos_of_cycle C
  have hm := C.minus_product_and_linear_form ha ha_odd i₀ hmin
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hFP_pos : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
  have hscale : (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 =
      (g : ℝ) * ((K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2) := by
    have hSR : (C.S : ℝ) = (g : ℝ) * (S' : ℝ) := by exact_mod_cast hS_eq
    have hKR : (C.K : ℝ) = (g : ℝ) * (K' : ℝ) := by exact_mod_cast hK_eq
    rw [hSR, hKR]; ring
  have hpos' : 0 < (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 := by
    rw [hscale] at hm; nlinarith [show (1 : ℝ) ≤ (g : ℝ) by exact_mod_cast hg_pos]
  have hS'_lt : FP_SCALE * S' < K' * U := by
    have h1 : (S' : ℝ) < (K' : ℝ) * (Real.log (a : ℝ) / Real.log 2) := by
      have : (S' : ℝ) * Real.log 2 < (K' : ℝ) * Real.log (a : ℝ) := by linarith
      rw [← mul_div_assoc, lt_div_iff₀ hlog2_pos]; exact this
    have h2 : (K' : ℝ) * (Real.log (a : ℝ) / Real.log 2) < (K' : ℝ) * ((U : ℝ) / (FP_SCALE : ℝ)) :=
      mul_lt_mul_of_pos_left hfp.2 (by exact_mod_cast hK'_pos)
    have h3 : ((FP_SCALE * S' : ℕ) : ℝ) < ((K' * U : ℕ) : ℝ) := by
      have := lt_trans h1 h2
      rw [← mul_div_assoc, lt_div_iff₀ hFP_pos] at this
      push_cast; linarith
    exact_mod_cast h3
  have hS'_le : S' ≤ (K' * U) / FP_SCALE := by
    have hdm := Nat.div_add_mod (K' * U) FP_SCALE
    have hmod_lt : (K' * U) % FP_SCALE < FP_SCALE := Nat.mod_lt _ (by unfold FP_SCALE; decide)
    have hlt : FP_SCALE * S' < FP_SCALE * ((K' * U) / FP_SCALE + 1) := by nlinarith
    have hlt' : S' < (K' * U) / FP_SCALE + 1 := lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
    omega
  have hg_gap : cgap ≤ g * (K' * L - FP_SCALE * S') := by
    have h1 : FP_SCALE * S' ≤ FP_SCALE * ((K' * U) / FP_SCALE) := Nat.mul_le_mul_left _ hS'_le
    have h2 : K' * L - FP_SCALE * ((K' * U) / FP_SCALE) ≤ K' * L - FP_SCALE * S' :=
      Nat.sub_le_sub_left h1 (K' * L)
    exact le_trans hgap_k.2 (Nat.mul_le_mul (gmin_le_gcd_of_cycle C) h2)
  have hFS_le : FP_SCALE * S' ≤ K' * L := le_trans (Nat.mul_le_mul_left _ hS'_le) hgap_k.1
  have hgap_lo : ((cgap : ℝ) / (FP_SCALE : ℝ)) * Real.log 2 <
      (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 := by
    have h1 : (K' : ℝ) * (((L : ℝ) / (FP_SCALE : ℝ)) * Real.log 2) < (K' : ℝ) * Real.log (a : ℝ) := by
      have := mul_lt_mul_of_pos_right hfp.1 hlog2_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at this
      exact mul_lt_mul_of_pos_left this (by exact_mod_cast hK'_pos)
    have h2 : ((K' * L - FP_SCALE * S' : ℕ) : ℝ) / (FP_SCALE : ℝ) * Real.log 2 <
        (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 := by
      rw [Nat.cast_sub hFS_le]; push_cast
      rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hFP_pos), sub_mul]
      have hrew : (K' : ℝ) * (L : ℝ) / (FP_SCALE : ℝ) * Real.log 2 =
          (K' : ℝ) * (((L : ℝ) / (FP_SCALE : ℝ)) * Real.log 2) := by ring
      rw [hrew]; linarith
    have h3 : (g : ℝ) * (((K' * L - FP_SCALE * S' : ℕ) : ℝ) / (FP_SCALE : ℝ) * Real.log 2) <
        (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 := by
      rw [hscale]; exact mul_lt_mul_of_pos_left h2 (by exact_mod_cast hg_pos)
    have h4 : (cgap : ℝ) ≤ (g : ℝ) * ((K' * L - FP_SCALE * S' : ℕ) : ℝ) := by exact_mod_cast hg_gap
    have h5 : ((cgap : ℝ) / (FP_SCALE : ℝ)) * Real.log 2 ≤
        (g : ℝ) * (((K' * L - FP_SCALE * S' : ℕ) : ℝ) / (FP_SCALE : ℝ) * Real.log 2) := by
      rw [show (g : ℝ) * (((K' * L - FP_SCALE * S' : ℕ) : ℝ) / (FP_SCALE : ℝ) * Real.log 2) =
        (((g : ℝ) * ((K' * L - FP_SCALE * S' : ℕ) : ℝ)) / (FP_SCALE : ℝ)) * Real.log 2 by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4 (le_of_lt hFP_pos)) (le_of_lt hlog2_pos)
    exact lt_of_le_of_lt h5 h3
  have hu_pos : (0 : ℝ) < (C.u i₀ : ℝ) := by have := C.u_ge_two ha (Or.inr rfl) i₀; positivity
  have hlt_comb : ((cgap : ℝ) / (FP_SCALE : ℝ)) * Real.log 2 < (m : ℝ) / (C.u i₀ : ℝ) :=
    lt_trans hgap_lo hm.2.2.2
  have hprod_lt : (C.u i₀ : ℝ) * (cgap : ℝ) * Real.log 2 < (m : ℝ) * (FP_SCALE : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hlt_comb hu_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hu_pos)] at h1
    have h2 := mul_lt_mul_of_pos_right h1 hFP_pos
    have hL : ((cgap : ℝ) / (FP_SCALE : ℝ)) * Real.log 2 * (C.u i₀ : ℝ) * (FP_SCALE : ℝ) =
        (C.u i₀ : ℝ) * (cgap : ℝ) * Real.log 2 := by field_simp [ne_of_gt hFP_pos]
    linarith
  have hu_cgap_lt : (C.u i₀ : ℝ) * (cgap : ℝ) * (693147180559945 / 1000000000000000 : ℝ) <
      (m : ℝ) * (FP_SCALE : ℝ) := by
    have hnn : 0 ≤ (C.u i₀ : ℝ) * (cgap : ℝ) := by positivity
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt log2_gt_15) hnn) hprod_lt
  have hN_lt : C.u i₀ * cgap * 693147180559945 < m * FP_SCALE * 1000000000000000 := by
    have hmul := mul_lt_mul_of_pos_right hu_cgap_lt (by norm_num : (0 : ℝ) < 1000000000000000)
    have hR : ((C.u i₀ * cgap * 693147180559945 : ℕ) : ℝ) <
        ((m * FP_SCALE * 1000000000000000 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  have hu_eq : C.u i₀ = (a - 2) * C.t i₀ - 1 := C.u_minus_eq ha i₀
  by_contra hge
  have hle_t : Tcert ≤ C.t i₀ := by omega
  have hle_u : (a - 2) * Tcert - 1 ≤ C.u i₀ := by
    rw [hu_eq]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_left (a - 2) hle_t) 1
  have hle_prod : ((a - 2) * Tcert - 1) * cgap * 693147180559945 ≤ C.u i₀ * cgap * 693147180559945 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle_u)
  omega

/-! ### 2.5 Structural-Tree `m`-Drop Syracuse Elimination (`strip2Fast 5`) -/

/-- Fast 2-adic valuation stripper (up to `20` halvings at depth `5`, exact `O(depth)`). -/
def strip2Fast : ℕ → ℕ → ℕ
  | 0, n => n
  | d + 1, n =>
      let n1 := if n % 16 = 0 then n / 16 else n
      let n2 := if n1 % 4 = 0 then n1 / 4 else n1
      let n3 := if n2 % 2 = 0 then n2 / 2 else n2
      strip2Fast d n3

private theorem strip2Fast_spec (d : ℕ) :
    ∀ n : ℕ, ∃ v : ℕ, n = 2 ^ v * strip2Fast d n := by
  induction d with
  | zero => intro n; exact ⟨0, by simp [strip2Fast]⟩
  | succ d ih =>
    intro n
    let n1 := if n % 16 = 0 then n / 16 else n
    let n2 := if n1 % 4 = 0 then n1 / 4 else n1
    let n3 := if n2 % 2 = 0 then n2 / 2 else n2
    have hdef : strip2Fast (d + 1) n = strip2Fast d n3 := rfl
    rw [hdef]
    have h1 : ∃ v1, n = 2 ^ v1 * n1 := by
      dsimp only [n1]; split_ifs with h
      · exact ⟨4, by omega⟩
      · exact ⟨0, by simp⟩
    have h2 : ∃ v2, n1 = 2 ^ v2 * n2 := by
      dsimp only [n2]; split_ifs with h
      · exact ⟨2, by omega⟩
      · exact ⟨0, by simp⟩
    have h3 : ∃ v3, n2 = 2 ^ v3 * n3 := by
      dsimp only [n3]; split_ifs with h
      · exact ⟨1, by omega⟩
      · exact ⟨0, by simp⟩
    obtain ⟨v1, hv1⟩ := h1
    obtain ⟨v2, hv2⟩ := h2
    obtain ⟨v3, hv3⟩ := h3
    set r3 := strip2Fast d n3
    obtain ⟨vd, hvd⟩ := ih n3
    change n3 = 2 ^ vd * r3 at hvd
    refine ⟨v1 + v2 + v3 + vd, ?_⟩
    calc n = 2 ^ v1 * n1 := hv1
      _ = 2 ^ v1 * (2 ^ v2 * n2) := by rw [hv2]
      _ = 2 ^ v1 * (2 ^ v2 * (2 ^ v3 * n3)) := by rw [hv3]
      _ = 2 ^ v1 * (2 ^ v2 * (2 ^ v3 * (2 ^ vd * r3))) := by rw [hvd]
      _ = 2 ^ (v1 + v2 + v3 + vd) * r3 := by rw [pow_add, pow_add, pow_add]; ring

/-- Opaque depth-5 2-adic stripper (`strip2Fast 5`, up to `20` halvings). -/
def strip2Five (n : ℕ) : ℕ := strip2Fast 5 n

private theorem strip2Five_spec (n : ℕ) : ∃ v : ℕ, n = 2 ^ v * strip2Five n :=
  strip2Fast_spec 5 n

/-- Single Syracuse step check for `a x + b` (`bPos = true` for `+1`, `false` for `-1`). -/
def syrStepDrop (a : ℕ) (bPos : Bool) (x₀ cur dropsLeft : ℕ) : Sum Bool (ℕ × ℕ) :=
  let y := if bPos then a * cur + 1 else a * cur - 1
  let nxt := strip2Five y
  if nxt % 2 = 0 then Sum.inl false
  else if nxt < x₀ then Sum.inl true
  else if nxt = x₀ then Sum.inl false
  else if y % 4 = 0 then
    if dropsLeft ≤ 1 then Sum.inl true
    else Sum.inr (nxt, dropsLeft - 1)
  else Sum.inr (nxt, dropsLeft)

/-- Balanced-binary `2 ^ stepDepth`-step Syracuse drop checker (`O(stepDepth)` recursion depth!). -/
def syrCheckDropLoop (step : ℕ → ℕ → Sum Bool (ℕ × ℕ)) : ℕ → ℕ → ℕ → Sum Bool (ℕ × ℕ)
  | 0, cur, dl => step cur dl
  | d + 1, cur, dl =>
      match syrCheckDropLoop step d cur dl with
      | Sum.inl r => Sum.inl r
      | Sum.inr (cur', dl') => syrCheckDropLoop step d cur' dl'

def syrCheckDrop (a : ℕ) (bPos : Bool) (m stepDepth x₀ : ℕ) : Bool :=
  match syrCheckDropLoop (syrStepDrop a bPos x₀) stepDepth x₀ m with
  | Sum.inl true => true
  | _ => false

/-- Structurally recursive balanced-binary odd-range verifier (`rfl`-reducible, `O(depth)` stack!). -/
def checkOddTree (a : ℕ) (bPos : Bool) (m stepDepth : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, start, count => if count = 0 then true else syrCheckDrop a bPos m stepDepth start
  | d + 1, start, count =>
      if count ≤ 1 then
        if count = 0 then true else syrCheckDrop a bPos m stepDepth start
      else
        let half := count / 2
        checkOddTree a bPos m stepDepth d start half &&
        checkOddTree a bPos m stepDepth d (start + 2 * half) (count - half)

private theorem odd_eq_of_pow2_mul_eq {v₁ v₂ x₁ x₂ : ℕ}
    (h1 : x₁ % 2 = 1) (h2 : x₂ % 2 = 1) (heq : 2 ^ v₁ * x₁ = 2 ^ v₂ * x₂) : x₁ = x₂ := by
  have hv : v₁ = v₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : 2 ^ v₁ * x₁ = 2 ^ v₁ * (2 ^ (v₂ - v₁) * x₂) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact heq
      have hcan := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v₁) hmul
      have h2dvd : 2 ∣ 2 ^ (v₂ - v₁) := dvd_pow_self 2 (by omega)
      have h2x1 : 2 ∣ x₁ := by rw [hcan]; exact dvd_mul_of_dvd_left h2dvd _
      omega
    · have hmul : 2 ^ v₂ * (2 ^ (v₁ - v₂) * x₁) = 2 ^ v₂ * x₂ := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]; exact heq
      have hcan := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v₂) hmul
      have h2dvd : 2 ∣ 2 ^ (v₁ - v₂) := dvd_pow_self 2 (by omega)
      have h2x2 : 2 ∣ x₂ := by rw [← hcan]; exact dvd_mul_of_dvd_left h2dvd _
      omega
  subst hv
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v₁) heq

private inductive SyrInv {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i₀ : Fin m) :
    Sum Bool (ℕ × ℕ) → Prop
  | false_branch : SyrInv C i₀ (Sum.inl false)
  | step_branch (cur' dl' : ℕ)
      (h : ∃ (i' : Fin m) (j' : ℕ), j' < C.k i' ∧ 1 ≤ dl' ∧
        shiftIdx C.hm i' dl' = i₀ ∧ cur' = compIterPM a b j' (C.t i')) :
      SyrInv C i₀ (Sum.inr (cur', dl'))

private theorem syrStepDrop_sound {a m : ℕ} {b : ℤ} {bPos : Bool}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (hb : (bPos = true ∧ b = 1) ∨ (bPos = false ∧ b = -1))
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    {i : Fin m} {j dl : ℕ} (hj : j < C.k i) (hdl : 1 ≤ dl)
    (hshift : shiftIdx C.hm i dl = i₀) :
    SyrInv C i₀ (syrStepDrop a bPos (C.t i₀) (compIterPM a b j (C.t i)) dl) := by
  set cur := compIterPM a b j (C.t i)
  have hcur_odd : cur % 2 = 1 := C.hodd i j hj
  have hcur_pos : 1 ≤ cur := by omega
  have hy_eq : (if bPos then a * cur + 1 else a * cur - 1) = 2 * compStepPM a b cur := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hst := compStepPM_odd_int ha_odd hcur_odd (Or.inl rfl)
      simp only [↓reduceIte]; omega
    · have hst := compStepPM_odd_int ha_odd hcur_odd (Or.inr rfl)
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
  set y := if bPos then a * cur + 1 else a * cur - 1
  have hy_val : y = if bPos then a * cur + 1 else a * cur - 1 := rfl
  have hdef : syrStepDrop a bPos (C.t i₀) cur dl =
      if strip2Five y % 2 = 0 then Sum.inl false
      else if strip2Five y < C.t i₀ then Sum.inl true
      else if strip2Five y = C.t i₀ then Sum.inl false
      else if y % 4 = 0 then
        if dl ≤ 1 then Sum.inl true
        else Sum.inr (strip2Five y, dl - 1)
      else Sum.inr (strip2Five y, dl) := rfl
  rw [hdef]
  have hspec := strip2Five_spec y
  generalize strip2Five y = nxt at hspec ⊢
  obtain ⟨v, hv⟩ := hspec
  by_cases hn_ev : nxt % 2 = 0
  · simp only [hn_ev, ↓reduceIte]; exact SyrInv.false_branch
  · simp only [hn_ev, ↓reduceIte]
    have hn_odd : nxt % 2 = 1 := by omega
    have hv_pos : 1 ≤ v := by
      by_contra hv0
      have : v = 0 := by omega
      rw [this, pow_zero, one_mul] at hv
      rw [hy_eq] at hv; omega
    have hstep_eq : compStepPM a b cur = 2 ^ (v - 1) * nxt := by
      have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := by
        have hsub : v = (v - 1) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ']
      rw [h2v, mul_assoc] at hv
      omega
    have hstep_iter : compIterPM a b (j + 1) (C.t i) = compStepPM a b cur := compIterPM_succ _ _ _ _
    by_cases h4 : y % 4 = 0
    · have hstep_ev : compStepPM a b cur % 2 = 0 := by omega
      have hj1 : j + 1 = C.k i := by
        by_contra hne
        have hlt : j + 1 < C.k i := by omega
        have hodd := C.hodd i (j + 1) hlt
        rw [hstep_iter] at hodd; omega
      have hpeak := C.peak_eq_pow_mul_next i
      rw [← hj1, hstep_iter, hstep_eq] at hpeak
      have hnxt_eq : nxt = C.t (nextIdx C.hm i) :=
        odd_eq_of_pow2_mul_eq hn_odd (C.ht_odd _) hpeak
      have hnxt_ge : C.t i₀ ≤ nxt := by rw [hnxt_eq]; exact hmin _
      have hnot_lt : ¬ nxt < C.t i₀ := by omega
      simp only [hnot_lt, ↓reduceIte, h4]
      by_cases hnxt_eq0 : nxt = C.t i₀
      · simp only [hnxt_eq0, ↓reduceIte]; exact SyrInv.false_branch
      · simp only [hnxt_eq0, ↓reduceIte]
        by_cases hdl1 : dl ≤ 1
        · exfalso
          have hdl_eq : dl = 1 := by omega
          rw [hdl_eq] at hshift
          have hs1 : shiftIdx C.hm i 1 = nextIdx C.hm i := by
            rw [show (1 : ℕ) = 0 + 1 by rfl, shiftIdx_succ, shiftIdx_zero]
          rw [hs1] at hshift
          rw [hshift] at hnxt_eq
          exact hnxt_eq0 hnxt_eq
        · simp only [hdl1, ↓reduceIte]
          apply SyrInv.step_branch
          refine ⟨nextIdx C.hm i, 0, C.hk_pos _, by omega, ?_, ?_⟩
          · have hrew : shiftIdx C.hm (nextIdx C.hm i) (dl - 1) = shiftIdx C.hm i dl := by
              ext; simp only [shiftIdx, nextIdx]
              rw [Nat.mod_add_mod, show i.1 + 1 + (dl - 1) = i.1 + dl by omega]
            rw [hrew, hshift]
          · rw [compIterPM_zero]; exact hnxt_eq
    · have hstep_odd : compStepPM a b cur % 2 = 1 := by omega
      have hv1 : v = 1 := by
        by_contra hne
        have hv2 : 2 ≤ v := by omega
        have h2v : 2 ^ (v - 1) = 2 * 2 ^ (v - 2) := by
          have hsub : v - 1 = (v - 2) + 1 := by omega
          conv_lhs => rw [hsub, pow_succ']
        rw [h2v, mul_assoc] at hstep_eq; omega
      have hnxt_eq : nxt = compIterPM a b (j + 1) (C.t i) := by
        rw [hstep_iter, hstep_eq, hv1]; simp
      have hj1_lt : j + 1 < C.k i := by
        by_contra hge
        have hj1_eq : j + 1 = C.k i := by omega
        have hev := C.heven i (C.k i) (le_refl _) (by have := C.hl_pos i; omega)
        rw [← hj1_eq, hstep_iter] at hev; omega
      have hcur_ge_ti : C.t i ≤ cur := by
        have hinc : ∀ r ≤ C.k i, C.t i ≤ compIterPM a b r (C.t i) := by
          intro r hr
          induction r with
          | zero => simp [compIterPM_zero]
          | succ r ihr =>
            have hrodd := C.hodd i r (by omega)
            have hst : 2 * compStepPM a b (compIterPM a b r (C.t i)) =
                if bPos then a * compIterPM a b r (C.t i) + 1 else a * compIterPM a b r (C.t i) - 1 := by
              rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have := compStepPM_odd_int ha_odd hrodd (Or.inl rfl); simp; omega
              · have := compStepPM_odd_int ha_odd hrodd (Or.inr rfl); simp; omega
            rw [compIterPM_succ]
            have hprev := ihr (by omega)
            have hrpos : 1 ≤ compIterPM a b r (C.t i) := le_trans (C.ht_pos i) hprev
            have h5r : 5 * compIterPM a b r (C.t i) ≤ a * compIterPM a b r (C.t i) :=
              Nat.mul_le_mul_right _ ha
            rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hst <;> omega
        exact hinc j (le_of_lt hj)
      have hnxt_gt : C.t i₀ < nxt := by
        have h1 : C.t i₀ ≤ cur := le_trans (hmin i) hcur_ge_ti
        have h5c : 5 * cur ≤ a * cur := Nat.mul_le_mul_right cur ha
        have h2 : cur < compStepPM a b cur := by
          rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp only [↓reduceIte, Bool.false_eq_true] at hy_val <;> omega
        rw [hnxt_eq, hstep_iter]; omega
      simp only [show ¬ nxt < C.t i₀ by omega, show nxt ≠ C.t i₀ by omega, h4, ↓reduceIte]
      exact SyrInv.step_branch _ _ ⟨i, j + 1, hj1_lt, hdl, hshift, hnxt_eq⟩

private theorem syrCheckDropLoop_sound {a m : ℕ} {b : ℤ}
    (C : AxbMCycle a b m) (i₀ : Fin m)
    (step : ℕ → ℕ → Sum Bool (ℕ × ℕ))
    (hstep_sound : ∀ (i : Fin m) (j dl : ℕ), j < C.k i → 1 ≤ dl → shiftIdx C.hm i dl = i₀ →
      SyrInv C i₀ (step (compIterPM a b j (C.t i)) dl))
    (d : ℕ) :
    ∀ {i : Fin m} {j dl : ℕ}, j < C.k i → 1 ≤ dl → shiftIdx C.hm i dl = i₀ →
      SyrInv C i₀ (syrCheckDropLoop step d (compIterPM a b j (C.t i)) dl) := by
  induction d with
  | zero =>
    intro i j dl hj hdl hsh
    exact hstep_sound i j dl hj hdl hsh
  | succ d ih =>
    intro i j dl hj hdl hsh
    have hstep : syrCheckDropLoop step (d + 1) (compIterPM a b j (C.t i)) dl =
        match syrCheckDropLoop step d (compIterPM a b j (C.t i)) dl with
        | Sum.inl r => Sum.inl r
        | Sum.inr (cur', dl') => syrCheckDropLoop step d cur' dl' := rfl
    rw [hstep]
    have h1 := ih hj hdl hsh
    generalize syrCheckDropLoop step d (compIterPM a b j (C.t i)) dl = r at h1 ⊢
    rcases r with (b | ⟨cur', dl'⟩)
    · exact h1
    · cases h1 with
      | step_branch _ _ h =>
        rcases h with ⟨i', j', hj', hdl', hsh', rfl⟩
        exact ih hj' hdl' hsh'

theorem syrCheckDrop_sound {a m stepDepth : ℕ} {b : ℤ} {bPos : Bool}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (hb : (bPos = true ∧ b = 1) ∨ (bPos = false ∧ b = -1))
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hchk : syrCheckDrop a bPos m stepDepth (C.t i₀) = true) : False := by
  unfold syrCheckDrop at hchk
  have h1 := syrCheckDropLoop_sound C i₀ (syrStepDrop a bPos (C.t i₀))
    (fun i j dl hj hdl hsh =>
      syrStepDrop_sound ha ha_odd hb C i₀ hmin (i := i) (j := j) (dl := dl) hj hdl hsh)
    stepDepth (i := i₀) (j := 0) (dl := m) (C.hk_pos i₀) C.hm (shiftIdx_m C.hm i₀)
  rw [compIterPM_zero] at h1
  generalize syrCheckDropLoop (syrStepDrop a bPos (C.t i₀)) stepDepth (C.t i₀) m = r at hchk h1
  rcases r with (b | p)
  · cases b
    · simp at hchk
    · cases h1
  · simp at hchk

theorem checkOddTree_mem {a m stepDepth : ℕ} {bPos : Bool} :
    ∀ (d start count x : ℕ),
      count ≤ 2 ^ d →
      checkOddTree a bPos m stepDepth d start count = true →
      start % 2 = 1 → x % 2 = 1 → start ≤ x → x < start + 2 * count →
      syrCheckDrop a bPos m stepDepth x = true := by
  intro d
  induction d with
  | zero =>
    intro start count x hcnt hchk hs_odd hx_odd hlo hhi
    have hc1 : count = 1 := by omega
    have hx : x = start := by omega
    subst hc1; subst hx
    simp only [checkOddTree, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hchk
    exact hchk
  | succ d ih =>
    intro start count x hcnt hchk hs_odd hx_odd hlo hhi
    simp only [checkOddTree] at hchk
    by_cases hc1 : count ≤ 1
    · have hceq : count = 1 := by omega
      have hx : x = start := by omega
      subst hceq; subst hx
      simp only [le_refl, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hchk
      exact hchk
    · simp only [hc1, ↓reduceIte, Bool.and_eq_true] at hchk
      set half := count / 2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      by_cases hx_lt : x < start + 2 * half
      · exact ih start half x (by omega) hchk.1 hs_odd hx_odd hlo hx_lt
      · exact ih (start + 2 * half) (count - half) x (by omega) hchk.2
          (by omega) hx_odd (by omega) (by omega)

end Log45AndEliminationEngine

/-! ============================================================================
# Part 3: Certified Fixed-Point Ratios & Complete `m = 1, 2, 3, 4, 5` Classifications (`78` Sign-Cases)
============================================================================ -/

section OddACycleClassifications

private theorem fp_ratio_11 :
    ((3459431618637 : ℝ) / (FP_SCALE : ℝ)) < Real.log 11 / Real.log 2 ∧
      Real.log 11 / Real.log 2 < ((3459431618638 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45 log11_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)
private theorem fp_ratio_13 :
    ((3700439718141 : ℝ) / (FP_SCALE : ℝ)) < Real.log 13 / Real.log 2 ∧
      Real.log 13 / Real.log 2 < ((3700439718142 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45 log13_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)
private theorem fp_ratio_15 :
    ((3906890595608 : ℝ) / (FP_SCALE : ℝ)) < Real.log 15 / Real.log 2 ∧
      Real.log 15 / Real.log 2 < ((3906890595609 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45 log15_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)
private theorem fp_ratio_17 :
    ((4087462841250 : ℝ) / (FP_SCALE : ℝ)) < Real.log 17 / Real.log 2 ∧
      Real.log 17 / Real.log 2 < ((4087462841251 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45 log17_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)
private theorem fp_ratio_19 :
    ((4247927513443 : ℝ) / (FP_SCALE : ℝ)) < Real.log 19 / Real.log 2 ∧
      Real.log 19 / Real.log 2 < ((4247927513444 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45 log19_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)
private theorem fp_ratio_21 :
    ((4392317422778 : ℝ) / (FP_SCALE : ℝ)) < Real.log 21 / Real.log 2 ∧
      Real.log 21 / Real.log 2 < ((4392317422779 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45 log21_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)
private theorem fp_ratio_23 :
    ((4523561956057 : ℝ) / (FP_SCALE : ℝ)) < Real.log 23 / Real.log 2 ∧
      Real.log 23 / Real.log 2 < ((4523561956058 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45 log23_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)
private theorem fp_ratio_25 :
    ((4643856189774 : ℝ) / (FP_SCALE : ℝ)) < Real.log 25 / Real.log 2 ∧
      Real.log 25 / Real.log 2 < ((4643856189775 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45 log25_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)
private theorem fp_ratio_27 :
    ((4754887502163 : ℝ) / (FP_SCALE : ℝ)) < Real.log 27 / Real.log 2 ∧
      Real.log 27 / Real.log 2 < ((4754887502164 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45 log27_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)
private theorem fp_ratio_29 :
    ((4857980995127 : ℝ) / (FP_SCALE : ℝ)) < Real.log 29 / Real.log 2 ∧
      Real.log 29 / Real.log 2 < ((4857980995128 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45 log29_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem Kprime_le_11_m1 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 11 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((101 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log11_45 (by simp)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 52 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2397895272798370544061943577965129299821706849 2397895272798370544061943577965129299821706857 (2 ^ 52 - 1) 3
      [
    (103, 14201015305814581, 4105014022912959, 6232792196884418, 1801680993867881, 386, 405),
    (13, 339, 98, 128, 37, 36, 48),
    (6, 38, 11, 7, 2, 23, 12),
    (4, 17, 5, 7, 2, 11, 14)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log11_45 hD
    _ (2 ^ 52 - 1) 3 hchain (by omega)

theorem oddA_11_plus_m1_empty (C : AxbMCycle 11 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 3 := Kprime_le_11_m1 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 1 3459431618637 3459431618638 81136762724 2 1 3 = true := rfl
  have hgap_k := checkFPPlusTree_mem 2 1 3 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 2 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_11 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 11 true 1 0 0 1 1 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 0 1 1 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_11_minus_m1_empty (C : AxbMCycle 11 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 3 := Kprime_le_11_m1 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 1 3459431618637 3459431618638 378294855911 2 1 3 = true := rfl
  have hgap_k := checkFPMinusTree_mem 2 1 3 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 1 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_11 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem Kprime_le_11_m2 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 11 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 50 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((446 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log11_45 (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 52 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 2 446 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2397895272798370544061943577965129299821706849 2397895272798370544061943577965129299821706857 (2 ^ 52 - 1) 50
      [
    (448, 14201015305814581, 4105014022912959, 6232792196884418, 1801680993867881, 382, 401),
    (51, 1491, 431, 128, 37, 43, 44)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log11_45 hD
    _ (2 ^ 52 - 1) 50 hchain (by omega)

theorem oddA_11_plus_m2_empty (C : AxbMCycle 11 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 50 := Kprime_le_11_m2 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 2 3459431618637 3459431618638 1030110394 6 1 50 = true := rfl
  have hgap_k := checkFPPlusTree_mem 6 1 50 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 312 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_11 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 11 true 2 4 8 1 156 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 8 1 156 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_11_minus_m2_empty (C : AxbMCycle 11 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 50 := Kprime_le_11_m2 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 2 3459431618637 3459431618638 26358847288 6 1 50 = true := rfl
  have hgap_k := checkFPMinusTree_mem 6 1 50 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 13 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_11 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 11 false 2 3 3 1 6 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 3 1 6 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_11_m3 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 11 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 164 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((1643 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log11_45 (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 52 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 3 1643 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2397895272798370544061943577965129299821706849 2397895272798370544061943577965129299821706857 (2 ^ 52 - 1) 164
      [
    (1627, 14201015305814581, 4105014022912959, 6232792196884418, 1801680993867881, 377, 396),
    (255, 3283, 949, 3411, 986, 59, 62),
    (165, 851, 246, 128, 37, 34, 40)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log11_45 hD
    _ (2 ^ 52 - 1) 164 hchain (by omega)

theorem oddA_11_plus_m3_empty (C : AxbMCycle 11 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 164 := Kprime_le_11_m3 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 3 3459431618637 3459431618638 1030110394 8 1 164 = true := rfl
  have hgap_k := checkFPPlusTree_mem 8 1 164 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 467 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_11 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 11 true 3 4 8 1 233 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 8 1 233 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_11_minus_m3_empty (C : AxbMCycle 11 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 164 := Kprime_le_11_m3 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 3 3459431618637 3459431618638 23268515995 8 1 164 = true := rfl
  have hgap_k := checkFPMinusTree_mem 8 1 164 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 21 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_11 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 11 false 3 3 4 1 10 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 4 1 10 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_13_m1 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 13 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((101 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log13_45 (by simp)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 52 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2564949357461536736053487441565318604805267941 2564949357461536736053487441565318604805267948 (2 ^ 52 - 1) 3
      [
    (99, 11180674623207347, 3021444875427922, 6337846637785233, 1712727978438475, 387, 390),
    (9, 37, 10, 359, 97, 35, 33),
    (5, 11, 3, 26, 7, 13, 18),
    (4, 11, 3, 15, 4, 14, 13)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log13_45 hD
    _ (2 ^ 52 - 1) 3 hchain (by omega)

theorem oddA_13_plus_m1_empty (C : AxbMCycle 13 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 3 := Kprime_le_13_m1 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 1 3700439718141 3700439718142 299560281858 2 1 3 = true := rfl
  have hgap_k := checkFPPlusTree_mem 2 1 3 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 1 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_13 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

theorem oddA_13_minus_m1_empty (C : AxbMCycle 13 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 3 := Kprime_le_13_m1 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 1 3700439718141 3700439718142 101319154423 2 1 3 = true := rfl
  have hgap_k := checkFPMinusTree_mem 2 1 3 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 2 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_13 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 13 false 1 0 0 1 1 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 0 1 1 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_13_m2 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 13 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 36 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((471 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log13_45 (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 52 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 2 471 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2564949357461536736053487441565318604805267941 2564949357461536736053487441565318604805267948 (2 ^ 52 - 1) 36
      [
    (454, 11180674623207347, 3021444875427922, 6337846637785233, 1712727978438475, 382, 385),
    (75, 877, 237, 840, 227, 45, 63),
    (37, 37, 10, 248, 67, 30, 25)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log13_45 hD
    _ (2 ^ 52 - 1) 36 hchain (by omega)

theorem oddA_13_plus_m2_empty (C : AxbMCycle 13 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 36 := Kprime_le_13_m2 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 2 3700439718141 3700439718142 88127610166 6 1 36 = true := rfl
  have hgap_k := checkFPPlusTree_mem 6 1 36 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 3 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_13 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 13 true 2 2 0 1 1 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 0 1 1 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_13_minus_m2_empty (C : AxbMCycle 13 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 36 := Kprime_le_13_m2 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 2 3700439718141 3700439718142 4397181410 6 1 36 = true := rfl
  have hgap_k := checkFPMinusTree_mem 6 1 36 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 60 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_13 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 13 false 2 3 5 1 30 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 5 1 30 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_13_m3 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 13 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 266 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((1840 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log13_45 (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 52 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 3 1840 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2564949357461536736053487441565318604805267941 2564949357461536736053487441565318604805267948 (2 ^ 52 - 1) 266
      [
    (1748, 11180674623207347, 3021444875427922, 6337846637785233, 1712727978438475, 377, 380),
    (267, 5917, 1599, 840, 227, 53, 58)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log13_45 hD
    _ (2 ^ 52 - 1) 266 hchain (by omega)

private theorem oddChkP_13_m3_0 : checkOddTree 13 true 3 5 9 1 512 = true := rfl
private theorem oddChkP_13_m3_1 : checkOddTree 13 true 3 5 9 1025 512 = true := rfl
private theorem oddChkP_13_m3_2 : checkOddTree 13 true 3 5 6 2049 45 = true := rfl

theorem oddA_13_plus_m3_empty (C : AxbMCycle 13 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 266 := Kprime_le_13_m3 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 3 3700439718141 3700439718142 183981766 9 1 266 = true := rfl
  have hgap_k := checkFPPlusTree_mem 9 1 266 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 2139 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_13 hgap_k (by unfold FP_SCALE; decide)
  by_cases ho_0 : C.t i₀ < 1025
  · exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1 512 (C.t i₀) (by decide) oddChkP_13_m3_0 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_0)
  ·
    by_cases ho_1 : C.t i₀ < 2049
    · exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1025 512 (C.t i₀) (by decide) oddChkP_13_m3_1 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_1)
    ·
      exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 6 2049 45 (C.t i₀) (by decide) oddChkP_13_m3_2 rfl (C.ht_odd i₀) (by omega) (by omega))

theorem oddA_13_minus_m3_empty (C : AxbMCycle 13 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 266 := Kprime_le_13_m3 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 3 3700439718141 3700439718142 4213199417 9 1 266 = true := rfl
  have hgap_k := checkFPMinusTree_mem 9 1 266 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 94 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_13 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 13 false 3 4 6 1 47 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 6 1 47 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_15_m1 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 15 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((101 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log15_45 (by simp)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 52 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2708050201102210065996004570148713344173091905 2708050201102210065996004570148713344173091915 (2 ^ 52 - 1) 2
      [
    (99, 14489045142902591, 3708587376157598, 3831796227755513, 980778993930003, 384, 389),
    (11, 293, 75, 168, 43, 37, 43),
    (6, 39, 10, 4, 1, 21, 8),
    (3, 19, 5, 4, 1, 9, 11)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log15_45 hD
    _ (2 ^ 52 - 1) 2 hchain (by omega)

theorem oddA_15_plus_m1_only_one (C : AxbMCycle 15 1 1) : ∀ i : Fin 1, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 2 := Kprime_le_15_m1 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 1 3906890595608 3906890595609 93109404391 1 1 2 = true := rfl
  have hgap_k := checkFPPlusTree_mem 1 1 2 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 2 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_15 hgap_k (by unfold FP_SCALE; decide)
  have ht1 : C.t i₀ = 1 := by have := C.ht_pos i₀; omega
  exact one_valley_propagates_all_one_plus (s := 4) (by decide) C ht1

theorem oddA_15_minus_m1_empty (C : AxbMCycle 15 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 2 := Kprime_le_15_m1 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 1 3906890595608 3906890595609 813781191216 1 1 2 = true := rfl
  have hgap_k := checkFPMinusTree_mem 1 1 2 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 1 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_15 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem Kprime_le_15_m2 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 15 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 46 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((491 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log15_45 (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 52 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 2 491 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2708050201102210065996004570148713344173091905 2708050201102210065996004570148713344173091915 (2 ^ 52 - 1) 46
      [
    (472, 14489045142902591, 3708587376157598, 3831796227755513, 980778993930003, 379, 384),
    (64, 965, 247, 1133, 290, 50, 52),
    (47, 125, 32, 168, 43, 27, 38)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log15_45 hD
    _ (2 ^ 52 - 1) 46 hchain (by omega)

theorem oddA_15_plus_m2_only_one (C : AxbMCycle 15 1 2) : ∀ i : Fin 2, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 46 := Kprime_le_15_m2 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 2 3906890595608 3906890595609 3704388813 6 1 46 = true := rfl
  have hgap_k := checkFPPlusTree_mem 6 1 46 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 60 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_15 hgap_k (by unfold FP_SCALE; decide)
  have ht1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hsyr : checkOddTree 15 true 2 4 5 3 29 = true := rfl
    exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 5 3 29 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) hge3 (by omega))
  exact one_valley_propagates_all_one_plus (s := 4) (by decide) C ht1

theorem oddA_15_minus_m2_empty (C : AxbMCycle 15 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 46 := Kprime_le_15_m2 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 2 3906890595608 3906890595609 20499059456 6 1 46 = true := rfl
  have hgap_k := checkFPMinusTree_mem 6 1 46 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 11 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_15 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 15 false 2 4 3 1 5 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 3 1 5 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_15_m3 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 15 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 176 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((2018 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log15_45 (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 52 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 3 2018 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2708050201102210065996004570148713344173091905 2708050201102210065996004570148713344173091915 (2 ^ 52 - 1) 176
      [
    (1913, 14489045142902591, 3708587376157598, 3831796227755513, 980778993930003, 373, 379),
    (303, 2098, 537, 7427, 1901, 60, 60),
    (238, 965, 247, 1133, 290, 45, 47),
    (197, 797, 204, 168, 43, 39, 33),
    (177, 629, 161, 168, 43, 35, 33)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log15_45 hD
    _ (2 ^ 52 - 1) 176 hchain (by omega)

theorem oddA_15_plus_m3_only_one (C : AxbMCycle 15 1 3) : ∀ i : Fin 3, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 176 := Kprime_le_15_m3 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 3 3906890595608 3906890595609 3704388813 8 1 176 = true := rfl
  have hgap_k := checkFPPlusTree_mem 8 1 176 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 90 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_15 hgap_k (by unfold FP_SCALE; decide)
  have ht1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hsyr : checkOddTree 15 true 3 4 6 3 44 = true := rfl
    exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 6 3 44 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) hge3 (by omega))
  exact one_valley_propagates_all_one_plus (s := 4) (by decide) C ht1

theorem oddA_15_minus_m3_empty (C : AxbMCycle 15 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 176 := Kprime_le_15_m3 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 3 3906890595608 3906890595609 9385892888 8 1 176 = true := rfl
  have hgap_k := checkFPMinusTree_mem 8 1 176 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 36 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_15 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 15 false 3 4 5 1 18 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 5 1 18 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_17_m1 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 17 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((101 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log17_45 (by simp)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2833213344056216080249534617873126535588203010 2833213344056216080249534617873126535588203015 (2 ^ 55 - 1) 2
      [
    (107, 91179317878888068, 22307069549040025, 82349246549674897, 20146787811405418, 410, 423),
    (12, 421, 103, 327, 80, 42, 47),
    (7, 4, 1, 45, 11, 5, 24),
    (4, 4, 1, 25, 6, 9, 10),
    (3, 4, 1, 13, 3, 10, 7)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log17_45 hD
    _ (2 ^ 55 - 1) 2 hchain (by omega)

theorem oddA_17_plus_m1_empty (C : AxbMCycle 17 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 2 := Kprime_le_17_m1 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 1 4087462841250 4087462841251 825074317498 1 1 2 = true := rfl
  have hgap_k := checkFPPlusTree_mem 1 1 2 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 1 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_17 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

theorem oddA_17_minus_m1_only_one (C : AxbMCycle 17 (-1) 1) : ∀ i : Fin 1, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 2 := Kprime_le_17_m1 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 1 4087462841250 4087462841251 87462841250 1 1 2 = true := rfl
  have hgap_k := checkFPMinusTree_mem 1 1 2 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 2 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_17 hgap_k (by unfold FP_SCALE; decide)
  have ht1 : C.t i₀ = 1 := by have := C.ht_pos i₀; omega
  exact one_valley_propagates_all_one_minus (s := 4) (by decide) C ht1

private theorem Kprime_le_17_m2 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 17 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 37 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((509 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log17_45 (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 2 509 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2833213344056216080249534617873126535588203010 2833213344056216080249534617873126535588203015 (2 ^ 55 - 1) 37
      [
    (532, 91179317878888068, 22307069549040025, 82349246549674897, 20146787811405418, 405, 418),
    (81, 1075, 263, 1402, 343, 47, 63),
    (54, 94, 23, 327, 80, 27, 42),
    (38, 94, 23, 139, 34, 29, 27)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log17_45 hD
    _ (2 ^ 55 - 1) 37 hchain (by omega)

theorem oddA_17_plus_m2_empty (C : AxbMCycle 17 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 37 := Kprime_le_17_m2 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 2 4087462841250 4087462841251 26263397466 6 1 37 = true := rfl
  have hgap_k := checkFPPlusTree_mem 6 1 37 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 8 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_17 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 17 true 2 3 2 1 4 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 2 1 4 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_17_minus_m2_only_one (C : AxbMCycle 17 (-1) 2) : ∀ i : Fin 2, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 37 := Kprime_le_17_m2 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 2 4087462841250 4087462841251 11645348750 6 1 37 = true := rfl
  have hgap_k := checkFPMinusTree_mem 6 1 37 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 17 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_17 hgap_k (by unfold FP_SCALE; decide)
  have ht1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hsyr : checkOddTree 17 false 2 3 3 3 7 = true := rfl
    exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 3 3 7 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) hge3 (by omega))
  exact one_valley_propagates_all_one_minus (s := 4) (by decide) C ht1

private theorem Kprime_le_17_m3 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 17 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 207 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((2180 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log17_45 (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 3 2180 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2833213344056216080249534617873126535588203010 2833213344056216080249534617873126535588203015 (2 ^ 55 - 1) 207
      [
    (2246, 91179317878888068, 22307069549040025, 82349246549674897, 20146787811405418, 399, 412),
    (311, 8085, 1978, 1402, 343, 57, 57),
    (240, 1075, 263, 327, 80, 44, 36),
    (208, 748, 183, 327, 80, 38, 37)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log17_45 hD
    _ (2 ^ 55 - 1) 207 hchain (by omega)

theorem oddA_17_plus_m3_empty (C : AxbMCycle 17 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 207 := Kprime_le_17_m3 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 3 4087462841250 4087462841251 2972699920 8 1 207 = true := rfl
  have hgap_k := checkFPPlusTree_mem 8 1 207 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 98 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_17 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 17 true 3 4 6 1 49 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 6 1 49 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_17_minus_m3_only_one (C : AxbMCycle 17 (-1) 3) : ∀ i : Fin 3, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 207 := Kprime_le_17_m3 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 3 4087462841250 4087462841251 5699948750 8 1 207 = true := rfl
  have hgap_k := checkFPMinusTree_mem 8 1 207 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 51 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_17 hgap_k (by unfold FP_SCALE; decide)
  have ht1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hsyr : checkOddTree 17 false 3 4 5 3 24 = true := rfl
    exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 5 3 24 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) hge3 (by omega))
  exact one_valley_propagates_all_one_minus (s := 4) (by decide) C ht1

private theorem Kprime_le_19_m1 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 19 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 6 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((101 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log19_45 (by simp)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2944438979166440460009027431887853537237379256 2944438979166440460009027431887853537237379264 (2 ^ 55 - 1) 6
      [
    (104, 7573815398335732, 1782943652961727, 151366769760422323, 35633086789119135, 410, 399),
    (9, 429, 101, 17, 4, 35, 26),
    (7, 21, 5, 17, 4, 9, 27)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log19_45 hD
    _ (2 ^ 55 - 1) 6 hchain (by omega)

theorem oddA_19_plus_m1_empty (C : AxbMCycle 19 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 6 := Kprime_le_19_m1 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 1 4247927513443 4247927513444 8289946224 3 1 6 = true := rfl
  have hgap_k := checkFPPlusTree_mem 3 1 6 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 11 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_19 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 19 true 1 2 3 1 5 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 3 1 5 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_19_minus_m1_empty (C : AxbMCycle 19 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 6 := Kprime_le_19_m1 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 1 4247927513443 4247927513444 239637567215 3 1 6 = true := rfl
  have hgap_k := checkFPMinusTree_mem 3 1 6 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 1 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_19 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem Kprime_le_19_m2 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 19 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 30 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((525 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log19_45 (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 2 525 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2944438979166440460009027431887853537237379256 2944438979166440460009027431887853537237379264 (2 ^ 55 - 1) 30
      [
    (531, 7573815398335732, 1782943652961727, 151366769760422323, 35633086789119135, 404, 394),
    (67, 2039, 480, 514, 121, 48, 51),
    (31, 276, 65, 17, 4, 23, 23)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log19_45 hD
    _ (2 ^ 55 - 1) 30 hchain (by omega)

theorem oddA_19_plus_m2_empty (C : AxbMCycle 19 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 30 := Kprime_le_19_m2 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 2 4247927513443 4247927513444 8289946224 5 1 30 = true := rfl
  have hgap_k := checkFPPlusTree_mem 5 1 30 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 21 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_19 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 19 true 2 4 4 1 10 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 4 1 10 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_19_minus_m2_empty (C : AxbMCycle 19 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 30 := Kprime_le_19_m2 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 2 4247927513443 4247927513444 189897889847 5 1 30 = true := rfl
  have hgap_k := checkFPMinusTree_mem 5 1 30 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 1 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_19 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem Kprime_le_19_m3 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 19 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 267 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((2330 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log19_45 (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 3 2330 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2944438979166440460009027431887853537237379256 2944438979166440460009027431887853537237379264 (2 ^ 55 - 1) 267
      [
    (2319, 7573815398335732, 1782943652961727, 151366769760422323, 35633086789119135, 398, 388),
    (385, 5123, 1206, 5637, 1327, 59, 66),
    (268, 1525, 359, 514, 121, 40, 46)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log19_45 hD
    _ (2 ^ 55 - 1) 267 hchain (by omega)

theorem oddA_19_plus_m3_empty (C : AxbMCycle 19 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 267 := Kprime_le_19_m3 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 3 4247927513443 4247927513444 770873276 9 1 267 = true := rfl
  have hgap_k := checkFPPlusTree_mem 9 1 267 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 331 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_19 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 19 true 3 4 8 1 165 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 8 1 165 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_19_minus_m3_empty (C : AxbMCycle 19 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 267 := Kprime_le_19_m3 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 3 4247927513443 4247927513444 6748199434 9 1 267 = true := rfl
  have hgap_k := checkFPMinusTree_mem 9 1 267 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 38 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_19 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 19 false 3 4 5 1 19 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 5 1 19 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_21_m1 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 21 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 5 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((101 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log21_45 (by simp)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3044522437723422996500597980365705434284575282 3044522437723422996500597980365705434284575290 (2 ^ 55 - 1) 5
      [
    (104, 127136278723857350, 28945148195465737, 32431490818910573, 7383685580354318, 409, 410),
    (11, 224, 51, 347, 79, 39, 43),
    (6, 35, 8, 22, 5, 16, 21)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log21_45 hD
    _ (2 ^ 55 - 1) 5 hchain (by omega)

theorem oddA_21_plus_m1_empty (C : AxbMCycle 21 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 5 := Kprime_le_21_m1 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 1 4392317422778 4392317422779 38412886105 3 1 5 = true := rfl
  have hgap_k := checkFPPlusTree_mem 3 1 5 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 2 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_21 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 21 true 1 1 0 1 1 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 0 1 1 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_21_minus_m1_empty (C : AxbMCycle 21 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 5 := Kprime_le_21_m1 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 1 4392317422778 4392317422779 176952268334 3 1 5 = true := rfl
  have hgap_k := checkFPMinusTree_mem 3 1 5 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 1 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_21 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem Kprime_le_21_m2 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 21 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 39 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((540 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log21_45 (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 2 540 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3044522437723422996500597980365705434284575282 3044522437723422996500597980365705434284575290 (2 ^ 55 - 1) 39
      [
    (547, 127136278723857350, 28945148195465737, 32431490818910573, 7383685580354318, 403, 405),
    (69, 571, 130, 2060, 469, 49, 51),
    (48, 224, 51, 123, 28, 35, 28),
    (40, 101, 23, 123, 28, 25, 29)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log21_45 hD
    _ (2 ^ 55 - 1) 39 hchain (by omega)

theorem oddA_21_plus_m2_empty (C : AxbMCycle 21 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 39 := Kprime_le_21_m2 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 2 4392317422778 4392317422779 15112162188 6 1 39 = true := rfl
  have hgap_k := checkFPPlusTree_mem 6 1 39 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 11 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_21 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 21 true 2 3 3 1 5 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 3 1 5 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_21_minus_m2_empty (C : AxbMCycle 21 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 39 := Kprime_le_21_m2 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 2 4392317422778 4392317422779 23300723894 6 1 39 = true := rfl
  have hgap_k := checkFPMinusTree_mem 6 1 39 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 7 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_21 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 21 false 2 2 2 1 3 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 2 1 3 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_21_m3 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 21 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 265 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((2469 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log21_45 (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 3 2469 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3044522437723422996500597980365705434284575282 3044522437723422996500597980365705434284575290 (2 ^ 55 - 1) 265
      [
    (2457, 127136278723857350, 28945148195465737, 32431490818910573, 7383685580354318, 397, 398),
    (445, 6975, 1588, 10177, 2317, 72, 62),
    (266, 571, 130, 1489, 339, 43, 42)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log21_45 hD
    _ (2 ^ 55 - 1) 265 hchain (by omega)

theorem oddA_21_plus_m3_empty (C : AxbMCycle 21 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 265 := Kprime_le_21_m3 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 3 4392317422778 4392317422779 5658639189 9 1 265 = true := rfl
  have hgap_k := checkFPPlusTree_mem 9 1 265 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 41 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_21 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 21 true 3 4 5 1 20 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 5 1 20 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_21_minus_m3_empty (C : AxbMCycle 21 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 265 := Kprime_le_21_m3 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 3 4392317422778 4392317422779 1264961140 9 1 265 = true := rfl
  have hgap_k := checkFPMinusTree_mem 9 1 265 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 181 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_21 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 21 false 3 4 7 1 90 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 7 1 90 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_23_m1 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 23 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 4 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((101 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log23_45 (by simp)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3135494215929149690806752831810196118442380311 3135494215929149690806752831810196118442380318 (2 ^ 55 - 1) 4
      [
    (106, 51102864249552841, 11297040859830939, 119900569483483737, 26505786954666962, 418, 408),
    (10, 389, 86, 95, 21, 36, 37),
    (5, 9, 2, 41, 9, 15, 14)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log23_45 hD
    _ (2 ^ 55 - 1) 4 hchain (by omega)

theorem oddA_23_plus_m1_empty (C : AxbMCycle 23 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 4 := Kprime_le_23_m1 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 1 4523561956057 4523561956058 429314131826 2 1 4 = true := rfl
  have hgap_k := checkFPPlusTree_mem 2 1 4 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 1 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_23 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

theorem oddA_23_minus_m1_empty (C : AxbMCycle 23 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 4 := Kprime_le_23_m1 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 1 4523561956057 4523561956058 47123912114 2 1 4 = true := rfl
  have hgap_k := checkFPMinusTree_mem 2 1 4 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 2 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_23 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 23 false 1 1 0 1 1 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 0 1 1 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_23_m2 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 23 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 45 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((553 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log23_45 (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 2 553 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3135494215929149690806752831810196118442380311 3135494215929149690806752831810196118442380318 (2 ^ 55 - 1) 45
      [
    (571, 51102864249552841, 11297040859830939, 119900569483483737, 26505786954666962, 413, 402),
    (81, 864, 191, 1823, 403, 58, 47),
    (46, 294, 65, 95, 21, 29, 32)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log23_45 hD
    _ (2 ^ 55 - 1) 45 hchain (by omega)

theorem oddA_23_plus_m2_empty (C : AxbMCycle 23 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 45 := Kprime_le_23_m2 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 2 4523561956057 4523561956058 5198922782 6 1 45 = true := rfl
  have hgap_k := checkFPPlusTree_mem 6 1 45 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 27 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_23 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 23 true 2 3 4 1 13 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 4 1 13 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_23_minus_m2_empty (C : AxbMCycle 23 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 45 := Kprime_le_23_m2 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 2 4523561956057 4523561956058 36726066508 6 1 45 = true := rfl
  have hgap_k := checkFPMinusTree_mem 6 1 45 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 4 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_23 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 23 false 2 2 1 1 2 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 1 1 2 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_23_m3 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 23 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 337 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((2599 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log23_45 (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 3 2599 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3135494215929149690806752831810196118442380311 3135494215929149690806752831810196118442380318 (2 ^ 55 - 1) 337
      [
    (2638, 51102864249552841, 11297040859830939, 119900569483483737, 26505786954666962, 406, 396),
    (390, 864, 191, 11327, 2504, 51, 60),
    (338, 864, 191, 959, 212, 52, 37)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log23_45 hD
    _ (2 ^ 55 - 1) 337 hchain (by omega)

theorem oddA_23_plus_m3_empty (C : AxbMCycle 23 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 337 := Kprime_le_23_m3 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 3 4523561956057 4523561956058 4865315704 9 1 337 = true := rfl
  have hgap_k := checkFPPlusTree_mem 9 1 337 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 43 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_23 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 23 true 3 4 5 1 21 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 5 1 21 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_23_minus_m3_empty (C : AxbMCycle 23 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 337 := Kprime_le_23_m3 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 3 4523561956057 4523561956058 333606887 9 1 337 = true := rfl
  have hgap_k := checkFPMinusTree_mem 9 1 337 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 618 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_23 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 23 false 3 4 9 1 309 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1 309 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_25_m1 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 25 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 4 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((101 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log25_45 (by simp)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3218875824868200749201518666452375279051202696 3218875824868200749201518666452375279051202714 (2 ^ 55 - 1) 4
      [
    (107, 141116600637221848, 30387805924728145, 78567331444767769, 16918553941822023, 411, 421),
    (13, 339, 73, 274, 59, 50, 37),
    (6, 51, 11, 14, 3, 21, 15),
    (5, 23, 5, 14, 3, 11, 16)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log25_45 hD
    _ (2 ^ 55 - 1) 4 hchain (by omega)

theorem oddA_25_plus_m1_empty (C : AxbMCycle 25 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 4 := Kprime_le_25_m1 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 1 4643856189774 4643856189775 68431430675 2 1 4 = true := rfl
  have hgap_k := checkFPPlusTree_mem 2 1 4 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 1 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_25 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

theorem oddA_25_minus_m1_empty (C : AxbMCycle 25 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 4 := Kprime_le_25_m1 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 1 4643856189774 4643856189775 287712379548 2 1 4 = true := rfl
  have hgap_k := checkFPMinusTree_mem 2 1 4 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 1 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_25 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem Kprime_le_25_m2 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 25 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 36 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((565 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log25_45 (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 2 565 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3218875824868200749201518666452375279051202696 3218875824868200749201518666452375279051202714 (2 ^ 55 - 1) 36
      [
    (587, 141116600637221848, 30387805924728145, 78567331444767769, 16918553941822023, 405, 415),
    (77, 339, 73, 2647, 570, 44, 54),
    (64, 339, 73, 274, 59, 45, 31),
    (47, 65, 14, 274, 59, 24, 33),
    (40, 65, 14, 209, 45, 25, 28),
    (37, 65, 14, 144, 31, 26, 24)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log25_45 hD
    _ (2 ^ 55 - 1) 36 hchain (by omega)

theorem oddA_25_plus_m2_empty (C : AxbMCycle 25 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 36 := Kprime_le_25_m2 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 2 4643856189774 4643856189775 40458116975 6 1 36 = true := rfl
  have hgap_k := checkFPPlusTree_mem 6 1 36 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 4 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_25 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 25 true 2 2 1 1 2 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 1 1 2 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_25_minus_m2_empty (C : AxbMCycle 25 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 36 := Kprime_le_25_m2 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 2 4643856189774 4643856189775 13986656836 6 1 36 = true := rfl
  have hgap_k := checkFPMinusTree_mem 6 1 36 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 10 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_25 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 25 false 2 3 3 1 5 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 3 1 5 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_25_m3 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 25 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 265 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((2721 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log25_45 (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 3 2721 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3218875824868200749201518666452375279051202696 3218875824868200749201518666452375279051202714 (2 ^ 55 - 1) 265
      [
    (2776, 141116600637221848, 30387805924728145, 78567331444767769, 16918553941822023, 399, 408),
    (483, 9297, 2002, 12283, 2645, 71, 64),
    (286, 339, 73, 1969, 424, 39, 42),
    (266, 339, 73, 1291, 278, 39, 37)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log25_45 hD
    _ (2 ^ 55 - 1) 265 hchain (by omega)

theorem oddA_25_plus_m3_empty (C : AxbMCycle 25 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 265 := Kprime_le_25_m3 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 3 4643856189774 4643856189775 9481096125 9 1 265 = true := rfl
  have hgap_k := checkFPPlusTree_mem 9 1 265 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 20 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_25 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 25 true 3 3 4 1 10 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 4 1 10 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_25_minus_m3_empty (C : AxbMCycle 25 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 265 := Kprime_le_25_m3 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 3 4643856189774 4643856189775 1501853502 9 1 265 = true := rfl
  have hgap_k := checkFPMinusTree_mem 9 1 265 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 126 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_25 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 25 false 3 4 6 1 63 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 6 1 63 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_27_m1 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 27 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 5 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((101 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log27_45 (by simp)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3295836866004329074185735710767577113942471671 3295836866004329074185735710767577113942471674 (2 ^ 55 - 1) 5
      [
    (105, 29644583530656972, 6234549927241963, 157337933342942527, 33089727837168375, 407, 413),
    (14, 252, 53, 485, 102, 37, 52),
    (6, 19, 4, 62, 13, 23, 17)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log27_45 hD
    _ (2 ^ 55 - 1) 5 hchain (by omega)

theorem oddA_27_plus_m1_empty (C : AxbMCycle 27 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 5 := Kprime_le_27_m1 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 1 4754887502163 4754887502164 225562489180 3 1 5 = true := rfl
  have hgap_k := checkFPPlusTree_mem 3 1 5 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 1 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_27 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

theorem oddA_27_minus_m1_empty (C : AxbMCycle 27 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 5 := Kprime_le_27_m1 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 1 4754887502163 4754887502164 19550008652 3 1 5 = true := rfl
  have hgap_k := checkFPMinusTree_mem 3 1 5 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 3 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_27 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 27 false 1 2 0 1 1 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 0 1 1 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_27_m2 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 27 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 26 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((576 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log27_45 (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 2 576 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3295836866004329074185735710767577113942471671 3295836866004329074185735710767577113942471674 (2 ^ 55 - 1) 26
      [
    (587, 29644583530656972, 6234549927241963, 157337933342942527, 33089727837168375, 401, 407),
    (80, 2677, 563, 485, 102, 55, 46),
    (49, 252, 53, 233, 49, 34, 33),
    (41, 19, 4, 214, 45, 16, 27),
    (34, 19, 4, 176, 37, 17, 23),
    (31, 19, 4, 157, 33, 18, 21),
    (29, 19, 4, 138, 29, 18, 20),
    (27, 19, 4, 119, 25, 18, 18)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log27_45 hD
    _ (2 ^ 55 - 1) 26 hchain (by omega)

theorem oddA_27_plus_m2_empty (C : AxbMCycle 27 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 26 := Kprime_le_27_m2 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 2 4754887502163 4754887502164 127812445900 5 1 26 = true := rfl
  have hgap_k := checkFPPlusTree_mem 5 1 26 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 1 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_27 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

theorem oddA_27_minus_m2_empty (C : AxbMCycle 27 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 26 := Kprime_le_27_m2 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 2 4754887502163 4754887502164 19550008652 5 1 26 = true := rfl
  have hgap_k := checkFPMinusTree_mem 5 1 26 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 6 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_27 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 27 false 2 3 2 1 3 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 2 1 3 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_27_m3 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 27 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 290 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((2837 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log27_45 (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 3 2837 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3295836866004329074185735710767577113942471671 3295836866004329074185735710767577113942471674 (2 ^ 55 - 1) 290
      [
    (2837, 29644583530656972, 6234549927241963, 157337933342942527, 33089727837168375, 394, 400),
    (433, 3162, 665, 13133, 2762, 61, 61),
    (291, 1707, 359, 485, 102, 41, 41)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log27_45 hD
    _ (2 ^ 55 - 1) 290 hchain (by omega)

theorem oddA_27_plus_m3_empty (C : AxbMCycle 27 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 290 := Kprime_le_27_m3 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 3 4754887502163 4754887502164 1474779272 9 1 290 = true := rfl
  have hgap_k := checkFPPlusTree_mem 9 1 290 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 118 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_27 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 27 true 3 4 6 1 59 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 6 1 59 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_27_minus_m3_empty (C : AxbMCycle 27 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 290 := Kprime_le_27_m3 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 3 4754887502163 4754887502164 6088055891 9 1 290 = true := rfl
  have hgap_k := checkFPMinusTree_mem 9 1 290 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 29 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_27 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 27 false 3 4 4 1 14 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 4 1 14 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_29_m1 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 29 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 7 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((101 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log29_45 (by simp)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3367295829986474027183272032361911605494512907 3367295829986474027183272032361911605494512918 (2 ^ 55 - 1) 7
      [
    (107, 67355276167783369, 13864870248635997, 135330435805831266, 27857341546120529, 420, 410),
    (9, 34, 7, 515, 106, 31, 34),
    (8, 34, 7, 39, 8, 31, 15)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log29_45 hD
    _ (2 ^ 55 - 1) 7 hchain (by omega)

theorem oddA_29_plus_m1_empty (C : AxbMCycle 29 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 7 := Kprime_le_29_m1 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 1 4857980995127 4857980995128 142019004872 3 1 7 = true := rfl
  have hgap_k := checkFPPlusTree_mem 3 1 7 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 1 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_29 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

theorem oddA_29_minus_m1_empty (C : AxbMCycle 29 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 7 := Kprime_le_29_m1 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 1 4857980995127 4857980995128 5866965889 3 1 7 = true := rfl
  have hgap_k := checkFPMinusTree_mem 3 1 7 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 10 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_29 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 29 false 1 2 3 1 5 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 3 1 5 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_29_m2 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 29 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 38 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((586 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log29_45 (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 2 586 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3367295829986474027183272032361911605494512907 3367295829986474027183272032361911605494512918 (2 ^ 55 - 1) 38
      [
    (607, 67355276167783369, 13864870248635997, 135330435805831266, 27857341546120529, 414, 404),
    (78, 2497, 514, 821, 169, 53, 50),
    (39, 34, 7, 345, 71, 26, 25)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log29_45 hD
    _ (2 ^ 55 - 1) 38 hchain (by omega)

theorem oddA_29_plus_m2_empty (C : AxbMCycle 29 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 38 := Kprime_le_29_m2 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 2 4857980995127 4857980995128 112684175392 6 1 38 = true := rfl
  have hgap_k := checkFPPlusTree_mem 6 1 38 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 1 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_29 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

theorem oddA_29_minus_m2_empty (C : AxbMCycle 29 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 38 := Kprime_le_29_m2 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 2 4857980995127 4857980995128 5866965889 6 1 38 = true := rfl
  have hgap_k := checkFPMinusTree_mem 6 1 38 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 19 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_29 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 29 false 2 3 4 1 9 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 4 1 9 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_29_m3 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 29 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 324 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((2946 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log29_45 (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 3 2946 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3367295829986474027183272032361911605494512907 3367295829986474027183272032361911605494512918 (2 ^ 55 - 1) 324
      [
    (2998, 67355276167783369, 13864870248635997, 135330435805831266, 27857341546120529, 407, 397),
    (457, 11596, 2387, 4139, 852, 61, 62),
    (325, 1676, 345, 821, 169, 42, 44)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log29_45 hD
    _ (2 ^ 55 - 1) 324 hchain (by omega)

theorem oddA_29_plus_m3_empty (C : AxbMCycle 29 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 324 := Kprime_le_29_m3 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 3 4857980995127 4857980995128 1211823368 9 1 324 = true := rfl
  have hgap_k := checkFPPlusTree_mem 9 1 324 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 133 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_29 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 29 true 3 4 7 1 66 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 7 1 66 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_29_minus_m3_empty (C : AxbMCycle 29 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 324 := Kprime_le_29_m3 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 3 4857980995127 4857980995128 4655142352 9 1 324 = true := rfl
  have hgap_k := checkFPMinusTree_mem 9 1 324 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 35 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_29 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 29 false 3 4 5 1 17 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 5 1 17 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_11_m4 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 11 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 520 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((5783 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log11_45 (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 52 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 4 5783 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2397895272798370544061943577965129299821706849 2397895272798370544061943577965129299821706857 (2 ^ 52 - 1) 520
      [
    (5639, 14201015305814581, 4105014022912959, 6232792196884418, 1801680993867881, 371, 390),
    (1085, 6694, 1935, 16799, 4856, 64, 75),
    (820, 3283, 949, 3411, 986, 54, 56),
    (622, 2771, 801, 128, 37, 43, 34),
    (550, 2131, 616, 128, 37, 38, 35),
    (521, 1875, 542, 128, 37, 36, 35)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log11_45 hD
    _ (2 ^ 52 - 1) 520 hchain (by omega)

theorem oddA_11_plus_m4_empty (C : AxbMCycle 11 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 520 := Kprime_le_11_m4 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 4 3459431618637 3459431618638 1030110394 10 1 520 = true := rfl
  have hgap_k := checkFPPlusTree_mem 10 1 520 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 623 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_11 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 11 true 4 5 9 1 311 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1 311 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

theorem oddA_11_minus_m4_empty (C : AxbMCycle 11 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 520 := Kprime_le_11_m4 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 4 3459431618637 3459431618638 12967411685 10 1 520 = true := rfl
  have hgap_k := checkFPMinusTree_mem 10 1 520 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 50 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_11 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 11 false 4 4 5 1 25 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 5 1 25 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_13_m4 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 13 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 897 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((6907 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log13_45 (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 52 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 4 6907 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2564949357461536736053487441565318604805267941 2564949357461536736053487441565318604805267948 (2 ^ 52 - 1) 897
      [
    (6459, 11180674623207347, 3021444875427922, 6337846637785233, 1712727978438475, 371, 374),
    (1399, 19357, 5231, 20197, 5458, 68, 81),
    (898, 5077, 1372, 840, 227, 46, 52)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log13_45 hD
    _ (2 ^ 52 - 1) 897 hchain (by omega)

private theorem oddChkP_13_m4_0 : checkOddTree 13 true 4 5 9 1 512 = true := rfl
private theorem oddChkP_13_m4_1 : checkOddTree 13 true 4 5 9 1025 512 = true := rfl
private theorem oddChkP_13_m4_2 : checkOddTree 13 true 4 5 9 2049 402 = true := rfl

theorem oddA_13_plus_m4_empty (C : AxbMCycle 13 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 897 := Kprime_le_13_m4 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPPlusTree 4 3700439718141 3700439718142 183981766 10 1 897 = true := rfl
  have hgap_k := checkFPPlusTree_mem 10 1 897 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 2852 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_13 hgap_k (by unfold FP_SCALE; decide)
  by_cases ho_0 : C.t i₀ < 1025
  · exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1 512 (C.t i₀) (by decide) oddChkP_13_m4_0 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_0)
  ·
    by_cases ho_1 : C.t i₀ < 2049
    · exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1025 512 (C.t i₀) (by decide) oddChkP_13_m4_1 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_1)
    ·
      exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 2049 402 (C.t i₀) (by decide) oddChkP_13_m4_2 rfl (C.ht_odd i₀) (by omega) (by omega))

theorem oddA_13_minus_m4_empty (C : AxbMCycle 13 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 897 := Kprime_le_13_m4 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hfp_chk : checkFPMinusTree 4 3700439718141 3700439718142 3845235431 10 1 897 = true := rfl
  have hgap_k := checkFPMinusTree_mem 10 1 897 (C.K / Nat.gcd C.S C.K) (by decide) hfp_chk hKp_pos (by omega)
  have ht_lt : C.t i₀ < 137 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_13 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 13 false 4 5 7 1 68 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 7 1 68 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_15_m4 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 15 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 1077 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((7981 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log15_45 (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 52 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 4 7981 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2708050201102210065996004570148713344173091905 2708050201102210065996004570148713344173091915 (2 ^ 52 - 1) 1077
      [
    (7443, 14489045142902591, 3708587376157598, 3831796227755513, 980778993930003, 367, 373),
    (1557, 15819, 4049, 13721, 3512, 78, 64),
    (1078, 2098, 537, 5329, 1364, 54, 51)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log15_45 hD
    _ (2 ^ 52 - 1) 1077 hchain (by omega)

private theorem fpChkP_15_m4_0 : checkFPPlusTree 4 3906890595608 3906890595609 1477431357 10 1 1024 = true := rfl
private theorem fpChkP_15_m4_1 : checkFPPlusTree 4 3906890595608 3906890595609 1477431357 6 1025 53 = true := rfl

theorem oddA_15_plus_m4_only_one (C : AxbMCycle 15 1 4) : ∀ i : Fin 4, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 1077 := Kprime_le_15_m4 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hgap_k : let K' := C.K / Nat.gcd C.S C.K
      K' * 3906890595609 ≤ FP_SCALE * ((K' * 3906890595608) / FP_SCALE + 1) ∧
      1477431357 ≤ ((4 + K' - 1) / K') * (FP_SCALE * ((K' * 3906890595608) / FP_SCALE + 1) - K' * 3906890595609) := by
    by_cases h_0 : C.K / Nat.gcd C.S C.K < 1025
    · exact checkFPPlusTree_mem 10 1 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_15_m4_0 (by omega) h_0
    ·
      exact checkFPPlusTree_mem 6 1025 53 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_15_m4_1 (by omega) (by omega)
  have ht_lt : C.t i₀ < 301 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_15 hgap_k (by unfold FP_SCALE; decide)
  have ht1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hsyr : checkOddTree 15 true 4 5 8 3 149 = true := rfl
    exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 8 3 149 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) hge3 (by omega))
  exact one_valley_propagates_all_one_plus (s := 4) (by decide) C ht1

private theorem fpChkM_15_m4_0 : checkFPMinusTree 4 3906890595608 3906890595609 249841496 10 1 1024 = true := rfl
private theorem fpChkM_15_m4_1 : checkFPMinusTree 4 3906890595608 3906890595609 249841496 6 1025 53 = true := rfl
private theorem oddChkM_15_m4_0 : checkOddTree 15 false 4 5 9 1 512 = true := rfl
private theorem oddChkM_15_m4_1 : checkOddTree 15 false 4 5 9 1025 376 = true := rfl

theorem oddA_15_minus_m4_empty (C : AxbMCycle 15 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 1077 := Kprime_le_15_m4 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hgap_k : let K' := C.K / Nat.gcd C.S C.K
      FP_SCALE * ((K' * 3906890595609) / FP_SCALE) ≤ K' * 3906890595608 ∧
      249841496 ≤ ((4 + K' - 1) / K') * (K' * 3906890595608 - FP_SCALE * ((K' * 3906890595609) / FP_SCALE)) := by
    by_cases h_0 : C.K / Nat.gcd C.S C.K < 1025
    · exact checkFPMinusTree_mem 10 1 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_15_m4_0 (by omega) h_0
    ·
      exact checkFPMinusTree_mem 6 1025 53 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_15_m4_1 (by omega) (by omega)
  have ht_lt : C.t i₀ < 1777 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_15 hgap_k (by unfold FP_SCALE; decide)
  by_cases ho_0 : C.t i₀ < 1025
  · exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1 512 (C.t i₀) (by decide) oddChkM_15_m4_0 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_0)
  ·
    exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1025 376 (C.t i₀) (by decide) oddChkM_15_m4_1 rfl (C.ht_odd i₀) (by omega) (by omega))

private theorem Kprime_le_17_m4 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 17 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 1170 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((9009 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log17_45 (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 4 9009 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2833213344056216080249534617873126535588203010 2833213344056216080249534617873126535588203015 (2 ^ 55 - 1) 1170
      [
    (9122, 91179317878888068, 22307069549040025, 82349246549674897, 20146787811405418, 392, 405),
    (1712, 16497, 4036, 34396, 8415, 76, 69),
    (1171, 6683, 1635, 1402, 343, 49, 51)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log17_45 hD
    _ (2 ^ 55 - 1) 1170 hchain (by omega)

private theorem fpChkP_17_m4_0 : checkFPPlusTree 4 4087462841250 4087462841251 245450907 10 1 1024 = true := rfl
private theorem fpChkP_17_m4_1 : checkFPPlusTree 4 4087462841250 4087462841251 245450907 8 1025 146 = true := rfl
private theorem oddChkP_17_m4_0 : checkOddTree 17 true 4 5 9 1 512 = true := rfl
private theorem oddChkP_17_m4_1 : checkOddTree 17 true 4 5 9 1025 272 = true := rfl

theorem oddA_17_plus_m4_empty (C : AxbMCycle 17 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 1170 := Kprime_le_17_m4 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hgap_k : let K' := C.K / Nat.gcd C.S C.K
      K' * 4087462841251 ≤ FP_SCALE * ((K' * 4087462841250) / FP_SCALE + 1) ∧
      245450907 ≤ ((4 + K' - 1) / K') * (FP_SCALE * ((K' * 4087462841250) / FP_SCALE + 1) - K' * 4087462841251) := by
    by_cases h_0 : C.K / Nat.gcd C.S C.K < 1025
    · exact checkFPPlusTree_mem 10 1 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_17_m4_0 (by omega) h_0
    ·
      exact checkFPPlusTree_mem 8 1025 146 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_17_m4_1 (by omega) (by omega)
  have ht_lt : C.t i₀ < 1568 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_17 hgap_k (by unfold FP_SCALE; decide)
  by_cases ho_0 : C.t i₀ < 1025
  · exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1 512 (C.t i₀) (by decide) oddChkP_17_m4_0 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_0)
  ·
    exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1025 272 (C.t i₀) (by decide) oddChkP_17_m4_1 rfl (C.ht_odd i₀) (by omega) (by omega))

private theorem fpChkM_17_m4_0 : checkFPMinusTree 4 4087462841250 4087462841251 2236346250 10 1 1024 = true := rfl
private theorem fpChkM_17_m4_1 : checkFPMinusTree 4 4087462841250 4087462841251 2236346250 8 1025 146 = true := rfl

theorem oddA_17_minus_m4_only_one (C : AxbMCycle 17 (-1) 4) : ∀ i : Fin 4, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 1170 := Kprime_le_17_m4 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hgap_k : let K' := C.K / Nat.gcd C.S C.K
      FP_SCALE * ((K' * 4087462841251) / FP_SCALE) ≤ K' * 4087462841250 ∧
      2236346250 ≤ ((4 + K' - 1) / K') * (K' * 4087462841250 - FP_SCALE * ((K' * 4087462841251) / FP_SCALE)) := by
    by_cases h_0 : C.K / Nat.gcd C.S C.K < 1025
    · exact checkFPMinusTree_mem 10 1 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_17_m4_0 (by omega) h_0
    ·
      exact checkFPMinusTree_mem 8 1025 146 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_17_m4_1 (by omega) (by omega)
  have ht_lt : C.t i₀ < 173 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_17 hgap_k (by unfold FP_SCALE; decide)
  have ht1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hsyr : checkOddTree 17 false 4 4 7 3 85 = true := rfl
    exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 7 3 85 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) hge3 (by omega))
  exact one_valley_propagates_all_one_minus (s := 4) (by decide) C ht1

private theorem Kprime_le_19_m4 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 19 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 1474 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((9995 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log19_45 (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 4 9995 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2944438979166440460009027431887853537237379256 2944438979166440460009027431887853537237379264 (2 ^ 55 - 1) 1474
      [
    (9796, 7573815398335732, 1782943652961727, 151366769760422323, 35633086789119135, 392, 381),
    (2024, 22034, 5187, 27671, 6514, 81, 67),
    (1475, 5123, 1206, 5637, 1327, 52, 59)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log19_45 hD
    _ (2 ^ 55 - 1) 1474 hchain (by omega)

private theorem fpChkP_19_m4_0 : checkFPPlusTree 4 4247927513443 4247927513444 189659812 10 1 1024 = true := rfl
private theorem fpChkP_19_m4_1 : checkFPPlusTree 4 4247927513443 4247927513444 189659812 9 1025 450 = true := rfl
private theorem oddChkP_19_m4_0 : checkOddTree 19 true 4 5 9 1 512 = true := rfl
private theorem oddChkP_19_m4_1 : checkOddTree 19 true 4 5 9 1025 383 = true := rfl

theorem oddA_19_plus_m4_empty (C : AxbMCycle 19 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 1474 := Kprime_le_19_m4 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hgap_k : let K' := C.K / Nat.gcd C.S C.K
      K' * 4247927513444 ≤ FP_SCALE * ((K' * 4247927513443) / FP_SCALE + 1) ∧
      189659812 ≤ ((4 + K' - 1) / K') * (FP_SCALE * ((K' * 4247927513443) / FP_SCALE + 1) - K' * 4247927513444) := by
    by_cases h_0 : C.K / Nat.gcd C.S C.K < 1025
    · exact checkFPPlusTree_mem 10 1 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_19_m4_0 (by omega) h_0
    ·
      exact checkFPPlusTree_mem 9 1025 450 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_19_m4_1 (by omega) (by omega)
  have ht_lt : C.t i₀ < 1790 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_19 hgap_k (by unfold FP_SCALE; decide)
  by_cases ho_0 : C.t i₀ < 1025
  · exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1 512 (C.t i₀) (by decide) oddChkP_19_m4_0 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_0)
  ·
    exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1025 383 (C.t i₀) (by decide) oddChkP_19_m4_1 rfl (C.ht_odd i₀) (by omega) (by omega))

private theorem fpChkM_19_m4_0 : checkFPMinusTree 4 4247927513443 4247927513444 581212258 10 1 1024 = true := rfl
private theorem fpChkM_19_m4_1 : checkFPMinusTree 4 4247927513443 4247927513444 581212258 9 1025 450 = true := rfl

theorem oddA_19_minus_m4_empty (C : AxbMCycle 19 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 1474 := Kprime_le_19_m4 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hgap_k : let K' := C.K / Nat.gcd C.S C.K
      FP_SCALE * ((K' * 4247927513444) / FP_SCALE) ≤ K' * 4247927513443 ∧
      581212258 ≤ ((4 + K' - 1) / K') * (K' * 4247927513443 - FP_SCALE * ((K' * 4247927513444) / FP_SCALE)) := by
    by_cases h_0 : C.K / Nat.gcd C.S C.K < 1025
    · exact checkFPMinusTree_mem 10 1 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_19_m4_0 (by omega) h_0
    ·
      exact checkFPMinusTree_mem 9 1025 450 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_19_m4_1 (by omega) (by omega)
  have ht_lt : C.t i₀ < 585 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_19 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 19 false 4 5 9 1 292 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1 292 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_21_m4 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 21 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 1778 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((10943 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log21_45 (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 4 10943 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3044522437723422996500597980365705434284575282 3044522437723422996500597980365705434284575290 (2 ^ 55 - 1) 1778
      [
    (10725, 127136278723857350, 28945148195465737, 32431490818910573, 7383685580354318, 390, 392),
    (1916, 6975, 1588, 45052, 10257, 65, 70),
    (1779, 6975, 1588, 3202, 729, 65, 48)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log21_45 hD
    _ (2 ^ 55 - 1) 1778 hchain (by omega)

private theorem fpChkP_21_m4_0 : checkFPPlusTree 4 4392317422778 4392317422779 598794109 10 1 1024 = true := rfl
private theorem fpChkP_21_m4_1 : checkFPPlusTree 4 4392317422778 4392317422779 598794109 10 1025 754 = true := rfl

theorem oddA_21_plus_m4_empty (C : AxbMCycle 21 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 1778 := Kprime_le_21_m4 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hgap_k : let K' := C.K / Nat.gcd C.S C.K
      K' * 4392317422779 ≤ FP_SCALE * ((K' * 4392317422778) / FP_SCALE + 1) ∧
      598794109 ≤ ((4 + K' - 1) / K') * (FP_SCALE * ((K' * 4392317422778) / FP_SCALE + 1) - K' * 4392317422779) := by
    by_cases h_0 : C.K / Nat.gcd C.S C.K < 1025
    · exact checkFPPlusTree_mem 10 1 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_21_m4_0 (by omega) h_0
    ·
      exact checkFPPlusTree_mem 10 1025 754 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_21_m4_1 (by omega) (by omega)
  have ht_lt : C.t i₀ < 508 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_21 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 21 true 4 5 8 1 254 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 8 1 254 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem fpChkM_21_m4_0 : checkFPMinusTree 4 4392317422778 4392317422779 67371464 10 1 1024 = true := rfl
private theorem fpChkM_21_m4_1 : checkFPMinusTree 4 4392317422778 4392317422779 67371464 10 1025 754 = true := rfl
private theorem oddChkM_21_m4_0 : checkOddTree 21 false 4 5 9 1 512 = true := rfl
private theorem oddChkM_21_m4_1 : checkOddTree 21 false 4 5 9 1025 512 = true := rfl
private theorem oddChkM_21_m4_2 : checkOddTree 21 false 4 5 9 2049 512 = true := rfl
private theorem oddChkM_21_m4_3 : checkOddTree 21 false 4 5 9 3073 512 = true := rfl
private theorem oddChkM_21_m4_4 : checkOddTree 21 false 4 5 8 4097 206 = true := rfl

theorem oddA_21_minus_m4_empty (C : AxbMCycle 21 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 1778 := Kprime_le_21_m4 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hgap_k : let K' := C.K / Nat.gcd C.S C.K
      FP_SCALE * ((K' * 4392317422779) / FP_SCALE) ≤ K' * 4392317422778 ∧
      67371464 ≤ ((4 + K' - 1) / K') * (K' * 4392317422778 - FP_SCALE * ((K' * 4392317422779) / FP_SCALE)) := by
    by_cases h_0 : C.K / Nat.gcd C.S C.K < 1025
    · exact checkFPMinusTree_mem 10 1 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_21_m4_0 (by omega) h_0
    ·
      exact checkFPMinusTree_mem 10 1025 754 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_21_m4_1 (by omega) (by omega)
  have ht_lt : C.t i₀ < 4509 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_21 hgap_k (by unfold FP_SCALE; decide)
  by_cases ho_0 : C.t i₀ < 1025
  · exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1 512 (C.t i₀) (by decide) oddChkM_21_m4_0 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_0)
  ·
    by_cases ho_1 : C.t i₀ < 2049
    · exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1025 512 (C.t i₀) (by decide) oddChkM_21_m4_1 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_1)
    ·
      by_cases ho_2 : C.t i₀ < 3073
      · exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 2049 512 (C.t i₀) (by decide) oddChkM_21_m4_2 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_2)
      ·
        by_cases ho_3 : C.t i₀ < 4097
        · exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 3073 512 (C.t i₀) (by decide) oddChkM_21_m4_3 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_3)
        ·
          exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 8 4097 206 (C.t i₀) (by decide) oddChkM_21_m4_4 rfl (C.ht_odd i₀) (by omega) (by omega))

private theorem Kprime_le_23_m4 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 23 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 1356 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((11856 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log23_45 (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 55 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 4 11856 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3135494215929149690806752831810196118442380311 3135494215929149690806752831810196118442380318 (2 ^ 55 - 1) 1356
      [
    (11827, 51102864249552841, 11297040859830939, 119900569483483737, 26505786954666962, 399, 389),
    (2164, 40893, 9040, 26974, 5963, 73, 73),
    (1482, 864, 191, 9599, 2122, 45, 50),
    (1357, 864, 191, 6143, 1358, 45, 44)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log23_45 hD
    _ (2 ^ 55 - 1) 1356 hchain (by omega)

private theorem fpChkP_23_m4_0 : checkFPPlusTree 4 4523561956057 4523561956058 3197280314 10 1 1024 = true := rfl
private theorem fpChkP_23_m4_1 : checkFPPlusTree 4 4523561956057 4523561956058 3197280314 9 1025 332 = true := rfl

theorem oddA_23_plus_m4_empty (C : AxbMCycle 23 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 1356 := Kprime_le_23_m4 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hgap_k : let K' := C.K / Nat.gcd C.S C.K
      K' * 4523561956058 ≤ FP_SCALE * ((K' * 4523561956057) / FP_SCALE + 1) ∧
      3197280314 ≤ ((4 + K' - 1) / K') * (FP_SCALE * ((K' * 4523561956057) / FP_SCALE + 1) - K' * 4523561956058) := by
    by_cases h_0 : C.K / Nat.gcd C.S C.K < 1025
    · exact checkFPPlusTree_mem 10 1 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_23_m4_0 (by omega) h_0
    ·
      exact checkFPPlusTree_mem 9 1025 332 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_23_m4_1 (by omega) (by omega)
  have ht_lt : C.t i₀ < 86 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_23 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 23 true 4 4 6 1 43 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 6 1 43 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem fpChkM_23_m4_0 : checkFPMinusTree 4 4523561956057 4523561956058 333606887 10 1 1024 = true := rfl
private theorem fpChkM_23_m4_1 : checkFPMinusTree 4 4523561956057 4523561956058 333606887 9 1025 332 = true := rfl

theorem oddA_23_minus_m4_empty (C : AxbMCycle 23 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 1356 := Kprime_le_23_m4 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hgap_k : let K' := C.K / Nat.gcd C.S C.K
      FP_SCALE * ((K' * 4523561956058) / FP_SCALE) ≤ K' * 4523561956057 ∧
      333606887 ≤ ((4 + K' - 1) / K') * (K' * 4523561956057 - FP_SCALE * ((K' * 4523561956058) / FP_SCALE)) := by
    by_cases h_0 : C.K / Nat.gcd C.S C.K < 1025
    · exact checkFPMinusTree_mem 10 1 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_23_m4_0 (by omega) h_0
    ·
      exact checkFPMinusTree_mem 9 1025 332 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_23_m4_1 (by omega) (by omega)
  have ht_lt : C.t i₀ < 824 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_23 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 23 false 4 5 9 1 412 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1 412 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

private theorem Kprime_le_11_m5 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 11 b 5) (i₀ : Fin 5) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3015 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((20106 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log11_45 (by simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 52 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 5 20106 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2397895272798370544061943577965129299821706849 2397895272798370544061943577965129299821706857 (2 ^ 52 - 1) 3015
      [
    (19302, 14201015305814581, 4105014022912959, 6232792196884418, 1801680993867881, 365, 384),
    (4725, 57091, 16503, 16799, 4856, 94, 68),
    (3016, 6694, 1935, 10105, 2921, 59, 60)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log11_45 hD
    _ (2 ^ 52 - 1) 3015 hchain (by omega)

private theorem fpChkP_11_m5_0 : checkFPPlusTree 5 3459431618637 3459431618638 241958402 10 1 1024 = true := rfl
private theorem fpChkP_11_m5_1 : checkFPPlusTree 5 3459431618637 3459431618638 241958402 10 1025 1024 = true := rfl
private theorem fpChkP_11_m5_2 : checkFPPlusTree 5 3459431618637 3459431618638 241958402 10 2049 967 = true := rfl
private theorem oddChkP_11_m5_0 : checkOddTree 11 true 5 5 9 1 512 = true := rfl
private theorem oddChkP_11_m5_1 : checkOddTree 11 true 5 5 9 1025 512 = true := rfl
private theorem oddChkP_11_m5_2 : checkOddTree 11 true 5 5 9 2049 512 = true := rfl
private theorem oddChkP_11_m5_3 : checkOddTree 11 true 5 5 7 3073 120 = true := rfl

theorem oddA_11_plus_m5_empty (C : AxbMCycle 11 1 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 3015 := Kprime_le_11_m5 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hgap_k : let K' := C.K / Nat.gcd C.S C.K
      K' * 3459431618638 ≤ FP_SCALE * ((K' * 3459431618637) / FP_SCALE + 1) ∧
      241958402 ≤ ((5 + K' - 1) / K') * (FP_SCALE * ((K' * 3459431618637) / FP_SCALE + 1) - K' * 3459431618638) := by
    by_cases h_0 : C.K / Nat.gcd C.S C.K < 1025
    · exact checkFPPlusTree_mem 10 1 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_11_m5_0 (by omega) h_0
    ·
      by_cases h_1 : C.K / Nat.gcd C.S C.K < 2049
      · exact checkFPPlusTree_mem 10 1025 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_11_m5_1 (by omega) h_1
      ·
        exact checkFPPlusTree_mem 10 2049 967 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_11_m5_2 (by omega) (by omega)
  have ht_lt : C.t i₀ < 3313 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_11 hgap_k (by unfold FP_SCALE; decide)
  by_cases ho_0 : C.t i₀ < 1025
  · exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1 512 (C.t i₀) (by decide) oddChkP_11_m5_0 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_0)
  ·
    by_cases ho_1 : C.t i₀ < 2049
    · exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1025 512 (C.t i₀) (by decide) oddChkP_11_m5_1 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_1)
    ·
      by_cases ho_2 : C.t i₀ < 3073
      · exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 2049 512 (C.t i₀) (by decide) oddChkP_11_m5_2 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_2)
      ·
        exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 7 3073 120 (C.t i₀) (by decide) oddChkP_11_m5_3 rfl (C.ht_odd i₀) (by omega) (by omega))

private theorem fpChkM_11_m5_0 : checkFPMinusTree 5 3459431618637 3459431618638 182062595 10 1 1024 = true := rfl
private theorem fpChkM_11_m5_1 : checkFPMinusTree 5 3459431618637 3459431618638 182062595 10 1025 1024 = true := rfl
private theorem fpChkM_11_m5_2 : checkFPMinusTree 5 3459431618637 3459431618638 182062595 10 2049 967 = true := rfl
private theorem oddChkM_11_m5_0 : checkOddTree 11 false 5 5 9 1 512 = true := rfl
private theorem oddChkM_11_m5_1 : checkOddTree 11 false 5 5 9 1025 512 = true := rfl
private theorem oddChkM_11_m5_2 : checkOddTree 11 false 5 5 9 2049 512 = true := rfl
private theorem oddChkM_11_m5_3 : checkOddTree 11 false 5 5 9 3073 512 = true := rfl
private theorem oddChkM_11_m5_4 : checkOddTree 11 false 5 5 8 4097 153 = true := rfl

theorem oddA_11_minus_m5_empty (C : AxbMCycle 11 (-1) 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 3015 := Kprime_le_11_m5 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hgap_k : let K' := C.K / Nat.gcd C.S C.K
      FP_SCALE * ((K' * 3459431618638) / FP_SCALE) ≤ K' * 3459431618637 ∧
      182062595 ≤ ((5 + K' - 1) / K') * (K' * 3459431618637 - FP_SCALE * ((K' * 3459431618638) / FP_SCALE)) := by
    by_cases h_0 : C.K / Nat.gcd C.S C.K < 1025
    · exact checkFPMinusTree_mem 10 1 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_11_m5_0 (by omega) h_0
    ·
      by_cases h_1 : C.K / Nat.gcd C.S C.K < 2049
      · exact checkFPMinusTree_mem 10 1025 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_11_m5_1 (by omega) h_1
      ·
        exact checkFPMinusTree_mem 10 2049 967 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_11_m5_2 (by omega) (by omega)
  have ht_lt : C.t i₀ < 4403 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_11 hgap_k (by unfold FP_SCALE; decide)
  by_cases ho_0 : C.t i₀ < 1025
  · exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1 512 (C.t i₀) (by decide) oddChkM_11_m5_0 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_0)
  ·
    by_cases ho_1 : C.t i₀ < 2049
    · exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1025 512 (C.t i₀) (by decide) oddChkM_11_m5_1 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_1)
    ·
      by_cases ho_2 : C.t i₀ < 3073
      · exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 2049 512 (C.t i₀) (by decide) oddChkM_11_m5_2 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_2)
      ·
        by_cases ho_3 : C.t i₀ < 4097
        · exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 3073 512 (C.t i₀) (by decide) oddChkM_11_m5_3 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_3)
        ·
          exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 8 4097 153 (C.t i₀) (by decide) oddChkM_11_m5_4 rfl (C.ht_odd i₀) (by omega) (by omega))

private theorem Kprime_le_13_m5 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 13 b 5) (i₀ : Fin 5) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3078 := by
  have hD : (C.K : ℝ) * Real.log 2 < ((25657 : ℝ) / 100) * Real.log (C.u i₀ : ℝ) :=
    axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log13_45 (by simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
  have hlt : C.K / Nat.gcd C.S C.K < 2 ^ 52 :=
    routeC_Kprime_lt_two_pow (by decide) (by decide) hb (by decide) C i₀ hmin hD
      (by decide) (by decide)
  have hchain : checkFareyChain 5 25657 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2564949357461536736053487441565318604805267941 2564949357461536736053487441565318604805267948 (2 ^ 52 - 1) 3078
      [
    (23604, 11180674623207347, 3021444875427922, 6337846637785233, 1712727978438475, 365, 367),
    (4858, 79948, 21605, 20197, 5458, 73, 75),
    (3657, 17677, 4777, 840, 227, 57, 45),
    (3208, 13477, 3642, 840, 227, 50, 46),
    (3083, 11797, 3188, 840, 227, 48, 46),
    (3079, 10957, 2961, 840, 227, 48, 46)
  ] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log13_45 hD
    _ (2 ^ 52 - 1) 3078 hchain (by omega)

private theorem fpChkP_13_m5_0 : checkFPPlusTree 5 3700439718141 3700439718142 183981766 10 1 1024 = true := rfl
private theorem fpChkP_13_m5_1 : checkFPPlusTree 5 3700439718141 3700439718142 183981766 10 1025 1024 = true := rfl
private theorem fpChkP_13_m5_2 : checkFPPlusTree 5 3700439718141 3700439718142 183981766 10 2049 1024 = true := rfl
private theorem fpChkP_13_m5_3 : checkFPPlusTree 5 3700439718141 3700439718142 183981766 3 3073 6 = true := rfl
private theorem oddChkP_13_m5_0 : checkOddTree 13 true 5 5 9 1 512 = true := rfl
private theorem oddChkP_13_m5_1 : checkOddTree 13 true 5 5 9 1025 512 = true := rfl
private theorem oddChkP_13_m5_2 : checkOddTree 13 true 5 5 9 2049 512 = true := rfl
private theorem oddChkP_13_m5_3 : checkOddTree 13 true 5 5 8 3073 246 = true := rfl

theorem oddA_13_plus_m5_empty (C : AxbMCycle 13 1 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 3078 := Kprime_le_13_m5 (Or.inl rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hgap_k : let K' := C.K / Nat.gcd C.S C.K
      K' * 3700439718142 ≤ FP_SCALE * ((K' * 3700439718141) / FP_SCALE + 1) ∧
      183981766 ≤ ((5 + K' - 1) / K') * (FP_SCALE * ((K' * 3700439718141) / FP_SCALE + 1) - K' * 3700439718142) := by
    by_cases h_0 : C.K / Nat.gcd C.S C.K < 1025
    · exact checkFPPlusTree_mem 10 1 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_13_m5_0 (by omega) h_0
    ·
      by_cases h_1 : C.K / Nat.gcd C.S C.K < 2049
      · exact checkFPPlusTree_mem 10 1025 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_13_m5_1 (by omega) h_1
      ·
        by_cases h_2 : C.K / Nat.gcd C.S C.K < 3073
        · exact checkFPPlusTree_mem 10 2049 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_13_m5_2 (by omega) h_2
        ·
          exact checkFPPlusTree_mem 3 3073 6 (C.K / Nat.gcd C.S C.K) (by decide) fpChkP_13_m5_3 (by omega) (by omega)
  have ht_lt : C.t i₀ < 3565 := t_min_lt_of_fpGapGcd_plus (by decide) (by decide) C i₀ hmin fp_ratio_13 hgap_k (by unfold FP_SCALE; decide)
  by_cases ho_0 : C.t i₀ < 1025
  · exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1 512 (C.t i₀) (by decide) oddChkP_13_m5_0 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_0)
  ·
    by_cases ho_1 : C.t i₀ < 2049
    · exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 1025 512 (C.t i₀) (by decide) oddChkP_13_m5_1 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_1)
    ·
      by_cases ho_2 : C.t i₀ < 3073
      · exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 9 2049 512 (C.t i₀) (by decide) oddChkP_13_m5_2 rfl (C.ht_odd i₀) (by have := C.ht_pos i₀; omega) ho_2)
      ·
        exact syrCheckDrop_sound (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 8 3073 246 (C.t i₀) (by decide) oddChkP_13_m5_3 rfl (C.ht_odd i₀) (by omega) (by omega))

private theorem fpChkM_13_m5_0 : checkFPMinusTree 5 3700439718141 3700439718142 2005415501 10 1 1024 = true := rfl
private theorem fpChkM_13_m5_1 : checkFPMinusTree 5 3700439718141 3700439718142 2005415501 10 1025 1024 = true := rfl
private theorem fpChkM_13_m5_2 : checkFPMinusTree 5 3700439718141 3700439718142 2005415501 10 2049 1024 = true := rfl
private theorem fpChkM_13_m5_3 : checkFPMinusTree 5 3700439718141 3700439718142 2005415501 3 3073 6 = true := rfl

theorem oddA_13_minus_m5_empty (C : AxbMCycle 13 (-1) 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hKp_le : C.K / Nat.gcd C.S C.K ≤ 3078 := Kprime_le_13_m5 (Or.inr rfl) C i₀ hmin
  have hKp_pos : 1 ≤ C.K / Nat.gcd C.S C.K := Kprime_pos_of_cycle C
  have hgap_k : let K' := C.K / Nat.gcd C.S C.K
      FP_SCALE * ((K' * 3700439718142) / FP_SCALE) ≤ K' * 3700439718141 ∧
      2005415501 ≤ ((5 + K' - 1) / K') * (K' * 3700439718141 - FP_SCALE * ((K' * 3700439718142) / FP_SCALE)) := by
    by_cases h_0 : C.K / Nat.gcd C.S C.K < 1025
    · exact checkFPMinusTree_mem 10 1 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_13_m5_0 (by omega) h_0
    ·
      by_cases h_1 : C.K / Nat.gcd C.S C.K < 2049
      · exact checkFPMinusTree_mem 10 1025 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_13_m5_1 (by omega) h_1
      ·
        by_cases h_2 : C.K / Nat.gcd C.S C.K < 3073
        · exact checkFPMinusTree_mem 10 2049 1024 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_13_m5_2 (by omega) h_2
        ·
          exact checkFPMinusTree_mem 3 3073 6 (C.K / Nat.gcd C.S C.K) (by decide) fpChkM_13_m5_3 (by omega) (by omega)
  have ht_lt : C.t i₀ < 328 := t_min_lt_of_fpGapGcd_minus (by decide) (by decide) C i₀ hmin fp_ratio_13 hgap_k (by unfold FP_SCALE; decide)
  have hsyr : checkOddTree 13 false 5 5 8 1 164 = true := rfl
  exact syrCheckDrop_sound (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) C i₀ hmin (checkOddTree_mem 8 1 164 (C.t i₀) (by decide) hsyr rfl (C.ht_odd i₀) (C.ht_pos i₀) (by omega))

/-- Primitive-cycle nonexistence corollaries for `15x + 1` (`m = 2, 3, 4`) and `17x - 1` (`m = 2, 3, 4`). -/
theorem fifteen_plus_and_seventeen_minus_no_primitive_2_to_4 :
    (∀ C : AxbMCycle 15 1 2, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 15 1 3, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 15 1 4, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 17 (-1) 2, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 17 (-1) 3, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 17 (-1) 4, ¬ C.IsPrimitive) :=
  ⟨fun C => not_isPrimitive_of_all_one (by decide) C (oddA_15_plus_m2_only_one C),
   fun C => not_isPrimitive_of_all_one (by decide) C (oddA_15_plus_m3_only_one C),
   fun C => not_isPrimitive_of_all_one (by decide) C (oddA_15_plus_m4_only_one C),
   fun C => not_isPrimitive_of_all_one (by decide) C (oddA_17_minus_m2_only_one C),
   fun C => not_isPrimitive_of_all_one (by decide) C (oddA_17_minus_m3_only_one C),
   fun C => not_isPrimitive_of_all_one (by decide) C (oddA_17_minus_m4_only_one C)⟩

/-- Complete unconditional ZERO-PNT classification of ALL `60` `(a, ±1, m)` cases (`a ∈ {11..29}`, `m ∈ {1, 2, 3}`). -/
theorem oddA_11_to_29_m1_to_3_complete_classification :
    (AxbMCycle 11 1 1 → False) ∧
    (AxbMCycle 11 (-1) 1 → False) ∧
    (AxbMCycle 11 1 2 → False) ∧
    (AxbMCycle 11 (-1) 2 → False) ∧
    (AxbMCycle 11 1 3 → False) ∧
    (AxbMCycle 11 (-1) 3 → False) ∧
    (AxbMCycle 13 1 1 → False) ∧
    (AxbMCycle 13 (-1) 1 → False) ∧
    (AxbMCycle 13 1 2 → False) ∧
    (AxbMCycle 13 (-1) 2 → False) ∧
    (AxbMCycle 13 1 3 → False) ∧
    (AxbMCycle 13 (-1) 3 → False) ∧
    (∀ C : AxbMCycle 15 1 1, ∀ i : Fin 1, C.t i = 1) ∧
    (AxbMCycle 15 (-1) 1 → False) ∧
    (∀ C : AxbMCycle 15 1 2, ∀ i : Fin 2, C.t i = 1) ∧
    (AxbMCycle 15 (-1) 2 → False) ∧
    (∀ C : AxbMCycle 15 1 3, ∀ i : Fin 3, C.t i = 1) ∧
    (AxbMCycle 15 (-1) 3 → False) ∧
    (AxbMCycle 17 1 1 → False) ∧
    (∀ C : AxbMCycle 17 (-1) 1, ∀ i : Fin 1, C.t i = 1) ∧
    (AxbMCycle 17 1 2 → False) ∧
    (∀ C : AxbMCycle 17 (-1) 2, ∀ i : Fin 2, C.t i = 1) ∧
    (AxbMCycle 17 1 3 → False) ∧
    (∀ C : AxbMCycle 17 (-1) 3, ∀ i : Fin 3, C.t i = 1) ∧
    (AxbMCycle 19 1 1 → False) ∧
    (AxbMCycle 19 (-1) 1 → False) ∧
    (AxbMCycle 19 1 2 → False) ∧
    (AxbMCycle 19 (-1) 2 → False) ∧
    (AxbMCycle 19 1 3 → False) ∧
    (AxbMCycle 19 (-1) 3 → False) ∧
    (AxbMCycle 21 1 1 → False) ∧
    (AxbMCycle 21 (-1) 1 → False) ∧
    (AxbMCycle 21 1 2 → False) ∧
    (AxbMCycle 21 (-1) 2 → False) ∧
    (AxbMCycle 21 1 3 → False) ∧
    (AxbMCycle 21 (-1) 3 → False) ∧
    (AxbMCycle 23 1 1 → False) ∧
    (AxbMCycle 23 (-1) 1 → False) ∧
    (AxbMCycle 23 1 2 → False) ∧
    (AxbMCycle 23 (-1) 2 → False) ∧
    (AxbMCycle 23 1 3 → False) ∧
    (AxbMCycle 23 (-1) 3 → False) ∧
    (AxbMCycle 25 1 1 → False) ∧
    (AxbMCycle 25 (-1) 1 → False) ∧
    (AxbMCycle 25 1 2 → False) ∧
    (AxbMCycle 25 (-1) 2 → False) ∧
    (AxbMCycle 25 1 3 → False) ∧
    (AxbMCycle 25 (-1) 3 → False) ∧
    (AxbMCycle 27 1 1 → False) ∧
    (AxbMCycle 27 (-1) 1 → False) ∧
    (AxbMCycle 27 1 2 → False) ∧
    (AxbMCycle 27 (-1) 2 → False) ∧
    (AxbMCycle 27 1 3 → False) ∧
    (AxbMCycle 27 (-1) 3 → False) ∧
    (AxbMCycle 29 1 1 → False) ∧
    (AxbMCycle 29 (-1) 1 → False) ∧
    (AxbMCycle 29 1 2 → False) ∧
    (AxbMCycle 29 (-1) 2 → False) ∧
    (AxbMCycle 29 1 3 → False) ∧
    (AxbMCycle 29 (-1) 3 → False) :=
  ⟨oddA_11_plus_m1_empty, oddA_11_minus_m1_empty, oddA_11_plus_m2_empty, oddA_11_minus_m2_empty, oddA_11_plus_m3_empty, oddA_11_minus_m3_empty, oddA_13_plus_m1_empty, oddA_13_minus_m1_empty, oddA_13_plus_m2_empty, oddA_13_minus_m2_empty, oddA_13_plus_m3_empty, oddA_13_minus_m3_empty, oddA_15_plus_m1_only_one, oddA_15_minus_m1_empty, oddA_15_plus_m2_only_one, oddA_15_minus_m2_empty, oddA_15_plus_m3_only_one, oddA_15_minus_m3_empty, oddA_17_plus_m1_empty, oddA_17_minus_m1_only_one, oddA_17_plus_m2_empty, oddA_17_minus_m2_only_one, oddA_17_plus_m3_empty, oddA_17_minus_m3_only_one, oddA_19_plus_m1_empty, oddA_19_minus_m1_empty, oddA_19_plus_m2_empty, oddA_19_minus_m2_empty, oddA_19_plus_m3_empty, oddA_19_minus_m3_empty, oddA_21_plus_m1_empty, oddA_21_minus_m1_empty, oddA_21_plus_m2_empty, oddA_21_minus_m2_empty, oddA_21_plus_m3_empty, oddA_21_minus_m3_empty, oddA_23_plus_m1_empty, oddA_23_minus_m1_empty, oddA_23_plus_m2_empty, oddA_23_minus_m2_empty, oddA_23_plus_m3_empty, oddA_23_minus_m3_empty, oddA_25_plus_m1_empty, oddA_25_minus_m1_empty, oddA_25_plus_m2_empty, oddA_25_minus_m2_empty, oddA_25_plus_m3_empty, oddA_25_minus_m3_empty, oddA_27_plus_m1_empty, oddA_27_minus_m1_empty, oddA_27_plus_m2_empty, oddA_27_minus_m2_empty, oddA_27_plus_m3_empty, oddA_27_minus_m3_empty, oddA_29_plus_m1_empty, oddA_29_minus_m1_empty, oddA_29_plus_m2_empty, oddA_29_minus_m2_empty, oddA_29_plus_m3_empty, oddA_29_minus_m3_empty⟩

/-- Complete unconditional ZERO-PNT classification of ALL `14` `(a, ±1, 4)` cases (`a ∈ {11..23}`, `m = 4`). -/
theorem oddA_11_to_23_m4_complete_classification :
    (AxbMCycle 11 1 4 → False) ∧
    (AxbMCycle 11 (-1) 4 → False) ∧
    (AxbMCycle 13 1 4 → False) ∧
    (AxbMCycle 13 (-1) 4 → False) ∧
    (∀ C : AxbMCycle 15 1 4, ∀ i : Fin 4, C.t i = 1) ∧
    (AxbMCycle 15 (-1) 4 → False) ∧
    (AxbMCycle 17 1 4 → False) ∧
    (∀ C : AxbMCycle 17 (-1) 4, ∀ i : Fin 4, C.t i = 1) ∧
    (AxbMCycle 19 1 4 → False) ∧
    (AxbMCycle 19 (-1) 4 → False) ∧
    (AxbMCycle 21 1 4 → False) ∧
    (AxbMCycle 21 (-1) 4 → False) ∧
    (AxbMCycle 23 1 4 → False) ∧
    (AxbMCycle 23 (-1) 4 → False) :=
  ⟨oddA_11_plus_m4_empty, oddA_11_minus_m4_empty, oddA_13_plus_m4_empty, oddA_13_minus_m4_empty, oddA_15_plus_m4_only_one, oddA_15_minus_m4_empty, oddA_17_plus_m4_empty, oddA_17_minus_m4_only_one, oddA_19_plus_m4_empty, oddA_19_minus_m4_empty, oddA_21_plus_m4_empty, oddA_21_minus_m4_empty, oddA_23_plus_m4_empty, oddA_23_minus_m4_empty⟩

/-- Complete unconditional ZERO-PNT classification of ALL `4` `(a, ±1, 5)` cases (`a ∈ {11, 13}`, `m = 5`). -/
theorem oddA_11_and_13_m5_complete_classification :
    (AxbMCycle 11 1 5 → False) ∧
    (AxbMCycle 11 (-1) 5 → False) ∧
    (AxbMCycle 13 1 5 → False) ∧
    (AxbMCycle 13 (-1) 5 → False) :=
  ⟨oddA_11_plus_m5_empty, oddA_11_minus_m5_empty, oddA_13_plus_m5_empty, oddA_13_minus_m5_empty⟩

end OddACycleClassifications

/-! ============================================================================
# Part 4: Master Capstone
============================================================================ -/

/-- **Master Capstone — Uniform Parameterized Route-C Linear Form (`∀` odd `a ≥ 3`) &
Complete Unconditional ZERO-PNT Classification of `78` Odd-`a` `m`-Cycle Cases (`a ∈ {11..29}`)**:
Bundles:
1. Exact `{1}`-cycle dichotomy for `a x + 1` (`a = 2^s - 1`) and `a x - 1` (`a = 2^s + 1`),
   plus explicit `1`-cycle witnesses `fifteenXPlusOneCycle1` and `seventeenXMinusOneCycle1`.
2. Uniform pure-`ℕ` parameterized Route-C two-sided linear form theorem for ALL odd `a ≥ 3`.
3. Complete unconditional `m = 1, 2, 3` classifications across ALL `10` odd `a ∈ {11..29}` (`60` sign-cases).
4. Complete unconditional `m = 4` (`a ∈ {11..23}`, `14` sign-cases) & `m = 5` (`a ∈ {11, 13}`, `4` sign-cases)
   classifications, plus primitive `2, 3, 4`-cycle nonexistence for `15x + 1` and `17x - 1`. -/
theorem parameterized_odd_a_cycle_elimination_zero_pnt_master :
    (∀ a : ℕ, 3 ≤ a → a % 2 = 1 →
      ((∃ C : AxbMCycle a 1 1, C.t 0 = 1 ∧ C.K = 1) ↔ ∃ s : ℕ, 2 ≤ s ∧ a = 2 ^ s - 1) ∧
      ((∃ C : AxbMCycle a (-1) 1, C.t 0 = 1 ∧ C.K = 1) ↔ ∃ s : ℕ, 2 ≤ s ∧ a = 2 ^ s + 1)) ∧
    (fifteenXPlusOneCycle1.t 0 = 1 ∧ fifteenXPlusOneCycle1.K = 1 ∧ fifteenXPlusOneCycle1.S = 4) ∧
    (seventeenXMinusOneCycle1.t 0 = 1 ∧ seventeenXMinusOneCycle1.K = 1 ∧ seventeenXMinusOneCycle1.S = 4) ∧
    (∀ a k S : ℕ, 3 ≤ a → a % 2 = 1 →
      2 ^ (40 + 3 * (Nat.log2 a + 1) - 1) ≤ k → 1 ≤ S → Nat.Coprime S k →
      Real.exp (-(15000 : ℝ) * ((Nat.log2 a + 1 : ℕ) : ℝ) ^ 2 *
          ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
        |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (a : ℝ)|) ∧
    ((∀ C : AxbMCycle 15 1 2, ¬ C.IsPrimitive) ∧
     (∀ C : AxbMCycle 15 1 3, ¬ C.IsPrimitive) ∧
     (∀ C : AxbMCycle 15 1 4, ¬ C.IsPrimitive) ∧
     (∀ C : AxbMCycle 17 (-1) 2, ¬ C.IsPrimitive) ∧
     (∀ C : AxbMCycle 17 (-1) 3, ¬ C.IsPrimitive) ∧
     (∀ C : AxbMCycle 17 (-1) 4, ¬ C.IsPrimitive)) ∧
    (AxbMCycle 11 1 1 → False) ∧ (AxbMCycle 11 (-1) 1 → False) ∧
    (AxbMCycle 11 1 2 → False) ∧ (AxbMCycle 11 (-1) 2 → False) ∧
    (AxbMCycle 11 1 3 → False) ∧ (AxbMCycle 11 (-1) 3 → False) ∧
    (AxbMCycle 13 1 1 → False) ∧ (AxbMCycle 13 (-1) 1 → False) ∧
    (AxbMCycle 13 1 2 → False) ∧ (AxbMCycle 13 (-1) 2 → False) ∧
    (AxbMCycle 13 1 3 → False) ∧ (AxbMCycle 13 (-1) 3 → False) ∧
    (∀ C : AxbMCycle 15 1 1, ∀ i : Fin 1, C.t i = 1) ∧ (AxbMCycle 15 (-1) 1 → False) ∧
    (∀ C : AxbMCycle 15 1 2, ∀ i : Fin 2, C.t i = 1) ∧ (AxbMCycle 15 (-1) 2 → False) ∧
    (∀ C : AxbMCycle 15 1 3, ∀ i : Fin 3, C.t i = 1) ∧ (AxbMCycle 15 (-1) 3 → False) ∧
    (AxbMCycle 17 1 1 → False) ∧ (∀ C : AxbMCycle 17 (-1) 1, ∀ i : Fin 1, C.t i = 1) ∧
    (AxbMCycle 17 1 2 → False) ∧ (∀ C : AxbMCycle 17 (-1) 2, ∀ i : Fin 2, C.t i = 1) ∧
    (AxbMCycle 17 1 3 → False) ∧ (∀ C : AxbMCycle 17 (-1) 3, ∀ i : Fin 3, C.t i = 1) ∧
    (AxbMCycle 19 1 1 → False) ∧ (AxbMCycle 19 (-1) 1 → False) ∧
    (AxbMCycle 19 1 2 → False) ∧ (AxbMCycle 19 (-1) 2 → False) ∧
    (AxbMCycle 19 1 3 → False) ∧ (AxbMCycle 19 (-1) 3 → False) ∧
    (AxbMCycle 21 1 1 → False) ∧ (AxbMCycle 21 (-1) 1 → False) ∧
    (AxbMCycle 21 1 2 → False) ∧ (AxbMCycle 21 (-1) 2 → False) ∧
    (AxbMCycle 21 1 3 → False) ∧ (AxbMCycle 21 (-1) 3 → False) ∧
    (AxbMCycle 23 1 1 → False) ∧ (AxbMCycle 23 (-1) 1 → False) ∧
    (AxbMCycle 23 1 2 → False) ∧ (AxbMCycle 23 (-1) 2 → False) ∧
    (AxbMCycle 23 1 3 → False) ∧ (AxbMCycle 23 (-1) 3 → False) ∧
    (AxbMCycle 25 1 1 → False) ∧ (AxbMCycle 25 (-1) 1 → False) ∧
    (AxbMCycle 25 1 2 → False) ∧ (AxbMCycle 25 (-1) 2 → False) ∧
    (AxbMCycle 25 1 3 → False) ∧ (AxbMCycle 25 (-1) 3 → False) ∧
    (AxbMCycle 27 1 1 → False) ∧ (AxbMCycle 27 (-1) 1 → False) ∧
    (AxbMCycle 27 1 2 → False) ∧ (AxbMCycle 27 (-1) 2 → False) ∧
    (AxbMCycle 27 1 3 → False) ∧ (AxbMCycle 27 (-1) 3 → False) ∧
    (AxbMCycle 29 1 1 → False) ∧ (AxbMCycle 29 (-1) 1 → False) ∧
    (AxbMCycle 29 1 2 → False) ∧ (AxbMCycle 29 (-1) 2 → False) ∧
    (AxbMCycle 29 1 3 → False) ∧ (AxbMCycle 29 (-1) 3 → False) ∧
    (AxbMCycle 11 1 4 → False) ∧ (AxbMCycle 11 (-1) 4 → False) ∧
    (AxbMCycle 13 1 4 → False) ∧ (AxbMCycle 13 (-1) 4 → False) ∧
    (∀ C : AxbMCycle 15 1 4, ∀ i : Fin 4, C.t i = 1) ∧ (AxbMCycle 15 (-1) 4 → False) ∧
    (AxbMCycle 17 1 4 → False) ∧ (∀ C : AxbMCycle 17 (-1) 4, ∀ i : Fin 4, C.t i = 1) ∧
    (AxbMCycle 19 1 4 → False) ∧ (AxbMCycle 19 (-1) 4 → False) ∧
    (AxbMCycle 21 1 4 → False) ∧ (AxbMCycle 21 (-1) 4 → False) ∧
    (AxbMCycle 23 1 4 → False) ∧ (AxbMCycle 23 (-1) 4 → False) ∧
    (AxbMCycle 11 1 5 → False) ∧ (AxbMCycle 11 (-1) 5 → False) ∧
    (AxbMCycle 13 1 5 → False) ∧ (AxbMCycle 13 (-1) 5 → False) := by
  refine ⟨fun a ha ho => ⟨one_cycle_K1_at_one_plus_iff ha ho, one_cycle_K1_at_one_minus_iff ha ho⟩,
    ⟨rfl, by decide, by decide⟩, ⟨rfl, by decide, by decide⟩,
    fun a k S ha ho hk hS hcop => parameterized_routeC_linear_form ha ho hk hS hcop,
    fifteen_plus_and_seventeen_minus_no_primitive_2_to_4, ?_⟩
  rcases oddA_11_to_29_m1_to_3_complete_classification with
    ⟨h11p1, h11m1, h11p2, h11m2, h11p3, h11m3,
     h13p1, h13m1, h13p2, h13m2, h13p3, h13m3,
     h15p1, h15m1, h15p2, h15m2, h15p3, h15m3,
     h17p1, h17m1, h17p2, h17m2, h17p3, h17m3,
     h19p1, h19m1, h19p2, h19m2, h19p3, h19m3,
     h21p1, h21m1, h21p2, h21m2, h21p3, h21m3,
     h23p1, h23m1, h23p2, h23m2, h23p3, h23m3,
     h25p1, h25m1, h25p2, h25m2, h25p3, h25m3,
     h27p1, h27m1, h27p2, h27m2, h27p3, h27m3,
     h29p1, h29m1, h29p2, h29m2, h29p3, h29m3⟩
  rcases oddA_11_to_23_m4_complete_classification with
    ⟨h11p4, h11m4, h13p4, h13m4, h15p4, h15m4, h17p4, h17m4, h19p4, h19m4, h21p4, h21m4, h23p4, h23m4⟩
  rcases oddA_11_and_13_m5_complete_classification with
    ⟨h11p5, h11m5, h13p5, h13m5⟩
  exact ⟨h11p1, h11m1, h11p2, h11m2, h11p3, h11m3,
    h13p1, h13m1, h13p2, h13m2, h13p3, h13m3,
    h15p1, h15m1, h15p2, h15m2, h15p3, h15m3,
    h17p1, h17m1, h17p2, h17m2, h17p3, h17m3,
    h19p1, h19m1, h19p2, h19m2, h19p3, h19m3,
    h21p1, h21m1, h21p2, h21m2, h21p3, h21m3,
    h23p1, h23m1, h23p2, h23m2, h23p3, h23m3,
    h25p1, h25m1, h25p2, h25m2, h25p3, h25m3,
    h27p1, h27m1, h27p2, h27m2, h27p3, h27m3,
    h29p1, h29m1, h29p2, h29m2, h29p3, h29m3,
    h11p4, h11m4, h13p4, h13m4, h15p4, h15m4, h17p4, h17m4, h19p4, h19m4, h21p4, h21m4, h23p4, h23m4,
    h11p5, h11m5, h13p5, h13m5⟩

end ParameterizedOddACycleEliminationZeroPNT

end
