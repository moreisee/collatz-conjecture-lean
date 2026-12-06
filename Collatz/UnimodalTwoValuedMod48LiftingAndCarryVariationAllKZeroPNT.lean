module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.BinaryCarryTransducer
public import Collatz.CollatzCarryMarkovAndPopcount
public import Collatz.SUnitAndZsigmondyCycleTheory
public import Collatz.SignedDigitGapDecouplingAndCarryBase3AllKObstructionsZeroPNT
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# General Two-Valued Unimodal `(a^r, b^s)` / `(1^r, k^s)` All-`K` Diophantine Rigidity,
# Universal `2`-Adic `ord_{m_0}(2)` & Mod-`48`/Mod-`96` Lifting for Constant-Prefix `m`-Circuits,
# and Exact `count101` Popcount-Drop & Cycle Total-Variation Conservation

This standalone Phase 25 Pillar 2 pure-theory module establishes three orthogonal, **100%
unconditional, non-sieve, all-period (`∀ K ≥ 1`, `∀ m ≥ 1`)** obstruction and rigidity theorems
for `3x + 1` cycles, using **ZERO valley sieves**, **ZERO Baker / Rhin linear-forms bounds**,
**ZERO PNT**, **ZERO option overrides**, and strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`), with explicit `3x - 1` and `ℤ_{(2)}` rational-cycle
falsification witnesses throughout:

1. **§1. General Two-Valued Unimodal `(a^r, b^s)` & `(1^r, k^s)` All-`K` Diophantine Rigidity**:
   - Complete 1-line elimination of EVERY `(a^r, b^s)` cycle with `2 ≤ a < b` (`∀ r, s ≥ 1`).
   - Exact `(1^r, k^s)` reduction (`∀ r, s ≥ 1, k ≥ 2`) yielding the master Diophantine equation
     `w * (2^(r + k*s) - 3^(r + s)) = (2^(k - 1) - 1) * (3^r - 2^r)` together with:
     * the integer-cycle divisibility lock `(2^k - 3) ∣ (2 * w * 3^s + 1)`,
     * the exact `2`-adic lock `twoVal (w * 3^s + (2^(k - 1) - 1)) = r`,
     * the exact `3`-adic lock `3^r ∣ (w * 2^(k*s) + (2^(k - 1) - 1))`,
     * the `2/3`-density mod-`3` kills (`w % 3 = 2` for even `k`, `3 ∣ w` for odd `k`),
     * and the `83.3%` odd-`w` mod-`24` lock `w % 24 = 5 ∨ w % 24 = 23` for `(1^r, 2^s)` (`r ≥ 3`).
   - **Infinite All-`r` Prime-Factor Theorem**: whenever every prime factor `p ∣ (3^r - 2^r)` satisfies
     `p % 3 = 1` (in particular for EVERY odd `r ≥ 3` with `Nat.Prime (3^r - 2^r)`!), ZERO `(1^r, 2^s)`
     cycles exist for ALL `s ≥ 1`.
   - **Universal `D ≥ 25` S-Unit Gap Floors** for `(1^r, 2^s)`, `(1^r, 3^s)`, and `(1^r, 4^s)` (`∀ r, s ≥ 1`)
     via `SUnitAndZsigmondyCycleTheory.two_pow_sub_three_pow_lt_25_iff`.
   - **Complete Zero-Baker All-`s` Elimination** of:
     * ALL `(1^r, 2^s)` cycles for ALL `r ∈ {1..15}` and ALL `s ≥ 1`,
     * ALL `(1^r, 3^s)` cycles for ALL `r ∈ {1..10}` and ALL `s ≥ 1`,
     * ALL `(1^r, 4^s)` cycles for ALL `r ∈ {1..10}` and ALL `s ≥ 1`.
   - **Double Falsification Witnesses**: explicitly contrasts with `3x - 1`'s `{5, 7}` at
     `(r = 1, s = 1, k = 2, w = 1)` AND the `ℤ_{(2)}` rational cycles `23/5, 5/7, 19/5, 5/23, 211/13`
     (showing precisely where the integrality lock `(2^k - 3) ∣ (2 * w * 3^s + 1)` separates `ℤ` from `ℤ_{(2)}`!).

2. **§2. Universal `2`-Adic `orderOf (2 : ZMod m₀)` & Mod-`48` / Mod-`96` Lifting Tower for Constant-Prefix `m`-Circuits**:
   - Exact Syracuse bridge `constPrefixMCircuit_syracuseIter` linking `ConstPrefixMCircuit m₀ m` to
     `Collatz.Basic.syracuseIter`.
   - Automatic `Odd m₀`, `m₀ ∣ (2 ^ b_i - 1)`, `orderOf (2 : ZMod m₀) ∣ b_i`, and `b_i ≥ 5` for `m₀ ≥ 17`.
   - Exact `2`-adic order characterization `two_pow_dvd_three_pow_sub_one_iff` (`2^e ∣ (3^d - 1) ↔ 2^(e-2) ∣ d`
     for all `e ≥ 3`) via `SUnitAndZsigmondyCycleTheory.lte_two_three_pow_sub_one`.
   - **Universal Ascent-Congruence Lock**: for EVERY constant-prefix `m`-circuit (`m₀ ≥ 5`, `L := orderOf (2 : ZMod m₀)`),
     `C.a i % 2^(L - 2) = C.a j % 2^(L - 2)` and `2^(L - 2) ∣ ((C.a i : ℤ) - C.a j)` for ALL `i, j : Fin m`.
   - **Exact Mod-`16`/Mod-`48` & Mod-`32`/Mod-`96` Residue Pinning**: unique pinning of `a_i % 4` (`m₀ ≥ 9`)
     and `a_i % 8` (`m₀ ≥ 17`), plus concrete high-order tower locks for `m₀ ∈ {17, 19, 41, 43, 67}`
     (forcing `a_i ≥ 62,851` for `m₀ = 19`, `a_i ≥ 91,414` for `m₀ = 41`, and
     `a_i ≥ 2,036,629,269,809,555,855` for `m₀ = 67`!).

3. **§3. Universal `count101` Popcount-Drop, Exact Non-Negative Slack Conservation, & Cycle Total-Variation Law**:
   - For EVERY `n : ℕ`: `addCarriesFull 1 n ≤ popcount n + 1 + count101 n`,
     `popcount n ≤ popcount (syracuseStep n) + count101 n`, and the exact non-negative increment
     decomposition `popcount (syracuseStep n) + count101 n = popcount n + carrySlack n`.
   - **Exact Infinite Sharpness Family**: `collapseNum k = (4^k - 1)/3` attains exact equality
     `popcount (collapseNum k) = popcount (syracuseStep (collapseNum k)) + count101 (collapseNum k)`
     for EVERY `k ≥ 1` with popcount drop `k - 1 → ∞`.
   - **Explicit `3x - 1` Falsification Witnesses**: violated on BOTH nontrivial `3x - 1` cycles
     (`7 → 5` in `{5, 7}`, and `55 → 41`, `91 → 17` in `{17..91}`).
   - **Universal All-`K` Cycle Conservation & Total-Variation Law**: for EVERY `3x + 1` `K`-cycle,
     `∑_{j < K} carrySlack n_j = ∑_{j < K} count101 n_j` and
     `∑_{j < K} |(popcount n_{j+1} : ℤ) - popcount n_j| ≤ 2 * ∑_{j < K} count101 n_j`
     (with `1 ≤ ∑_{j < K} count101 n_j` for every nontrivial cycle!).

4. **§4. Master Capstone**: `unimodal_mod48_lifting_and_carry_variation_master`.
-/

@[expose] public section

open scoped BigOperators
open SignedDigitGapDecouplingAndCarryBase3AllKObstructionsZeroPNT

namespace UnimodalTwoValuedMod48LiftingAndCarryVariationAllKZeroPNT

/-!
## §0. Structural Binary Modular Exponentiation Helper (`powModFuel`)
-/

section ModularExpHelper

/-- Fuel-bounded binary modular exponentiation `a^e % m` (100% structural recursion on `fuel`). -/
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

theorem powModFuel_eq {fuel a e m : ℕ} (he : e < 2 ^ fuel) :
    powModFuel fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    split_ifs with he0 heven
    · subst he0
      simp
    · have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [ih hhalf]
      have heq : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [heq, pow_add]
      rw [Nat.mul_mod]
    · have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [ih hhalf]
      have heq : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [heq, pow_succ, pow_add]
      rw [Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)) a,
          Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2))]

/-- Repeated squaring modulo `m`: `sqIter k a m = a ^ (2 ^ k) % m`. -/
def sqIter : ℕ → ℕ → ℕ → ℕ
  | 0, a, m => a % m
  | k + 1, a, m =>
    let y := sqIter k a m
    (y * y) % m

theorem sqIter_eq (k a m : ℕ) : sqIter k a m = a ^ (2 ^ k) % m := by
  induction k with
  | zero => simp [sqIter]
  | succ k ih =>
    unfold sqIter
    rw [ih, pow_succ, mul_two, pow_add, ← Nat.mul_mod]

end ModularExpHelper

/-!
## §1. General Two-Valued Unimodal `(a^r, b^s)` & `(1^r, k^s)` All-`K` Diophantine Rigidity
-/

section UnimodalTwoValuedCycles

/-- A two-valued unimodal `(a^r, b^s)` `3x + 1` Syracuse cycle starting at odd `n₀`:
`r ≥ 1` consecutive odd steps with `2`-adic valuation `a`, followed by `s ≥ 1` consecutive odd
steps with `2`-adic valuation `b` (`1 ≤ a < b`), closing back to `n₀` after `r + s` odd steps. -/
structure UnimodalSyracuseCycle (a b r s : ℕ) where
  n₀ : ℕ
  hn₀_odd : Odd n₀
  hr : 1 ≤ r
  hs : 1 ≤ s
  ha : 1 ≤ a
  hab : a < b
  hval_a : ∀ j < r, twoVal (3 * syracuseIter j n₀ + 1) = a
  hval_b : ∀ j < s, twoVal (3 * syracuseIter (r + j) n₀ + 1) = b
  hcyc : syracuseIter (r + s) n₀ = n₀

/-- Single-step Syracuse identity from `twoVal (3 * n + 1) = v`:
`2 ^ v * syracuseStep n = 3 * n + 1`. -/
private theorem syracuseStep_eq_of_twoVal {n v : ℕ} (hv : twoVal (3 * n + 1) = v) :
    2 ^ v * syracuseStep n = 3 * n + 1 := by
  have h := twoVal_mul_stripTwos (3 * n + 1)
  rw [hv] at h
  exact h

/-- `syracuseIter j n₀` is always odd (hence `≥ 1`) for odd `n₀`. -/
private theorem syracuseIter_odd_of_odd {n₀ : ℕ} (hodd : Odd n₀) (j : ℕ) :
    Odd (syracuseIter j n₀) := by
  induction j with
  | zero => exact hodd
  | succ j ih =>
    rw [syracuseIter_succ']
    have hmod : stripTwos (3 * syracuseIter j n₀ + 1) % 2 = 1 :=
      stripTwos_mod_two (by omega)
    exact Nat.odd_iff.mpr hmod

private theorem syracuseIter_pos_of_odd {n₀ : ℕ} (hodd : Odd n₀) (j : ℕ) :
    1 ≤ syracuseIter j n₀ := by
  rcases syracuseIter_odd_of_odd hodd j with ⟨m, hm⟩
  omega

/-- **Theorem 1.1 (`no_unimodal_ge_two_cycle`)**:
For EVERY `2 ≤ a < b` and EVERY `r, s ≥ 1`, NO `(a^r, b^s)` two-valued unimodal `3x + 1`
Syracuse cycle exists (not even the trivial cycle `{1}`, since `b ≥ 3`). -/
theorem no_unimodal_ge_two_cycle {a b r s : ℕ} (ha2 : 2 ≤ a) :
    IsEmpty (UnimodalSyracuseCycle a b r s) := by
  refine ⟨fun C => ?_⟩
  have hle_a : ∀ t ≤ r, syracuseIter t C.n₀ ≤ C.n₀ := by
    intro t ht
    induction t with
    | zero => simp [syracuseIter_zero]
    | succ t ih =>
      have hstep := syracuseStep_eq_of_twoVal (C.hval_a t (by omega))
      rw [← syracuseIter_succ'] at hstep
      have h4 : 4 ≤ 2 ^ a := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha2
      have hmul : 4 * syracuseIter (t + 1) C.n₀ ≤ 2 ^ a * syracuseIter (t + 1) C.n₀ :=
        Nat.mul_le_mul_right _ h4
      have hprev := ih (by omega)
      omega
  have hlt_b : ∀ t, 1 ≤ t → t ≤ s → syracuseIter (r + t) C.n₀ < syracuseIter r C.n₀ := by
    intro t ht1 hts
    induction t with
    | zero => omega
    | succ t ih =>
      have hstep := syracuseStep_eq_of_twoVal (C.hval_b t (by omega))
      rw [← syracuseIter_succ', show r + t + 1 = r + (t + 1) by omega] at hstep
      have hb3 : 3 ≤ b := by have := C.hab; omega
      have h8 : 8 ≤ 2 ^ b := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb3
      have hmul : 8 * syracuseIter (r + (t + 1)) C.n₀ ≤
          2 ^ b * syracuseIter (r + (t + 1)) C.n₀ := Nat.mul_le_mul_right _ h8
      have hpos : 1 ≤ syracuseIter (r + (t + 1)) C.n₀ :=
        syracuseIter_pos_of_odd C.hn₀_odd (r + (t + 1))
      have hdrop : syracuseIter (r + (t + 1)) C.n₀ < syracuseIter (r + t) C.n₀ := by omega
      by_cases ht0 : t = 0
      · subst ht0; simpa using hdrop
      · have hprev := ih (by omega) (by omega)
        omega
  have h1 := hle_a r le_rfl
  have h2 := hlt_b s C.hs le_rfl
  rw [C.hcyc] at h2
  omega

/-- Constant valuation-`1` run affine identity:
if `twoVal (3 * syracuseIter j x + 1) = 1` for all `j < t`, then
`2 ^ t * (syracuseIter t x + 1) = 3 ^ t * (x + 1)`. -/
private theorem const_val_one_orbit_eq {x t : ℕ}
    (hv : ∀ j < t, twoVal (3 * syracuseIter j x + 1) = 1) :
    2 ^ t * (syracuseIter t x + 1) = 3 ^ t * (x + 1) := by
  induction t with
  | zero => simp [syracuseIter_zero]
  | succ t ih =>
    have hstep := syracuseStep_eq_of_twoVal (hv t (by omega))
    rw [← syracuseIter_succ', pow_one] at hstep
    have ih' := ih (fun j hj => hv j (by omega))
    calc 2 ^ (t + 1) * (syracuseIter (t + 1) x + 1)
        = 2 ^ t * (2 * syracuseIter (t + 1) x + 2) := by rw [pow_succ]; ring
      _ = 2 ^ t * (3 * syracuseIter t x + 3) := by rw [hstep]
      _ = 3 * (2 ^ t * (syracuseIter t x + 1)) := by ring
      _ = 3 * (3 ^ t * (x + 1)) := by rw [ih']
      _ = 3 ^ (t + 1) * (x + 1) := by rw [pow_succ]; ring

/-- Constant valuation-`k` (`k ≥ 2`) run affine identity in `ℕ`:
if `x` is odd and `twoVal (3 * syracuseIter j x + 1) = k` for all `j < t`, then
`2 ^ (k * t) * ((2^k - 3) * syracuseIter t x - 1) = 3 ^ t * ((2^k - 3) * x - 1)`. -/
private theorem const_val_k_orbit_eq {x k t : ℕ} (hk : 2 ≤ k) (hodd : Odd x)
    (hv : ∀ j < t, twoVal (3 * syracuseIter j x + 1) = k) :
    2 ^ (k * t) * ((2 ^ k - 3) * syracuseIter t x - 1) =
      3 ^ t * ((2 ^ k - 3) * x - 1) := by
  have h2k_ge4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hck_ge1 : 1 ≤ 2 ^ k - 3 := by omega
  induction t with
  | zero => simp [syracuseIter_zero]
  | succ t ih =>
    have hstep := syracuseStep_eq_of_twoVal (hv t (by omega))
    rw [← syracuseIter_succ'] at hstep
    have hpos_t : 1 ≤ syracuseIter t x := syracuseIter_pos_of_odd hodd t
    have hpos_t1 : 1 ≤ syracuseIter (t + 1) x := syracuseIter_pos_of_odd hodd (t + 1)
    have hmul_t : 1 ≤ (2 ^ k - 3) * syracuseIter t x := Nat.mul_le_mul hck_ge1 hpos_t
    have hmul_t1 : 1 ≤ (2 ^ k - 3) * syracuseIter (t + 1) x := Nat.mul_le_mul hck_ge1 hpos_t1
    have h1step :
        2 ^ k * ((2 ^ k - 3) * syracuseIter (t + 1) x - 1) =
          3 * ((2 ^ k - 3) * syracuseIter t x - 1) := by
      have h2k_ge3 : 3 ≤ 2 ^ k := by omega
      zify [h2k_ge3, hmul_t, hmul_t1] at hstep ⊢
      linear_combination ((2 : ℤ) ^ k - 3) * hstep
    have ih' := ih (fun j hj => hv j (by omega))
    calc 2 ^ (k * (t + 1)) * ((2 ^ k - 3) * syracuseIter (t + 1) x - 1)
        = 2 ^ (k * t) * (2 ^ k * ((2 ^ k - 3) * syracuseIter (t + 1) x - 1)) := by
          rw [mul_add, mul_one, pow_add]; ring
      _ = 2 ^ (k * t) * (3 * ((2 ^ k - 3) * syracuseIter t x - 1)) := by rw [h1step]
      _ = 3 * (2 ^ (k * t) * ((2 ^ k - 3) * syracuseIter t x - 1)) := by ring
      _ = 3 * (3 ^ t * ((2 ^ k - 3) * x - 1)) := by rw [ih']
      _ = 3 ^ (t + 1) * ((2 ^ k - 3) * x - 1) := by rw [pow_succ]; ring

private theorem twoVal_pow_two_mul_odd {a m : ℕ} (hm : Odd m) :
    twoVal (2 ^ a * m) = a := by
  induction a with
  | zero =>
    rw [pow_zero, one_mul]
    rcases hm with ⟨t, rfl⟩
    exact twoVal_odd (by omega)
  | succ a ih =>
    have hne : 2 * (2 ^ a * m) ≠ 0 := by
      rcases hm with ⟨t, rfl⟩
      have hpow : 0 < 2 ^ a := Nat.pow_pos (by decide)
      positivity
    rw [pow_succ', mul_assoc, twoVal_even hne (Nat.mul_mod_right 2 _),
        Nat.mul_div_cancel_left _ (by decide), ih]

/-- **Theorem 1.2 (`unimodal_one_k_exact_reduction`) — Exact `(1^r, k^s)` Master Diophantine
Reduction & Simultaneous `2`-Adic / `3`-Adic / Integrality Locks (`∀ r, s ≥ 1, k ≥ 2`)**:
for EVERY `(1^r, k^s)` cycle `C`, there exists a positive integer `w ≥ 1` such that:
1. `(2^k - 3) * C.n₀ = 2 * w * 3^s + 1` (hence the integer-cycle lock `(2^k - 3) ∣ (2 * w * 3^s + 1)`),
2. `3^r * (w * 3^s + (2^(k - 1) - 1)) = 2^r * (w * 2^(k*s) + (2^(k - 1) - 1))`,
3. `3^(r + s) < 2^(r + k*s)` and `w * (2^(r + k*s) - 3^(r + s)) = (2^(k - 1) - 1) * (3^r - 2^r)`,
4. Exact `2`-adic lock: `twoVal (w * 3^s + (2^(k - 1) - 1)) = r` (so `2^r ∣ (w * 3^s + (2^(k - 1) - 1))`),
5. Exact `3`-adic lock: `3^r ∣ (w * 2^(k*s) + (2^(k - 1) - 1))`,
6. Mod-`3` density kills: `Even k → w % 3 = 2` and `Odd k → 3 ∣ w`! -/
theorem unimodal_one_k_exact_reduction {k r s : ℕ} (C : UnimodalSyracuseCycle 1 k r s) :
    ∃ w : ℕ, 1 ≤ w ∧
      (2 ^ k - 3) * C.n₀ = 2 * w * 3 ^ s + 1 ∧
      (2 ^ k - 3) ∣ (2 * w * 3 ^ s + 1) ∧
      3 ^ r * (w * 3 ^ s + (2 ^ (k - 1) - 1)) =
        2 ^ r * (w * 2 ^ (k * s) + (2 ^ (k - 1) - 1)) ∧
      3 ^ (r + s) < 2 ^ (r + k * s) ∧
      w * (2 ^ (r + k * s) - 3 ^ (r + s)) = (2 ^ (k - 1) - 1) * (3 ^ r - 2 ^ r) ∧
      twoVal (w * 3 ^ s + (2 ^ (k - 1) - 1)) = r ∧
      2 ^ r ∣ (w * 3 ^ s + (2 ^ (k - 1) - 1)) ∧
      3 ^ r ∣ (w * 2 ^ (k * s) + (2 ^ (k - 1) - 1)) ∧
      (Even k → w % 3 = 2) ∧
      (Odd k → 3 ∣ w) := by
  have hk : 2 ≤ k := by have := C.hab; omega
  have hr : 1 ≤ r := C.hr
  have hs : 1 ≤ s := C.hs
  have h2k_ge4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h2km1_ge2 : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2k_split : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  set x₀ := C.n₀
  set xᵣ := syracuseIter r x₀
  -- Step 1: `x₀ ≥ 3` (since `twoVal (3 * x₀ + 1) = 1` rules out `x₀ = 1`)
  have hx₀_ge3 : 3 ≤ x₀ := by
    rcases C.hn₀_odd with ⟨m, hm⟩
    by_cases hm0 : m = 0
    · have hx1 : x₀ = 1 := by omega
      have h0 : twoVal (3 * syracuseIter 0 x₀ + 1) = 1 := C.hval_a 0 (by omega)
      rw [syracuseIter_zero, hx1] at h0
      exact absurd h0 (by decide)
    · omega
  -- Step 2: Run 1 (`r` valuation-1 steps) and Run 2 (`s` valuation-k steps)
  have hrun1 : 2 ^ r * (xᵣ + 1) = 3 ^ r * (x₀ + 1) :=
    const_val_one_orbit_eq C.hval_a
  have hrun2_raw : 2 ^ (k * s) * ((2 ^ k - 3) * syracuseIter s xᵣ - 1) =
      3 ^ s * ((2 ^ k - 3) * xᵣ - 1) := by
    refine const_val_k_orbit_eq hk (syracuseIter_odd_of_odd C.hn₀_odd r) ?_
    intro j hj
    have hcomp : syracuseIter j xᵣ = syracuseIter (r + j) x₀ := by
      dsimp only [xᵣ, syracuseIter]
      rw [← Function.iterate_add_apply, add_comm]
    rw [hcomp]
    exact C.hval_b j hj
  have hback : syracuseIter s xᵣ = x₀ := by
    have hcomp : syracuseIter s xᵣ = syracuseIter (r + s) x₀ := by
      dsimp only [xᵣ, syracuseIter]
      rw [← Function.iterate_add_apply, add_comm]
    rw [hcomp]
    exact C.hcyc
  rw [hback] at hrun2_raw
  -- Step 3: `2 * 3^s ∣ (2^k - 3) * x₀ - 1`
  have hcop23 : Nat.Coprime (3 ^ s) (2 ^ (k * s)) :=
    (by decide : Nat.Coprime 3 2).pow s (k * s)
  have hdvd3s : 3 ^ s ∣ ((2 ^ k - 3) * x₀ - 1) := by
    have hdiv : 3 ^ s ∣ 2 ^ (k * s) * ((2 ^ k - 3) * x₀ - 1) := ⟨(2 ^ k - 3) * xᵣ - 1, hrun2_raw⟩
    exact hcop23.dvd_of_dvd_mul_left hdiv
  have heven_lhs : 2 ∣ ((2 ^ k - 3) * x₀ - 1) := by
    rcases C.hn₀_odd with ⟨m, hm⟩
    have h2k_even : 2 ^ k % 2 = 0 := by omega
    have hck_odd : (2 ^ k - 3) % 2 = 1 := by omega
    have hprod_odd : ((2 ^ k - 3) * x₀) % 2 = 1 := by
      rw [Nat.mul_mod, hck_odd, show x₀ % 2 = 1 by omega]
    have hmul_ge1 : 1 ≤ (2 ^ k - 3) * x₀ :=
      Nat.mul_le_mul (show 1 ≤ 2 ^ k - 3 by omega) (show 1 ≤ x₀ by omega)
    omega
  have hcop2_3s : Nat.Coprime 2 (3 ^ s) := (by decide : Nat.Coprime 2 3).pow_right s
  have hdvd23s : 2 * 3 ^ s ∣ ((2 ^ k - 3) * x₀ - 1) := hcop2_3s.mul_dvd_of_dvd_of_dvd heven_lhs hdvd3s
  rcases hdvd23s with ⟨w, hw_eq⟩
  have hmul_x₀_ge2 : 2 ≤ (2 ^ k - 3) * x₀ := by
    have h1 : 1 ≤ 2 ^ k - 3 := by omega
    exact Nat.le_trans (by omega) (Nat.mul_le_mul h1 hx₀_ge3)
  have hw_pos : 1 ≤ w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    rw [hw0, mul_zero] at hw_eq
    omega
  have hx₀_eq : (2 ^ k - 3) * x₀ = 2 * w * 3 ^ s + 1 := by
    have h1 : 1 ≤ (2 ^ k - 3) * x₀ := by omega
    have hw_eq' : (2 ^ k - 3) * x₀ - 1 = 2 * w * 3 ^ s := by rw [hw_eq]; ring
    omega
  have hint_dvd : (2 ^ k - 3) ∣ (2 * w * 3 ^ s + 1) := ⟨x₀, hx₀_eq.symm⟩
  -- Step 4: `(2^k - 3) * xᵣ - 1 = 2 * w * 2^(k*s)`
  have h3s_pos : 0 < 3 ^ s := Nat.pow_pos (by decide)
  have hxᵣ_sub_eq : (2 ^ k - 3) * xᵣ - 1 = 2 * w * 2 ^ (k * s) := by
    have h : 3 ^ s * ((2 ^ k - 3) * xᵣ - 1) = 3 ^ s * (2 * w * 2 ^ (k * s)) := by
      rw [← hrun2_raw, hw_eq]; ring
    exact Nat.eq_of_mul_eq_mul_left h3s_pos h
  have hxᵣ_ge1 : 1 ≤ xᵣ := syracuseIter_pos_of_odd C.hn₀_odd r
  have hmul_xᵣ_ge1 : 1 ≤ (2 ^ k - 3) * xᵣ :=
    Nat.mul_le_mul (show 1 ≤ 2 ^ k - 3 by omega) hxᵣ_ge1
  have hxᵣ_eq : (2 ^ k - 3) * xᵣ = 2 * w * 2 ^ (k * s) + 1 := by omega
  -- Step 5: Master equality `3^r * (w * 3^s + (2^(k-1) - 1)) = 2^r * (w * 2^(k*s) + (2^(k-1) - 1))`
  have hmaster :
      3 ^ r * (w * 3 ^ s + (2 ^ (k - 1) - 1)) =
        2 ^ r * (w * 2 ^ (k * s) + (2 ^ (k - 1) - 1)) := by
    have hmul : (2 ^ k - 3) * (2 ^ r * (xᵣ + 1)) = (2 ^ k - 3) * (3 ^ r * (x₀ + 1)) :=
      congrArg ((2 ^ k - 3) * ·) hrun1
    have h2k_ge3 : 3 ≤ 2 ^ k := by omega
    have h2km1_ge1 : 1 ≤ 2 ^ (k - 1) := by omega
    have hL : (2 ^ k - 3) * (2 ^ r * (xᵣ + 1)) =
        2 * (2 ^ r * (w * 2 ^ (k * s) + (2 ^ (k - 1) - 1))) := by
      have hx : (2 ^ k - 3) * (xᵣ + 1) = 2 * (w * 2 ^ (k * s) + (2 ^ (k - 1) - 1)) := by
        zify [h2k_ge3, h2km1_ge1] at hxᵣ_eq h2k_split ⊢
        linear_combination hxᵣ_eq + h2k_split
      calc (2 ^ k - 3) * (2 ^ r * (xᵣ + 1))
          = 2 ^ r * ((2 ^ k - 3) * (xᵣ + 1)) := by ring
        _ = 2 ^ r * (2 * (w * 2 ^ (k * s) + (2 ^ (k - 1) - 1))) := by rw [hx]
        _ = 2 * (2 ^ r * (w * 2 ^ (k * s) + (2 ^ (k - 1) - 1))) := by ring
    have hR : (2 ^ k - 3) * (3 ^ r * (x₀ + 1)) =
        2 * (3 ^ r * (w * 3 ^ s + (2 ^ (k - 1) - 1))) := by
      have hx : (2 ^ k - 3) * (x₀ + 1) = 2 * (w * 3 ^ s + (2 ^ (k - 1) - 1)) := by
        zify [h2k_ge3, h2km1_ge1] at hx₀_eq h2k_split ⊢
        linear_combination hx₀_eq + h2k_split
      calc (2 ^ k - 3) * (3 ^ r * (x₀ + 1))
          = 3 ^ r * ((2 ^ k - 3) * (x₀ + 1)) := by ring
        _ = 3 ^ r * (2 * (w * 3 ^ s + (2 ^ (k - 1) - 1))) := by rw [hx]
        _ = 2 * (3 ^ r * (w * 3 ^ s + (2 ^ (k - 1) - 1))) := by ring
    omega
  -- Step 6: Rearranged `w * (2^(r + k*s) - 3^(r + s)) = (2^(k - 1) - 1) * (3^r - 2^r)`
  have h2r_lt_3r : 2 ^ r < 3 ^ r := Nat.pow_lt_pow_left (by decide) (by omega)
  have hdiff_pos : 3 ^ (r + s) < 2 ^ (r + k * s) := by
    have hlin : w * 3 ^ (r + s) + (2 ^ (k - 1) - 1) * 3 ^ r =
        w * 2 ^ (r + k * s) + (2 ^ (k - 1) - 1) * 2 ^ r := by
      calc w * 3 ^ (r + s) + (2 ^ (k - 1) - 1) * 3 ^ r
          = 3 ^ r * (w * 3 ^ s + (2 ^ (k - 1) - 1)) := by rw [pow_add]; ring
        _ = 2 ^ r * (w * 2 ^ (k * s) + (2 ^ (k - 1) - 1)) := hmaster
        _ = w * 2 ^ (r + k * s) + (2 ^ (k - 1) - 1) * 2 ^ r := by rw [pow_add]; ring
    have hcoeff : 1 ≤ 2 ^ (k - 1) - 1 := by omega
    have hgt : (2 ^ (k - 1) - 1) * 2 ^ r < (2 ^ (k - 1) - 1) * 3 ^ r :=
      Nat.mul_lt_mul_of_pos_left h2r_lt_3r (by omega)
    have hmul_lt : w * 3 ^ (r + s) < w * 2 ^ (r + k * s) := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hdioph : w * (2 ^ (r + k * s) - 3 ^ (r + s)) = (2 ^ (k - 1) - 1) * (3 ^ r - 2 ^ r) := by
    have hlin : w * 3 ^ (r + s) + (2 ^ (k - 1) - 1) * 3 ^ r =
        w * 2 ^ (r + k * s) + (2 ^ (k - 1) - 1) * 2 ^ r := by
      calc w * 3 ^ (r + s) + (2 ^ (k - 1) - 1) * 3 ^ r
          = 3 ^ r * (w * 3 ^ s + (2 ^ (k - 1) - 1)) := by rw [pow_add]; ring
        _ = 2 ^ r * (w * 2 ^ (k * s) + (2 ^ (k - 1) - 1)) := hmaster
        _ = w * 2 ^ (r + k * s) + (2 ^ (k - 1) - 1) * 2 ^ r := by rw [pow_add]; ring
    zify [hdiff_pos.le, h2r_lt_3r.le] at hlin ⊢
    linarith
  -- Step 7: Exact `2`-adic lock `twoVal (w * 3^s + (2^(k-1) - 1)) = r`
  have hrhs_odd : Odd (w * 2 ^ (k * s) + (2 ^ (k - 1) - 1)) := by
    have hks_pos : 1 ≤ k * s := Nat.mul_le_mul (show 1 ≤ k by omega) hs
    have h2ks_even : 2 ∣ 2 ^ (k * s) := by
      rw [show k * s = (k * s - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
    have h2km1_even : 2 ∣ 2 ^ (k - 1) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
    rcases h2ks_even with ⟨u, hu⟩
    rcases h2km1_even with ⟨v, hv⟩
    refine ⟨w * u + v - 1, ?_⟩
    rw [hu, hv, show w * (2 * u) = 2 * (w * u) by ring]
    omega
  have h3r_odd : Odd (3 ^ r) := (by decide : Odd 3).pow
  have htv_lhs : twoVal (3 ^ r * (w * 3 ^ s + (2 ^ (k - 1) - 1))) =
      twoVal (w * 3 ^ s + (2 ^ (k - 1) - 1)) := by
    set A := w * 3 ^ s + (2 ^ (k - 1) - 1)
    have hA_eq := twoVal_mul_stripTwos A
    have hA_pos : 0 < A := by omega
    have hstrip_odd : Odd (stripTwos A) := Nat.odd_iff.mpr (stripTwos_mod_two hA_pos)
    have hprod : 3 ^ r * A = 2 ^ twoVal A * (3 ^ r * stripTwos A) := by
      calc 3 ^ r * A = 3 ^ r * (2 ^ twoVal A * stripTwos A) := by rw [hA_eq]
        _ = 2 ^ twoVal A * (3 ^ r * stripTwos A) := by ring
    rw [hprod, twoVal_pow_two_mul_odd (h3r_odd.mul hstrip_odd)]
  have htv_exact : twoVal (w * 3 ^ s + (2 ^ (k - 1) - 1)) = r := by
    rw [← htv_lhs, hmaster, twoVal_pow_two_mul_odd hrhs_odd]
  have hdvd_2r : 2 ^ r ∣ (w * 3 ^ s + (2 ^ (k - 1) - 1)) := by
    have h := twoVal_mul_stripTwos (w * 3 ^ s + (2 ^ (k - 1) - 1))
    rw [htv_exact] at h
    exact ⟨stripTwos (w * 3 ^ s + (2 ^ (k - 1) - 1)), h.symm⟩
  -- Step 8: Exact `3`-adic lock `3^r ∣ (w * 2^(k*s) + (2^(k-1) - 1))`
  have hcop3r2r : Nat.Coprime (3 ^ r) (2 ^ r) := (by decide : Nat.Coprime 3 2).pow r r
  have hdvd_3r : 3 ^ r ∣ (w * 2 ^ (k * s) + (2 ^ (k - 1) - 1)) := by
    have h : 3 ^ r ∣ 2 ^ r * (w * 2 ^ (k * s) + (2 ^ (k - 1) - 1)) :=
      ⟨w * 3 ^ s + (2 ^ (k - 1) - 1), hmaster.symm⟩
    exact hcop3r2r.dvd_of_dvd_mul_left h
  have hdvd_3 : 3 ∣ (w * 2 ^ (k * s) + (2 ^ (k - 1) - 1)) :=
    dvd_trans (dvd_pow_self 3 (by omega : r ≠ 0)) hdvd_3r
  -- Step 9: Mod-`3` density kills
  have hpow2_even_mod3 : ∀ t : ℕ, 2 ^ (2 * t) % 3 = 1 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  have hpow2_odd_mod3 : ∀ t : ℕ, 2 ^ (2 * t + 1) % 3 = 2 := by
    intro t
    rw [pow_succ, Nat.mul_mod, hpow2_even_mod3 t]
  have heven_k : Even k → w % 3 = 2 := by
    rintro ⟨t, ht⟩
    have ht1 : 1 ≤ t := by omega
    have h2ks : 2 ^ (k * s) % 3 = 1 := by
      rw [show k * s = 2 * (t * s) by subst ht; ring]
      exact hpow2_even_mod3 (t * s)
    have h2km1 : 2 ^ (k - 1) % 3 = 2 := by
      rw [show k - 1 = 2 * (t - 1) + 1 by omega]
      exact hpow2_odd_mod3 (t - 1)
    have hmod0 : (w * 2 ^ (k * s) + (2 ^ (k - 1) - 1)) % 3 = 0 :=
      Nat.mod_eq_zero_of_dvd hdvd_3
    have hsub : (2 ^ (k - 1) - 1) % 3 = 1 := by omega
    rw [Nat.add_mod, Nat.mul_mod, h2ks, hsub] at hmod0
    omega
  have hodd_k : Odd k → 3 ∣ w := by
    rintro ⟨t, ht⟩
    have ht1 : 1 ≤ t := by omega
    have h2km1 : 2 ^ (k - 1) % 3 = 1 := by
      rw [show k - 1 = 2 * t by omega]
      exact hpow2_even_mod3 t
    have hsub : (2 ^ (k - 1) - 1) % 3 = 0 := by omega
    have h3sub : 3 ∣ (2 ^ (k - 1) - 1) := Nat.dvd_of_mod_eq_zero hsub
    have h3mul : 3 ∣ w * 2 ^ (k * s) := (Nat.dvd_add_left h3sub).mp hdvd_3
    have hcop3_2 : Nat.Coprime 3 (2 ^ (k * s)) := (by decide : Nat.Coprime 3 2).pow_right (k * s)
    exact hcop3_2.dvd_of_dvd_mul_right h3mul
  exact ⟨w, hw_pos, hx₀_eq, hint_dvd, hmaster, hdiff_pos, hdioph, htv_exact, hdvd_2r, hdvd_3r,
    heven_k, hodd_k⟩

/-- Mod-`8` lock from `8 ∣ (w * 3^s + 1)`: forces `w % 8 = 5 ∨ w % 8 = 7`. -/
private theorem mod_eight_of_eight_dvd_mul_three_pow_add_one {w s : ℕ}
    (h8 : 8 ∣ w * 3 ^ s + 1) : w % 8 = 5 ∨ w % 8 = 7 := by
  have h3pow : ∀ n : ℕ, 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
    intro n
    induction n with
    | zero => left; decide
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  have hmod : (w * 3 ^ s + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
  rw [Nat.add_mod, Nat.mul_mod] at hmod
  rcases h3pow s with h3 | h3 <;> rw [h3] at hmod <;> omega

/-- Mod-`8` lock from `8 ∣ (w * 3^s + 7)`: forces `w % 8 = 1 ∨ w % 8 = 3`. -/
private theorem mod_eight_of_eight_dvd_mul_three_pow_add_seven {w s : ℕ}
    (h8 : 8 ∣ w * 3 ^ s + 7) : w % 8 = 1 ∨ w % 8 = 3 := by
  have h3pow : ∀ n : ℕ, 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
    intro n
    induction n with
    | zero => left; decide
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  have hmod : (w * 3 ^ s + 7) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
  rw [Nat.add_mod, Nat.mul_mod] at hmod
  rcases h3pow s with h3 | h3 <;> rw [h3] at hmod <;> omega

/-- **Theorem 1.3 (`unimodal_one_two_mod24_lock`) — `83.3%` Odd-`w` Exclusion for `(1^r, 2^s)`**:
for EVERY `(1^r, 2^s)` cycle with `r ≥ 3`, the witness `w ∣ (3^r - 2^r)` satisfies
`w % 24 = 5 ∨ w % 24 = 23` (killing `10` of the `12` odd residue classes mod `24`!). -/
theorem unimodal_one_two_mod24_lock {r s : ℕ} (hr3 : 3 ≤ r) (C : UnimodalSyracuseCycle 1 2 r s) :
    ∃ w : ℕ, 1 ≤ w ∧
      w * (2 ^ (r + 2 * s) - 3 ^ (r + s)) = 3 ^ r - 2 ^ r ∧
      (w % 24 = 5 ∨ w % 24 = 23) := by
  rcases unimodal_one_k_exact_reduction C with
    ⟨w, hw_pos, _, _, _, _, hdioph, _, hdvd_2r, _, heven, _⟩
  have hmod3 : w % 3 = 2 := heven ⟨1, rfl⟩
  have h8 : 8 ∣ w * 3 ^ s + 1 := by
    have h23 : 2 ^ 3 ∣ 2 ^ r := Nat.pow_dvd_pow 2 hr3
    have hd : 2 ^ r ∣ w * 3 ^ s + 1 := by simpa using hdvd_2r
    exact dvd_trans h23 hd
  have hmod8 := mod_eight_of_eight_dvd_mul_three_pow_add_one h8
  have hdioph' : w * (2 ^ (r + 2 * s) - 3 ^ (r + s)) = 3 ^ r - 2 ^ r := by
    simpa using hdioph
  exact ⟨w, hw_pos, hdioph', by omega⟩

/-- **Theorem 1.4 (`no_unimodal_one_two_of_all_prime_factors_mod3_eq1`) — Infinite All-`r`
Prime-Factor Obstruction for `(1^r, 2^s)`**:
whenever EVERY prime factor `p` of `3^r - 2^r` satisfies `p % 3 = 1` (in particular whenever
`r ≥ 3` is odd and `3^r - 2^r` is prime!), NO `(1^r, 2^s)` cycle exists for ANY `s ≥ 1`! -/
theorem no_unimodal_one_two_of_all_prime_factors_mod3_eq1 {r : ℕ}
    (hprimes : ∀ p : ℕ, Nat.Prime p → p ∣ (3 ^ r - 2 ^ r) → p % 3 = 1) (s : ℕ) :
    IsEmpty (UnimodalSyracuseCycle 1 2 r s) := by
  refine ⟨fun C => ?_⟩
  rcases unimodal_one_k_exact_reduction C with
    ⟨w, hw_pos, _, _, _, _, hdioph, _, _, _, heven, _⟩
  have hw_mod3 : w % 3 = 2 := heven ⟨1, rfl⟩
  have hw_dvd : w ∣ (3 ^ r - 2 ^ r) := by
    refine ⟨2 ^ (r + 2 * s) - 3 ^ (r + s), ?_⟩
    simpa using hdioph.symm
  -- Strong induction: every positive divisor `d` of `3^r - 2^r` satisfies `d % 3 = 1`
  have hd_mod1 : ∀ d : ℕ, 1 ≤ d → d ∣ (3 ^ r - 2 ^ r) → d % 3 = 1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd1 hdvd
      by_cases h1 : d = 1
      · subst h1; decide
      · set p := d.minFac
        have hp : Nat.Prime p := Nat.minFac_prime h1
        have hp_dvd_d : p ∣ d := Nat.minFac_dvd d
        have hp_mod1 : p % 3 = 1 := hprimes p hp (dvd_trans hp_dvd_d hdvd)
        rcases hp_dvd_d with ⟨q, hq⟩
        have hq_pos : 1 ≤ q :=
          Nat.pos_of_ne_zero fun hq0 => by rw [hq0, mul_zero] at hq; omega
        have hq_lt : q < d := by
          have hp2 := hp.two_le
          nlinarith
        have hq_dvd : q ∣ (3 ^ r - 2 ^ r) := dvd_trans ⟨p, by rw [mul_comm]; exact hq⟩ hdvd
        have hq_mod1 : q % 3 = 1 := ih q hq_lt hq_pos hq_dvd
        rw [hq, Nat.mul_mod, hp_mod1, hq_mod1]
  have hw1 : w % 3 = 1 := hd_mod1 w hw_pos hw_dvd
  omega

/-- Immediate prime corollary of Theorem 1.4: for EVERY odd `r ≥ 3` such that `3^r - 2^r` is prime,
NO `(1^r, 2^s)` cycle exists for ANY `s ≥ 1`! -/
theorem no_unimodal_one_two_of_prime_three_pow_sub_two_pow {r : ℕ}
    (hodd : Odd r) (hp : Nat.Prime (3 ^ r - 2 ^ r)) (s : ℕ) :
    IsEmpty (UnimodalSyracuseCycle 1 2 r s) := by
  refine no_unimodal_one_two_of_all_prime_factors_mod3_eq1 ?_ s
  intro q hq hdvd
  rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl
  · exact absurd hq Nat.not_prime_one
  · rcases hodd with ⟨t, rfl⟩
    have hpow2_even : ∀ m : ℕ, 2 ^ (2 * m) % 3 = 1 := by
      intro m; induction m with
      | zero => decide
      | succ m ih => rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, Nat.mul_mod, ih]; decide
    have h2 : 2 ^ (2 * t + 1) % 3 = 2 := by
      rw [pow_succ, Nat.mul_mod, hpow2_even t]
    have h3 : 3 ^ (2 * t + 1) % 3 = 0 := by
      rw [pow_succ]; exact Nat.mul_mod_left _ 3
    have hlt : 2 ^ (2 * t + 1) < 3 ^ (2 * t + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
    have hadd : 3 ^ (2 * t + 1) = 2 ^ (2 * t + 1) + (3 ^ (2 * t + 1) - 2 ^ (2 * t + 1)) := by omega
    have hmod := congrArg (· % 3) hadd
    rw [Nat.add_mod, h3, h2] at hmod
    omega

/-! ### Universal `D ≥ 25` S-Unit Gap Floors for `(1^r, 2^s)`, `(1^r, 3^s)`, and `(1^r, 4^s)` -/

/-- **Theorem 1.5 (`unimodal_one_two_D_ge_25`)**:
for EVERY `r, s ≥ 1` and EVERY `(1^r, 2^s)` cycle, `25 ≤ 2^(r + 2*s) - 3^(r + s)`. -/
theorem unimodal_one_two_D_ge_25 {r s : ℕ} (C : UnimodalSyracuseCycle 1 2 r s) :
    25 ≤ 2 ^ (r + 2 * s) - 3 ^ (r + s) := by
  rcases unimodal_one_k_exact_reduction C with ⟨w, hw_pos, _, _, _, hlt, hdioph, _, _, _, _, _⟩
  by_contra hsmall
  have hS : 1 ≤ r + 2 * s := by have := C.hr; have := C.hs; omega
  have hK : 1 ≤ r + s := by have := C.hr; have := C.hs; omega
  have habs : |(2 : ℤ) ^ (r + 2 * s) - (3 : ℤ) ^ (r + s)| < 25 := by
    have h1 : (3 : ℤ) ^ (r + s) < (2 : ℤ) ^ (r + 2 * s) := by exact_mod_cast hlt
    have h2 : (2 : ℤ) ^ (r + 2 * s) - (3 : ℤ) ^ (r + s) < 25 := by
      have : 2 ^ (r + 2 * s) - 3 ^ (r + s) < 25 := by omega
      zify [hlt.le] at this
      exact this
    rw [abs_of_pos (by linarith)]
    exact h2
  have hmem := (two_pow_sub_three_pow_lt_25_iff hS hK).mp habs
  have hr := C.hr
  have hs := C.hs
  have hdioph' : w * (2 ^ (r + 2 * s) - 3 ^ (r + s)) = 3 ^ r - 2 ^ r := by simpa using hdioph
  simp only [sUnitGap25Solutions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
    ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
    ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
  all_goals
    first
    | omega
    | (have hr_eq : r = 2 * (r + s) - (r + 2 * s) := by omega
       have hs_eq : s = (r + 2 * s) - (r + s) := by omega
       rw [hA, hB] at hr_eq hs_eq
       norm_num at hr_eq hs_eq
       subst hr_eq; subst hs_eq
       simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub] at hdioph'
       omega)

/-- **Theorem 1.6 (`unimodal_one_three_D_ge_25`)**:
for EVERY `r, s ≥ 1` and EVERY `(1^r, 3^s)` integer cycle, `25 ≤ 2^(r + 3*s) - 3^(r + s)`.
(Note: the unique `D < 25` solution to the Diophantine equation is `(r = 2, s = 1, w = 3, D = 5)`,
which is killed ONLY by the integer-cycle divisibility lock `5 ∣ 19`, corresponding to the
genuine `ℤ_{(2)}` rational cycle `19/5 → 29/5 → 44/5 → 19/5`!) -/
theorem unimodal_one_three_D_ge_25 {r s : ℕ} (C : UnimodalSyracuseCycle 1 3 r s) :
    25 ≤ 2 ^ (r + 3 * s) - 3 ^ (r + s) := by
  rcases unimodal_one_k_exact_reduction C with
    ⟨w, hw_pos, _, hint_dvd, _, hlt, hdioph, _, _, _, _, _⟩
  by_contra hsmall
  have hS : 1 ≤ r + 3 * s := by have := C.hr; have := C.hs; omega
  have hK : 1 ≤ r + s := by have := C.hr; have := C.hs; omega
  have habs : |(2 : ℤ) ^ (r + 3 * s) - (3 : ℤ) ^ (r + s)| < 25 := by
    have h1 : (3 : ℤ) ^ (r + s) < (2 : ℤ) ^ (r + 3 * s) := by exact_mod_cast hlt
    have h2 : (2 : ℤ) ^ (r + 3 * s) - (3 : ℤ) ^ (r + s) < 25 := by
      have : 2 ^ (r + 3 * s) - 3 ^ (r + s) < 25 := by omega
      zify [hlt.le] at this
      exact this
    rw [abs_of_pos (by linarith)]
    exact h2
  have hmem := (two_pow_sub_three_pow_lt_25_iff hS hK).mp habs
  have hr := C.hr
  have hs := C.hs
  simp only [sUnitGap25Solutions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
    ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
    ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
  all_goals
    first
    | omega
    | (have hs_eq : 2 * s = (r + 3 * s) - (r + s) := by omega
       rw [hA, hB] at hs_eq
       have hs_val : s = ((r + 3 * s) - (r + s)) / 2 := by omega
       have hr_val : r = (r + s) - s := by omega
       rw [hA, hB] at hs_val
       norm_num at hs_val
       rw [hB, hs_val] at hr_val
       norm_num at hr_val
       subst hs_val; subst hr_val
       simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub] at hdioph hint_dvd
       omega)

/-- **Theorem 1.7 (`unimodal_one_four_D_ge_25`)**:
for EVERY `r, s ≥ 1` and EVERY `(1^r, 4^s)` integer cycle, `25 ≤ 2^(r + 4*s) - 3^(r + s)`.
(Note: the unique `D < 25` solution to the Diophantine equation is `(r = 4, s = 1, w = 35, D = 13)`,
which is killed ONLY by the integer-cycle divisibility lock `13 ∣ 211`, corresponding to the
genuine `ℤ_{(2)}` rational cycle starting at `211/13`!) -/
theorem unimodal_one_four_D_ge_25 {r s : ℕ} (C : UnimodalSyracuseCycle 1 4 r s) :
    25 ≤ 2 ^ (r + 4 * s) - 3 ^ (r + s) := by
  rcases unimodal_one_k_exact_reduction C with
    ⟨w, hw_pos, _, hint_dvd, _, hlt, hdioph, _, _, _, _, _⟩
  by_contra hsmall
  have hS : 1 ≤ r + 4 * s := by have := C.hr; have := C.hs; omega
  have hK : 1 ≤ r + s := by have := C.hr; have := C.hs; omega
  have habs : |(2 : ℤ) ^ (r + 4 * s) - (3 : ℤ) ^ (r + s)| < 25 := by
    have h1 : (3 : ℤ) ^ (r + s) < (2 : ℤ) ^ (r + 4 * s) := by exact_mod_cast hlt
    have h2 : (2 : ℤ) ^ (r + 4 * s) - (3 : ℤ) ^ (r + s) < 25 := by
      have : 2 ^ (r + 4 * s) - 3 ^ (r + s) < 25 := by omega
      zify [hlt.le] at this
      exact this
    rw [abs_of_pos (by linarith)]
    exact h2
  have hmem := (two_pow_sub_three_pow_lt_25_iff hS hK).mp habs
  have hr := C.hr
  have hs := C.hs
  simp only [sUnitGap25Solutions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
    ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
    ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
  all_goals
    first
    | omega
    | (have hs_val : s = ((r + 4 * s) - (r + s)) / 3 := by omega
       have hr_val : r = (r + s) - s := by omega
       rw [hA, hB] at hs_val
       norm_num at hs_val
       rw [hB, hs_val] at hr_val
       norm_num at hr_val
       subst hs_val; subst hr_val
       simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub] at hdioph hint_dvd
       omega)

/-! ### Generic One-Modulus Periodic Refutation Engine & Prime-List Divisor Checker -/

/-- All divisors of a product of primes `ps.prod`. -/
private def divisorsOfPrimeList : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let ds := divisorsOfPrimeList ps
    ds ++ ds.map (p * ·)

private theorem mem_divisorsOfPrimeList {ps : List ℕ} (hprime : ∀ p ∈ ps, Nat.Prime p)
    {w : ℕ} (hdvd : w ∣ ps.prod) : w ∈ divisorsOfPrimeList ps := by
  induction ps generalizing w with
  | nil =>
    simp only [List.prod_nil, Nat.dvd_one] at hdvd
    simp [divisorsOfPrimeList, hdvd]
  | cons p ps ih =>
    simp only [List.prod_cons] at hdvd
    have hp : Nat.Prime p := hprime p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    by_cases hpw : p ∣ w
    · rcases hpw with ⟨u, rfl⟩
      have hu : u ∣ ps.prod := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
      simp only [divisorsOfPrimeList, List.mem_append, List.mem_map]
      exact Or.inr ⟨u, ih hps hu, rfl⟩
    · have hcop : Nat.Coprime w p := (hp.coprime_iff_not_dvd.mpr hpw).symm
      have hw : w ∣ ps.prod := hcop.dvd_of_dvd_mul_left hdvd
      simp only [divisorsOfPrimeList, List.mem_append]
      exact Or.inl (ih hps hw)

/-- Periodic single-modulus refutation check for `2^(r + k*s) - 3^(r + s) = D` across ALL `s : ℕ`. -/
private def checkModCert (r k D P M : ℕ) : Bool :=
  decide (0 < P) && decide (2 ≤ M) && decide (r + P < 2 ^ 16) && decide (r + k * P < 2 ^ 16) &&
  (powModFuel 16 2 (k * P) M == 1) &&
  (powModFuel 16 3 P M == 1) &&
  (List.range P).all fun t =>
    (D % M + powModFuel 16 3 (r + t) M) % M != powModFuel 16 2 (r + k * t) M

private theorem pow_mod_eq_one_mul {a e q M : ℕ} (h1 : a ^ e % M = 1) (hM : 2 ≤ M) :
    (a ^ e) ^ q % M = 1 := by
  induction q with
  | zero => rw [pow_zero, Nat.mod_eq_of_lt (by omega)]
  | succ q ih =>
    rw [pow_succ, Nat.mul_mod, ih, h1, one_mul, Nat.mod_eq_of_lt (by omega)]

private theorem checkModCert_sound {r k D P M s : ℕ}
    (hcert : checkModCert r k D P M = true) (hle : 3 ^ (r + s) ≤ 2 ^ (r + k * s)) :
    2 ^ (r + k * s) - 3 ^ (r + s) ≠ D := by
  unfold checkModCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨hP, hM⟩, hltP⟩, hlt16⟩, h2per⟩, h3per⟩, hall⟩
  have h2_eq : 2 ^ (k * P) % M = 1 := by
    rw [← powModFuel_eq (fuel := 16) (by omega)]; exact h2per
  have h3_eq : 3 ^ P % M = 1 := by
    rw [← powModFuel_eq (fuel := 16) (by omega)]; exact h3per
  intro heq
  have hadd : 2 ^ (r + k * s) = D + 3 ^ (r + s) := by omega
  set t := s % P
  set q := s / P
  have ht_lt : t < P := Nat.mod_lt s hP
  have hs_eq : s = P * q + t := (Nat.div_add_mod s P).symm
  have h2_shift : 2 ^ (r + k * s) % M = 2 ^ (r + k * t) % M := by
    have hexp : r + k * s = (r + k * t) + (k * P) * q := by rw [hs_eq]; ring
    rw [hexp, pow_add, pow_mul, Nat.mul_mod, pow_mod_eq_one_mul h2_eq hM, mul_one, Nat.mod_mod]
  have h3_shift : 3 ^ (r + s) % M = 3 ^ (r + t) % M := by
    have hexp : r + s = (r + t) + P * q := by rw [hs_eq]; ring
    rw [hexp, pow_add, pow_mul, Nat.mul_mod, pow_mod_eq_one_mul h3_eq hM, mul_one, Nat.mod_mod]
  have hmod_eq : (D % M + 3 ^ (r + t) % M) % M = 2 ^ (r + k * t) % M := by
    calc (D % M + 3 ^ (r + t) % M) % M
        = (D % M + 3 ^ (r + s) % M) % M := by rw [h3_shift]
      _ = (D + 3 ^ (r + s)) % M := by rw [← Nat.add_mod]
      _ = 2 ^ (r + k * s) % M := by rw [← hadd]
      _ = 2 ^ (r + k * t) % M := h2_shift
  have hchk := hall t ht_lt
  have hlt3 : r + t < 2 ^ 16 := by omega
  have hlt2 : r + k * t < 2 ^ 16 := by
    have : k * t ≤ k * P := Nat.mul_le_mul_left k (le_of_lt ht_lt)
    omega
  rw [powModFuel_eq hlt3, powModFuel_eq hlt2] at hchk
  exact hchk hmod_eq

/-- Verify that every divisor `w ∈ divisorsOfPrimeList ps` either fails `wFilter`,
has quotient `N / w < 25`, or is refuted by some `(P, M) ∈ certs`. -/
private def checkDivisorsKilled (r k N : ℕ) (ps : List ℕ) (wFilter : ℕ → Bool)
    (certs : List (ℕ × ℕ)) : Bool :=
  (divisorsOfPrimeList ps).all fun w =>
    !(wFilter w) || decide (N / w < 25) || certs.any fun pm => checkModCert r k (N / w) pm.1 pm.2

private theorem checkDivisorsKilled_elim {r k N s w : ℕ} {ps : List ℕ}
    {wFilter : ℕ → Bool} {certs : List (ℕ × ℕ)}
    (hprod : ps.prod = N)
    (hprime : ∀ p ∈ ps, Nat.Prime p)
    (hchk : checkDivisorsKilled r k N ps wFilter certs = true)
    (hw_pos : 1 ≤ w)
    (hw_filt : wFilter w = true)
    (hle : 3 ^ (r + s) ≤ 2 ^ (r + k * s))
    (hD25 : 25 ≤ 2 ^ (r + k * s) - 3 ^ (r + s))
    (hdioph : w * (2 ^ (r + k * s) - 3 ^ (r + s)) = N) : False := by
  have hdvd : w ∣ ps.prod := ⟨2 ^ (r + k * s) - 3 ^ (r + s), by rw [hprod]; exact hdioph.symm⟩
  have hmem : w ∈ divisorsOfPrimeList ps := mem_divisorsOfPrimeList hprime hdvd
  unfold checkDivisorsKilled at hchk
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.any_eq_true] at hchk
  have hD_eq : N / w = 2 ^ (r + k * s) - 3 ^ (r + s) := by
    rw [← hdioph, Nat.mul_div_cancel_left _ (by omega)]
  rcases hchk w hmem with (hnot | hlt25) | ⟨⟨P, M⟩, _, hcert⟩
  · rw [hw_filt] at hnot; cases hnot
  · omega
  · rw [hD_eq] at hcert
    exact checkModCert_sound hcert hle rfl

/-- Generic prime-list driver for `(1^r, 2^s)` (`r ≥ 3`, ALL `s ≥ 1`). -/
private theorem no_unimodal_one_two_of_prime_list {r : ℕ} (hr3 : 3 ≤ r)
    (ps : List ℕ) (hprod : ps.prod = 3 ^ r - 2 ^ r)
    (hprime : ∀ p ∈ ps, Nat.Prime p)
    (hchk : checkDivisorsKilled r 2 (3 ^ r - 2 ^ r) ps
      (fun w => w % 24 == 5 || w % 24 == 23)
      [(4, 5), (5, 11), (6, 7), (6, 13), (6, 91), (16, 85)] = true) (s : ℕ) :
    IsEmpty (UnimodalSyracuseCycle 1 2 r s) := by
  refine ⟨fun C => ?_⟩
  have hD25 := unimodal_one_two_D_ge_25 C
  rcases unimodal_one_k_exact_reduction C with
    ⟨w, hw_pos, _, _, _, hlt, hdioph, _, hdvd_2r, _, heven, _⟩
  have hmod3 : w % 3 = 2 := heven ⟨1, rfl⟩
  have h8 : 8 ∣ w * 3 ^ s + 1 :=
    dvd_trans (Nat.pow_dvd_pow 2 hr3) (by simpa using hdvd_2r)
  have hmod8 := mod_eight_of_eight_dvd_mul_three_pow_add_one h8
  have hw_filt : (w % 24 == 5 || w % 24 == 23) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]; omega
  exact checkDivisorsKilled_elim hprod hprime hchk hw_pos hw_filt hlt.le hD25 (by simpa using hdioph)

/-- Generic prime-list driver for `(1^r, 3^s)` (`r ≥ 3`, ALL `s ≥ 1`). -/
private theorem no_unimodal_one_three_of_prime_list {r : ℕ} (hr3 : 3 ≤ r)
    (ps : List ℕ) (hprod : ps.prod = 3 ^ r - 2 ^ r)
    (hprime : ∀ p ∈ ps, Nat.Prime p)
    (hchk : checkDivisorsKilled r 3 (3 ^ r - 2 ^ r) ps
      (fun u => u % 8 == 5 || u % 8 == 7)
      [(4, 5), (10, 11), (11, 23), (12, 13), (12, 35), (12, 73)] = true) (s : ℕ) :
    IsEmpty (UnimodalSyracuseCycle 1 3 r s) := by
  refine ⟨fun C => ?_⟩
  have hD25 := unimodal_one_three_D_ge_25 C
  rcases unimodal_one_k_exact_reduction C with
    ⟨w, hw_pos, _, _, _, hlt, hdioph, _, hdvd_2r, _, _, hodd⟩
  rcases hodd ⟨1, rfl⟩ with ⟨u, rfl⟩
  have hu_pos : 1 ≤ u := by omega
  have hdioph_u : u * (2 ^ (r + 3 * s) - 3 ^ (r + s)) = 3 ^ r - 2 ^ r := by
    have h : 3 * (u * (2 ^ (r + 3 * s) - 3 ^ (r + s))) = 3 * (3 ^ r - 2 ^ r) := by
      calc 3 * (u * (2 ^ (r + 3 * s) - 3 ^ (r + s)))
          = 3 * u * (2 ^ (r + 3 * s) - 3 ^ (r + s)) := by ring
        _ = (2 ^ (3 - 1) - 1) * (3 ^ r - 2 ^ r) := hdioph
        _ = 3 * (3 ^ r - 2 ^ r) := by norm_num
    omega
  have h8_raw : 8 ∣ 3 * (u * 3 ^ s + 1) := by
    have h23 : 2 ^ 3 ∣ 2 ^ r := Nat.pow_dvd_pow 2 hr3
    have hd : 2 ^ r ∣ 3 * (u * 3 ^ s + 1) := by
      have heq : 3 * u * 3 ^ s + (2 ^ (3 - 1) - 1) = 3 * (u * 3 ^ s + 1) := by norm_num; ring
      rw [← heq]; exact hdvd_2r
    exact dvd_trans h23 hd
  have h8 : 8 ∣ u * 3 ^ s + 1 :=
    (by decide : Nat.Coprime 8 3).dvd_of_dvd_mul_left h8_raw
  have hmod8 := mod_eight_of_eight_dvd_mul_three_pow_add_one h8
  have hu_filt : (u % 8 == 5 || u % 8 == 7) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]; exact hmod8
  exact checkDivisorsKilled_elim hprod hprime hchk hu_pos hu_filt hlt.le hD25 hdioph_u

/-- Generic prime-list driver for `(1^r, 4^s)` (`r ≥ 3`, ALL `s ≥ 1`). -/
private theorem no_unimodal_one_four_of_prime_list {r : ℕ} (hr3 : 3 ≤ r)
    (ps : List ℕ) (hprod : ps.prod = 7 * (3 ^ r - 2 ^ r))
    (hprime : ∀ p ∈ ps, Nat.Prime p)
    (hchk : checkDivisorsKilled r 4 (7 * (3 ^ r - 2 ^ r)) ps
      (fun w => w % 24 == 11 || w % 24 == 17)
      [(3, 13), (4, 5), (5, 11)] = true) (s : ℕ) :
    IsEmpty (UnimodalSyracuseCycle 1 4 r s) := by
  refine ⟨fun C => ?_⟩
  have hD25 := unimodal_one_four_D_ge_25 C
  rcases unimodal_one_k_exact_reduction C with
    ⟨w, hw_pos, _, _, _, hlt, hdioph, _, hdvd_2r, _, heven, _⟩
  have hmod3 : w % 3 = 2 := heven ⟨2, rfl⟩
  have h8 : 8 ∣ w * 3 ^ s + 7 :=
    dvd_trans (Nat.pow_dvd_pow 2 hr3) (by simpa using hdvd_2r)
  have hmod8 := mod_eight_of_eight_dvd_mul_three_pow_add_seven h8
  have hw_filt : (w % 24 == 11 || w % 24 == 17) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]; omega
  have hdioph' : w * (2 ^ (r + 4 * s) - 3 ^ (r + s)) = 7 * (3 ^ r - 2 ^ r) := by
    simpa using hdioph
  exact checkDivisorsKilled_elim hprod hprime hchk hw_pos hw_filt hlt.le hD25 hdioph'

/-- Instant elimination for `r ≤ 3` when `3^r - 2^r < 25` (`k = 2` or `k = 3`). -/
private theorem no_unimodal_one_two_of_le_three {r : ℕ} (hr : r ≤ 3) (s : ℕ) :
    IsEmpty (UnimodalSyracuseCycle 1 2 r s) := by
  refine ⟨fun C => ?_⟩
  have hD25 := unimodal_one_two_D_ge_25 C
  rcases unimodal_one_k_exact_reduction C with ⟨w, hw_pos, _, _, _, _, hdioph, _, _, _, _, _⟩
  have hdioph' : w * (2 ^ (r + 2 * s) - 3 ^ (r + s)) = 3 ^ r - 2 ^ r := by simpa using hdioph
  have hge : 25 ≤ 3 ^ r - 2 ^ r := by nlinarith
  have hr1 := C.hr
  interval_cases r <;> norm_num at hge

private theorem no_unimodal_one_three_of_le_three {r : ℕ} (hr : r ≤ 3) (s : ℕ) :
    IsEmpty (UnimodalSyracuseCycle 1 3 r s) := by
  refine ⟨fun C => ?_⟩
  have hD25 := unimodal_one_three_D_ge_25 C
  rcases unimodal_one_k_exact_reduction C with ⟨w, hw_pos, _, _, _, _, hdioph, _, _, _, _, hodd⟩
  rcases hodd ⟨1, rfl⟩ with ⟨u, rfl⟩
  have hu_pos : 1 ≤ u := by omega
  have hdioph_u : u * (2 ^ (r + 3 * s) - 3 ^ (r + s)) = 3 ^ r - 2 ^ r := by
    have h : 3 * (u * (2 ^ (r + 3 * s) - 3 ^ (r + s))) = 3 * (3 ^ r - 2 ^ r) := by
      calc 3 * (u * (2 ^ (r + 3 * s) - 3 ^ (r + s)))
          = 3 * u * (2 ^ (r + 3 * s) - 3 ^ (r + s)) := by ring
        _ = (2 ^ (3 - 1) - 1) * (3 ^ r - 2 ^ r) := hdioph
        _ = 3 * (3 ^ r - 2 ^ r) := by norm_num
    omega
  have hge : 25 ≤ 3 ^ r - 2 ^ r := by nlinarith
  have hr1 := C.hr
  interval_cases r <;> norm_num at hge

private theorem no_unimodal_one_four_of_le_two {r : ℕ} (hr : r ≤ 2) (s : ℕ) :
    IsEmpty (UnimodalSyracuseCycle 1 4 r s) := by
  refine ⟨fun C => ?_⟩
  have hD25 := unimodal_one_four_D_ge_25 C
  rcases unimodal_one_k_exact_reduction C with ⟨w, hw_pos, _, _, _, _, hdioph, _, _, _, heven, _⟩
  have hmod3 : w % 3 = 2 := heven ⟨2, rfl⟩
  have hw2 : 2 ≤ w := by omega
  have hdioph' : w * (2 ^ (r + 4 * s) - 3 ^ (r + s)) = 7 * (3 ^ r - 2 ^ r) := by
    simpa using hdioph
  have hge : 50 ≤ 7 * (3 ^ r - 2 ^ r) := by nlinarith
  have hr1 := C.hr
  interval_cases r <;> norm_num at hge

private theorem list_all_prime_helper {ps : List ℕ} (h : ps.all (fun p => decide (Nat.Prime p)) = true) :
    ∀ p ∈ ps, Nat.Prime p := by
  intro p hp
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h p hp

/-- **Theorem 1.8 (`no_unimodal_one_two_r_le_15`) — Complete Zero-Baker All-`s` Elimination
of `(1^r, 2^s)` Cycles for ALL `1 ≤ r ≤ 15` and ALL `s ≥ 1`**! -/
theorem no_unimodal_one_two_r_le_15 {r : ℕ} (hr : r ≤ 15) (s : ℕ) :
    IsEmpty (UnimodalSyracuseCycle 1 2 r s) := by
  by_cases hr3 : r ≤ 3
  · exact no_unimodal_one_two_of_le_three hr3 s
  · interval_cases r
    · exact no_unimodal_one_two_of_prime_list (by decide) [5, 13] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_two_of_prime_three_pow_sub_two_pow ⟨2, rfl⟩ (by norm_num) s
    · exact no_unimodal_one_two_of_prime_list (by decide) [5, 7, 19] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_two_of_prime_list (by decide) [29, 71] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_two_of_prime_list (by decide) [5, 13, 97] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_two_of_prime_list (by decide) [19, 1009] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_two_of_prime_list (by decide) [5, 5, 11, 211] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_two_of_prime_list (by decide) [23, 23, 331] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_two_of_prime_list (by decide) [5, 7, 13, 19, 61] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_two_of_prime_list (by decide) [53, 29927] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_two_of_prime_list (by decide) [5, 29, 71, 463] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_two_of_prime_list (by decide) [19, 211, 3571] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> norm_num) (by decide) s

/-- **Theorem 1.9 (`no_unimodal_one_three_r_le_10`) — Complete Zero-Baker All-`s` Elimination
of `(1^r, 3^s)` Cycles for ALL `1 ≤ r ≤ 10` and ALL `s ≥ 1`**! -/
theorem no_unimodal_one_three_r_le_10 {r : ℕ} (hr : r ≤ 10) (s : ℕ) :
    IsEmpty (UnimodalSyracuseCycle 1 3 r s) := by
  by_cases hr3 : r ≤ 3
  · exact no_unimodal_one_three_of_le_three hr3 s
  · interval_cases r
    · exact no_unimodal_one_three_of_prime_list (by decide) [5, 13] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_three_of_prime_list (by decide) [211] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            subst hp; norm_num) (by decide) s
    · exact no_unimodal_one_three_of_prime_list (by decide) [5, 7, 19] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_three_of_prime_list (by decide) [29, 71] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_three_of_prime_list (by decide) [5, 13, 97] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_three_of_prime_list (by decide) [19, 1009] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_three_of_prime_list (by decide) [5, 5, 11, 211] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> norm_num) (by decide) s

/-- **Theorem 1.10 (`no_unimodal_one_four_r_le_10`) — Complete Zero-Baker All-`s` Elimination
of `(1^r, 4^s)` Cycles for ALL `1 ≤ r ≤ 10` and ALL `s ≥ 1`**! -/
theorem no_unimodal_one_four_r_le_10 {r : ℕ} (hr : r ≤ 10) (s : ℕ) :
    IsEmpty (UnimodalSyracuseCycle 1 4 r s) := by
  by_cases hr2 : r ≤ 2
  · exact no_unimodal_one_four_of_le_two hr2 s
  · interval_cases r
    · exact no_unimodal_one_four_of_prime_list (by decide) [7, 19] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_four_of_prime_list (by decide) [7, 5, 13] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_four_of_prime_list (by decide) [7, 211] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_four_of_prime_list (by decide) [7, 5, 7, 19] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_four_of_prime_list (by decide) [7, 29, 71] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_four_of_prime_list (by decide) [7, 5, 13, 97] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_four_of_prime_list (by decide) [7, 19, 1009] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> norm_num) (by decide) s
    · exact no_unimodal_one_four_of_prime_list (by decide) [7, 5, 5, 11, 211] (by norm_num)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide) s

/-- **Theorem 1.11 (`unimodal_double_falsification_witnesses`) — Mandatory Double Falsification
Contrast Against BOTH `3x - 1` AND `ℤ_{(2)}` Rational Cycles**:
1. **`3x - 1` contrast**: `{5, 7}` IS a genuine `(1^1, 2^1)` unimodal `3x - 1` cycle
   (`twoVal (3 * 5 - 1) = 1`, `syrMinusStep 5 = 7`, `twoVal (3 * 7 - 1) = 2`, `syrMinusStep 7 = 5`),
   sitting at `(r = 1, s = 1, k = 2, w = 1)` where the sign-flipped `3x - 1` equation
   `3 * 5 - 1 = 2 * 7` & `3 * 7 - 1 = 4 * 5` bypasses `w % 3 = 2`!
2. **`ℤ_{(2)}` rational-cycle contrasts**:
   - `(1^1, 2^2)` at `x₀ = 23/5` (`23/5 → 37/5 → 29/5 → 23/5`, wait: `3*(23/5)+1 = 74/5 = 2*(37/5)`,
     `3*(37/5)+1 = 116/5 = 4*(29/5)`, `3*(29/5)+1 = 92/5 = 4*(23/5)`!),
   - `(1^2, 3^1)` at `x₀ = 19/5` (`w = 3, D = 5`, passes the Diophantine equation
     `3 * (2^5 - 3^3) = 3 * (3^2 - 2^2)` and fails ONLY the integrality lock `¬ 5 ∣ 19`!),
   - `(1^4, 4^1)` at `x₀ = 211/13` (`w = 35, D = 13`, passes the Diophantine equation
     `35 * (2^8 - 3^5) = 7 * (3^4 - 2^4)` and fails ONLY the integrality lock `¬ 13 ∣ 211`!),
   - `(1^1, 3^1)` / `(1^1, 4^1)` rational cycles `5/7` (`3*(5/7)+1 = 22/7 = 2*(11/7)`,
     `3*(11/7)+1 = 40/7 = 8*(5/7)`) and `5/23` (`3*(5/23)+1 = 38/23 = 2*(19/23)`,
     `3*(19/23)+1 = 80/23 = 16*(5/23)`!). -/
theorem unimodal_double_falsification_witnesses :
    -- 1. `3x - 1` `(1^1, 2^1)` cycle `{5, 7}`
    (twoVal (3 * 5 - 1) = 1 ∧ syrMinusStep 5 = 7 ∧
     twoVal (3 * 7 - 1) = 2 ∧ syrMinusStep 7 = 5) ∧
    -- 2. `ℤ_{(2)}` `(1^1, 2^2)` rational cycle `23/5 → 37/5 → 29/5 → 23/5`
    ((3 * (23 : ℚ) / 5 + 1) / 2 = 37 / 5 ∧
     (3 * (37 : ℚ) / 5 + 1) / 4 = 29 / 5 ∧
     (3 * (29 : ℚ) / 5 + 1) / 4 = 23 / 5) ∧
    -- 3. `ℤ_{(2)}` `(1^2, 3^1)` rational cycle `19/5 → 31/5 → 49/5 → 19/5` (fails `5 ∣ 19`)
    ((3 * (19 : ℚ) / 5 + 1) / 2 = 31 / 5 ∧
     (3 * (31 : ℚ) / 5 + 1) / 2 = 49 / 5 ∧
     (3 * (49 : ℚ) / 5 + 1) / 8 = 19 / 5 ∧
     3 * (2 ^ 5 - 3 ^ 3) = 3 * (3 ^ 2 - 2 ^ 2) ∧ ¬ (5 ∣ 19)) ∧
    -- 4. `ℤ_{(2)}` `(1^4, 4^1)` rational cycle `211/13` (fails `13 ∣ 211`)
    ((3 * (211 : ℚ) / 13 + 1) / 2 = 323 / 13 ∧
     (3 * (323 : ℚ) / 13 + 1) / 2 = 491 / 13 ∧
     (3 * (491 : ℚ) / 13 + 1) / 2 = 743 / 13 ∧
     (3 * (743 : ℚ) / 13 + 1) / 2 = 1121 / 13 ∧
     (3 * (1121 : ℚ) / 13 + 1) / 16 = 211 / 13 ∧
     35 * (2 ^ 8 - 3 ^ 5) = 7 * (3 ^ 4 - 2 ^ 4) ∧ ¬ (13 ∣ 211)) ∧
    -- 5. `ℤ_{(2)}` `(1^1, 3^1)` `5/7` and `(1^1, 4^1)` `5/23`
    ((3 * (5 : ℚ) / 7 + 1) / 2 = 11 / 7 ∧ (3 * (11 : ℚ) / 7 + 1) / 8 = 5 / 7 ∧
     (3 * (5 : ℚ) / 23 + 1) / 2 = 19 / 23 ∧ (3 * (19 : ℚ) / 23 + 1) / 16 = 5 / 23) := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

end UnimodalTwoValuedCycles

/-!
## §2. Universal `2`-Adic `orderOf (2 : ZMod m₀)` & Mod-`48` / Mod-`96` Lifting Tower for Constant-Prefix `m`-Circuits
-/

section ConstantPrefixMCircuitsLifting

/-- A constant-prefix `m`-circuit (`m ≥ 1`, `m₀ > 1`): `m` circuit valleys `x_i = m₀ * 2^{a_i} - 1`
linked cyclically by `m₀ * 3^{a_i} - 1 = 2^{b_i} * (m₀ * 2^{a_{i+1}} - 1)` (`a_i ≥ 1`, `b_i ≥ 1`),
representing `m` consecutive ascent-descent circuits of lengths `a_i` odd steps and `a_i + b_i`
halvings with constant prefix `m₀`. -/
structure ConstPrefixMCircuit (m₀ m : ℕ) where
  hm₀ : 1 < m₀
  hm : 0 < m
  a : Fin m → ℕ
  b : Fin m → ℕ
  ha : ∀ i, 1 ≤ a i
  hb : ∀ i, 1 ≤ b i
  hlink : ∀ i : Fin m,
    m₀ * 3 ^ a i - 1 = 2 ^ b i * (m₀ * 2 ^ a ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ - 1)

/-- **Theorem 2.1 (`constPrefixMCircuit_order_dvd`) — Exact `m₀ ∣ (2^{b_i} - 1)` &
`orderOf (2 : ZMod m₀) ∣ b_i` Law**:
for EVERY constant-prefix `m`-circuit `C : ConstPrefixMCircuit m₀ m` and EVERY `i : Fin m`:
1. `m₀ ∣ (2 ^ C.b i - 1)`,
2. `Odd m₀` (derived automatically!),
3. `orderOf (2 : ZMod m₀) ∣ C.b i`, `0 < orderOf (2 : ZMod m₀)`, and `orderOf (2 : ZMod m₀) ≤ C.b i`,
4. `m₀ ≤ 2 ^ C.b i - 1` (hence `5 ≤ m₀ → 3 ≤ C.b i`, `9 ≤ m₀ → 4 ≤ C.b i`, `17 ≤ m₀ → 5 ≤ C.b i`). -/
theorem constPrefixMCircuit_order_dvd {m₀ m : ℕ} (C : ConstPrefixMCircuit m₀ m) (i : Fin m) :
    m₀ ∣ (2 ^ C.b i - 1) ∧
    Odd m₀ ∧
    orderOf (2 : ZMod m₀) ∣ C.b i ∧
    0 < orderOf (2 : ZMod m₀) ∧
    orderOf (2 : ZMod m₀) ≤ C.b i ∧
    m₀ ≤ 2 ^ C.b i - 1 := by
  have : NeZero m₀ := ⟨by have := C.hm₀; omega⟩
  set j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ C.hm⟩
  have hlink : m₀ * 3 ^ C.a i - 1 = 2 ^ C.b i * (m₀ * 2 ^ C.a j - 1) := C.hlink i
  have h3pos : 1 ≤ m₀ * 3 ^ C.a i :=
    Nat.mul_le_mul (show 1 ≤ m₀ by have := C.hm₀; omega) (Nat.one_le_pow (C.a i) 3 (by decide))
  have h2pos : 1 ≤ m₀ * 2 ^ C.a j :=
    Nat.mul_le_mul (show 1 ≤ m₀ by have := C.hm₀; omega) (Nat.one_le_pow (C.a j) 2 (by decide))
  have h2b_pos : 1 ≤ 2 ^ C.b i := Nat.one_le_pow (C.b i) 2 (by decide)
  -- `m₀ ∣ (2 ^ C.b i - 1)` via `ZMod m₀`
  have hz_eq : ((2 ^ C.b i - 1 : ℕ) : ZMod m₀) = 0 := by
    have hnat : m₀ * 3 ^ C.a i + 2 ^ C.b i = 1 + 2 ^ C.b i * (m₀ * 2 ^ C.a j) := by
      zify [h3pos, h2pos] at hlink ⊢
      linarith
    have hz : ((m₀ * 3 ^ C.a i + 2 ^ C.b i : ℕ) : ZMod m₀) =
        ((1 + 2 ^ C.b i * (m₀ * 2 ^ C.a j) : ℕ) : ZMod m₀) :=
      congrArg (Nat.cast : ℕ → ZMod m₀) hnat
    push_cast at hz
    simp only [ZMod.natCast_self, zero_mul, zero_add, mul_zero, add_zero] at hz
    rw [Nat.cast_sub h2b_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hz, sub_self]
  have hdvd : m₀ ∣ (2 ^ C.b i - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hz_eq
  have hodd : Odd m₀ := by
    rcases hdvd with ⟨q, hq⟩
    have h2b_even : 2 ∣ 2 ^ C.b i := by
      have hb1 := C.hb i
      rw [show C.b i = (C.b i - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
    have hsub_odd : (2 ^ C.b i - 1) % 2 = 1 := by
      rcases h2b_even with ⟨t, ht⟩; omega
    have hm₀_mod : m₀ % 2 = 1 := by
      rw [hq, Nat.mul_mod] at hsub_odd
      by_contra hne
      have hm0 : m₀ % 2 = 0 := by omega
      rw [hm0, zero_mul] at hsub_odd
      exact absurd hsub_odd (by decide)
    exact Nat.odd_iff.mpr hm₀_mod
  have h2pow_zmod : (2 : ZMod m₀) ^ C.b i = 1 := by
    have hz : ((2 ^ C.b i - 1 : ℕ) : ZMod m₀) = 0 := hz_eq
    rw [Nat.cast_sub h2b_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hord_dvd : orderOf (2 : ZMod m₀) ∣ C.b i := orderOf_dvd_of_pow_eq_one h2pow_zmod
  have hord_pos : 0 < orderOf (2 : ZMod m₀) := by
    have hbi := C.hb i
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hord_dvd; omega
  have hord_le : orderOf (2 : ZMod m₀) ≤ C.b i := Nat.le_of_dvd (C.hb i) hord_dvd
  have h2b_sub_pos : 0 < 2 ^ C.b i - 1 := by
    have hb1 := C.hb i
    have : 2 ≤ 2 ^ C.b i := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ C.b i := Nat.pow_le_pow_right (by decide) hb1
    omega
  have hm₀_le : m₀ ≤ 2 ^ C.b i - 1 := Nat.le_of_dvd h2b_sub_pos hdvd
  exact ⟨hdvd, hodd, hord_dvd, hord_pos, hord_le, hm₀_le⟩

/-- **Theorem 2.2 (`constPrefixMCircuit_syracuseIter`) — Direct Bridge to `Collatz.Basic.syracuseIter`**:
on every constant-prefix `m`-circuit `C`, iterating the actual `3x + 1` Syracuse map `C.a i` times
from valley `x_i = m₀ * 2^{a_i} - 1` lands EXACTLY on valley `x_{i+1} = m₀ * 2^{a_{i+1}} - 1`! -/
theorem constPrefixMCircuit_syracuseIter {m₀ m : ℕ} (C : ConstPrefixMCircuit m₀ m) (i : Fin m) :
    syracuseIter (C.a i) (m₀ * 2 ^ C.a i - 1) =
      m₀ * 2 ^ C.a ⟨(i.val + 1) % m, Nat.mod_lt _ C.hm⟩ - 1 := by
  have hodd_m₀ : Odd m₀ := (constPrefixMCircuit_order_dvd C i).2.1
  have hm₀_pos : 1 ≤ m₀ := by have := C.hm₀; omega
  -- Ascent steps `0 ≤ t < C.a i`
  have hascent : ∀ t ≤ C.a i - 1,
      syracuseIter t (m₀ * 2 ^ C.a i - 1) = m₀ * 3 ^ t * 2 ^ (C.a i - t) - 1 := by
    intro t ht
    induction t with
    | zero => simp [syracuseIter_zero]
    | succ t ih =>
      rw [syracuseIter_succ', ih (by omega)]
      have hrem : 2 ≤ C.a i - t := by omega
      have hpow_ge4 : 4 ≤ 2 ^ (C.a i - t) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (C.a i - t) := Nat.pow_le_pow_right (by decide) hrem
      have hpow_split : 2 ^ (C.a i - t) = 2 * 2 ^ (C.a i - (t + 1)) := by
        conv_lhs => rw [show C.a i - t = (C.a i - (t + 1)) + 1 by omega, pow_succ']
      have hpow_next_ge2 : 2 ≤ 2 ^ (C.a i - (t + 1)) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (C.a i - (t + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      have hge1 : 1 ≤ m₀ * 3 ^ t * 2 ^ (C.a i - t) :=
        Nat.mul_le_mul (Nat.mul_le_mul hm₀_pos (Nat.one_le_pow t 3 (by decide)))
          (show 1 ≤ 2 ^ (C.a i - t) by omega)
      have hge1' : 1 ≤ m₀ * 3 ^ (t + 1) * 2 ^ (C.a i - (t + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hm₀_pos (Nat.one_le_pow (t + 1) 3 (by decide)))
          (show 1 ≤ 2 ^ (C.a i - (t + 1)) by omega)
      have h3x : 3 * (m₀ * 3 ^ t * 2 ^ (C.a i - t) - 1) + 1 =
          2 * (m₀ * 3 ^ (t + 1) * 2 ^ (C.a i - (t + 1)) - 1) := by
        zify [hge1, hge1'] at hpow_split ⊢
        rw [pow_succ, hpow_split]; ring
      have hnext_odd : (m₀ * 3 ^ (t + 1) * 2 ^ (C.a i - (t + 1)) - 1) % 2 = 1 := by
        have h2dvd : 2 ∣ 2 ^ (C.a i - (t + 1)) := by
          rw [show C.a i - (t + 1) = (C.a i - (t + 1) - 1) + 1 by omega, pow_succ']
          exact dvd_mul_right 2 _
        rcases h2dvd with ⟨u, hu⟩
        have hmul : m₀ * 3 ^ (t + 1) * 2 ^ (C.a i - (t + 1)) = 2 * (m₀ * 3 ^ (t + 1) * u) := by
          rw [hu]; ring
        omega
      dsimp only [syracuseStep]
      rw [h3x, stripTwos_even (by omega) (Nat.mul_mod_right 2 _),
          Nat.mul_div_cancel_left _ (by decide), stripTwos_odd_self hnext_odd]
  have hai := C.ha i
  have hpen : syracuseIter (C.a i - 1) (m₀ * 2 ^ C.a i - 1) =
      m₀ * 3 ^ (C.a i - 1) * 2 - 1 := by
    have h := hascent (C.a i - 1) le_rfl
    rw [show C.a i - (C.a i - 1) = 1 by omega, pow_one] at h
    exact h
  set j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ C.hm⟩
  have hlast : syracuseIter (C.a i) (m₀ * 2 ^ C.a i - 1) =
      syracuseStep (m₀ * 3 ^ (C.a i - 1) * 2 - 1) := by
    conv_lhs => arg 1; rw [show C.a i = (C.a i - 1) + 1 by omega]
    rw [syracuseIter_succ', hpen]
  rw [hlast]
  have hge_pen : 1 ≤ m₀ * 3 ^ (C.a i - 1) * 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul hm₀_pos (Nat.one_le_pow (C.a i - 1) 3 (by decide)))
      (show 1 ≤ 2 by decide)
  have hge_peak : 1 ≤ m₀ * 3 ^ C.a i :=
    Nat.mul_le_mul hm₀_pos (Nat.one_le_pow (C.a i) 3 (by decide))
  have hpeak_eq : 3 * (m₀ * 3 ^ (C.a i - 1) * 2 - 1) + 1 =
      2 ^ (C.b i + 1) * (m₀ * 2 ^ C.a j - 1) := by
    have h3pow : 3 * 3 ^ (C.a i - 1) = 3 ^ C.a i := by
      conv_rhs => rw [show C.a i = (C.a i - 1) + 1 by omega, pow_succ']
    have h1 : 3 * (m₀ * 3 ^ (C.a i - 1) * 2 - 1) + 1 = 2 * (m₀ * 3 ^ C.a i - 1) := by
      zify [hge_pen, hge_peak] at h3pow ⊢
      linear_combination (2 * (m₀ : ℤ)) * h3pow
    rw [h1, C.hlink i, pow_succ', mul_assoc]
  have hval_odd : (m₀ * 2 ^ C.a j - 1) % 2 = 1 := by
    have haj := C.ha j
    have h2dvd : 2 ∣ 2 ^ C.a j := by
      rw [show C.a j = (C.a j - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 2 _
    rcases h2dvd with ⟨u, hu⟩
    have hge : 1 ≤ m₀ * 2 ^ C.a j := Nat.mul_le_mul hm₀_pos (Nat.one_le_pow (C.a j) 2 (by decide))
    have hmul : m₀ * 2 ^ C.a j = 2 * (m₀ * u) := by rw [hu]; ring
    rw [hmul] at hge ⊢
    omega
  -- Strip `2^(C.b i + 1)` off the odd valley `m₀ * 2^(C.a j) - 1`
  have hstrip_pow : ∀ t u : ℕ, u % 2 = 1 → stripTwos (2 ^ t * u) = u := by
    intro t u hu
    induction t with
    | zero => rw [pow_zero, one_mul]; exact stripTwos_odd_self hu
    | succ t ih =>
      have hne : 2 * (2 ^ t * u) ≠ 0 := by
        have h2t : 0 < 2 ^ t := Nat.pow_pos (by decide)
        have hu1 : 0 < u := by omega
        exact (Nat.mul_pos (by decide) (Nat.mul_pos h2t hu1)).ne'
      rw [pow_succ', mul_assoc, stripTwos_even hne (Nat.mul_mod_right 2 _),
          Nat.mul_div_cancel_left _ (by decide), ih]
  dsimp only [syracuseStep]
  rw [hpeak_eq, hstrip_pow (C.b i + 1) _ hval_odd]

/-- **Theorem 2.3 (`two_pow_dvd_three_pow_sub_one_iff`) — Exact `2`-Adic Order of `3` mod `2^e`**:
for EVERY `e ≥ 3` and EVERY `d : ℕ`, `2 ^ e ∣ (3 ^ d - 1) ↔ 2 ^ (e - 2) ∣ d`! -/
theorem two_pow_dvd_three_pow_sub_one_iff {e d : ℕ} (he : 3 ≤ e) :
    2 ^ e ∣ (3 ^ d - 1) ↔ 2 ^ (e - 2) ∣ d := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have h3d_ne : 3 ^ d - 1 ≠ 0 := by
      have : 3 ≤ 3 ^ d := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    constructor
    · intro hdvd
      have heven : Even d := by
        by_contra hnot
        have hodd : Odd d := Nat.not_even_iff_odd.mp hnot
        rcases hodd with ⟨t, rfl⟩
        have h3mod4 : 3 ^ (2 * t + 1) % 4 = 3 := by
          have hsq : ∀ m, 3 ^ (2 * m) % 4 = 1 := by
            intro m; induction m with
            | zero => decide
            | succ m ih => rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, Nat.mul_mod, ih]; decide
          rw [pow_succ, Nat.mul_mod, hsq t]
        have h4 : 4 ∣ 3 ^ (2 * t + 1) - 1 :=
          dvd_trans (show 2 ^ 2 ∣ 2 ^ e from Nat.pow_dvd_pow 2 (by omega)) hdvd
        have hmod0 : (3 ^ (2 * t + 1) - 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
        have h3ge : 1 ≤ 3 ^ (2 * t + 1) := Nat.one_le_pow (2 * t + 1) 3 (by decide)
        omega
      have hlte := lte_two_three_pow_sub_one hd_pos heven
      have hge : e ≤ padicValNat 2 (3 ^ d - 1) :=
        (pow_dvd_iff_le_padicValNat_prime Nat.prime_two h3d_ne).mp hdvd
      have hge_d : e - 2 ≤ padicValNat 2 d := by omega
      exact (pow_dvd_iff_le_padicValNat_prime Nat.prime_two hd0).mpr hge_d
    · intro hdvd
      have h2_dvd : 2 ∣ d :=
        dvd_trans (show 2 ^ 1 ∣ 2 ^ (e - 2) from Nat.pow_dvd_pow 2 (by omega)) hdvd
      have heven : Even d := even_iff_two_dvd.mpr h2_dvd
      have hlte := lte_two_three_pow_sub_one hd_pos heven
      have hge_d : e - 2 ≤ padicValNat 2 d :=
        (pow_dvd_iff_le_padicValNat_prime Nat.prime_two hd0).mp hdvd
      have hge : e ≤ padicValNat 2 (3 ^ d - 1) := by omega
      exact (pow_dvd_iff_le_padicValNat_prime Nat.prime_two h3d_ne).mpr hge

/-- Key `2`-adic congruence cancellation: if `Odd m₀`, `e ≥ 3`, `2^e ∣ (m₀ * 3^a - 1)` and
`2^e ∣ (m₀ * 3^b - 1)`, then `a % 2^(e - 2) = b % 2^(e - 2)` and `2^(e - 2) ∣ ((a : ℤ) - b)`. -/
theorem mod_two_pow_eq_of_two_pow_dvd_mul_three_pow {m₀ e a b : ℕ}
    (hodd : Odd m₀) (he : 3 ≤ e)
    (ha : 2 ^ e ∣ (m₀ * 3 ^ a - 1)) (hb : 2 ^ e ∣ (m₀ * 3 ^ b - 1)) :
    a % 2 ^ (e - 2) = b % 2 ^ (e - 2) ∧ ((2 : ℤ) ^ (e - 2)) ∣ ((a : ℤ) - (b : ℤ)) := by
  have aux : ∀ x y : ℕ, x ≤ y →
      2 ^ e ∣ (m₀ * 3 ^ x - 1) → 2 ^ e ∣ (m₀ * 3 ^ y - 1) → 2 ^ (e - 2) ∣ (y - x) := by
    intro x y hxy hx hy
    have hm₀_pos : 1 ≤ m₀ := by rcases hodd with ⟨k, rfl⟩; omega
    have hx1 : 1 ≤ m₀ * 3 ^ x := Nat.mul_le_mul hm₀_pos (Nat.one_le_pow _ _ (by decide))
    have hy1 : 1 ≤ m₀ * 3 ^ y := Nat.mul_le_mul hm₀_pos (Nat.one_le_pow _ _ (by decide))
    have hle : m₀ * 3 ^ x ≤ m₀ * 3 ^ y :=
      Nat.mul_le_mul_left m₀ (Nat.pow_le_pow_right (by decide) hxy)
    have hsub_eq : (m₀ * 3 ^ y - 1) - (m₀ * 3 ^ x - 1) = m₀ * 3 ^ x * (3 ^ (y - x) - 1) := by
      have hpow : 3 ^ y = 3 ^ x * 3 ^ (y - x) := by
        rw [← pow_add, Nat.add_sub_of_le hxy]
      have h3ge : 1 ≤ 3 ^ (y - x) := Nat.one_le_pow (y - x) 3 (by decide)
      have hle' : m₀ * 3 ^ x - 1 ≤ m₀ * 3 ^ y - 1 := by omega
      zify [hx1, hy1, hle', h3ge] at hpow ⊢
      linear_combination (m₀ : ℤ) * hpow
    have hdvd_diff : 2 ^ e ∣ (m₀ * 3 ^ x * (3 ^ (y - x) - 1)) := by
      rw [← hsub_eq]
      exact Nat.dvd_sub hy hx
    have hcop_m : Nat.Coprime (2 ^ e) m₀ := by
      have h2m : Nat.Coprime 2 m₀ := by
        rcases hodd with ⟨k, rfl⟩
        exact Nat.coprime_two_left.mpr (by exact ⟨k, rfl⟩)
      exact h2m.pow_left e
    have hcop_3 : Nat.Coprime (2 ^ e) (3 ^ x) := (by decide : Nat.Coprime 2 3).pow e x
    have hcop_all : Nat.Coprime (2 ^ e) (m₀ * 3 ^ x) := hcop_m.mul_right hcop_3
    have hdvd_3 : 2 ^ e ∣ (3 ^ (y - x) - 1) := hcop_all.dvd_of_dvd_mul_left hdvd_diff
    exact (two_pow_dvd_three_pow_sub_one_iff he).mp hdvd_3
  rcases le_total a b with hab | hba
  · have hd := aux a b hab ha hb
    rcases hd with ⟨t, ht⟩
    have hbeq : b = a + 2 ^ (e - 2) * t := by omega
    refine ⟨by rw [hbeq, Nat.add_mul_mod_self_left], ⟨-(t : ℤ), ?_⟩⟩
    push_cast [hbeq]; ring
  · have hd := aux b a hba hb ha
    rcases hd with ⟨t, ht⟩
    have haeq : a = b + 2 ^ (e - 2) * t := by omega
    refine ⟨by rw [haeq, Nat.add_mul_mod_self_left], ⟨(t : ℤ), ?_⟩⟩
    push_cast [haeq]; ring

/-- **Theorem 2.4 (`constPrefixMCircuit_ascent_congruence_lock`) — Universal `2^{ord_{m₀}(2) - 2}`
Ascent-Congruence Lock for ALL Constant-Prefix `m`-Circuits (`m₀ ≥ 5`)**:
let `L := orderOf (2 : ZMod m₀)`. For EVERY `C : ConstPrefixMCircuit m₀ m` with `5 ≤ m₀`:
1. `3 ≤ L`,
2. For EVERY `i : Fin m`, `2 ^ L ∣ (m₀ * 3 ^ C.a i - 1)`,
3. For ALL `i, j : Fin m`:
   `C.a i % 2 ^ (L - 2) = C.a j % 2 ^ (L - 2)` AND
   `((2 : ℤ) ^ (L - 2)) ∣ ((C.a i : ℤ) - (C.a j : ℤ))`! -/
theorem constPrefixMCircuit_ascent_congruence_lock {m₀ m : ℕ} (hm₀5 : 5 ≤ m₀)
    (C : ConstPrefixMCircuit m₀ m) :
    3 ≤ orderOf (2 : ZMod m₀) ∧
    (∀ i : Fin m, 2 ^ orderOf (2 : ZMod m₀) ∣ (m₀ * 3 ^ C.a i - 1)) ∧
    (∀ i j : Fin m,
      C.a i % 2 ^ (orderOf (2 : ZMod m₀) - 2) = C.a j % 2 ^ (orderOf (2 : ZMod m₀) - 2) ∧
      ((2 : ℤ) ^ (orderOf (2 : ZMod m₀) - 2)) ∣ ((C.a i : ℤ) - (C.a j : ℤ))) := by
  have : NeZero m₀ := ⟨by omega⟩
  set L := orderOf (2 : ZMod m₀)
  have i0 : Fin m := ⟨0, C.hm⟩
  have hord0 := constPrefixMCircuit_order_dvd C i0
  have hodd : Odd m₀ := hord0.2.1
  have hL_pos : 0 < L := hord0.2.2.2.1
  -- `m₀ ∣ (2^L - 1)` hence `5 ≤ m₀ ≤ 2^L - 1`, forcing `L ≥ 3`
  have h2L_zmod : (2 : ZMod m₀) ^ L = 1 := pow_orderOf_eq_one (2 : ZMod m₀)
  have h2L_ge1 : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
  have hdvd_2L : m₀ ∣ (2 ^ L - 1) := by
    refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
    rw [Nat.cast_sub h2L_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h2L_zmod, sub_self]
  have h2L_sub_pos : 0 < 2 ^ L - 1 := by
    have : 2 ≤ 2 ^ L := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL_pos
    omega
  have hm₀_le_2L : m₀ ≤ 2 ^ L - 1 := Nat.le_of_dvd h2L_sub_pos hdvd_2L
  have hL3 : 3 ≤ L := by
    by_contra hlt
    interval_cases L <;> norm_num at hm₀_le_2L <;> omega
  have hdvd_i : ∀ i : Fin m, 2 ^ L ∣ (m₀ * 3 ^ C.a i - 1) := by
    intro i
    have hL_le := (constPrefixMCircuit_order_dvd C i).2.2.2.2.1
    have hbi_dvd : 2 ^ C.b i ∣ (m₀ * 3 ^ C.a i - 1) := ⟨_, C.hlink i⟩
    exact dvd_trans (Nat.pow_dvd_pow 2 hL_le) hbi_dvd
  refine ⟨hL3, hdvd_i, fun i j => ?_⟩
  exact mod_two_pow_eq_of_two_pow_dvd_mul_three_pow hodd hL3 (hdvd_i i) (hdvd_i j)

/-- **Theorem 2.5 (`constPrefixMCircuit_ascent_pinned_of_witness`) — Universal Discrete-Log Pinning**:
if `e ≥ 3`, `∀ i, e ≤ C.b i`, `r₀ < 2 ^ (e - 2)`, and `(m₀ * 3 ^ r₀) % 2 ^ e = 1`, then for EVERY
`i : Fin m`:
`C.a i % 2 ^ (e - 2) = r₀`, `r₀ ≤ C.a i`, and `m * r₀ ≤ ∑ i : Fin m, C.a i`! -/
theorem constPrefixMCircuit_ascent_pinned_of_witness {m₀ m e r₀ : ℕ}
    (C : ConstPrefixMCircuit m₀ m) (he : 3 ≤ e) (hbe : ∀ i : Fin m, e ≤ C.b i)
    (hr₀_lt : r₀ < 2 ^ (e - 2)) (hwit : (m₀ * 3 ^ r₀) % 2 ^ e = 1) :
    (∀ i : Fin m, C.a i % 2 ^ (e - 2) = r₀ ∧ r₀ ≤ C.a i) ∧
    m * r₀ ≤ ∑ i : Fin m, C.a i := by
  have i0 : Fin m := ⟨0, C.hm⟩
  have hodd : Odd m₀ := (constPrefixMCircuit_order_dvd C i0).2.1
  have h2e_ge8 : 8 ≤ 2 ^ e := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have h1_le_wit : 1 ≤ m₀ * 3 ^ r₀ :=
    Nat.mul_le_mul (show 1 ≤ m₀ by have := C.hm₀; omega) (Nat.one_le_pow r₀ 3 (by decide))
  have hdvd_wit : 2 ^ e ∣ (m₀ * 3 ^ r₀ - 1) := by
    refine Nat.dvd_of_mod_eq_zero ?_
    have hdiv := Nat.div_add_mod (m₀ * 3 ^ r₀) (2 ^ e)
    rw [hwit] at hdiv
    have hsub : m₀ * 3 ^ r₀ - 1 = 2 ^ e * (m₀ * 3 ^ r₀ / 2 ^ e) := by omega
    rw [hsub]
    exact Nat.mul_mod_right _ _
  have hpin : ∀ i : Fin m, C.a i % 2 ^ (e - 2) = r₀ ∧ r₀ ≤ C.a i := by
    intro i
    have hdvd_i : 2 ^ e ∣ (m₀ * 3 ^ C.a i - 1) :=
      dvd_trans (Nat.pow_dvd_pow 2 (hbe i)) ⟨_, C.hlink i⟩
    have hmod := (mod_two_pow_eq_of_two_pow_dvd_mul_three_pow hodd he hdvd_i hdvd_wit).1
    rw [Nat.mod_eq_of_lt hr₀_lt] at hmod
    have hle : r₀ ≤ C.a i := by rw [← hmod]; exact Nat.mod_le _ _
    exact ⟨hmod, hle⟩
  have hsum : m * r₀ ≤ ∑ i : Fin m, C.a i := by
    calc m * r₀ = ∑ _i : Fin m, r₀ := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i : Fin m, C.a i := Finset.sum_le_sum fun i _ => (hpin i).2
  exact ⟨hpin, hsum⟩

/-- Helper: `m₀ ≥ 9 → ∀ i, 4 ≤ C.b i` and `m₀ ≥ 17 → ∀ i, 5 ≤ C.b i`. -/
private theorem constPrefixMCircuit_b_ge_four {m₀ m : ℕ} (hm9 : 9 ≤ m₀)
    (C : ConstPrefixMCircuit m₀ m) (i : Fin m) : 4 ≤ C.b i := by
  have hle := (constPrefixMCircuit_order_dvd C i).2.2.2.2.2
  by_contra hlt
  have hb : C.b i < 4 := by omega
  have hpow : 2 ^ C.b i ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem constPrefixMCircuit_b_ge_five {m₀ m : ℕ} (hm17 : 17 ≤ m₀)
    (C : ConstPrefixMCircuit m₀ m) (i : Fin m) : 5 ≤ C.b i := by
  have hle := (constPrefixMCircuit_order_dvd C i).2.2.2.2.2
  by_contra hlt
  have hb : C.b i < 5 := by omega
  have hpow : 2 ^ C.b i ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Theorem 2.6 (`constPrefixMCircuit_mod16_mod48_pinning`) — Exact Mod-`16` & Mod-`48`
Pinning for ALL Constant-Prefix `m`-Circuits (`m₀ ≥ 9`)**:
1. `m₀ % 16 ∈ {1, 3, 9, 11}` (all other residues mod `16` are IMPOSSIBLE!).
2. Exact pinning of `C.a i % 4` (`∀ i : Fin m`):
   - `m₀ % 16 = 1  → C.a i % 4 = 0` (in particular **`m₀ % 48 = 17 → 4 ∣ C.a i`**!),
   - `m₀ % 16 = 11 → C.a i % 4 = 1` (in particular **`m₀ % 48 = 43 → C.a i % 4 = 1`**!),
   - `m₀ % 16 = 9  → C.a i % 4 = 2` (in particular **`m₀ % 48 = 41 → C.a i % 4 = 2`**!),
   - `m₀ % 16 = 3  → C.a i % 4 = 3` (in particular **`m₀ % 48 = 19 → C.a i % 4 = 3`**!). -/
theorem constPrefixMCircuit_mod16_mod48_pinning {m₀ m : ℕ} (hm9 : 9 ≤ m₀)
    (C : ConstPrefixMCircuit m₀ m) (i : Fin m) :
    (m₀ % 16 = 1 ∨ m₀ % 16 = 3 ∨ m₀ % 16 = 9 ∨ m₀ % 16 = 11) ∧
    (m₀ % 16 = 1 → C.a i % 4 = 0) ∧
    (m₀ % 16 = 11 → C.a i % 4 = 1) ∧
    (m₀ % 16 = 9 → C.a i % 4 = 2) ∧
    (m₀ % 16 = 3 → C.a i % 4 = 3) ∧
    (m₀ % 48 = 17 → 4 ∣ C.a i) ∧
    (m₀ % 48 = 41 → C.a i % 4 = 2) ∧
    (m₀ % 48 = 19 → C.a i % 4 = 3) ∧
    (m₀ % 48 = 43 → C.a i % 4 = 1) := by
  have hb4 := constPrefixMCircuit_b_ge_four hm9 C i
  have h16 : 16 ∣ (m₀ * 3 ^ C.a i - 1) :=
    dvd_trans (show 2 ^ 4 ∣ 2 ^ C.b i from Nat.pow_dvd_pow 2 hb4) ⟨_, C.hlink i⟩
  have h1le : 1 ≤ m₀ * 3 ^ C.a i :=
    Nat.mul_le_mul (show 1 ≤ m₀ by omega) (Nat.one_le_pow (C.a i) 3 (by decide))
  have hmod16 : (m₀ * 3 ^ C.a i) % 16 = 1 := by
    rcases h16 with ⟨q, hq⟩
    have : m₀ * 3 ^ C.a i = 16 * q + 1 := by omega
    rw [this]; omega
  -- `3 ^ (C.a i) % 16 = 3 ^ (C.a i % 4) % 16` since `3 ^ 4 % 16 = 1`
  have h3pow : 3 ^ C.a i % 16 = 3 ^ (C.a i % 4) % 16 := by
    have hdiv := (Nat.div_add_mod (C.a i) 4).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    rw [Nat.mul_mod, pow_mod_eq_one_mul (by decide : 3 ^ 4 % 16 = 1) (by decide), one_mul,
        Nat.mod_mod]
  rw [Nat.mul_mod, h3pow] at hmod16
  set r := m₀ % 16
  set t := C.a i % 4
  have hr_lt : r < 16 := Nat.mod_lt m₀ (by decide)
  have ht_lt : t < 4 := Nat.mod_lt (C.a i) (by decide)
  have hcheck :
      (r = 1 ∨ r = 3 ∨ r = 9 ∨ r = 11) ∧
      (r = 1 → t = 0) ∧ (r = 11 → t = 1) ∧ (r = 9 → t = 2) ∧ (r = 3 → t = 3) := by
    interval_cases r <;> interval_cases t <;> first | (norm_num at hmod16; done) | norm_num
  refine ⟨hcheck.1, hcheck.2.1, hcheck.2.2.1, hcheck.2.2.2.1, hcheck.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · intro h48
    have hr1 : r = 1 := by omega
    exact Nat.dvd_of_mod_eq_zero (hcheck.2.1 hr1)
  · intro h48; exact hcheck.2.2.2.1 (by omega)
  · intro h48; exact hcheck.2.2.2.2 (by omega)
  · intro h48; exact hcheck.2.2.1 (by omega)

/-- **Theorem 2.7 (`constPrefixMCircuit_mod32_mod96_pinning`) — Exact Mod-`32` & Mod-`96`
Pinning for ALL Constant-Prefix `m`-Circuits (`m₀ ≥ 17`)**:
uniquely pins `C.a i % 8` for all 8 surviving residue classes mod `32` (equivalently all 8
classes `{17, 19, 41, 43, 65, 67, 89, 91} (mod 96)` in `{17, 19} (mod 24)`!). -/
theorem constPrefixMCircuit_mod32_mod96_pinning {m₀ m : ℕ} (hm17 : 17 ≤ m₀)
    (C : ConstPrefixMCircuit m₀ m) (i : Fin m) :
    (m₀ % 32 = 1 → C.a i % 8 = 0) ∧
    (m₀ % 32 = 11 → C.a i % 8 = 1) ∧
    (m₀ % 32 = 25 → C.a i % 8 = 2) ∧
    (m₀ % 32 = 19 → C.a i % 8 = 3) ∧
    (m₀ % 32 = 17 → C.a i % 8 = 4) ∧
    (m₀ % 32 = 27 → C.a i % 8 = 5) ∧
    (m₀ % 32 = 9 → C.a i % 8 = 6) ∧
    (m₀ % 32 = 3 → C.a i % 8 = 7) := by
  have hb5 := constPrefixMCircuit_b_ge_five hm17 C i
  have h32 : 32 ∣ (m₀ * 3 ^ C.a i - 1) :=
    dvd_trans (show 2 ^ 5 ∣ 2 ^ C.b i from Nat.pow_dvd_pow 2 hb5) ⟨_, C.hlink i⟩
  have h1le : 1 ≤ m₀ * 3 ^ C.a i :=
    Nat.mul_le_mul (show 1 ≤ m₀ by omega) (Nat.one_le_pow (C.a i) 3 (by decide))
  have hmod32 : (m₀ * 3 ^ C.a i) % 32 = 1 := by
    rcases h32 with ⟨q, hq⟩
    have : m₀ * 3 ^ C.a i = 32 * q + 1 := by omega
    rw [this]; omega
  have h3pow : 3 ^ C.a i % 32 = 3 ^ (C.a i % 8) % 32 := by
    have hdiv := (Nat.div_add_mod (C.a i) 8).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    rw [Nat.mul_mod, pow_mod_eq_one_mul (by decide : 3 ^ 8 % 32 = 1) (by decide), one_mul,
        Nat.mod_mod]
  rw [Nat.mul_mod, h3pow] at hmod32
  set r := m₀ % 32
  set t := C.a i % 8
  have ht_lt : t < 8 := Nat.mod_lt (C.a i) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hr <;> rw [hr] at hmod32 <;>
    interval_cases t <;> first | (norm_num at hmod32; done) | norm_num

/-- Fast exact `orderOf (2 : ZMod m₀) = L` verifier via checking `2^L = 1` and `2^d ≠ 1` for
all proper divisors `d ∣ L` (`d < L`). -/
private theorem orderOf_two_zmod_eq {m₀ L : ℕ} (hL : 0 < L)
    (h1 : powModFuel 16 2 L m₀ = 1) (hm₀ : 2 ≤ m₀) (hLlt : L < 2 ^ 16)
    (hmin : ∀ d ∈ (List.range L).filter (fun d => d != 0 && L % d == 0),
      powModFuel 16 2 d m₀ != 1) :
    orderOf (2 : ZMod m₀) = L := by
  have : NeZero m₀ := ⟨by omega⟩
  have h2L_nat : 2 ^ L % m₀ = 1 := by rw [← powModFuel_eq hLlt]; exact h1
  have h2L : (2 : ZMod m₀) ^ L = 1 := by
    have hsub : m₀ ∣ (2 ^ L - 1) := by
      refine Nat.dvd_of_mod_eq_zero ?_
      have hdiv := Nat.div_add_mod (2 ^ L) m₀
      rw [h2L_nat] at hdiv
      have hge1 : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
      have : 2 ^ L - 1 = m₀ * (2 ^ L / m₀) := by omega
      rw [this]; exact Nat.mul_mod_right _ _
    have hz : ((2 ^ L - 1 : ℕ) : ZMod m₀) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hsub
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hdvd : orderOf (2 : ZMod m₀) ∣ L := orderOf_dvd_of_pow_eq_one h2L
  have hpos : 0 < orderOf (2 : ZMod m₀) :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hdvd; omega
  have hle : orderOf (2 : ZMod m₀) ≤ L := Nat.le_of_dvd hL hdvd
  by_contra hne
  have hlt : orderOf (2 : ZMod m₀) < L := by omega
  set d := orderOf (2 : ZMod m₀)
  have hmem : d ∈ (List.range L).filter (fun d => d != 0 && L % d == 0) := by
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨hlt, by omega, Nat.mod_eq_zero_of_dvd hdvd⟩
  have hne1 : powModFuel 16 2 d m₀ ≠ 1 := by
    have h := hmin d hmem
    simpa [bne_iff_ne] using h
  have hd_eq : 2 ^ d % m₀ = 1 := by
    have h2d : (2 : ZMod m₀) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod m₀)
    have h2d' : ((2 ^ d : ℕ) : ZMod m₀) = ((1 : ℕ) : ZMod m₀) := by push_cast; exact h2d
    have hmod := (ZMod.natCast_eq_natCast_iff' (2 ^ d) 1 m₀).mp h2d'
    rw [Nat.mod_eq_of_lt (by omega : 1 < m₀)] at hmod
    exact hmod
  rw [powModFuel_eq (by omega)] at hne1
  exact hne1 hd_eq

/-- Fast witness verification `(m₀ * a^r₀) % M = 1` via 4×16-bit limb decomposition
(recursion depth `≤ 16`, handles all `r₀ < 2^64` in milliseconds without reducing `a^r₀`!). -/
private theorem mul_pow_mod_eq_one_of_limbs16 {a m₀ r₀ M : ℕ}
    (hr : r₀ < 2 ^ 64)
    (hchk :
      let d0 := r₀ % 2 ^ 16
      let d1 := (r₀ / 2 ^ 16) % 2 ^ 16
      let d2 := (r₀ / 2 ^ 32) % 2 ^ 16
      let d3 := r₀ / 2 ^ 48
      let a0 := a % M
      let a1 := sqIter 16 a0 M
      let a2 := sqIter 16 a1 M
      let a3 := sqIter 16 a2 M
      let p0 := powModFuel 16 a0 d0 M
      let p1 := powModFuel 16 a1 d1 M
      let p2 := powModFuel 16 a2 d2 M
      let p3 := powModFuel 16 a3 d3 M
      (m₀ * (((p0 * p1) % M * ((p2 * p3) % M)) % M)) % M = 1) :
    (m₀ * a ^ r₀) % M = 1 := by
  dsimp only at hchk
  have hd0 : r₀ % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hd1 : (r₀ / 2 ^ 16) % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hd2 : (r₀ / 2 ^ 32) % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hd3 : r₀ / 2 ^ 48 < 2 ^ 16 := by omega
  have ha1 : sqIter 16 (a % M) M = a ^ (2 ^ 16) % M := by
    rw [sqIter_eq, ← Nat.pow_mod]
  have ha2 : sqIter 16 (sqIter 16 (a % M) M) M = a ^ (2 ^ 32) % M := by
    rw [ha1, sqIter_eq, ← Nat.pow_mod, ← pow_mul, show 2 ^ 16 * 2 ^ 16 = 2 ^ 32 by norm_num]
  have ha3 : sqIter 16 (sqIter 16 (sqIter 16 (a % M) M) M) M = a ^ (2 ^ 48) % M := by
    rw [ha2, sqIter_eq, ← Nat.pow_mod, ← pow_mul, show 2 ^ 32 * 2 ^ 16 = 2 ^ 48 by norm_num]
  rw [ha3, ha2, ha1,
      powModFuel_eq hd0, powModFuel_eq hd1, powModFuel_eq hd2, powModFuel_eq hd3] at hchk
  have hp0 : (a % M) ^ (r₀ % 2 ^ 16) % M = a ^ (r₀ % 2 ^ 16) % M := (Nat.pow_mod a _ M).symm
  have hp1 : (a ^ 2 ^ 16 % M) ^ ((r₀ / 2 ^ 16) % 2 ^ 16) % M =
      a ^ (2 ^ 16 * ((r₀ / 2 ^ 16) % 2 ^ 16)) % M := by rw [← Nat.pow_mod, ← pow_mul]
  have hp2 : (a ^ 2 ^ 32 % M) ^ ((r₀ / 2 ^ 32) % 2 ^ 16) % M =
      a ^ (2 ^ 32 * ((r₀ / 2 ^ 32) % 2 ^ 16)) % M := by rw [← Nat.pow_mod, ← pow_mul]
  have hp3 : (a ^ 2 ^ 48 % M) ^ (r₀ / 2 ^ 48) % M =
      a ^ (2 ^ 48 * (r₀ / 2 ^ 48)) % M := by rw [← Nat.pow_mod, ← pow_mul]
  rw [hp0, hp1, hp2, hp3] at hchk
  have h12 : (a ^ (r₀ % 2 ^ 16) % M * (a ^ (2 ^ 16 * ((r₀ / 2 ^ 16) % 2 ^ 16)) % M)) % M =
      a ^ (r₀ % 2 ^ 16 + 2 ^ 16 * ((r₀ / 2 ^ 16) % 2 ^ 16)) % M := by
    rw [← Nat.mul_mod, ← pow_add]
  have h34 : (a ^ (2 ^ 32 * ((r₀ / 2 ^ 32) % 2 ^ 16)) % M * (a ^ (2 ^ 48 * (r₀ / 2 ^ 48)) % M)) % M =
      a ^ (2 ^ 32 * ((r₀ / 2 ^ 32) % 2 ^ 16) + 2 ^ 48 * (r₀ / 2 ^ 48)) % M := by
    rw [← Nat.mul_mod, ← pow_add]
  rw [h12, h34, ← Nat.mul_mod, ← pow_add] at hchk
  have hre : r₀ % 2 ^ 16 + 2 ^ 16 * ((r₀ / 2 ^ 16) % 2 ^ 16) +
      (2 ^ 32 * ((r₀ / 2 ^ 32) % 2 ^ 16) + 2 ^ 48 * (r₀ / 2 ^ 48)) = r₀ := by omega
  rw [hre, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at hchk
  exact hchk

/-- **Theorem 2.8 (`constPrefixMCircuit_concrete_tower_locks`) — Concrete High-Order Tower Locks
for `m₀ ∈ {17, 19, 41, 43, 67}`**:
1. `m₀ = 17` (`ord_17(2) = 8`): `8 ∣ b_i`, `a_i % 64 = 12`, `12 ≤ a_i`, `12 * m ≤ ∑ a_i`;
2. `m₀ = 19` (`ord_19(2) = 18`): `18 ∣ b_i`, **`a_i % 65,536 = 62,851`**, **`62,851 ≤ a_i`**;
3. `m₀ = 41` (`ord_41(2) = 20`): `20 ∣ b_i`, **`a_i % 262,144 = 91,414`**, **`91,414 ≤ a_i`**;
4. `m₀ = 43` (`ord_43(2) = 14`): `14 ∣ b_i`, **`a_i % 4,096 = 1,377`**, **`1,377 ≤ a_i`**;
5. `m₀ = 67` (`ord_67(2) = 66`): `66 ∣ b_i`, **`a_i % 2^64 = 2,036,629,269,809,555,855`**,
   forcing **EVERY ascent length `a_i ≥ 2,036,629,269,809,555,855 > 2 × 10^{18}`** (ZERO sieves/Baker/PNT)! -/
theorem constPrefixMCircuit_concrete_tower_locks :
    (orderOf (2 : ZMod 17) = 8 ∧
      ∀ {m : ℕ} (C : ConstPrefixMCircuit 17 m) (i : Fin m),
        8 ∣ C.b i ∧ C.a i % 64 = 12 ∧ 12 ≤ C.a i) ∧
    (orderOf (2 : ZMod 19) = 18 ∧
      ∀ {m : ℕ} (C : ConstPrefixMCircuit 19 m) (i : Fin m),
        18 ∣ C.b i ∧ C.a i % 65536 = 62851 ∧ 62851 ≤ C.a i) ∧
    (orderOf (2 : ZMod 41) = 20 ∧
      ∀ {m : ℕ} (C : ConstPrefixMCircuit 41 m) (i : Fin m),
        20 ∣ C.b i ∧ C.a i % 262144 = 91414 ∧ 91414 ≤ C.a i) ∧
    (orderOf (2 : ZMod 43) = 14 ∧
      ∀ {m : ℕ} (C : ConstPrefixMCircuit 43 m) (i : Fin m),
        14 ∣ C.b i ∧ C.a i % 4096 = 1377 ∧ 1377 ≤ C.a i) ∧
    (orderOf (2 : ZMod 67) = 66 ∧
      ∀ {m : ℕ} (C : ConstPrefixMCircuit 67 m) (i : Fin m),
        66 ∣ C.b i ∧ C.a i % 2 ^ 64 = 2036629269809555855 ∧ 2036629269809555855 ≤ C.a i) := by
  have hord17 : orderOf (2 : ZMod 17) = 8 :=
    orderOf_two_zmod_eq (by decide) (by decide) (by decide) (by decide) (by decide)
  have hord19 : orderOf (2 : ZMod 19) = 18 :=
    orderOf_two_zmod_eq (by decide) (by decide) (by decide) (by decide) (by decide)
  have hord41 : orderOf (2 : ZMod 41) = 20 :=
    orderOf_two_zmod_eq (by decide) (by decide) (by decide) (by decide) (by decide)
  have hord43 : orderOf (2 : ZMod 43) = 14 :=
    orderOf_two_zmod_eq (by decide) (by decide) (by decide) (by decide) (by decide)
  have hord67 : orderOf (2 : ZMod 67) = 66 :=
    orderOf_two_zmod_eq (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwit17 : (17 * 3 ^ 12) % 2 ^ 8 = 1 := by
    rw [show 2 ^ 8 = 256 by norm_num]
    exact mul_pow_mod_eq_one_of_limbs16 (by decide) (by decide)
  have hwit19 : (19 * 3 ^ 62851) % 2 ^ 18 = 1 := by
    rw [show 2 ^ 18 = 262144 by norm_num]
    exact mul_pow_mod_eq_one_of_limbs16 (by decide) (by decide)
  have hwit41 : (41 * 3 ^ 91414) % 2 ^ 20 = 1 := by
    rw [show 2 ^ 20 = 1048576 by norm_num]
    exact mul_pow_mod_eq_one_of_limbs16 (by decide) (by decide)
  have hwit43 : (43 * 3 ^ 1377) % 2 ^ 14 = 1 := by
    rw [show 2 ^ 14 = 16384 by norm_num]
    exact mul_pow_mod_eq_one_of_limbs16 (by decide) (by decide)
  have hwit67 : (67 * 3 ^ 2036629269809555855) % 2 ^ 66 = 1 := by
    rw [show 2 ^ 66 = 73786976294838206464 by norm_num]
    exact mul_pow_mod_eq_one_of_limbs16 (by decide) (by decide)
  refine ⟨⟨hord17, ?_⟩, ⟨hord19, ?_⟩, ⟨hord41, ?_⟩, ⟨hord43, ?_⟩, ⟨hord67, ?_⟩⟩
  · intro m C i
    have hbe : ∀ j : Fin m, 8 ≤ C.b j := fun j => by
      have := (constPrefixMCircuit_order_dvd C j).2.2.2.2.1; rw [hord17] at this; exact this
    have hdvd := (constPrefixMCircuit_order_dvd C i).2.2.1; rw [hord17] at hdvd
    have hpin := (constPrefixMCircuit_ascent_pinned_of_witness C (e := 8) (r₀ := 12)
      (by decide) hbe (by decide) hwit17).1 i
    exact ⟨hdvd, by simpa using hpin.1, hpin.2⟩
  · intro m C i
    have hbe : ∀ j : Fin m, 18 ≤ C.b j := fun j => by
      have := (constPrefixMCircuit_order_dvd C j).2.2.2.2.1; rw [hord19] at this; exact this
    have hdvd := (constPrefixMCircuit_order_dvd C i).2.2.1; rw [hord19] at hdvd
    have hpin := (constPrefixMCircuit_ascent_pinned_of_witness C (e := 18) (r₀ := 62851)
      (by decide) hbe (by decide) hwit19).1 i
    exact ⟨hdvd, by simpa using hpin.1, hpin.2⟩
  · intro m C i
    have hbe : ∀ j : Fin m, 20 ≤ C.b j := fun j => by
      have := (constPrefixMCircuit_order_dvd C j).2.2.2.2.1; rw [hord41] at this; exact this
    have hdvd := (constPrefixMCircuit_order_dvd C i).2.2.1; rw [hord41] at hdvd
    have hpin := (constPrefixMCircuit_ascent_pinned_of_witness C (e := 20) (r₀ := 91414)
      (by decide) hbe (by decide) hwit41).1 i
    exact ⟨hdvd, by simpa using hpin.1, hpin.2⟩
  · intro m C i
    have hbe : ∀ j : Fin m, 14 ≤ C.b j := fun j => by
      have := (constPrefixMCircuit_order_dvd C j).2.2.2.2.1; rw [hord43] at this; exact this
    have hdvd := (constPrefixMCircuit_order_dvd C i).2.2.1; rw [hord43] at hdvd
    have hpin := (constPrefixMCircuit_ascent_pinned_of_witness C (e := 14) (r₀ := 1377)
      (by decide) hbe (by decide) hwit43).1 i
    exact ⟨hdvd, by simpa using hpin.1, hpin.2⟩
  · intro m C i
    have hbe : ∀ j : Fin m, 66 ≤ C.b j := fun j => by
      have := (constPrefixMCircuit_order_dvd C j).2.2.2.2.1; rw [hord67] at this; exact this
    have hdvd := (constPrefixMCircuit_order_dvd C i).2.2.1; rw [hord67] at hdvd
    have hpin := (constPrefixMCircuit_ascent_pinned_of_witness C (e := 66)
      (r₀ := 2036629269809555855) (by decide) hbe (by decide) hwit67).1 i
    exact ⟨hdvd, by simpa using hpin.1, hpin.2⟩

end ConstantPrefixMCircuitsLifting

/-!
## §3. Universal `count101` Popcount-Drop, Exact Non-Negative Slack Conservation, & Cycle Total-Variation Law
-/

section Count101AndCarryVariation

/-- Indicator of a `101` bit-triple at positions `(j, j + 1, j + 2)` in the binary expansion of `n`. -/
def is101At (n j : ℕ) : ℕ :=
  if n.testBit j = true ∧ n.testBit (j + 1) = false ∧ n.testBit (j + 2) = true then 1 else 0

/-- Number of `101` bit-triples in the binary expansion of `n`. -/
def count101 (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (Nat.log 2 n + 1), is101At n j

/-- Non-negative carry slack `(popcount n + 1 + count101 n) - addCarriesFull 1 n`. -/
def carrySlack (n : ℕ) : ℕ :=
  (popcount n + 1 + count101 n) - addCarriesFull 1 n

private theorem testBit_eq_false_of_log_lt {n k : ℕ} (hk : Nat.log 2 n + 1 ≤ k) :
    n.testBit k = false := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hpow : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact Nat.testBit_lt_two_pow (by omega)

theorem is101At_eq_zero_of_ge {n j : ℕ} (hj : Nat.log 2 n + 1 ≤ j) : is101At n j = 0 := by
  unfold is101At
  have h := testBit_eq_false_of_log_lt (n := n) (k := j + 2) (by omega)
  simp [h]

theorem count101_eq_sum_range {n M : ℕ} (hM : Nat.log 2 n + 1 ≤ M) :
    count101 n = ∑ j ∈ Finset.range M, is101At n j := by
  unfold count101
  refine Finset.sum_subset (Finset.range_mono hM) fun j _ hnot => ?_
  rw [Finset.mem_range] at hnot
  exact is101At_eq_zero_of_ge (by omega)

theorem count101_eq_zero_iff_no101 (n : ℕ) : count101 n = 0 ↔ No101 n := by
  unfold count101 No101
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro hall j h101
    by_cases hlt : j < Nat.log 2 n + 1
    · have h0 := hall j (Finset.mem_range.mpr hlt)
      unfold is101At at h0
      simp only [h101] at h0
      exact absurd h0 (by decide)
    · have hf := testBit_eq_false_of_log_lt (n := n) (k := j + 2) (by omega)
      rw [hf] at h101
      exact absurd h101.2.2 (by decide)
  · intro hno j _
    unfold is101At
    simp only [hno j, ↓reduceIte]

private theorem testBit_two_mul_succ' (n j : ℕ) : (2 * n).testBit (j + 1) = n.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

/-- **Theorem 3.1 (`addCarryAt_le_prev_bit_add_101`) — Universal Pointwise Carry Bound**:
for EVERY `n : ℕ` and EVERY bit position `j ≥ 1`,
`(addCarryAt 1 n (j + 1)).val ≤ (n.testBit (j - 1)).toNat + (if 2 ≤ j then is101At n (j - 2) else 0)`. -/
theorem addCarryAt_le_prev_bit_add_101 (n j : ℕ) (hj : 1 ≤ j) :
    (addCarryAt 1 n (j + 1)).val ≤
      (n.testBit (j - 1)).toNat + (if 2 ≤ j then is101At n (j - 2) else 0) := by
  cases hprev : n.testBit (j - 1)
  · simp only [Bool.toNat_false, zero_add]
    have h2j : (2 * n).testBit j = false := by
      have hj_eq : j = (j - 1) + 1 := by omega
      rw [hj_eq, testBit_two_mul_succ', hprev]
    have hrec : (addCarryAt 1 n (j + 1)).val =
        ((n.testBit j).toNat + ((2 * n).testBit j).toNat + (addCarryAt 1 n j).val) / 2 := rfl
    rw [hrec, h2j, Bool.toNat_false, add_zero]
    cases hc : (addCarryAt 1 n j).val with
    | zero =>
      cases n.testBit j <;> simp
    | succ c' =>
      have hc_lt := (addCarryAt 1 n j).isLt
      have hc1 : (addCarryAt 1 n j).val = 1 := by omega
      cases hbit : n.testBit j
      · simp only [Bool.toNat_false, zero_add]; omega
      · have hj2 : 2 ≤ j := by
          by_contra hlt
          have hj1 : j = 1 := by omega
          subst hj1
          have h0 : (2 * n).testBit 0 = false := by rw [Nat.testBit_zero]; simp
          have hc1_def : (addCarryAt 1 n 1).val =
              ((n.testBit 0).toNat + ((2 * n).testBit 0).toNat + (addCarryAt 1 n 0).val) / 2 := rfl
          have h0f : n.testBit 0 = false := hprev
          rw [hc1_def, h0f, h0] at hc1
          simp [addCarryAt] at hc1
        have hprev_rec : (addCarryAt 1 n j).val =
            ((n.testBit (j - 1)).toNat + ((2 * n).testBit (j - 1)).toNat +
              (addCarryAt 1 n (j - 1)).val) / 2 := by
          have hj_eq : j = (j - 1) + 1 := by omega
          conv_lhs => rw [hj_eq]
          rfl
        have h2prev : (2 * n).testBit (j - 1) = n.testBit (j - 2) := by
          have hj_eq : j - 1 = (j - 2) + 1 := by omega
          rw [hj_eq, testBit_two_mul_succ']
        rw [hprev_rec, hprev, h2prev, Bool.toNat_false, zero_add] at hc1
        have hcprev_lt := (addCarryAt 1 n (j - 1)).isLt
        have hjm2 : n.testBit (j - 2) = true := by
          cases h : n.testBit (j - 2)
          · rw [h] at hc1; simp only [Bool.toNat_false, zero_add] at hc1; omega
          · rfl
        have hj1_eq : (j - 2) + 1 = j - 1 := by omega
        have hj2_eq : (j - 2) + 2 = j := by omega
        have his101 : is101At n (j - 2) = 1 := by
          unfold is101At
          have hcond : n.testBit (j - 2) = true ∧ n.testBit ((j - 2) + 1) = false ∧
              n.testBit ((j - 2) + 2) = true :=
            ⟨hjm2, by rw [hj1_eq]; exact hprev, by rw [hj2_eq]; exact hbit⟩
          simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte]
        simp only [hj2, ↓reduceIte, his101, Bool.toNat_true]
        omega
  · have := (addCarryAt 1 n (j + 1)).isLt
    simp only [Bool.toNat_true]
    omega

/-- **Theorem 3.2 (`popcount_le_syracuseStep_add_count101`) — Universal `count101` Popcount-Drop
Law & Exact Non-Negative Increment Decomposition**:
for EVERY `n : ℕ`:
1. `addCarriesFull 1 n ≤ popcount n + 1 + count101 n`,
2. `popcount n ≤ popcount (3 * n + 1) + count101 n`,
3. `popcount n ≤ popcount (syracuseStep n) + count101 n`,
4. Exact non-negative decomposition:
   `popcount (syracuseStep n) + count101 n = popcount n + carrySlack n`! -/
theorem popcount_le_syracuseStep_add_count101 (n : ℕ) :
    addCarriesFull 1 n ≤ popcount n + 1 + count101 n ∧
    popcount n ≤ popcount (3 * n + 1) + count101 n ∧
    popcount n ≤ popcount (syracuseStep n) + count101 n ∧
    popcount (syracuseStep n) + count101 n = popcount n + carrySlack n := by
  set K := Nat.log 2 (3 * n + 1) + 1
  have hK_pos : 1 ≤ K := by omega
  have h3n_lt : 3 * n + 1 < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) (3 * n + 1)
  have hn_lt : n < 2 ^ K := by omega
  have hadd_eq : addCarriesFull 1 n = ∑ j ∈ Finset.range K, (addCarryAt 1 n (j + 1)).val := rfl
  have hadd_le : addCarriesFull 1 n ≤ popcount n + 1 + count101 n := by
    rw [hadd_eq]
    have hK_split : K = (K - 1) + 1 := by omega
    rw [hK_split, Finset.sum_range_succ']
    have h0_le : (addCarryAt 1 n 1).val ≤ 1 := by have := (addCarryAt 1 n 1).isLt; omega
    have hrest_le :
        ∑ j ∈ Finset.range (K - 1), (addCarryAt 1 n (j + 1 + 1)).val ≤
          (∑ j ∈ Finset.range (K - 1), (n.testBit j).toNat) +
            (∑ j ∈ Finset.range (K - 1), if 1 ≤ j then is101At n (j - 1) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hdom := addCarryAt_le_prev_bit_add_101 n (j + 1) (by omega)
      have hiff : (2 ≤ j + 1) ↔ (1 ≤ j) := by omega
      have hsub1 : j + 1 - 1 = j := by omega
      have hsub2 : j + 1 - 2 = j - 1 := by omega
      rw [hsub1, hsub2] at hdom
      simpa [hiff] using hdom
    have hbits_le : ∑ j ∈ Finset.range (K - 1), (n.testBit j).toNat ≤ popcount n := by
      rw [popcount_eq_sum_range hn_lt]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have h101_le : (∑ j ∈ Finset.range (K - 1), if 1 ≤ j then is101At n (j - 1) else 0) ≤
        count101 n := by
      cases hKm : K - 1 with
      | zero => simp
      | succ m =>
        rw [Finset.sum_range_succ']
        have h0 : (if 1 ≤ (0 : ℕ) then is101At n (0 - 1) else 0) = 0 := by simp
        rw [h0, add_zero]
        have hshift :
            (∑ j ∈ Finset.range m, if 1 ≤ j + 1 then is101At n (j + 1 - 1) else 0) =
              ∑ j ∈ Finset.range m, is101At n j := by
          refine Finset.sum_congr rfl fun j _ => by simp
        rw [hshift]
        set M := max m (Nat.log 2 n + 1)
        have hM_ge : Nat.log 2 n + 1 ≤ M := le_max_right _ _
        rw [count101_eq_sum_range hM_ge]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left _ _))
    omega
  have hcons := popcount_add_addCarriesFull 1 n
  dsimp only [Fin.val_one] at hcons
  have hsyr := popcount_syracuseStep n
  unfold carrySlack
  exact ⟨hadd_le, by omega, by omega, by omega⟩

/-- Infinite sharpness family `collapseNum k = (4^k - 1)/3` (`1, 5, 21, 85, ...`,
binary `1010...101₂` with `k` ones and `k - 1` occurrences of `101`). -/
def collapseNum : ℕ → ℕ
  | 0 => 0
  | k + 1 => 4 * collapseNum k + 1

private theorem collapseNum_three_mul_add_one (k : ℕ) :
    3 * collapseNum k + 1 = 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    unfold collapseNum
    rw [pow_succ']
    omega

private theorem collapseNum_popcount (k : ℕ) : popcount (collapseNum k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold collapseNum
    rw [show 4 * collapseNum k + 1 = 2 * (2 * collapseNum k) + 1 by ring,
        popcount_two_mul_add_one, popcount_two_mul, ih]

private theorem testBit_collapseNum (k j : ℕ) :
    (collapseNum k).testBit j = decide (j % 2 = 0 ∧ j < 2 * k) := by
  induction k generalizing j with
  | zero => simp [collapseNum]
  | succ k ih =>
    unfold collapseNum
    rcases j with _ | _ | j
    · simp [Nat.testBit_zero]; omega
    · rw [Nat.testBit_succ]
      have hdiv : (4 * collapseNum k + 1) / 2 = 2 * collapseNum k := by omega
      rw [hdiv, Nat.testBit_zero]; simp
    · rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (4 * collapseNum k + 1) / 2 / 2 = collapseNum k := by omega
      rw [hdiv, ih j]
      simp only [decide_eq_decide]
      omega

private theorem collapseNum_count101 (k : ℕ) : count101 (collapseNum (k + 1)) = k := by
  have hlog : Nat.log 2 (collapseNum (k + 1)) + 1 ≤ 2 * k + 2 := by
    refine Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by unfold collapseNum; omega) ?_)
    have h3 := collapseNum_three_mul_add_one (k + 1)
    have h4 : 4 ^ (k + 1) = 2 ^ (2 * k + 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    omega
  rw [count101_eq_sum_range hlog]
  have hsum_even : ∀ m : ℕ,
      (∑ j ∈ Finset.range (2 * m), is101At (collapseNum (k + 1)) j) = min m k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih]
      have h2m : is101At (collapseNum (k + 1)) (2 * m) = if m < k then 1 else 0 := by
        unfold is101At
        rw [testBit_collapseNum, testBit_collapseNum, testBit_collapseNum]
        by_cases hmk : m < k
        · have h1 : (2 * m) % 2 = 0 ∧ 2 * m < 2 * (k + 1) := by omega
          have h2 : ¬ ((2 * m + 1) % 2 = 0 ∧ 2 * m + 1 < 2 * (k + 1)) := by omega
          have h3 : (2 * m + 2) % 2 = 0 ∧ 2 * m + 2 < 2 * (k + 1) := by omega
          simp only [hmk, ↓reduceIte, h1, h2, h3, decide_true, decide_false, and_self]
        · have h3 : ¬ ((2 * m + 2) % 2 = 0 ∧ 2 * m + 2 < 2 * (k + 1)) := by omega
          simp only [hmk, ↓reduceIte, h3, decide_false, Bool.false_eq_true, and_false]
      have h2m1 : is101At (collapseNum (k + 1)) (2 * m + 1) = 0 := by
        unfold is101At
        rw [testBit_collapseNum]
        have h1 : ¬ ((2 * m + 1) % 2 = 0 ∧ 2 * m + 1 < 2 * (k + 1)) := by omega
        simp only [h1, decide_false, Bool.false_eq_true, false_and, ↓reduceIte]
      rw [h2m, h2m1, add_zero]
      split_ifs <;> omega
  have h := hsum_even (k + 1)
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, min_eq_right (Nat.le_succ k)] at h
  exact h

/-- **Theorem 3.3 (`popcount_drop_sharpness_and_minus_falsification`) — Infinite Exact Sharpness
on `collapseNum k` & Explicit `3x - 1` Falsification on BOTH Nontrivial Cycles**:
1. For EVERY `k ≥ 1`, `collapseNum k = (4^k - 1)/3` achieves EXACT EQUALITY
   `popcount (collapseNum k) = popcount (syracuseStep (collapseNum k)) + count101 (collapseNum k)`
   (with `popcount = k`, `syracuseStep = 1`, `count101 = k - 1 → ∞`!).
2. On `3x - 1`, the inequality `popcount n ≤ popcount (syrMinusStep n) + count101 n` FAILS on
   BOTH nontrivial `3x - 1` cycles: at `7 → 5` in `{5, 7}`, AND at `55 → 41` and `91 → 17`
   in `{17, 25, 37, 55, 41, 61, 91}`! -/
theorem popcount_drop_sharpness_and_minus_falsification :
    (∀ k ≥ 1,
      syracuseStep (collapseNum k) = 1 ∧
      popcount (collapseNum k) = k ∧
      count101 (collapseNum k) = k - 1 ∧
      popcount (collapseNum k) = popcount (syracuseStep (collapseNum k)) + count101 (collapseNum k)) ∧
    (popcount (syrMinusStep 7) + count101 7 < popcount 7 ∧
     popcount (syrMinusStep 55) + count101 55 < popcount 55 ∧
     popcount (syrMinusStep 91) + count101 91 < popcount 91) := by
  refine ⟨?_, by decide⟩
  intro k hk
  rcases k with _ | k
  · omega
  have h3 := collapseNum_three_mul_add_one (k + 1)
  have hstrip_pow2 : ∀ t : ℕ, stripTwos (2 ^ t) = 1 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      have hne : 2 * 2 ^ t ≠ 0 := (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))).ne'
      rw [pow_succ', stripTwos_even hne (Nat.mul_mod_right 2 _),
          Nat.mul_div_cancel_left _ (by decide), ih]
  have hsyr : syracuseStep (collapseNum (k + 1)) = 1 := by
    dsimp only [syracuseStep]
    rw [h3, show (4 : ℕ) ^ (k + 1) = 2 ^ (2 * (k + 1)) by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]]
    exact hstrip_pow2 (2 * (k + 1))
  have hpop := collapseNum_popcount (k + 1)
  have h101 := collapseNum_count101 k
  have hpop1 : popcount 1 = 1 := by decide
  refine ⟨hsyr, hpop, by omega, ?_⟩
  rw [hsyr, hpop, hpop1, h101]
  omega

/-- **Theorem 3.4 (`syracuse_cycle_slack_conservation_and_total_variation`) — Universal All-`K`
Cycle Slack Conservation, Popcount Total-Variation Law, & Non-Zero `101` Count**:
for EVERY `3x + 1` Syracuse `K`-cycle (`syracuseIter K n₀ = n₀`):
1. Exact Cycle Slack Conservation:
   `∑ j ∈ Finset.range K, carrySlack (syracuseIter j n₀) = ∑ j ∈ Finset.range K, count101 (syracuseIter j n₀)`,
2. Universal All-`K` Popcount Total-Variation Law:
   `∑ j ∈ Finset.range K, Int.natAbs ((popcount (syracuseIter (j + 1) n₀) : ℤ) - (popcount (syracuseIter j n₀) : ℤ)) ≤ 2 * ∑ j ∈ Finset.range K, count101 (syracuseIter j n₀)`,
3. For every NONTRIVIAL cycle (`1 < n₀`, `Odd n₀`, `1 ≤ K`):
   `1 ≤ ∑ j ∈ Finset.range K, count101 (syracuseIter j n₀)`! -/
theorem syracuse_cycle_slack_conservation_and_total_variation {n₀ K : ℕ}
    (hcyc : syracuseIter K n₀ = n₀) :
    (∑ j ∈ Finset.range K, carrySlack (syracuseIter j n₀) =
      ∑ j ∈ Finset.range K, count101 (syracuseIter j n₀)) ∧
    (∑ j ∈ Finset.range K,
        Int.natAbs ((popcount (syracuseIter (j + 1) n₀) : ℤ) -
          (popcount (syracuseIter j n₀) : ℤ)) ≤
      2 * ∑ j ∈ Finset.range K, count101 (syracuseIter j n₀)) ∧
    (Odd n₀ → 1 < n₀ → 1 ≤ K →
      1 ≤ ∑ j ∈ Finset.range K, count101 (syracuseIter j n₀)) := by
  have htel :
      ∑ j ∈ Finset.range K, popcount (syracuseIter (j + 1) n₀) =
        ∑ j ∈ Finset.range K, popcount (syracuseIter j n₀) := by
    have h1 := Finset.sum_range_succ (fun j => popcount (syracuseIter j n₀)) K
    have h2 := Finset.sum_range_succ' (fun j => popcount (syracuseIter j n₀)) K
    rw [hcyc] at h1
    rw [syracuseIter_zero] at h2
    omega
  -- 1. Exact cycle slack conservation
  have hslack :
      ∑ j ∈ Finset.range K, carrySlack (syracuseIter j n₀) =
        ∑ j ∈ Finset.range K, count101 (syracuseIter j n₀) := by
    have hstep : ∀ j : ℕ,
        popcount (syracuseIter (j + 1) n₀) + count101 (syracuseIter j n₀) =
          popcount (syracuseIter j n₀) + carrySlack (syracuseIter j n₀) := by
      intro j
      rw [syracuseIter_succ']
      exact (popcount_le_syracuseStep_add_count101 (syracuseIter j n₀)).2.2.2
    have hsum := Finset.sum_congr (s₁ := Finset.range K) rfl fun j _ => hstep j
    simp only [Finset.sum_add_distrib] at hsum
    omega
  -- 2. Universal total-variation law
  have htv :
      ∑ j ∈ Finset.range K,
          Int.natAbs ((popcount (syracuseIter (j + 1) n₀) : ℤ) -
            (popcount (syracuseIter j n₀) : ℤ)) ≤
        2 * ∑ j ∈ Finset.range K, count101 (syracuseIter j n₀) := by
    have hstep_le : ∀ j : ℕ,
        Int.natAbs ((popcount (syracuseIter (j + 1) n₀) : ℤ) -
          (popcount (syracuseIter j n₀) : ℤ)) ≤
        carrySlack (syracuseIter j n₀) + count101 (syracuseIter j n₀) := by
      intro j
      have hdecomp := (popcount_le_syracuseStep_add_count101 (syracuseIter j n₀)).2.2.2
      rw [← syracuseIter_succ'] at hdecomp
      set p1 := popcount (syracuseIter (j + 1) n₀)
      set p0 := popcount (syracuseIter j n₀)
      set sl := carrySlack (syracuseIter j n₀)
      set c := count101 (syracuseIter j n₀)
      have hdiff : (p1 : ℤ) - (p0 : ℤ) = (sl : ℤ) - (c : ℤ) := by omega
      rw [hdiff]
      rcases Int.natAbs_eq ((sl : ℤ) - (c : ℤ)) with h | h <;> omega
    calc ∑ j ∈ Finset.range K,
            Int.natAbs ((popcount (syracuseIter (j + 1) n₀) : ℤ) -
              (popcount (syracuseIter j n₀) : ℤ))
        ≤ ∑ j ∈ Finset.range K,
            (carrySlack (syracuseIter j n₀) + count101 (syracuseIter j n₀)) :=
          Finset.sum_le_sum fun j _ => hstep_le j
      _ = (∑ j ∈ Finset.range K, carrySlack (syracuseIter j n₀)) +
            (∑ j ∈ Finset.range K, count101 (syracuseIter j n₀)) := Finset.sum_add_distrib
      _ = 2 * ∑ j ∈ Finset.range K, count101 (syracuseIter j n₀) := by rw [hslack]; ring
  -- 3. Positive total `count101` on every nontrivial cycle
  have hpos : Odd n₀ → 1 < n₀ → 1 ≤ K →
      1 ≤ ∑ j ∈ Finset.range K, count101 (syracuseIter j n₀) := by
    intro hodd hgt hK1
    by_contra h0
    have hzero : ∑ j ∈ Finset.range K, count101 (syracuseIter j n₀) = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hzero
    have hall_no101 : ∀ j : ℕ, No101 (syracuseIter j n₀) := by
      intro j
      have hmod : syracuseIter j n₀ = syracuseIter (j % K) n₀ := by
        have hper : ∀ q r : ℕ, syracuseIter (K * q + r) n₀ = syracuseIter r n₀ := by
          intro q r
          induction q with
          | zero => simp
          | succ q ih =>
            have hadd : K * (q + 1) + r = (K * q + r) + K := by ring
            rw [hadd]
            have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
            dsimp only [syracuseIter]
            rw [Function.iterate_add_apply, hcyc']
            exact ih
        conv_lhs => rw [← Nat.div_add_mod j K]
        exact hper (j / K) (j % K)
      rw [hmod]
      exact (count101_eq_zero_iff_no101 _).mp
        (hzero (j % K) (Finset.mem_range.mpr (Nat.mod_lt j (by omega))))
    exact no_nontrivial_101_free_cycle hgt hodd hK1 hcyc hall_no101
  exact ⟨hslack, htv, hpos⟩

end Count101AndCarryVariation

/-!
## §4. Master Capstone
-/

/-- **Master Capstone (`unimodal_mod48_lifting_and_carry_variation_master`)**:
bundles all three zero-sieve, zero-Baker, zero-PNT, all-period (`∀ K ≥ 1`, `∀ m ≥ 1`)
Phase 25 Pillar 2 Wave 2 theorems and their explicit `3x - 1` / `ℤ_{(2)}` falsification contrasts. -/
theorem unimodal_mod48_lifting_and_carry_variation_master :
    -- 1. All `(a^r, b^s)` (`2 ≤ a < b`), `(1^r, 2^s)` (`r ≤ 15`), `(1^r, 3^s)` (`r ≤ 10`),
    --    `(1^r, 4^s)` (`r ≤ 10`), ALL `s ≥ 1`
    (∀ a b r s, 2 ≤ a → IsEmpty (UnimodalSyracuseCycle a b r s)) ∧
    (∀ r ≤ 15, ∀ s, IsEmpty (UnimodalSyracuseCycle 1 2 r s)) ∧
    (∀ r ≤ 10, ∀ s, IsEmpty (UnimodalSyracuseCycle 1 3 r s)) ∧
    (∀ r ≤ 10, ∀ s, IsEmpty (UnimodalSyracuseCycle 1 4 r s)) ∧
    -- 2. Universal `2^{ord_{m₀}(2) - 2}` ascent-congruence lock + concrete `m₀ ∈ {17, 19, 41, 43, 67}` tower
    (∀ m₀ m, 5 ≤ m₀ → ∀ C : ConstPrefixMCircuit m₀ m, ∀ i j : Fin m,
      C.a i % 2 ^ (orderOf (2 : ZMod m₀) - 2) = C.a j % 2 ^ (orderOf (2 : ZMod m₀) - 2)) ∧
    (∀ m (C : ConstPrefixMCircuit 67 m) (i : Fin m),
      66 ∣ C.b i ∧ 2036629269809555855 ≤ C.a i) ∧
    -- 3. Universal `count101` popcount-drop, sharpness, and ALL-`K` cycle total-variation law
    (∀ n : ℕ, popcount n ≤ popcount (syracuseStep n) + count101 n) ∧
    (∀ n₀ K : ℕ, syracuseIter K n₀ = n₀ →
      ∑ j ∈ Finset.range K,
          Int.natAbs ((popcount (syracuseIter (j + 1) n₀) : ℤ) -
            (popcount (syracuseIter j n₀) : ℤ)) ≤
        2 * ∑ j ∈ Finset.range K, count101 (syracuseIter j n₀)) := by
  refine ⟨fun _ _ _ _ ha => no_unimodal_ge_two_cycle ha,
    fun _ hr s => no_unimodal_one_two_r_le_15 hr s,
    fun _ hr s => no_unimodal_one_three_r_le_10 hr s,
    fun _ hr s => no_unimodal_one_four_r_le_10 hr s,
    fun _ _ hm5 C i j => ((constPrefixMCircuit_ascent_congruence_lock hm5 C).2.2 i j).1,
    fun _ C i => ⟨(constPrefixMCircuit_concrete_tower_locks.2.2.2.2.2 C i).1,
      (constPrefixMCircuit_concrete_tower_locks.2.2.2.2.2 C i).2.2⟩,
    fun n => (popcount_le_syracuseStep_add_count101 n).2.2.1,
    fun _ _ hcyc => (syracuse_cycle_slack_conservation_and_total_variation hcyc).2.1⟩

end UnimodalTwoValuedMod48LiftingAndCarryVariationAllKZeroPNT

end
