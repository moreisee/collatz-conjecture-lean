module

public import Collatz.Basic
public import Collatz.Coalescence
public import Collatz.ConsecutiveCoalescenceAndPhiIntegrality
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Universal Mersenne `E^r O = O E^r` Gate Coalescence, `v_2(a+1)=1` Separation,
# Minimal `443`-AP Density (`> 38%`), & Earliest `Syr^s (2m+1, 2m+3)` Gates

Building strictly on committed `Collatz.Basic`, `Collatz.Coalescence`, and
`Collatz.ConsecutiveCoalescenceAndPhiIntegrality` (zero external assumptions, strictly standard
Lean foundations `{propext, Classical.choice, Quot.sound}`), this module formalizes:

1. **§1. Universal Mersenne `E^r O = O E^r` Coalescence Theorem (`∀ r ≥ 2, a = 2^r - 1`, `[DY1]` + `[DZ1]`)**:
   - General `axb_one_step_collision_iff_gate` & `axb_coalesce_passes_through_gate`.
   - Universal Mersenne `o = 1` identity (`mersenne_compStepPlus_coalesce` & `mersenne_compStepMinus_coalesce`)
     and `o = 2` identity (`mersenne_compStepPlus_o2_coalesce`) for ALL `r ≥ 2, m : ℕ`.
   - Unconditional `lowerNatDensity_mersenne_coalesce_ge`: `≥ (2^(r - 1) + 1) / 2^(2 * r)` (`+1`) and
     `≥ 1 / 2^(r + 1)` (`±1`) for every `r ≥ 2` (`7x+1 ≥ 5/64`, `15x+1 ≥ 9/256`).
2. **§2. Non-Mersenne `o = 1` Obstruction (`v_2(a + 1) = 1`) & `7x±1 / 15x±1` vs `5x±1 / 13x±1` (`[DY1]` + `[DX4]`)**.
3. **§3. Minimal `443`-AP Certificate (`3x+1` `> 19 / 50`) & `Syr^s (2m+1, 2m+3)` Earliest Gate (`[DY3]`)**.
4. **§4. Master Capstone (`mersenne_gate_coalescence_phase_transition_and_ap_density_master`)**.
-/

@[expose] public section

open scoped Classical
open ConsecutiveCoalescenceAndPhiIntegrality

namespace MersenneGateCoalescencePhaseTransitionAndAPDensity

/-!
## §1. Universal Mersenne `E^r O = O E^r` Gate Coalescence (`∀ r ≥ 2, a = 2^r - 1`)
-/

section UniversalMersenneCoalescence

/-- Compressed `a*n + 1` step on `ℕ`: `n / 2` if even, `(a * n + 1) / 2` if odd. -/
def compStepPlus (a n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (a * n + 1) / 2

/-- Compressed `a*n - 1` step on `ℕ`: `n / 2` if even, `(a * n - 1) / 2` if odd. -/
def compStepMinus (a n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (a * n - 1) / 2

/-- `compStepPlus 3` agrees definitionally with `compStep`. -/
theorem compStepPlus_three_eq : compStepPlus 3 = compStep := rfl

/-- One-step collision gate predicate `G_+ = {u, a * u + 1}` (`u` odd) for `a*x + 1`. -/
def IsPlusGate (a x y : ℕ) : Prop :=
  ∃ u : ℕ, u % 2 = 1 ∧ ((x = u ∧ y = a * u + 1) ∨ (x = a * u + 1 ∧ y = u))

/-- One-step collision gate predicate `G_- = {u, a * u - 1}` (`u` odd) for `a*x - 1`. -/
def IsMinusGate (a x y : ℕ) : Prop :=
  ∃ u : ℕ, u % 2 = 1 ∧ ((x = u ∧ y = a * u - 1) ∨ (x = a * u - 1 ∧ y = u))

private theorem odd_mul_odd_mod_two {a u : ℕ} (ha : a % 2 = 1) (hu : u % 2 = 1) :
    (a * u) % 2 = 1 := by
  rw [Nat.mul_mod, ha, hu]

private theorem isPlusGate_implies {a x y : ℕ} (ha : a % 2 = 1) (hg : IsPlusGate a x y) :
    x ≠ y ∧ compStepPlus a x = compStepPlus a y := by
  rcases hg with ⟨u, hu, hxy⟩
  have hau : (a * u) % 2 = 1 := odd_mul_odd_mod_two ha hu
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by omega, ?_⟩
    unfold compStepPlus
    simp only [hu, Nat.one_ne_zero, ↓reduceIte, show (a * x + 1) % 2 = 0 by omega]
  · refine ⟨by omega, ?_⟩
    unfold compStepPlus
    simp only [show (a * y + 1) % 2 = 0 by omega, ↓reduceIte, hu, Nat.one_ne_zero]

private theorem isMinusGate_implies {a x y : ℕ} (ha : a % 2 = 1) (hg : IsMinusGate a x y) :
    x ≠ y ∧ compStepMinus a x = compStepMinus a y := by
  rcases hg with ⟨u, hu, hxy⟩
  have hau : (a * u) % 2 = 1 := odd_mul_odd_mod_two ha hu
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by omega, ?_⟩
    unfold compStepMinus
    simp only [hu, Nat.one_ne_zero, ↓reduceIte, show (a * x - 1) % 2 = 0 by omega]
  · refine ⟨by omega, ?_⟩
    unfold compStepMinus
    simp only [show (a * y - 1) % 2 = 0 by omega, ↓reduceIte, hu, Nat.one_ne_zero]

/-- **One-Step Gate Equivalence (`axb_one_step_collision_iff_gate`, `[DY1]`)**:
For EVERY odd `a ≥ 1` and all `x, y : ℕ`:
- `x ≠ y ∧ compStepPlus a x = compStepPlus a y ↔ IsPlusGate a x y` (`{u, a * u + 1}`, `u` odd);
- `x ≠ y ∧ compStepMinus a x = compStepMinus a y ↔ IsMinusGate a x y` (`{u, a * u - 1}`, `u` odd). -/
theorem axb_one_step_collision_iff_gate {a : ℕ} (ha_odd : a % 2 = 1) (ha_pos : 1 ≤ a) (x y : ℕ) :
    (x ≠ y ∧ compStepPlus a x = compStepPlus a y ↔ IsPlusGate a x y) ∧
    (x ≠ y ∧ compStepMinus a x = compStepMinus a y ↔ IsMinusGate a x y) := by
  constructor
  · refine ⟨?_, isPlusGate_implies ha_odd⟩
    rintro ⟨hne, heq⟩
    unfold compStepPlus at heq
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy
    · simp only [hx, hy, ↓reduceIte] at heq; omega
    · have hay : (a * y) % 2 = 1 := odd_mul_odd_mod_two ha_odd hy
      simp only [hx, hy, Nat.one_ne_zero, ↓reduceIte] at heq
      exact ⟨y, hy, Or.inr ⟨by omega, rfl⟩⟩
    · have hax : (a * x) % 2 = 1 := odd_mul_odd_mod_two ha_odd hx
      simp only [hx, hy, Nat.one_ne_zero, ↓reduceIte] at heq
      exact ⟨x, hx, Or.inl ⟨rfl, by omega⟩⟩
    · have hax : (a * x) % 2 = 1 := odd_mul_odd_mod_two ha_odd hx
      have hay : (a * y) % 2 = 1 := odd_mul_odd_mod_two ha_odd hy
      simp only [hx, hy, Nat.one_ne_zero, ↓reduceIte] at heq
      have hmul : a * x = a * y := by omega
      exact absurd (Nat.eq_of_mul_eq_mul_left ha_pos hmul) hne
  · refine ⟨?_, isMinusGate_implies ha_odd⟩
    rintro ⟨hne, heq⟩
    unfold compStepMinus at heq
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy
    · simp only [hx, hy, ↓reduceIte] at heq; omega
    · have hay : (a * y) % 2 = 1 := odd_mul_odd_mod_two ha_odd hy
      simp only [hx, hy, Nat.one_ne_zero, ↓reduceIte] at heq
      exact ⟨y, hy, Or.inr ⟨by omega, rfl⟩⟩
    · have hax : (a * x) % 2 = 1 := odd_mul_odd_mod_two ha_odd hx
      simp only [hx, hy, Nat.one_ne_zero, ↓reduceIte] at heq
      exact ⟨x, hx, Or.inl ⟨rfl, by omega⟩⟩
    · have hax : (a * x) % 2 = 1 := odd_mul_odd_mod_two ha_odd hx
      have hay : (a * y) % 2 = 1 := odd_mul_odd_mod_two ha_odd hy
      simp only [hx, hy, Nat.one_ne_zero, ↓reduceIte] at heq
      have hpos_x : 1 ≤ a * x := Nat.mul_pos ha_pos (by omega)
      have hpos_y : 1 ≤ a * y := Nat.mul_pos ha_pos (by omega)
      have hmul : a * x = a * y := by omega
      exact absurd (Nat.eq_of_mul_eq_mul_left ha_pos hmul) hne

/-- **Universal Gate Passage Theorem (`axb_coalesce_passes_through_gate`)**:
Whenever distinct `x ≠ y` coalesce in `k` compressed steps of `compStepPlus a` or
`compStepMinus a` (odd `a ≥ 1`), there exists `t < k` where the iterates form a `G_±` gate
`{u, a * u ± 1}` (`u` odd). -/
theorem axb_coalesce_passes_through_gate {a : ℕ} (ha_odd : a % 2 = 1) (ha_pos : 1 ≤ a) :
    (∀ {k x y : ℕ}, x ≠ y → (compStepPlus a)^[k] x = (compStepPlus a)^[k] y →
      ∃ t < k, IsPlusGate a ((compStepPlus a)^[t] x) ((compStepPlus a)^[t] y)) ∧
    (∀ {k x y : ℕ}, x ≠ y → (compStepMinus a)^[k] x = (compStepMinus a)^[k] y →
      ∃ t < k, IsMinusGate a ((compStepMinus a)^[t] x) ((compStepMinus a)^[t] y)) := by
  refine ⟨?_, ?_⟩
  · intro k x y hne heq
    induction k with
    | zero => exact absurd heq hne
    | succ k ih =>
      by_cases hprev : (compStepPlus a)^[k] x = (compStepPlus a)^[k] y
      · rcases ih hprev with ⟨t, ht, hg⟩
        exact ⟨t, Nat.lt_succ_of_lt ht, hg⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
        exact ⟨k, Nat.lt_succ_self k,
          (axb_one_step_collision_iff_gate ha_odd ha_pos _ _).1.mp ⟨hprev, heq⟩⟩
  · intro k x y hne heq
    induction k with
    | zero => exact absurd heq hne
    | succ k ih =>
      by_cases hprev : (compStepMinus a)^[k] x = (compStepMinus a)^[k] y
      · rcases ih hprev with ⟨t, ht, hg⟩
        exact ⟨t, Nat.lt_succ_of_lt ht, hg⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
        exact ⟨k, Nat.lt_succ_self k,
          (axb_one_step_collision_iff_gate ha_odd ha_pos _ _).2.mp ⟨hprev, heq⟩⟩

private theorem compStepPlus_two_pow_mul (a k y : ℕ) :
    (compStepPlus a)^[k] (2 ^ k * y) = y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply]
    have hev : (2 * (2 ^ k * y)) % 2 = 0 := by omega
    have hstep : compStepPlus a (2 * (2 ^ k * y)) = 2 ^ k * y := by
      unfold compStepPlus; simp only [hev, ↓reduceIte]; omega
    rw [hstep, ih]

private theorem compStepMinus_two_pow_mul (a k y : ℕ) :
    (compStepMinus a)^[k] (2 ^ k * y) = y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply]
    have hev : (2 * (2 ^ k * y)) % 2 = 0 := by omega
    have hstep : compStepMinus a (2 * (2 ^ k * y)) = 2 ^ k * y := by
      unfold compStepMinus; simp only [hev, ↓reduceIte]; omega
    rw [hstep, ih]

/-- **Universal Mersenne `+1` `E^r O = O E^r` Coalescence Theorem (`∀ r ≥ 2, a = 2^r - 1`, `[DY1]`)**:
For EVERY `r ≥ 2` and EVERY `m : ℕ`, setting `a := 2^r - 1`:
`(compStepPlus a)^[r + 1]` maps BOTH `m * 2^(r + 1) + 2^r` (`E^r O`) and
`m * 2^(r + 1) + 2^r + 1` (`O E^r`) identically to `2^(r - 1) * (2 * m + 1) - m`
(which also equals `a * m + 2^(r - 1)`). -/
theorem mersenne_compStepPlus_coalesce {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    let a := 2 ^ r - 1
    (compStepPlus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r) = 2 ^ (r - 1) * (2 * m + 1) - m ∧
    (compStepPlus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r + 1) = 2 ^ (r - 1) * (2 * m + 1) - m ∧
    2 ^ (r - 1) * (2 * m + 1) - m = a * m + 2 ^ (r - 1) := by
  intro a
  have h2r_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h2r_ge : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have h2rm1_ge : 2 ≤ 2 ^ (r - 1) := by omega
  have hm_le : m ≤ 2 ^ (r - 1) * (2 * m + 1) := by nlinarith
  have h2rZ : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have htarget : 2 ^ (r - 1) * (2 * m + 1) - m = a * m + 2 ^ (r - 1) := by
    dsimp only [a]
    zify [hm_le, show 1 ≤ 2 ^ r by omega]
    rw [h2rZ]
    ring
  have h2rp1 : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
  have hx1 : m * 2 ^ (r + 1) + 2 ^ r = 2 ^ r * (2 * m + 1) := by
    rw [h2rp1]; ring
  -- Branch 1: E^r O
  have h1 : (compStepPlus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r) = 2 ^ (r - 1) * (2 * m + 1) - m := by
    rw [Function.iterate_succ_apply', hx1, compStepPlus_two_pow_mul]
    have hodd : (2 * m + 1) % 2 = 1 := by omega
    unfold compStepPlus
    simp only [hodd, Nat.one_ne_zero, ↓reduceIte]
    have hmul : a * (2 * m + 1) + 1 = 2 * (2 ^ (r - 1) * (2 * m + 1) - m) := by
      dsimp only [a]
      zify [hm_le, show 1 ≤ 2 ^ r by omega]
      rw [h2rZ]
      ring
    rw [hmul, Nat.mul_div_right _ (by norm_num)]
  -- Branch 2: O E^r
  have h2 : (compStepPlus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r + 1) =
      2 ^ (r - 1) * (2 * m + 1) - m := by
    rw [Function.iterate_succ_apply]
    have hx2 : m * 2 ^ (r + 1) + 2 ^ r + 1 = 2 ^ r * (2 * m + 1) + 1 := by
      rw [hx1]
    have hev_base : (2 ^ r * (2 * m + 1)) % 2 = 0 := by
      rw [h2r_eq, mul_assoc]; omega
    have hodd : (m * 2 ^ (r + 1) + 2 ^ r + 1) % 2 = 1 := by
      rw [hx2]; omega
    have hstep : compStepPlus a (m * 2 ^ (r + 1) + 2 ^ r + 1) =
        2 ^ r * (2 ^ (r - 1) * (2 * m + 1) - m) := by
      unfold compStepPlus
      simp only [hodd, Nat.one_ne_zero, ↓reduceIte]
      rw [hx2]
      have hmul : a * (2 ^ r * (2 * m + 1) + 1) + 1 =
          2 * (2 ^ r * (2 ^ (r - 1) * (2 * m + 1) - m)) := by
        dsimp only [a]
        zify [hm_le, show 1 ≤ 2 ^ r by omega]
        rw [h2rZ]
        ring
      rw [hmul, Nat.mul_div_right _ (by norm_num)]
    rw [hstep, compStepPlus_two_pow_mul]
  exact ⟨h1, h2, htarget⟩

/-- **Universal Mersenne `-1` `O E^r = E^r O` Coalescence Theorem (`∀ r ≥ 2, a = 2^r - 1`, `[DY1]`)**:
For EVERY `r ≥ 2` and EVERY `m : ℕ`, setting `a := 2^r - 1`:
`(compStepMinus a)^[r + 1]` maps BOTH `m * 2^(r + 1) + 2^r - 1` (`O E^r`) and
`m * 2^(r + 1) + 2^r` (`E^r O`) identically to `a * m + 2^(r - 1) - 1`. -/
theorem mersenne_compStepMinus_coalesce {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    let a := 2 ^ r - 1
    (compStepMinus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r - 1) = a * m + 2 ^ (r - 1) - 1 ∧
    (compStepMinus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r) = a * m + 2 ^ (r - 1) - 1 := by
  intro a
  have h2r_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h2r_ge : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have h2rm1_ge : 2 ≤ 2 ^ (r - 1) := by omega
  have ha_ge : 3 ≤ a := by omega
  have hle_res : 1 ≤ a * m + 2 ^ (r - 1) := by omega
  have hle_m : 1 ≤ m * 2 ^ (r + 1) + 2 ^ r := by omega
  have hle_a : 1 ≤ a * (m * 2 ^ (r + 1) + 2 ^ r - 1) :=
    Nat.mul_pos (by omega) (by omega)
  have h2rp1 : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
  have hx1 : m * 2 ^ (r + 1) + 2 ^ r = 2 ^ r * (2 * m + 1) := by
    rw [h2rp1]; ring
  -- Branch 1: O E^r
  have h1 : (compStepMinus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r - 1) = a * m + 2 ^ (r - 1) - 1 := by
    rw [Function.iterate_succ_apply]
    have hev_base : (m * 2 ^ (r + 1) + 2 ^ r) % 2 = 0 := by
      rw [hx1, h2r_eq, mul_assoc]; omega
    have hodd : (m * 2 ^ (r + 1) + 2 ^ r - 1) % 2 = 1 := by omega
    have hstep : compStepMinus a (m * 2 ^ (r + 1) + 2 ^ r - 1) =
        2 ^ r * (a * m + 2 ^ (r - 1) - 1) := by
      unfold compStepMinus
      simp only [hodd, Nat.one_ne_zero, ↓reduceIte]
      have hmul : a * (m * 2 ^ (r + 1) + 2 ^ r - 1) - 1 =
          2 * (2 ^ r * (a * m + 2 ^ (r - 1) - 1)) := by
        zify [hle_a, hle_res]
        dsimp only [a]
        rw [Nat.cast_sub hle_m, Nat.cast_sub (show 1 ≤ 2 ^ r by omega)]
        push_cast
        have h2rZ : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
        have h2rp1Z : (2 : ℤ) ^ (r + 1) = (2 : ℤ) ^ r * 2 := by rw [pow_succ]
        rw [h2rp1Z, h2rZ]
        ring
      rw [hmul, Nat.mul_div_right _ (by norm_num)]
    rw [hstep, compStepMinus_two_pow_mul]
  -- Branch 2: E^r O
  have h2 : (compStepMinus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r) = a * m + 2 ^ (r - 1) - 1 := by
    rw [Function.iterate_succ_apply', hx1, compStepMinus_two_pow_mul]
    have hodd : (2 * m + 1) % 2 = 1 := by omega
    have hpos_a : 1 ≤ a * (2 * m + 1) := Nat.mul_pos (by omega) (by omega)
    unfold compStepMinus
    simp only [hodd, Nat.one_ne_zero, ↓reduceIte]
    have hmul : a * (2 * m + 1) - 1 = 2 * (a * m + 2 ^ (r - 1) - 1) := by
      zify [hpos_a, hle_res]
      dsimp only [a]
      rw [Nat.cast_sub (show 1 ≤ 2 ^ r by omega)]
      push_cast
      have h2rZ : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      rw [h2rZ]
      ring
    rw [hmul, Nat.mul_div_right _ (by norm_num)]
  exact ⟨h1, h2⟩

/-- Combined universal Mersenne coalescence statement (`compStepPlus` and `compStepMinus`) for all
`r ≥ 2` and all `m : ℕ`. -/
theorem mersenne_gate_coalescence_universal {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    let a := 2 ^ r - 1
    ((compStepPlus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r) =
      (compStepPlus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r + 1)) ∧
    ((compStepMinus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r - 1) =
      (compStepMinus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r)) := by
  intro a
  have hp := mersenne_compStepPlus_coalesce hr m
  have hm := mersenne_compStepMinus_coalesce hr m
  exact ⟨hp.1.trans hp.2.1.symm, hm.1.trans hm.2.symm⟩

/-- **Second Universal Mersenne `o = 2` Coalescence Family (`[DZ1]`)**:
For EVERY `r ≥ 2` and EVERY `m : ℕ`, setting `a := 2^r - 1`:
`(compStepPlus a)^[2 * r]` maps BOTH `m * 2^(2 * r) + 2^(r - 1)` and
`m * 2^(2 * r) + 2^(r - 1) + 1` identically to `a ^ 2 * m + 2 ^ (r - 1)`! -/
theorem mersenne_compStepPlus_o2_coalesce {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    let a := 2 ^ r - 1
    (compStepPlus a)^[2 * r] (m * 2 ^ (2 * r) + 2 ^ (r - 1)) = a ^ 2 * m + 2 ^ (r - 1) ∧
    (compStepPlus a)^[2 * r] (m * 2 ^ (2 * r) + 2 ^ (r - 1) + 1) = a ^ 2 * m + 2 ^ (r - 1) := by
  intro a
  have h2r_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h2rp1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
  have h22r : 2 ^ (2 * r) = 2 ^ (r - 1) * 2 ^ (r + 1) := by
    rw [← pow_add]; congr 1; omega
  have h2r_ge : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have h2rZ : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h2rp1Z : (2 : ℤ) ^ (r + 1) = 2 * (2 : ℤ) ^ r := by rw [pow_succ']
  have h22rZ : (2 : ℤ) ^ (2 * r) = (2 : ℤ) ^ (r - 1) * (2 : ℤ) ^ (r + 1) := by
    rw [← pow_add]; congr 1; omega
  -- Branch 1: E^(r-1) O E^(r-1) O
  have h1 : (compStepPlus a)^[2 * r] (m * 2 ^ (2 * r) + 2 ^ (r - 1)) = a ^ 2 * m + 2 ^ (r - 1) := by
    have hsplit : 2 * r = 1 + ((r - 1) + (1 + (r - 1))) := by omega
    rw [show (compStepPlus a)^[2 * r] (m * 2 ^ (2 * r) + 2 ^ (r - 1)) =
        (compStepPlus a)^[1 + ((r - 1) + (1 + (r - 1)))] (m * 2 ^ (2 * r) + 2 ^ (r - 1)) by
      rw [hsplit]]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
    have hx1 : m * 2 ^ (2 * r) + 2 ^ (r - 1) = 2 ^ (r - 1) * (m * 2 ^ (r + 1) + 1) := by
      rw [h22r]; ring
    rw [hx1, compStepPlus_two_pow_mul]
    have hev_p : (m * 2 ^ (r + 1)) % 2 = 0 := by
      rw [show m * 2 ^ (r + 1) = 2 * (m * 2 ^ r) by rw [h2rp1]; ring]; omega
    have hodd1 : (m * 2 ^ (r + 1) + 1) % 2 = 1 := by omega
    have hst1 : (compStepPlus a)^[1] (m * 2 ^ (r + 1) + 1) =
        2 ^ (r - 1) * (2 * a * m + 1) := by
      rw [Function.iterate_one]; unfold compStepPlus
      simp only [hodd1, Nat.one_ne_zero, ↓reduceIte]
      have hmul : a * (m * 2 ^ (r + 1) + 1) + 1 = 2 * (2 ^ (r - 1) * (2 * a * m + 1)) := by
        dsimp only [a]
        zify [show 1 ≤ 2 ^ r by omega]
        rw [h2rp1Z, h2rZ]; ring
      rw [hmul, Nat.mul_div_right _ (by norm_num)]
    rw [hst1, compStepPlus_two_pow_mul, Function.iterate_one]
    have hodd2 : (2 * a * m + 1) % 2 = 1 := by rw [mul_assoc]; omega
    unfold compStepPlus
    simp only [hodd2, Nat.one_ne_zero, ↓reduceIte]
    have hmul2 : a * (2 * a * m + 1) + 1 = 2 * (a ^ 2 * m + 2 ^ (r - 1)) := by
      dsimp only [a]
      zify [show 1 ≤ 2 ^ r by omega]
      rw [h2rZ]; ring
    rw [hmul2, Nat.mul_div_right _ (by norm_num)]
  -- Branch 2: O E^(r-2) O E^r
  have h2 : (compStepPlus a)^[2 * r] (m * 2 ^ (2 * r) + 2 ^ (r - 1) + 1) = a ^ 2 * m + 2 ^ (r - 1) := by
    have hsplit : 2 * r = r + (1 + ((r - 2) + 1)) := by omega
    rw [show (compStepPlus a)^[2 * r] (m * 2 ^ (2 * r) + 2 ^ (r - 1) + 1) =
        (compStepPlus a)^[r + (1 + ((r - 2) + 1))] (m * 2 ^ (2 * r) + 2 ^ (r - 1) + 1) by
      rw [hsplit]]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
    have h2rm1_split : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
      conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ']
    have h2rm1Z : (2 : ℤ) ^ (r - 1) = 2 * (2 : ℤ) ^ (r - 2) := by
      conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ']
    have h22r_b : 2 ^ (2 * r) = 2 * (2 ^ (r - 2) * 2 ^ (r + 1)) := by
      rw [h22r, h2rm1_split]; ring
    have h22r_bZ : (2 : ℤ) ^ (2 * r) = 2 * ((2 : ℤ) ^ (r - 2) * (2 : ℤ) ^ (r + 1)) := by
      rw [h22rZ, h2rm1Z]; ring
    have hev0 : (m * 2 ^ (2 * r) + 2 ^ (r - 1)) % 2 = 0 := by
      rw [h22r_b, h2rm1_split, ← mul_assoc, mul_comm m 2, mul_assoc, ← mul_add]; omega
    have hodd0 : (m * 2 ^ (2 * r) + 2 ^ (r - 1) + 1) % 2 = 1 := by omega
    have hst0 : (compStepPlus a)^[1] (m * 2 ^ (2 * r) + 2 ^ (r - 1) + 1) =
        2 ^ (r - 2) * (2 ^ (r + 1) * a * m + 2 ^ r + 1) := by
      rw [Function.iterate_one]; unfold compStepPlus
      simp only [hodd0, Nat.one_ne_zero, ↓reduceIte]
      have hmul : a * (m * 2 ^ (2 * r) + 2 ^ (r - 1) + 1) + 1 =
          2 * (2 ^ (r - 2) * (2 ^ (r + 1) * a * m + 2 ^ r + 1)) := by
        dsimp only [a]
        zify [show 1 ≤ 2 ^ r by omega]
        rw [h22r_bZ, h2rp1Z, h2rZ, h2rm1Z]; ring
      rw [hmul, Nat.mul_div_right _ (by norm_num)]
    rw [hst0, compStepPlus_two_pow_mul]
    have hev_a : (2 ^ (r + 1) * a * m + 2 ^ r) % 2 = 0 := by
      rw [h2rp1, h2r_eq, mul_assoc, mul_assoc, mul_assoc, ← mul_add]; omega
    have hodd1 : (2 ^ (r + 1) * a * m + 2 ^ r + 1) % 2 = 1 := by omega
    have hst1 : (compStepPlus a)^[1] (2 ^ (r + 1) * a * m + 2 ^ r + 1) =
        2 ^ r * (a ^ 2 * m + 2 ^ (r - 1)) := by
      rw [Function.iterate_one]; unfold compStepPlus
      simp only [hodd1, Nat.one_ne_zero, ↓reduceIte]
      have hmul : a * (2 ^ (r + 1) * a * m + 2 ^ r + 1) + 1 =
          2 * (2 ^ r * (a ^ 2 * m + 2 ^ (r - 1))) := by
        dsimp only [a]
        zify [show 1 ≤ 2 ^ r by omega]
        rw [h2rp1Z, h2rZ]; ring
      rw [hmul, Nat.mul_div_right _ (by norm_num)]
    rw [hst1, compStepPlus_two_pow_mul]
  exact ⟨h1, h2⟩

/-- **Universal Mersenne Lower Natural Density (`lowerNatDensity_mersenne_coalesce_ge`, `[DY1]` + `[DZ1]`)**:
For EVERY `r ≥ 2`, setting `a := 2^r - 1`:
1. Consecutive pairs coalesce under `a*x + 1` with lower natural density
   `≥ 1 / 2^(r + 1) + 1 / 2^(2 * r) = (2^(r - 1) + 1) / 2^(2 * r)` (combining disjoint `o = 1` & `o = 2`
   universal Mersenne families!);
2. Consecutive pairs coalesce under `a*x - 1` with lower natural density `≥ 1 / 2^(r + 1)` (in fact
   `1 / 2^(r + 1) ≤ lowerNatDensity` holds for BOTH `compStepPlus a` and `compStepMinus a`). -/
theorem lowerNatDensity_mersenne_coalesce_ge {r : ℕ} (hr : 2 ≤ r) :
    let a := 2 ^ r - 1
    ((2 ^ (r - 1) + 1 : ℕ) : ℝ) / ((2 ^ (2 * r) : ℕ) : ℝ) ≤
      lowerNatDensity (fun n : ℕ =>
        ∃ k : ℕ, (compStepPlus a)^[k] n = (compStepPlus a)^[k] (n + 1)) ∧
    (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) ≤
      lowerNatDensity (fun n : ℕ =>
        ∃ k : ℕ, (compStepPlus a)^[k] n = (compStepPlus a)^[k] (n + 1)) ∧
    (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) ≤
      lowerNatDensity (fun n : ℕ =>
        ∃ k : ℕ, (compStepMinus a)^[k] n = (compStepMinus a)^[k] (n + 1)) := by
  intro a
  have hM1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
  have hM2 : 1 ≤ 2 ^ (2 * r) := Nat.one_le_two_pow
  have h2r_ge : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have h2rm1_lt : 2 ^ (r - 1) < 2 ^ r := by
    have : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
    omega
  have h2r_lt : 2 ^ r < 2 ^ (r + 1) := by
    rw [pow_succ]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
  have h2rm1_lt2 : 2 ^ (r - 1) < 2 ^ (2 * r) := by
    calc 2 ^ (r - 1) < 2 ^ r := h2rm1_lt
      _ < 2 ^ (r + 1) := h2r_lt
      _ ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2rm1_lt_M1 : 2 ^ r - 1 < 2 ^ (r + 1) := by omega
  let f : ℕ → ℕ := fun j => 2 ^ r + j * 2 ^ (r + 1)
  let S1 : Finset ℕ := (Finset.range (2 ^ (r - 1))).image f
  let R2 : Finset ℕ := insert (2 ^ (r - 1)) S1
  have hS1_card : S1.card = 2 ^ (r - 1) := by
    dsimp only [S1]
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => ?_), Finset.card_range]
    dsimp only [f] at h
    have hpos : 0 < 2 ^ (r + 1) := Nat.two_pow_pos _
    exact mul_right_cancel₀ (by omega) (add_left_cancel h)
  have hnotmem : 2 ^ (r - 1) ∉ S1 := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    dsimp only [f] at hj
    have hle : 2 ^ r ≤ 2 ^ r + j * 2 ^ (r + 1) := Nat.le_add_right _ _
    omega
  have hR2_card : R2.card = 2 ^ (r - 1) + 1 := by
    dsimp only [R2]
    rw [Finset.card_insert_of_notMem hnotmem, hS1_card]
  have h22r_prod : 2 ^ (2 * r) = 2 ^ (r - 1) * 2 ^ (r + 1) := by
    rw [← pow_add]; congr 1; omega
  have hR2_lt : ∀ x ∈ R2, x < 2 ^ (2 * r) := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxS
    · exact h2rm1_lt2
    · rcases Finset.mem_image.mp hxS with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      have hj1 : j + 1 ≤ 2 ^ (r - 1) := hj
      calc 2 ^ r + j * 2 ^ (r + 1)
          < 2 ^ (r + 1) + j * 2 ^ (r + 1) := by omega
        _ = (j + 1) * 2 ^ (r + 1) := by ring
        _ ≤ 2 ^ (r - 1) * 2 ^ (r + 1) := Nat.mul_le_mul_right _ hj1
        _ = 2 ^ (2 * r) := h22r_prod.symm
  have hdens_plus2 : ((2 ^ (r - 1) + 1 : ℕ) : ℝ) / ((2 ^ (2 * r) : ℕ) : ℝ) ≤
      lowerNatDensity (fun n : ℕ =>
        ∃ k : ℕ, (compStepPlus a)^[k] n = (compStepPlus a)^[k] (n + 1)) := by
    have hge := lowerNatDensity_ge_of_mod_set hM2 R2 hR2_lt 0
      (P := fun n : ℕ => ∃ k : ℕ, (compStepPlus a)^[k] n = (compStepPlus a)^[k] (n + 1))
      fun k _ x hx => by
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxS
        · rw [mul_comm]
          have h2 := mersenne_compStepPlus_o2_coalesce hr k
          exact ⟨2 * r, h2.1.trans h2.2.symm⟩
        · rcases Finset.mem_image.mp hxS with ⟨j, _, rfl⟩
          have hrew1 : 2 ^ (2 * r) * k + (2 ^ r + j * 2 ^ (r + 1)) =
              (2 ^ (r - 1) * k + j) * 2 ^ (r + 1) + 2 ^ r := by
            rw [h22r_prod]; ring
          rw [hrew1]
          exact ⟨r + 1, (mersenne_gate_coalescence_universal hr _).1⟩
    rwa [hR2_card] at hge
  have hdens_plus1 : (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) ≤
      lowerNatDensity (fun n : ℕ =>
        ∃ k : ℕ, (compStepPlus a)^[k] n = (compStepPlus a)^[k] (n + 1)) := by
    have hge := lowerNatDensity_ge_of_mod_set hM1 {2 ^ r}
      (fun x hx => by rw [Finset.mem_singleton] at hx; subst hx; exact h2r_lt)
      0 (P := fun n : ℕ => ∃ k : ℕ, (compStepPlus a)^[k] n = (compStepPlus a)^[k] (n + 1))
      fun k _ x hx => by
        rw [Finset.mem_singleton] at hx; subst hx
        rw [mul_comm]
        exact ⟨r + 1, (mersenne_gate_coalescence_universal hr k).1⟩
    simpa only [Finset.card_singleton, Nat.cast_one] using hge
  have hdens_minus : (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) ≤
      lowerNatDensity (fun n : ℕ =>
        ∃ k : ℕ, (compStepMinus a)^[k] n = (compStepMinus a)^[k] (n + 1)) := by
    have hge := lowerNatDensity_ge_of_mod_set hM1 {2 ^ r - 1}
      (fun x hx => by rw [Finset.mem_singleton] at hx; subst hx; exact h2rm1_lt_M1)
      0 (P := fun n : ℕ => ∃ k : ℕ, (compStepMinus a)^[k] n = (compStepMinus a)^[k] (n + 1))
      fun k _ x hx => by
        rw [Finset.mem_singleton] at hx; subst hx
        have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have hrew1 : 2 ^ (r + 1) * k + (2 ^ r - 1) = k * 2 ^ (r + 1) + 2 ^ r - 1 := by
          rw [mul_comm]; omega
        have hrew2 : (k * 2 ^ (r + 1) + 2 ^ r - 1) + 1 = k * 2 ^ (r + 1) + 2 ^ r := by
          omega
        rw [hrew1]
        change ∃ k_1, (compStepMinus a)^[k_1] (k * 2 ^ (r + 1) + 2 ^ r - 1) =
          (compStepMinus a)^[k_1] ((k * 2 ^ (r + 1) + 2 ^ r - 1) + 1)
        rw [hrew2]
        exact ⟨r + 1, (mersenne_gate_coalescence_universal hr k).2⟩
    simpa only [Finset.card_singleton, Nat.cast_one] using hge
  exact ⟨hdens_plus2, hdens_plus1, hdens_minus⟩

/-- Explicit `7x ± 1` (`r = 3 → +1 ≥ 5 / 64 > 1 / 16`, `-1 ≥ 1 / 16`) and
`15x ± 1` (`r = 4 → +1 ≥ 9 / 256 > 1 / 32`, `-1 ≥ 1 / 32`) specializations. -/
theorem lowerNatDensity_seven_and_fifteen_coalesce :
    ((5 : ℝ) / 64 ≤ lowerNatDensity (fun n => ∃ k, (compStepPlus 7)^[k] n = (compStepPlus 7)^[k] (n + 1)) ∧
     (1 : ℝ) / 16 ≤ lowerNatDensity (fun n => ∃ k, (compStepPlus 7)^[k] n = (compStepPlus 7)^[k] (n + 1)) ∧
     (1 : ℝ) / 16 ≤ lowerNatDensity (fun n => ∃ k, (compStepMinus 7)^[k] n = (compStepMinus 7)^[k] (n + 1))) ∧
    ((9 : ℝ) / 256 ≤ lowerNatDensity (fun n => ∃ k, (compStepPlus 15)^[k] n = (compStepPlus 15)^[k] (n + 1)) ∧
     (1 : ℝ) / 32 ≤ lowerNatDensity (fun n => ∃ k, (compStepPlus 15)^[k] n = (compStepPlus 15)^[k] (n + 1)) ∧
     (1 : ℝ) / 32 ≤ lowerNatDensity (fun n => ∃ k, (compStepMinus 15)^[k] n = (compStepMinus 15)^[k] (n + 1))) := by
  have h3 := lowerNatDensity_mersenne_coalesce_ge (r := 3) (by decide)
  have h4 := lowerNatDensity_mersenne_coalesce_ge (r := 4) (by decide)
  norm_num at h3 h4
  exact ⟨h3, h4⟩

end UniversalMersenneCoalescence

/-!
## §2. Non-Mersenne `o = 1` Obstruction (`v_2(a + 1) = 1`) & Exact Coalescence Separation (`[DY1]` + `[DX4]`)
-/

section NonMersenneSeparation

/-- **Direct `(E^r O, O E^r)` Mersenne Divisibility Theorem (`er_o_gate_implies_two_pow_dvd`)**:
If an even integer `x = 2^r * u` (`u` odd, `r ≥ 2`) takes `r` even steps (`E^r`) and `1` odd step (`O`)
while `x + 1` takes `1` odd step (`O`) followed by `r` even steps (`E^r`) under `compStepPlus a`
(`a` odd, `1 ≤ a`), and they coalesce at step `r + 1`, then `a + 1 = 2^r` (hence `2^r ∣ a + 1`). -/
theorem er_o_gate_implies_two_pow_dvd {a r u w : ℕ}
    (hr : 2 ≤ r) (_ha_pos : 1 ≤ a) (ha_odd : a % 2 = 1) (hu_odd : u % 2 = 1)
    (hstep : compStepPlus a (2 ^ r * u + 1) = 2 ^ r * w)
    (hcoal : (compStepPlus a)^[r + 1] (2 ^ r * u) = (compStepPlus a)^[r + 1] (2 ^ r * u + 1)) :
    a + 1 = 2 ^ r ∧ 2 ^ r ∣ a + 1 := by
  have h2r_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hL : (compStepPlus a)^[r + 1] (2 ^ r * u) = (a * u + 1) / 2 := by
    rw [Function.iterate_succ_apply', compStepPlus_two_pow_mul]
    unfold compStepPlus
    simp only [hu_odd, Nat.one_ne_zero, ↓reduceIte]
  have hR : (compStepPlus a)^[r + 1] (2 ^ r * u + 1) = w := by
    rw [Function.iterate_succ_apply, hstep, compStepPlus_two_pow_mul]
  have hw : w = (a * u + 1) / 2 := by rw [← hR, ← hL, hcoal]
  have hau_odd : (a * u) % 2 = 1 := odd_mul_odd_mod_two ha_odd hu_odd
  have h2w : 2 * w = a * u + 1 := by omega
  have hev_base : (2 ^ r * u) % 2 = 0 := by rw [h2r_eq, mul_assoc]; omega
  have hodd_x1 : (2 ^ r * u + 1) % 2 = 1 := by omega
  have ha_x1_odd : (a * (2 ^ r * u + 1)) % 2 = 1 := odd_mul_odd_mod_two ha_odd hodd_x1
  have hstep_eq : compStepPlus a (2 ^ r * u + 1) = (a * (2 ^ r * u + 1) + 1) / 2 := by
    unfold compStepPlus; simp only [hodd_x1, Nat.one_ne_zero, ↓reduceIte]
  have h2step : a * (2 ^ r * u + 1) + 1 = 2 * (2 ^ r * w) := by
    rw [← hstep, hstep_eq]; omega
  have heq : a + 1 = 2 ^ r := by
    have hmul : a * (2 ^ r * u) + (a + 1) = 2 ^ r * (2 * w) := by
      calc a * (2 ^ r * u) + (a + 1)
          = a * (2 ^ r * u + 1) + 1 := by ring
        _ = 2 * (2 ^ r * w) := h2step
        _ = 2 ^ r * (2 * w) := by ring
    rw [h2w] at hmul
    nlinarith
  exact ⟨heq, ⟨1, by omega⟩⟩

/-- **Unrestricted Non-Mersenne `v_2(a + 1) = 1` Obstruction (`non_mersenne_v2_one_no_o1_gate`, `[DY1]`)**:
For EVERY odd `a : ℤ` with `3 ≤ a` and `a % 4 = 1` (`v_2(a + 1) = 1`, covering `5, 9, 13, 17, 21, ...`),
ZERO consecutive coalescing pairs with `o = 1` exist at ANY horizon `k` for EITHER `a*x + 1` or
`a*x - 1`, and no `(E^r O, O E^r)` (`r ≥ 2`) gate exists on `ℕ`. -/
theorem non_mersenne_v2_one_no_o1_gate {a : ℤ} (ha3 : 3 ≤ a) (ha_mod4 : a % 4 = 1) :
    (¬ ∃ k : ℕ, ∃ r : ℤ, IsAffCoalescingPair a 1 k r ∧ affCompOddCount a 1 k r = 1) ∧
    (¬ ∃ k : ℕ, ∃ r : ℤ, IsAffCoalescingPair a (-1) k r ∧ affCompOddCount a (-1) k r = 1) ∧
    (∀ r : ℕ, 2 ≤ r → ¬ ((2 : ℤ) ^ r ∣ a + 1)) := by
  have ha_odd : a % 2 = 1 := by omega
  have hno_s : ¬ ∃ s : ℕ, 2 ≤ s ∧ a = (2 : ℤ) ^ s - 1 := by
    rintro ⟨s, hs, rfl⟩
    have h4 : (4 : ℤ) ∣ (2 : ℤ) ^ s := by
      have : (2 : ℤ) ^ s = 4 * (2 : ℤ) ^ (s - 2) := by
        conv_lhs => rw [show s = (s - 2) + 2 by omega, pow_add]
        ring
      exact ⟨(2 : ℤ) ^ (s - 2), this⟩
    omega
  refine ⟨mt (mersenne_o_one_coalescence_iff ha3 ha_odd).mp hno_s,
    mt (mersenne_o_one_coalescence_neg_iff ha3 ha_odd).mp hno_s, fun r hr hdvd => ?_⟩
  have h4 : (4 : ℤ) ∣ (2 : ℤ) ^ r := by
    have : (2 : ℤ) ^ r = 4 * (2 : ℤ) ^ (r - 2) := by
      conv_lhs => rw [show r = (r - 2) + 2 by omega, pow_add]
      ring
    exact ⟨(2 : ℤ) ^ (r - 2), this⟩
  have h4_ap1 : (4 : ℤ) ∣ a + 1 := dvd_trans h4 hdvd
  omega

/-- Concrete `v_2(a + 1) = 1` obstruction for `a ∈ {5, 9, 13, 17}` (`[DY1]`). -/
theorem five_nine_thirteen_seventeen_no_o1_gate :
    (∀ b : ℤ, (b = 1 ∨ b = -1) →
      (¬ ∃ k r, IsAffCoalescingPair 5 b k r ∧ affCompOddCount 5 b k r = 1) ∧
      (¬ ∃ k r, IsAffCoalescingPair 9 b k r ∧ affCompOddCount 9 b k r = 1) ∧
      (¬ ∃ k r, IsAffCoalescingPair 13 b k r ∧ affCompOddCount 13 b k r = 1) ∧
      (¬ ∃ k r, IsAffCoalescingPair 17 b k r ∧ affCompOddCount 17 b k r = 1)) := by
  intro b hb
  have h5 := non_mersenne_v2_one_no_o1_gate (a := 5) (by norm_num) (by norm_num)
  have h9 := non_mersenne_v2_one_no_o1_gate (a := 9) (by norm_num) (by norm_num)
  have h13 := non_mersenne_v2_one_no_o1_gate (a := 13) (by norm_num) (by norm_num)
  have h17 := non_mersenne_v2_one_no_o1_gate (a := 17) (by norm_num) (by norm_num)
  rcases hb with rfl | rfl
  · exact ⟨h5.1, h9.1, h13.1, h17.1⟩
  · exact ⟨h5.2.1, h9.2.1, h13.2.1, h17.2.1⟩

/-- Pure-`ℕ` fast trie transition matching `affTrieStepNat` for `a*x + 1`. -/
def fastAffStepNat (a o p v bit : ℕ) : ℕ × ℕ × ℕ :=
  let v' := match bit with | 0 => v | _ => v + p
  if v' % 2 == 0 then (o, p, v' / 2) else (o + 1, a * p, (a * v' + 1) / 2)

/-- Exact geometric-series-pruned trie counter for `coalPairCount (a : ℤ) 1 k`.
Prunes any branch where `|o1 - o2| > rem + 1` OR `(a - 1) * |p2 * v1 - p1 * v2| ≥ 2^rem * p_min`,
proving both exact equality with `coalPairCount (a : ℤ) 1 k` and instant pure-kernel evaluation
through `k = 20` for `a ∈ {5, 7, 13, 15}`! -/
def fastAffCoalCount (a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | fuel, o1, p1, v1, o2, p2, v2 =>
    match o1 == o2 && v1 == v2 with
    | true => 2 ^ fuel
    | false =>
      match fuel with
      | 0 => 0
      | rem + 1 =>
        let diffO := match Nat.ble o1 o2 with | true => o2 - o1 | false => o1 - o2
        let lhs := p2 * v1
        let rhs := p1 * v2
        let okDiff := Nat.ble diffO (rem + 1)
        let okBound :=
          match Nat.ble rhs lhs with
          | true => Nat.ble ((a - 1) * (lhs - rhs) + 1) (2 ^ rem * p1)
          | false => Nat.ble ((a - 1) * (rhs - lhs) + 1) (2 ^ rem * p2)
        match okDiff && okBound with
        | true =>
          let s10 := fastAffStepNat a o1 p1 v1 0
          let s20 := fastAffStepNat a o2 p2 v2 0
          let s11 := fastAffStepNat a o1 p1 v1 1
          let s21 := fastAffStepNat a o2 p2 v2 1
          fastAffCoalCount a rem s10.1 s10.2.1 s10.2.2 s20.1 s20.2.1 s20.2.2 +
          fastAffCoalCount a rem s11.1 s11.2.1 s11.2.2 s21.1 s21.2.1 s21.2.2
        | false => 0

private theorem local_affCompStep_natCast (a x : ℕ) :
    affCompStep (a : ℤ) 1 (x : ℤ) =
      if x % 2 = 0 then ((x / 2 : ℕ) : ℤ) else (((a * x + 1) / 2 : ℕ) : ℤ) := by
  unfold affCompStep
  have hmod : ((x : ℤ) % 2 = 0) ↔ x % 2 = 0 := by omega
  by_cases hx : x % 2 = 0
  · simp only [hx, hmod.mpr hx, ↓reduceIte]; omega
  · simp only [hx, show ¬ ((x : ℤ) % 2 = 0) from fun h => hx (hmod.mp h), ↓reduceIte]
    have hcast : (a : ℤ) * (x : ℤ) + 1 = ((a * x + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast]; omega

private theorem local_affTrieStepNat_inv {a : ℕ} {d x o p v bit : ℕ}
    (ho : o = affCompOddCount (a : ℤ) 1 d (x : ℤ))
    (hp : p = a ^ o)
    (hv : (v : ℤ) = affCompIter (a : ℤ) 1 d (x : ℤ))
    (hbit : bit = 0 ∨ bit = 1) :
    let s := fastAffStepNat a o p v bit
    s.1 = affCompOddCount (a : ℤ) 1 (d + 1) ((x + 2 ^ d * bit : ℕ) : ℤ) ∧
    s.2.1 = a ^ s.1 ∧
    (s.2.2 : ℤ) = affCompIter (a : ℤ) 1 (d + 1) ((x + 2 ^ d * bit : ℕ) : ℤ) := by
  rcases hbit with rfl | rfl
  · simp only [mul_zero, add_zero]
    dsimp only [fastAffStepNat]
    by_cases hvm : v % 2 = 0
    · have hbeq : (v % 2 == 0) = true := beq_iff_eq.mpr hvm
      have hvmZ : affCompIter (a : ℤ) 1 d (x : ℤ) % 2 = 0 := by rw [← hv]; omega
      simp only [hbeq, ↓reduceIte]
      refine ⟨?_, hp, ?_⟩
      · rw [affCompOddCount_succ_right]; simp only [hvmZ, ↓reduceIte, add_zero, ho]
      · rw [affCompIter_succ_right, ← hv, local_affCompStep_natCast]; simp only [hvm, ↓reduceIte]
    · have hbeq : (v % 2 == 0) = false := beq_false_of_ne hvm
      have hvmZ : affCompIter (a : ℤ) 1 d (x : ℤ) % 2 ≠ 0 := by rw [← hv]; omega
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [affCompOddCount_succ_right]; simp only [hvmZ, ↓reduceIte, ho]
      · rw [hp, pow_succ']
      · rw [affCompIter_succ_right, ← hv, local_affCompStep_natCast]; simp only [hvm, ↓reduceIte]
  · simp only [mul_one]
    have hxZ : ((x + 2 ^ d : ℕ) : ℤ) = (x : ℤ) + (2 : ℤ) ^ d * 1 := by push_cast; ring
    have hv_eq : ((v + p : ℕ) : ℤ) = affCompIter (a : ℤ) 1 d ((x + 2 ^ d : ℕ) : ℤ) := by
      rw [hxZ, affCompIter_add_two_pow_mul, ← ho, ← hv, hp]; push_cast; ring
    have hod_eq : o = affCompOddCount (a : ℤ) 1 d ((x + 2 ^ d : ℕ) : ℤ) := by
      rw [hxZ, affCompOddCount_add_two_pow_mul, ← ho]
    dsimp only [fastAffStepNat]
    by_cases hvm : (v + p) % 2 = 0
    · have hbeq : ((v + p) % 2 == 0) = true := beq_iff_eq.mpr hvm
      have hvmZ : affCompIter (a : ℤ) 1 d ((x + 2 ^ d : ℕ) : ℤ) % 2 = 0 := by rw [← hv_eq]; omega
      simp only [hbeq, ↓reduceIte]
      refine ⟨?_, hp, ?_⟩
      · rw [affCompOddCount_succ_right]; simp only [hvmZ, ↓reduceIte, add_zero, hod_eq]
      · rw [affCompIter_succ_right, ← hv_eq, local_affCompStep_natCast]; simp only [hvm, ↓reduceIte]
    · have hbeq : ((v + p) % 2 == 0) = false := beq_false_of_ne hvm
      have hvmZ : affCompIter (a : ℤ) 1 d ((x + 2 ^ d : ℕ) : ℤ) % 2 ≠ 0 := by rw [← hv_eq]; omega
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [affCompOddCount_succ_right]; simp only [hvmZ, ↓reduceIte, hod_eq]
      · rw [hp, pow_succ']
      · rw [affCompIter_succ_right, ← hv_eq, local_affCompStep_natCast]; simp only [hvm, ↓reduceIte]

private theorem local_card_filter_range_two_pow_succ (m : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    ((Finset.range (2 ^ (m + 1))).filter P).card =
      ((Finset.range (2 ^ m)).filter (fun q => P (2 * q))).card +
      ((Finset.range (2 ^ m)).filter (fun q => P (2 * q + 1))).card := by
  let S0 := ((Finset.range (2 ^ m)).filter (fun q => P (2 * q))).image (fun q => 2 * q)
  let S1 := ((Finset.range (2 ^ m)).filter (fun q => P (2 * q + 1))).image (fun q => 2 * q + 1)
  have hc0 : S0.card = ((Finset.range (2 ^ m)).filter (fun q => P (2 * q))).card :=
    Finset.card_image_of_injective _ (fun _ _ h => by omega)
  have hc1 : S1.card = ((Finset.range (2 ^ m)).filter (fun q => P (2 * q + 1))).card :=
    Finset.card_image_of_injective _ (fun _ _ h => by omega)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rcases Finset.mem_image.mp hx0 with ⟨q0, _, rfl⟩
    rcases Finset.mem_image.mp hx1 with ⟨q1, _, h⟩
    omega
  have heq : (Finset.range (2 ^ (m + 1))).filter P = S0 ∪ S1 := by
    ext x
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, hP⟩
      rw [pow_succ'] at hx
      by_cases he : x % 2 = 0
      · left; exact Finset.mem_image.mpr ⟨x / 2, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by rwa [show 2 * (x / 2) = x by omega]⟩, by omega⟩
      · right; exact Finset.mem_image.mpr ⟨x / 2, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by rwa [show 2 * (x / 2) + 1 = x by omega]⟩, by omega⟩
    · intro h
      rcases h with h0 | h1
      · rcases Finset.mem_image.mp h0 with ⟨q, hq, rfl⟩
        rcases Finset.mem_filter.mp hq with ⟨hqR, hPq⟩
        have := Finset.mem_range.mp hqR
        rw [pow_succ']; exact ⟨by omega, hPq⟩
      · rcases Finset.mem_image.mp h1 with ⟨q, hq, rfl⟩
        rcases Finset.mem_filter.mp hq with ⟨hqR, hPq⟩
        have := Finset.mem_range.mp hqR
        rw [pow_succ']; exact ⟨by omega, hPq⟩
  rw [heq, Finset.card_union_of_disjoint hdisj, hc0, hc1]

private theorem local_isAffCoalescingPair_lift {a : ℤ} {d x : ℕ}
    (hcoal : IsAffCoalescingPair a 1 d (x : ℤ)) (k q : ℕ) :
    IsAffCoalescingPair a 1 (d + k) ((x + 2 ^ d * q : ℕ) : ℤ) := by
  have hlift : IsAffCoalescingPair a 1 d ((x + 2 ^ d * q : ℕ) : ℤ) := by
    have hrew : ((x + 2 ^ d * q : ℕ) : ℤ) = (x : ℤ) + (2 : ℤ) ^ d * (q : ℤ) := by push_cast; ring
    rw [hrew, isAffCoalescingPair_add_two_pow_mul]
    exact hcoal
  unfold IsAffCoalescingPair at hlift ⊢
  rw [show d + k = k + d by omega, affCompOddCount_add a 1 k d, affCompOddCount_add a 1 k d,
    affCompIter_add a 1 k d, affCompIter_add a 1 k d, hlift.1, hlift.2]
  exact ⟨rfl, rfl⟩

private theorem mem_affCompOddSteps_lt {a b : ℤ} (k : ℕ) (x : ℤ) :
    ∀ i ∈ affCompOddSteps a b k x, i < k := by
  induction k generalizing x with
  | zero => simp [affCompOddSteps]
  | succ k ih =>
    intro i hi
    simp only [affCompOddSteps] at hi
    by_cases hx : x % 2 = 0
    · simp only [hx, ↓reduceIte, List.mem_map] at hi
      rcases hi with ⟨j, hj, rfl⟩
      have := ih (affCompStep a b x) j hj; omega
    · simp only [hx, ↓reduceIte, List.mem_cons, List.mem_map] at hi
      rcases hi with rfl | ⟨j, hj, rfl⟩
      · omega
      · have := ih (affCompStep a b x) j hj; omega

private theorem affCompOddCount_le (a b : ℤ) (k : ℕ) (x : ℤ) :
    affCompOddCount a b k x ≤ k := by
  induction k generalizing x with
  | zero => simp [affCompOddCount]
  | succ k ih =>
    simp only [affCompOddCount]
    have := ih (affCompStep a b x)
    split_ifs <;> omega

private theorem evalCorrList_nonneg {a : ℕ} (ha : 1 ≤ a) (L : List ℕ) :
    0 ≤ evalCorrList (a : ℤ) L := by
  induction L with
  | nil => simp [evalCorrList]
  | cons i rest ih =>
    simp only [evalCorrList]
    have hp1 : (0 : ℤ) ≤ (a : ℤ) ^ rest.length := by positivity
    have hp2 : (0 : ℤ) ≤ (2 : ℤ) ^ i := by positivity
    nlinarith

private theorem evalCorrList_upper_bound {a m : ℕ} (ha : 2 ≤ a) (L : List ℕ)
    (hL : ∀ i ∈ L, i ≤ m) :
    ((a : ℤ) - 1) * evalCorrList (a : ℤ) L < (2 : ℤ) ^ m * (a : ℤ) ^ L.length := by
  induction L with
  | nil =>
    simp only [evalCorrList, mul_zero, List.length_nil, pow_zero, mul_one]
    positivity
  | cons i rest ih =>
    simp only [evalCorrList, List.length_cons]
    have hi : i ≤ m := hL i (by simp)
    have hrest : ∀ j ∈ rest, j ≤ m := fun j hj => hL j (by simp [hj])
    have ih' := ih hrest
    have ha1 : (1 : ℤ) ≤ (a : ℤ) - 1 := by omega
    have hpow_a : (0 : ℤ) < (a : ℤ) ^ rest.length := by positivity
    have h2le : (2 : ℤ) ^ i ≤ (2 : ℤ) ^ m := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hi
    have hmul : ((a : ℤ) - 1) * (a : ℤ) ^ rest.length * (2 : ℤ) ^ i ≤
        ((a : ℤ) - 1) * (a : ℤ) ^ rest.length * (2 : ℤ) ^ m :=
      mul_le_mul_of_nonneg_left h2le (mul_nonneg (by omega) hpow_a.le)
    have hrhs : ((a : ℤ) - 1) * (a : ℤ) ^ rest.length * (2 : ℤ) ^ m +
        (2 : ℤ) ^ m * (a : ℤ) ^ rest.length =
        (2 : ℤ) ^ m * (a : ℤ) ^ (rest.length + 1) := by
      rw [pow_succ']; ring
    rw [mul_add, ← mul_assoc]
    linarith

private theorem not_isAffCoal_of_pruned {a rem d x o1 p1 v1 o2 p2 v2 : ℕ}
    (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1)
    (ho1 : o1 = affCompOddCount (a : ℤ) 1 d (x : ℤ))
    (hp1 : p1 = a ^ o1)
    (hv1 : (v1 : ℤ) = affCompIter (a : ℤ) 1 d (x : ℤ))
    (ho2 : o2 = affCompOddCount (a : ℤ) 1 d ((x + 1 : ℕ) : ℤ))
    (hp2 : p2 = a ^ o2)
    (hv2 : (v2 : ℤ) = affCompIter (a : ℤ) 1 d ((x + 1 : ℕ) : ℤ))
    (hprune :
      Nat.ble (match Nat.ble o1 o2 with | true => o2 - o1 | false => o1 - o2) (rem + 1) = false ∨
      (match Nat.ble (p1 * v2) (p2 * v1) with
        | true => Nat.ble ((a - 1) * (p2 * v1 - p1 * v2) + 1) (2 ^ rem * p1)
        | false => Nat.ble ((a - 1) * (p1 * v2 - p2 * v1) + 1) (2 ^ rem * p2)) = false) :
    ∀ q : ℕ, ¬ IsAffCoalescingPair (a : ℤ) 1 (d + (rem + 1)) ((x + 2 ^ d * q : ℕ) : ℤ) := by
  intro q hcoal
  have hx0_rew : ((x + 2 ^ d * q : ℕ) : ℤ) = (x : ℤ) + (2 : ℤ) ^ d * (q : ℤ) := by push_cast; ring
  have hx1_rew : ((x + 2 ^ d * q : ℕ) : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) + (2 : ℤ) ^ d * (q : ℤ) := by
    push_cast; ring
  let y0 := affCompIter (a : ℤ) 1 d ((x + 2 ^ d * q : ℕ) : ℤ)
  let y1 := affCompIter (a : ℤ) 1 d (((x + 2 ^ d * q : ℕ) : ℤ) + 1)
  have hy0_eq : y0 = (p1 : ℤ) * (q : ℤ) + (v1 : ℤ) := by
    dsimp only [y0]
    rw [hx0_rew, affCompIter_add_two_pow_mul, ← ho1, ← hv1, hp1]
    push_cast; ring
  have hy1_eq : y1 = (p2 : ℤ) * (q : ℤ) + (v2 : ℤ) := by
    dsimp only [y1]
    rw [hx1_rew, affCompIter_add_two_pow_mul, ← ho2, ← hv2, hp2]
    push_cast; ring
  have ho_d0 : affCompOddCount (a : ℤ) 1 d ((x + 2 ^ d * q : ℕ) : ℤ) = (o1 : ℕ) := by
    rw [hx0_rew, affCompOddCount_add_two_pow_mul, ← ho1]
  have ho_d1 : affCompOddCount (a : ℤ) 1 d (((x + 2 ^ d * q : ℕ) : ℤ) + 1) = (o2 : ℕ) := by
    rw [hx1_rew, affCompOddCount_add_two_pow_mul, ← ho2]
  set s1 := affCompOddCount (a : ℤ) 1 (rem + 1) y0
  set s2 := affCompOddCount (a : ℤ) 1 (rem + 1) y1
  have hs1_le : s1 ≤ rem + 1 := affCompOddCount_le (a : ℤ) 1 (rem + 1) y0
  have hs2_le : s2 ≤ rem + 1 := affCompOddCount_le (a : ℤ) 1 (rem + 1) y1
  have hcoal_o : o1 + s1 = o2 + s2 := by
    have h1 := hcoal.1
    rw [show d + (rem + 1) = (rem + 1) + d by omega,
      affCompOddCount_add (a : ℤ) 1 (rem + 1) d,
      affCompOddCount_add (a : ℤ) 1 (rem + 1) d, ho_d0, ho_d1] at h1
    exact h1
  have hcoal_v : affCompIter (a : ℤ) 1 (rem + 1) y0 = affCompIter (a : ℤ) 1 (rem + 1) y1 := by
    have h2 := hcoal.2
    rw [show d + (rem + 1) = (rem + 1) + d by omega,
      affCompIter_add (a : ℤ) 1 (rem + 1) d,
      affCompIter_add (a : ℤ) 1 (rem + 1) d] at h2
    exact h2
  rcases hprune with hdo | hbd
  · by_cases hle : o1 ≤ o2
    · rw [Nat.ble_eq.mpr hle] at hdo
      have htr := Nat.ble_eq.mpr (show o2 - o1 ≤ rem + 1 by omega)
      rw [hdo] at htr; cases htr
    · have hfa : Nat.ble o1 o2 = false := by
        cases hx : Nat.ble o1 o2
        · rfl
        · exact absurd (Nat.ble_eq.mp hx) hle
      rw [hfa] at hdo
      have htr := Nat.ble_eq.mpr (show o1 - o2 ≤ rem + 1 by omega)
      rw [hdo] at htr; cases htr
  · have haZ_odd : (a : ℤ) % 2 = 1 := by exact_mod_cast ha_odd
    have haff0 := two_pow_mul_affCompIter (b := (1 : ℤ)) haZ_odd (by norm_num) (rem + 1) y0
    have haff1 := two_pow_mul_affCompIter (b := (1 : ℤ)) haZ_odd (by norm_num) (rem + 1) y1
    rw [hcoal_v] at haff0
    set L0 := affCompOddSteps (a : ℤ) 1 (rem + 1) y0
    set L1 := affCompOddSteps (a : ℤ) 1 (rem + 1) y1
    set C0 := evalCorrList (a : ℤ) L0
    set C1 := evalCorrList (a : ℤ) L1
    have hL0_len : L0.length = s1 := affCompOddSteps_length (a : ℤ) 1 (rem + 1) y0
    have hL1_len : L1.length = s2 := affCompOddSteps_length (a : ℤ) 1 (rem + 1) y1
    have hC0_nn : 0 ≤ C0 := evalCorrList_nonneg (by omega) L0
    have hC1_nn : 0 ≤ C1 := evalCorrList_nonneg (by omega) L1
    have hC0_ub : ((a : ℤ) - 1) * C0 < (2 : ℤ) ^ rem * (a : ℤ) ^ s1 := by
      rw [← hL0_len]
      exact evalCorrList_upper_bound (by omega) L0 fun i hi =>
        Nat.lt_succ_iff.mp (mem_affCompOddSteps_lt (rem + 1) y0 i hi)
    have hC1_ub : ((a : ℤ) - 1) * C1 < (2 : ℤ) ^ rem * (a : ℤ) ^ s2 := by
      rw [← hL1_len]
      exact evalCorrList_upper_bound (by omega) L1 fun i hi =>
        Nat.lt_succ_iff.mp (mem_affCompOddSteps_lt (rem + 1) y1 i hi)
    have hpow_o : (a : ℤ) ^ s1 * (p1 : ℤ) = (a : ℤ) ^ s2 * (p2 : ℤ) := by
      rw [hp1, hp2]; push_cast
      rw [← pow_add, ← pow_add, add_comm s1 o1, add_comm s2 o2, hcoal_o]
    have hdiff_v : (a : ℤ) ^ s1 * (v1 : ℤ) + C0 = (a : ℤ) ^ s2 * (v2 : ℤ) + C1 := by
      have hmul_eq : (a : ℤ) ^ s1 * y0 + 1 * C0 = (a : ℤ) ^ s2 * y1 + 1 * C1 := by
        linarith [haff0, haff1]
      rw [one_mul, one_mul, hy0_eq, hy1_eq] at hmul_eq
      have hq : (a : ℤ) ^ s1 * ((p1 : ℤ) * (q : ℤ) + (v1 : ℤ)) + C0 =
          ((a : ℤ) ^ s1 * (p1 : ℤ)) * (q : ℤ) + ((a : ℤ) ^ s1 * (v1 : ℤ) + C0) := by ring
      have hq2 : (a : ℤ) ^ s2 * ((p2 : ℤ) * (q : ℤ) + (v2 : ℤ)) + C1 =
          ((a : ℤ) ^ s2 * (p2 : ℤ)) * (q : ℤ) + ((a : ℤ) ^ s2 * (v2 : ℤ) + C1) := by ring
      rw [hq, hq2, hpow_o] at hmul_eq
      exact add_left_cancel hmul_eq
    have hcross : (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((p2 : ℤ) * (v1 : ℤ) - (p1 : ℤ) * (v2 : ℤ)) =
        (a : ℤ) ^ (o1 + s1) * (C1 - C0) := by
      have hp1Z : (p1 : ℤ) = (a : ℤ) ^ o1 := by rw [hp1]; push_cast; rfl
      have hp2Z : (p2 : ℤ) = (a : ℤ) ^ o2 := by rw [hp2]; push_cast; rfl
      have hdiff_sub : (a : ℤ) ^ s1 * (v1 : ℤ) - (a : ℤ) ^ s2 * (v2 : ℤ) = C1 - C0 := by
        linarith [hdiff_v]
      calc (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((p2 : ℤ) * (v1 : ℤ) - (p1 : ℤ) * (v2 : ℤ))
          = ((a : ℤ) ^ s2 * (p2 : ℤ)) * ((a : ℤ) ^ s1 * (v1 : ℤ)) -
            ((a : ℤ) ^ s1 * (p1 : ℤ)) * ((a : ℤ) ^ s2 * (v2 : ℤ)) := by ring
        _ = (a : ℤ) ^ (o1 + s1) * ((a : ℤ) ^ s1 * (v1 : ℤ) - (a : ℤ) ^ s2 * (v2 : ℤ)) := by
            rw [hp2Z, hp1Z, ← pow_add, ← pow_add, add_comm s2 o2, add_comm s1 o1, ← hcoal_o]; ring
        _ = (a : ℤ) ^ (o1 + s1) * (C1 - C0) := by rw [hdiff_sub]
    have hpos_s : (0 : ℤ) < (a : ℤ) ^ s1 * (a : ℤ) ^ s2 := by positivity
    cases hle : Nat.ble (p1 * v2) (p2 * v1)
    · rw [hle] at hbd
      have hltN : p2 * v1 < p1 * v2 := by
        by_contra hge
        have : Nat.ble (p1 * v2) (p2 * v1) = true := Nat.ble_eq.mpr (by omega)
        rw [hle] at this; cases this
      have hltZ : (p2 : ℤ) * (v1 : ℤ) < (p1 : ℤ) * (v2 : ℤ) := by exact_mod_cast hltN
      have hsub_le0 : ((a : ℤ) - 1) * ((a : ℤ) ^ (o1 + s1) * (C0 - C1)) ≤
          (a : ℤ) ^ (o1 + s1) * (((a : ℤ) - 1) * C0) := by
        rw [show ((a : ℤ) - 1) * ((a : ℤ) ^ (o1 + s1) * (C0 - C1)) =
            ((a : ℤ) ^ (o1 + s1) * ((a : ℤ) - 1)) * (C0 - C1) by ring,
          show (a : ℤ) ^ (o1 + s1) * (((a : ℤ) - 1) * C0) =
            ((a : ℤ) ^ (o1 + s1) * ((a : ℤ) - 1)) * C0 by ring]
        exact mul_le_mul_of_nonneg_left (by linarith [hC1_nn])
          (mul_nonneg (by positivity) (by omega))
      have hmulZ : (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * (((a : ℤ) - 1) * ((p1 : ℤ) * (v2 : ℤ) - (p2 : ℤ) * (v1 : ℤ))) <
          (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((2 : ℤ) ^ rem * (p2 : ℤ)) := by
        calc (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * (((a : ℤ) - 1) * ((p1 : ℤ) * (v2 : ℤ) - (p2 : ℤ) * (v1 : ℤ)))
            = ((a : ℤ) - 1) * (-((a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((p2 : ℤ) * (v1 : ℤ) - (p1 : ℤ) * (v2 : ℤ)))) := by ring
          _ = ((a : ℤ) - 1) * ((a : ℤ) ^ (o1 + s1) * (C0 - C1)) := by rw [hcross]; ring
          _ ≤ (a : ℤ) ^ (o1 + s1) * (((a : ℤ) - 1) * C0) := hsub_le0
          _ < (a : ℤ) ^ (o1 + s1) * ((2 : ℤ) ^ rem * (a : ℤ) ^ s1) :=
              mul_lt_mul_of_pos_left hC0_ub (by positivity)
          _ = (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((2 : ℤ) ^ rem * (p2 : ℤ)) := by
              rw [hp2, hcoal_o]; push_cast; rw [← pow_add, add_comm o2 s2, pow_add]; ring
      have hcancel := lt_of_mul_lt_mul_left hmulZ hpos_s.le
      have hlt_nat : (a - 1) * (p1 * v2 - p2 * v1) < 2 ^ rem * p2 := by
        zify [show 1 ≤ a by omega, le_of_lt hltN]
        exact hcancel
      have htr := Nat.ble_eq.mpr hlt_nat
      dsimp only at hbd
      rw [hbd] at htr; cases htr
    · rw [hle] at hbd
      have hleN : p1 * v2 ≤ p2 * v1 := Nat.ble_eq.mp hle
      have hsub_le1 : ((a : ℤ) - 1) * ((a : ℤ) ^ (o1 + s1) * (C1 - C0)) ≤
          (a : ℤ) ^ (o1 + s1) * (((a : ℤ) - 1) * C1) := by
        rw [show ((a : ℤ) - 1) * ((a : ℤ) ^ (o1 + s1) * (C1 - C0)) =
            ((a : ℤ) ^ (o1 + s1) * ((a : ℤ) - 1)) * (C1 - C0) by ring,
          show (a : ℤ) ^ (o1 + s1) * (((a : ℤ) - 1) * C1) =
            ((a : ℤ) ^ (o1 + s1) * ((a : ℤ) - 1)) * C1 by ring]
        exact mul_le_mul_of_nonneg_left (by linarith [hC0_nn])
          (mul_nonneg (by positivity) (by omega))
      have hmulZ : (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * (((a : ℤ) - 1) * ((p2 : ℤ) * (v1 : ℤ) - (p1 : ℤ) * (v2 : ℤ))) <
          (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((2 : ℤ) ^ rem * (p1 : ℤ)) := by
        calc (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * (((a : ℤ) - 1) * ((p2 : ℤ) * (v1 : ℤ) - (p1 : ℤ) * (v2 : ℤ)))
            = ((a : ℤ) - 1) * ((a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((p2 : ℤ) * (v1 : ℤ) - (p1 : ℤ) * (v2 : ℤ))) := by ring
          _ = ((a : ℤ) - 1) * ((a : ℤ) ^ (o1 + s1) * (C1 - C0)) := by rw [hcross]
          _ ≤ (a : ℤ) ^ (o1 + s1) * (((a : ℤ) - 1) * C1) := hsub_le1
          _ < (a : ℤ) ^ (o1 + s1) * ((2 : ℤ) ^ rem * (a : ℤ) ^ s2) :=
              mul_lt_mul_of_pos_left hC1_ub (by positivity)
          _ = (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((2 : ℤ) ^ rem * (p1 : ℤ)) := by
              rw [hp1]; push_cast; rw [← pow_add, add_comm o1 s1, pow_add]; ring
      have hcancel := lt_of_mul_lt_mul_left hmulZ hpos_s.le
      have hlt_nat : (a - 1) * (p2 * v1 - p1 * v2) < 2 ^ rem * p1 := by
        zify [show 1 ≤ a by omega, hleN]
        exact hcancel
      have htr := Nat.ble_eq.mpr hlt_nat
      dsimp only at hbd
      rw [hbd] at htr; cases htr

/-- Soundness and completeness of `fastAffCoalCount`: for every odd `a ≥ 3`, `fastAffCoalCount`
equals the exact number of coalescing residues modulo `2^rem` on the `(d, x)` subtree. -/
theorem fastAffCoalCount_eq_card {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) :
    ∀ (rem d x o1 p1 v1 o2 p2 v2 : ℕ),
      o1 = affCompOddCount (a : ℤ) 1 d (x : ℤ) →
      p1 = a ^ o1 →
      (v1 : ℤ) = affCompIter (a : ℤ) 1 d (x : ℤ) →
      o2 = affCompOddCount (a : ℤ) 1 d ((x + 1 : ℕ) : ℤ) →
      p2 = a ^ o2 →
      (v2 : ℤ) = affCompIter (a : ℤ) 1 d ((x + 1 : ℕ) : ℤ) →
      fastAffCoalCount a rem o1 p1 v1 o2 p2 v2 =
        ((Finset.range (2 ^ rem)).filter
          (fun q => IsAffCoalescingPair (a : ℤ) 1 (d + rem) ((x + 2 ^ d * q : ℕ) : ℤ))).card := by
  intro rem
  induction rem with
  | zero =>
    intro d x o1 p1 v1 o2 p2 v2 ho1 _ hv1 ho2 _ hv2
    have hx1 : ((x + 1 : ℕ) : ℤ) = (x : ℤ) + 1 := by push_cast; ring
    rw [hx1] at ho2 hv2
    unfold fastAffCoalCount
    simp only [pow_zero, add_zero, Finset.range_one]
    have hiff : (o1 == o2 && v1 == v2) = true ↔ IsAffCoalescingPair (a : ℤ) 1 d (x : ℤ) := by
      unfold IsAffCoalescingPair
      simp only [Bool.and_eq_true, beq_iff_eq]
      rw [ho1, ho2, show (v1 = v2 ↔ (v1 : ℤ) = (v2 : ℤ)) from Int.natCast_inj.symm, hv1, hv2]
    cases hhit : (o1 == o2 && v1 == v2)
    · dsimp only
      have hnc : ¬ IsAffCoalescingPair (a : ℤ) 1 d (x : ℤ) := fun hc => by
        have := hiff.mpr hc; rw [hhit] at this; cases this
      rw [Finset.filter_singleton]
      split_ifs with hc
      · exact absurd hc hnc
      · simp
    · dsimp only
      have hc : IsAffCoalescingPair (a : ℤ) 1 d (x : ℤ) := hiff.mp hhit
      rw [Finset.filter_singleton]
      split_ifs with hc'
      · simp
      · exact absurd hc hc'
  | succ rem ih =>
    intro d x o1 p1 v1 o2 p2 v2 ho1 hp1 hv1 ho2 hp2 hv2
    unfold fastAffCoalCount
    cases hhit : (o1 == o2 && v1 == v2)
    · dsimp only
      set diffO := match Nat.ble o1 o2 with | true => o2 - o1 | false => o1 - o2
      set okDiff := Nat.ble diffO (rem + 1)
      set okBound :=
        match Nat.ble (p1 * v2) (p2 * v1) with
        | true => Nat.ble ((a - 1) * (p2 * v1 - p1 * v2) + 1) (2 ^ rem * p1)
        | false => Nat.ble ((a - 1) * (p1 * v2 - p2 * v1) + 1) (2 ^ rem * p2)
      cases hpr : (okDiff && okBound)
      · dsimp only
        rcases Bool.and_eq_false_iff.mp hpr with hdo | hbd
        · rw [Finset.filter_eq_empty_iff.mpr fun q _ =>
            not_isAffCoal_of_pruned ha3 ha_odd ho1 hp1 hv1 ho2 hp2 hv2 (Or.inl hdo) q]
          simp
        · rw [Finset.filter_eq_empty_iff.mpr fun q _ =>
            not_isAffCoal_of_pruned ha3 ha_odd ho1 hp1 hv1 ho2 hp2 hv2 (Or.inr hbd) q]
          simp
      · dsimp only
        have hl1 := local_affTrieStepNat_inv ho1 hp1 hv1 (Or.inl rfl)
        have hl2 := local_affTrieStepNat_inv ho2 hp2 hv2 (Or.inl rfl)
        have hr1 := local_affTrieStepNat_inv ho1 hp1 hv1 (Or.inr rfl)
        have hr2 := local_affTrieStepNat_inv ho2 hp2 hv2 (Or.inr rfl)
        simp only [mul_zero, add_zero, mul_one] at hl1 hl2 hr1 hr2
        have hr2_rew : x + 1 + 2 ^ d = (x + 2 ^ d) + 1 := by ring
        rw [hr2_rew] at hr2
        have hih_l := ih (d + 1) x _ _ _ _ _ _ hl1.1 hl1.2.1 hl1.2.2 hl2.1 hl2.2.1 hl2.2.2
        have hih_r := ih (d + 1) (x + 2 ^ d) _ _ _ _ _ _ hr1.1 hr1.2.1 hr1.2.2 hr2.1 hr2.2.1 hr2.2.2
        rw [hih_l, hih_r, local_card_filter_range_two_pow_succ rem]
        congr 1
        · apply congrArg Finset.card; ext q; simp only [Finset.mem_filter]
          have hs : d + 1 + rem = d + (rem + 1) := by omega
          have hq : x + 2 ^ (d + 1) * q = x + 2 ^ d * (2 * q) := by rw [pow_succ]; ring
          rw [hs, hq]
        · apply congrArg Finset.card; ext q; simp only [Finset.mem_filter]
          have hs : d + 1 + rem = d + (rem + 1) := by omega
          have hq : x + 2 ^ d + 2 ^ (d + 1) * q = x + 2 ^ d * (2 * q + 1) := by rw [pow_succ]; ring
          rw [hs, hq]
    · dsimp only
      simp only [Bool.and_eq_true, beq_iff_eq] at hhit
      have hx1 : ((x + 1 : ℕ) : ℤ) = (x : ℤ) + 1 := by push_cast; ring
      rw [hx1] at ho2 hv2
      have hbase : IsAffCoalescingPair (a : ℤ) 1 d (x : ℤ) := by
        refine ⟨by rw [← ho1, ← ho2, hhit.1], ?_⟩
        have hvZ : (v1 : ℤ) = (v2 : ℤ) := by exact_mod_cast hhit.2
        rw [← hv1, hvZ, hv2]
      have hall : ∀ q ∈ Finset.range (2 ^ (rem + 1)),
          IsAffCoalescingPair (a : ℤ) 1 (d + (rem + 1)) ((x + 2 ^ d * q : ℕ) : ℤ) :=
        fun q _ => local_isAffCoalescingPair_lift hbase (rem + 1) q
      rw [Finset.filter_true_of_mem hall, Finset.card_range]

/-- Exact identity `coalPairCount (a : ℤ) 1 k = fastAffCoalCount a k 0 1 0 0 1 1` for all odd `a ≥ 3`. -/
theorem coalPairCount_eq_fastAffCoalCount {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) (k : ℕ) :
    coalPairCount (a : ℤ) 1 k = fastAffCoalCount a k 0 1 0 0 1 1 := by
  have h := fastAffCoalCount_eq_card ha3 ha_odd k 0 0 0 1 0 0 1 1
    rfl (by simp) rfl rfl (by simp) rfl
  simpa [coalPairCount] using h.symm

private theorem fastAffCoalCount_branch
    {a rem o1 p1 v1 o2 p2 v2 o10 p10 v10 o20 p20 v20 o11 p11 v11 o21 p21 v21 c0 c1 c : ℕ}
    (hne : (o1 == o2 && v1 == v2) = false)
    (hok : (Nat.ble (match Nat.ble o1 o2 with | true => o2 - o1 | false => o1 - o2) (rem + 1) &&
      match Nat.ble (p1 * v2) (p2 * v1) with
      | true => Nat.ble ((a - 1) * (p2 * v1 - p1 * v2) + 1) (2 ^ rem * p1)
      | false => Nat.ble ((a - 1) * (p1 * v2 - p2 * v1) + 1) (2 ^ rem * p2)) = true)
    (h10 : fastAffStepNat a o1 p1 v1 0 = (o10, p10, v10))
    (h20 : fastAffStepNat a o2 p2 v2 0 = (o20, p20, v20))
    (h11 : fastAffStepNat a o1 p1 v1 1 = (o11, p11, v11))
    (h21 : fastAffStepNat a o2 p2 v2 1 = (o21, p21, v21))
    (hc0 : fastAffCoalCount a rem o10 p10 v10 o20 p20 v20 = c0)
    (hc1 : fastAffCoalCount a rem o11 p11 v11 o21 p21 v21 = c1)
    (hsum : c0 + c1 = c) :
    fastAffCoalCount a (rem + 1) o1 p1 v1 o2 p2 v2 = c := by
  conv_lhs => unfold fastAffCoalCount
  rw [hne]
  dsimp only
  rw [hok]
  dsimp only
  rw [h10, h20, h11, h21, hc0, hc1, hsum]

private theorem f7_00 : fastAffCoalCount 7 14 0 1 0 1 7 2 = 5581 := rfl
private theorem f7_01 : fastAffCoalCount 7 14 1 7 4 2 49 39 = 343 := rfl
private theorem f7_10 : fastAffCoalCount 7 14 1 7 2 1 7 4 = 899 := rfl
private theorem f7_11 : fastAffCoalCount 7 14 2 49 39 0 1 1 = 58 := rfl
private theorem f7_0 : fastAffCoalCount 7 15 0 1 0 1 7 4 = 5924 :=
  fastAffCoalCount_branch rfl rfl rfl rfl rfl rfl f7_00 f7_01 rfl
private theorem f7_1 : fastAffCoalCount 7 15 1 7 4 0 1 1 = 957 :=
  fastAffCoalCount_branch rfl rfl rfl rfl rfl rfl f7_10 f7_11 rfl

private theorem f5_00 : fastAffCoalCount 5 14 0 1 0 2 25 8 = 20 := rfl
private theorem f5_01 : fastAffCoalCount 5 14 1 5 3 1 5 4 = 28 := rfl
private theorem f5_10 : fastAffCoalCount 5 14 2 25 8 1 5 3 = 78 := rfl
private theorem f5_11 : fastAffCoalCount 5 14 1 5 4 0 1 1 = 35 := rfl
private theorem f5_0 : fastAffCoalCount 5 15 0 1 0 1 5 3 = 48 :=
  fastAffCoalCount_branch rfl rfl rfl rfl rfl rfl f5_00 f5_01 rfl
private theorem f5_1 : fastAffCoalCount 5 15 1 5 3 0 1 1 = 113 :=
  fastAffCoalCount_branch rfl rfl rfl rfl rfl rfl f5_10 f5_11 rfl

private theorem f15_00 : fastAffCoalCount 15 18 0 1 0 1 15 4 = 37475 := rfl
private theorem f15_01 : fastAffCoalCount 15 18 1 15 8 2 225 173 = 41 := rfl
private theorem f15_10 : fastAffCoalCount 15 18 1 15 4 1 15 8 = 2521 := rfl
private theorem f15_11 : fastAffCoalCount 15 18 2 225 173 0 1 1 = 83 := rfl
private theorem f15_0 : fastAffCoalCount 15 19 0 1 0 1 15 8 = 37516 :=
  fastAffCoalCount_branch rfl rfl rfl rfl rfl rfl f15_00 f15_01 rfl
private theorem f15_1 : fastAffCoalCount 15 19 1 15 8 0 1 1 = 2604 :=
  fastAffCoalCount_branch rfl rfl rfl rfl rfl rfl f15_10 f15_11 rfl

private theorem f13_00 : fastAffCoalCount 13 18 0 1 0 2 169 46 = 0 := rfl
private theorem f13_01 : fastAffCoalCount 13 18 1 13 7 1 13 10 = 0 := rfl
private theorem f13_10 : fastAffCoalCount 13 18 2 169 46 1 13 7 = 0 := rfl
private theorem f13_11 : fastAffCoalCount 13 18 1 13 10 0 1 1 = 0 := rfl
private theorem f13_0 : fastAffCoalCount 13 19 0 1 0 1 13 7 = 0 :=
  fastAffCoalCount_branch rfl rfl rfl rfl rfl rfl f13_00 f13_01 rfl
private theorem f13_1 : fastAffCoalCount 13 19 1 13 7 0 1 1 = 0 :=
  fastAffCoalCount_branch rfl rfl rfl rfl rfl rfl f13_10 f13_11 rfl

/-- **Certified Finite `2`-Adic Coalescence Counts & Mersenne vs Non-Mersenne Separation (`[DY1]` + `[DX4]`)**:
1. `7x ± 1` (`k = 16`): `coalPairCount 7 (±1) 16 = 6881`, `6881 / 65536 > 1 / 10`;
2. `5x ± 1` (`k = 16`): `coalPairCount 5 (±1) 16 = 161`, `161 / 65536 < 3 / 1000` (with `first_k = 11` and
   unique minimum witnesses `909 mod 2048` / `1138 mod 2048`);
3. `15x ± 1` (`k = 20`): `coalPairCount 15 (±1) 20 = 40120`, `40120 / 1048576 > 3 / 80`;
4. `13x ± 1` (`k = 20`): `coalPairCount 13 (±1) 20 = 0` — ZERO coalescing pairs across ALL `2^20`
   classes up to `k = 20`! -/
theorem mersenne_vs_nonmersenne_coalescence_separation :
    (coalPairCount 7 1 16 = 6881 ∧ coalPairCount 7 (-1) 16 = 6881 ∧
      (1 : ℝ) / 10 < (coalPairCount 7 1 16 : ℝ) / (2 ^ 16 : ℝ)) ∧
    (coalPairCount 5 1 16 = 161 ∧ coalPairCount 5 (-1) 16 = 161 ∧
      (coalPairCount 5 1 16 : ℝ) / (2 ^ 16 : ℝ) < 3 / 1000 ∧
      (∀ k, 1 ≤ k → k ≤ 10 → coalPairCount 5 1 k = 0 ∧ coalPairCount 5 (-1) k = 0) ∧
      IsAffCoalescingPair 5 1 11 909 ∧ IsAffCoalescingPair 5 (-1) 11 1138) ∧
    (coalPairCount 15 1 20 = 40120 ∧ coalPairCount 15 (-1) 20 = 40120 ∧
      (3 : ℝ) / 80 < (coalPairCount 15 1 20 : ℝ) / (2 ^ 20 : ℝ)) ∧
    (coalPairCount 13 1 20 = 0 ∧ coalPairCount 13 (-1) 20 = 0) := by
  have h7 : coalPairCount 7 1 16 = 6881 := by
    rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) from rfl,
      coalPairCount_eq_fastAffCoalCount (by norm_num) (by norm_num)]
    exact fastAffCoalCount_branch rfl rfl rfl rfl rfl rfl f7_0 f7_1 rfl
  have h5 : coalPairCount 5 1 16 = 161 := by
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
      coalPairCount_eq_fastAffCoalCount (by norm_num) (by norm_num)]
    exact fastAffCoalCount_branch rfl rfl rfl rfl rfl rfl f5_0 f5_1 rfl
  have h15 : coalPairCount 15 1 20 = 40120 := by
    rw [show (15 : ℤ) = ((15 : ℕ) : ℤ) from rfl,
      coalPairCount_eq_fastAffCoalCount (by norm_num) (by norm_num)]
    exact fastAffCoalCount_branch rfl rfl rfl rfl rfl rfl f15_0 f15_1 rfl
  have h13 : coalPairCount 13 1 20 = 0 := by
    rw [show (13 : ℤ) = ((13 : ℕ) : ℤ) from rfl,
      coalPairCount_eq_fastAffCoalCount (by norm_num) (by norm_num)]
    exact fastAffCoalCount_branch rfl rfl rfl rfl rfl rfl f13_0 f13_1 rfl
  refine ⟨⟨h7, by rw [coalPairCount_neg_one_eq_one (by norm_num), h7], ?_⟩,
    ⟨h5, by rw [coalPairCount_neg_one_eq_one (by norm_num), h5], ?_,
      five_x_pm_one_zero_pairs_le_ten.1,
      five_x_pm_one_min_witness_k11.1.1, five_x_pm_one_min_witness_k11.2.1⟩,
    ⟨h15, by rw [coalPairCount_neg_one_eq_one (by norm_num), h15], ?_⟩,
    ⟨h13, by rw [coalPairCount_neg_one_eq_one (by norm_num), h13]⟩⟩
  · rw [h7]; norm_num
  · rw [h5]; norm_num
  · rw [h15]; norm_num

end NonMersenneSeparation

/-!
## §3. Minimal `443`-AP Certificate (`3x+1` `> 19 / 50`) & `Syr^s (2m+1, 2m+3)` Earliest Gate (`[DY3]`)
-/

section MinimalAPDensityAndSyracuseGates

/-- Pure-`ℕ` kernel evaluator for compressed `3*n + 1` step. -/
def compStepFast (n : ℕ) : ℕ :=
  if n % 2 == 0 then n / 2 else (3 * n + 1) / 2

/-- Pure-`ℕ` kernel evaluator for `compIter`. -/
def compIterFast : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => compIterFast k (compStepFast n)

/-- Pure-`ℕ` kernel evaluator for `compOddCount`. -/
def compOddCountFast : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if n % 2 == 0 then 0 else 1) + compOddCountFast k (compStepFast n)

private theorem compStepFast_eq : compStepFast = compStep := by
  funext n
  unfold compStepFast compStep
  by_cases h : n % 2 = 0
  · simp [h]
  · simp [h]

private theorem compIterFast_eq (k n : ℕ) : compIterFast k n = compIter k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [compIterFast, compIter_succ, compStepFast_eq]
    exact ih (compStep n)

private theorem compOddCountFast_eq (k n : ℕ) : compOddCountFast k n = compOddCount k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [compOddCountFast, compOddCount, compStepFast_eq]
    rw [ih (compStep n)]
    by_cases h : n % 2 = 0 <;> simp [h]

/-- Pure-kernel validator checking a single `(k, r)` AP coalescence certificate (`1 ≤ k ≤ 16`,
`r < 2^k`, equal `compOddCount` and equal `compIter` at step `k`). -/
def isCoalAPEntry (p : ℕ × ℕ) : Bool :=
  Nat.ble 1 p.1 && Nat.ble p.1 16 && Nat.ble (p.2 + 1) (2 ^ p.1) &&
    (compOddCountFast p.1 p.2 == compOddCountFast p.1 (p.2 + 1)) &&
    (compIterFast p.1 p.2 == compIterFast p.1 (p.2 + 1))

/-- Binary `2`-adic prefix trie certifying pairwise disjointness and exact density mass of AP lists. -/
inductive APTrie where
  | empty
  | leaf
  | branch (l r : APTrie)

/-- Disjointness-preserving insertion of residue class `r (mod 2^k)` into `APTrie`.
Returns `none` on any overlap with an existing class. -/
def APTrie.insert (k r : ℕ) : APTrie → Option APTrie
  | .leaf => none
  | .empty =>
    match k with
    | 0 => some .leaf
    | k' + 1 =>
      match r % 2 with
      | 0 => (APTrie.insert k' (r / 2) .empty).map fun l => .branch l .empty
      | _ => (APTrie.insert k' (r / 2) .empty).map fun rr => .branch .empty rr
  | .branch l rr =>
    match k with
    | 0 => none
    | k' + 1 =>
      match r % 2 with
      | 0 => (APTrie.insert k' (r / 2) l).map fun l' => .branch l' rr
      | _ => (APTrie.insert k' (r / 2) rr).map fun rr' => .branch l rr'

/-- Insert all `(k, r)` AP entries sequentially, returning `none` if any two overlap. -/
def APTrie.insertAll : List (ℕ × ℕ) → APTrie → Option APTrie
  | [], t => some t
  | (k, r) :: rest, t =>
    match APTrie.insert k r t with
    | some t' => APTrie.insertAll rest t'
    | none => none

/-- Membership test of `x : ℕ` in the union of APs encoded by an `APTrie`. -/
def APTrie.mem (x : ℕ) : APTrie → Bool
  | .empty => false
  | .leaf => true
  | .branch l rr => if x % 2 == 0 then l.mem (x / 2) else rr.mem (x / 2)

/-- Exact count of residues `< 2^d` accepted by an `APTrie`. -/
def APTrie.mass : ℕ → APTrie → ℕ
  | _, .empty => 0
  | d, .leaf => 2 ^ d
  | 0, .branch _ _ => 0
  | d + 1, .branch l rr => l.mass d + rr.mass d

/-- Depth bound predicate verifying every leaf lies at depth `≤ d`. -/
def APTrie.depthLe : ℕ → APTrie → Bool
  | _, .empty => true
  | _, .leaf => true
  | 0, .branch _ _ => false
  | d + 1, .branch l rr => l.depthLe d && rr.depthLe d

/-- Pairwise-disjointness-preserving binary merge of two `APTrie` tries. Returns `none` on any overlap. -/
def APTrie.merge : APTrie → APTrie → Option APTrie
  | .empty, t => some t
  | t, .empty => some t
  | .leaf, _ => none
  | _, .leaf => none
  | .branch l1 r1, .branch l2 r2 =>
    match APTrie.merge l1 l2, APTrie.merge r1 r2 with
    | some l, some r => some (.branch l r)
    | _, _ => none

private theorem mod_two_mul_eq_of_div {a b M : ℕ} (hM : 0 < M)
    (h2 : a % 2 = b % 2) (hd : (a / 2) % M = (b / 2) % M) :
    a % (2 * M) = b % (2 * M) := by
  have ha_sum : 2 * (M * (a / 2 / M) + (a / 2) % M) + a % 2 = a := by
    rw [Nat.div_add_mod (a / 2) M, Nat.div_add_mod a 2]
  have ha1 : a = 2 * M * (a / 2 / M) + (2 * ((a / 2) % M) + a % 2) := by
    (conv_lhs => rw [← ha_sum]); ring
  have hb_sum : 2 * (M * (b / 2 / M) + (b / 2) % M) + b % 2 = b := by
    rw [Nat.div_add_mod (b / 2) M, Nat.div_add_mod b 2]
  have hb1 : b = 2 * M * (b / 2 / M) + (2 * ((b / 2) % M) + b % 2) := by
    (conv_lhs => rw [← hb_sum]); ring
  have ha_lt : 2 * ((a / 2) % M) + a % 2 < 2 * M := by
    have := Nat.mod_lt (a / 2) hM; have := Nat.mod_lt a (by norm_num : 0 < 2); omega
  have hb_lt : 2 * ((b / 2) % M) + b % 2 < 2 * M := by
    have := Nat.mod_lt (b / 2) hM; have := Nat.mod_lt b (by norm_num : 0 < 2); omega
  have ha_mod : a % (2 * M) = 2 * ((a / 2) % M) + a % 2 := by
    conv_lhs => rw [ha1]
    rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt]
  have hb_mod : b % (2 * M) = 2 * ((b / 2) % M) + b % 2 := by
    conv_lhs => rw [hb1]
    rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]
  rw [ha_mod, hb_mod, h2, hd]

private theorem APTrie.merge_mem :
    ∀ (t1 t2 t' : APTrie) (x : ℕ),
      APTrie.merge t1 t2 = some t' →
      t'.mem x = true →
      t1.mem x = true ∨ t2.mem x = true := by
  intro t1
  induction t1 with
  | empty =>
    intro t2 t' x hm hmem
    cases t2 with
    | empty =>
      simp only [APTrie.merge, Option.some.injEq] at hm
      subst hm; exact Or.inr hmem
    | leaf =>
      simp only [APTrie.merge, Option.some.injEq] at hm
      subst hm; exact Or.inr hmem
    | branch l r =>
      simp only [APTrie.merge, Option.some.injEq] at hm
      subst hm; exact Or.inr hmem
  | leaf =>
    intro t2 t' x hm hmem
    cases t2 with
    | empty =>
      simp only [APTrie.merge, Option.some.injEq] at hm
      subst hm; exact Or.inl hmem
    | leaf => simp [APTrie.merge] at hm
    | branch _ _ => simp [APTrie.merge] at hm
  | branch l1 r1 ihl ihr =>
    intro t2 t' x hm hmem
    cases t2 with
    | empty =>
      simp only [APTrie.merge, Option.some.injEq] at hm
      subst hm; exact Or.inl hmem
    | leaf => simp [APTrie.merge] at hm
    | branch l2 r2 =>
      simp only [APTrie.merge] at hm
      cases hml : APTrie.merge l1 l2 with
      | none => rw [hml] at hm; simp at hm
      | some l' =>
        cases hmr : APTrie.merge r1 r2 with
        | none => rw [hml, hmr] at hm; simp at hm
        | some r' =>
          rw [hml, hmr] at hm
          simp only [Option.some.injEq] at hm
          subst hm
          simp only [APTrie.mem] at hmem ⊢
          by_cases hx2 : x % 2 = 0
          · have hbeq : (x % 2 == 0) = true := beq_iff_eq.mpr hx2
            simp only [hbeq, ite_true] at hmem ⊢
            exact ihl l2 l' (x / 2) hml hmem
          · have hbeq : (x % 2 == 0) = false := beq_false_of_ne hx2
            simp only [hbeq] at hmem ⊢
            exact ihr r2 r' (x / 2) hmr hmem

private theorem APTrie.insert_mem :
    ∀ (k r : ℕ) (t t' : APTrie) (x : ℕ),
      APTrie.insert k r t = some t' →
      t'.mem x = true →
      t.mem x = true ∨ x % 2 ^ k = r % 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro r t t' x hins hmem
    cases t with
    | leaf => simp [APTrie.insert] at hins
    | branch _ _ => simp [APTrie.insert] at hins
    | empty =>
      simp only [APTrie.insert, Option.some.injEq] at hins
      subst hins
      right; rw [pow_zero, Nat.mod_one, Nat.mod_one]
  | succ k ih =>
    intro r t t' x hins hmem
    cases t with
    | leaf => simp [APTrie.insert] at hins
    | empty =>
      simp only [APTrie.insert] at hins
      rcases hr2 : r % 2 with _ | n
      · rw [hr2] at hins
        rcases hsub : APTrie.insert k (r / 2) .empty with _ | l
        · rw [hsub] at hins; simp at hins
        · rw [hsub] at hins
          simp only [Option.map_some, Option.some.injEq] at hins
          subst hins
          simp only [APTrie.mem] at hmem
          by_cases hx2 : x % 2 = 0
          · have hbeq : (x % 2 == 0) = true := beq_iff_eq.mpr hx2
            simp only [hbeq, ite_true] at hmem
            rcases ih (r / 2) .empty l (x / 2) hsub hmem with h0 | hmod
            · simp [APTrie.mem] at h0
            · right; rw [pow_succ']
              exact mod_two_mul_eq_of_div (Nat.two_pow_pos k) (by omega) hmod
          · have hbeq : (x % 2 == 0) = false := beq_false_of_ne hx2
            simp only [hbeq] at hmem
            simp at hmem
      · rw [hr2] at hins
        rcases hsub : APTrie.insert k (r / 2) .empty with _ | rr
        · rw [hsub] at hins; simp at hins
        · rw [hsub] at hins
          simp only [Option.map_some, Option.some.injEq] at hins
          subst hins
          simp only [APTrie.mem] at hmem
          by_cases hx2 : x % 2 = 0
          · have hbeq : (x % 2 == 0) = true := beq_iff_eq.mpr hx2
            simp only [hbeq, ite_true] at hmem
            simp at hmem
          · have hbeq : (x % 2 == 0) = false := beq_false_of_ne hx2
            simp only [hbeq] at hmem
            rcases ih (r / 2) .empty rr (x / 2) hsub hmem with h0 | hmod
            · simp [APTrie.mem] at h0
            · right; rw [pow_succ']
              exact mod_two_mul_eq_of_div (Nat.two_pow_pos k) (by omega) hmod
    | branch l rr =>
      simp only [APTrie.insert] at hins
      rcases hr2 : r % 2 with _ | n
      · rw [hr2] at hins
        rcases hsub : APTrie.insert k (r / 2) l with _ | l'
        · rw [hsub] at hins; simp at hins
        · rw [hsub] at hins
          simp only [Option.map_some, Option.some.injEq] at hins
          subst hins
          simp only [APTrie.mem] at hmem ⊢
          by_cases hx2 : x % 2 = 0
          · have hbeq : (x % 2 == 0) = true := beq_iff_eq.mpr hx2
            simp only [hbeq, ite_true] at hmem ⊢
            rcases ih (r / 2) l l' (x / 2) hsub hmem with hl | hmod
            · left; exact hl
            · right; rw [pow_succ']
              exact mod_two_mul_eq_of_div (Nat.two_pow_pos k) (by omega) hmod
          · have hbeq : (x % 2 == 0) = false := beq_false_of_ne hx2
            simp only [hbeq] at hmem ⊢
            left; exact hmem
      · rw [hr2] at hins
        rcases hsub : APTrie.insert k (r / 2) rr with _ | rr'
        · rw [hsub] at hins; simp at hins
        · rw [hsub] at hins
          simp only [Option.map_some, Option.some.injEq] at hins
          subst hins
          simp only [APTrie.mem] at hmem ⊢
          by_cases hx2 : x % 2 = 0
          · have hbeq : (x % 2 == 0) = true := beq_iff_eq.mpr hx2
            simp only [hbeq, ite_true] at hmem ⊢
            left; exact hmem
          · have hbeq : (x % 2 == 0) = false := beq_false_of_ne hx2
            simp only [hbeq] at hmem ⊢
            rcases ih (r / 2) rr rr' (x / 2) hsub hmem with hrr | hmod
            · left; exact hrr
            · right; rw [pow_succ']
              exact mod_two_mul_eq_of_div (Nat.two_pow_pos k) (by omega) hmod

private theorem APTrie.insertAll_mem :
    ∀ (ps : List (ℕ × ℕ)) (t t' : APTrie) (x : ℕ),
      APTrie.insertAll ps t = some t' →
      t'.mem x = true →
      t.mem x = true ∨ ∃ p ∈ ps, x % 2 ^ p.1 = p.2 % 2 ^ p.1 := by
  intro ps
  induction ps with
  | nil =>
    intro t t' x h hx
    simp only [APTrie.insertAll, Option.some.injEq] at h
    subst h; exact Or.inl hx
  | cons p rest ih =>
    intro t t' x h hx
    dsimp only [APTrie.insertAll] at h
    cases hins : APTrie.insert p.1 p.2 t with
    | none => rw [hins] at h; cases h
    | some t1 =>
      rw [hins] at h
      rcases ih t1 t' x h hx with ht1 | ⟨q, hq, hqm⟩
      · rcases APTrie.insert_mem p.1 p.2 t t1 x hins ht1 with ht | hpm
        · exact Or.inl ht
        · exact Or.inr ⟨p, by simp, hpm⟩
      · exact Or.inr ⟨q, by simp [hq], hqm⟩

private theorem APTrie.card_filter_eq_mass :
    ∀ (t : APTrie) (d : ℕ),
      t.depthLe d = true →
      ((Finset.range (2 ^ d)).filter (fun x => t.mem x = true)).card = t.mass d := by
  intro t
  induction t with
  | empty =>
    intro d _
    simp [APTrie.mem, APTrie.mass]
  | leaf =>
    intro d _
    simp [APTrie.mem, APTrie.mass]
  | branch l rr ihl ihr =>
    intro d hd
    cases d with
    | zero => simp [APTrie.depthLe] at hd
    | succ d' =>
      simp only [APTrie.depthLe, Bool.and_eq_true] at hd
      simp only [APTrie.mass]
      rw [local_card_filter_range_two_pow_succ]
      have hl_ev : (Finset.range (2 ^ d')).filter (fun q => (APTrie.branch l rr).mem (2 * q) = true) =
          (Finset.range (2 ^ d')).filter (fun q => l.mem q = true) := by
        ext q; simp only [Finset.mem_filter, APTrie.mem]
        simp
      have hr_od : (Finset.range (2 ^ d')).filter (fun q => (APTrie.branch l rr).mem (2 * q + 1) = true) =
          (Finset.range (2 ^ d')).filter (fun q => rr.mem q = true) := by
        ext q; simp only [Finset.mem_filter, APTrie.mem]
        have hdiv : (2 * q + 1) / 2 = q := by omega
        simp [hdiv]
      rw [hl_ev, hr_od, ihl d' hd.1, ihr d' hd.2]

/-- Balanced `1/8`-chunk of `ap443List`. -/
def ap443C0 : List (ℕ × ℕ) :=
  [(3, 4), (4, 2), (5, 22), (5, 5), (6, 14), (6, 45), (7, 94), (7, 49), (7, 29), (8, 62), (8, 145), (8, 189),
   (8, 99), (9, 368), (9, 382), (9, 65), (9, 209), (9, 125), (9, 291), (10, 240), (10, 472), (10, 586), (10, 254), (10, 193),
   (10, 593), (10, 473), (10, 765), (10, 131), (10, 419), (10, 587), (11, 944), (11, 1520), (11, 1752), (11, 842), (11, 314), (11, 390),
   (11, 1534), (11, 769), (11, 961), (11, 849), (11, 1753), (11, 1173), (11, 509), (11, 387), (11, 1187), (11, 947), (11, 843), (11, 315),
   (11, 1175), (12, 528), (12, 3504), (12, 1008), (12, 2904), (12, 3288), (12, 3512), (12, 2378)]

/-- Balanced `1/8`-chunk of `ap443List`. -/
def ap443C1 : List (ℕ × ℕ) :=
  [(12, 1994), (12, 3898), (12, 1926), (12, 1574), (12, 2990), (12, 1022), (12, 257), (12, 3521), (12, 3361), (12, 2385), (12, 2905), (12, 3289),
   (12, 3513), (12, 1685), (12, 629), (12, 781), (12, 3069), (12, 1539), (12, 1923), (12, 1699), (12, 3507), (12, 2379), (12, 1995), (12, 2603),
   (12, 3899), (12, 1687), (12, 631), (13, 1552), (13, 5808), (13, 6576), (13, 6128), (13, 4296), (13, 3992), (13, 5976), (13, 4312), (13, 6584),
   (13, 5880), (13, 3082), (13, 3402), (13, 5066), (13, 4666), (13, 4922), (13, 7802), (13, 6790), (13, 7046), (13, 2598), (13, 4014), (13, 6510),
   (13, 7454), (13, 6142), (13, 1025), (13, 1281), (13, 6593), (13, 2337), (13, 3409), (13, 7025)]

/-- Balanced `1/8`-chunk of `ap443List`. -/
def ap443C2 : List (ℕ × ℕ) :=
  [(13, 4297), (13, 3993), (13, 5977), (13, 4313), (13, 6585), (13, 5881), (13, 4757), (13, 3989), (13, 7797), (13, 3853), (13, 3149), (13, 5981),
   (13, 2045), (13, 515), (13, 7043), (13, 6723), (13, 4771), (13, 5811), (13, 6579), (13, 7027), (13, 3083), (13, 3403), (13, 5067), (13, 5675),
   (13, 4971), (13, 4667), (13, 4923), (13, 4759), (13, 3991), (13, 5207), (13, 7799), (14, 6160), (14, 7696), (14, 8592), (14, 7984), (14, 11952),
   (14, 8624), (14, 4080), (14, 840), (14, 2248), (14, 10136), (14, 7512), (14, 8024), (14, 2264), (14, 14392), (14, 8632), (14, 8120), (14, 16120),
   (14, 1034), (14, 9546), (14, 14794), (14, 15306), (14, 13786), (14, 14906), (14, 2874), (14, 8122)]

/-- Balanced `1/8`-chunk of `ap443List`. -/
def ap443C3 : List (ℕ × ℕ) :=
  [(14, 9850), (14, 14842), (14, 2054), (14, 8838), (14, 13190), (14, 3110), (14, 8742), (14, 10662), (14, 4526), (14, 10158), (14, 12654), (14, 13598),
   (14, 15262), (14, 10430), (14, 4094), (14, 11265), (14, 15617), (14, 4481), (14, 8641), (14, 4385), (14, 3873), (14, 10145), (14, 1041), (14, 9553),
   (14, 13169), (14, 11761), (14, 841), (14, 2249), (14, 10137), (14, 7513), (14, 8025), (14, 2265), (14, 14393), (14, 8633), (14, 8121), (14, 16121),
   (14, 6165), (14, 6805), (14, 10133), (14, 9333), (14, 9845), (14, 15605), (14, 13581), (14, 14093), (14, 5197), (14, 8029), (14, 13021), (14, 14909),
   (14, 12285), (14, 2051), (14, 2563), (14, 13187), (14, 4675), (14, 6819), (14, 14051), (14, 8595)]

/-- Balanced `1/8`-chunk of `ap443List`. -/
def ap443C4 : List (ℕ × ℕ) :=
  [(14, 7987), (14, 11955), (14, 8627), (14, 13171), (14, 11763), (14, 1035), (14, 9547), (14, 14795), (14, 15307), (14, 15403), (14, 15915), (14, 5291),
   (14, 7019), (14, 13787), (14, 14907), (14, 2875), (14, 3515), (14, 7291), (14, 6167), (14, 6807), (14, 10135), (14, 11351), (14, 9943), (14, 9335),
   (14, 9847), (15, 15168), (15, 2064), (15, 28176), (15, 26896), (15, 1680), (15, 4496), (15, 28112), (15, 20272), (15, 15024), (15, 16048), (15, 4528),
   (15, 6256), (15, 24560), (15, 21320), (15, 6344), (15, 5320), (15, 17864), (15, 9368), (15, 29592), (15, 30616), (15, 30808), (15, 11608), (15, 20312),
   (15, 6360), (15, 18488), (15, 28472), (15, 15032), (15, 4536), (15, 28600), (15, 17144), (15, 28408)]

/-- Balanced `1/8`-chunk of `ap443List`. -/
def ap443C5 : List (ℕ × ℕ) :=
  [(15, 4106), (15, 5130), (15, 16650), (15, 13642), (15, 5322), (15, 18890), (15, 27594), (15, 11482), (15, 1498), (15, 27194), (15, 15930), (15, 23354),
   (15, 28602), (15, 27258), (15, 5754), (15, 9594), (15, 10746), (15, 22534), (15, 21126), (15, 9862), (15, 17286), (15, 31782), (15, 12838), (15, 5414),
   (15, 9894), (15, 6566), (15, 9190), (15, 23214), (15, 16814), (15, 30638), (15, 18030), (15, 16750), (15, 23918), (15, 24862), (15, 17694), (15, 19358),
   (15, 30910), (15, 10174), (15, 28798), (15, 24574), (15, 12289), (15, 23553), (15, 19713), (15, 24961), (15, 20289), (15, 4545), (15, 27169), (15, 16673),
   (15, 7969), (15, 7841), (15, 30625), (15, 5729), (15, 5137), (15, 15121), (15, 13649), (15, 18897)]

/-- Balanced `1/8`-chunk of `ap443List`. -/
def ap443C6 : List (ℕ × ℕ) :=
  [(15, 17265), (15, 16241), (15, 32241), (15, 21321), (15, 6345), (15, 5321), (15, 17865), (15, 9369), (15, 29593), (15, 30617), (15, 30809), (15, 11609),
   (15, 20313), (15, 6361), (15, 18489), (15, 28473), (15, 15033), (15, 4537), (15, 28601), (15, 17145), (15, 28409), (15, 2069), (15, 19093), (15, 29589),
   (15, 30613), (15, 27573), (15, 29813), (15, 5749), (15, 16245), (15, 19701), (15, 29685), (15, 4109), (15, 17677), (15, 26381), (15, 6221), (15, 17485),
   (15, 21325), (15, 9053), (15, 20317), (15, 25309), (15, 27197), (15, 30525), (15, 20861), (15, 8189), (15, 22531), (15, 31235), (15, 8963), (15, 17283),
   (15, 8771), (15, 7747), (15, 20291), (15, 2083), (15, 19107), (15, 26339), (15, 23523), (15, 1683)]

/-- Balanced `1/8`-chunk of `ap443List`. -/
def ap443C7 : List (ℕ × ℕ) :=
  [(15, 4499), (15, 20275), (15, 15027), (15, 16051), (15, 4531), (15, 28787), (15, 17267), (15, 16243), (15, 32243), (15, 4107), (15, 5131), (15, 16651),
   (15, 13643), (15, 5323), (15, 18891), (15, 27595), (15, 3115), (15, 11819), (15, 22315), (15, 25771), (15, 2987), (15, 2923), (15, 24427), (15, 11483),
   (15, 1499), (15, 27195), (15, 15931), (15, 23355), (15, 5819), (15, 32187), (15, 3195), (15, 9595), (15, 16891), (15, 1415), (15, 2071), (15, 19095),
   (15, 29591), (15, 30615), (15, 30807), (15, 31831), (15, 10583), (15, 14039), (15, 27575), (15, 29815), (15, 5751), (15, 7031), (15, 14583), (16, 56128),
   (16, 41664), (16, 3360), (16, 8208)]

/-- The exact `443` shortest disjoint `(k, r)` `2`-adic coalescence arithmetic progressions (`k ≤ 16`)
for `3x + 1` from `[DY3]`, covering `3113 / 8192 = 24904 / 65536 > 19 / 50 = 38%` of `ℕ`. -/
def ap443List : List (ℕ × ℕ) :=
  ((ap443C0 ++ ap443C1) ++ (ap443C2 ++ ap443C3)) ++
    ((ap443C4 ++ ap443C5) ++ (ap443C6 ++ ap443C7))

/-- Intermediate `APTrie` merge node for `ap443List`. -/
def ap443Trie0 : APTrie := (APTrie.insertAll ap443C0 .empty).getD .empty
/-- Intermediate `APTrie` merge node for `ap443List`. -/
def ap443Trie1 : APTrie := (APTrie.insertAll ap443C1 .empty).getD .empty
/-- Intermediate `APTrie` merge node for `ap443List`. -/
def ap443Trie2 : APTrie := (APTrie.insertAll ap443C2 .empty).getD .empty
/-- Intermediate `APTrie` merge node for `ap443List`. -/
def ap443Trie3 : APTrie := (APTrie.insertAll ap443C3 .empty).getD .empty
/-- Intermediate `APTrie` merge node for `ap443List`. -/
def ap443Trie4 : APTrie := (APTrie.insertAll ap443C4 .empty).getD .empty
/-- Intermediate `APTrie` merge node for `ap443List`. -/
def ap443Trie5 : APTrie := (APTrie.insertAll ap443C5 .empty).getD .empty
/-- Intermediate `APTrie` merge node for `ap443List`. -/
def ap443Trie6 : APTrie := (APTrie.insertAll ap443C6 .empty).getD .empty
/-- Intermediate `APTrie` merge node for `ap443List`. -/
def ap443Trie7 : APTrie := (APTrie.insertAll ap443C7 .empty).getD .empty

/-- Intermediate `APTrie` merge node for `ap443List`. -/
def ap443Trie01 : APTrie := (APTrie.merge ap443Trie0 ap443Trie1).getD .empty
/-- Intermediate `APTrie` merge node for `ap443List`. -/
def ap443Trie23 : APTrie := (APTrie.merge ap443Trie2 ap443Trie3).getD .empty
/-- Intermediate `APTrie` merge node for `ap443List`. -/
def ap443Trie45 : APTrie := (APTrie.merge ap443Trie4 ap443Trie5).getD .empty
/-- Intermediate `APTrie` merge node for `ap443List`. -/
def ap443Trie67 : APTrie := (APTrie.merge ap443Trie6 ap443Trie7).getD .empty
/-- Intermediate `APTrie` merge node for `ap443List`. -/
def ap443Trie03 : APTrie := (APTrie.merge ap443Trie01 ap443Trie23).getD .empty
/-- Intermediate `APTrie` merge node for `ap443List`. -/
def ap443Trie47 : APTrie := (APTrie.merge ap443Trie45 ap443Trie67).getD .empty

/-- Constructed `APTrie` for `ap443List` via balanced pairwise-disjoint merge. -/
def ap443Trie : APTrie := (APTrie.merge ap443Trie03 ap443Trie47).getD .empty

private theorem ap443_chunks_len_ok :
    ap443C0.length = 56 ∧ ap443C1.length = 56 ∧ ap443C2.length = 56 ∧ ap443C3.length = 56 ∧
    ap443C4.length = 56 ∧ ap443C5.length = 56 ∧ ap443C6.length = 56 ∧ ap443C7.length = 51 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ap443_chunks_valid_ok :
    ap443C0.all isCoalAPEntry = true ∧ ap443C1.all isCoalAPEntry = true ∧
    ap443C2.all isCoalAPEntry = true ∧ ap443C3.all isCoalAPEntry = true ∧
    ap443C4.all isCoalAPEntry = true ∧ ap443C5.all isCoalAPEntry = true ∧
    ap443C6.all isCoalAPEntry = true ∧ ap443C7.all isCoalAPEntry = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ap443_chunks_sum_ok :
    (ap443C0.map (fun p => 2 ^ (16 - p.1))).sum = 23184 ∧
    (ap443C1.map (fun p => 2 ^ (16 - p.1))).sum = 664 ∧
    (ap443C2.map (fun p => 2 ^ (16 - p.1))).sum = 348 ∧
    (ap443C3.map (fun p => 2 ^ (16 - p.1))).sum = 224 ∧
    (ap443C4.map (fun p => 2 ^ (16 - p.1))).sum = 162 ∧
    (ap443C5.map (fun p => 2 ^ (16 - p.1))).sum = 112 ∧
    (ap443C6.map (fun p => 2 ^ (16 - p.1))).sum = 112 ∧
    (ap443C7.map (fun p => 2 ^ (16 - p.1))).sum = 98 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ap443_trie_insert_isSome :
    (APTrie.insertAll ap443C0 .empty).isSome = true ∧
    (APTrie.insertAll ap443C1 .empty).isSome = true ∧
    (APTrie.insertAll ap443C2 .empty).isSome = true ∧
    (APTrie.insertAll ap443C3 .empty).isSome = true ∧
    (APTrie.insertAll ap443C4 .empty).isSome = true ∧
    (APTrie.insertAll ap443C5 .empty).isSome = true ∧
    (APTrie.insertAll ap443C6 .empty).isSome = true ∧
    (APTrie.insertAll ap443C7 .empty).isSome = true ∧
    (APTrie.merge ap443Trie0 ap443Trie1).isSome = true ∧
    (APTrie.merge ap443Trie2 ap443Trie3).isSome = true ∧
    (APTrie.merge ap443Trie4 ap443Trie5).isSome = true ∧
    (APTrie.merge ap443Trie6 ap443Trie7).isSome = true ∧
    (APTrie.merge ap443Trie01 ap443Trie23).isSome = true ∧
    (APTrie.merge ap443Trie45 ap443Trie67).isSome = true ∧
    (APTrie.merge ap443Trie03 ap443Trie47).isSome = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem option_getD_eq_some_of_isSome {α : Type*} (o : Option α) (d : α)
    (h : o.isSome = true) : o = some (o.getD d) := by
  cases o with
  | none => simp at h
  | some a => rfl

private theorem ap443_trie_mem (x : ℕ) (hx : ap443Trie.mem x = true) :
    ∃ p ∈ ap443List, x % 2 ^ p.1 = p.2 % 2 ^ p.1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h01, h23, h45, h67, h03, h47, h07⟩ :=
    ap443_trie_insert_isSome
  have hm07 : APTrie.merge ap443Trie03 ap443Trie47 = some ap443Trie :=
    option_getD_eq_some_of_isSome _ APTrie.empty h07
  have hm03 : APTrie.merge ap443Trie01 ap443Trie23 = some ap443Trie03 :=
    option_getD_eq_some_of_isSome _ APTrie.empty h03
  have hm47 : APTrie.merge ap443Trie45 ap443Trie67 = some ap443Trie47 :=
    option_getD_eq_some_of_isSome _ APTrie.empty h47
  have hm01 : APTrie.merge ap443Trie0 ap443Trie1 = some ap443Trie01 :=
    option_getD_eq_some_of_isSome _ APTrie.empty h01
  have hm23 : APTrie.merge ap443Trie2 ap443Trie3 = some ap443Trie23 :=
    option_getD_eq_some_of_isSome _ APTrie.empty h23
  have hm45 : APTrie.merge ap443Trie4 ap443Trie5 = some ap443Trie45 :=
    option_getD_eq_some_of_isSome _ APTrie.empty h45
  have hm67 : APTrie.merge ap443Trie6 ap443Trie7 = some ap443Trie67 :=
    option_getD_eq_some_of_isSome _ APTrie.empty h67
  have hi0 : APTrie.insertAll ap443C0 .empty = some ap443Trie0 :=
    option_getD_eq_some_of_isSome _ APTrie.empty h0
  have hi1 : APTrie.insertAll ap443C1 .empty = some ap443Trie1 :=
    option_getD_eq_some_of_isSome _ APTrie.empty h1
  have hi2 : APTrie.insertAll ap443C2 .empty = some ap443Trie2 :=
    option_getD_eq_some_of_isSome _ APTrie.empty h2
  have hi3 : APTrie.insertAll ap443C3 .empty = some ap443Trie3 :=
    option_getD_eq_some_of_isSome _ APTrie.empty h3
  have hi4 : APTrie.insertAll ap443C4 .empty = some ap443Trie4 :=
    option_getD_eq_some_of_isSome _ APTrie.empty h4
  have hi5 : APTrie.insertAll ap443C5 .empty = some ap443Trie5 :=
    option_getD_eq_some_of_isSome _ APTrie.empty h5
  have hi6 : APTrie.insertAll ap443C6 .empty = some ap443Trie6 :=
    option_getD_eq_some_of_isSome _ APTrie.empty h6
  have hi7 : APTrie.insertAll ap443C7 .empty = some ap443Trie7 :=
    option_getD_eq_some_of_isSome _ APTrie.empty h7
  have hmem_leaf : ∀ (cs : List (ℕ × ℕ)) (t : APTrie),
      APTrie.insertAll cs .empty = some t → t.mem x = true →
      ∃ p ∈ cs, x % 2 ^ p.1 = p.2 % 2 ^ p.1 := by
    intro cs t hins ht
    rcases APTrie.insertAll_mem cs .empty t x hins ht with he | hfound
    · simp [APTrie.mem] at he
    · exact hfound
  simp only [ap443List, List.mem_append]
  rcases APTrie.merge_mem _ _ _ x hm07 hx with h03x | h47x
  · rcases APTrie.merge_mem _ _ _ x hm03 h03x with h01x | h23x
    · rcases APTrie.merge_mem _ _ _ x hm01 h01x with h0x | h1x
      · obtain ⟨p, hp, hpm⟩ := hmem_leaf _ _ hi0 h0x
        exact ⟨p, Or.inl (Or.inl (Or.inl hp)), hpm⟩
      · obtain ⟨p, hp, hpm⟩ := hmem_leaf _ _ hi1 h1x
        exact ⟨p, Or.inl (Or.inl (Or.inr hp)), hpm⟩
    · rcases APTrie.merge_mem _ _ _ x hm23 h23x with h2x | h3x
      · obtain ⟨p, hp, hpm⟩ := hmem_leaf _ _ hi2 h2x
        exact ⟨p, Or.inl (Or.inr (Or.inl hp)), hpm⟩
      · obtain ⟨p, hp, hpm⟩ := hmem_leaf _ _ hi3 h3x
        exact ⟨p, Or.inl (Or.inr (Or.inr hp)), hpm⟩
  · rcases APTrie.merge_mem _ _ _ x hm47 h47x with h45x | h67x
    · rcases APTrie.merge_mem _ _ _ x hm45 h45x with h4x | h5x
      · obtain ⟨p, hp, hpm⟩ := hmem_leaf _ _ hi4 h4x
        exact ⟨p, Or.inr (Or.inl (Or.inl hp)), hpm⟩
      · obtain ⟨p, hp, hpm⟩ := hmem_leaf _ _ hi5 h5x
        exact ⟨p, Or.inr (Or.inl (Or.inr hp)), hpm⟩
    · rcases APTrie.merge_mem _ _ _ x hm67 h67x with h6x | h7x
      · obtain ⟨p, hp, hpm⟩ := hmem_leaf _ _ hi6 h6x
        exact ⟨p, Or.inr (Or.inr (Or.inl hp)), hpm⟩
      · obtain ⟨p, hp, hpm⟩ := hmem_leaf _ _ hi7 h7x
        exact ⟨p, Or.inr (Or.inr (Or.inr hp)), hpm⟩

/-- Pure-kernel verification of all `443` APs in `ap443List`: exact length `443`, every entry valid
and coalescing, `ap443Trie` accepts only residues covered by `ap443List`, `depthLe 16 = true`,
and exact disjoint residue count `mass 16 = 24904 = 8 * 3113` (`3113 / 8192 > 19 / 50`). -/
theorem ap443_sound_and_disjoint :
    ap443List.length = 443 ∧
    ap443List.all isCoalAPEntry = true ∧
    (∀ x : ℕ, ap443Trie.mem x = true → ∃ p ∈ ap443List, x % 2 ^ p.1 = p.2 % 2 ^ p.1) ∧
    ap443Trie.depthLe 16 = true ∧
    ap443Trie.mass 16 = 24904 ∧
    (ap443List.map (fun p => 2 ^ (16 - p.1))).sum = 24904 := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩ := ap443_chunks_len_ok
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := ap443_chunks_valid_ok
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := ap443_chunks_sum_ok
  refine ⟨?_, ?_, ap443_trie_mem, rfl, rfl, ?_⟩
  · simp only [ap443List, List.length_append, l0, l1, l2, l3, l4, l5, l6, l7]
  · simp only [ap443List, List.all_append, v0, v1, v2, v3, v4, v5, v6, v7, Bool.and_self]
  · simp only [ap443List, List.map_append, List.sum_append, s0, s1, s2, s3, s4, s5, s6, s7]

private theorem compIter_eq_iterate (k n : ℕ) : compIter k n = compStep^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [compIter_succ, Function.iterate_succ_apply, ih]

/-- **Minimal `443`-AP Lower Natural Density Theorem (`ap443_lowerNatDensity_gt_19_50`, `[DY3]`)**:
Every residue covered by `ap443List` (`24,904 / 65,536 = 3,113 / 8,192 > 19 / 50`) coalesces in
`k ≤ 16` steps via an explicit `3x + 1` gate `IsPlusGate 3` (`{u, 3u + 1}`), yielding unconditionally:
- `(19 : ℝ) / 50 < (3113 : ℝ) / 8192`;
- `(3113 : ℝ) / 8192 ≤ lowerNatDensity (fun n => ∃ k, compIter k n = compIter k (n + 1))`;
- `(19 : ℝ) / 50 < lowerNatDensity (fun n => ∃ k, compIter k n = compIter k (n + 1))`;
- `(19 : ℝ) / 50 < lowerNatDensity (fun n => ∃ t, collatzIter t n = collatzIter t (n + 1))`
  and `(19 : ℝ) / 50 < lowerNatDensity (fun n => totalStoppingTime n = totalStoppingTime (n + 1))`. -/
theorem ap443_lowerNatDensity_gt_19_50 :
    (19 : ℝ) / 50 < (3113 : ℝ) / 8192 ∧
    (3113 : ℝ) / 8192 ≤ lowerNatDensity (fun n : ℕ => ∃ k : ℕ, compIter k n = compIter k (n + 1)) ∧
    (19 : ℝ) / 50 < lowerNatDensity (fun n : ℕ => ∃ k : ℕ, compIter k n = compIter k (n + 1)) ∧
    (19 : ℝ) / 50 < lowerNatDensity (fun n : ℕ => ∃ t : ℕ, collatzIter t n = collatzIter t (n + 1)) ∧
    (19 : ℝ) / 50 < lowerNatDensity (fun n : ℕ => totalStoppingTime n = totalStoppingTime (n + 1)) ∧
    (∀ p ∈ ap443List, ∀ m : ℕ,
      compOddCount p.1 (2 ^ p.1 * m + p.2) = compOddCount p.1 (2 ^ p.1 * m + p.2 + 1) ∧
      compIter p.1 (2 ^ p.1 * m + p.2) = compIter p.1 (2 ^ p.1 * m + p.2 + 1) ∧
      ∃ t < p.1, IsPlusGate 3 (compIter t (2 ^ p.1 * m + p.2)) (compIter t (2 ^ p.1 * m + p.2 + 1))) := by
  obtain ⟨_, hall, hmem_trie, hdep, hmass, _⟩ := ap443_sound_and_disjoint
  have hmem_all : ∀ p ∈ ap443List,
      1 ≤ p.1 ∧ p.1 ≤ 16 ∧ p.2 < 2 ^ p.1 ∧
      compOddCount p.1 p.2 = compOddCount p.1 (p.2 + 1) ∧
      compIter p.1 p.2 = compIter p.1 (p.2 + 1) := by
    intro p hp
    have he := List.all_eq_true.mp hall p hp
    simp only [isCoalAPEntry, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2, Nat.ble_eq.mp h3, ?_, ?_⟩
    · rwa [← compOddCountFast_eq, ← compOddCountFast_eq]
    · rwa [← compIterFast_eq, ← compIterFast_eq]
  have hap_gate : ∀ p ∈ ap443List, ∀ m : ℕ,
      compOddCount p.1 (2 ^ p.1 * m + p.2) = compOddCount p.1 (2 ^ p.1 * m + p.2 + 1) ∧
      compIter p.1 (2 ^ p.1 * m + p.2) = compIter p.1 (2 ^ p.1 * m + p.2 + 1) ∧
      ∃ t < p.1, IsPlusGate 3 (compIter t (2 ^ p.1 * m + p.2)) (compIter t (2 ^ p.1 * m + p.2 + 1)) := by
    intro p hp m
    obtain ⟨_, _, _, ho, hv⟩ := hmem_all p hp
    have ho' : compOddCount p.1 (2 ^ p.1 * m + p.2) = compOddCount p.1 (2 ^ p.1 * m + p.2 + 1) := by
      rw [add_assoc (2 ^ p.1 * m) p.2 1,
        compOddCount_add_two_pow_mul, compOddCount_add_two_pow_mul, ho]
    have hv' : compIter p.1 (2 ^ p.1 * m + p.2) = compIter p.1 (2 ^ p.1 * m + p.2 + 1) := by
      rw [add_assoc (2 ^ p.1 * m) p.2 1,
        compIter_add_two_pow_mul, compIter_add_two_pow_mul, ho, hv]
    have hv_iter : (compStepPlus 3)^[p.1] (2 ^ p.1 * m + p.2) =
        (compStepPlus 3)^[p.1] (2 ^ p.1 * m + p.2 + 1) := by
      simpa only [compStepPlus_three_eq, ← compIter_eq_iterate] using hv'
    have hgate := (axb_coalesce_passes_through_gate (a := 3) (by norm_num) (by norm_num)).1
      (k := p.1) (x := 2 ^ p.1 * m + p.2) (y := 2 ^ p.1 * m + p.2 + 1) (by omega) hv_iter
    refine ⟨ho', hv', ?_⟩
    simpa only [compStepPlus_three_eq, ← compIter_eq_iterate] using hgate
  let R : Finset ℕ := (Finset.range (2 ^ 16)).filter (fun r => ap443Trie.mem r = true)
  have hR_card : R.card = 24904 := by
    rw [APTrie.card_filter_eq_mass ap443Trie 16 hdep, hmass]
  have hR_sat : ∀ m : ℕ, 2 ^ 16 ≤ m → ∀ r ∈ R,
      (∃ t : ℕ, collatzIter t (2 ^ 16 * m + r) = collatzIter t (2 ^ 16 * m + r + 1)) ∧
      (ReachesOne (2 ^ 16 * m + r) ↔ ReachesOne (2 ^ 16 * m + r + 1)) ∧
      totalStoppingTime (2 ^ 16 * m + r) = totalStoppingTime (2 ^ 16 * m + r + 1) ∧
      (∃ k : ℕ, compIter k (2 ^ 16 * m + r) = compIter k (2 ^ 16 * m + r + 1)) := by
    intro m hm r hr
    have hr_mem : ap443Trie.mem r = true := (Finset.mem_filter.mp hr).2
    obtain ⟨p, hp, hpm⟩ := hmem_trie r hr_mem
    obtain ⟨hk1, hk16, hrp, _, _⟩ := hmem_all p hp
    have hp_mod : p.2 % 2 ^ p.1 = p.2 := Nat.mod_eq_of_lt hrp
    rw [hp_mod] at hpm
    have hr_split : r = 2 ^ p.1 * (r / 2 ^ p.1) + p.2 := by
      rw [← hpm]; exact (Nat.div_add_mod r (2 ^ p.1)).symm
    have hpow : 2 ^ 16 = 2 ^ p.1 * 2 ^ (16 - p.1) := by
      rw [← pow_add, Nat.add_sub_of_le hk16]
    have hn_rew : 2 ^ 16 * m + r = 2 ^ p.1 * (2 ^ (16 - p.1) * m + r / 2 ^ p.1) + p.2 := by
      conv_lhs => rw [hpow, hr_split]
      ring
    obtain ⟨ho', hv', _⟩ := hap_gate p hp (2 ^ (16 - p.1) * m + r / 2 ^ p.1)
    rw [← hn_rew] at ho' hv'
    set T : ℕ := p.1 + compOddCount p.1 (2 ^ 16 * m + r)
    have hcol : collatzIter T (2 ^ 16 * m + r) = collatzIter T (2 ^ 16 * m + r + 1) :=
      collatzIter_eq_of_comp_eq ho' hv'
    have hT_le : T ≤ 32 := by
      have hoc : compOddCount p.1 (2 ^ 16 * m + r) ≤ p.1 := by
        have : ∀ t x, compOddCount t x ≤ t := by
          intro t
          induction t with
          | zero => intro _; simp [compOddCount]
          | succ t ih => intro x; simp only [compOddCount]; have := ih (compStep x); split_ifs <;> omega
        exact this p.1 (2 ^ 16 * m + r)
      dsimp only [T]; omega
    have h2T : 2 ^ T ≤ 2 ^ 16 * m := by
      calc 2 ^ T ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hT_le
        _ = 2 ^ 16 * 2 ^ 16 := by norm_num
        _ ≤ 2 ^ 16 * m := Nat.mul_le_mul_left _ hm
    exact ⟨⟨T, hcol⟩, reachesOne_iff_of_collatzIter_eq hcol,
      totalStoppingTime_eq_of_collatzIter_eq (by omega) (by omega) hcol, ⟨p.1, hv'⟩⟩
  have hdens_all := lowerNatDensity_ge_of_mod_set
    (P := fun n : ℕ =>
      (∃ t : ℕ, collatzIter t n = collatzIter t (n + 1)) ∧
      (ReachesOne n ↔ ReachesOne (n + 1)) ∧
      totalStoppingTime n = totalStoppingTime (n + 1) ∧
      (∃ k : ℕ, compIter k n = compIter k (n + 1)))
    (Nat.one_le_pow 16 2 (by norm_num)) R
    (fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1) (2 ^ 16) hR_sat
  rw [hR_card] at hdens_all
  have hrat : (3113 : ℝ) / 8192 = (24904 : ℝ) / ((2 ^ 16 : ℕ) : ℝ) := by norm_num
  have h19 : (19 : ℝ) / 50 < (3113 : ℝ) / 8192 := by norm_num
  have hdens_comp : (3113 : ℝ) / 8192 ≤
      lowerNatDensity (fun n : ℕ => ∃ k : ℕ, compIter k n = compIter k (n + 1)) := by
    rw [hrat]
    exact le_trans hdens_all (lowerNatDensity_mono_imp fun _ h => h.2.2.2)
  have hdens_col : (3113 : ℝ) / 8192 ≤
      lowerNatDensity (fun n : ℕ => ∃ t : ℕ, collatzIter t n = collatzIter t (n + 1)) := by
    rw [hrat]
    exact le_trans hdens_all (lowerNatDensity_mono_imp fun _ h => h.1)
  have hdens_tst : (3113 : ℝ) / 8192 ≤
      lowerNatDensity (fun n : ℕ => totalStoppingTime n = totalStoppingTime (n + 1)) := by
    rw [hrat]
    exact le_trans hdens_all (lowerNatDensity_mono_imp fun _ h => h.2.2.1)
  exact ⟨h19, hdens_comp, lt_of_lt_of_le h19 hdens_comp, lt_of_lt_of_le h19 hdens_col,
    lt_of_lt_of_le h19 hdens_tst, hap_gate⟩

/-! ### `Syr^s (2m + 1, 2m + 3)`: Impossibility of `s = 1, 2` APs and Earliest `s = 3` Gate (`m ≡ 24 mod 64`) -/

private theorem two_pow_split_mul {a k c : ℕ} (hk : k ≤ a) (hc : 2 ^ k = c) :
    2 ^ a = c * 2 ^ (a - k) := by
  rw [← hc, ← pow_add, Nat.add_sub_of_le hk]

private theorem two_pow_sub_two_pow_le32_cases {A B C : ℕ} (hBA : B < A) (hC1 : 1 ≤ C) (hC32 : C ≤ 32)
    (heq : 2 ^ A - 2 ^ B = C) : B ≤ 5 ∧ A ≤ 6 := by
  have hB : B ≤ 5 := by
    by_contra hB6
    have hB6' : 6 ≤ B := by omega
    have h64B : 2 ^ B = 64 * 2 ^ (B - 6) := two_pow_split_mul hB6' (by norm_num)
    have h64A : 2 ^ A = 64 * 2 ^ (A - 6) := two_pow_split_mul (by omega) (by norm_num)
    omega
  have h2B : 2 ^ B ≤ 32 := Nat.pow_le_pow_right (by norm_num) hB
  have h2A : 2 ^ A ≤ 64 := by omega
  have hA : A ≤ 6 := by
    by_contra hA7
    have : 128 ≤ 2 ^ A := by
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact ⟨hB, hA⟩

private theorem stripTwos_two_pow_mul {v n : ℕ} (hn : 0 < n) :
    stripTwos (2 ^ v * n) = stripTwos n := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ', mul_assoc]
    have hne : 2 * (2 ^ v * n) ≠ 0 := Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by positivity) (by omega))
    have hev : (2 * (2 ^ v * n)) % 2 = 0 := by omega
    rw [stripTwos_even hne hev, Nat.mul_div_right _ (by norm_num)]
    exact ih

private theorem syracuseStep_of_two_pow_mul_odd {n v s : ℕ}
    (h : 3 * n + 1 = 2 ^ v * s) (hs : s % 2 = 1) : syracuseStep n = s := by
  have hs_pos : 0 < s := by omega
  unfold syracuseStep
  rw [h, stripTwos_two_pow_mul hs_pos]
  exact stripTwos_odd_self hs

private theorem syr_one_step_ne (m : ℕ) :
    syracuseIter 1 (2 * m + 1) ≠ syracuseIter 1 (2 * m + 3) := by
  intro heq
  simp only [syracuseIter, Function.iterate_one] at heq
  obtain ⟨u, hu_def⟩ : ∃ u, u = syracuseStep (2 * m + 1) := ⟨_, rfl⟩
  have hu_odd : u % 2 = 1 := by rw [hu_def]; exact syracuseStep_mod_two (2 * m + 1)
  obtain ⟨a, ha_def⟩ : ∃ a, a = syracuseVal (2 * m + 1) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = syracuseVal (2 * m + 3) := ⟨_, rfl⟩
  have ha_pos : 1 ≤ a := by rw [ha_def]; exact syracuseVal_pos (by omega)
  have hb_pos : 1 ≤ b := by rw [hb_def]; exact syracuseVal_pos (by omega)
  have h1 : 2 ^ a * u = 6 * m + 4 := by
    have := syracuseVal_mul_syracuseStep (2 * m + 1); rw [← ha_def, ← hu_def] at this; omega
  have h2 : 2 ^ b * u = 6 * m + 10 := by
    have := syracuseVal_mul_syracuseStep (2 * m + 3); rw [← hb_def, ← heq, ← hu_def] at this; omega
  have h2a_lt : 2 ^ a < 2 ^ b := by
    have hu_pos : 0 < u := by omega
    nlinarith
  have hab : a < b := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2a_lt
  have hmul : 2 ^ a * (2 ^ (b - a) - 1) * u = 6 := by
    have hpow : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab.le]
    have hge1 : 1 ≤ 2 ^ (b - a) := Nat.one_le_two_pow
    zify [hge1]
    have h1Z : ((2 : ℤ) ^ a) * (u : ℤ) = 6 * (m : ℤ) + 4 := by exact_mod_cast h1
    have h2Z : ((2 : ℤ) ^ b) * (u : ℤ) = 6 * (m : ℤ) + 10 := by exact_mod_cast h2
    have hpZ : (2 : ℤ) ^ b = (2 : ℤ) ^ a * (2 : ℤ) ^ (b - a) := by exact_mod_cast hpow
    nlinarith
  have hu_dvd : u ∣ 6 := ⟨2 ^ a * (2 ^ (b - a) - 1), by linarith⟩
  have hu_le : u ≤ 6 := Nat.le_of_dvd (by norm_num) hu_dvd
  have h3_ndvd : u % 3 ≠ 0 := by
    intro h3
    have hmod : (2 ^ a * u) % 3 = 0 := by rw [Nat.mul_mod, h3, mul_zero, Nat.zero_mod]
    omega
  have hu_mod := Nat.mod_eq_zero_of_dvd hu_dvd
  have hu_eq1 : u = 1 := by interval_cases u <;> omega
  subst hu_eq1
  rw [mul_one] at h1 hmul
  have ha_ge2 : 4 ≤ 2 ^ a := by omega
  have h2a_dvd : 2 ^ a ∣ 6 := ⟨2 ^ (b - a) - 1, by linarith⟩
  have h2a_le : 2 ^ a ≤ 6 := Nat.le_of_dvd (by norm_num) h2a_dvd
  have h4_or : a = 2 ∨ 3 ≤ a := by
    by_cases h : a ≤ 1
    · have : 2 ^ a ≤ 2 := Nat.pow_le_pow_right (by norm_num) h; omega
    · omega
  rcases h4_or with rfl | ha3
  · norm_num at h2a_dvd
  · have : 8 ≤ 2 ^ a := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha3
    omega

private theorem pow_add_lt_of_sub_mul_pos {A B u C : ℕ} (hC : 0 < C)
    (heq : (2 : ℤ) ^ A * (u : ℤ) - (2 : ℤ) ^ B * (u : ℤ) = (C : ℤ)) : B < A := by
  by_contra hle
  have hpow : (2 : ℤ) ^ A ≤ (2 : ℤ) ^ B := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : (2 : ℤ) ^ A * (u : ℤ) ≤ (2 : ℤ) ^ B * (u : ℤ) :=
    mul_le_mul_of_nonneg_right hpow (Int.natCast_nonneg u)
  omega

private theorem nat_mul_sub_of_int_eq {A B u C : ℕ} (hBA : B < A)
    (heq : (2 : ℤ) ^ A * (u : ℤ) - (2 : ℤ) ^ B * (u : ℤ) = (C : ℤ)) :
    u * (2 ^ A - 2 ^ B) = C := by
  have hpow : 2 ^ B ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hBA.le
  zify [hpow]
  rw [mul_sub]
  linarith

private theorem syr_two_step_even_a1_le4 {m a1 a2 b2 x1 u : ℕ} (hm : 2 ≤ m)
    (ha1_2 : 2 ≤ a1) (ha1_4 : a1 ≤ 4) (hu_odd : u % 2 = 1) (h3_nu : u % 3 ≠ 0)
    (h1 : 2 ^ a1 * x1 = 6 * m + 4) (h3 : 2 ^ a2 * u = 3 * x1 + 1)
    (heq_main : (2 : ℤ) ^ (1 + b2) * (u : ℤ) - (2 : ℤ) ^ (a1 + a2) * (u : ℤ) =
      18 + (2 : ℤ) ^ 1 - (2 : ℤ) ^ a1) : False := by
  interval_cases a1
  · have heq16 : (2 : ℤ) ^ (1 + b2) * (u : ℤ) - (2 : ℤ) ^ (2 + a2) * (u : ℤ) = ((16 : ℕ) : ℤ) := by
      norm_num at heq_main ⊢; exact heq_main
    have hlt := pow_add_lt_of_sub_mul_pos (by norm_num) heq16
    have hnat := nat_mul_sub_of_int_eq hlt heq16
    have hu_le : u ≤ 16 := Nat.le_of_dvd (by norm_num) ⟨2 ^ (1 + b2) - 2 ^ (2 + a2), by linarith⟩
    have hu_mod := Nat.mod_eq_zero_of_dvd (⟨2 ^ (1 + b2) - 2 ^ (2 + a2), by linarith⟩ : u ∣ 16)
    have hu1 : u = 1 := by interval_cases u <;> omega
    subst hu1; rw [one_mul] at hnat
    have hbds := two_pow_sub_two_pow_le32_cases hlt (by norm_num) (by norm_num) hnat
    have ha2_4 : a2 ≤ 4 := by omega
    have hb2_5 : b2 ≤ 5 := by omega
    interval_cases a2 <;> interval_cases b2 <;>
      first | (norm_num at hnat; done) | (norm_num at h1 h3; omega)
  · have heq12 : (2 : ℤ) ^ (1 + b2) * (u : ℤ) - (2 : ℤ) ^ (3 + a2) * (u : ℤ) = ((12 : ℕ) : ℤ) := by
      norm_num at heq_main ⊢; exact heq_main
    have hlt := pow_add_lt_of_sub_mul_pos (by norm_num) heq12
    have hnat := nat_mul_sub_of_int_eq hlt heq12
    have hu_le : u ≤ 12 := Nat.le_of_dvd (by norm_num) ⟨2 ^ (1 + b2) - 2 ^ (3 + a2), by linarith⟩
    have hu_mod := Nat.mod_eq_zero_of_dvd (⟨2 ^ (1 + b2) - 2 ^ (3 + a2), by linarith⟩ : u ∣ 12)
    have hu1 : u = 1 := by interval_cases u <;> omega
    subst hu1; rw [one_mul] at hnat
    have hbds := two_pow_sub_two_pow_le32_cases hlt (by norm_num) (by norm_num) hnat
    have ha2_3 : a2 ≤ 3 := by omega
    have hb2_5 : b2 ≤ 5 := by omega
    interval_cases a2 <;> interval_cases b2 <;> norm_num at hnat
  · have heq4 : (2 : ℤ) ^ (1 + b2) * (u : ℤ) - (2 : ℤ) ^ (4 + a2) * (u : ℤ) = ((4 : ℕ) : ℤ) := by
      norm_num at heq_main ⊢; exact heq_main
    have hlt := pow_add_lt_of_sub_mul_pos (by norm_num) heq4
    have hnat := nat_mul_sub_of_int_eq hlt heq4
    have hu_le : u ≤ 4 := Nat.le_of_dvd (by norm_num) ⟨2 ^ (1 + b2) - 2 ^ (4 + a2), by linarith⟩
    have hu_mod := Nat.mod_eq_zero_of_dvd (⟨2 ^ (1 + b2) - 2 ^ (4 + a2), by linarith⟩ : u ∣ 4)
    have hu1 : u = 1 := by interval_cases u <;> omega
    subst hu1; rw [one_mul] at hnat
    have hbds := two_pow_sub_two_pow_le32_cases hlt (by norm_num) (by norm_num) hnat
    have ha2_2 : a2 ≤ 2 := by omega
    have hb2_5 : b2 ≤ 5 := by omega
    interval_cases a2 <;> interval_cases b2 <;> norm_num at hnat

private theorem syr_two_step_odd_b1_le4 {m b1 a2 b2 x1 u : ℕ} (hm : 2 ≤ m)
    (hm_odd : m % 2 = 1)
    (hb1_2 : 2 ≤ b1) (hb1_4 : b1 ≤ 4) (hu_odd : u % 2 = 1) (h3_nu : u % 3 ≠ 0)
    (h1 : 2 * x1 = 6 * m + 4) (h3 : 2 ^ a2 * u = 3 * x1 + 1)
    (heq_main : (2 : ℤ) ^ (b1 + b2) * (u : ℤ) - (2 : ℤ) ^ (1 + a2) * (u : ℤ) =
      18 + (2 : ℤ) ^ b1 - (2 : ℤ) ^ 1) : False := by
  have hx1_ge : 11 ≤ x1 := by omega
  interval_cases b1
  · have heq20 : (2 : ℤ) ^ (2 + b2) * (u : ℤ) - (2 : ℤ) ^ (1 + a2) * (u : ℤ) = ((20 : ℕ) : ℤ) := by
      norm_num at heq_main ⊢; exact heq_main
    have hlt := pow_add_lt_of_sub_mul_pos (by norm_num) heq20
    have hnat := nat_mul_sub_of_int_eq hlt heq20
    have hu_le : u ≤ 20 := Nat.le_of_dvd (by norm_num) ⟨2 ^ (2 + b2) - 2 ^ (1 + a2), by linarith⟩
    have hu_mod := Nat.mod_eq_zero_of_dvd (⟨2 ^ (2 + b2) - 2 ^ (1 + a2), by linarith⟩ : u ∣ 20)
    have hu_cases : u = 1 ∨ u = 5 := by interval_cases u <;> omega
    rcases hu_cases with rfl | rfl
    · rw [one_mul] at hnat
      have hbds := two_pow_sub_two_pow_le32_cases hlt (by norm_num) (by norm_num) hnat
      have ha2_4 : a2 ≤ 4 := by omega
      have hb2_4 : b2 ≤ 4 := by omega
      interval_cases a2 <;> interval_cases b2 <;> norm_num at hnat
    · have hdiv5 : 2 ^ (2 + b2) - 2 ^ (1 + a2) = 4 := by omega
      have hbds := two_pow_sub_two_pow_le32_cases hlt (by norm_num) (by norm_num) hdiv5
      have ha2_4 : a2 ≤ 4 := by omega
      have hb2_4 : b2 ≤ 4 := by omega
      interval_cases a2 <;> interval_cases b2 <;>
        first | (norm_num at hdiv5; done) | (norm_num at h3; omega)
  · have heq24 : (2 : ℤ) ^ (3 + b2) * (u : ℤ) - (2 : ℤ) ^ (1 + a2) * (u : ℤ) = ((24 : ℕ) : ℤ) := by
      norm_num at heq_main ⊢; exact heq_main
    have hlt := pow_add_lt_of_sub_mul_pos (by norm_num) heq24
    have hnat := nat_mul_sub_of_int_eq hlt heq24
    have hu_le : u ≤ 24 := Nat.le_of_dvd (by norm_num) ⟨2 ^ (3 + b2) - 2 ^ (1 + a2), by linarith⟩
    have hu_mod := Nat.mod_eq_zero_of_dvd (⟨2 ^ (3 + b2) - 2 ^ (1 + a2), by linarith⟩ : u ∣ 24)
    have hu1 : u = 1 := by interval_cases u <;> omega
    subst hu1; rw [one_mul] at hnat
    have hbds := two_pow_sub_two_pow_le32_cases hlt (by norm_num) (by norm_num) hnat
    have ha2_4 : a2 ≤ 4 := by omega
    have hb2_3 : b2 ≤ 3 := by omega
    interval_cases a2 <;> interval_cases b2 <;>
      first | (norm_num at hnat; done) | (norm_num at h3; omega)
  · have heq32 : (2 : ℤ) ^ (4 + b2) * (u : ℤ) - (2 : ℤ) ^ (1 + a2) * (u : ℤ) = ((32 : ℕ) : ℤ) := by
      norm_num at heq_main ⊢; exact heq_main
    have hlt := pow_add_lt_of_sub_mul_pos (by norm_num) heq32
    have hnat := nat_mul_sub_of_int_eq hlt heq32
    have hu_le : u ≤ 32 := Nat.le_of_dvd (by norm_num) ⟨2 ^ (4 + b2) - 2 ^ (1 + a2), by linarith⟩
    have hu_mod := Nat.mod_eq_zero_of_dvd (⟨2 ^ (4 + b2) - 2 ^ (1 + a2), by linarith⟩ : u ∣ 32)
    have hu1 : u = 1 := by interval_cases u <;> omega
    subst hu1; rw [one_mul] at hnat
    have hbds := two_pow_sub_two_pow_le32_cases hlt (by norm_num) (by norm_num) hnat
    have ha2_4 : a2 ≤ 4 := by omega
    have hb2_2 : b2 ≤ 2 := by omega
    interval_cases a2 <;> interval_cases b2 <;>
      first | (norm_num at hnat; done) | (norm_num at h3; omega)

private theorem syr_two_step_ne_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    syracuseIter 2 (2 * m + 1) ≠ syracuseIter 2 (2 * m + 3) := by
  intro heq
  simp only [syracuseIter, Function.iterate_succ_apply'] at heq
  obtain ⟨x1, hx1_def⟩ : ∃ x1, x1 = syracuseStep (2 * m + 1) := ⟨_, rfl⟩
  obtain ⟨y1, hy1_def⟩ : ∃ y1, y1 = syracuseStep (2 * m + 3) := ⟨_, rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u, u = syracuseStep x1 := ⟨_, rfl⟩
  have hu_eq : u = syracuseStep y1 := by rw [hu_def, hx1_def, hy1_def]; exact heq
  have hx1_odd : x1 % 2 = 1 := by rw [hx1_def]; exact syracuseStep_mod_two (2 * m + 1)
  have hy1_odd : y1 % 2 = 1 := by rw [hy1_def]; exact syracuseStep_mod_two (2 * m + 3)
  have hu_odd : u % 2 = 1 := by rw [hu_def, hx1_def]; exact syracuseStep_mod_two _
  have hu_pos : 1 ≤ u := by rw [hu_def, hx1_def]; exact syracuseStep_pos _
  obtain ⟨a1, ha1_def⟩ : ∃ a1, a1 = syracuseVal (2 * m + 1) := ⟨_, rfl⟩
  obtain ⟨b1, hb1_def⟩ : ∃ b1, b1 = syracuseVal (2 * m + 3) := ⟨_, rfl⟩
  obtain ⟨a2, ha2_def⟩ : ∃ a2, a2 = syracuseVal x1 := ⟨_, rfl⟩
  obtain ⟨b2, hb2_def⟩ : ∃ b2, b2 = syracuseVal y1 := ⟨_, rfl⟩
  have ha1_pos : 1 ≤ a1 := by rw [ha1_def]; exact syracuseVal_pos (by omega)
  have hb1_pos : 1 ≤ b1 := by rw [hb1_def]; exact syracuseVal_pos (by omega)
  have ha2_pos : 1 ≤ a2 := by rw [ha2_def]; exact syracuseVal_pos hx1_odd
  have hb2_pos : 1 ≤ b2 := by rw [hb2_def]; exact syracuseVal_pos hy1_odd
  have h1 : 2 ^ a1 * x1 = 6 * m + 4 := by
    have := syracuseVal_mul_syracuseStep (2 * m + 1); rw [← ha1_def, ← hx1_def] at this; omega
  have h2 : 2 ^ b1 * y1 = 6 * m + 10 := by
    have := syracuseVal_mul_syracuseStep (2 * m + 3); rw [← hb1_def, ← hy1_def] at this; omega
  have h3 : 2 ^ a2 * u = 3 * x1 + 1 := by
    have := syracuseVal_mul_syracuseStep x1; rw [← ha2_def, ← hu_def] at this; exact this
  have h4 : 2 ^ b2 * u = 3 * y1 + 1 := by
    have := syracuseVal_mul_syracuseStep y1; rw [← hb2_def, ← hu_eq] at this; exact this
  have h3_nu : u % 3 ≠ 0 := by
    intro h
    have hmod : (2 ^ a2 * u) % 3 = 0 := by rw [Nat.mul_mod, h, mul_zero, Nat.zero_mod]
    omega
  clear hx1_def hy1_def hu_def hu_eq ha1_def hb1_def ha2_def hb2_def heq
  have heq_main : (2 : ℤ) ^ (b1 + b2) * (u : ℤ) - (2 : ℤ) ^ (a1 + a2) * (u : ℤ) =
      18 + (2 : ℤ) ^ b1 - (2 : ℤ) ^ a1 := by
    have h1Z : (2 : ℤ) ^ a1 * (x1 : ℤ) = 6 * (m : ℤ) + 4 := by exact_mod_cast h1
    have h2Z : (2 : ℤ) ^ b1 * (y1 : ℤ) = 6 * (m : ℤ) + 10 := by exact_mod_cast h2
    have h3Z : (2 : ℤ) ^ a2 * (u : ℤ) = 3 * (x1 : ℤ) + 1 := by exact_mod_cast h3
    have h4Z : (2 : ℤ) ^ b2 * (u : ℤ) = 3 * (y1 : ℤ) + 1 := by exact_mod_cast h4
    calc (2 : ℤ) ^ (b1 + b2) * (u : ℤ) - (2 : ℤ) ^ (a1 + a2) * (u : ℤ)
        = (2 : ℤ) ^ b1 * ((2 : ℤ) ^ b2 * (u : ℤ)) - (2 : ℤ) ^ a1 * ((2 : ℤ) ^ a2 * (u : ℤ)) := by
            rw [pow_add, pow_add]; ring
      _ = (2 : ℤ) ^ b1 * (3 * (y1 : ℤ) + 1) - (2 : ℤ) ^ a1 * (3 * (x1 : ℤ) + 1) := by rw [h3Z, h4Z]
      _ = 3 * ((2 : ℤ) ^ b1 * (y1 : ℤ) - (2 : ℤ) ^ a1 * (x1 : ℤ)) + (2 : ℤ) ^ b1 - (2 : ℤ) ^ a1 := by ring
      _ = 18 + (2 : ℤ) ^ b1 - (2 : ℤ) ^ a1 := by rw [h1Z, h2Z]; ring
  rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
  · -- m even, m ≥ 2 => b1 = 1, a1 ≥ 2
    have hb1_eq1 : b1 = 1 := by
      by_contra hne
      have hb2 : 2 ≤ b1 := by omega
      have h4d : 2 ^ b1 = 4 * 2 ^ (b1 - 2) := two_pow_split_mul hb2 (by norm_num)
      rw [h4d, mul_assoc] at h2
      omega
    subst hb1_eq1
    have ha1_ge2 : 2 ≤ a1 := by
      by_contra hlt
      have ha1_1 : a1 = 1 := by omega
      subst ha1_1; simp only [pow_one] at h1; omega
    by_cases ha1_le4 : a1 ≤ 4
    · exact syr_two_step_even_a1_le4 hm ha1_ge2 ha1_le4 hu_odd h3_nu h1 h3 heq_main
    · have ha1_ge5 : 5 ≤ a1 := by omega
      have h2a1_ge : 32 ≤ 2 ^ a1 := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ a1 := Nat.pow_le_pow_right (by norm_num) ha1_ge5
      have h8_ndvd : (2 ^ a1 - 20) % 8 = 4 := by
        have hsplit : 2 ^ a1 = 8 * 2 ^ (a1 - 3) := two_pow_split_mul (by omega) (by norm_num)
        have hge4 : 4 ≤ 2 ^ (a1 - 3) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (a1 - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [hsplit]; omega
      have h8_a1a2 : 8 ∣ 2 ^ (a1 + a2) :=
        ⟨2 ^ (a1 + a2 - 3), two_pow_split_mul (by omega) (by norm_num)⟩
      have hb2_eq1 : b2 = 1 := by
        by_contra hb2_ne
        have hb2_2 : 2 ≤ b2 := by omega
        have h8_b2 : 8 ∣ 2 ^ (1 + b2) :=
          ⟨2 ^ (1 + b2 - 3), two_pow_split_mul (by omega) (by norm_num)⟩
        have heq_posZ : (2 : ℤ) ^ (a1 + a2) * (u : ℤ) - (2 : ℤ) ^ (1 + b2) * (u : ℤ) =
            ((2 ^ a1 - 20 : ℕ) : ℤ) := by
          zify [show 20 ≤ 2 ^ a1 by omega]; linarith
        have hgt := pow_add_lt_of_sub_mul_pos (by omega : 0 < 2 ^ a1 - 20) heq_posZ
        have heq_pos := nat_mul_sub_of_int_eq hgt heq_posZ
        have hpow_lt : 2 ^ (1 + b2) < 2 ^ (a1 + a2) := Nat.pow_lt_pow_right (by norm_num) hgt
        rcases h8_a1a2 with ⟨k1, hk1⟩; rcases h8_b2 with ⟨k2, hk2⟩
        have hdiv8 : 8 ∣ u * (2 ^ (a1 + a2) - 2 ^ (1 + b2)) := by
          refine ⟨u * (k1 - k2), ?_⟩
          have hsub_n : 2 ^ (a1 + a2) - 2 ^ (1 + b2) = 8 * (k1 - k2) := by
            rw [Nat.mul_sub_left_distrib, ← hk1, ← hk2]
          rw [hsub_n]; ring
        have hmod8 := Nat.mod_eq_zero_of_dvd hdiv8
        rw [heq_pos] at hmod8
        omega
      subst hb2_eq1
      have hpow_big : 2 * 2 ^ a1 ≤ 2 ^ (a1 + a2) := by
        calc 2 * 2 ^ a1 = 2 ^ a1 * 2 ^ 1 := by ring
          _ ≤ 2 ^ a1 * 2 ^ a2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ha2_pos)
          _ = 2 ^ (a1 + a2) := (pow_add 2 a1 a2).symm
      have h4Z : (2 : ℤ) ^ (1 + 1 : ℕ) = 4 := by norm_num
      have h2Z : (2 : ℤ) ^ 1 = 2 := by norm_num
      rw [h4Z, h2Z] at heq_main
      have heqZ : (u : ℤ) * ((2 : ℤ) ^ (a1 + a2) - 4) = (2 : ℤ) ^ a1 - 20 := by
        rw [mul_sub]; linarith
      have h4_le : (4 : ℤ) ≤ (2 : ℤ) ^ (a1 + a2) := by
        exact_mod_cast (by calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (a1 + a2) := Nat.pow_le_pow_right (by norm_num) (by omega))
      have hp_Z : 2 * (2 : ℤ) ^ a1 ≤ (2 : ℤ) ^ (a1 + a2) := by exact_mod_cast hpow_big
      have huZ : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu_pos
      have hmul_le : (2 : ℤ) ^ (a1 + a2) - 4 ≤ (u : ℤ) * ((2 : ℤ) ^ (a1 + a2) - 4) :=
        le_mul_of_one_le_left (by linarith) huZ
      have h32Z : (32 : ℤ) ≤ (2 : ℤ) ^ a1 := by exact_mod_cast h2a1_ge
      linarith
  · -- m odd, m ≥ 2 => a1 = 1, b1 ≥ 2
    have ha1_eq1 : a1 = 1 := by
      by_contra hne
      have ha2 : 2 ≤ a1 := by omega
      have h4d : 2 ^ a1 = 4 * 2 ^ (a1 - 2) := two_pow_split_mul ha2 (by norm_num)
      rw [h4d, mul_assoc] at h1
      omega
    subst ha1_eq1
    have h1' : 2 * x1 = 6 * m + 4 := by simpa only [pow_one] using h1
    have hb1_ge2 : 2 ≤ b1 := by
      by_contra hlt
      have hb1_1 : b1 = 1 := by omega
      subst hb1_1; simp only [pow_one] at h2; omega
    by_cases hb1_le4 : b1 ≤ 4
    · exact syr_two_step_odd_b1_le4 hm hm1 hb1_ge2 hb1_le4 hu_odd h3_nu h1' h3 heq_main
    · have hb1_ge5 : 5 ≤ b1 := by omega
      have h16_rhs : (16 + 2 ^ b1) % 32 = 16 := by
        have hsplit : 2 ^ b1 = 32 * 2 ^ (b1 - 5) := two_pow_split_mul hb1_ge5 (by norm_num)
        rw [hsplit]; omega
      have h32_b1b2 : 32 ∣ 2 ^ (b1 + b2) :=
        ⟨2 ^ (b1 + b2 - 5), two_pow_split_mul (by omega) (by norm_num)⟩
      have heq_posZ : (2 : ℤ) ^ (b1 + b2) * (u : ℤ) - (2 : ℤ) ^ (1 + a2) * (u : ℤ) =
          ((16 + 2 ^ b1 : ℕ) : ℤ) := by
        push_cast; norm_num at heq_main ⊢; linarith
      have ha2_eq3 : a2 = 3 := by
        by_contra ha2_ne
        have hlt := pow_add_lt_of_sub_mul_pos (by positivity : 0 < 16 + 2 ^ b1) heq_posZ
        have heq_pos := nat_mul_sub_of_int_eq hlt heq_posZ
        rcases (show a2 ≤ 2 ∨ 4 ≤ a2 by omega) with ha2_le2 | ha2_ge4
        · have hdiv16 : 16 ∣ 16 + 2 ^ b1 := by
            have hsplit16 : 2 ^ b1 = 16 * 2 ^ (b1 - 4) := two_pow_split_mul (by omega) (by norm_num)
            exact ⟨1 + 2 ^ (b1 - 4), by rw [hsplit16]; ring⟩
          have h16_b : 16 ∣ 2 ^ (b1 + b2) := dvd_trans (by norm_num : 16 ∣ 32) h32_b1b2
          rcases h16_b with ⟨kb, hkb⟩; rcases hdiv16 with ⟨kr, hkr⟩
          have hpow_le : 2 ^ (1 + a2) ≤ 2 ^ (b1 + b2) := Nat.pow_le_pow_right (by norm_num) hlt.le
          have hu_le : u * 2 ^ (1 + a2) ≤ u * 2 ^ (b1 + b2) := Nat.mul_le_mul_left u hpow_le
          have hu_split : u * 2 ^ (b1 + b2) - u * 2 ^ (1 + a2) = 16 + 2 ^ b1 := by
            rw [← Nat.mul_sub_left_distrib, heq_pos]
          have h16_diff : 16 ∣ u * 2 ^ (1 + a2) := by
            refine ⟨u * kb - kr, ?_⟩
            rw [Nat.mul_sub_left_distrib, ← hkr, ← hu_split]
            have hmul_assoc : 16 * (u * kb) = u * (16 * kb) := by ring
            rw [hmul_assoc, ← hkb]
            exact (Nat.sub_sub_self hu_le).symm
          rcases h16_diff with ⟨k, hk⟩
          interval_cases a2 <;> norm_num at hk <;> omega
        · have h32_a : 32 ∣ 2 ^ (1 + a2) :=
            ⟨2 ^ (1 + a2 - 5), two_pow_split_mul (by omega) (by norm_num)⟩
          rcases h32_b1b2 with ⟨k1, hk1⟩; rcases h32_a with ⟨k2, hk2⟩
          have h32_rhs : 32 ∣ 16 + 2 ^ b1 := by
            refine ⟨u * (k1 - k2), ?_⟩
            have hsub_n : 2 ^ (b1 + b2) - 2 ^ (1 + a2) = 32 * (k1 - k2) := by
              rw [Nat.mul_sub_left_distrib, ← hk1, ← hk2]
            rw [← heq_pos, hsub_n]; ring
          have hmod32 := Nat.mod_eq_zero_of_dvd h32_rhs
          rw [h16_rhs] at hmod32
          norm_num at hmod32
      subst ha2_eq3
      have h16_1 : (2 : ℤ) ^ (1 + 3 : ℕ) = 16 := by norm_num
      have h2_b : (2 : ℤ) ^ b1 = 16 * (2 : ℤ) ^ (b1 - 4) := by
        exact_mod_cast two_pow_split_mul (by omega : 4 ≤ b1) (by norm_num : 2 ^ 4 = 16)
      have h2_bb : (2 : ℤ) ^ (b1 + b2) = 16 * (2 : ℤ) ^ b2 * (2 : ℤ) ^ (b1 - 4) := by
        rw [pow_add, h2_b]; ring
      have heq16 : (u : ℤ) * ((2 : ℤ) ^ b2 * (2 : ℤ) ^ (b1 - 4) - 1) = 1 + (2 : ℤ) ^ (b1 - 4) := by
        rw [h16_1, h2_b, h2_bb] at heq_main
        have hmul16 : 16 * ((u : ℤ) * ((2 : ℤ) ^ b2 * (2 : ℤ) ^ (b1 - 4) - 1)) =
            16 * (1 + (2 : ℤ) ^ (b1 - 4)) := by
          calc 16 * ((u : ℤ) * ((2 : ℤ) ^ b2 * (2 : ℤ) ^ (b1 - 4) - 1))
              = 16 * (2 : ℤ) ^ b2 * (2 : ℤ) ^ (b1 - 4) * ↑u - 16 * ↑u := by ring
            _ = 18 + 16 * (2 : ℤ) ^ (b1 - 4) - (2 : ℤ) ^ 1 := heq_main
            _ = 16 * (1 + (2 : ℤ) ^ (b1 - 4)) := by norm_num; ring
        linarith
      have h2_b1m4 : (2 : ℤ) ≤ (2 : ℤ) ^ (b1 - 4) := by
        exact_mod_cast (by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (b1 - 4) := Nat.pow_le_pow_right (by norm_num) (by omega))
      by_cases hb2_1 : b2 = 1
      · subst hb2_1
        have hu_ge2 : 2 ≤ u := by
          have : 2 * u = 3 * y1 + 1 := by simpa only [pow_one] using h4
          omega
        have hu_ge3 : 3 ≤ u := by omega
        have huZ : (3 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu_ge3
        have h2p1 : (2 : ℤ) ^ 1 = 2 := by norm_num
        rw [h2p1] at heq16
        have hmul_ge : 3 * (2 * (2 : ℤ) ^ (b1 - 4) - 1) ≤
            (u : ℤ) * (2 * (2 : ℤ) ^ (b1 - 4) - 1) :=
          mul_le_mul_of_nonneg_right huZ (by linarith)
        linarith
      · have hb2_2 : 2 ≤ b2 := by omega
        have h2b2_4 : (4 : ℤ) ≤ (2 : ℤ) ^ b2 := by
          exact_mod_cast (by calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ b2 := Nat.pow_le_pow_right (by norm_num) hb2_2)
        have hprod_ge : 4 * (2 : ℤ) ^ (b1 - 4) ≤ (2 : ℤ) ^ b2 * (2 : ℤ) ^ (b1 - 4) :=
          mul_le_mul_of_nonneg_right h2b2_4 (by linarith)
        have huZ : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu_pos
        have hmul_le : (2 : ℤ) ^ b2 * (2 : ℤ) ^ (b1 - 4) - 1 ≤
            (u : ℤ) * ((2 : ℤ) ^ b2 * (2 : ℤ) ^ (b1 - 4) - 1) :=
          le_mul_of_one_le_left (by linarith) huZ
        linarith

/-- **Zero `s = 1, 2` Coalescence Theorem for Adjacent Odd Pairs `(2m + 1, 2m + 3)` (`[DY3]`)**:
1. For ALL `m : ℕ`, `syracuseIter 1 (2 * m + 1) ≠ syracuseIter 1 (2 * m + 3)` (zero solutions at `s = 1`);
2. For ALL `m : ℕ`, `syracuseIter 2 (2 * m + 1) = syracuseIter 2 (2 * m + 3) ↔ m = 0 ∨ m = 1`
   (in particular `2 ≤ m → syracuseIter 2 (2 * m + 1) ≠ syracuseIter 2 (2 * m + 3)`);
3. ZERO `2`-adic arithmetic progressions `m ≡ r (mod 2^k)` (`k ≥ 1`) coalesce in `1` or `2` Syracuse steps! -/
theorem syr_adjacent_odd_no_s1_s2 :
    (∀ m : ℕ, syracuseIter 1 (2 * m + 1) ≠ syracuseIter 1 (2 * m + 3)) ∧
    (∀ m : ℕ, (syracuseIter 2 (2 * m + 1) = syracuseIter 2 (2 * m + 3) ↔ m = 0 ∨ m = 1)) ∧
    (∀ m : ℕ, 2 ≤ m → syracuseIter 2 (2 * m + 1) ≠ syracuseIter 2 (2 * m + 3)) ∧
    (∀ k r s : ℕ, 1 ≤ k → 1 ≤ s → s ≤ 2 →
      ¬ ∀ q : ℕ, syracuseIter s (2 * (2 ^ k * q + r) + 1) =
        syracuseIter s (2 * (2 ^ k * q + r) + 3)) := by
  have hm0 : syracuseIter 2 1 = syracuseIter 2 3 := by rfl
  have hm1 : syracuseIter 2 3 = syracuseIter 2 5 := by rfl
  refine ⟨syr_one_step_ne, ?_, fun _ hm => syr_two_step_ne_of_two_le hm, ?_⟩
  · intro m
    constructor
    · intro h
      by_contra hne
      exact syr_two_step_ne_of_two_le (by omega) h
    · rintro (rfl | rfl) <;> [exact hm0; exact hm1]
  · intro k r s hk hs1 hs2 hall
    have hs_cases : s = 1 ∨ s = 2 := by omega
    rcases hs_cases with rfl | rfl
    · exact syr_one_step_ne (2 ^ k * 1 + r) (hall 1)
    · have hge2 : 2 ≤ 2 ^ k * 1 + r := by
        have h2k : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        omega
      exact syr_two_step_ne_of_two_le hge2 (hall 1)

/-- **Earliest `Syr^s (2m + 1, 2m + 3)` Coalescence Family (`s = 3, m ≡ 24 mod 64`, `[DY3]`)**:
For EVERY `q : ℕ`, setting `m := 64 * q + 24` (`2 * m + 1 = 128 * q + 49`, `2 * m + 3 = 128 * q + 51`):
BOTH `2 * m + 1` and `2 * m + 3` land on the EXACT SAME odd integer `stripTwos (27 * q + 11)` after
`3` accelerated Syracuse steps!
Consequently, adjacent odd pairs `(2m + 1, 2m + 3)` coalesce within `s ≤ 3` Syracuse steps with
lower natural density `≥ 1 / 64` (in `m : ℕ`). -/
theorem syr_adjacent_odd_s3_m24_mod64 :
    (∀ q : ℕ,
      2 * (64 * q + 24) + 1 = 128 * q + 49 ∧
      2 * (64 * q + 24) + 3 = 128 * q + 51 ∧
      syracuseIter 3 (2 * (64 * q + 24) + 1) = stripTwos (27 * q + 11) ∧
      syracuseIter 3 (2 * (64 * q + 24) + 3) = stripTwos (27 * q + 11) ∧
      syracuseIter 3 (2 * (64 * q + 24) + 1) = syracuseIter 3 (2 * (64 * q + 24) + 3)) ∧
    ((1 : ℝ) / 64 ≤ lowerNatDensity (fun m : ℕ =>
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ 3 ∧ syracuseIter s (2 * m + 1) = syracuseIter s (2 * m + 3))) := by
  have hq_all : ∀ q : ℕ,
      2 * (64 * q + 24) + 1 = 128 * q + 49 ∧
      2 * (64 * q + 24) + 3 = 128 * q + 51 ∧
      syracuseIter 3 (2 * (64 * q + 24) + 1) = stripTwos (27 * q + 11) ∧
      syracuseIter 3 (2 * (64 * q + 24) + 3) = stripTwos (27 * q + 11) ∧
      syracuseIter 3 (2 * (64 * q + 24) + 1) = syracuseIter 3 (2 * (64 * q + 24) + 3) := by
    intro q
    have ha1 : syracuseStep (128 * q + 49) = 96 * q + 37 :=
      syracuseStep_of_two_pow_mul_odd (v := 2) (by ring) (by omega)
    have ha2 : syracuseStep (96 * q + 37) = 18 * q + 7 :=
      syracuseStep_of_two_pow_mul_odd (v := 4) (by ring) (by omega)
    have ha3 : syracuseStep (18 * q + 7) = stripTwos (27 * q + 11) := by
      unfold syracuseStep
      rw [show 3 * (18 * q + 7) + 1 = 2 ^ 1 * (27 * q + 11) by ring]
      exact stripTwos_two_pow_mul (by omega)
    have hb1 : syracuseStep (128 * q + 51) = 192 * q + 77 :=
      syracuseStep_of_two_pow_mul_odd (v := 1) (by ring) (by omega)
    have hb2 : syracuseStep (192 * q + 77) = 72 * q + 29 :=
      syracuseStep_of_two_pow_mul_odd (v := 3) (by ring) (by omega)
    have hb3 : syracuseStep (72 * q + 29) = stripTwos (27 * q + 11) := by
      unfold syracuseStep
      rw [show 3 * (72 * q + 29) + 1 = 2 ^ 3 * (27 * q + 11) by ring]
      exact stripTwos_two_pow_mul (by omega)
    have hL : syracuseIter 3 (2 * (64 * q + 24) + 1) = stripTwos (27 * q + 11) := by
      rw [show 2 * (64 * q + 24) + 1 = 128 * q + 49 by omega]
      unfold syracuseIter
      rw [show (3 : ℕ) = 1 + (1 + 1) from rfl, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one, ha1, ha2, ha3]
    have hR : syracuseIter 3 (2 * (64 * q + 24) + 3) = stripTwos (27 * q + 11) := by
      rw [show 2 * (64 * q + 24) + 3 = 128 * q + 51 by omega]
      unfold syracuseIter
      rw [show (3 : ℕ) = 1 + (1 + 1) from rfl, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one, hb1, hb2, hb3]
    exact ⟨by omega, by omega, hL, hR, hL.trans hR.symm⟩
  refine ⟨hq_all, ?_⟩
  have hge := lowerNatDensity_ge_of_mod_set (M := 64) (by norm_num) {24}
    (fun r hr => by rw [Finset.mem_singleton] at hr; subst hr; norm_num) 0
    (P := fun m : ℕ => ∃ s : ℕ, 1 ≤ s ∧ s ≤ 3 ∧ syracuseIter s (2 * m + 1) = syracuseIter s (2 * m + 3))
    fun q _ r hr => by
      rw [Finset.mem_singleton] at hr; subst hr
      exact ⟨3, by norm_num, by norm_num, (hq_all q).2.2.2.2⟩
  simpa only [Finset.card_singleton, Nat.cast_one, Nat.cast_ofNat] using hge

end MinimalAPDensityAndSyracuseGates

/-!
## §4. Master Capstone Theorem
-/

section MasterCapstone

/-- **Master Capstone Theorem (`mersenne_gate_coalescence_phase_transition_and_ap_density_master`)**:
Unifies all pillars of Mersenne gate coalescence, non-Mersenne `v_2(a + 1) = 1` obstruction and
coalescence separation, minimal `443`-AP density (`> 19 / 50`), and `Syr^s (2m+1, 2m+3)` gates:
1. **General `ax ± 1` gate characterization (`axb_one_step_collision_iff_gate`) + universal
   Mersenne `E^r O = O E^r` (`o = 1`, `±1`) & `o = 2` (`+1`) families for ALL `r ≥ 2, m : ℕ`**,
   yielding `lowerNatDensity ≥ (2^(r - 1) + 1) / 2^(2 * r)` (`+1`) and `≥ 1 / 2^(r + 1)` (`±1`).
2. **Non-Mersenne `v_2(a + 1) = 1` obstruction** (`2^r ∣ a + 1` necessary for `(E^r O, O E^r)`; zero
   `o = 1` pairs at any horizon when `a % 4 = 1`) and **certified `2`-adic coalescence separation**:
   - `c_{16}^{(7,±)} = 6881 / 65536 > 1 / 10` vs `c_{16}^{(5,±)} = 161 / 65536 < 3 / 1000`;
   - `c_{20}^{(15,±)} = 40120 / 1048576 > 3 / 80` vs `c_{20}^{(13,±)} = 0` (`0` pairs mod `2^{20}`).
3. **Minimal `443`-AP Certificate (`3x + 1`)**: `ap443List` (`443` disjoint `k ≤ 16` APs,
   weight `3113 / 8192 = 24904 / 65536 > 19 / 50`) yields `(19 / 50 : ℝ) < lowerNatDensity` for
   `compIter` coalescence, `collatzIter` coalescence, and equal `totalStoppingTime`.
4. **Earliest `Syr^s (2m + 1, 2m + 3)` Gate**: zero `s = 1` solutions, zero `s = 2` solutions for
   `m ≥ 2` (and zero `2`-adic APs for `s ≤ 2`), and explicit `s = 3` congruence family
   `m ≡ 24 (mod 64)` (`2m + 1 ≡ 49 (mod 128)`) yielding density `≥ 1 / 64`. -/
theorem mersenne_gate_coalescence_phase_transition_and_ap_density_master :
    -- (1) General G_+- gate equivalence & Universal Mersenne o=1, o=2 coalescence + density
    ((∀ {a : ℕ}, a % 2 = 1 → 1 ≤ a → ∀ x y : ℕ,
        (x ≠ y ∧ compStepPlus a x = compStepPlus a y ↔ IsPlusGate a x y) ∧
        (x ≠ y ∧ compStepMinus a x = compStepMinus a y ↔ IsMinusGate a x y)) ∧
      (∀ {r : ℕ}, 2 ≤ r → ∀ m : ℕ,
        let a := 2 ^ r - 1
        (compStepPlus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r) =
          (compStepPlus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r + 1) ∧
        (compStepMinus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r - 1) =
          (compStepMinus a)^[r + 1] (m * 2 ^ (r + 1) + 2 ^ r) ∧
        (compStepPlus a)^[2 * r] (m * 2 ^ (2 * r) + 2 ^ (r - 1)) =
          (compStepPlus a)^[2 * r] (m * 2 ^ (2 * r) + 2 ^ (r - 1) + 1)) ∧
      (∀ {r : ℕ}, 2 ≤ r →
        let a := 2 ^ r - 1
        ((2 ^ (r - 1) + 1 : ℕ) : ℝ) / ((2 ^ (2 * r) : ℕ) : ℝ) ≤
          lowerNatDensity (fun n => ∃ k, (compStepPlus a)^[k] n = (compStepPlus a)^[k] (n + 1)) ∧
        (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) ≤
          lowerNatDensity (fun n => ∃ k, (compStepMinus a)^[k] n = (compStepMinus a)^[k] (n + 1)))) ∧
    -- (2) Non-Mersenne v_2(a+1)=1 obstruction & 7/15 vs 5/13 separation
    ((∀ {a : ℤ}, 3 ≤ a → a % 4 = 1 →
        (¬ ∃ k r, IsAffCoalescingPair a 1 k r ∧ affCompOddCount a 1 k r = 1) ∧
        (¬ ∃ k r, IsAffCoalescingPair a (-1) k r ∧ affCompOddCount a (-1) k r = 1)) ∧
      (coalPairCount 7 1 16 = 6881 ∧ (1 : ℝ) / 10 < (coalPairCount 7 1 16 : ℝ) / (2 ^ 16 : ℝ)) ∧
      (coalPairCount 5 1 16 = 161 ∧ (coalPairCount 5 1 16 : ℝ) / (2 ^ 16 : ℝ) < 3 / 1000) ∧
      (coalPairCount 15 1 20 = 40120 ∧ (3 : ℝ) / 80 < (coalPairCount 15 1 20 : ℝ) / (2 ^ 20 : ℝ)) ∧
      (coalPairCount 13 1 20 = 0 ∧ coalPairCount 13 (-1) 20 = 0)) ∧
    -- (3) Minimal 443-AP certificate (> 19/50 = 38%)
    (ap443List.length = 443 ∧
      ap443Trie.mass 16 = 24904 ∧
      (3113 : ℝ) / 8192 ≤ lowerNatDensity (fun n => ∃ k, compIter k n = compIter k (n + 1)) ∧
      (19 : ℝ) / 50 < lowerNatDensity (fun n => ∃ k, compIter k n = compIter k (n + 1)) ∧
      (19 : ℝ) / 50 < lowerNatDensity (fun n => totalStoppingTime n = totalStoppingTime (n + 1))) ∧
    -- (4) Syr^s (2m+1, 2m+3) zero s=1,2 APs & earliest s=3 family m ≡ 24 mod 64
    ((∀ m : ℕ, syracuseIter 1 (2 * m + 1) ≠ syracuseIter 1 (2 * m + 3)) ∧
      (∀ m : ℕ, 2 ≤ m → syracuseIter 2 (2 * m + 1) ≠ syracuseIter 2 (2 * m + 3)) ∧
      (∀ q : ℕ, syracuseIter 3 (2 * (64 * q + 24) + 1) = syracuseIter 3 (2 * (64 * q + 24) + 3)) ∧
      ((1 : ℝ) / 64 ≤ lowerNatDensity (fun m : ℕ =>
        ∃ s : ℕ, 1 ≤ s ∧ s ≤ 3 ∧ syracuseIter s (2 * m + 1) = syracuseIter s (2 * m + 3)))) := by
  refine ⟨⟨fun ha_odd ha_pos => axb_one_step_collision_iff_gate ha_odd ha_pos,
      fun hr m => ?_, fun hr => ?_⟩,
    ⟨fun ha3 ha4 => ⟨(non_mersenne_v2_one_no_o1_gate ha3 ha4).1,
        (non_mersenne_v2_one_no_o1_gate ha3 ha4).2.1⟩,
      ⟨mersenne_vs_nonmersenne_coalescence_separation.1.1,
       mersenne_vs_nonmersenne_coalescence_separation.1.2.2⟩,
      ⟨mersenne_vs_nonmersenne_coalescence_separation.2.1.1,
       mersenne_vs_nonmersenne_coalescence_separation.2.1.2.2.1⟩,
      ⟨mersenne_vs_nonmersenne_coalescence_separation.2.2.1.1,
       mersenne_vs_nonmersenne_coalescence_separation.2.2.1.2.2⟩,
      mersenne_vs_nonmersenne_coalescence_separation.2.2.2⟩,
    ⟨ap443_sound_and_disjoint.1, ap443_sound_and_disjoint.2.2.2.2.1,
      ap443_lowerNatDensity_gt_19_50.2.1,
      ap443_lowerNatDensity_gt_19_50.2.2.1,
      ap443_lowerNatDensity_gt_19_50.2.2.2.2.1⟩,
    ⟨syr_adjacent_odd_no_s1_s2.1, syr_adjacent_odd_no_s1_s2.2.2.1,
      fun q => (syr_adjacent_odd_s3_m24_mod64.1 q).2.2.2.2,
      syr_adjacent_odd_s3_m24_mod64.2⟩⟩
  · have h1 := mersenne_gate_coalescence_universal hr m
    have h2 := mersenne_compStepPlus_o2_coalesce hr m
    exact ⟨h1.1, h1.2, h2.1.trans h2.2.symm⟩
  · have hd := lowerNatDensity_mersenne_coalesce_ge hr
    exact ⟨hd.1, hd.2.2⟩

end MasterCapstone

end MersenneGateCoalescencePhaseTransitionAndAPDensity

end
