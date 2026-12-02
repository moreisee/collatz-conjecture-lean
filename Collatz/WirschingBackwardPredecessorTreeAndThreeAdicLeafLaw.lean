module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wirsching Backward Syracuse Predecessor Tree & `3`-Adic Leaf Obstruction Law

This standalone zero-PNT module formalizes Wirsching (1998) backward predecessor trees,
`3`-adic leaf obstructions, global odd integer partitioning, `mod 9` / `mod 27` branching
transition laws, and Krasikov–Lagarias generation-size / `2`-adic weight recurrences for
the odd Syracuse map `syrOdd : ℕ → ℕ`:

1. **§1 Exact `3`-Adic Leaf Law & Infinite Backward Predecessor Parametrization**:
   - `syrOdd x = (3 * x + 1) / 2 ^ (syrVal x)` via fast structural-fuel `ord2` and `oddPart`.
   - **Exact `3`-Adic Leaf Law** (`three_adic_leaf_law`): every odd multiple of `3`
     (`m ≡ 3 mod 6`) has **ZERO** odd Syracuse predecessors (`∀ x odd, syrOdd x ≠ m`).
   - **Exact Backward Branches** (`backward_predecessor_exact_characterization`):
     * For odd `m ≡ 1 (mod 6)`, the odd solutions to `syrOdd x = m` are **EXACTLY**
       `{pred1 m j = (2 ^ (2 * j + 2) * m - 1) / 3 : j ∈ ℕ}`, strictly increasing in `j`.
     * For odd `m ≡ 5 (mod 6)`, the odd solutions to `syrOdd x = m` are **EXACTLY**
       `{pred2 m j = (2 ^ (2 * j + 1) * m - 1) / 3 : j ∈ ℕ}`, strictly increasing in `j`.
     * `pred1 1 0 = 1` is the unique self-loop (`predBranch m j = 1 ↔ m = 1 ∧ j = 0`).
   - **Global Partition Bijection** (`syracusePredecessorEquiv`,
     `syracuse_predecessor_global_bijection`):
     `(m, j) ↦ predBranch m j` is a **BIJECTION** `({m : ℕ // m % 2 = 1 ∧ m % 3 ≠ 0} × ℕ) ≃
     {x : ℕ // x % 2 = 1}`, partitioning `ℕ_odd` into disjoint rooted trees + cycle
     components with `{0, ∞}` in-degree determined solely by `m mod 3`.

2. **§2 Exact `mod 9` / `mod 27` Branching Transition Matrix & Krasikov–Lagarias Growth**:
   - Affine step-up law `predBranch m (j + 1) = 4 * predBranch m j + 1`, yielding
     `3`-periodic cyclic equidistribution `mod 3` (`Fin 3 ≃ Fin 3`), `3`-step `mod 9` shift
     `predBranch m (j + 3) % 9 = (predBranch m j + 3) % 9`, full `9`-cycle bijection `mod 9`
     (`Fin 9 ≃ Fin 9`), and exact `mod 27` / `mod 54` dependence (`predBranch_mod9_transition_table`).
   - Finite-weight predecessor-density geometric sums (`< 1/3` for `m ≡ 1 mod 6`, `< 2/3` for
     `m ≡ 5 mod 6`), exact `mod 9` weighted `2`-adic leaf/survival split (`1/63, 4/63, 16/63`
     and `2/63, 8/63, 32/63`, mean survival `1/3`), and exact `k = 1, 2, 3` predecessor sets
     of `1` below `100` (`pred_of_one_lt_100`).
   - Exact Wirsching `a(k, S) = Nat.choose (S - 1) (k - 1)` `k`-step `2`-adic weight count,
     exact `mod (2 * 3^k)` backward composition bijection (`wirsching_k_step_global_partition`),
     and `mod 3` non-divisibility survival recurrence (`wirsching_mod3_survival_recurrence`).

3. **§3 Master Capstone**: `wirsching_backward_predecessor_tree_and_three_adic_leaf_master`.
-/

@[expose] public section

namespace Collatz.WirschingBackwardPredecessorTreeAndThreeAdicLeafLaw

open Finset

/-!
===============================================================================
## §1. Exact `3`-Adic Leaf Law & Infinite Backward Predecessor Parametrization
===============================================================================
-/

/-- Structural-fuel `2`-adic valuation helper; equals exact `v_2(n)` when `n ≤ fuel`. -/
def ord2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 ∨ n % 2 ≠ 0 then 0 else 1 + ord2Aux fuel (n / 2)

/-- Structural-fuel odd-part helper; equals exact odd part of `n` when `n ≤ fuel`. -/
def oddPartAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n = 0 ∨ n % 2 ≠ 0 then n else oddPartAux fuel (n / 2)

/-- Exact `2`-adic valuation `v_2(n)` for `n ≥ 1` (`0` for `n = 0` or odd `n`). -/
def ord2 (n : ℕ) : ℕ := ord2Aux n n

/-- Exact odd part of `n : ℕ`, satisfying `2 ^ ord2 n * oddPart n = n`. -/
def oddPart (n : ℕ) : ℕ := oddPartAux n n

/-- Exact `2`-adic exponent `v_2(3x + 1)` of one odd Syracuse step. -/
def syrVal (x : ℕ) : ℕ := ord2 (3 * x + 1)

/-- Odd Syracuse map `T_odd(x) = (3x + 1) / 2^{v_2(3x + 1)}`. -/
def syrOdd (x : ℕ) : ℕ := oddPart (3 * x + 1)

theorem two_pow_ord2Aux_mul_oddPartAux (fuel n : ℕ) :
    2 ^ ord2Aux fuel n * oddPartAux fuel n = n := by
  induction fuel generalizing n with
  | zero => simp [ord2Aux, oddPartAux]
  | succ fuel ih =>
    dsimp [ord2Aux, oddPartAux]
    split_ifs with h
    · simp
    · rw [add_comm, pow_succ', mul_assoc, ih (n / 2)]
      omega

theorem two_pow_ord2_mul_oddPart (n : ℕ) :
    2 ^ ord2 n * oddPart n = n :=
  two_pow_ord2Aux_mul_oddPartAux n n

theorem oddPartAux_odd (fuel n : ℕ) (hn : n ≠ 0) (hle : n ≤ fuel) :
    oddPartAux fuel n % 2 = 1 := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    dsimp [oddPartAux]
    split_ifs with h
    · omega
    · exact ih (n / 2) (by omega) (by omega)

theorem oddPart_odd {n : ℕ} (hn : n ≠ 0) : oddPart n % 2 = 1 :=
  oddPartAux_odd n n hn le_rfl

theorem eq_of_two_pow_mul_odd {a b x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : 2 ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp_all
    | succ b =>
      exfalso
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
  | succ a ih =>
    cases b with
    | zero =>
      exfalso
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
    | succ b =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at h
      have h' : 2 ^ a * x = 2 ^ b * y := by omega
      rcases ih h' with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

theorem two_pow_syrVal_mul_syrOdd (x : ℕ) :
    2 ^ syrVal x * syrOdd x = 3 * x + 1 :=
  two_pow_ord2_mul_oddPart (3 * x + 1)

theorem syrOdd_odd {x : ℕ} (_hx : x % 2 = 1) : syrOdd x % 2 = 1 :=
  oddPart_odd (by omega)

theorem syrOdd_odd_any (x : ℕ) : syrOdd x % 2 = 1 :=
  oddPart_odd (by omega)

theorem syrVal_pos {x : ℕ} (hx : x % 2 = 1) : 1 ≤ syrVal x := by
  by_contra h0
  have hv0 : syrVal x = 0 := by omega
  have hmul := two_pow_syrVal_mul_syrOdd x
  rw [hv0, pow_zero, one_mul] at hmul
  have hod := syrOdd_odd hx
  omega

theorem syrOdd_and_syrVal_eq {x m s : ℕ} (hx : x % 2 = 1) (hm : m % 2 = 1)
    (heq : 3 * x + 1 = 2 ^ s * m) : syrVal x = s ∧ syrOdd x = m :=
  eq_of_two_pow_mul_odd (syrOdd_odd hx) hm ((two_pow_syrVal_mul_syrOdd x).trans heq)

theorem syrOdd_eq_iff {x m : ℕ} (hx : x % 2 = 1) (hm : m % 2 = 1) :
    syrOdd x = m ↔ ∃ s : ℕ, 1 ≤ s ∧ 3 * x + 1 = 2 ^ s * m := by
  constructor
  · intro h
    refine ⟨syrVal x, syrVal_pos hx, ?_⟩
    rw [← h, two_pow_syrVal_mul_syrOdd]
  · rintro ⟨s, _, heq⟩
    exact (syrOdd_and_syrVal_eq hx hm heq).2

theorem syrOdd_mod_three_ne_zero (x : ℕ) : syrOdd x % 3 ≠ 0 := by
  intro h3
  have hmul := two_pow_syrVal_mul_syrOdd x
  have hmod : (2 ^ syrVal x * syrOdd x) % 3 = 0 := by
    rw [Nat.mul_mod, h3, Nat.mul_zero, Nat.zero_mod]
  omega

/-- **Exact `3`-Adic Leaf Law**: Every odd multiple of `3` (`m ≡ 3 mod 6`) has ZERO
    odd Syracuse predecessors (`∀ x odd, syrOdd x ≠ m`). -/
theorem three_adic_leaf_law :
    (∀ x : ℕ, x % 2 = 1 → syrOdd x % 3 ≠ 0) ∧
    (∀ m : ℕ, 3 ∣ m → ∀ x : ℕ, x % 2 = 1 → syrOdd x ≠ m) ∧
    (∀ m : ℕ, m % 6 = 3 → ∀ x : ℕ, x % 2 = 1 → syrOdd x ≠ m) := by
  refine ⟨fun x _ => syrOdd_mod_three_ne_zero x, ?_, ?_⟩
  · intro m hm x _ hEq
    have h0 : m % 3 = 0 := Nat.mod_eq_zero_of_dvd hm
    rw [← hEq] at h0
    exact syrOdd_mod_three_ne_zero x h0
  · intro m hm x _ hEq
    have h0 : m % 3 = 0 := by omega
    rw [← hEq] at h0
    exact syrOdd_mod_three_ne_zero x h0

theorem two_pow_even_mod_three (j : ℕ) : 2 ^ (2 * j) % 3 = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

theorem two_pow_odd_mod_three (j : ℕ) : 2 ^ (2 * j + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, two_pow_even_mod_three]

/-- Backward predecessor branch for targets `m ≡ 1 (mod 6)`: `(2^(2j+2) * m - 1) / 3`. -/
def pred1 (m j : ℕ) : ℕ := (2 ^ (2 * j + 2) * m - 1) / 3

/-- Backward predecessor branch for targets `m ≡ 5 (mod 6)`: `(2^(2j+1) * m - 1) / 3`. -/
def pred2 (m j : ℕ) : ℕ := (2 ^ (2 * j + 1) * m - 1) / 3

/-- Unified backward predecessor branch for odd non-multiples of `3`. -/
def predBranch (m j : ℕ) : ℕ :=
  if m % 3 = 1 then pred1 m j else pred2 m j

theorem three_mul_pred1_add_one {m : ℕ} (hm : m % 3 = 1) (j : ℕ) :
    3 * pred1 m j + 1 = 2 ^ (2 * j + 2) * m := by
  have hm_pos : 1 ≤ m := by omega
  have hpow_ge : 4 ≤ 2 ^ (2 * j + 2) := by
    have : 2 ^ 2 ≤ 2 ^ (2 * j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hprod_ge : 4 ≤ 2 ^ (2 * j + 2) * m := Nat.le_mul_of_pos_right _ hm_pos |>.trans' hpow_ge
  have hev : 2 ^ (2 * j + 2) % 3 = 1 := two_pow_even_mod_three (j + 1)
  have hmod : (2 ^ (2 * j + 2) * m) % 3 = 1 := by
    rw [Nat.mul_mod, hev, hm]
  have hdiv : (2 ^ (2 * j + 2) * m - 1) % 3 = 0 := by omega
  dsimp [pred1]
  omega

theorem three_mul_pred2_add_one {m : ℕ} (hm : m % 3 = 2) (j : ℕ) :
    3 * pred2 m j + 1 = 2 ^ (2 * j + 1) * m := by
  have hm_pos : 1 ≤ m := by omega
  have hpow_ge : 2 ≤ 2 ^ (2 * j + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (2 * j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hprod_ge : 2 ≤ 2 ^ (2 * j + 1) * m := Nat.le_mul_of_pos_right _ hm_pos |>.trans' hpow_ge
  have hmod : (2 ^ (2 * j + 1) * m) % 3 = 1 := by
    rw [Nat.mul_mod, two_pow_odd_mod_three j, hm]
  have hdiv : (2 ^ (2 * j + 1) * m - 1) % 3 = 0 := by omega
  dsimp [pred2]
  omega

theorem pred1_odd {m : ℕ} (hm6 : m % 6 = 1) (j : ℕ) : pred1 m j % 2 = 1 := by
  have h3 := three_mul_pred1_add_one (by omega : m % 3 = 1) j
  have h2pow : 2 ∣ 2 ^ (2 * j + 2) := ⟨2 ^ (2 * j + 1), by rw [pow_succ']⟩
  have h2dvd : 2 ∣ 2 ^ (2 * j + 2) * m := dvd_mul_of_dvd_left h2pow m
  have hmod : (2 ^ (2 * j + 2) * m) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
  omega

theorem pred2_odd {m : ℕ} (hm6 : m % 6 = 5) (j : ℕ) : pred2 m j % 2 = 1 := by
  have h3 := three_mul_pred2_add_one (by omega : m % 3 = 2) j
  have h2pow : 2 ∣ 2 ^ (2 * j + 1) := ⟨2 ^ (2 * j), by rw [pow_succ']⟩
  have h2dvd : 2 ∣ 2 ^ (2 * j + 1) * m := dvd_mul_of_dvd_left h2pow m
  have hmod : (2 ^ (2 * j + 1) * m) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
  omega

theorem predBranch_odd {m : ℕ} (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (j : ℕ) :
    predBranch m j % 2 = 1 := by
  dsimp [predBranch]
  split_ifs with h1
  · exact pred1_odd (by omega) j
  · exact pred2_odd (by omega) j

theorem pred1_succ {m : ℕ} (hm : m % 3 = 1) (j : ℕ) :
    pred1 m (j + 1) = 4 * pred1 m j + 1 := by
  have h1 := three_mul_pred1_add_one hm j
  have h2 := three_mul_pred1_add_one hm (j + 1)
  have hpow : 2 ^ (2 * (j + 1) + 2) = 4 * 2 ^ (2 * j + 2) := by
    rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega, pow_add]
    norm_num; ring
  rw [hpow, mul_assoc, ← h1] at h2
  omega

theorem pred2_succ {m : ℕ} (hm : m % 3 = 2) (j : ℕ) :
    pred2 m (j + 1) = 4 * pred2 m j + 1 := by
  have h1 := three_mul_pred2_add_one hm j
  have h2 := three_mul_pred2_add_one hm (j + 1)
  have hpow : 2 ^ (2 * (j + 1) + 1) = 4 * 2 ^ (2 * j + 1) := by
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]
    norm_num; ring
  rw [hpow, mul_assoc, ← h1] at h2
  omega

theorem predBranch_succ {m : ℕ} (hm3 : m % 3 ≠ 0) (j : ℕ) :
    predBranch m (j + 1) = 4 * predBranch m j + 1 := by
  dsimp [predBranch]
  split_ifs with h1
  · exact pred1_succ h1 j
  · exact pred2_succ (by omega) j

theorem pred1_strictMono {m : ℕ} (hm : m % 3 = 1) : StrictMono (pred1 m) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [pred1_succ hm j]
  omega

theorem pred2_strictMono {m : ℕ} (hm : m % 3 = 2) : StrictMono (pred2 m) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [pred2_succ hm j]
  omega

theorem syrOdd_pred1 {m : ℕ} (hm6 : m % 6 = 1) (j : ℕ) :
    syrVal (pred1 m j) = 2 * j + 2 ∧ syrOdd (pred1 m j) = m :=
  syrOdd_and_syrVal_eq (pred1_odd hm6 j) (by omega) (three_mul_pred1_add_one (by omega) j)

theorem syrOdd_pred2 {m : ℕ} (hm6 : m % 6 = 5) (j : ℕ) :
    syrVal (pred2 m j) = 2 * j + 1 ∧ syrOdd (pred2 m j) = m :=
  syrOdd_and_syrVal_eq (pred2_odd hm6 j) (by omega) (three_mul_pred2_add_one (by omega) j)

theorem syrOdd_predBranch {m : ℕ} (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (j : ℕ) :
    syrOdd (predBranch m j) = m ∧
    syrVal (predBranch m j) = if m % 3 = 1 then 2 * j + 2 else 2 * j + 1 := by
  dsimp [predBranch]
  split_ifs with h1
  · exact ⟨(syrOdd_pred1 (by omega) j).2, (syrOdd_pred1 (by omega) j).1⟩
  · exact ⟨(syrOdd_pred2 (by omega) j).2, (syrOdd_pred2 (by omega) j).1⟩

theorem syrOdd_fixed_point_iff {x : ℕ} (hx : x % 2 = 1) : syrOdd x = x ↔ x = 1 := by
  constructor
  · intro h
    have hmul := two_pow_syrVal_mul_syrOdd x
    rw [h] at hmul
    have hs1 : 1 ≤ syrVal x := syrVal_pos hx
    by_cases h1 : syrVal x = 1
    · rw [h1, pow_one] at hmul; omega
    · have hpow4 : 4 ≤ 2 ^ syrVal x := by
        have : 2 ^ 2 ≤ 2 ^ syrVal x := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using this
      have h4x : 4 * x ≤ 2 ^ syrVal x * x := Nat.mul_le_mul_right x hpow4
      omega
  · rintro rfl; decide

/-- **Exact Backward Predecessor Characterization**:
    For every odd `m` not divisible by `3`, the odd preimages of `m` under `syrOdd` form
    an infinite strictly increasing family `{pred1 m j}` (`m ≡ 1 mod 6`) or `{pred2 m j}`
    (`m ≡ 5 mod 6`), with `pred1 1 0 = 1` as the unique self-loop. -/
theorem backward_predecessor_exact_characterization :
    (∀ m : ℕ, m % 6 = 1 →
      (∀ j : ℕ, pred1 m j % 2 = 1 ∧ syrOdd (pred1 m j) = m ∧ syrVal (pred1 m j) = 2 * j + 2) ∧
      StrictMono (pred1 m) ∧
      (∀ x : ℕ, x % 2 = 1 → (syrOdd x = m ↔ ∃ j : ℕ, x = pred1 m j))) ∧
    (∀ m : ℕ, m % 6 = 5 →
      (∀ j : ℕ, pred2 m j % 2 = 1 ∧ syrOdd (pred2 m j) = m ∧ syrVal (pred2 m j) = 2 * j + 1) ∧
      StrictMono (pred2 m) ∧
      (∀ x : ℕ, x % 2 = 1 → (syrOdd x = m ↔ ∃ j : ℕ, x = pred2 m j))) ∧
    (pred1 1 0 = 1 ∧ (∀ x : ℕ, x % 2 = 1 → (syrOdd x = x ↔ x = 1)) ∧
      (∀ m j : ℕ, m % 2 = 1 → m % 3 ≠ 0 → (predBranch m j = 1 ↔ m = 1 ∧ j = 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm6
    refine ⟨fun j => ⟨pred1_odd hm6 j, (syrOdd_pred1 hm6 j).2, (syrOdd_pred1 hm6 j).1⟩,
      pred1_strictMono (by omega), ?_⟩
    intro x hx
    constructor
    · intro hs
      rcases (syrOdd_eq_iff hx (by omega)).mp hs with ⟨s, hspos, heq⟩
      rcases Nat.mod_two_eq_zero_or_one s with hev | hod
      · have hs_ge2 : 2 ≤ s := by omega
        let j := (s - 2) / 2
        have h2j : 2 * j + 2 = s := by omega
        refine ⟨j, ?_⟩
        have h3 := three_mul_pred1_add_one (by omega : m % 3 = 1) j
        rw [h2j] at h3
        omega
      · exfalso
        have hs_eq : s = 2 * (s / 2) + 1 := by omega
        have hmod3 : (2 ^ s * m) % 3 = 2 := by
          rw [hs_eq, Nat.mul_mod, two_pow_odd_mod_three, show m % 3 = 1 by omega]
        omega
    · rintro ⟨j, rfl⟩
      exact (syrOdd_pred1 hm6 j).2
  · intro m hm6
    refine ⟨fun j => ⟨pred2_odd hm6 j, (syrOdd_pred2 hm6 j).2, (syrOdd_pred2 hm6 j).1⟩,
      pred2_strictMono (by omega), ?_⟩
    intro x hx
    constructor
    · intro hs
      rcases (syrOdd_eq_iff hx (by omega)).mp hs with ⟨s, _, heq⟩
      rcases Nat.mod_two_eq_zero_or_one s with hev | hod
      · exfalso
        have hs_eq : s = 2 * (s / 2) := by omega
        have hmod3 : (2 ^ s * m) % 3 = 2 := by
          rw [hs_eq, Nat.mul_mod, two_pow_even_mod_three, show m % 3 = 2 by omega]
        omega
      · let j := s / 2
        have h2j : 2 * j + 1 = s := by omega
        refine ⟨j, ?_⟩
        have h3 := three_mul_pred2_add_one (by omega : m % 3 = 2) j
        rw [h2j] at h3
        omega
    · rintro ⟨j, rfl⟩
      exact (syrOdd_pred2 hm6 j).2
  · refine ⟨by decide, fun x hx => syrOdd_fixed_point_iff hx, ?_⟩
    intro m j hm2 hm3
    constructor
    · intro h1
      have hsyr : m = 1 := by
        calc m = syrOdd (predBranch m j) := (syrOdd_predBranch hm2 hm3 j).1.symm
          _ = syrOdd 1 := by rw [h1]
          _ = 1 := by decide
      subst hsyr
      dsimp [predBranch] at h1
      have h3 := three_mul_pred1_add_one (by decide : 1 % 3 = 1) j
      rw [h1] at h3
      have hj0 : j = 0 := by
        by_contra hnz
        have h16 : 16 ≤ 2 ^ (2 * j + 2) := by
          have : 2 ^ 4 ≤ 2 ^ (2 * j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        omega
      exact ⟨rfl, hj0⟩
    · rintro ⟨rfl, rfl⟩
      decide

/-- Computable global equivalence `({m odd : 3 ∤ m} × ℕ) ≃ {x odd}`. -/
def syracusePredecessorEquiv :
    ({m : ℕ // m % 2 = 1 ∧ m % 3 ≠ 0} × ℕ) ≃ {x : ℕ // x % 2 = 1} where
  toFun p := ⟨predBranch p.1.1 p.2, predBranch_odd p.1.2.1 p.1.2.2 p.2⟩
  invFun x :=
    (⟨syrOdd x.1, syrOdd_odd x.2, syrOdd_mod_three_ne_zero x.1⟩,
      if syrOdd x.1 % 3 = 1 then (syrVal x.1 - 2) / 2 else (syrVal x.1 - 1) / 2)
  left_inv p := by
    rcases p with ⟨⟨m, hm2, hm3⟩, j⟩
    have hsp := syrOdd_predBranch hm2 hm3 j
    ext
    · exact hsp.1
    · dsimp
      rw [hsp.1, hsp.2]
      split_ifs <;> omega
  right_inv x := by
    rcases x with ⟨x, hx⟩
    ext
    dsimp
    set m := syrOdd x
    set s := syrVal x
    have hmul : 2 ^ s * m = 3 * x + 1 := two_pow_syrVal_mul_syrOdd x
    have hs1 : 1 ≤ s := syrVal_pos hx
    have hm3 : m % 3 ≠ 0 := syrOdd_mod_three_ne_zero x
    dsimp [predBranch]
    split_ifs with h1
    · have hev : s % 2 = 0 := by
        by_contra hodd
        have hs_eq : s = 2 * (s / 2) + 1 := by omega
        have hmod3 : (2 ^ s * m) % 3 = 2 := by
          rw [hs_eq, Nat.mul_mod, two_pow_odd_mod_three, h1]
        omega
      have h2j : 2 * ((s - 2) / 2) + 2 = s := by omega
      have h3 := three_mul_pred1_add_one h1 ((s - 2) / 2)
      rw [h2j] at h3
      omega
    · have hm32 : m % 3 = 2 := by omega
      have hodd : s % 2 = 1 := by
        by_contra hev
        have hs_eq : s = 2 * (s / 2) := by omega
        have hmod3 : (2 ^ s * m) % 3 = 2 := by
          rw [hs_eq, Nat.mul_mod, two_pow_even_mod_three, hm32]
        omega
      have h2j : 2 * ((s - 1) / 2) + 1 = s := by omega
      have h3 := three_mul_pred2_add_one hm32 ((s - 1) / 2)
      rw [h2j] at h3
      omega

/-- **Global Syracuse Predecessor Partition Theorem**:
    1. `(m, j) ↦ predBranch m j` is a bijection from `{m odd : 3 ∤ m} × ℕ` onto `{x odd}`.
    2. Every odd `x` admits a unique `(m, j)` predecessor representation.
    3. Every `m` has in-degree `0` if `3 ∣ m`, and countably infinite fiber `≃ ℕ` if `3 ∤ m`. -/
theorem syracuse_predecessor_global_bijection :
    Function.Bijective syracusePredecessorEquiv ∧
    (∀ x : ℕ, x % 2 = 1 →
      ∃! p : {m : ℕ // m % 2 = 1 ∧ m % 3 ≠ 0} × ℕ, predBranch p.1.1 p.2 = x) ∧
    (∀ m : ℕ, m % 2 = 1 → m % 3 = 0 → ∀ x : ℕ, x % 2 = 1 → syrOdd x ≠ m) ∧
    (∀ m : ℕ, m % 2 = 1 → m % 3 ≠ 0 →
      Nonempty (ℕ ≃ {x : ℕ // x % 2 = 1 ∧ syrOdd x = m})) := by
  refine ⟨syracusePredecessorEquiv.bijective, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨syracusePredecessorEquiv.symm ⟨x, hx⟩, ?_, ?_⟩
    · exact congrArg Subtype.val (syracusePredecessorEquiv.apply_symm_apply ⟨x, hx⟩)
    · intro p hp
      apply syracusePredecessorEquiv.injective
      rw [syracusePredecessorEquiv.apply_symm_apply]
      ext; exact hp
  · intro m _ hm3 x _ hEq
    have h0 := hm3
    rw [← hEq] at h0
    exact syrOdd_mod_three_ne_zero x h0
  · intro m hm2 hm3
    refine ⟨{
      toFun := fun j => ⟨predBranch m j, predBranch_odd hm2 hm3 j, (syrOdd_predBranch hm2 hm3 j).1⟩
      invFun := fun x =>
        if m % 3 = 1 then (syrVal x.1 - 2) / 2 else (syrVal x.1 - 1) / 2
      left_inv := fun j => by
        dsimp
        rw [(syrOdd_predBranch hm2 hm3 j).2]
        split_ifs <;> omega
      right_inv := fun ⟨x, hx2, hxsyr⟩ => by
        ext
        dsimp
        have hEq := syracusePredecessorEquiv.right_inv ⟨x, hx2⟩
        have hval := congrArg Subtype.val hEq
        dsimp [syracusePredecessorEquiv] at hval
        rw [hxsyr] at hval
        exact hval }⟩

/-!
===============================================================================
## §2. Exact `mod 9` / `mod 27` Branching Transition & Krasikov–Lagarias Growth
===============================================================================
-/

theorem predBranch_mod_three_step {m : ℕ} (hm3 : m % 3 ≠ 0) (j : ℕ) :
    predBranch m (j + 1) % 3 = (predBranch m j + 1) % 3 := by
  rw [predBranch_succ hm3 j, Nat.add_mod, Nat.mul_mod]
  omega

theorem predBranch_mod_three_shift {m : ℕ} (hm3 : m % 3 ≠ 0) (j₀ k : ℕ) :
    predBranch m (j₀ + k) % 3 = (predBranch m j₀ + k) % 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, predBranch_mod_three_step hm3 (j₀ + k), Nat.add_mod, ih]
    omega

theorem predBranch_mod_three_periodic {m : ℕ} (hm3 : m % 3 ≠ 0) (j : ℕ) :
    predBranch m (j + 3) % 3 = predBranch m j % 3 := by
  rw [predBranch_mod_three_shift hm3 j 3]
  omega

/-- Exact `3`-periodic residue equidistribution: in every block `{j₀, j₀ + 1, j₀ + 2}`,
    `predBranch m (j₀ + r) % 3` hits `{0, 1, 2}` as a bijection `Fin 3 ≃ Fin 3`. -/
theorem predBranch_mod_three_bijective {m : ℕ} (hm3 : m % 3 ≠ 0) (j₀ : ℕ) :
    Function.Bijective
      (fun r : Fin 3 => (⟨predBranch m (j₀ + r.1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro a b hab
  have hv := congrArg Fin.val hab
  dsimp at hv
  rw [predBranch_mod_three_shift hm3 j₀ a.1, predBranch_mod_three_shift hm3 j₀ b.1] at hv
  ext
  omega

theorem predBranch_mod_nine_step_three {m : ℕ} (hm3 : m % 3 ≠ 0) (j : ℕ) :
    predBranch m (j + 3) % 9 = (predBranch m j + 3) % 9 := by
  have h1 := predBranch_succ hm3 j
  have h2 := predBranch_succ hm3 (j + 1)
  have h3 := predBranch_succ hm3 (j + 2)
  have hlin : predBranch m (j + 3) = 64 * predBranch m j + 21 := by
    rw [show j + 3 = (j + 2) + 1 by omega, h3, h2, h1]
    ring
  rw [hlin]
  omega

theorem predBranch_mod_nine_shift_three {m : ℕ} (hm3 : m % 3 ≠ 0) (j₀ q : ℕ) :
    predBranch m (j₀ + 3 * q) % 9 = (predBranch m j₀ + 3 * q) % 9 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, predBranch_mod_nine_step_three hm3 (j₀ + 3 * q)]
    omega

theorem predBranch_mod_nine_periodic {m : ℕ} (hm3 : m % 3 ≠ 0) (j : ℕ) :
    predBranch m (j + 9) % 9 = predBranch m j % 9 := by
  rw [show j + 9 = j + 3 * 3 by omega, predBranch_mod_nine_shift_three hm3 j 3]
  omega

/-- Exact `mod 9` branching bijection: over every window of `9` consecutive `j`,
    `predBranch m (j₀ + r) % 9` is a bijection `Fin 9 ≃ Fin 9`. -/
theorem predBranch_mod_nine_bijective {m : ℕ} (hm3 : m % 3 ≠ 0) (j₀ : ℕ) :
    Function.Bijective
      (fun r : Fin 9 => (⟨predBranch m (j₀ + r.1) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro a b hab
  have hv9 := congrArg Fin.val hab
  dsimp at hv9
  have hv3 : predBranch m (j₀ + a.1) % 3 = predBranch m (j₀ + b.1) % 3 := by omega
  rw [predBranch_mod_three_shift hm3 j₀ a.1, predBranch_mod_three_shift hm3 j₀ b.1] at hv3
  have hmod3 : a.1 % 3 = b.1 % 3 := by omega
  have ha : j₀ + a.1 = (j₀ + a.1 % 3) + 3 * (a.1 / 3) := by omega
  have hb : j₀ + b.1 = (j₀ + b.1 % 3) + 3 * (b.1 / 3) := by omega
  rw [ha, hb, predBranch_mod_nine_shift_three hm3, predBranch_mod_nine_shift_three hm3, hmod3] at hv9
  have hdiv : a.1 / 3 = b.1 / 3 := by omega
  ext
  omega

theorem pred1_add_mul_mod_nine {m : ℕ} (hm : m % 3 = 1) (q j : ℕ) :
    pred1 (m + 27 * q) j % 9 = pred1 m j % 9 := by
  have hm' : (m + 27 * q) % 3 = 1 := by omega
  have h1 := three_mul_pred1_add_one hm j
  have h2 := three_mul_pred1_add_one hm' j
  have hexp : 2 ^ (2 * j + 2) * (m + 27 * q) =
      2 ^ (2 * j + 2) * m + 27 * (2 ^ (2 * j + 2) * q) := by ring
  omega

theorem pred2_add_mul_mod_nine {m : ℕ} (hm : m % 3 = 2) (q j : ℕ) :
    pred2 (m + 27 * q) j % 9 = pred2 m j % 9 := by
  have hm' : (m + 27 * q) % 3 = 2 := by omega
  have h1 := three_mul_pred2_add_one hm j
  have h2 := three_mul_pred2_add_one hm' j
  have hexp : 2 ^ (2 * j + 1) * (m + 27 * q) =
      2 ^ (2 * j + 1) * m + 27 * (2 ^ (2 * j + 1) * q) := by ring
  omega

theorem predBranch_mod_27_determines_mod_nine {m : ℕ} (hm3 : m % 3 ≠ 0) (q j : ℕ) :
    predBranch (m + 54 * q) j % 9 = predBranch m j % 9 := by
  have hm3' : (m + 54 * q) % 3 = m % 3 := by omega
  have h54 : m + 54 * q = m + 27 * (2 * q) := by ring
  dsimp [predBranch]
  rw [hm3', h54]
  split_ifs with h1
  · exact pred1_add_mul_mod_nine h1 (2 * q) j
  · exact pred2_add_mul_mod_nine (by omega) (2 * q) j

theorem predBranch_mod_nine_determines_mod_three {m : ℕ} (hm3 : m % 3 ≠ 0) (q j : ℕ) :
    predBranch (m + 18 * q) j % 3 = predBranch m j % 3 := by
  have hm3' : (m + 18 * q) % 3 = m % 3 := by omega
  dsimp [predBranch]
  rw [hm3']
  split_ifs with h1
  · have h1a := three_mul_pred1_add_one h1 j
    have h1b := three_mul_pred1_add_one (by omega : (m + 18 * q) % 3 = 1) j
    have hexp : 2 ^ (2 * j + 2) * (m + 18 * q) =
        2 ^ (2 * j + 2) * m + 18 * (2 ^ (2 * j + 2) * q) := by ring
    omega
  · have h2a := three_mul_pred2_add_one (by omega : m % 3 = 2) j
    have h2b := three_mul_pred2_add_one (by omega : (m + 18 * q) % 3 = 2) j
    have hexp : 2 ^ (2 * j + 1) * (m + 18 * q) =
        2 ^ (2 * j + 1) * m + 18 * (2 ^ (2 * j + 1) * q) := by ring
    omega

/-- Explicit `mod 9` / `mod 27` branching transition table across the `6` live `mod 18`
    classes (modulo `3`) and `9` canonical `mod 27` lifts (`modulo 9`). -/
theorem predBranch_mod9_transition_table :
    ((predBranch 1 0 % 3, predBranch 1 1 % 3, predBranch 1 2 % 3) = (1, 2, 0)) ∧
    ((predBranch 7 0 % 3, predBranch 7 1 % 3, predBranch 7 2 % 3) = (0, 1, 2)) ∧
    ((predBranch 13 0 % 3, predBranch 13 1 % 3, predBranch 13 2 % 3) = (2, 0, 1)) ∧
    ((predBranch 5 0 % 3, predBranch 5 1 % 3, predBranch 5 2 % 3) = (0, 1, 2)) ∧
    ((predBranch 11 0 % 3, predBranch 11 1 % 3, predBranch 11 2 % 3) = (1, 2, 0)) ∧
    ((predBranch 17 0 % 3, predBranch 17 1 % 3, predBranch 17 2 % 3) = (2, 0, 1)) ∧
    (List.ofFn (fun j : Fin 9 => predBranch 1 j.1 % 9) = [1, 5, 3, 4, 8, 6, 7, 2, 0]) ∧
    (List.ofFn (fun j : Fin 9 => predBranch 5 j.1 % 9) = [3, 4, 8, 6, 7, 2, 0, 1, 5]) ∧
    (List.ofFn (fun j : Fin 9 => predBranch 7 j.1 % 9) = [0, 1, 5, 3, 4, 8, 6, 7, 2]) ∧
    (List.ofFn (fun j : Fin 9 => predBranch 11 j.1 % 9) = [7, 2, 0, 1, 5, 3, 4, 8, 6]) ∧
    (List.ofFn (fun j : Fin 9 => predBranch 13 j.1 % 9) = [8, 6, 7, 2, 0, 1, 5, 3, 4]) ∧
    (List.ofFn (fun j : Fin 9 => predBranch 17 j.1 % 9) = [2, 0, 1, 5, 3, 4, 8, 6, 7]) ∧
    (List.ofFn (fun j : Fin 9 => predBranch 19 j.1 % 9) = [7, 2, 0, 1, 5, 3, 4, 8, 6]) ∧
    (List.ofFn (fun j : Fin 9 => predBranch 23 j.1 % 9) = [6, 7, 2, 0, 1, 5, 3, 4, 8]) ∧
    (List.ofFn (fun j : Fin 9 => predBranch 25 j.1 % 9) = [6, 7, 2, 0, 1, 5, 3, 4, 8]) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma sum_range_one_div_pow (c : ℚ) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 : ℚ) / c ^ j = (c / (c - 1)) * (1 - (1 : ℚ) / c ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hne : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
    have hpow : c ^ N ≠ 0 := pow_ne_zero N hc0
    field_simp
    ring

theorem predecessor_density_sum_mod6_one (J : ℕ) :
    (∑ j ∈ Finset.range J, (1 : ℚ) / 4 ^ (j + 1) = (1 - (1 : ℚ) / 4 ^ J) / 3) ∧
    (∑ j ∈ Finset.range J, (1 : ℚ) / 4 ^ (j + 1) < 1 / 3) := by
  have hsum : ∑ j ∈ Finset.range J, (1 : ℚ) / 4 ^ (j + 1) = (1 - (1 : ℚ) / 4 ^ J) / 3 := by
    have hfac : ∑ j ∈ Finset.range J, (1 : ℚ) / 4 ^ (j + 1) =
        ((1 : ℚ) / 4) * ∑ j ∈ Finset.range J, (1 : ℚ) / 4 ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    rw [hfac, sum_range_one_div_pow 4 (by norm_num) (by norm_num) J]
    ring
  refine ⟨hsum, ?_⟩
  rw [hsum]
  have hpos : (0 : ℚ) < (1 : ℚ) / 4 ^ J := div_pos one_pos (pow_pos (by norm_num) J)
  linarith

theorem predecessor_density_sum_mod6_five (J : ℕ) :
    (∑ j ∈ Finset.range J, (1 : ℚ) / (2 * 4 ^ j) = 2 * (1 - (1 : ℚ) / 4 ^ J) / 3) ∧
    (∑ j ∈ Finset.range J, (1 : ℚ) / (2 * 4 ^ j) < 2 / 3) := by
  have hsum : ∑ j ∈ Finset.range J, (1 : ℚ) / (2 * 4 ^ j) = 2 * (1 - (1 : ℚ) / 4 ^ J) / 3 := by
    have hfac : ∑ j ∈ Finset.range J, (1 : ℚ) / (2 * 4 ^ j) =
        ((1 : ℚ) / 2) * ∑ j ∈ Finset.range J, (1 : ℚ) / 4 ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hfac, sum_range_one_div_pow 4 (by norm_num) (by norm_num) J]
    ring
  refine ⟨hsum, ?_⟩
  rw [hsum]
  have hpos : (0 : ℚ) < (1 : ℚ) / 4 ^ J := div_pos one_pos (pow_pos (by norm_num) J)
  linarith

/-- Uniform `3`-block decomposition of `2`-adic backward branch weights into target `mod 3` classes. -/
theorem weight_mod3_class_sum {m : ℕ} (hm3 : m % 3 ≠ 0) (r T : ℕ) :
    ∑ j ∈ Finset.range (3 * T),
      (if predBranch m j % 3 = r then
        (1 : ℚ) / 2 ^ ((if m % 3 = 1 then 2 else 1) + 2 * j)
      else 0) =
    (∑ u ∈ Finset.range 3,
      if predBranch m u % 3 = r then
        (1 : ℚ) / 2 ^ ((if m % 3 = 1 then 2 else 1) + 2 * u)
      else 0) *
      ((64 : ℚ) / 63 * (1 - (1 : ℚ) / 64 ^ T)) := by
  set s0 := if m % 3 = 1 then 2 else 1
  induction T with
  | zero => simp
  | succ T ih =>
    rw [show 3 * (T + 1) = 3 * T + 3 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hp0 : predBranch m (3 * T) % 3 = predBranch m 0 % 3 := by
      rw [show 3 * T = 0 + 3 * T by omega, predBranch_mod_three_shift hm3 0 (3 * T)]
      omega
    have hp1 : predBranch m (3 * T + 1) % 3 = predBranch m 1 % 3 := by
      rw [show 3 * T + 1 = 1 + 3 * T by omega, predBranch_mod_three_shift hm3 1 (3 * T)]
      omega
    have hp2 : predBranch m (3 * T + 2) % 3 = predBranch m 2 % 3 := by
      rw [show 3 * T + 2 = 2 + 3 * T by omega, predBranch_mod_three_shift hm3 2 (3 * T)]
      omega
    rw [hp0, hp1, hp2]
    have h64 : (2 : ℚ) ^ (6 : ℕ) = 64 := by norm_num
    have he0 : (1 : ℚ) / 2 ^ (s0 + 2 * (3 * T)) =
        ((1 : ℚ) / 2 ^ (s0 + 2 * 0)) * ((1 : ℚ) / 64 ^ T) := by
      rw [show s0 + 2 * (3 * T) = (s0 + 2 * 0) + 6 * T by omega, pow_add, pow_mul, h64]
      ring
    have he1 : (1 : ℚ) / 2 ^ (s0 + 2 * (3 * T + 1)) =
        ((1 : ℚ) / 2 ^ (s0 + 2 * 1)) * ((1 : ℚ) / 64 ^ T) := by
      rw [show s0 + 2 * (3 * T + 1) = (s0 + 2 * 1) + 6 * T by omega, pow_add, pow_mul, h64]
      ring
    have he2 : (1 : ℚ) / 2 ^ (s0 + 2 * (3 * T + 2)) =
        ((1 : ℚ) / 2 ^ (s0 + 2 * 2)) * ((1 : ℚ) / 64 ^ T) := by
      rw [show s0 + 2 * (3 * T + 2) = (s0 + 2 * 2) + 6 * T by omega, pow_add, pow_mul, h64]
      ring
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [he0, he1, he2, pow_succ]
    split_ifs <;> ring

/-- Partial `3 * T`-term `2`-adic backward branch weight targeting `r (mod 3)` from `m`. -/
def branchWeightSum (m r T : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (3 * T),
    if predBranch m j % 3 = r then
      (1 : ℚ) / 2 ^ ((if m % 3 = 1 then 2 else 1) + 2 * j)
    else 0

private lemma branchWeightSum_eval {m : ℕ} (hm3 : m % 3 ≠ 0) (r T : ℕ) (c : ℚ)
    (hc : (∑ u ∈ Finset.range 3,
      if predBranch m u % 3 = r then
        (1 : ℚ) / 2 ^ ((if m % 3 = 1 then 2 else 1) + 2 * u)
      else 0) * ((64 : ℚ) / 63) = c := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, predBranch, pred1, pred2]
      norm_num) :
    branchWeightSum m r T = c * (1 - (1 : ℚ) / 64 ^ T) := by
  dsimp [branchWeightSum]
  rw [weight_mod3_class_sum hm3 r T, ← mul_assoc, hc]

/-- Exact `2`-adic leaf/survival weights across all `6` live `ZMod 9` classes, with
    exact mean surviving weight `(1 / 3) * (1 - 64^(-T)) < 1 / 3`. -/
theorem two_adic_weight_mod9_transition_law (T : ℕ) :
    (branchWeightSum 1 0 T = (1 / 63) * (1 - (1 : ℚ) / 64 ^ T) ∧
     branchWeightSum 1 1 T + branchWeightSum 1 2 T = (20 / 63) * (1 - (1 : ℚ) / 64 ^ T)) ∧
    (branchWeightSum 7 0 T = (16 / 63) * (1 - (1 : ℚ) / 64 ^ T) ∧
     branchWeightSum 7 1 T + branchWeightSum 7 2 T = (5 / 63) * (1 - (1 : ℚ) / 64 ^ T)) ∧
    (branchWeightSum 13 0 T = (4 / 63) * (1 - (1 : ℚ) / 64 ^ T) ∧
     branchWeightSum 13 1 T + branchWeightSum 13 2 T = (17 / 63) * (1 - (1 : ℚ) / 64 ^ T)) ∧
    (branchWeightSum 5 0 T = (32 / 63) * (1 - (1 : ℚ) / 64 ^ T) ∧
     branchWeightSum 5 1 T + branchWeightSum 5 2 T = (10 / 63) * (1 - (1 : ℚ) / 64 ^ T)) ∧
    (branchWeightSum 11 0 T = (2 / 63) * (1 - (1 : ℚ) / 64 ^ T) ∧
     branchWeightSum 11 1 T + branchWeightSum 11 2 T = (40 / 63) * (1 - (1 : ℚ) / 64 ^ T)) ∧
    (branchWeightSum 17 0 T = (8 / 63) * (1 - (1 : ℚ) / 64 ^ T) ∧
     branchWeightSum 17 1 T + branchWeightSum 17 2 T = (34 / 63) * (1 - (1 : ℚ) / 64 ^ T)) ∧
    (((branchWeightSum 1 1 T + branchWeightSum 1 2 T) +
      (branchWeightSum 7 1 T + branchWeightSum 7 2 T) +
      (branchWeightSum 13 1 T + branchWeightSum 13 2 T) +
      (branchWeightSum 5 1 T + branchWeightSum 5 2 T) +
      (branchWeightSum 11 1 T + branchWeightSum 11 2 T) +
      (branchWeightSum 17 1 T + branchWeightSum 17 2 T)) / 6 =
        ((1 : ℚ) / 3) * (1 - (1 : ℚ) / 64 ^ T) ∧
     ((branchWeightSum 1 1 T + branchWeightSum 1 2 T) +
      (branchWeightSum 7 1 T + branchWeightSum 7 2 T) +
      (branchWeightSum 13 1 T + branchWeightSum 13 2 T) +
      (branchWeightSum 5 1 T + branchWeightSum 5 2 T) +
      (branchWeightSum 11 1 T + branchWeightSum 11 2 T) +
      (branchWeightSum 17 1 T + branchWeightSum 17 2 T)) / 6 < 1 / 3) := by
  have h10 := branchWeightSum_eval (by decide : 1 % 3 ≠ 0) 0 T (1 / 63)
  have h11 := branchWeightSum_eval (by decide : 1 % 3 ≠ 0) 1 T (16 / 63)
  have h12 := branchWeightSum_eval (by decide : 1 % 3 ≠ 0) 2 T (4 / 63)
  have h70 := branchWeightSum_eval (by decide : 7 % 3 ≠ 0) 0 T (16 / 63)
  have h71 := branchWeightSum_eval (by decide : 7 % 3 ≠ 0) 1 T (4 / 63)
  have h72 := branchWeightSum_eval (by decide : 7 % 3 ≠ 0) 2 T (1 / 63)
  have h13_0 := branchWeightSum_eval (by decide : 13 % 3 ≠ 0) 0 T (4 / 63)
  have h13_1 := branchWeightSum_eval (by decide : 13 % 3 ≠ 0) 1 T (1 / 63)
  have h13_2 := branchWeightSum_eval (by decide : 13 % 3 ≠ 0) 2 T (16 / 63)
  have h50 := branchWeightSum_eval (by decide : 5 % 3 ≠ 0) 0 T (32 / 63)
  have h51 := branchWeightSum_eval (by decide : 5 % 3 ≠ 0) 1 T (8 / 63)
  have h52 := branchWeightSum_eval (by decide : 5 % 3 ≠ 0) 2 T (2 / 63)
  have h11_0 := branchWeightSum_eval (by decide : 11 % 3 ≠ 0) 0 T (2 / 63)
  have h11_1 := branchWeightSum_eval (by decide : 11 % 3 ≠ 0) 1 T (32 / 63)
  have h11_2 := branchWeightSum_eval (by decide : 11 % 3 ≠ 0) 2 T (8 / 63)
  have h17_0 := branchWeightSum_eval (by decide : 17 % 3 ≠ 0) 0 T (8 / 63)
  have h17_1 := branchWeightSum_eval (by decide : 17 % 3 ≠ 0) 1 T (2 / 63)
  have h17_2 := branchWeightSum_eval (by decide : 17 % 3 ≠ 0) 2 T (32 / 63)
  have hmean :
      ((branchWeightSum 1 1 T + branchWeightSum 1 2 T) +
       (branchWeightSum 7 1 T + branchWeightSum 7 2 T) +
       (branchWeightSum 13 1 T + branchWeightSum 13 2 T) +
       (branchWeightSum 5 1 T + branchWeightSum 5 2 T) +
       (branchWeightSum 11 1 T + branchWeightSum 11 2 T) +
       (branchWeightSum 17 1 T + branchWeightSum 17 2 T)) / 6 =
        ((1 : ℚ) / 3) * (1 - (1 : ℚ) / 64 ^ T) := by
    rw [h11, h12, h71, h72, h13_1, h13_2, h51, h52, h11_1, h11_2, h17_1, h17_2]
    ring
  refine ⟨⟨h10, by rw [h11, h12]; ring⟩, ⟨h70, by rw [h71, h72]; ring⟩,
    ⟨h13_0, by rw [h13_1, h13_2]; ring⟩, ⟨h50, by rw [h51, h52]; ring⟩,
    ⟨h11_0, by rw [h11_1, h11_2]; ring⟩, ⟨h17_0, by rw [h17_1, h17_2]; ring⟩,
    hmean, ?_⟩
  rw [hmean]
  have hpos : (0 : ℚ) < (1 : ℚ) / 64 ^ T := div_pos one_pos (pow_pos (by norm_num) T)
  linarith

/-- Exact `k = 1, 2, 3` predecessor sets of `1` below `100`, leaf obstructions `{3, 21, 69, 75}`,
    and the `75 → 113 → 85 → 1` overshoot witness past `100`. -/
theorem pred_of_one_lt_100 :
    ((Finset.range 100).filter (fun x => x % 2 = 1 ∧ syrOdd x = 1) = {1, 5, 21, 85}) ∧
    ((Finset.range 100).filter (fun x => x % 2 = 1 ∧ syrOdd^[2] x = 1) =
      {1, 3, 5, 13, 21, 53, 85}) ∧
    ((Finset.range 100).filter (fun x => x % 2 = 1 ∧ syrOdd^[3] x = 1) =
      {1, 3, 5, 13, 17, 21, 35, 53, 69, 75, 85}) ∧
    (syrOdd 75 = 113 ∧ syrOdd 113 = 85 ∧ syrOdd 85 = 1) ∧
    (∀ m ∈ ({3, 21, 69, 75} : Finset ℕ), ∀ x : ℕ, x % 2 = 1 → syrOdd x ≠ m) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro m hm x hx
  have hm3 : 3 ∣ m := by revert m hm; decide
  exact three_adic_leaf_law.2.1 m hm3 x hx

/-- Number of positive `k`-compositions `(s_1, ..., s_k)` (`s_i ≥ 1`) summing to `S`. -/
def wirschingACount : ℕ → ℕ → ℕ
  | 0, S => if S = 0 then 1 else 0
  | k + 1, S => ∑ s ∈ Finset.Icc 1 S, wirschingACount k (S - s)

theorem wirschingACount_zero_lt {k S : ℕ} (h : S < k) : wirschingACount k S = 0 := by
  induction k generalizing S with
  | zero => omega
  | succ k ih =>
    dsimp [wirschingACount]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Finset.mem_Icc] at hs
    exact ih (by omega)

theorem wirschingACount_pascal_rec (k S : ℕ) :
    wirschingACount (k + 1) (S + 1) = wirschingACount k S + wirschingACount (k + 1) S := by
  dsimp [wirschingACount]
  have hsplit : Finset.Icc 1 (S + 1) =
      insert 1 ((Finset.Icc 1 S).map ⟨(· + 1), Nat.succ_injective⟩) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      by_cases hx1 : x = 1
      · left; exact hx1
      · right; refine ⟨x - 1, by omega, by omega⟩
    · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
  have hnot : (1 : ℕ) ∉ (Finset.Icc 1 S).map ⟨(· + 1), Nat.succ_injective⟩ := by
    simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk]
    rintro ⟨y, hy, hy1⟩
    omega
  rw [hsplit, Finset.sum_insert hnot, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show S + 1 - (y + 1) = S - y by omega]

private lemma wirschingACount_one (S : ℕ) (hS : 1 ≤ S) : wirschingACount 1 S = 1 := by
  induction S with
  | zero => omega
  | succ S ih =>
    cases S with
    | zero => decide
    | succ S =>
      rw [wirschingACount_pascal_rec 0 (S + 1), ih (by omega)]
      simp [wirschingACount]

theorem wirschingACount_eq_choose :
    ∀ S k : ℕ, 1 ≤ k → k ≤ S → wirschingACount k S = Nat.choose (S - 1) (k - 1) := by
  intro S
  induction S with
  | zero => intro k hk1 hk2; omega
  | succ S ih =>
    intro k hk1 hk2
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk_gt1
    · simp only [Nat.sub_self, Nat.choose_zero_right]
      exact wirschingACount_one (S + 1) (by omega)
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - 1 ≠ 0)
      have hk_eq : k = k' + 2 := by omega
      subst hk_eq
      rw [show (k' + 2) - 1 = k' + 1 by omega, show (S + 1) - 1 = S by omega]
      rcases le_or_gt (k' + 2) S with hle | hlt
      · have h1 : wirschingACount (k' + 1) S = Nat.choose (S - 1) k' := by
          simpa using ih (k' + 1) (by omega) (by omega)
        have h2 : wirschingACount (k' + 2) S = Nat.choose (S - 1) (k' + 1) := by
          simpa using ih (k' + 2) (by omega) hle
        rw [wirschingACount_pascal_rec (k' + 1) S, h1, h2]
        obtain ⟨S', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S ≠ 0)
        rw [Nat.succ_eq_add_one]
        simp only [Nat.add_sub_cancel]
        rw [Nat.choose_succ_succ', add_comm]
      · have hS_eq : S = k' + 1 := by omega
        subst hS_eq
        have hzero := wirschingACount_zero_lt (by omega : k' + 1 < k' + 2)
        rw [wirschingACount_pascal_rec (k' + 1) (k' + 1), hzero, add_zero]
        have hself : wirschingACount (k' + 1) (k' + 1) = Nat.choose k' k' := by
          simpa using ih (k' + 1) (by omega) le_rfl
        rw [hself, Nat.choose_self, Nat.choose_self]

/-- Finset of all positive compositions `sv` of length `k` summing to `S`. -/
def posCompsFinset : ℕ → ℕ → Finset (List ℕ)
  | 0, S => if S = 0 then {[]} else ∅
  | k + 1, S =>
    (Finset.Icc 1 S).biUnion fun s =>
      (posCompsFinset k (S - s)).map ⟨fun rest => s :: rest, List.cons_injective⟩

theorem mem_posCompsFinset (k S : ℕ) (sv : List ℕ) :
    sv ∈ posCompsFinset k S ↔ sv.length = k ∧ (∀ s ∈ sv, 1 ≤ s) ∧ sv.sum = S := by
  induction k generalizing S sv with
  | zero =>
    dsimp [posCompsFinset]
    cases sv with
    | nil =>
      split_ifs with h <;> simp [h, eq_comm]
    | cons a l =>
      split_ifs <;> simp
  | succ k ih =>
    dsimp [posCompsFinset]
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨s, ⟨hs1, hsS⟩, rest, hmem, rfl⟩
      rcases (ih (S - s) rest).mp hmem with ⟨hlen, hpos, hsum⟩
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hs1
        · exact hpos x hx
      · simp [hsum]; omega
    · rintro ⟨hlen, hpos, hsum⟩
      cases sv with
      | nil => simp at hlen
      | cons s rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.sum_cons] at hsum
        have hs1 : 1 ≤ s := hpos s (by simp)
        refine ⟨s, ⟨hs1, by omega⟩, rest, (ih (S - s) rest).mpr ⟨hlen, ?_, by omega⟩, rfl⟩
        intro x hx
        exact hpos x (by simp [hx])

theorem card_posCompsFinset (k S : ℕ) : (posCompsFinset k S).card = wirschingACount k S := by
  induction k generalizing S with
  | zero =>
    dsimp [posCompsFinset, wirschingACount]
    split_ifs <;> simp
  | succ k ih =>
    dsimp [posCompsFinset, wirschingACount]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_map, ih]
    · intro a _ b _ hab
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro l ⟨r1, _, rfl⟩ ⟨r2, _, hEq⟩
      simp only [List.cons.injEq] at hEq
      exact hab hEq.1.symm

/-- Affine `k`-step Syracuse trajectory constant `c(sv)`. -/
def syrPathConst : List ℕ → ℕ
  | [] => 0
  | s :: rest => 3 ^ rest.length + 2 ^ s * syrPathConst rest

/-- Exponent list `(s_0, ..., s_{k-1})` produced by iterating `syrOdd` `k` times from `x`. -/
def syrPathList : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => syrVal x :: syrPathList k (syrOdd x)

theorem syrPathList_length (k x : ℕ) : (syrPathList k x).length = k := by
  induction k generalizing x with
  | zero => simp [syrPathList]
  | succ k ih => simp [syrPathList, ih]

theorem syrPathConst_odd_of_pos {sv : List ℕ} (hne : sv ≠ []) (hpos : ∀ s ∈ sv, 1 ≤ s) :
    syrPathConst sv % 2 = 1 := by
  cases sv with
  | nil => exact absurd rfl hne
  | cons s rest =>
    dsimp [syrPathConst]
    have hs1 : 1 ≤ s := hpos s (by simp)
    have h2 : 2 ∣ 2 ^ s := ⟨2 ^ (s - 1), by
      calc 2 ^ s = 2 ^ ((s - 1) + 1) := by rw [Nat.sub_add_cancel hs1]
        _ = 2 * 2 ^ (s - 1) := by rw [pow_succ']⟩
    have h2m : (2 ^ s * syrPathConst rest) % 2 = 0 := by
      rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd h2]
      simp
    have h3 : 3 ^ rest.length % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    omega

theorem syrPathConst_not_dvd_three {sv : List ℕ} (hne : sv ≠ []) :
    syrPathConst sv % 3 ≠ 0 := by
  induction sv with
  | nil => exact absurd rfl hne
  | cons s rest ih =>
    cases rest with
    | nil => simp [syrPathConst]
    | cons s' rest' =>
      dsimp [syrPathConst]
      have h3mod : 3 ^ (rest'.length + 1) % 3 = 0 := by
        rw [pow_succ', Nat.mul_mod]; simp
      have ih' : syrPathConst (s' :: rest') % 3 ≠ 0 := ih (by simp)
      have h2pow : 2 ^ s % 3 ≠ 0 := by
        intro h0
        have hdvd : 3 ∣ 2 ^ s := Nat.dvd_of_mod_eq_zero h0
        have hp : Nat.Prime 3 := by decide
        have h32 : 3 ∣ 2 := hp.dvd_of_dvd_pow hdvd
        omega
      change (3 ^ (rest'.length + 1) + 2 ^ s * syrPathConst (s' :: rest')) % 3 ≠ 0
      rw [Nat.add_mod, h3mod, zero_add, Nat.mod_mod, Nat.mul_mod]
      intro h0
      have ha_lt : 2 ^ s % 3 < 3 := Nat.mod_lt _ (by omega)
      have hb_lt : syrPathConst (s' :: rest') % 3 < 3 := Nat.mod_lt _ (by omega)
      by_cases ha1 : 2 ^ s % 3 = 1 <;> by_cases hb1 : syrPathConst (s' :: rest') % 3 = 1
      · simp [ha1, hb1] at h0
      · have hb2 : syrPathConst (s' :: rest') % 3 = 2 := by omega
        simp [ha1, hb2] at h0
      · have ha2 : 2 ^ s % 3 = 2 := by omega
        simp [ha2, hb1] at h0
      · have ha2 : 2 ^ s % 3 = 2 := by omega
        have hb2 : syrPathConst (s' :: rest') % 3 = 2 := by omega
        simp [ha2, hb2] at h0

theorem two_pow_sum_mul_syrOdd_iter (k x : ℕ) :
    2 ^ (syrPathList k x).sum * syrOdd^[k] x =
      3 ^ k * x + syrPathConst (syrPathList k x) := by
  induction k generalizing x with
  | zero => simp [syrPathList, syrPathConst]
  | succ k ih =>
    dsimp [syrPathList, syrPathConst]
    rw [syrPathList_length k (syrOdd x)]
    rw [pow_add, mul_assoc, ih (syrOdd x), mul_add, ← mul_assoc (2 ^ syrVal x),
      mul_right_comm (2 ^ syrVal x) (3 ^ k) (syrOdd x), two_pow_syrVal_mul_syrOdd x]
    rw [pow_succ']
    ring

theorem syr_kstep_of_affine_eq (sv : List ℕ) (hsv : ∀ s ∈ sv, 1 ≤ s) :
    ∀ (m x : ℕ), m % 2 = 1 → x % 2 = 1 →
      2 ^ sv.sum * m = 3 ^ sv.length * x + syrPathConst sv →
      syrOdd^[sv.length] x = m ∧ syrPathList sv.length x = sv := by
  induction sv with
  | nil =>
    intro m x _ _ heq
    simp [syrPathConst] at heq
    exact ⟨heq.symm, rfl⟩
  | cons s rest ih =>
    intro m x hm2 hx2 heq
    have hs1 : 1 ≤ s := hsv s (by simp)
    cases rest with
    | nil =>
      simp only [List.length_singleton, List.sum_singleton, syrPathConst, List.length_nil,
        pow_zero, mul_zero, add_zero, pow_one, Function.iterate_one] at heq ⊢
      have hres := syrOdd_and_syrVal_eq hx2 hm2 heq.symm
      exact ⟨hres.2, by simp [syrPathList, hres.1]⟩
    | cons s' rest' =>
      set R := s' :: rest'
      have hR_pos : ∀ r ∈ R, 1 ≤ r := fun r hr => hsv r (by simp [R, hr])
      have hR_sum_pos : 1 ≤ R.sum := by
        calc 1 ≤ s' := hR_pos s' (by simp [R])
          _ ≤ s' + rest'.sum := Nat.le_add_right _ _
          _ = R.sum := rfl
      have hsum : (s :: R).sum = s + R.sum := rfl
      have hlen : (s :: R).length = R.length + 1 := rfl
      have hc : syrPathConst (s :: R) = 3 ^ R.length + 2 ^ s * syrPathConst R := rfl
      rw [hsum, hlen, hc, pow_add, pow_succ] at heq
      have hrew : 2 ^ s * (2 ^ R.sum * m) =
          3 ^ R.length * (3 * x + 1) + 2 ^ s * syrPathConst R := by
        linarith
      have hdvd_lhs : 2 ^ s ∣ 3 ^ R.length * (3 * x + 1) := by
        have hdiff : 2 ^ s * (2 ^ R.sum * m - syrPathConst R) = 3 ^ R.length * (3 * x + 1) := by
          rw [Nat.mul_sub_left_distrib]
          omega
        exact ⟨2 ^ R.sum * m - syrPathConst R, hdiff.symm⟩
      have hcop : Nat.Coprime (2 ^ s) (3 ^ R.length) :=
        (by decide : Nat.Coprime 2 3).pow s R.length
      have hdvd31 : 2 ^ s ∣ 3 * x + 1 := hcop.dvd_of_dvd_mul_left hdvd_lhs
      rcases hdvd31 with ⟨x1, hx1_eq⟩
      have heq_sub : 2 ^ R.sum * m = 3 ^ R.length * x1 + syrPathConst R := by
        have hmul_eq : 2 ^ s * (2 ^ R.sum * m) = 2 ^ s * (3 ^ R.length * x1 + syrPathConst R) := by
          calc 2 ^ s * (2 ^ R.sum * m)
              = 3 ^ R.length * (3 * x + 1) + 2 ^ s * syrPathConst R := hrew
            _ = 3 ^ R.length * (2 ^ s * x1) + 2 ^ s * syrPathConst R := by rw [hx1_eq]
            _ = 2 ^ s * (3 ^ R.length * x1 + syrPathConst R) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul_eq
      have hx1_odd : x1 % 2 = 1 := by
        have hcR_odd : syrPathConst R % 2 = 1 := syrPathConst_odd_of_pos (by simp [R]) hR_pos
        have h2R : (2 ^ R.sum * m) % 2 = 0 := by
          have hd : 2 ∣ 2 ^ R.sum := ⟨2 ^ (R.sum - 1), by
            calc 2 ^ R.sum = 2 ^ ((R.sum - 1) + 1) := by rw [Nat.sub_add_cancel hR_sum_pos]
              _ = 2 * 2 ^ (R.sum - 1) := by rw [pow_succ']⟩
          rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd hd]; simp
        have h3R : 3 ^ R.length % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        by_contra hne
        have hev : x1 % 2 = 0 := by omega
        have hRHS : (3 ^ R.length * x1 + syrPathConst R) % 2 = 1 := by
          rw [Nat.add_mod, Nat.mul_mod, hev]; omega
        omega
      have hstep := syrOdd_and_syrVal_eq hx2 hx1_odd hx1_eq
      rcases ih hR_pos m x1 hm2 hx1_odd heq_sub with ⟨hiter, hlist⟩
      refine ⟨?_, ?_⟩
      · change syrOdd^[R.length] (syrOdd x) = m
        rw [hstep.2]
        exact hiter
      · dsimp [syrPathList]
        rw [hstep.1, hstep.2, hlist]

/-- Unique odd residue `m < 2 * 3 ^ k` solving `2 ^ S * m ≡ syrPathConst sv [MOD 3 ^ k]`. -/
private def wirschingTargetMod (k S : ℕ) (sv : List ℕ) : ℕ :=
  letI : NeZero (3 ^ k) := ⟨pow_ne_zero k (by omega)⟩
  let u : ZMod (3 ^ k) := (2 : ZMod (3 ^ k))⁻¹ ^ S * (syrPathConst sv : ZMod (3 ^ k))
  if u.val % 2 = 1 then u.val else u.val + 3 ^ k

private lemma wirschingTargetMod_spec (k S : ℕ) (hk : 1 ≤ k) {sv : List ℕ} (hne : sv ≠ []) :
    let m := wirschingTargetMod k S sv
    m < 2 * 3 ^ k ∧ m % 2 = 1 ∧ m % 3 ≠ 0 ∧ (2 ^ S * m) % 3 ^ k = syrPathConst sv % 3 ^ k := by
  dsimp [wirschingTargetMod]
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by omega)⟩
  set u : ZMod (3 ^ k) := (2 : ZMod (3 ^ k))⁻¹ ^ S * (syrPathConst sv : ZMod (3 ^ k))
  have hval_lt : u.val < 3 ^ k := ZMod.val_lt u
  have h3odd : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have hcop : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
  have h2u : IsUnit (2 : ZMod (3 ^ k)) :=
    ⟨ZMod.unitOfCoprime 2 hcop, ZMod.coe_unitOfCoprime 2 hcop⟩
  have h2inv : (2 : ZMod (3 ^ k)) * (2 : ZMod (3 ^ k))⁻¹ = 1 := ZMod.mul_inv_of_unit 2 h2u
  have hz_eq : (2 : ZMod (3 ^ k)) ^ S * u = (syrPathConst sv : ZMod (3 ^ k)) := by
    dsimp [u]
    rw [← mul_assoc, ← mul_pow, h2inv, one_pow, one_mul]
  have hz_mod : (2 ^ S * u.val) % 3 ^ k = syrPathConst sv % 3 ^ k := by
    have hv := congrArg ZMod.val hz_eq
    have hL : ((2 : ZMod (3 ^ k)) ^ S * u).val = (2 ^ S * u.val) % 3 ^ k := by
      have : (2 : ZMod (3 ^ k)) ^ S * u = ((2 ^ S * u.val : ℕ) : ZMod (3 ^ k)) := by
        push_cast; simp
      rw [this, ZMod.val_natCast]
    have hR : ((syrPathConst sv : ℕ) : ZMod (3 ^ k)).val = syrPathConst sv % 3 ^ k := by
      rw [ZMod.val_natCast]
    rw [hL, hR] at hv
    exact hv
  have h3dvd : 3 ∣ 3 ^ k := ⟨3 ^ (k - 1), by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk]
      _ = 3 * 3 ^ (k - 1) := by rw [pow_succ']⟩
  have hnot3 : ∀ m, (2 ^ S * m) % 3 ^ k = syrPathConst sv % 3 ^ k → m % 3 ≠ 0 := by
    intro m heqm hm3
    have hd3m : 3 ∣ 2 ^ S * m := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hm3) _
    have hmod_c : (2 ^ S * m) % 3 = syrPathConst sv % 3 := by
      have hdiv_eq : ((2 ^ S * m) % 3 ^ k) % 3 = (syrPathConst sv % 3 ^ k) % 3 :=
        congrArg (· % 3) heqm
      rwa [Nat.mod_mod_of_dvd _ h3dvd, Nat.mod_mod_of_dvd _ h3dvd] at hdiv_eq
    have h0 : (2 ^ S * m) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd3m
    exact syrPathConst_not_dvd_three hne (by omega)
  split_ifs with hod
  · exact ⟨by omega, hod, hnot3 u.val hz_mod, hz_mod⟩
  · have hm_lt : u.val + 3 ^ k < 2 * 3 ^ k := by omega
    have hm_odd : (u.val + 3 ^ k) % 2 = 1 := by omega
    have hm_mod : (2 ^ S * (u.val + 3 ^ k)) % 3 ^ k = syrPathConst sv % 3 ^ k := by
      rw [mul_add, Nat.add_mul_mod_self_right, hz_mod]
    exact ⟨hm_lt, hm_odd, hnot3 _ hm_mod, hm_mod⟩

/-- **Exact Wirsching Global `k`-Step Composition Partition**:
    For every `k ≥ 1` and `S ≥ k`, the set of compatible pairs `(m, sv)` (`m < 2 * 3^k`
    odd non-leaf, `sv` a `k`-tuple of positive `2`-adic weights summing to `S`, satisfying
    `2 ^ S * m ≡ syrPathConst sv [MOD 3 ^ k]`) is in exact bijection with `posCompsFinset k S`,
    and has exact cardinality `wirschingACount k S = Nat.choose (S - 1) (k - 1)`. -/
theorem wirsching_k_step_global_partition (k S : ℕ) (hk : 1 ≤ k) (hS : k ≤ S) :
    (((Finset.range (2 * 3 ^ k)) ×ˢ posCompsFinset k S).filter fun p =>
      p.1 % 2 = 1 ∧ p.1 % 3 ≠ 0 ∧ (2 ^ S * p.1) % 3 ^ k = syrPathConst p.2 % 3 ^ k).card =
      wirschingACount k S ∧
    (((Finset.range (2 * 3 ^ k)) ×ˢ posCompsFinset k S).filter fun p =>
      p.1 % 2 = 1 ∧ p.1 % 3 ≠ 0 ∧ (2 ^ S * p.1) % 3 ^ k = syrPathConst p.2 % 3 ^ k).card =
      Nat.choose (S - 1) (k - 1) := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by omega)⟩
  have hcop : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
  have h2u : IsUnit (2 : ZMod (3 ^ k)) :=
    ⟨ZMod.unitOfCoprime 2 hcop, ZMod.coe_unitOfCoprime 2 hcop⟩
  have huniq : ∀ sv ∈ posCompsFinset k S, ∀ m1 m2 : ℕ,
      m1 < 2 * 3 ^ k → m1 % 2 = 1 → (2 ^ S * m1) % 3 ^ k = syrPathConst sv % 3 ^ k →
      m2 < 2 * 3 ^ k → m2 % 2 = 1 → (2 ^ S * m2) % 3 ^ k = syrPathConst sv % 3 ^ k →
      m1 = m2 := by
    intro sv _ m1 m2 hm1_lt hm1_odd hm1_mod hm2_lt hm2_odd hm2_mod
    have hz1 : (2 : ZMod (3 ^ k)) ^ S * (m1 : ZMod (3 ^ k)) = (syrPathConst sv : ZMod (3 ^ k)) := by
      have : ((2 ^ S * m1 : ℕ) : ZMod (3 ^ k)) = ((syrPathConst sv : ℕ) : ZMod (3 ^ k)) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm1_mod
      simpa using this
    have hz2 : (2 : ZMod (3 ^ k)) ^ S * (m2 : ZMod (3 ^ k)) = (syrPathConst sv : ZMod (3 ^ k)) := by
      have : ((2 ^ S * m2 : ℕ) : ZMod (3 ^ k)) = ((syrPathConst sv : ℕ) : ZMod (3 ^ k)) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm2_mod
      simpa using this
    have hz_eq : (m1 : ZMod (3 ^ k)) = (m2 : ZMod (3 ^ k)) := (h2u.pow S).mul_left_cancel (hz1.trans hz2.symm)
    have hmod : m1 % 3 ^ k = m2 % 3 ^ k := by
      simpa [ZMod.val_natCast] using congrArg ZMod.val hz_eq
    have h3odd : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have hq1 : m1 = m1 % 3 ^ k + 3 ^ k * (m1 / 3 ^ k) := (Nat.mod_add_div m1 (3 ^ k)).symm
    have hq2 : m2 = m2 % 3 ^ k + 3 ^ k * (m2 / 3 ^ k) := (Nat.mod_add_div m2 (3 ^ k)).symm
    have hd1 : m1 / 3 ^ k < 2 := Nat.div_lt_of_lt_mul (by linarith : m1 < 3 ^ k * 2)
    have hd2 : m2 / 3 ^ k < 2 := Nat.div_lt_of_lt_mul (by linarith : m2 < 3 ^ k * 2)
    have hd1_cases : m1 / 3 ^ k = 0 ∨ m1 / 3 ^ k = 1 := by
      generalize m1 / 3 ^ k = d at hd1 ⊢; omega
    have hd2_cases : m2 / 3 ^ k = 0 ∨ m2 / 3 ^ k = 1 := by
      generalize m2 / 3 ^ k = d at hd2 ⊢; omega
    rcases hd1_cases with hd1_0 | hd1_1 <;> rcases hd2_cases with hd2_0 | hd2_1
    · rw [hd1_0] at hq1; rw [hd2_0] at hq2; omega
    · rw [hd1_0] at hq1; rw [hd2_1] at hq2; omega
    · rw [hd1_1] at hq1; rw [hd2_0] at hq2; omega
    · rw [hd1_1] at hq1; rw [hd2_1] at hq2; omega
  have hcard :
      (((Finset.range (2 * 3 ^ k)) ×ˢ posCompsFinset k S).filter fun p =>
        p.1 % 2 = 1 ∧ p.1 % 3 ≠ 0 ∧ (2 ^ S * p.1) % 3 ^ k = syrPathConst p.2 % 3 ^ k).card =
      (posCompsFinset k S).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.2
    · intro p1 hp1 p2 hp2 hEq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
      rw [← hEq] at hp2
      have hm_eq := huniq p1.2 hp1.1.2 p1.1 p2.1 hp1.1.1 hp1.2.1 hp1.2.2.2
        hp2.1.1 hp2.2.1 hp2.2.2.2
      exact Prod.ext hm_eq hEq
    · intro sv hsv
      have hlen : sv.length = k := (mem_posCompsFinset k S sv).mp hsv |>.1
      have hne : sv ≠ [] := by intro h; simp [h] at hlen; omega
      have hspec := wirschingTargetMod_spec k S hk hne
      refine ⟨(wirschingTargetMod k S sv, sv), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hspec.1, hsv⟩, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩
  rw [hcard, card_posCompsFinset]
  exact ⟨rfl, wirschingACount_eq_choose S k hk hS⟩

/-- Exact truncated branching model tracking `(leaves ≡ 0 mod 3, live ≡ 1 mod 3, live ≡ 2 mod 3)`. -/
def wirschingBranchStep (M : ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (M * (st.2.1 + st.2.2), M * (st.2.1 + st.2.2), M * (st.2.1 + st.2.2))

/-- Bounded `k`-step exponent vectors `(s_1, ..., s_k) ∈ [1..N]^k`. -/
def boundedPosPaths : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | k + 1, N =>
    (Finset.Icc 1 N).biUnion fun s =>
      (boundedPosPaths k N).map ⟨fun rest => s :: rest, List.cons_injective⟩

/-- **Exact `3`-Adic Non-Divisibility Survival Recurrence & Total Composition Weight**:
    1. For every odd non-leaf `m` and `M : ℕ`, among `j ∈ [0 .. 3M - 1]`, **EXACTLY `M`**
       branches hit `0 mod 3` (leaves), **`M`** hit `1 mod 3`, and **`M`** hit `2 mod 3`.
    2. Iterating `wirschingBranchStep M` `k ≥ 1` times from `(0, c1, c2)` preserves exact `2/3`
       survival ratio (`live(k) = (2 * M)^k * (c1 + c2)` and `leaves(k) = M * (2 * M)^(k - 1) * (c1 + c2)`).
    3. Total `2`-adic Haar weight of all `k`-step bounded positive compositions `[1..N]^k`
       equals `(1 - 2^(-N))^k < 1` (`k ≥ 1`). -/
theorem wirsching_mod3_survival_recurrence :
    (∀ (m M r : ℕ), m % 3 ≠ 0 → r < 3 →
      ((Finset.range (3 * M)).filter (fun j => predBranch m j % 3 = r)).card = M) ∧
    (∀ (M c1 c2 k : ℕ), 1 ≤ k →
      ((wirschingBranchStep M)^[k] (0, c1, c2)).2.1 +
        ((wirschingBranchStep M)^[k] (0, c1, c2)).2.2 = (2 * M) ^ k * (c1 + c2) ∧
      3 * ((wirschingBranchStep M)^[k] (0, c1, c2)).1 =
        ((wirschingBranchStep M)^[k] (0, c1, c2)).1 +
        ((wirschingBranchStep M)^[k] (0, c1, c2)).2.1 +
        ((wirschingBranchStep M)^[k] (0, c1, c2)).2.2) ∧
    (∀ (k N : ℕ),
      (∑ sv ∈ boundedPosPaths k N, (1 : ℚ) / 2 ^ sv.sum = (1 - (1 : ℚ) / 2 ^ N) ^ k) ∧
      (1 ≤ k → ∑ sv ∈ boundedPosPaths k N, (1 : ℚ) / 2 ^ sv.sum < 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m M r hm3 hr
    rw [Finset.card_filter]
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 3 * (M + 1) = 3 * M + 3 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h0 : predBranch m (3 * M) % 3 < 3 := Nat.mod_lt _ (by omega)
      have h1 : predBranch m (3 * M + 1) % 3 = (predBranch m (3 * M) + 1) % 3 :=
        predBranch_mod_three_shift hm3 (3 * M) 1
      have h2 : predBranch m (3 * M + 2) % 3 = (predBranch m (3 * M) + 2) % 3 :=
        predBranch_mod_three_shift hm3 (3 * M) 2
      rw [h1, h2]
      split_ifs <;> omega
  · intro M c1 c2 k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hiter : ∀ t : ℕ,
        ((wirschingBranchStep M)^[t + 1] (0, c1, c2)).2.1 +
          ((wirschingBranchStep M)^[t + 1] (0, c1, c2)).2.2 = (2 * M) ^ (t + 1) * (c1 + c2) ∧
        ((wirschingBranchStep M)^[t + 1] (0, c1, c2)).1 =
          ((wirschingBranchStep M)^[t + 1] (0, c1, c2)).2.1 ∧
        ((wirschingBranchStep M)^[t + 1] (0, c1, c2)).2.1 =
          ((wirschingBranchStep M)^[t + 1] (0, c1, c2)).2.2 := by
      intro t
      induction t with
      | zero =>
        simp [wirschingBranchStep]
        ring
      | succ t iht =>
        rw [show t + 1 + 1 = (t + 1) + 1 by rfl, Function.iterate_succ_apply']
        set st := (wirschingBranchStep M)^[t + 1] (0, c1, c2)
        have hstep : wirschingBranchStep M st =
            (M * (st.2.1 + st.2.2), M * (st.2.1 + st.2.2), M * (st.2.1 + st.2.2)) := rfl
        rw [hstep]
        refine ⟨by simp only [iht.1, pow_succ']; ring, rfl, rfl⟩
    rcases hiter k' with ⟨hsum, h12, h23⟩
    rw [Nat.succ_eq_add_one]
    exact ⟨hsum, by omega⟩
  · intro k N
    have hsingle : ∑ s ∈ Finset.Icc 1 N, (1 : ℚ) / 2 ^ s = 1 - (1 : ℚ) / 2 ^ N := by
      have hIcc : Finset.Icc 1 N = (Finset.range N).map ⟨(· + 1), Nat.succ_injective⟩ := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro hx; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega
      rw [hIcc, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hfac : ∑ j ∈ Finset.range N, (1 : ℚ) / 2 ^ (j + 1) =
          ((1 : ℚ) / 2) * ∑ j ∈ Finset.range N, (1 : ℚ) / 2 ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]; ring
      rw [hfac, sum_range_one_div_pow 2 (by norm_num) (by norm_num) N]
      ring
    have hmain : ∑ sv ∈ boundedPosPaths k N, (1 : ℚ) / 2 ^ sv.sum =
        (1 - (1 : ℚ) / 2 ^ N) ^ k := by
      induction k with
      | zero => simp [boundedPosPaths]
      | succ k ih =>
        dsimp [boundedPosPaths]
        rw [Finset.sum_biUnion]
        · have hterm : ∀ s ∈ Finset.Icc 1 N,
              (∑ x ∈ (boundedPosPaths k N).map ⟨fun rest => s :: rest, List.cons_injective⟩,
                (1 : ℚ) / 2 ^ x.sum) =
              ((1 : ℚ) / 2 ^ s) * (1 - (1 : ℚ) / 2 ^ N) ^ k := by
            intro s _
            rw [Finset.sum_map]
            simp only [Function.Embedding.coeFn_mk, List.sum_cons]
            rw [← ih, Finset.mul_sum]
            refine Finset.sum_congr rfl fun rest _ => ?_
            rw [pow_add]; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsingle, pow_succ']
        · intro a _ b _ hab
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
          rintro l ⟨r1, _, rfl⟩ ⟨r2, _, hEq⟩
          simp only [List.cons.injEq] at hEq
          exact hab hEq.1.symm
    refine ⟨hmain, fun hk => ?_⟩
    rw [hmain]
    have hnonneg : (0 : ℚ) ≤ 1 - (1 : ℚ) / 2 ^ N := by
      have hle : (1 : ℚ) / 2 ^ N ≤ 1 := by
        rw [div_le_iff₀ (pow_pos (by norm_num) N), one_mul]
        norm_cast
        exact Nat.one_le_pow N 2 (by omega)
      linarith
    have hlt1 : 1 - (1 : ℚ) / 2 ^ N < 1 := by
      have hpos : (0 : ℚ) < (1 : ℚ) / 2 ^ N := div_pos one_pos (pow_pos (by norm_num) N)
      linarith
    exact pow_lt_one₀ hnonneg hlt1 (by omega)

/-!
===============================================================================
## §3. Master Capstone: Wirsching Tree, `3`-Adic Leaf Law, & Weight Recurrence
===============================================================================
-/

/-- **Master Capstone (`Phase 21 Wave 7`)**: Unifies:
    1. Exact `3`-Adic Leaf Law (`three_adic_leaf_law`): every `m ≡ 3 (mod 6)` has ZERO odd
       Syracuse predecessors (`∀ x odd, syrOdd x ≠ m`),
    2. Exact infinite strictly increasing backward predecessor branches `pred1` / `pred2`
       and unique `pred1 1 0 = 1` self-loop (`backward_predecessor_exact_characterization`),
    3. Global bijection `({m odd : 3 ∤ m} × ℕ) ≃ {x odd}` and `{0, ∞}` in-degree partition
       (`syracuse_predecessor_global_bijection`),
    4. Exact `mod 3` (`Fin 3 ≃ Fin 3`), `mod 9` (`Fin 9 ≃ Fin 9`), and `mod 27` branching
       transition laws (`predBranch_mod_three_bijective`, `predBranch_mod_nine_bijective`),
    5. Exact finite-weight predecessor densities (`< 1/3` and `< 2/3`), `mod 9` `2`-adic
       leaf/survival weights (mean survival `1/3`), and exact `k = 1, 2, 3` predecessor sets
       of `1` below `100` (`pred_of_one_lt_100`),
    6. Exact Wirsching `a(k, S) = Nat.choose (S - 1) (k - 1)` `k`-step `mod (2 * 3^k)`
       composition bijection (`wirsching_k_step_global_partition`) and `mod 3` survival
       recurrence (`wirsching_mod3_survival_recurrence`). -/
theorem wirsching_backward_predecessor_tree_and_three_adic_leaf_master :
    (∀ m : ℕ, m % 6 = 3 → ∀ x : ℕ, x % 2 = 1 → syrOdd x ≠ m) ∧
    (∀ m : ℕ, m % 6 = 1 → ∀ x : ℕ, x % 2 = 1 → (syrOdd x = m ↔ ∃ j : ℕ, x = pred1 m j)) ∧
    (∀ m : ℕ, m % 6 = 5 → ∀ x : ℕ, x % 2 = 1 → (syrOdd x = m ↔ ∃ j : ℕ, x = pred2 m j)) ∧
    Function.Bijective syracusePredecessorEquiv ∧
    (∀ (m : ℕ), m % 3 ≠ 0 → ∀ j₀ : ℕ,
      Function.Bijective
        (fun r : Fin 9 => (⟨predBranch m (j₀ + r.1) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9))) ∧
    (∀ J : ℕ, ∑ j ∈ Finset.range J, (1 : ℚ) / 4 ^ (j + 1) < 1 / 3 ∧
      ∑ j ∈ Finset.range J, (1 : ℚ) / (2 * 4 ^ j) < 2 / 3) ∧
    ((Finset.range 100).filter (fun x => x % 2 = 1 ∧ syrOdd x = 1) = {1, 5, 21, 85} ∧
     (Finset.range 100).filter (fun x => x % 2 = 1 ∧ syrOdd^[2] x = 1) =
       {1, 3, 5, 13, 21, 53, 85} ∧
     (Finset.range 100).filter (fun x => x % 2 = 1 ∧ syrOdd^[3] x = 1) =
       {1, 3, 5, 13, 17, 21, 35, 53, 69, 75, 85}) ∧
    (∀ k S : ℕ, 1 ≤ k → k ≤ S →
      (((Finset.range (2 * 3 ^ k)) ×ˢ posCompsFinset k S).filter fun p =>
        p.1 % 2 = 1 ∧ p.1 % 3 ≠ 0 ∧ (2 ^ S * p.1) % 3 ^ k = syrPathConst p.2 % 3 ^ k).card =
        Nat.choose (S - 1) (k - 1)) ∧
    (∀ (m M r : ℕ), m % 3 ≠ 0 → r < 3 →
      ((Finset.range (3 * M)).filter (fun j => predBranch m j % 3 = r)).card = M) := by
  refine ⟨three_adic_leaf_law.2.2, ?_, ?_, syracuse_predecessor_global_bijection.1,
    fun m hm3 j₀ => predBranch_mod_nine_bijective hm3 j₀,
    fun J => ⟨(predecessor_density_sum_mod6_one J).2, (predecessor_density_sum_mod6_five J).2⟩,
    ⟨pred_of_one_lt_100.1, pred_of_one_lt_100.2.1, pred_of_one_lt_100.2.2.1⟩,
    fun k S hk hS => (wirsching_k_step_global_partition k S hk hS).2,
    wirsching_mod3_survival_recurrence.1⟩
  · intro m hm6 x hx
    exact (backward_predecessor_exact_characterization.1 m hm6).2.2 x hx
  · intro m hm6 x hx
    exact (backward_predecessor_exact_characterization.2.1 m hm6).2.2 x hx

end Collatz.WirschingBackwardPredecessorTreeAndThreeAdicLeafLaw

end
