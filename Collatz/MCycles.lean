module

public import Collatz.Steiner
public import Collatz.FastBoundedCheck

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Simons–de Weger `m`-Cycles: Universal Pure-ℕ Height Bounds, Farey Bootstraps, and Elimination of `m ∈ {2, 3, 4, 5, 6}`

This file formalizes the Simons–de Weger chain-equation framework for `m`-cycles (cycles with `m`
local minima / rising-falling waves) of the Collatz map, using standard Lean axioms only:

1. **Exact `MCycle m` Structure & Bridge to `syracuseStep`**:
   Every `C : MCycle m` defines a genuine periodic orbit `syracuseIter C.K (C.x 0) = C.x 0`,
   connecting directly to `nontrivial_cycle_length_ge_253` (`Collatz.FareyCycles`) and
   `nontrivial_cycle_length_ge_1636` (`Collatz.FastBoundedCheck`).
2. **Core Pure-ℕ Simons–de Weger Inequalities (Unconditional, all `m ≥ 1`)**:
   - `mCycle_pow_lt`: `3 ^ C.K < 2 ^ C.S`.
   - `mCycle_product_bound`: `2 ^ C.S * xmin ^ m < 3 ^ C.K * (xmin + 1) ^ m`.
   - `mCycle_chain_step`: `2 ^ (C.k i) * (C.x (i + 1) + 1) < 3 ^ (C.k i) * (C.x i + 1)`.
3. **Universal Pure-ℕ Exponential Height Bound (Unconditional, all `m ≥ 1`)**:
   With `mCycleHeightExp 1 = 1` and `mCycleHeightExp (r + 1) = 8 * mCycleHeightExp r + 5 ^ r`
   (`1, 13, 129, 1157, 9881, 82173, ...`), every `C : MCycle m` satisfies
   `2 ^ (5 ^ (m - 1) * C.K) ≤ (xmin + 1) ^ (mCycleHeightExp m)` (proved via `3 ^ 5 < 2 ^ 8`).
4. **Unconditional Farey Bootstraps (Zero Rhin)**:
   - `twoCycle_K_ge_971`, `threeCycle_K_ge_971`, `fourCycle_K_ge_1636` (from `K ≥ 253` alone);
   - `fiveCycle_K_ge_2966`, `sixCycle_K_ge_4961` (from audited `nontrivial_cycle_length_ge_1636`).
5. **Conditional Elimination of Nontrivial `2`-, `3`-, `4`-, `5`-, and `6`-Cycles
   (Explicit `RhinLogBoundNat` Parameter)**:
   `no_nontrivial_twoCycle_of_rhin`, `no_nontrivial_threeCycle_of_rhin`,
   `no_nontrivial_fourCycle_of_rhin`, `no_nontrivial_fiveCycle_of_rhin`, and
   `no_nontrivial_sixCycle_of_rhin`, each taking ONLY `RhinLogBoundNat` as an explicit parameter.
-/

@[expose] public section

/-!
## 1. Simons–de Weger `m`-Cycle Structure, Rotation, and Bridge to `syracuseStep`
-/

section MCycleDef

/-- An abstract Simons–de Weger `m`-cycle of positive integers (`m ≥ 1`), parameterized by `m`
rising-run lengths `k i ≥ 1`, `m` falling-run lengths `ℓ i ≥ 1`, odd multipliers `h i ≥ 1`,
and local minima `x i = h i * 2 ^ (k i) - 1` linked by `2 ^ (ℓ i) * x (i + 1) = h i * 3 ^ (k i) - 1`. -/
structure MCycle (m : ℕ) where
  hm : 0 < m
  k : Fin m → ℕ
  ℓ : Fin m → ℕ
  h : Fin m → ℕ
  x : Fin m → ℕ
  hk : ∀ i, 0 < k i
  hℓ : ∀ i, 0 < ℓ i
  hh_pos : ∀ i, 0 < h i
  hh_odd : ∀ i, Odd (h i)
  hx_eq : ∀ i, x i + 1 = h i * 2 ^ (k i)
  hstep : ∀ i : Fin m,
    2 ^ (ℓ i) * x ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ = h i * 3 ^ (k i) - 1

/-- Total number of odd steps `K = ∑ i, k i` in an `m`-cycle. -/
def MCycle.K {m : ℕ} (C : MCycle m) : ℕ :=
  ∑ i : Fin m, C.k i

/-- Total number of divisions by `2`, `S = K + ∑ i, ℓ i`, in an `m`-cycle. -/
def MCycle.S {m : ℕ} (C : MCycle m) : ℕ :=
  C.K + ∑ i : Fin m, C.ℓ i

/-- Next cyclic index `(i + 1) % m` in `Fin m`. -/
def MCycle.nextIdx {m : ℕ} (C : MCycle m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ C.hm⟩

theorem MCycle.x_pos {m : ℕ} (C : MCycle m) (i : Fin m) : 0 < C.x i := by
  have hx := C.hx_eq i
  have hh := C.hh_pos i
  have h2 : 2 ≤ 2 ^ (C.k i) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (C.k i) := Nat.pow_le_pow_right (by omega) (C.hk i)
  have hmul : 2 ≤ C.h i * 2 ^ (C.k i) := by nlinarith
  omega

theorem MCycle.x_mod_two {m : ℕ} (C : MCycle m) (i : Fin m) : C.x i % 2 = 1 := by
  have hx := C.hx_eq i
  have h2 : 2 ∣ 2 ^ (C.k i) := dvd_pow_self 2 (by have := C.hk i; omega)
  rcases h2 with ⟨q, hq⟩
  rw [hq] at hx
  have hmul : C.h i * (2 * q) = 2 * (C.h i * q) := by ring
  rw [hmul] at hx
  omega

theorem MCycle.x_odd {m : ℕ} (C : MCycle m) (i : Fin m) : Odd (C.x i) :=
  Nat.odd_iff.mpr (C.x_mod_two i)

theorem MCycle.K_pos {m : ℕ} (C : MCycle m) : 0 < C.K := by
  unfold MCycle.K
  have h0 : (⟨0, C.hm⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
  exact lt_of_lt_of_le (C.hk ⟨0, C.hm⟩)
    (Finset.single_le_sum (f := C.k) (fun _ _ => Nat.zero_le _) h0)

/-- Cyclically rotate an `m`-cycle so that index `i₀` moves to index `0`. -/
def MCycle.rotate {m : ℕ} (C : MCycle m) (i₀ : Fin m) : MCycle m where
  hm := C.hm
  k := fun i => C.k ⟨(i.val + i₀.val) % m, Nat.mod_lt _ C.hm⟩
  ℓ := fun i => C.ℓ ⟨(i.val + i₀.val) % m, Nat.mod_lt _ C.hm⟩
  h := fun i => C.h ⟨(i.val + i₀.val) % m, Nat.mod_lt _ C.hm⟩
  x := fun i => C.x ⟨(i.val + i₀.val) % m, Nat.mod_lt _ C.hm⟩
  hk := fun i => C.hk _
  hℓ := fun i => C.hℓ _
  hh_pos := fun i => C.hh_pos _
  hh_odd := fun i => C.hh_odd _
  hx_eq := fun i => C.hx_eq _
  hstep := fun i => by
    have hidx : ((i.val + 1) % m + i₀.val) % m = ((i.val + i₀.val) % m + 1) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hfin : (⟨((i.val + 1) % m + i₀.val) % m, Nat.mod_lt _ C.hm⟩ : Fin m) =
        ⟨((i.val + i₀.val) % m + 1) % m, Nat.mod_lt _ C.hm⟩ := Fin.ext hidx
    rw [hfin]
    exact C.hstep ⟨(i.val + i₀.val) % m, Nat.mod_lt _ C.hm⟩

private theorem eq_of_add_mod_eq {m a b c : ℕ} (ha : a < m) (hb : b < m)
    (h : (a + c) % m = (b + c) % m) : a = b := by
  have hmod : a ≡ b [MOD m] := Nat.ModEq.add_right_cancel' c h
  rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hmod

private theorem fin_add_mod_bijective {m : ℕ} (hm : 0 < m) (i₀ : Fin m) :
    Function.Bijective (fun i : Fin m => (⟨(i.val + i₀.val) % m, Nat.mod_lt _ hm⟩ : Fin m)) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro a b hab
  have hval : (a.val + i₀.val) % m = (b.val + i₀.val) % m := congrArg Fin.val hab
  exact Fin.ext (eq_of_add_mod_eq a.isLt b.isLt hval)

theorem MCycle.rotate_K {m : ℕ} (C : MCycle m) (i₀ : Fin m) : (C.rotate i₀).K = C.K := by
  unfold MCycle.K MCycle.rotate
  exact Fintype.sum_bijective
    (fun i : Fin m => (⟨(i.val + i₀.val) % m, Nat.mod_lt _ C.hm⟩ : Fin m))
    (fin_add_mod_bijective C.hm i₀) _ _ (fun _ => rfl)

theorem MCycle.rotate_S {m : ℕ} (C : MCycle m) (i₀ : Fin m) : (C.rotate i₀).S = C.S := by
  unfold MCycle.S
  rw [C.rotate_K i₀]
  congr 1
  exact Fintype.sum_bijective
    (fun i : Fin m => (⟨(i.val + i₀.val) % m, Nat.mod_lt _ C.hm⟩ : Fin m))
    (fin_add_mod_bijective C.hm i₀) _ _ (fun _ => rfl)

theorem MCycle.rotate_x_zero {m : ℕ} (C : MCycle m) (i₀ : Fin m) :
    (C.rotate i₀).x ⟨0, C.hm⟩ = C.x i₀ := by
  dsimp [MCycle.rotate]
  congr 1
  apply Fin.ext
  simpa using Nat.mod_eq_of_lt i₀.isLt

private theorem stripTwos_two_pow_mul_odd {a y : ℕ} (hy : y % 2 = 1) :
    stripTwos (2 ^ a * y) = y := by
  induction a with
  | zero =>
    simp only [pow_zero, one_mul]
    exact stripTwos_odd_self hy
  | succ a ih =>
    have hne : 2 ^ (a + 1) * y ≠ 0 := by
      have : 0 < y := by omega
      have : 0 < 2 ^ (a + 1) := Nat.two_pow_pos _
      positivity
    have heven : (2 ^ (a + 1) * y) % 2 = 0 := by
      rw [pow_succ', mul_assoc]
      exact Nat.mul_mod_right 2 _
    rw [stripTwos_even hne heven]
    have hdiv : 2 ^ (a + 1) * y / 2 = 2 ^ a * y := by
      rw [pow_succ', mul_assoc]
      exact Nat.mul_div_cancel_left _ (by omega)
    rw [hdiv, ih]

/-- Bridge: executing `C.k i` accelerated Syracuse steps from local minimum `C.x i` lands
exactly on the next local minimum `C.x (i + 1)`. -/
theorem MCycle.syracuseIter_block {m : ℕ} (C : MCycle m) (i : Fin m) :
    syracuseIter (C.k i) (C.x i) = C.x (C.nextIdx i) := by
  have hpre : ∀ j ≤ C.k i - 1,
      syracuseIter j (C.x i) + 1 = C.h i * 3 ^ j * 2 ^ (C.k i - j) := by
    intro j hj
    induction j with
    | zero => simpa using C.hx_eq i
    | succ j ih =>
      have hj_le : j ≤ C.k i - 1 := by omega
      have hprev := ih hj_le
      have hkj : C.k i - j = (C.k i - (j + 1)) + 1 := by omega
      have hge1 : 1 ≤ C.k i - (j + 1) := by omega
      have h3step : 3 * syracuseIter j (C.x i) + 1 =
          2 ^ 1 * (C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) - 1) := by
        have hpos_rhs : 1 ≤ C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) :=
          Nat.mul_pos (Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by omega))) (Nat.two_pow_pos _)
        zify [hpos_rhs] at hprev ⊢
        rw [hkj, pow_succ'] at hprev
        rw [pow_one, pow_succ (3 : ℤ) j]
        linarith
      have hodd_next : (C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) - 1) % 2 = 1 := by
        have h2 : 2 ∣ 2 ^ (C.k i - (j + 1)) := dvd_pow_self 2 (by omega)
        rcases h2 with ⟨q, hq⟩
        have hpos : 1 ≤ C.h i * 3 ^ (j + 1) * (2 * q) := by
          rw [← hq]
          exact Nat.mul_pos (Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by omega))) (Nat.two_pow_pos _)
        have hmul : C.h i * 3 ^ (j + 1) * (2 * q) = 2 * (C.h i * 3 ^ (j + 1) * q) := by ring
        rw [hq]
        rw [hmul] at hpos ⊢
        omega
      rw [syracuseIter_succ']
      unfold syracuseStep
      rw [h3step, stripTwos_two_pow_mul_odd hodd_next]
      have hpos : 1 ≤ C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) :=
        Nat.mul_pos (Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by omega))) (Nat.two_pow_pos _)
      omega
  have hlast := hpre (C.k i - 1) le_rfl
  have hk_sub : C.k i - (C.k i - 1) = 1 := by have := C.hk i; omega
  rw [hk_sub, pow_one] at hlast
  have h3last : 3 * syracuseIter (C.k i - 1) (C.x i) + 1 =
      2 ^ (C.ℓ i + 1) * C.x (C.nextIdx i) := by
    have hst := C.hstep i
    change 2 ^ C.ℓ i * C.x (C.nextIdx i) = C.h i * 3 ^ C.k i - 1 at hst
    have h1 : 1 ≤ C.h i * 3 ^ C.k i := Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by omega))
    have hk1 : C.k i = (C.k i - 1) + 1 := by have := C.hk i; omega
    zify [h1] at hlast hst ⊢
    rw [pow_succ']
    have h3pow : (3 : ℤ) ^ C.k i = (3 : ℤ) ^ (C.k i - 1) * 3 := by
      nth_rw 1 [hk1]; rw [pow_succ]
    rw [h3pow] at hst
    linarith
  have hk1 : C.k i = (C.k i - 1) + 1 := by have := C.hk i; omega
  conv_lhs => rw [hk1, syracuseIter_succ']
  unfold syracuseStep
  rw [h3last]
  exact stripTwos_two_pow_mul_odd (C.x_mod_two (C.nextIdx i))

/-- Bridge: any `C : MCycle m` closes a genuine Syracuse `C.K`-cycle at `C.x ⟨0, C.hm⟩`. -/
theorem MCycle.syracuseIter_K {m : ℕ} (C : MCycle m) :
    syracuseIter C.K (C.x ⟨0, C.hm⟩) = C.x ⟨0, C.hm⟩ := by
  have hchain : ∀ r (hr : r ≤ m),
      syracuseIter (∑ j ∈ Finset.range r, if h : j < m then C.k ⟨j, h⟩ else 0) (C.x ⟨0, C.hm⟩) =
        C.x ⟨r % m, Nat.mod_lt _ C.hm⟩ := by
    intro r hr
    induction r with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, syracuseIter_zero, Nat.zero_mod]
    | succ r ih =>
      have hr_lt : r < m := by omega
      rw [Finset.sum_range_succ, dite_eq_left hr_lt, add_comm, syracuseIter_add, ih (by omega)]
      have hrmod : (⟨r % m, Nat.mod_lt _ C.hm⟩ : Fin m) = ⟨r, hr_lt⟩ := by
        apply Fin.ext; exact Nat.mod_eq_of_lt hr_lt
      rw [hrmod]
      exact C.syracuseIter_block ⟨r, hr_lt⟩
  have hfull := hchain m le_rfl
  have hsum : (∑ j ∈ Finset.range m, if h : j < m then C.k ⟨j, h⟩ else 0) = C.K := by
    unfold MCycle.K
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < m then C.k ⟨j, h⟩ else 0)]
    apply Finset.sum_congr rfl
    intro i _
    simp [i.isLt]
  have hmmod : (⟨m % m, Nat.mod_lt _ C.hm⟩ : Fin m) = ⟨0, C.hm⟩ := by
    apply Fin.ext; exact Nat.mod_self m
  rw [hsum, hmmod] at hfull
  exact hfull

/-- Immediate unconditional lower bound `253 ≤ C.K` for every nontrivial `m`-cycle
(`1 < C.x ⟨0, C.hm⟩`), directly from `nontrivial_cycle_length_ge_253` (`Collatz.FareyCycles`). -/
theorem mCycle_K_ge_253 {m : ℕ} (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : 253 ≤ C.K :=
  (nontrivial_cycle_length_ge_253 hnt (C.x_odd ⟨0, C.hm⟩) C.K_pos C.syracuseIter_K).2.1

/-- Immediate unconditional lower bound `1636 ≤ C.K` for every nontrivial `m`-cycle
(`1 < C.x ⟨0, C.hm⟩`), directly from `nontrivial_cycle_length_ge_1636` (`Collatz.FastBoundedCheck`). -/
theorem mCycle_K_ge_1636 {m : ℕ} (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : 1636 ≤ C.K :=
  (nontrivial_cycle_length_ge_1636 hnt (C.x_odd ⟨0, C.hm⟩) C.K_pos C.syracuseIter_K).2.1

end MCycleDef

/-!
## 2. Core Pure-ℕ Simons–de Weger Product and Chaining Inequalities
-/

section CoreInequalities

private theorem prod_lt_prod_of_pos {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (hne : s.Nonempty) (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hga : f a < g a := hfg a (Finset.mem_insert_self a s)
    by_cases hs : s.Nonempty
    · have hsub := ih hs (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      have hps : 0 < ∏ i ∈ s, g i :=
        Finset.prod_pos fun i hi => lt_trans (hf i (Finset.mem_insert_of_mem hi))
          (hfg i (Finset.mem_insert_of_mem hi))
      calc
        f a * ∏ i ∈ s, f i < f a * ∏ i ∈ s, g i := Nat.mul_lt_mul_of_pos_left hsub hfa
        _ < g a * ∏ i ∈ s, g i := Nat.mul_lt_mul_of_pos_right hga hps
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simpa using hga

private theorem prod_nextIdx_eq {m : ℕ} (C : MCycle m) :
    (∏ i : Fin m, C.x (C.nextIdx i)) = ∏ i : Fin m, C.x i := by
  exact Fintype.prod_bijective C.nextIdx (by
    refine (Finite.injective_iff_bijective).mp ?_
    intro a b hab
    have hval : (a.val + 1) % m = (b.val + 1) % m := congrArg Fin.val hab
    exact Fin.ext (eq_of_add_mod_eq a.isLt b.isLt hval)) _ _ (fun _ => rfl)

/-- **Strict Power Inequality (`3 ^ C.K < 2 ^ C.S`)** for every `m`-cycle (`m ≥ 1`). -/
theorem mCycle_pow_lt {m : ℕ} (C : MCycle m) : 3 ^ C.K < 2 ^ C.S := by
  have hstep_lt : ∀ i : Fin m,
      3 ^ C.k i * C.x i < 2 ^ (C.k i + C.ℓ i) * C.x (C.nextIdx i) := by
    intro i
    have h1 := C.hx_eq i
    have h2 := C.hstep i
    change 2 ^ C.ℓ i * C.x (C.nextIdx i) = C.h i * 3 ^ C.k i - 1 at h2
    have hlt23 : 2 ^ C.k i < 3 ^ C.k i := Nat.pow_lt_pow_left (by omega) (by have := C.hk i; omega)
    have hpos3 : 1 ≤ C.h i * 3 ^ C.k i := Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by omega))
    zify [hpos3] at h1 h2 hlt23 ⊢
    rw [pow_add]
    have h2k_eq : (2 : ℤ) ^ C.k i * ((2 : ℤ) ^ C.ℓ i * (C.x (C.nextIdx i) : ℤ)) =
        (3 : ℤ) ^ C.k i * (C.x i : ℤ) + ((3 : ℤ) ^ C.k i - (2 : ℤ) ^ C.k i) := by
      have hmul1 : (2 : ℤ) ^ C.k i * ((2 : ℤ) ^ C.ℓ i * (C.x (C.nextIdx i) : ℤ)) =
          (2 : ℤ) ^ C.k i * ((C.h i : ℤ) * (3 : ℤ) ^ C.k i - 1) := by rw [h2]
      rw [hmul1]
      have hmul2 : ((C.x i : ℤ) + 1) * (3 : ℤ) ^ C.k i =
          (C.h i : ℤ) * (2 : ℤ) ^ C.k i * (3 : ℤ) ^ C.k i := by rw [h1]
      linarith
    linarith
  have hprod_lt :
      (∏ i : Fin m, (3 ^ C.k i * C.x i)) <
        ∏ i : Fin m, (2 ^ (C.k i + C.ℓ i) * C.x (C.nextIdx i)) :=
    prod_lt_prod_of_pos ⟨⟨0, C.hm⟩, Finset.mem_univ _⟩
      (fun i _ => Nat.mul_pos (Nat.pow_pos (by omega)) (C.x_pos i))
      (fun i _ => hstep_lt i)
  have hlhs : (∏ i : Fin m, (3 ^ C.k i * C.x i)) = 3 ^ C.K * ∏ i : Fin m, C.x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
  have hrhs : (∏ i : Fin m, (2 ^ (C.k i + C.ℓ i) * C.x (C.nextIdx i))) =
      2 ^ C.S * ∏ i : Fin m, C.x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
      prod_nextIdx_eq C]
    rfl
  rw [hlhs, hrhs] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

/-- **3-Line Pure-ℕ Simons–de Weger Product Bound**:
for any lower bound `xmin ≤ C.x i` (`0 < xmin`),
`2 ^ C.S * xmin ^ m < 3 ^ C.K * (xmin + 1) ^ m`. -/
theorem mCycle_product_bound {m : ℕ} (C : MCycle m) {xmin : ℕ}
    (hmin_pos : 0 < xmin) (hmin : ∀ i, xmin ≤ C.x i) :
    2 ^ C.S * xmin ^ m < 3 ^ C.K * (xmin + 1) ^ m := by
  have hstep_lt : ∀ i : Fin m,
      2 ^ (C.k i + C.ℓ i) * C.x (C.nextIdx i) < 3 ^ C.k i * (C.x i + 1) := by
    intro i
    have h1 := C.hx_eq i
    have h2 := C.hstep i
    change 2 ^ C.ℓ i * C.x (C.nextIdx i) = C.h i * 3 ^ C.k i - 1 at h2
    have hpos3 : 1 ≤ C.h i * 3 ^ C.k i := Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by omega))
    have h2pos : 0 < 2 ^ C.k i := Nat.two_pow_pos _
    calc
      2 ^ (C.k i + C.ℓ i) * C.x (C.nextIdx i)
          = 2 ^ C.k i * (2 ^ C.ℓ i * C.x (C.nextIdx i)) := by rw [pow_add, mul_assoc]
      _ = 2 ^ C.k i * (C.h i * 3 ^ C.k i - 1) := by rw [h2]
      _ < 2 ^ C.k i * (C.h i * 3 ^ C.k i) := Nat.mul_lt_mul_of_pos_left (by omega) h2pos
      _ = 3 ^ C.k i * (C.h i * 2 ^ C.k i) := by ring
      _ = 3 ^ C.k i * (C.x i + 1) := by rw [← h1]
  have hprod_lt :
      (∏ i : Fin m, (2 ^ (C.k i + C.ℓ i) * C.x (C.nextIdx i))) <
        ∏ i : Fin m, (3 ^ C.k i * (C.x i + 1)) :=
    prod_lt_prod_of_pos ⟨⟨0, C.hm⟩, Finset.mem_univ _⟩
      (fun i _ => Nat.mul_pos (Nat.two_pow_pos _) (C.x_pos _))
      (fun i _ => hstep_lt i)
  have hprod_eq :
      2 ^ C.S * (∏ i : Fin m, C.x i) < 3 ^ C.K * (∏ i : Fin m, (C.x i + 1)) := by
    have hl : (∏ i : Fin m, (2 ^ (C.k i + C.ℓ i) * C.x (C.nextIdx i))) =
        2 ^ C.S * ∏ i : Fin m, C.x i := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
        prod_nextIdx_eq C]
      rfl
    have hr : (∏ i : Fin m, (3 ^ C.k i * (C.x i + 1))) =
        3 ^ C.K * ∏ i : Fin m, (C.x i + 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
    rwa [hl, hr] at hprod_lt
  have hmono :
      xmin ^ m * (∏ i : Fin m, (C.x i + 1)) ≤ (xmin + 1) ^ m * (∏ i : Fin m, C.x i) := by
    have hle : (∏ i : Fin m, (xmin * (C.x i + 1))) ≤ ∏ i : Fin m, ((xmin + 1) * C.x i) := by
      apply Finset.prod_le_prod
      intro i _
      have hi := hmin i
      nlinarith
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      using hle
  have hcomb :
      (2 ^ C.S * xmin ^ m) * (∏ i : Fin m, C.x i) <
        (3 ^ C.K * (xmin + 1) ^ m) * (∏ i : Fin m, C.x i) := by
    calc
      (2 ^ C.S * xmin ^ m) * (∏ i : Fin m, C.x i)
          = xmin ^ m * (2 ^ C.S * ∏ i : Fin m, C.x i) := by ring
      _ < xmin ^ m * (3 ^ C.K * ∏ i : Fin m, (C.x i + 1)) :=
          Nat.mul_lt_mul_of_pos_left hprod_eq (Nat.pow_pos hmin_pos)
      _ = 3 ^ C.K * (xmin ^ m * ∏ i : Fin m, (C.x i + 1)) := by ring
      _ ≤ 3 ^ C.K * ((xmin + 1) ^ m * ∏ i : Fin m, C.x i) :=
          Nat.mul_le_mul_left _ hmono
      _ = (3 ^ C.K * (xmin + 1) ^ m) * (∏ i : Fin m, C.x i) := by ring
  exact Nat.lt_of_mul_lt_mul_right hcomb

/-- **Pure-ℕ Chaining Inequality**:
`2 ^ (C.k i) * (C.x (i + 1) + 1) < 3 ^ (C.k i) * (C.x i + 1)`. -/
theorem mCycle_chain_step {m : ℕ} (C : MCycle m) (i : Fin m) :
    2 ^ (C.k i) * (C.x (C.nextIdx i) + 1) < 3 ^ (C.k i) * (C.x i + 1) := by
  have h1 := C.hx_eq i
  have h2 := C.hstep i
  change 2 ^ C.ℓ i * C.x (C.nextIdx i) = C.h i * 3 ^ C.k i - 1 at h2
  have h2l : 2 ≤ 2 ^ C.ℓ i := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ C.ℓ i := Nat.pow_le_pow_right (by omega) (C.hℓ i)
  have hx_next : C.x (C.nextIdx i) + 1 ≤ 2 ^ C.ℓ i * C.x (C.nextIdx i) := by
    have hpos := C.x_pos (C.nextIdx i)
    have : 2 * C.x (C.nextIdx i) ≤ 2 ^ C.ℓ i * C.x (C.nextIdx i) :=
      Nat.mul_le_mul_right _ h2l
    omega
  have hpos3 : 1 ≤ C.h i * 3 ^ C.k i := Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by omega))
  calc
    2 ^ C.k i * (C.x (C.nextIdx i) + 1)
        ≤ 2 ^ C.k i * (2 ^ C.ℓ i * C.x (C.nextIdx i)) := Nat.mul_le_mul_left _ hx_next
    _ = 2 ^ C.k i * (C.h i * 3 ^ C.k i - 1) := by rw [h2]
    _ < 2 ^ C.k i * (C.h i * 3 ^ C.k i) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    _ = 3 ^ C.k i * (C.h i * 2 ^ C.k i) := by ring
    _ = 3 ^ C.k i * (C.x i + 1) := by rw [← h1]

end CoreInequalities

/-!
## 3. Universal Pure-ℕ Exponential Height Bound for ALL `m ≥ 1`
-/

section UniversalHeightBound

/-- Rationalized Simons–de Weger exponent recurrence (via `3 ^ 5 < 2 ^ 8`):
`b 1 = 1`, `b (r + 1) = 8 * b r + 5 ^ r` (values: `1, 13, 129, 1157, 9881, 82173, ...`). -/
def mCycleHeightExp : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | r + 1 => 8 * mCycleHeightExp r + 5 ^ r

@[simp] theorem mCycleHeightExp_one : mCycleHeightExp 1 = 1 := rfl
@[simp] theorem mCycleHeightExp_two : mCycleHeightExp 2 = 13 := rfl
@[simp] theorem mCycleHeightExp_three : mCycleHeightExp 3 = 129 := rfl
@[simp] theorem mCycleHeightExp_four : mCycleHeightExp 4 = 1157 := rfl
@[simp] theorem mCycleHeightExp_five : mCycleHeightExp 5 = 9881 := rfl
@[simp] theorem mCycleHeightExp_six : mCycleHeightExp 6 = 82173 := rfl

private theorem mCycleHeightExp_succ {r : ℕ} (hr : 1 ≤ r) :
    mCycleHeightExp (r + 1) = 8 * mCycleHeightExp r + 5 ^ r := by
  cases r with
  | zero => omega
  | succ r => rfl

/-- Minimum local minimum of an `m`-cycle exists at some index `i₀ : Fin m`. -/
theorem MCycle.exists_min {m : ℕ} (C : MCycle m) :
    ∃ i₀ : Fin m, ∀ i : Fin m, C.x i₀ ≤ C.x i := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, C.hm⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ C.x hne with ⟨i₀, _, hmin⟩
  exact ⟨i₀, fun i => hmin i (Finset.mem_univ i)⟩

/-- **Universal Pure-ℕ Exponential Height Bound (Unconditional, All `m ≥ 1`)**:
for any `C : MCycle m` with minimum element `C.x i₀`,
`2 ^ (5 ^ (m - 1) * C.K) ≤ (C.x i₀ + 1) ^ (mCycleHeightExp m)`. -/
theorem mCycle_height_bound {m : ℕ} (C : MCycle m) (i₀ : Fin m) :
    2 ^ (5 ^ (m - 1) * C.K) ≤ (C.x i₀ + 1) ^ (mCycleHeightExp m) := by
  -- Rotate so `i₀` is at index `0`.
  set D := C.rotate i₀
  have hDK : D.K = C.K := C.rotate_K i₀
  have hDx0 : D.x ⟨0, C.hm⟩ = C.x i₀ := C.rotate_x_zero i₀
  rw [← hDK, ← hDx0]
  -- Prefix sum `P r = ∑_{j < r} D.k j`.
  let P : ℕ → ℕ := fun r => ∑ j ∈ Finset.range r, if h : j < m then D.k ⟨j, h⟩ else 0
  have hP_succ : ∀ r (hr : r < m), P (r + 1) = P r + D.k ⟨r, hr⟩ := by
    intro r hr
    dsimp only [P]
    rw [Finset.sum_range_succ, dite_eq_left hr]
  have hP_m : P m = D.K := by
    unfold MCycle.K
    dsimp only [P]
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < m then D.k ⟨j, h⟩ else 0)]
    apply Finset.sum_congr rfl
    intro i _
    simp [i.isLt]
  -- Chained bound: `2 ^ P j * (D.x j + 1) ≤ 3 ^ P j * (D.x 0 + 1)` for `j < m`.
  have hchain : ∀ j (hj : j < m),
      2 ^ P j * (D.x ⟨j, hj⟩ + 1) ≤ 3 ^ P j * (D.x ⟨0, C.hm⟩ + 1) := by
    intro j hj
    induction j with
    | zero => simp [P]
    | succ j ih =>
      have hj_lt : j < m := by omega
      have hprev := ih hj_lt
      have hstep := le_of_lt (mCycle_chain_step D ⟨j, hj_lt⟩)
      have hnext : D.nextIdx ⟨j, hj_lt⟩ = ⟨j + 1, hj⟩ := by
        apply Fin.ext; exact Nat.mod_eq_of_lt hj
      rw [hnext] at hstep
      rw [hP_succ j hj_lt, pow_add, pow_add]
      have hmul :
          (2 ^ P j * 2 ^ D.k ⟨j, hj_lt⟩ * (D.x ⟨j + 1, hj⟩ + 1)) * (D.x ⟨j, hj_lt⟩ + 1) ≤
            (3 ^ P j * 3 ^ D.k ⟨j, hj_lt⟩ * (D.x ⟨0, C.hm⟩ + 1)) * (D.x ⟨j, hj_lt⟩ + 1) := by
        calc
          (2 ^ P j * 2 ^ D.k ⟨j, hj_lt⟩ * (D.x ⟨j + 1, hj⟩ + 1)) * (D.x ⟨j, hj_lt⟩ + 1)
              = (2 ^ P j * (D.x ⟨j, hj_lt⟩ + 1)) * (2 ^ D.k ⟨j, hj_lt⟩ * (D.x ⟨j + 1, hj⟩ + 1)) := by
                ring
          _ ≤ (3 ^ P j * (D.x ⟨0, C.hm⟩ + 1)) * (3 ^ D.k ⟨j, hj_lt⟩ * (D.x ⟨j, hj_lt⟩ + 1)) :=
              Nat.mul_le_mul hprev hstep
          _ = (3 ^ P j * 3 ^ D.k ⟨j, hj_lt⟩ * (D.x ⟨0, C.hm⟩ + 1)) * (D.x ⟨j, hj_lt⟩ + 1) := by
              ring
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
  -- Inductive height bound: `2 ^ (5 ^ (r - 1) * P r) ≤ (D.x 0 + 1) ^ (mCycleHeightExp r)` for `1 ≤ r ≤ m`.
  have hind : ∀ r, 1 ≤ r → r ≤ m →
      2 ^ (5 ^ (r - 1) * P r) ≤ (D.x ⟨0, C.hm⟩ + 1) ^ (mCycleHeightExp r) := by
    intro r hr1 hrm
    induction r, hr1 using Nat.le_induction with
    | base =>
      simp only [Nat.sub_self, pow_zero, one_mul, mCycleHeightExp_one, pow_one]
      have hP1 : P 1 = D.k ⟨0, C.hm⟩ := by simp [P, C.hm]
      rw [hP1, D.hx_eq ⟨0, C.hm⟩]
      exact Nat.le_mul_of_pos_left _ (D.hh_pos ⟨0, C.hm⟩)
    | succ r hr1 ih =>
      have hrm' : r < m := by omega
      have hih := ih (le_of_lt hrm')
      have hbase_r : 2 ^ D.k ⟨r, hrm'⟩ ≤ D.x ⟨r, hrm'⟩ + 1 := by
        rw [D.hx_eq ⟨r, hrm'⟩]
        exact Nat.le_mul_of_pos_left _ (D.hh_pos ⟨r, hrm'⟩)
      have h2_Pr1 : 2 ^ P (r + 1) ≤ 3 ^ P r * (D.x ⟨0, C.hm⟩ + 1) := by
        rw [hP_succ r hrm', pow_add]
        calc
          2 ^ P r * 2 ^ D.k ⟨r, hrm'⟩ ≤ 2 ^ P r * (D.x ⟨r, hrm'⟩ + 1) :=
            Nat.mul_le_mul_left _ hbase_r
          _ ≤ 3 ^ P r * (D.x ⟨0, C.hm⟩ + 1) := hchain r hrm'
      have h35 : (3 ^ 5 : ℕ) ≤ 2 ^ 8 := by norm_num
      have h5split : 5 ^ r = 5 * 5 ^ (r - 1) := by
        have hr_eq : r = (r - 1) + 1 := by omega
        nth_rw 1 [hr_eq]; rw [pow_succ']
      have hraise := Nat.pow_le_pow_left h2_Pr1 (5 ^ r)
      rw [Nat.add_sub_cancel, mCycleHeightExp_succ hr1]
      calc
        2 ^ (5 ^ r * P (r + 1)) = (2 ^ P (r + 1)) ^ (5 ^ r) := by rw [← pow_mul, mul_comm]
        _ ≤ (3 ^ P r * (D.x ⟨0, C.hm⟩ + 1)) ^ (5 ^ r) := hraise
        _ = (3 ^ 5) ^ (5 ^ (r - 1) * P r) * (D.x ⟨0, C.hm⟩ + 1) ^ (5 ^ r) := by
            rw [mul_pow, ← pow_mul, h5split, ← pow_mul 3 5]
            congr 2; ring
        _ ≤ (2 ^ 8) ^ (5 ^ (r - 1) * P r) * (D.x ⟨0, C.hm⟩ + 1) ^ (5 ^ r) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h35 _)
        _ = (2 ^ (5 ^ (r - 1) * P r)) ^ 8 * (D.x ⟨0, C.hm⟩ + 1) ^ (5 ^ r) := by
            rw [← pow_mul, ← pow_mul, mul_comm 8]
        _ ≤ ((D.x ⟨0, C.hm⟩ + 1) ^ (mCycleHeightExp r)) ^ 8 * (D.x ⟨0, C.hm⟩ + 1) ^ (5 ^ r) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hih 8)
        _ = (D.x ⟨0, C.hm⟩ + 1) ^ (8 * mCycleHeightExp r + 5 ^ r) := by
            rw [← pow_mul, mul_comm (mCycleHeightExp r) 8, ← pow_add]
  have hfinal := hind m C.hm le_rfl
  rwa [hP_m] at hfinal

/-- Concrete `m = 2` height bound: `2 ^ (5 * C.K) ≤ (C.x i₀ + 1) ^ 13`. -/
theorem twoCycle_height_bound (C : MCycle 2) (i₀ : Fin 2) :
    2 ^ (5 * C.K) ≤ (C.x i₀ + 1) ^ 13 := by
  simpa using mCycle_height_bound C i₀

/-- Concrete `m = 3` height bound: `2 ^ (25 * C.K) ≤ (C.x i₀ + 1) ^ 129`. -/
theorem threeCycle_height_bound (C : MCycle 3) (i₀ : Fin 3) :
    2 ^ (25 * C.K) ≤ (C.x i₀ + 1) ^ 129 := by
  simpa using mCycle_height_bound C i₀

/-- Concrete `m = 4` height bound: `2 ^ (125 * C.K) ≤ (C.x i₀ + 1) ^ 1157`. -/
theorem fourCycle_height_bound (C : MCycle 4) (i₀ : Fin 4) :
    2 ^ (125 * C.K) ≤ (C.x i₀ + 1) ^ 1157 := by
  simpa using mCycle_height_bound C i₀

/-- Concrete `m = 5` height bound: `2 ^ (625 * C.K) ≤ (C.x i₀ + 1) ^ 9881`. -/
theorem fiveCycle_height_bound (C : MCycle 5) (i₀ : Fin 5) :
    2 ^ (625 * C.K) ≤ (C.x i₀ + 1) ^ 9881 := by
  simpa using mCycle_height_bound C i₀

/-- Concrete `m = 6` height bound: `2 ^ (3125 * C.K) ≤ (C.x i₀ + 1) ^ 82173`. -/
theorem sixCycle_height_bound (C : MCycle 6) (i₀ : Fin 6) :
    2 ^ (3125 * C.K) ≤ (C.x i₀ + 1) ^ 82173 := by
  simpa using mCycle_height_bound C i₀

end UniversalHeightBound

/-!
## 4. Universal Pure-ℕ Bernoulli–Farey Bootstrap for `m`-Cycles
-/

section MCycleBootstrap

/-- **Universal Bernoulli–Farey Bootstrap Step for `m`-Cycles**:
If `K₀ ≤ C.K`, `E * mCycleHeightExp m ≤ 5 ^ (m - 1) * K₀` (yielding `2 ^ E ≤ xmin + 1`), and
`m * q₁ * 2 ^ p₁ ≤ 2 ^ E * (2 ^ p₁ - 3 ^ q₁)` for a unimodular Farey pair `(p₀, q₀), (p₁, q₁)`,
then `C.K = a * q₁ + b * q₀` for `a, b ≥ 1`, hence `q₁ + q₀ ≤ C.K`. -/
theorem mCycle_farey_step {m p₀ q₀ p₁ q₁ K₀ E : ℕ} (C : MCycle m)
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hlow : 2 ^ p₀ < 3 ^ q₀) (hhigh : 3 ^ q₁ < 2 ^ p₁) (hdet : p₁ * q₀ = p₀ * q₁ + 1)
    (hK0 : K₀ ≤ C.K) (hE : E * mCycleHeightExp m ≤ 5 ^ (m - 1) * K₀)
    (hsmall : m * q₁ * 2 ^ p₁ ≤ 2 ^ E * (2 ^ p₁ - 3 ^ q₁)) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ C.K = a * q₁ + b * q₀ ∧ C.S = a * p₁ + b * p₀ := by
  rcases C.exists_min with ⟨i₀, hmin⟩
  set xmin := C.x i₀
  have hxmin_pos : 0 < xmin := C.x_pos i₀
  have hpow : 3 ^ C.K < 2 ^ C.S := mCycle_pow_lt C
  have hprod : 2 ^ C.S * xmin ^ m < 3 ^ C.K * (xmin + 1) ^ m :=
    mCycle_product_bound C hxmin_pos hmin
  -- Extract `2 ^ E ≤ xmin + 1` from `mCycle_height_bound`.
  have h2E_le : 2 ^ E ≤ xmin + 1 := by
    have hht := mCycle_height_bound C i₀
    have hbm_pos : 0 < mCycleHeightExp m := by
      have hm := C.hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ r hr ih => rw [mCycleHeightExp_succ hr]; positivity
    have hpow_le : (2 ^ E) ^ (mCycleHeightExp m) ≤ (xmin + 1) ^ (mCycleHeightExp m) := by
      calc
        (2 ^ E) ^ (mCycleHeightExp m) = 2 ^ (E * mCycleHeightExp m) := (pow_mul _ _ _).symm
        _ ≤ 2 ^ (5 ^ (m - 1) * K₀) := Nat.pow_le_pow_right (by omega) hE
        _ ≤ 2 ^ (5 ^ (m - 1) * C.K) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hK0)
        _ ≤ (xmin + 1) ^ (mCycleHeightExp m) := hht
    by_contra hlt
    push Not at hlt
    have := Nat.pow_lt_pow_left hlt (by omega : mCycleHeightExp m ≠ 0)
    omega
  -- Step 1: `C.K * p₀ < C.S * q₀`.
  have h1 : C.K * p₀ < C.S * q₀ := by
    have hlt1 : (2 ^ p₀) ^ C.K < (3 ^ q₀) ^ C.K :=
      Nat.pow_lt_pow_left hlow (by have := C.K_pos; omega)
    have hlt2 : (3 ^ C.K) ^ q₀ < (2 ^ C.S) ^ q₀ :=
      Nat.pow_lt_pow_left hpow (by omega)
    have hpow_lt : 2 ^ (C.K * p₀) < 2 ^ (C.S * q₀) := by
      calc
        2 ^ (C.K * p₀) = (2 ^ p₀) ^ C.K := by rw [← pow_mul, mul_comm]
        _ < (3 ^ q₀) ^ C.K := hlt1
        _ = (3 ^ C.K) ^ q₀ := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ C.S) ^ q₀ := hlt2
        _ = 2 ^ (C.S * q₀) := by rw [← pow_mul]
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
  -- Step 2: `C.S * q₁ < C.K * p₁` via `nat_bernoulli_sub` on `xmin + 1` with exponent `m * q₁`.
  have h2 : C.S * q₁ < C.K * p₁ := by
    by_contra hle
    push Not at hle
    have h2pow : (2 ^ p₁) ^ C.K ≤ (2 ^ C.S) ^ q₁ := by
      rw [← pow_mul, ← pow_mul, mul_comm p₁ C.K]
      exact Nat.pow_le_pow_right (by omega) hle
    have hprod_q1 : (2 ^ C.S * xmin ^ m) ^ q₁ < (3 ^ C.K * (xmin + 1) ^ m) ^ q₁ :=
      Nat.pow_lt_pow_left hprod (by omega)
    have hK_lt : (2 ^ p₁) ^ C.K * xmin ^ (m * q₁) < (3 ^ q₁) ^ C.K * (xmin + 1) ^ (m * q₁) := by
      calc
        (2 ^ p₁) ^ C.K * xmin ^ (m * q₁)
            ≤ (2 ^ C.S) ^ q₁ * xmin ^ (m * q₁) := Nat.mul_le_mul_right _ h2pow
        _ = (2 ^ C.S * xmin ^ m) ^ q₁ := by rw [mul_pow, ← pow_mul xmin m q₁]
        _ < (3 ^ C.K * (xmin + 1) ^ m) ^ q₁ := hprod_q1
        _ = (3 ^ q₁) ^ C.K * (xmin + 1) ^ (m * q₁) := by
            rw [mul_pow, ← pow_mul 3 C.K q₁, mul_comm C.K q₁, pow_mul 3 q₁ C.K,
              ← pow_mul (xmin + 1) m q₁]
    -- Since `C.K ≥ 1` and `3^q₁ < 2^p₁`, deduce `2 ^ p₁ * xmin ^ (m * q₁) < 3 ^ q₁ * (xmin + 1) ^ (m * q₁)`.
    have h1_lt : 2 ^ p₁ * xmin ^ (m * q₁) < 3 ^ q₁ * (xmin + 1) ^ (m * q₁) := by
      have hK1 : C.K = (C.K - 1) + 1 := by have := C.K_pos; omega
      have hpow_le : (3 ^ q₁) ^ (C.K - 1) ≤ (2 ^ p₁) ^ (C.K - 1) :=
        Nat.pow_le_pow_left (le_of_lt hhigh) _
      have h2K : (2 ^ p₁) ^ C.K = (2 ^ p₁) ^ (C.K - 1) * 2 ^ p₁ := by
        nth_rw 1 [hK1]; exact pow_succ _ _
      have h3K : (3 ^ q₁) ^ C.K = (3 ^ q₁) ^ (C.K - 1) * 3 ^ q₁ := by
        nth_rw 1 [hK1]; exact pow_succ _ _
      rw [h2K, h3K] at hK_lt
      have hlt' : (2 ^ p₁) ^ (C.K - 1) * (2 ^ p₁ * xmin ^ (m * q₁)) <
          (2 ^ p₁) ^ (C.K - 1) * (3 ^ q₁ * (xmin + 1) ^ (m * q₁)) := by
        calc
          (2 ^ p₁) ^ (C.K - 1) * (2 ^ p₁ * xmin ^ (m * q₁))
              = (2 ^ p₁) ^ (C.K - 1) * 2 ^ p₁ * xmin ^ (m * q₁) := by ring
          _ < (3 ^ q₁) ^ (C.K - 1) * 3 ^ q₁ * (xmin + 1) ^ (m * q₁) := hK_lt
          _ = (3 ^ q₁) ^ (C.K - 1) * (3 ^ q₁ * (xmin + 1) ^ (m * q₁)) := by ring
          _ ≤ (2 ^ p₁) ^ (C.K - 1) * (3 ^ q₁ * (xmin + 1) ^ (m * q₁)) :=
              Nat.mul_le_mul_right _ hpow_le
      exact Nat.lt_of_mul_lt_mul_left hlt'
    -- Meanwhile `hsmall` + `2 ^ E ≤ xmin + 1` + `nat_bernoulli_sub` yields the opposite inequality!
    have hmq1_pos : 1 ≤ m * q₁ := Nat.mul_pos C.hm hq₁
    have hsmall_x : m * q₁ * 2 ^ p₁ ≤ (xmin + 1) * (2 ^ p₁ - 3 ^ q₁) :=
      le_trans hsmall (Nat.mul_le_mul_right _ h2E_le)
    have hmq1_le : m * q₁ ≤ xmin + 1 := by
      have h1' : m * q₁ * 2 ^ p₁ ≤ (xmin + 1) * 2 ^ p₁ :=
        le_trans hsmall_x (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      exact Nat.le_of_mul_le_mul_right h1' (Nat.two_pow_pos p₁)
    have hbern := nat_bernoulli_sub (m := xmin + 1) (k := m * q₁) (by omega) hmq1_pos
    simp only [Nat.add_sub_cancel] at hbern
    have hbern_sub : (xmin + 1 - m * q₁) * (xmin + 1) ^ (m * q₁) ≤
        (xmin + 1) * xmin ^ (m * q₁) := by
      have hsplit : (xmin + 1 - m * q₁) * (xmin + 1) ^ (m * q₁) +
          m * q₁ * (xmin + 1) ^ (m * q₁) = (xmin + 1) ^ (m * q₁ + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hmq1_le, pow_succ']
      omega
    have hx_3q : (xmin + 1) * 3 ^ q₁ ≤ 2 ^ p₁ * (xmin + 1 - m * q₁) := by
      zify [le_of_lt hhigh, hmq1_le] at hsmall_x ⊢
      linarith
    have hge : 3 ^ q₁ * (xmin + 1) ^ (m * q₁) ≤ 2 ^ p₁ * xmin ^ (m * q₁) := by
      have hmul : (xmin + 1) * (3 ^ q₁ * (xmin + 1) ^ (m * q₁)) ≤
          (xmin + 1) * (2 ^ p₁ * xmin ^ (m * q₁)) := by
        calc
          (xmin + 1) * (3 ^ q₁ * (xmin + 1) ^ (m * q₁))
              = ((xmin + 1) * 3 ^ q₁) * (xmin + 1) ^ (m * q₁) := by ring
          _ ≤ (2 ^ p₁ * (xmin + 1 - m * q₁)) * (xmin + 1) ^ (m * q₁) :=
              Nat.mul_le_mul_right _ hx_3q
          _ = 2 ^ p₁ * ((xmin + 1 - m * q₁) * (xmin + 1) ^ (m * q₁)) := by ring
          _ ≤ 2 ^ p₁ * ((xmin + 1) * xmin ^ (m * q₁)) := Nat.mul_le_mul_left _ hbern_sub
          _ = (xmin + 1) * (2 ^ p₁ * xmin ^ (m * q₁)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    omega
  refine ⟨C.S * q₀ - C.K * p₀, C.K * p₁ - C.S * q₁, by omega, by omega, ?_, ?_⟩
  · zify [le_of_lt h1, le_of_lt h2] at hdet ⊢
    nlinarith
  · zify [le_of_lt h1, le_of_lt h2] at hdet ⊢
    nlinarith

-- Concrete verified Farey bracket inequalities (tiny `norm_num` checks).
set_option exponentiation.threshold 4096 in
private theorem mcyc_low_665 : 2 ^ 1054 < 3 ^ 665 := by norm_num

set_option exponentiation.threshold 4096 in
private theorem mcyc_high_306 : 3 ^ 306 < 2 ^ 485 := by norm_num

set_option exponentiation.threshold 4096 in
private theorem mcyc_high_971 : 3 ^ 971 < 2 ^ 1539 := by norm_num

set_option exponentiation.threshold 4096 in
private theorem mcyc_high_1636 : 3 ^ 1636 < 2 ^ 2593 := by norm_num

set_option exponentiation.threshold 4096 in
private theorem mcyc_high_2301 : 3 ^ 2301 < 2 ^ 3647 := by norm_num

set_option exponentiation.threshold 8192 in
private theorem mcyc_high_2966 : 3 ^ 2966 < 2 ^ 4701 := by norm_num

set_option exponentiation.threshold 8192 in
private theorem mcyc_high_3631 : 3 ^ 3631 < 2 ^ 5755 := by norm_num

set_option exponentiation.threshold 8192 in
private theorem mcyc_high_4296 : 3 ^ 4296 < 2 ^ 6809 := by norm_num

set_option exponentiation.threshold 4096 in
private theorem mcyc_small_2_306 : 2 * 306 * 2 ^ 485 ≤ 2 ^ 97 * (2 ^ 485 - 3 ^ 306) := by norm_num

set_option exponentiation.threshold 4096 in
private theorem mcyc_small_3_306 : 3 * 306 * 2 ^ 485 ≤ 2 ^ 49 * (2 ^ 485 - 3 ^ 306) := by norm_num

set_option exponentiation.threshold 4096 in
private theorem mcyc_small_4_306 : 4 * 306 * 2 ^ 485 ≤ 2 ^ 27 * (2 ^ 485 - 3 ^ 306) := by norm_num

set_option exponentiation.threshold 4096 in
private theorem mcyc_small_4_971 : 4 * 971 * 2 ^ 1539 ≤ 2 ^ 104 * (2 ^ 1539 - 3 ^ 971) := by
  norm_num

set_option exponentiation.threshold 4096 in
private theorem mcyc_small_5_1636 : 5 * 1636 * 2 ^ 2593 ≤ 2 ^ 103 * (2 ^ 2593 - 3 ^ 1636) := by
  norm_num

set_option exponentiation.threshold 4096 in
private theorem mcyc_small_5_2301 : 5 * 2301 * 2 ^ 3647 ≤ 2 ^ 145 * (2 ^ 3647 - 3 ^ 2301) := by
  norm_num

set_option exponentiation.threshold 4096 in
private theorem mcyc_small_6_1636 : 6 * 1636 * 2 ^ 2593 ≤ 2 ^ 62 * (2 ^ 2593 - 3 ^ 1636) := by
  norm_num

set_option exponentiation.threshold 4096 in
private theorem mcyc_small_6_2301 : 6 * 2301 * 2 ^ 3647 ≤ 2 ^ 87 * (2 ^ 3647 - 3 ^ 2301) := by
  norm_num

set_option exponentiation.threshold 8192 in
private theorem mcyc_small_6_2966 : 6 * 2966 * 2 ^ 4701 ≤ 2 ^ 112 * (2 ^ 4701 - 3 ^ 2966) := by
  norm_num

set_option exponentiation.threshold 8192 in
private theorem mcyc_small_6_3631 : 6 * 3631 * 2 ^ 5755 ≤ 2 ^ 138 * (2 ^ 5755 - 3 ^ 3631) := by
  norm_num

set_option exponentiation.threshold 8192 in
private theorem mcyc_small_6_4296 : 6 * 4296 * 2 ^ 6809 ≤ 2 ^ 163 * (2 ^ 6809 - 3 ^ 4296) := by
  norm_num

/-- **Unconditional 2-Cycle Lower Bound** (from `253 ≤ C.K` alone, zero Rhin): `971 ≤ C.K`. -/
theorem twoCycle_K_ge_971 (C : MCycle 2) (hnt : 1 < C.x ⟨0, C.hm⟩) : 971 ≤ C.K := by
  have h253 := mCycle_K_ge_253 C hnt
  rcases mCycle_farey_step C (p₀ := 1054) (q₀ := 665) (p₁ := 485) (q₁ := 306) (K₀ := 253) (E := 97)
      (by omega) (by omega) mcyc_low_665 mcyc_high_306 (by norm_num) h253 (by decide)
      mcyc_small_2_306 with ⟨a, b, ha, hb, hK, _⟩
  nlinarith

/-- **Unconditional 3-Cycle Lower Bound** (from `253 ≤ C.K` alone, zero Rhin): `971 ≤ C.K`. -/
theorem threeCycle_K_ge_971 (C : MCycle 3) (hnt : 1 < C.x ⟨0, C.hm⟩) : 971 ≤ C.K := by
  have h253 := mCycle_K_ge_253 C hnt
  rcases mCycle_farey_step C (p₀ := 1054) (q₀ := 665) (p₁ := 485) (q₁ := 306) (K₀ := 253) (E := 49)
      (by omega) (by omega) mcyc_low_665 mcyc_high_306 (by norm_num) h253 (by decide)
      mcyc_small_3_306 with ⟨a, b, ha, hb, hK, _⟩
  nlinarith

/-- **Unconditional 4-Cycle Lower Bound** (2-step bootstrap from `253 ≤ C.K` alone, zero Rhin):
`1636 ≤ C.K` (already above the Rhin cutoff `1468`!). -/
theorem fourCycle_K_ge_1636 (C : MCycle 4) (hnt : 1 < C.x ⟨0, C.hm⟩) : 1636 ≤ C.K := by
  have h253 := mCycle_K_ge_253 C hnt
  have h971 : 971 ≤ C.K := by
    rcases mCycle_farey_step C (p₀ := 1054) (q₀ := 665) (p₁ := 485) (q₁ := 306) (K₀ := 253) (E := 27)
        (by omega) (by omega) mcyc_low_665 mcyc_high_306 (by norm_num) h253 (by decide)
        mcyc_small_4_306 with ⟨a, b, ha, hb, hK, _⟩
    nlinarith
  rcases mCycle_farey_step C (p₀ := 1054) (q₀ := 665) (p₁ := 1539) (q₁ := 971) (K₀ := 971) (E := 104)
      (by omega) (by omega) mcyc_low_665 mcyc_high_971 (by norm_num) h971 (by decide)
      mcyc_small_4_971 with ⟨a, b, ha, hb, hK, _⟩
  nlinarith

/-- **Unconditional 5-Cycle Lower Bound** (2-step bootstrap from `1636 ≤ C.K`, zero Rhin):
`2966 ≤ C.K` (already above the Rhin cutoff `2707`!). -/
theorem fiveCycle_K_ge_2966 (C : MCycle 5) (hnt : 1 < C.x ⟨0, C.hm⟩) : 2966 ≤ C.K := by
  have h1636 := mCycle_K_ge_1636 C hnt
  have h2301 : 2301 ≤ C.K := by
    rcases mCycle_farey_step C (p₀ := 1054) (q₀ := 665) (p₁ := 2593) (q₁ := 1636) (K₀ := 1636) (E := 103)
        (by omega) (by omega) mcyc_low_665 mcyc_high_1636 (by norm_num) h1636 (by decide)
        mcyc_small_5_1636 with ⟨a, b, ha, hb, hK, _⟩
    nlinarith
  rcases mCycle_farey_step C (p₀ := 1054) (q₀ := 665) (p₁ := 3647) (q₁ := 2301) (K₀ := 2301) (E := 145)
      (by omega) (by omega) mcyc_low_665 mcyc_high_2301 (by norm_num) h2301 (by decide)
      mcyc_small_5_2301 with ⟨a, b, ha, hb, hK, _⟩
  nlinarith

/-- **Unconditional 6-Cycle Lower Bound** (5-step bootstrap from `1636 ≤ C.K`, zero Rhin):
`4961 ≤ C.K` (already above the Rhin cutoff `4813`!). -/
theorem sixCycle_K_ge_4961 (C : MCycle 6) (hnt : 1 < C.x ⟨0, C.hm⟩) : 4961 ≤ C.K := by
  have h1636 := mCycle_K_ge_1636 C hnt
  have h2301 : 2301 ≤ C.K := by
    rcases mCycle_farey_step C (p₀ := 1054) (q₀ := 665) (p₁ := 2593) (q₁ := 1636) (K₀ := 1636) (E := 62)
        (by omega) (by omega) mcyc_low_665 mcyc_high_1636 (by norm_num) h1636 (by decide)
        mcyc_small_6_1636 with ⟨a, b, ha, hb, hK, _⟩
    nlinarith
  have h2966 : 2966 ≤ C.K := by
    rcases mCycle_farey_step C (p₀ := 1054) (q₀ := 665) (p₁ := 3647) (q₁ := 2301) (K₀ := 2301) (E := 87)
        (by omega) (by omega) mcyc_low_665 mcyc_high_2301 (by norm_num) h2301 (by decide)
        mcyc_small_6_2301 with ⟨a, b, ha, hb, hK, _⟩
    nlinarith
  have h3631 : 3631 ≤ C.K := by
    rcases mCycle_farey_step C (p₀ := 1054) (q₀ := 665) (p₁ := 4701) (q₁ := 2966) (K₀ := 2966) (E := 112)
        (by omega) (by omega) mcyc_low_665 mcyc_high_2966 (by norm_num) h2966 (by decide)
        mcyc_small_6_2966 with ⟨a, b, ha, hb, hK, _⟩
    nlinarith
  have h4296 : 4296 ≤ C.K := by
    rcases mCycle_farey_step C (p₀ := 1054) (q₀ := 665) (p₁ := 5755) (q₁ := 3631) (K₀ := 3631) (E := 138)
        (by omega) (by omega) mcyc_low_665 mcyc_high_3631 (by norm_num) h3631 (by decide)
        mcyc_small_6_3631 with ⟨a, b, ha, hb, hK, _⟩
    nlinarith
  rcases mCycle_farey_step C (p₀ := 1054) (q₀ := 665) (p₁ := 6809) (q₁ := 4296) (K₀ := 4296) (E := 163)
      (by omega) (by omega) mcyc_low_665 mcyc_high_4296 (by norm_num) h4296 (by decide)
      mcyc_small_6_4296 with ⟨a, b, ha, hb, hK, _⟩
  nlinarith

end MCycleBootstrap

/-!
## 5. Universal Rhin Contradiction Engine and Elimination of `2`-, `3`-, `4`-, and `5`-Cycles
-/

section ConditionalMCycles

/-- Universal pure-ℕ upper bound on `xmin + 1` from `RhinLogBoundNat`:
for any `m ≥ 1` and `C : MCycle m` with `2 ≤ C.K`, `xmin + 1 ≤ 501 * m * C.K ^ 14`. -/
theorem mCycle_xmin_le_of_rhin (hRhin : RhinLogBoundNat) {m : ℕ} (C : MCycle m)
    (hK2 : 2 ≤ C.K) (i₀ : Fin m) (hmin : ∀ i, C.x i₀ ≤ C.x i) :
    C.x i₀ + 1 ≤ 501 * m * C.K ^ 14 := by
  set M := C.x i₀ + 1
  by_cases hle : M ≤ m
  · have hK14 : 1 ≤ C.K ^ 14 := Nat.one_le_pow 14 C.K (by omega)
    nlinarith
  · have hm_lt : m < M := by omega
    have hpow : 3 ^ C.K < 2 ^ C.S := mCycle_pow_lt C
    have hprod : 2 ^ C.S * (M - 1) ^ m < 3 ^ C.K * M ^ m := by
      simpa [M] using mCycle_product_bound C (C.x_pos i₀) hmin
    have hbern := nat_bernoulli_sub (m := M) (k := m) (by omega) C.hm
    have hbern_sub : (M - m) * M ^ m ≤ M * (M - 1) ^ m := by
      have hsplit : (M - m) * M ^ m + m * M ^ m = M ^ (m + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hm_lt), pow_succ']
      omega
    have hM_mul : 2 ^ C.S * (M - m) * M ^ m < 3 ^ C.K * M * M ^ m := by
      calc
        2 ^ C.S * (M - m) * M ^ m = 2 ^ C.S * ((M - m) * M ^ m) := by ring
        _ ≤ 2 ^ C.S * (M * (M - 1) ^ m) := Nat.mul_le_mul_left _ hbern_sub
        _ = M * (2 ^ C.S * (M - 1) ^ m) := by ring
        _ < M * (3 ^ C.K * M ^ m) := Nat.mul_lt_mul_of_pos_left hprod (by omega)
        _ = 3 ^ C.K * M * M ^ m := by ring
    have hcancel : 2 ^ C.S * (M - m) < 3 ^ C.K * M := Nat.lt_of_mul_lt_mul_right hM_mul
    have hdiff : (2 ^ C.S - 3 ^ C.K) * (M - m) < m * 3 ^ C.K := by
      zify [le_of_lt hpow, le_of_lt hm_lt] at hcancel ⊢
      linarith
    have hrhin := hRhin C.K C.S hK2 hpow
    have hlt_D : (2 ^ C.S - 3 ^ C.K) * (M - m) <
        (2 ^ C.S - 3 ^ C.K) * (500 * m * C.K ^ 14) := by
      calc
        (2 ^ C.S - 3 ^ C.K) * (M - m) < m * 3 ^ C.K := hdiff
        _ < m * (500 * C.K ^ 14 * (2 ^ C.S - 3 ^ C.K)) :=
            Nat.mul_lt_mul_of_pos_left hrhin C.hm
        _ = (2 ^ C.S - 3 ^ C.K) * (500 * m * C.K ^ 14) := by ring
    have hsub_lt : M - m < 500 * m * C.K ^ 14 := Nat.lt_of_mul_lt_mul_left hlt_D
    have hK14 : 1 ≤ C.K ^ 14 := Nat.one_le_pow 14 C.K (by omega)
    have hm_le : m ≤ m * C.K ^ 14 := Nat.le_mul_of_pos_right m hK14
    have h501 : 501 * m * C.K ^ 14 = 500 * m * C.K ^ 14 + m * C.K ^ 14 := by ring
    omega

/-- Bernoulli step lemma: `(K + 1) ^ t ≤ 2 * K ^ t` whenever `2 * t ≤ K + 1` and `1 ≤ t`. -/
private theorem succ_pow_le_two_mul {K t : ℕ} (ht : 1 ≤ t) (hK : 2 * t ≤ K + 1) :
    (K + 1) ^ t ≤ 2 * K ^ t := by
  have hbern := nat_bernoulli_sub (m := K + 1) (k := t) (by omega) ht
  simp only [Nat.add_sub_cancel] at hbern
  have hsub : (K + 1 - t) * (K + 1) ^ t ≤ (K + 1) * K ^ t := by
    have hsplit : (K + 1 - t) * (K + 1) ^ t + t * (K + 1) ^ t = (K + 1) ^ (t + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), pow_succ']
    omega
  have h2le : K + 1 ≤ 2 * (K + 1 - t) := by omega
  have hmul : (K + 1) * (K + 1) ^ t ≤ (K + 1) * (2 * K ^ t) := by
    calc
      (K + 1) * (K + 1) ^ t ≤ 2 * (K + 1 - t) * (K + 1) ^ t := Nat.mul_le_mul_right _ h2le
      _ = 2 * ((K + 1 - t) * (K + 1) ^ t) := by ring
      _ ≤ 2 * ((K + 1) * K ^ t) := Nat.mul_le_mul_left 2 hsub
      _ = (K + 1) * (2 * K ^ t) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Universal polynomial-vs-exponential induction engine for `m`-cycles (zero large powers!):
given `r * B ≤ a * K₀`, `A * K₀ ^ 14 < 2 ^ r`, `14 * B ≤ t * a`, and `2 * t ≤ K₀ + 1`,
proves `(A * K ^ 14) ^ B < 2 ^ (a * K)` for ALL `K ≥ K₀`. -/
private theorem poly_pow_lt_two_pow {a A B K₀ r t : ℕ}
    (hB : 0 < B) (hK0 : 0 < K₀) (ht : 1 ≤ t)
    (hr : r * B ≤ a * K₀) (hbase : A * K₀ ^ 14 < 2 ^ r)
    (hstep_exp : 14 * B ≤ t * a) (hstep_K : 2 * t ≤ K₀ + 1) :
    ∀ K, K₀ ≤ K → (A * K ^ 14) ^ B < 2 ^ (a * K) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    calc
      (A * K₀ ^ 14) ^ B < (2 ^ r) ^ B := Nat.pow_lt_pow_left hbase (by omega)
      _ = 2 ^ (r * B) := (pow_mul 2 r B).symm
      _ ≤ 2 ^ (a * K₀) := Nat.pow_le_pow_right (by omega) hr
  | succ K hK ih =>
    have hK_pos : 0 < K := lt_of_lt_of_le hK0 hK
    have hstep_t : (K + 1) ^ t ≤ 2 * K ^ t := succ_pow_le_two_mul ht (by omega)
    have hstep_ta : (K + 1) ^ (t * a) ≤ 2 ^ a * K ^ (t * a) := by
      calc
        (K + 1) ^ (t * a) = ((K + 1) ^ t) ^ a := pow_mul _ _ _
        _ ≤ (2 * K ^ t) ^ a := Nat.pow_le_pow_left hstep_t a
        _ = 2 ^ a * K ^ (t * a) := by rw [mul_pow, ← pow_mul]
    have hstep_14B : (K + 1) ^ (14 * B) ≤ 2 ^ a * K ^ (14 * B) := by
      set d := t * a - 14 * B
      have hsplit : 14 * B + d = t * a := Nat.add_sub_cancel' hstep_exp
      have hK_le : K ^ d ≤ (K + 1) ^ d := Nat.pow_le_pow_left (by omega) d
      have hmul : (K + 1) ^ (14 * B) * K ^ d ≤ (2 ^ a * K ^ (14 * B)) * K ^ d := by
        calc
          (K + 1) ^ (14 * B) * K ^ d ≤ (K + 1) ^ (14 * B) * (K + 1) ^ d :=
            Nat.mul_le_mul_left _ hK_le
          _ = (K + 1) ^ (t * a) := by rw [← pow_add, hsplit]
          _ ≤ 2 ^ a * K ^ (t * a) := hstep_ta
          _ = (2 ^ a * K ^ (14 * B)) * K ^ d := by rw [← hsplit, pow_add]; ring
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hK_pos)
    calc
      (A * (K + 1) ^ 14) ^ B = A ^ B * (K + 1) ^ (14 * B) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ B * (2 ^ a * K ^ (14 * B)) := Nat.mul_le_mul_left _ hstep_14B
      _ = 2 ^ a * (A * K ^ 14) ^ B := by rw [mul_pow, ← pow_mul]; ring
      _ < 2 ^ a * 2 ^ (a * K) := Nat.mul_lt_mul_of_pos_left ih (Nat.two_pow_pos a)
      _ = 2 ^ (a * (K + 1)) := by rw [← pow_add]; congr 1; ring

/-- Master elimination lemma for any `m`-cycle given `RhinLogBoundNat` and a lower bound `K₀ ≤ C.K`
satisfying the tiny base & step inequalities. -/
private theorem no_mCycle_of_rhin_aux (hRhin : RhinLogBoundNat) {m K₀ r t : ℕ} (C : MCycle m)
    (hK0_ge2 : 2 ≤ K₀) (hK0 : K₀ ≤ C.K) (ht : 1 ≤ t)
    (hr : r * mCycleHeightExp m ≤ 5 ^ (m - 1) * K₀)
    (hbase : 501 * m * K₀ ^ 14 < 2 ^ r)
    (hstep_exp : 14 * mCycleHeightExp m ≤ t * 5 ^ (m - 1))
    (hstep_K : 2 * t ≤ K₀ + 1) : False := by
  rcases C.exists_min with ⟨i₀, hmin⟩
  have hbm_pos : 0 < mCycleHeightExp m := by
    have hm := C.hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [mCycleHeightExp_succ hk]; positivity
  have hht := mCycle_height_bound C i₀
  have hxmin := mCycle_xmin_le_of_rhin hRhin C (le_trans hK0_ge2 hK0) i₀ hmin
  have hup : 2 ^ (5 ^ (m - 1) * C.K) ≤ (501 * m * C.K ^ 14) ^ (mCycleHeightExp m) :=
    le_trans hht (Nat.pow_le_pow_left hxmin _)
  have hlt := poly_pow_lt_two_pow hbm_pos (by omega) ht hr hbase hstep_exp hstep_K C.K hK0
  omega

set_option exponentiation.threshold 2048 in
private theorem rhin_base_m2 : 501 * 2 * 971 ^ 14 < 2 ^ 373 := by norm_num

private theorem rhin_base_m3 : 501 * 3 * 971 ^ 14 < 2 ^ 188 := by norm_num

private theorem rhin_base_m4 : 501 * 4 * 1636 ^ 14 < 2 ^ 176 := by norm_num

private theorem rhin_base_m5 : 501 * 5 * 2966 ^ 14 < 2 ^ 187 := by norm_num

private theorem rhin_base_m6 : 501 * 6 * 4961 ^ 14 < 2 ^ 188 := by norm_num

/-- **Conditional Full No-2-Cycles Theorem (Simons 2005, Explicit `RhinLogBoundNat` Parameter)**:
Assuming `RhinLogBoundNat`, no nontrivial Collatz 2-cycle (`1 < C.x 0`) exists! -/
theorem no_nontrivial_twoCycle_of_rhin (hRhin : RhinLogBoundNat)
    (C : MCycle 2) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_mCycle_of_rhin_aux hRhin C (K₀ := 971) (r := 373) (t := 37)
    (by omega) (twoCycle_K_ge_971 C hnt) (by omega)
    (by decide) rhin_base_m2 (by decide) (by omega)

/-- **Conditional Full No-3-Cycles Theorem (Simons–de Weger 2005, Explicit `RhinLogBoundNat` Parameter)**:
Assuming `RhinLogBoundNat`, no nontrivial Collatz 3-cycle (`1 < C.x 0`) exists! -/
theorem no_nontrivial_threeCycle_of_rhin (hRhin : RhinLogBoundNat)
    (C : MCycle 3) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_mCycle_of_rhin_aux hRhin C (K₀ := 971) (r := 188) (t := 73)
    (by omega) (threeCycle_K_ge_971 C hnt) (by omega)
    (by decide) rhin_base_m3 (by decide) (by omega)

/-- **Conditional Full No-4-Cycles Theorem (Simons–de Weger 2005, Explicit `RhinLogBoundNat` Parameter)**:
Assuming `RhinLogBoundNat`, no nontrivial Collatz 4-cycle (`1 < C.x 0`) exists! -/
theorem no_nontrivial_fourCycle_of_rhin (hRhin : RhinLogBoundNat)
    (C : MCycle 4) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_mCycle_of_rhin_aux hRhin C (K₀ := 1636) (r := 176) (t := 130)
    (by omega) (fourCycle_K_ge_1636 C hnt) (by omega)
    (by decide) rhin_base_m4 (by decide) (by omega)

/-- **Conditional Full No-5-Cycles Theorem (Simons–de Weger 2005, Explicit `RhinLogBoundNat` Parameter)**:
Assuming `RhinLogBoundNat`, no nontrivial Collatz 5-cycle (`1 < C.x 0`) exists! -/
theorem no_nontrivial_fiveCycle_of_rhin (hRhin : RhinLogBoundNat)
    (C : MCycle 5) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_mCycle_of_rhin_aux hRhin C (K₀ := 2966) (r := 187) (t := 222)
    (by omega) (fiveCycle_K_ge_2966 C hnt) (by omega)
    (by decide) rhin_base_m5 (by decide) (by omega)

/-- **Conditional Full No-6-Cycles Theorem (Simons–de Weger 2005, Explicit `RhinLogBoundNat` Parameter)**:
Assuming `RhinLogBoundNat`, no nontrivial Collatz 6-cycle (`1 < C.x 0`) exists! -/
theorem no_nontrivial_sixCycle_of_rhin (hRhin : RhinLogBoundNat)
    (C : MCycle 6) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_mCycle_of_rhin_aux hRhin C (K₀ := 4961) (r := 188) (t := 369)
    (by omega) (sixCycle_K_ge_4961 C hnt) (by omega)
    (by decide) rhin_base_m6 (by decide) (by omega)

end ConditionalMCycles

end
