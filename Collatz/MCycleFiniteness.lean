module

public import Collatz.LinearFormLog
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Unconditional Effective Finiteness of All Simons–de Weger `m`-Cycles (`∀ m ≥ 1`)

Combining:
- `mCycle_product_bound` (`2 ^ C.S * xmin ^ m < 3 ^ C.K * (xmin + 1) ^ m`),
- `mCycle_height_bound` (`2 ^ (5 ^ (m - 1) * C.K) ≤ (xmin + 1) ^ (mCycleHeightExp m)`),
- `linear_form_log2_log3_baker_unconditional` (`Real.exp (-60000 * (Nat.log2 C.K + 1) ^ 4) ≤ C.S * Real.log 2 - C.K * Real.log 3`),

this file proves **completely unconditionally** (standard Lean foundations only) that for EVERY
`m ≥ 1`, there are only **finitely many** Collatz `m`-cycles, with explicit computable upper bounds:

1. `mCycleMaxK m`, `mCycleMaxX m`: explicit computable natural-number bounds.
2. `mCycle_K_le_maxK`: every `C : MCycle m` satisfies `C.K ≤ mCycleMaxK m`.
3. `mCycle_S_lt_two_mul_K`: every nontrivial `C : MCycle m` (`1 < C.x 0`) satisfies `C.S < 2 * C.K`.
4. `mCycle_x_le_maxX`: every `C : MCycle m` and every `i : Fin m` satisfies `C.x i ≤ mCycleMaxX m`.
5. `mCycle_K_effective_bound`: packages `C.K ≤ mCycleMaxK m`, `C.S ≤ 2 * mCycleMaxK m`, and
   `∀ i, C.x i ≤ mCycleMaxX m` for every nontrivial `C : MCycle m`.
6. `nontrivial_mCycle_set_finite`, `mCycle_set_finite`, and `nontrivial_mCycle_tuples_finite`:
   for every `m`, the sets of starting elements and full parameter tuples of `m`-cycles are finite.
-/

@[expose] public section

open scoped BigOperators

/-!
## 1. Explicit Computable Upper Bounds
-/

/-- Explicit computable upper bound on the odd-step count `C.K` of any Collatz `m`-cycle. -/
def mCycleMaxK (m : ℕ) : ℕ :=
  let b := mCycleHeightExp m
  let B := 120000 * b + 4 * b * m
  2 ^ (2 * (Nat.log2 B + 1) + 47)

/-- Explicit computable upper bound on every local minimum `C.x i` of any Collatz `m`-cycle. -/
def mCycleMaxX (m : ℕ) : ℕ :=
  2 * m * 3 ^ (2 * mCycleMaxK m)

section EffectiveBounds

private theorem mCycleHeightExp_pos {m : ℕ} (hm : 1 ≤ m) : 0 < mCycleHeightExp m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    cases r with
    | zero => omega
    | succ r =>
      change 0 < 8 * mCycleHeightExp (r + 1) + 5 ^ (r + 1)
      positivity

/-- Elementary growth bound: `(2 * k + 1) ^ 4 ≤ 2 ^ (k - 1)` for all `k ≥ 24`. -/
private theorem odd_pow4_le_two_pow_sub_one :
    ∀ k : ℕ, 24 ≤ k → (2 * k + 1) ^ 4 ≤ 2 ^ (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpow : (2 * (n + 1) + 1) ^ 4 ≤ 2 * (2 * n + 1) ^ 4 := by
      have h1 : 49 * (2 * n + 1) ^ 2 ≤ (2 * n + 1) ^ 3 := by nlinarith
      nlinarith
    have h2 : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hsub, pow_succ']
    calc
      (2 * (n + 1) + 1) ^ 4 ≤ 2 * (2 * n + 1) ^ 4 := hpow
      _ ≤ 2 * 2 ^ (n - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1 - 1) := h2.symm

/-- For all `t ≥ 48`, `t ^ 4 ≤ 2 ^ (t - 1 - t / 2)`. -/
private theorem pow4_le_two_pow_half {t : ℕ} (ht : 48 ≤ t) :
    t ^ 4 ≤ 2 ^ (t - 1 - t / 2) := by
  set k := t / 2
  have hk24 : 24 ≤ k := by omega
  have ht_le : t ≤ 2 * k + 1 := by omega
  have hexp_le : k - 1 ≤ t - 1 - t / 2 := by omega
  calc
    t ^ 4 ≤ (2 * k + 1) ^ 4 := Nat.pow_le_pow_left ht_le 4
    _ ≤ 2 ^ (k - 1) := odd_pow4_le_two_pow_sub_one k hk24
    _ ≤ 2 ^ (t - 1 - t / 2) := Nat.pow_le_pow_right (by omega) hexp_le

/-- Logarithmic upper bound from `mCycle_product_bound`:
`C.S * Real.log 2 - C.K * Real.log 3 < 2 * m / (C.x i₀ + 1)` at any minimum `i₀`. -/
private theorem mCycle_log_gap_lt_two_mul_m_div {m : ℕ} (C : MCycle m)
    {i₀ : Fin m} (hmin : ∀ i, C.x i₀ ≤ C.x i) :
    (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 <
      2 * (m : ℝ) / (((C.x i₀ + 1 : ℕ) : ℝ)) := by
  set xmin := C.x i₀
  have hxmin_pos : 0 < xmin := C.x_pos i₀
  have hxmin_R : (0 : ℝ) < (xmin : ℝ) := Nat.cast_pos.mpr hxmin_pos
  have hprod := mCycle_product_bound C hxmin_pos hmin
  have hprod_R : (2 : ℝ) ^ C.S * (xmin : ℝ) ^ m < (3 : ℝ) ^ C.K * ((xmin + 1 : ℕ) : ℝ) ^ m := by
    exact_mod_cast hprod
  have hlog := Real.log_lt_log (by positivity) hprod_R
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hsub : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 <
      (m : ℝ) * (Real.log ((xmin + 1 : ℕ) : ℝ) - Real.log (xmin : ℝ)) := by linarith
  have hdiv_log : Real.log ((xmin + 1 : ℕ) : ℝ) - Real.log (xmin : ℝ) =
      Real.log (((xmin + 1 : ℕ) : ℝ) / (xmin : ℝ)) :=
    (Real.log_div (by positivity) (ne_of_gt hxmin_R)).symm
  have hle_inv : Real.log (((xmin + 1 : ℕ) : ℝ) / (xmin : ℝ)) ≤ 1 / (xmin : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((xmin + 1 : ℕ) : ℝ) / (xmin : ℝ))
    have heq : ((xmin + 1 : ℕ) : ℝ) / (xmin : ℝ) - 1 = 1 / (xmin : ℝ) := by
      push_cast
      field_simp [ne_of_gt hxmin_R]
      ring
    linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hstep1 : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 < (m : ℝ) * (1 / (xmin : ℝ)) :=
    lt_of_lt_of_le hsub (by rw [hdiv_log]; exact mul_le_mul_of_nonneg_left hle_inv hm_nn)
  have hinv_le : (1 : ℝ) / (xmin : ℝ) ≤ 2 / ((xmin + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hxmin_R (by positivity)]
    have h1 : (1 : ℝ) ≤ (xmin : ℝ) := Nat.one_le_cast.mpr hxmin_pos
    push_cast
    linarith
  have hstep2 : (m : ℝ) * (1 / (xmin : ℝ)) ≤ 2 * (m : ℝ) / ((xmin + 1 : ℕ) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hinv_le hm_nn
    have hrew : (m : ℝ) * (2 / ((xmin + 1 : ℕ) : ℝ)) = 2 * (m : ℝ) / ((xmin + 1 : ℕ) : ℝ) := by
      ring
    linarith
  exact lt_of_lt_of_le hstep1 hstep2

/-- **Unconditional Effective Bound on Odd-Step Count `C.K` (All `m ≥ 1`)**:
every Collatz `m`-cycle `C : MCycle m` satisfies `C.K ≤ mCycleMaxK m`. -/
theorem mCycle_K_le_maxK {m : ℕ} (C : MCycle m) : C.K ≤ mCycleMaxK m := by
  rcases C.exists_min with ⟨i₀, hmin⟩
  set xmin := C.x i₀
  set b := mCycleHeightExp m
  set B := 120000 * b + 4 * b * m
  set t := Nat.log2 C.K + 1
  have hb_pos : 0 < b := mCycleHeightExp_pos C.hm
  have hb_R : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hgap_lt := mCycle_log_gap_lt_two_mul_m_div C hmin
  have hbaker := linear_form_log2_log3_baker_unconditional C.K_pos (mCycle_pow_lt C)
  have hexp_lt : Real.exp (-(60000 : ℝ) * (t : ℝ) ^ 4) <
      2 * (m : ℝ) / ((xmin + 1 : ℕ) : ℝ) := lt_of_le_of_lt hbaker hgap_lt
  have hmul_lt : Real.exp (-(60000 : ℝ) * (t : ℝ) ^ 4) * ((xmin + 1 : ℕ) : ℝ) < 2 * (m : ℝ) := by
    rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < ((xmin + 1 : ℕ) : ℝ))] at hexp_lt
  have hm_R_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr C.hm
  have hlog_lt := Real.log_lt_log (by positivity) hmul_lt
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp] at hlog_lt
  have hlog_2m : Real.log (2 * (m : ℝ)) ≤ 2 * (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
  have hlog_xmin_lt : Real.log ((xmin + 1 : ℕ) : ℝ) < 60000 * (t : ℝ) ^ 4 + 2 * (m : ℝ) := by
    linarith
  -- Lower bound `Real.log (xmin + 1)` from `mCycle_height_bound`.
  have hht := mCycle_height_bound C i₀
  have hht_R : (2 : ℝ) ^ (5 ^ (m - 1) * C.K) ≤ ((xmin + 1 : ℕ) : ℝ) ^ b := by
    exact_mod_cast hht
  have hht_log := Real.log_le_log (by positivity) hht_R
  rw [Real.log_pow, Real.log_pow] at hht_log
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have h := log2_gt_lo
    unfold log2NumLo at h
    linarith
  have h5_ge1 : (1 : ℝ) ≤ ((5 ^ (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow (m - 1) 5 (by omega)
  have hK_lt_R : (C.K : ℝ) < 120000 * (b : ℝ) * (t : ℝ) ^ 4 + 4 * (b : ℝ) * (m : ℝ) := by
    have h1 : (b : ℝ) * Real.log ((xmin + 1 : ℕ) : ℝ) <
        (b : ℝ) * (60000 * (t : ℝ) ^ 4 + 2 * (m : ℝ)) :=
      mul_lt_mul_of_pos_left hlog_xmin_lt hb_R
    have h2 : ((5 ^ (m - 1) * C.K : ℕ) : ℝ) * Real.log 2 <
        (b : ℝ) * (60000 * (t : ℝ) ^ 4 + 2 * (m : ℝ)) := lt_of_le_of_lt hht_log h1
    push_cast at h2
    have h3 : (C.K : ℝ) * (1 / 2 : ℝ) ≤ (5 : ℝ) ^ (m - 1) * (C.K : ℝ) * Real.log 2 := by
      have hK_nn : (0 : ℝ) ≤ (C.K : ℝ) := Nat.cast_nonneg _
      have h5R : (1 : ℝ) ≤ (5 : ℝ) ^ (m - 1) := by simpa using h5_ge1
      have hprod : (C.K : ℝ) ≤ (5 : ℝ) ^ (m - 1) * (C.K : ℝ) := by nlinarith
      nlinarith
    linarith
  have hK_lt_nat : C.K < 120000 * b * t ^ 4 + 4 * b * m := by
    have hcast : (C.K : ℝ) < ((120000 * b * t ^ 4 + 4 * b * m : ℕ) : ℝ) := by
      push_cast; exact hK_lt_R
    exact Nat.cast_lt.mp hcast
  have hK_lt_Bt4 : C.K < B * t ^ 4 := by
    have ht1 : 1 ≤ t ^ 4 := Nat.one_le_pow 4 t (by dsimp only [t]; omega)
    dsimp only [B]
    calc
      C.K < 120000 * b * t ^ 4 + 4 * b * m := hK_lt_nat
      _ ≤ 120000 * b * t ^ 4 + 4 * b * m * t ^ 4 :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
      _ = (120000 * b + 4 * b * m) * t ^ 4 := by ring
  -- Deduce `t < 2 * (Nat.log2 B + 1) + 48`.
  have ht_lt : t < 2 * (Nat.log2 B + 1) + 48 := by
    by_contra hge
    push Not at hge
    have hB_lt : B < 2 ^ (t / 2) :=
      lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) (by omega))
    have ht4_le : t ^ 4 ≤ 2 ^ (t - 1 - t / 2) := pow4_le_two_pow_half (by omega)
    have hBt4_le : B * t ^ 4 ≤ 2 ^ (t - 1) := by
      calc
        B * t ^ 4 ≤ 2 ^ (t / 2) * 2 ^ (t - 1 - t / 2) :=
            Nat.mul_le_mul (le_of_lt hB_lt) ht4_le
        _ = 2 ^ (t / 2 + (t - 1 - t / 2)) := (pow_add 2 _ _).symm
        _ = 2 ^ (t - 1) := by congr 1; omega
    have h2_le_K : 2 ^ (t - 1) ≤ C.K := by
      simpa [t] using Nat.log2_self_le (by have := C.K_pos; omega)
    omega
  -- Conclude `C.K < 2 ^ t ≤ 2 ^ (2 * (Nat.log2 B + 1) + 47) = mCycleMaxK m`.
  have hK_lt_2t : C.K < 2 ^ t := Nat.lt_log2_self
  have h2t_le : 2 ^ t ≤ mCycleMaxK m := by
    change 2 ^ t ≤ 2 ^ (2 * (Nat.log2 B + 1) + 47)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact le_of_lt (lt_of_lt_of_le hK_lt_2t h2t_le)

/-- Every nontrivial `m`-cycle (`1 < C.x 0`) has all local minima `C.x i ≥ 3`. -/
private theorem mCycle_three_le_x_of_nontrivial {m : ℕ} (C : MCycle m)
    (hnt : 1 < C.x ⟨0, C.hm⟩) (i : Fin m) : 3 ≤ C.x i := by
  have hodd := C.x_mod_two i
  have hpos := C.x_pos i
  by_contra hlt
  have hxi1 : C.x i = 1 := by omega
  -- Rotate so `i` is at index `0` and propagate `x = 1` around the entire cycle.
  set D := C.rotate i
  have hD0 : D.x ⟨0, C.hm⟩ = 1 := by rw [C.rotate_x_zero i, hxi1]
  have hDall : ∀ j (hj : j < m), D.x ⟨j, hj⟩ = 1 := by
    intro j hj
    induction j with
    | zero => exact hD0
    | succ r ih =>
      have hr : r < m := by omega
      have hxr : D.x ⟨r, hr⟩ = 1 := ih hr
      have hx_eq := D.hx_eq ⟨r, hr⟩
      rw [hxr] at hx_eq
      have h2k : 2 ≤ 2 ^ D.k ⟨r, hr⟩ := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ D.k ⟨r, hr⟩ := Nat.pow_le_pow_right (by omega) (D.hk _)
      have hh_pos := D.hh_pos ⟨r, hr⟩
      have hhh1 : D.h ⟨r, hr⟩ = 1 := by nlinarith
      have h2k_eq : 2 ^ D.k ⟨r, hr⟩ = 2 := by nlinarith
      have hk1 : D.k ⟨r, hr⟩ = 1 := by
        have : 2 ^ D.k ⟨r, hr⟩ = 2 ^ 1 := by simpa using h2k_eq
        exact Nat.pow_right_injective (by omega : 2 ≤ 2) this
      have hstep := D.hstep ⟨r, hr⟩
      rw [hhh1, hk1] at hstep
      have hidx : (r + 1) % m = r + 1 := Nat.mod_eq_of_lt hj
      have hstep' : 2 ^ D.ℓ ⟨r, hr⟩ * D.x ⟨r + 1, hj⟩ = 2 := by
        have hfin : (⟨(r + 1) % m, Nat.mod_lt _ C.hm⟩ : Fin m) = ⟨r + 1, hj⟩ := Fin.ext hidx
        rw [hfin] at hstep
        simpa using hstep
      have h2l : 2 ≤ 2 ^ D.ℓ ⟨r, hr⟩ := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ D.ℓ ⟨r, hr⟩ := Nat.pow_le_pow_right (by omega) (D.hℓ _)
      have hnext_pos := D.x_pos ⟨r + 1, hj⟩
      nlinarith
  -- Recover index `0` of `C` from `D`.
  let j0 : ℕ := (m - i.val) % m
  have hj0 : j0 < m := Nat.mod_lt _ C.hm
  have hD_j0 := hDall j0 hj0
  have hmod : (j0 + i.val) % m = 0 := by
    dsimp only [j0]
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (le_of_lt i.isLt), Nat.mod_self]
  have hCx0 : C.x ⟨0, C.hm⟩ = 1 := by
    change C.x ⟨(j0 + i.val) % m, Nat.mod_lt _ C.hm⟩ = 1 at hD_j0
    have hfin : (⟨(j0 + i.val) % m, Nat.mod_lt _ C.hm⟩ : Fin m) = ⟨0, C.hm⟩ := Fin.ext hmod
    rwa [hfin] at hD_j0
  omega

/-- **Strict Total-Step Bound (`C.S < 2 * C.K`)**:
every nontrivial Collatz `m`-cycle (`1 < C.x 0`) satisfies `C.S < 2 * C.K`. -/
theorem mCycle_S_lt_two_mul_K {m : ℕ} (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) :
    C.S < 2 * C.K := by
  rcases C.exists_min with ⟨i₀, hmin⟩
  set xmin := C.x i₀
  have h3 : 3 ≤ xmin := mCycle_three_le_x_of_nontrivial C hnt i₀
  have hm_le_K : m ≤ C.K := by
    unfold MCycle.K
    calc
      m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, C.k i := Finset.sum_le_sum (fun i _ => C.hk i)
  have hprod := mCycle_product_bound C (C.x_pos i₀) hmin
  have h34 : 3 * (xmin + 1) ≤ 4 * xmin := by omega
  have hpow_le : 3 ^ C.K * (xmin + 1) ^ m ≤ 2 ^ (2 * C.K) * xmin ^ m := by
    calc
      3 ^ C.K * (xmin + 1) ^ m
          = 3 ^ (C.K - m + m) * (xmin + 1) ^ m := by rw [Nat.sub_add_cancel hm_le_K]
      _ = 3 ^ (C.K - m) * (3 ^ m * (xmin + 1) ^ m) := by rw [pow_add, mul_assoc]
      _ = 3 ^ (C.K - m) * (3 * (xmin + 1)) ^ m := by rw [mul_pow]
      _ ≤ 4 ^ (C.K - m) * (4 * xmin) ^ m :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left h34 _)
      _ = (4 ^ (C.K - m) * 4 ^ m) * xmin ^ m := by rw [mul_pow]; ring
      _ = 4 ^ C.K * xmin ^ m := by rw [← pow_add, Nat.sub_add_cancel hm_le_K]
      _ = 2 ^ (2 * C.K) * xmin ^ m := by
          have h4 : (4 : ℕ) ^ C.K = 2 ^ (2 * C.K) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          rw [h4]
  have hstrict : 2 ^ C.S * xmin ^ m < 2 ^ (2 * C.K) * xmin ^ m := lt_of_lt_of_le hprod hpow_le
  have hpow_lt : 2 ^ C.S < 2 ^ (2 * C.K) := Nat.lt_of_mul_lt_mul_right hstrict
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt

/-- Pure-`ℕ` upper bound on the minimum element: `C.x i₀ + 1 ≤ m * 3 ^ C.K + m`. -/
private theorem mCycle_xmin_add_one_le {m : ℕ} (C : MCycle m)
    {i₀ : Fin m} (hmin : ∀ i, C.x i₀ ≤ C.x i) :
    C.x i₀ + 1 ≤ m * 3 ^ C.K + m := by
  set M := C.x i₀ + 1
  by_cases hM : M ≤ m
  · omega
  · push Not at hM
    have hprod : 2 ^ C.S * (M - 1) ^ m < 3 ^ C.K * M ^ m := by
      simpa [M] using mCycle_product_bound C (C.x_pos i₀) hmin
    have hbern := nat_bernoulli_sub (m := M) (k := m) (by omega) C.hm
    have hbern_sub : (M - m) * M ^ m ≤ M * (M - 1) ^ m := by
      have hsplit : (M - m) * M ^ m + m * M ^ m = M ^ (m + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hM), pow_succ']
      omega
    have hM_mul : 2 ^ C.S * (M - m) * M ^ m < 3 ^ C.K * M * M ^ m := by
      calc
        2 ^ C.S * (M - m) * M ^ m = 2 ^ C.S * ((M - m) * M ^ m) := by ring
        _ ≤ 2 ^ C.S * (M * (M - 1) ^ m) := Nat.mul_le_mul_left _ hbern_sub
        _ = M * (2 ^ C.S * (M - 1) ^ m) := by ring
        _ < M * (3 ^ C.K * M ^ m) := Nat.mul_lt_mul_of_pos_left hprod (by omega)
        _ = 3 ^ C.K * M * M ^ m := by ring
    have hcancel : 2 ^ C.S * (M - m) < 3 ^ C.K * M := Nat.lt_of_mul_lt_mul_right hM_mul
    have hpow : 3 ^ C.K < 2 ^ C.S := mCycle_pow_lt C
    have hdiff : (2 ^ C.S - 3 ^ C.K) * (M - m) < m * 3 ^ C.K := by
      zify [le_of_lt hpow, le_of_lt hM] at hcancel ⊢
      linarith
    have hge1 : 1 ≤ 2 ^ C.S - 3 ^ C.K := by omega
    have hle_diff : M - m ≤ (2 ^ C.S - 3 ^ C.K) * (M - m) :=
      Nat.le_mul_of_pos_left (M - m) hge1
    omega

/-- Pure-`ℕ` chaining bound from any `i₀ : Fin m` to any `i : Fin m`:
`C.x i + 1 ≤ 3 ^ C.K * (C.x i₀ + 1)`. -/
private theorem mCycle_x_le_three_pow_K_mul_min {m : ℕ} (C : MCycle m) (i₀ i : Fin m) :
    C.x i + 1 ≤ 3 ^ C.K * (C.x i₀ + 1) := by
  set D := C.rotate i₀
  have hDK : D.K = C.K := C.rotate_K i₀
  have hDx0 : D.x ⟨0, C.hm⟩ = C.x i₀ := C.rotate_x_zero i₀
  let P : ℕ → ℕ := fun r => ∑ j ∈ Finset.range r, if h : j < m then D.k ⟨j, h⟩ else 0
  have hP_succ : ∀ r (hr : r < m), P (r + 1) = P r + D.k ⟨r, hr⟩ := by
    intro r hr
    dsimp only [P]
    rw [Finset.sum_range_succ, dite_eq_left hr]
  have hP_le_K : ∀ r, r ≤ m → P r ≤ C.K := by
    intro r hr
    rw [← hDK]
    unfold MCycle.K
    calc
      P r ≤ P m := Finset.sum_le_sum_of_subset (Finset.range_mono hr)
      _ = ∑ j : Fin m, D.k j := by
          dsimp only [P]
          rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < m then D.k ⟨j, h⟩ else 0)]
          apply Finset.sum_congr rfl
          intro j _
          simp [j.isLt]
  have hchain : ∀ j (hj : j < m),
      2 ^ P j * (D.x ⟨j, hj⟩ + 1) ≤ 3 ^ P j * (D.x ⟨0, C.hm⟩ + 1) := by
    intro j hj
    induction j with
    | zero => simp [P]
    | succ r ih =>
      have hr : r < m := by omega
      have hprev := ih hr
      have hstep := le_of_lt (mCycle_chain_step D ⟨r, hr⟩)
      have hnext : D.nextIdx ⟨r, hr⟩ = ⟨r + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hnext] at hstep
      rw [hP_succ r hr, pow_add, pow_add]
      have hmul :
          (2 ^ P r * 2 ^ D.k ⟨r, hr⟩ * (D.x ⟨r + 1, hj⟩ + 1)) * (D.x ⟨r, hr⟩ + 1) ≤
            (3 ^ P r * 3 ^ D.k ⟨r, hr⟩ * (D.x ⟨0, C.hm⟩ + 1)) * (D.x ⟨r, hr⟩ + 1) := by
        calc
          (2 ^ P r * 2 ^ D.k ⟨r, hr⟩ * (D.x ⟨r + 1, hj⟩ + 1)) * (D.x ⟨r, hr⟩ + 1)
              = (2 ^ P r * (D.x ⟨r, hr⟩ + 1)) * (2 ^ D.k ⟨r, hr⟩ * (D.x ⟨r + 1, hj⟩ + 1)) := by ring
          _ ≤ (3 ^ P r * (D.x ⟨0, C.hm⟩ + 1)) * (3 ^ D.k ⟨r, hr⟩ * (D.x ⟨r, hr⟩ + 1)) :=
              Nat.mul_le_mul hprev hstep
          _ = (3 ^ P r * 3 ^ D.k ⟨r, hr⟩ * (D.x ⟨0, C.hm⟩ + 1)) * (D.x ⟨r, hr⟩ + 1) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
  -- Pick `j = (i + m - i₀) % m < m` so `D.x ⟨j, hj⟩ = C.x i`.
  let j : ℕ := (i.val + (m - i₀.val)) % m
  have hj : j < m := Nat.mod_lt _ C.hm
  have hmod : (j + i₀.val) % m = i.val := by
    dsimp only [j]
    rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (le_of_lt i₀.isLt),
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hDj : D.x ⟨j, hj⟩ = C.x i := by
    change C.x ⟨(j + i₀.val) % m, Nat.mod_lt _ C.hm⟩ = C.x i
    exact congrArg C.x (Fin.ext hmod)
  have hbound := hchain j hj
  rw [hDj, hDx0] at hbound
  have h1_le_2 : 1 ≤ 2 ^ P j := Nat.one_le_two_pow
  have h3_le : 3 ^ P j ≤ 3 ^ C.K := Nat.pow_le_pow_right (by omega) (hP_le_K j (le_of_lt hj))
  calc
    C.x i + 1 ≤ 2 ^ P j * (C.x i + 1) := Nat.le_mul_of_pos_left _ h1_le_2
    _ ≤ 3 ^ P j * (C.x i₀ + 1) := hbound
    _ ≤ 3 ^ C.K * (C.x i₀ + 1) := Nat.mul_le_mul_right _ h3_le

/-- **Unconditional Effective Bound on Every Cycle Element (All `m ≥ 1`)**:
every Collatz `m`-cycle `C : MCycle m` and every `i : Fin m` satisfies `C.x i ≤ mCycleMaxX m`. -/
theorem mCycle_x_le_maxX {m : ℕ} (C : MCycle m) (i : Fin m) : C.x i ≤ mCycleMaxX m := by
  rcases C.exists_min with ⟨i₀, hmin⟩
  have hK := mCycle_K_le_maxK C
  have hxmin := mCycle_xmin_add_one_le C hmin
  have hxi := mCycle_x_le_three_pow_K_mul_min C i₀ i
  have h3pos : 1 ≤ 3 ^ C.K := Nat.one_le_pow _ 3 (by omega)
  have hle1 : C.x i + 1 ≤ 2 * m * 3 ^ (2 * C.K) := by
    calc
      C.x i + 1 ≤ 3 ^ C.K * (C.x i₀ + 1) := hxi
      _ ≤ 3 ^ C.K * (m * 3 ^ C.K + m) := Nat.mul_le_mul_left _ hxmin
      _ ≤ 3 ^ C.K * (m * 3 ^ C.K + m * 3 ^ C.K) := by
          apply Nat.mul_le_mul_left
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right m h3pos) _
      _ = 2 * m * (3 ^ C.K * 3 ^ C.K) := by ring
      _ = 2 * m * 3 ^ (2 * C.K) := by rw [← pow_add, ← two_mul]
  have hle2 : 2 * m * 3 ^ (2 * C.K) ≤ mCycleMaxX m := by
    unfold mCycleMaxX
    exact Nat.mul_le_mul_left (2 * m) (Nat.pow_le_pow_right (by omega) (by omega))
  omega

/-- **Unconditional Effective Bounds for Nontrivial Simons–de Weger `m`-Cycles (All `m ≥ 1`)**:
every nontrivial `C : MCycle m` (`1 < C.x 0`) satisfies
`C.K ≤ mCycleMaxK m`, `C.S ≤ 2 * mCycleMaxK m`, and `∀ i, C.x i ≤ mCycleMaxX m`. -/
theorem mCycle_K_effective_bound {m : ℕ} (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) :
    C.K ≤ mCycleMaxK m ∧ C.S ≤ 2 * mCycleMaxK m ∧ ∀ i : Fin m, C.x i ≤ mCycleMaxX m := by
  have hK := mCycle_K_le_maxK C
  have hS := mCycle_S_lt_two_mul_K C hnt
  exact ⟨hK, by omega, fun i => mCycle_x_le_maxX C i⟩

end EffectiveBounds

/-!
## 2. Unconditional Finiteness of All `m`-Cycles (`∀ m ≥ 1`)
-/

section FinitenessTheorems

/-- **Unconditional Finiteness of Nontrivial Simons–de Weger `m`-Cycles (Every `m ≥ 1`)**:
for every `m : ℕ`, the set of starting elements `C.x 0` of nontrivial `m`-cycles is finite. -/
theorem nontrivial_mCycle_set_finite (m : ℕ) :
    Set.Finite {n : ℕ | ∃ C : MCycle m, 1 < C.x ⟨0, C.hm⟩ ∧ C.x ⟨0, C.hm⟩ = n} := by
  refine (Set.finite_Iic (mCycleMaxX m)).subset ?_
  rintro n ⟨C, _, rfl⟩
  exact mCycle_x_le_maxX C ⟨0, C.hm⟩

/-- **Unconditional Finiteness of All Simons–de Weger `m`-Cycles (Every `m`)**:
for every `m : ℕ`, the set of starting elements `C.x 0` of all `m`-cycles is finite. -/
theorem mCycle_set_finite (m : ℕ) :
    Set.Finite {n : ℕ | ∃ C : MCycle m, C.x ⟨0, C.hm⟩ = n} := by
  refine (Set.finite_Iic (mCycleMaxX m)).subset ?_
  rintro n ⟨C, rfl⟩
  exact mCycle_x_le_maxX C ⟨0, C.hm⟩

/-- **Unconditional Finiteness of Full Nontrivial `m`-Cycle Parameter Tuples (Every `m`)**:
for every `m : ℕ`, there are only finitely many parameter tuples `(C.k, C.ℓ, C.h, C.x)` arising
from nontrivial Collatz `m`-cycles. -/
theorem nontrivial_mCycle_tuples_finite (m : ℕ) :
    Set.Finite {t : (Fin m → ℕ) × (Fin m → ℕ) × (Fin m → ℕ) × (Fin m → ℕ) |
      ∃ C : MCycle m, 1 < C.x ⟨0, C.hm⟩ ∧ t = (C.k, C.ℓ, C.h, C.x)} := by
  let S_k : Set (Fin m → ℕ) := Set.univ.pi (fun _ => Set.Iic (mCycleMaxK m))
  let S_ℓ : Set (Fin m → ℕ) := Set.univ.pi (fun _ => Set.Iic (2 * mCycleMaxK m))
  let S_h : Set (Fin m → ℕ) := Set.univ.pi (fun _ => Set.Iic (mCycleMaxX m + 1))
  let S_x : Set (Fin m → ℕ) := Set.univ.pi (fun _ => Set.Iic (mCycleMaxX m))
  have hfin : (S_k ×ˢ S_ℓ ×ˢ S_h ×ˢ S_x).Finite :=
    (Set.Finite.pi (fun _ => Set.finite_Iic _)).prod
      ((Set.Finite.pi (fun _ => Set.finite_Iic _)).prod
        ((Set.Finite.pi (fun _ => Set.finite_Iic _)).prod
          (Set.Finite.pi (fun _ => Set.finite_Iic _))))
  refine hfin.subset ?_
  rintro t ⟨C, hnt, rfl⟩
  rcases mCycle_K_effective_bound C hnt with ⟨hK, hS, hx⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i _
    have hki : C.k i ≤ C.K := by
      unfold MCycle.K
      exact Finset.single_le_sum (f := C.k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact le_trans hki hK
  · intro i _
    have hℓi : C.ℓ i ≤ C.S := by
      unfold MCycle.S
      have h1 : C.ℓ i ≤ ∑ j : Fin m, C.ℓ j :=
        Finset.single_le_sum (f := C.ℓ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact le_trans hℓi hS
  · intro i _
    have hhi : C.h i ≤ C.x i + 1 := by
      have h1 := C.hx_eq i
      have h2 : 1 ≤ 2 ^ C.k i := Nat.one_le_two_pow
      have h3 : C.h i ≤ C.h i * 2 ^ C.k i := Nat.le_mul_of_pos_right _ h2
      omega
    exact le_trans hhi (Nat.add_le_add_right (hx i) 1)
  · intro i _
    exact hx i

end FinitenessTheorems

end
