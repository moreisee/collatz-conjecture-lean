module

public import Collatz.Density
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Generalized `d`-Branch Matthews–Watts (1984/1985) Collatz Maps on `ℤ`

This standalone module develops the complete unconditional theory of generalized `d`-branch
Matthews–Watts Collatz-type maps on `ℤ`, using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`) and pure finite-sum elementary methods:

1. **Pillar 1 — Generalized `d`-Branch `MatthewsWattsMap` Structure & Exact Affine Theory**:
   - `MatthewsWattsMap` (`d ≥ 2`, nonzero slopes `m : Fin d → ℤ`, offsets `r : Fin d → ℤ`,
     congruence `(m i * i - r i) % d = 0`), `IsCoprime`, `IsContractive`, `IsExpansive`.
   - Exact Euclidean branch selector `mwBranch`, step `mwStep`, iterate `mwIter`, branch word
     `mwWord`, product slope `mwProd`, additive constant `mwConst`, exact `k`-step affine
     identity `mwIter_affine`, and explicit additive error bound `mwConst_natAbs_le`.
2. **Pillar 2 — Universal `d`-Adic Parity-Word Bijection & No-Coprime-Critical Dichotomy**:
   - `mwIter_add_pow`, `mwWord_eq_iff_mod_pow`, `mwWord_bijective_mod_pow`, and `mwWordEquiv`
     generalizing Terras (1976) from `d = 2` to ALL `d ≥ 2`.
   - `mw_no_coprime_critical` (`∏ |m_i| ≠ d^d`) and `mw_coprime_dichotomy` proving every
     coprime Matthews–Watts map is strictly either Contractive or Expansive.
3. **Pillar 3 — Unconditional Power-Saving Contractive/Expansive Phase-Transition Dichotomy**:
   - Elementary finite-sum exponential Chernoff bounds (`mw_chernoff_contractive`,
     `mw_chernoff_expansive`) with elementary quadratic exponential bounds and zero calculus.
   - `mw_contractive_stoppingTime_power_saving` (`O(X^{1 - δ})` exceptions failing to drop below
     `n^{1 - η}` within `⌊c₀ log X⌋` steps) and `mw_contractive_stoppingTime_natDensityOne`.
   - `mw_expansive_growth_power_saving` (`O(X^{1 - δ})` exceptions failing to grow to
     `n^{1 + η}` at `⌊c₀ log X⌋` steps) and `mw_expansive_growth_natDensityOne`.
4. **Pillar 4 — Exact `ZMod N` Markov Chain & Stationary Measure Theory (`gcd(d, N) = 1`)**:
   - Exact branch map `mwModBranchStep`, backward Markov operator `mwMarkovOp`, forward
     transfer operator `mwTransferOp`, exact adjointness `mwMarkovOp_adjoint`, CRT arithmetic
     bridge `mwMarkovOp_eq_avg_lifts`, and doubly-stochastic uniform stationarity
     `mwMarkovOp_doubly_stochastic` when `∀ i, gcd(m_i, N) = 1`.
   - Exact certified non-uniform stationary distributions when `∃ i, gcd(m_i, N) > 1`.
5. **Pillar 5 — Exact Cycle Denominator Identity & Concrete Classic Instantiations**:
   - `mw_cycle_equation`, `mw_cycle_rational_formula`, `mw_coprime_cycle_denom_ne_zero`,
     `mw_coprime_cycle_word_inj`, and `mw_coprime_periodic_finite` (`≤ d^k` periodic points).
   - Complete certified instances: `collatzMW`, `fiveNPlusOneMW`, `matthewsWattsContractive3`,
     `matthewsWattsExpansive3`, `matthewsWattsExpansive3Skew`, and `matthewsLupei3`.
-/

@[expose] public section

open scoped BigOperators

/-!
## Pillar 1: Generalized `d`-Branch Matthews–Watts Map Structure & Exact Affine Formula
-/

section Pillar1Structure

/-- A generalized `d`-branch Matthews–Watts (1984/1985) Collatz-type map on `ℤ`:
for `x ≡ i (mod d)`, `mwStep M x = (M.m i * x - M.r i) / d`. -/
structure MatthewsWattsMap where
  /-- Modulus / number of residue branches (`d ≥ 2`). -/
  d : ℕ
  /-- Non-degeneracy: at least two branches. -/
  hd : 2 ≤ d
  /-- Nonzero integer multipliers on each residue branch `i : Fin d`. -/
  m : Fin d → ℤ
  /-- Every multiplier is nonzero. -/
  hm_ne : ∀ i : Fin d, m i ≠ 0
  /-- Integer subtractive offsets on each residue branch `i : Fin d`. -/
  r : Fin d → ℤ
  /-- Exact divisibility congruence: `m i * i ≡ r i (mod d)` for every branch `i`. -/
  hcong : ∀ i : Fin d, (m i * (i.val : ℤ) - r i) % (d : ℤ) = 0

/-- Coprimality predicate: every branch multiplier `m i` is coprime to the modulus `d`. -/
def MatthewsWattsMap.IsCoprime (M : MatthewsWattsMap) : Prop :=
  ∀ i : Fin M.d, Int.gcd (M.m i) (M.d : ℤ) = 1

/-- Contractive regime: geometric mean of `|m_i| / d` is strictly less than `1`,
i.e., `∏ |m_i| < d^d`. -/
def MatthewsWattsMap.IsContractive (M : MatthewsWattsMap) : Prop :=
  ∏ i : Fin M.d, (M.m i).natAbs < M.d ^ M.d

/-- Expansive regime: geometric mean of `|m_i| / d` is strictly greater than `1`,
i.e., `∏ |m_i| > d^d`. -/
def MatthewsWattsMap.IsExpansive (M : MatthewsWattsMap) : Prop :=
  M.d ^ M.d < ∏ i : Fin M.d, (M.m i).natAbs

theorem MatthewsWattsMap.d_pos (M : MatthewsWattsMap) : 0 < M.d := by
  have := M.hd; omega

theorem MatthewsWattsMap.d_int_pos (M : MatthewsWattsMap) : (0 : ℤ) < (M.d : ℤ) := by
  exact_mod_cast M.d_pos

theorem MatthewsWattsMap.d_real_pos (M : MatthewsWattsMap) : (0 : ℝ) < (M.d : ℝ) := by
  exact_mod_cast M.d_pos

theorem MatthewsWattsMap.coprime_natAbs (M : MatthewsWattsMap) (hcop : M.IsCoprime)
    (i : Fin M.d) : Nat.Coprime (M.m i).natAbs M.d := by
  have h := hcop i
  rw [Int.gcd_eq_natAbs] at h
  simpa [Nat.Coprime] using h

/-- Residue branch `x mod d` as an element of `Fin M.d`. -/
def mwBranch (M : MatthewsWattsMap) (x : ℤ) : Fin M.d :=
  ⟨(x % (M.d : ℤ)).toNat, by
    have hd : (0 : ℤ) < (M.d : ℤ) := M.d_int_pos
    have h0 : 0 ≤ x % (M.d : ℤ) := Int.emod_nonneg x (ne_of_gt hd)
    have hlt : x % (M.d : ℤ) < (M.d : ℤ) := Int.emod_lt_of_pos x hd
    omega⟩

theorem mwBranch_val_int (M : MatthewsWattsMap) (x : ℤ) :
    ((mwBranch M x).val : ℤ) = x % (M.d : ℤ) := by
  have h0 : 0 ≤ x % (M.d : ℤ) := Int.emod_nonneg x (ne_of_gt M.d_int_pos)
  simp [mwBranch, Int.toNat_of_nonneg h0]

theorem mwBranch_eq_iff (M : MatthewsWattsMap) (x y : ℤ) :
    mwBranch M x = mwBranch M y ↔ x % (M.d : ℤ) = y % (M.d : ℤ) := by
  constructor
  · intro h
    have hv : ((mwBranch M x).val : ℤ) = ((mwBranch M y).val : ℤ) := by
      exact_mod_cast congrArg Fin.val h
    rwa [mwBranch_val_int, mwBranch_val_int] at hv
  · intro h
    ext
    have h0x : 0 ≤ x % (M.d : ℤ) := Int.emod_nonneg x (ne_of_gt M.d_int_pos)
    have h0y : 0 ≤ y % (M.d : ℤ) := Int.emod_nonneg y (ne_of_gt M.d_int_pos)
    simp [mwBranch, h]

theorem mwBranch_add_mul_d (M : MatthewsWattsMap) (x t : ℤ) :
    mwBranch M (x + t * (M.d : ℤ)) = mwBranch M x := by
  rw [mwBranch_eq_iff]
  exact Int.add_mul_emod_self_right x t (M.d : ℤ)

/-- One step of the Matthews–Watts map `M` on `ℤ`:
`(M.m i * x - M.r i) / M.d` where `i = mwBranch M x`. -/
def mwStep (M : MatthewsWattsMap) (x : ℤ) : ℤ :=
  let i := mwBranch M x
  (M.m i * x - M.r i) / (M.d : ℤ)

theorem mwStep_mod_zero (M : MatthewsWattsMap) (x : ℤ) :
    (M.m (mwBranch M x) * x - M.r (mwBranch M x)) % (M.d : ℤ) = 0 := by
  set i := mwBranch M x
  have hdiv : x = (M.d : ℤ) * (x / (M.d : ℤ)) + (i.val : ℤ) := by
    rw [mwBranch_val_int]
    linarith [Int.emod_add_mul_ediv x (M.d : ℤ)]
  have hrew : M.m i * x - M.r i =
      (M.m i * (i.val : ℤ) - M.r i) + (M.m i * (x / (M.d : ℤ))) * (M.d : ℤ) := by
    conv_lhs => rw [hdiv]
    ring
  rw [hrew, Int.add_mul_emod_self_right]
  exact M.hcong i

theorem mwStep_dvd (M : MatthewsWattsMap) (x : ℤ) :
    (M.d : ℤ) ∣ M.m (mwBranch M x) * x - M.r (mwBranch M x) :=
  Int.dvd_of_emod_eq_zero (mwStep_mod_zero M x)

/-- Fundamental exact 1-step affine identity:
`d * mwStep M x = m(x mod d) * x - r(x mod d)`. -/
theorem mwStep_mul_d (M : MatthewsWattsMap) (x : ℤ) :
    (M.d : ℤ) * mwStep M x = M.m (mwBranch M x) * x - M.r (mwBranch M x) := by
  unfold mwStep
  exact Int.mul_ediv_cancel' (mwStep_dvd M x)

theorem mwStep_add_mul_d (M : MatthewsWattsMap) (x t : ℤ) :
    mwStep M (x + t * (M.d : ℤ)) = mwStep M x + t * M.m (mwBranch M x) := by
  have hd_ne : (M.d : ℤ) ≠ 0 := ne_of_gt M.d_int_pos
  apply Int.eq_of_mul_eq_mul_left hd_ne
  rw [mwStep_mul_d, mwBranch_add_mul_d, mul_add (M.d : ℤ), mwStep_mul_d]
  ring

/-- The `k`-th iterate of `mwStep M` starting at `x : ℤ`. -/
def mwIter (M : MatthewsWattsMap) (k : ℕ) (x : ℤ) : ℤ :=
  (mwStep M)^[k] x

theorem mwIter_zero (M : MatthewsWattsMap) (x : ℤ) : mwIter M 0 x = x := rfl

theorem mwIter_succ (M : MatthewsWattsMap) (k : ℕ) (x : ℤ) :
    mwIter M (k + 1) x = mwIter M k (mwStep M x) := by
  simp [mwIter, Function.iterate_succ_apply]

theorem mwIter_succ_right (M : MatthewsWattsMap) (k : ℕ) (x : ℤ) :
    mwIter M (k + 1) x = mwStep M (mwIter M k x) := by
  simp [mwIter, Function.iterate_succ_apply']

theorem mwIter_add (M : MatthewsWattsMap) (j k : ℕ) (x : ℤ) :
    mwIter M (j + k) x = mwIter M j (mwIter M k x) := by
  simp [mwIter, Function.iterate_add_apply]

/-- The `k`-step branch word `j ↦ mwBranch M (mwIter M j x) : Fin k → Fin M.d`. -/
def mwWord (M : MatthewsWattsMap) (k : ℕ) (x : ℤ) : Fin k → Fin M.d :=
  fun j => mwBranch M (mwIter M j.val x)

/-- Product of branch multipliers along a `k`-step word `w`. -/
def mwProd (M : MatthewsWattsMap) {k : ℕ} (w : Fin k → Fin M.d) : ℤ :=
  ∏ j : Fin k, M.m (w j)

/-- Exact additive numerator constant along a `k`-step word `w`, satisfying
`d^k * mwIter M k x = mwProd M (mwWord M k x) * x + mwConst M (mwWord M k x)`. -/
def mwConst (M : MatthewsWattsMap) {k : ℕ} (w : Fin k → Fin M.d) : ℤ :=
  - ∑ j : Fin k, M.r (w j) * (M.d : ℤ) ^ j.val *
      ∏ l ∈ Finset.univ.filter (fun l : Fin k => j < l), M.m (w l)

theorem mwProd_ne_zero (M : MatthewsWattsMap) {k : ℕ} (w : Fin k → Fin M.d) :
    mwProd M w ≠ 0 := by
  unfold mwProd
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => M.hm_ne (w j))

private theorem int_natAbs_prod {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    (∏ a ∈ s, f a).natAbs = ∏ a ∈ s, (f a).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

private theorem int_natAbs_sum_le {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    (∑ a ∈ s, f a).natAbs ≤ ∑ a ∈ s, (f a).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private theorem nat_coprime_prod_left {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (n : ℕ) (h : ∀ a ∈ s, Nat.Coprime (f a) n) :
    Nat.Coprime (∏ a ∈ s, f a) n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_left
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem mwProd_natAbs (M : MatthewsWattsMap) {k : ℕ} (w : Fin k → Fin M.d) :
    (mwProd M w).natAbs = ∏ j : Fin k, (M.m (w j)).natAbs :=
  int_natAbs_prod Finset.univ (fun j => M.m (w j))

theorem mwProd_coprime (M : MatthewsWattsMap) (hcop : M.IsCoprime)
    {k : ℕ} (w : Fin k → Fin M.d) :
    Nat.Coprime (mwProd M w).natAbs (M.d ^ k) := by
  rw [mwProd_natAbs]
  apply Nat.Coprime.pow_right
  exact nat_coprime_prod_left Finset.univ _ M.d (fun j _ => M.coprime_natAbs hcop (w j))

theorem mwProd_succ_right (M : MatthewsWattsMap) (k : ℕ) (x : ℤ) :
    mwProd M (mwWord M (k + 1) x) =
      mwProd M (mwWord M k x) * M.m (mwBranch M (mwIter M k x)) := by
  unfold mwProd mwWord
  rw [Fin.prod_univ_castSucc]
  rfl

theorem mwProd_succ_left (M : MatthewsWattsMap) (k : ℕ) (x : ℤ) :
    mwProd M (mwWord M (k + 1) x) =
      M.m (mwBranch M x) * mwProd M (mwWord M k (mwStep M x)) := by
  unfold mwProd mwWord
  rw [Fin.prod_univ_succ]
  rfl

theorem mwConst_zero (M : MatthewsWattsMap) (w : Fin 0 → Fin M.d) :
    mwConst M w = 0 := by
  simp [mwConst]

private theorem prod_filter_gt_castSucc (M : MatthewsWattsMap) (k : ℕ) (x : ℤ)
    (j : Fin k) :
    (∏ l ∈ Finset.univ.filter (fun l : Fin (k + 1) => j.castSucc < l),
        M.m (mwWord M (k + 1) x l)) =
      (∏ l ∈ Finset.univ.filter (fun l : Fin k => j < l),
        M.m (mwWord M k x l)) * M.m (mwBranch M (mwIter M k x)) := by
  have hdisj :
      Finset.univ.filter (fun l : Fin (k + 1) => j.castSucc < l) =
        insert (Fin.last k)
          ((Finset.univ.filter (fun l : Fin k => j < l)).map Fin.castSuccEmb) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, Fin.castSuccEmb_apply]
    refine Fin.lastCases ?_ ?_ l
    · simp only [true_or, iff_true]
      exact Fin.castSucc_lt_last j
    · intro i
      simp only [Fin.castSucc_ne_last, false_or, Fin.castSucc_lt_castSucc_iff]
      constructor
      · intro hlt
        exact ⟨i, hlt, rfl⟩
      · rintro ⟨a, ha, hEq⟩
        have ha' : a = i := Fin.castSucc_inj.mp hEq
        rwa [← ha']
  have hnotmem : Fin.last k ∉
      (Finset.univ.filter (fun l : Fin k => j < l)).map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  rw [hdisj, Finset.prod_insert hnotmem, Finset.prod_map, mul_comm]
  rfl

theorem mwConst_succ_right (M : MatthewsWattsMap) (k : ℕ) (x : ℤ) :
    mwConst M (mwWord M (k + 1) x) =
      M.m (mwBranch M (mwIter M k x)) * mwConst M (mwWord M k x) -
        (M.d : ℤ) ^ k * M.r (mwBranch M (mwIter M k x)) := by
  unfold mwConst
  rw [Fin.sum_univ_castSucc]
  have hlast_empty :
      Finset.univ.filter (fun l : Fin (k + 1) => Fin.last k < l) = ∅ := by
    ext l
    simp [not_lt.mpr (Fin.le_last l)]
  rw [hlast_empty, Finset.prod_empty, mul_one]
  have hsum :
      (∑ j : Fin k, M.r (mwWord M (k + 1) x j.castSucc) * (M.d : ℤ) ^ j.castSucc.val *
          ∏ l ∈ Finset.univ.filter (fun l : Fin (k + 1) => j.castSucc < l),
            M.m (mwWord M (k + 1) x l)) =
        M.m (mwBranch M (mwIter M k x)) *
          ∑ j : Fin k, M.r (mwWord M k x j) * (M.d : ℤ) ^ j.val *
            ∏ l ∈ Finset.univ.filter (fun l : Fin k => j < l), M.m (mwWord M k x l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [prod_filter_gt_castSucc]
    simp only [Fin.val_castSucc, mwWord]
    ring
  rw [hsum]
  simp only [Fin.val_last, mwWord]
  ring

/-- Exact `k`-step affine formula for any Matthews–Watts map:
`d^k * mwIter M k x = mwProd M (mwWord M k x) * x + mwConst M (mwWord M k x)`. -/
theorem mwIter_affine (M : MatthewsWattsMap) (k : ℕ) (x : ℤ) :
    (M.d : ℤ) ^ k * mwIter M k x =
      mwProd M (mwWord M k x) * x + mwConst M (mwWord M k x) := by
  induction k with
  | zero =>
    simp [mwIter_zero, mwProd, mwConst_zero]
  | succ k ih =>
    rw [mwIter_succ_right, mwProd_succ_right, mwConst_succ_right]
    have hstep := mwStep_mul_d M (mwIter M k x)
    calc
      (M.d : ℤ) ^ (k + 1) * mwStep M (mwIter M k x)
          = (M.d : ℤ) ^ k * ((M.d : ℤ) * mwStep M (mwIter M k x)) := by ring
      _ = (M.d : ℤ) ^ k *
            (M.m (mwBranch M (mwIter M k x)) * mwIter M k x -
              M.r (mwBranch M (mwIter M k x))) := by rw [hstep]
      _ = M.m (mwBranch M (mwIter M k x)) * ((M.d : ℤ) ^ k * mwIter M k x) -
            (M.d : ℤ) ^ k * M.r (mwBranch M (mwIter M k x)) := by ring
      _ = M.m (mwBranch M (mwIter M k x)) *
            (mwProd M (mwWord M k x) * x + mwConst M (mwWord M k x)) -
            (M.d : ℤ) ^ k * M.r (mwBranch M (mwIter M k x)) := by rw [ih]
      _ = mwProd M (mwWord M k x) * M.m (mwBranch M (mwIter M k x)) * x +
            (M.m (mwBranch M (mwIter M k x)) * mwConst M (mwWord M k x) -
              (M.d : ℤ) ^ k * M.r (mwBranch M (mwIter M k x))) := by ring

/-- Maximum absolute value among the branch multipliers `|M.m i|`. -/
def MatthewsWattsMap.maxAbsM (M : MatthewsWattsMap) : ℕ :=
  Finset.univ.sup (fun i : Fin M.d => (M.m i).natAbs)

/-- Maximum absolute value among the branch offsets `|M.r i|`. -/
def MatthewsWattsMap.maxAbsR (M : MatthewsWattsMap) : ℕ :=
  Finset.univ.sup (fun i : Fin M.d => (M.r i).natAbs)

/-- Uniform upper scale `max M.d M.maxAbsM` (always `≥ 2`). -/
def MatthewsWattsMap.maxScale (M : MatthewsWattsMap) : ℕ :=
  max M.d M.maxAbsM

theorem MatthewsWattsMap.natAbs_m_le_maxAbsM (M : MatthewsWattsMap) (i : Fin M.d) :
    (M.m i).natAbs ≤ M.maxAbsM :=
  Finset.le_sup (f := fun j : Fin M.d => (M.m j).natAbs) (Finset.mem_univ i)

theorem MatthewsWattsMap.natAbs_r_le_maxAbsR (M : MatthewsWattsMap) (i : Fin M.d) :
    (M.r i).natAbs ≤ M.maxAbsR :=
  Finset.le_sup (f := fun j : Fin M.d => (M.r j).natAbs) (Finset.mem_univ i)

theorem MatthewsWattsMap.one_le_maxAbsM (M : MatthewsWattsMap) : 1 ≤ M.maxAbsM := by
  let i0 : Fin M.d := ⟨0, M.d_pos⟩
  have hne : (M.m i0).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (M.hm_ne i0)
  have hle := M.natAbs_m_le_maxAbsM i0
  omega

theorem MatthewsWattsMap.two_le_maxScale (M : MatthewsWattsMap) : 2 ≤ M.maxScale := by
  exact le_trans M.hd (le_max_left _ _)

private theorem card_filter_gt_add_val_le {k : ℕ} (j : Fin k) :
    j.val + (Finset.univ.filter (fun l : Fin k => j < l)).card ≤ k := by
  have hle :
      (Finset.univ.filter (fun l : Fin k => j < l)).card ≤
        (Finset.Ioi j).card := by
    apply Finset.card_le_card
    intro l hl
    simpa [Finset.mem_Ioi] using hl
  have hIoi : (Finset.Ioi j).card = k - 1 - j.val := by
    rw [Fin.card_Ioi]
  omega

/-- Explicit universal bound on the additive error constant `|mwConst M w|`. -/
theorem mwConst_natAbs_le (M : MatthewsWattsMap) {k : ℕ} (w : Fin k → Fin M.d) :
    (mwConst M w).natAbs ≤ k * M.maxAbsR * M.maxScale ^ k := by
  unfold mwConst
  rw [Int.natAbs_neg]
  calc
    (∑ j : Fin k, M.r (w j) * (M.d : ℤ) ^ j.val *
        ∏ l ∈ Finset.univ.filter (fun l : Fin k => j < l), M.m (w l)).natAbs
        ≤ ∑ j : Fin k,
            (M.r (w j) * (M.d : ℤ) ^ j.val *
              ∏ l ∈ Finset.univ.filter (fun l : Fin k => j < l), M.m (w l)).natAbs := by
          exact int_natAbs_sum_le _ _
    _ ≤ ∑ _j : Fin k, M.maxAbsR * M.maxScale ^ k := by
          apply Finset.sum_le_sum
          intro j _
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          have hprod :
              (∏ l ∈ Finset.univ.filter (fun l : Fin k => j < l), M.m (w l)).natAbs ≤
                M.maxScale ^ (Finset.univ.filter (fun l : Fin k => j < l)).card := by
            rw [int_natAbs_prod]
            calc
              ∏ l ∈ Finset.univ.filter (fun l : Fin k => j < l), (M.m (w l)).natAbs
                  ≤ ∏ _l ∈ Finset.univ.filter (fun l : Fin k => j < l), M.maxScale :=
                Finset.prod_le_prod (fun l _ =>
                  le_trans (M.natAbs_m_le_maxAbsM (w l)) (le_max_right _ _))
              _ = M.maxScale ^ (Finset.univ.filter (fun l : Fin k => j < l)).card := by
                    rw [Finset.prod_const]
          have hr : (M.r (w j)).natAbs ≤ M.maxAbsR := M.natAbs_r_le_maxAbsR (w j)
          have hd : M.d ^ j.val ≤ M.maxScale ^ j.val :=
            Nat.pow_le_pow_left (le_max_left _ _) _
          have hexp :
              M.maxScale ^ j.val *
                  M.maxScale ^ (Finset.univ.filter (fun l : Fin k => j < l)).card ≤
                M.maxScale ^ k := by
            rw [← pow_add]
            exact Nat.pow_le_pow_right (by have := M.two_le_maxScale; omega)
              (card_filter_gt_add_val_le j)
          calc
            (M.r (w j)).natAbs * M.d ^ j.val *
                (∏ l ∈ Finset.univ.filter (fun l : Fin k => j < l), M.m (w l)).natAbs
                ≤ M.maxAbsR * M.maxScale ^ j.val *
                    M.maxScale ^ (Finset.univ.filter (fun l : Fin k => j < l)).card := by
                  gcongr
            _ = M.maxAbsR * (M.maxScale ^ j.val *
                    M.maxScale ^ (Finset.univ.filter (fun l : Fin k => j < l)).card) := by
                  ring
            _ ≤ M.maxAbsR * M.maxScale ^ k := by gcongr
    _ = k * M.maxAbsR * M.maxScale ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring

/-- Real-valued form of `mwConst_natAbs_le`. -/
theorem mwConst_abs_real_le (M : MatthewsWattsMap) {k : ℕ} (w : Fin k → Fin M.d) :
    |(mwConst M w : ℝ)| ≤ (k : ℝ) * (M.maxAbsR : ℝ) * (M.maxScale : ℝ) ^ k := by
  have h1 : |(mwConst M w : ℝ)| = ((mwConst M w).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h1]
  exact_mod_cast mwConst_natAbs_le M w

end Pillar1Structure

/-!
## Pillar 2: Universal `d`-Adic Parity-Word Bijection & No-Coprime-Critical Dichotomy
-/

section Pillar2BijectionAndDichotomy

/-- Shift invariance of the `k`-step branch word and exact affine shift of the `k`-th iterate
under `x ↦ x + t * d^k` (holds for ALL Matthews–Watts maps, even without coprimality). -/
theorem mwIter_add_pow (M : MatthewsWattsMap) (k : ℕ) (x t : ℤ) :
    mwWord M k (x + t * (M.d : ℤ) ^ k) = mwWord M k x ∧
      mwIter M k (x + t * (M.d : ℤ) ^ k) =
        mwIter M k x + t * mwProd M (mwWord M k x) := by
  induction k generalizing x t with
  | zero =>
    constructor
    · ext j; exact Fin.elim0 j
    · simp [mwIter_zero, mwProd]
  | succ k ih =>
    have hstep_shift :
        mwStep M (x + t * (M.d : ℤ) ^ (k + 1)) =
          mwStep M x + (t * M.m (mwBranch M x)) * (M.d : ℤ) ^ k := by
      have hrew : x + t * (M.d : ℤ) ^ (k + 1) =
          x + (t * (M.d : ℤ) ^ k) * (M.d : ℤ) := by ring
      rw [hrew, mwStep_add_mul_d]
      ring
    have hbranch0 : mwBranch M (x + t * (M.d : ℤ) ^ (k + 1)) = mwBranch M x := by
      have hrew : x + t * (M.d : ℤ) ^ (k + 1) =
          x + (t * (M.d : ℤ) ^ k) * (M.d : ℤ) := by ring
      rw [hrew, mwBranch_add_mul_d]
    obtain ⟨hw_ih, hiter_ih⟩ := ih (mwStep M x) (t * M.m (mwBranch M x))
    constructor
    · ext j
      refine Fin.cases ?_ ?_ j
      · simpa [mwWord, mwIter_zero] using congrArg Fin.val hbranch0
      · intro j'
        have h1 : mwWord M (k + 1) (x + t * (M.d : ℤ) ^ (k + 1)) j'.succ =
            mwWord M k (mwStep M x + (t * M.m (mwBranch M x)) * (M.d : ℤ) ^ k) j' := by
          simp [mwWord, mwIter_succ, hstep_shift]
        have h2 : mwWord M (k + 1) x j'.succ = mwWord M k (mwStep M x) j' := by
          simp [mwWord, mwIter_succ]
        rw [h1, h2, hw_ih]
    · rw [mwIter_succ, hstep_shift, hiter_ih, mwIter_succ, mwProd_succ_left]
      ring

/-- Generalized Terras congruence theorem: for any coprime `d`-branch Matthews–Watts map `M`,
two integers have the same `k`-step branch word if and only if they are congruent mod `d^k`. -/
theorem mwWord_eq_iff_mod_pow (M : MatthewsWattsMap) (hcop : M.IsCoprime)
    (k : ℕ) (x y : ℤ) :
    mwWord M k x = mwWord M k y ↔ x % (M.d : ℤ) ^ k = y % (M.d : ℤ) ^ k := by
  constructor
  · intro hw
    have hax := mwIter_affine M k x
    have hay := mwIter_affine M k y
    rw [hw] at hax
    have hsub :
        (M.d : ℤ) ^ k * (mwIter M k x - mwIter M k y) =
          mwProd M (mwWord M k y) * (x - y) := by
      linarith
    have hdvd_nat : M.d ^ k ∣ (mwProd M (mwWord M k y)).natAbs * (x - y).natAbs := by
      refine ⟨(mwIter M k x - mwIter M k y).natAbs, ?_⟩
      have hnat := congrArg Int.natAbs hsub
      simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using hnat.symm
    have hcop_prod : Nat.Coprime (M.d ^ k) (mwProd M (mwWord M k y)).natAbs :=
      (mwProd_coprime M hcop (mwWord M k y)).symm
    have hdvd_diff_nat : M.d ^ k ∣ (x - y).natAbs :=
      hcop_prod.dvd_of_dvd_mul_left hdvd_nat
    have hdvd_diff : (M.d : ℤ) ^ k ∣ (x - y) := by
      have : ((M.d ^ k : ℕ) : ℤ) ∣ (x - y) := Int.natCast_dvd.mpr hdvd_diff_nat
      simpa using this
    exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd hdvd_diff)
  · intro hmod
    have hdvd : (M.d : ℤ) ^ k ∣ (x - y) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
    rcases hdvd with ⟨t, ht⟩
    have hx : x = y + t * (M.d : ℤ) ^ k := by linarith
    rw [hx]
    exact (mwIter_add_pow M k y t).1

/-- Universal `d`-adic Terras parity-word bijection (`d ≥ 2`): for every coprime
Matthews–Watts map `M` and every `k : ℕ`, `a ↦ mwWord M k a` is a bijection
`Fin (M.d ^ k) → (Fin k → Fin M.d)`. -/
theorem mwWord_bijective_mod_pow (M : MatthewsWattsMap) (hcop : M.IsCoprime) (k : ℕ) :
    Function.Bijective (fun a : Fin (M.d ^ k) => mwWord M k (a.val : ℤ)) := by
  have hcard : Fintype.card (Fin (M.d ^ k)) = Fintype.card (Fin k → Fin M.d) := by
    simp [Fintype.card_fin]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro a b hab
  have hmod := (mwWord_eq_iff_mod_pow M hcop k (a.val : ℤ) (b.val : ℤ)).mp hab
  have ha : (a.val : ℤ) % (M.d : ℤ) ^ k = (a.val : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast a.isLt)
  have hb : (b.val : ℤ) % (M.d : ℤ) ^ k = (b.val : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast b.isLt)
  rw [ha, hb] at hmod
  ext
  exact_mod_cast hmod

/-- Packaged `Equiv` witnessing the universal `d`-adic Terras parity-word bijection. -/
noncomputable def mwWordEquiv (M : MatthewsWattsMap) (hcop : M.IsCoprime) (k : ℕ) :
    Fin (M.d ^ k) ≃ (Fin k → Fin M.d) :=
  Equiv.ofBijective _ (mwWord_bijective_mod_pow M hcop k)

/-- No-Coprime-Critical Theorem: no coprime Matthews–Watts map can sit on the critical boundary
`∏ |m_i| = d^d`. -/
theorem mw_no_coprime_critical (M : MatthewsWattsMap) (hcop : M.IsCoprime) :
    ∏ i : Fin M.d, (M.m i).natAbs ≠ M.d ^ M.d := by
  intro heq
  have hcop_prod : Nat.Coprime (∏ i : Fin M.d, (M.m i).natAbs) M.d :=
    nat_coprime_prod_left Finset.univ _ M.d (fun i _ => M.coprime_natAbs hcop i)
  have hdvd : M.d ∣ M.d ^ M.d := dvd_pow_self M.d (ne_of_gt M.d_pos)
  rw [← heq] at hdvd
  have h1 : M.d ∣ 1 := by
    have hgcd := Nat.dvd_gcd hdvd (dvd_refl M.d)
    rwa [Nat.Coprime.gcd_eq_one hcop_prod] at hgcd
  have hle : M.d ≤ 1 := Nat.le_of_dvd (by decide) h1
  have := M.hd
  omega

/-- Strict Contractive/Expansive Dichotomy: every coprime Matthews–Watts map is strictly either
Contractive (`∏ |m_i| < d^d`) or Expansive (`∏ |m_i| > d^d`). -/
theorem mw_coprime_dichotomy (M : MatthewsWattsMap) (hcop : M.IsCoprime) :
    (M.IsContractive ∨ M.IsExpansive) ∧ ¬ (M.IsContractive ∧ M.IsExpansive) := by
  constructor
  · rcases lt_trichotomy (∏ i : Fin M.d, (M.m i).natAbs) (M.d ^ M.d) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact absurd heq (mw_no_coprime_critical M hcop)
    · exact Or.inr hgt
  · rintro ⟨hlt, hgt⟩
    exact lt_asymm hlt hgt

end Pillar2BijectionAndDichotomy

/-!
## Pillar 3: Unconditional Power-Saving Contractive/Expansive Phase-Transition Dichotomy
-/

section Pillar3PhaseTransition

open scoped Classical

/-- Elementary quadratic exponential upper bound valid for all `x ≤ 1/2`:
`exp(x) ≤ 1 + x + 2 x^2`. Proved with zero calculus from `1 - x ≤ exp(-x)`. -/
private theorem exp_le_one_add_add_two_sq {x : ℝ} (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hpos : 0 < 1 - x := by linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    calc
      (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x := by
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpoly : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by
    have hsq : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
    nlinarith
  have hle : (1 - x) * Real.exp x ≤ (1 - x) * (1 + x + 2 * x ^ 2) := le_trans hmul hpoly
  exact le_of_mul_le_mul_left hle hpos

/-- Constructive finite-sum Chernoff lemma: whenever the average of `a : Fin d → ℝ` is strictly
negative, there exists an explicit `t > 0` with `(1/d) ∑_i exp(t * a_i) < 1`. -/
private theorem exists_pos_avg_exp_lt_one {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ)
    (hneg : ∑ i : Fin d, a i < 0) :
    ∃ t : ℝ, 0 < t ∧ (1 / (d : ℝ)) * ∑ i : Fin d, Real.exp (t * a i) < 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set μ : ℝ := (1 / (d : ℝ)) * ∑ i : Fin d, a i
  have hμ : μ < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
  set B : ℝ := 1 + ∑ i : Fin d, |a i|
  have hB1 : 1 ≤ B := by
    have hsum : 0 ≤ ∑ i : Fin d, |a i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    linarith
  have hBpos : 0 < B := by linarith
  have haB : ∀ i : Fin d, |a i| ≤ B := by
    intro i
    have hle : |a i| ≤ ∑ j : Fin d, |a j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
    linarith
  set t : ℝ := min (1 / (2 * B)) ((-μ) / (4 * B ^ 2))
  have hnegμ : 0 < -μ := neg_pos.mpr hμ
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht1 : t ≤ 1 / (2 * B) := min_le_left _ _
  have ht2 : t ≤ (-μ) / (4 * B ^ 2) := min_le_right _ _
  refine ⟨t, ht_pos, ?_⟩
  have hterm : ∀ i : Fin d, Real.exp (t * a i) ≤ 1 + t * a i + 2 * t ^ 2 * B ^ 2 := by
    intro i
    have hai_le : a i ≤ B := le_trans (le_abs_self _) (haB i)
    have hta : t * a i ≤ 1 / 2 := by
      calc
        t * a i ≤ t * B := mul_le_mul_of_nonneg_left hai_le (le_of_lt ht_pos)
        _ ≤ (1 / (2 * B)) * B := mul_le_mul_of_nonneg_right ht1 (le_of_lt hBpos)
        _ = 1 / 2 := by field_simp
    have hsq : (a i) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (haB i) 2
    have hbase := exp_le_one_add_add_two_sq hta
    have hquad : 2 * (t * a i) ^ 2 ≤ 2 * t ^ 2 * B ^ 2 := by
      have : (t * a i) ^ 2 = t ^ 2 * (a i) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg t]
    linarith
  have hsum_le :
      ∑ i : Fin d, Real.exp (t * a i) ≤
        (d : ℝ) + t * (∑ i : Fin d, a i) + (d : ℝ) * (2 * t ^ 2 * B ^ 2) := by
    calc
      ∑ i : Fin d, Real.exp (t * a i)
          ≤ ∑ i : Fin d, (1 + t * a i + 2 * t ^ 2 * B ^ 2) :=
            Finset.sum_le_sum (fun i _ => hterm i)
      _ = (∑ _i : Fin d, (1 : ℝ)) + (∑ i : Fin d, t * a i) +
            ∑ _i : Fin d, (2 * t ^ 2 * B ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (d : ℝ) + t * (∑ i : Fin d, a i) + (d : ℝ) * (2 * t ^ 2 * B ^ 2) := by
            rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have havg :
      (1 / (d : ℝ)) * ∑ i : Fin d, Real.exp (t * a i) ≤ 1 + t * μ + 2 * t ^ 2 * B ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity)
    have hrhs :
        (1 / (d : ℝ)) * ((d : ℝ) + t * (∑ i : Fin d, a i) + (d : ℝ) * (2 * t ^ 2 * B ^ 2)) =
          1 + t * μ + 2 * t ^ 2 * B ^ 2 := by
      dsimp only [μ]
      field_simp
    linarith
  have h2t : 2 * t * B ^ 2 ≤ -μ / 2 := by
    have hB2pos : (0 : ℝ) < 4 * B ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right ht2 (le_of_lt hB2pos)
    have hcancel : (-μ) / (4 * B ^ 2) * (4 * B ^ 2) = -μ := by field_simp
    linarith
  have hlt : 1 + t * μ + 2 * t ^ 2 * B ^ 2 < 1 := by
    have hfactor : t * μ + 2 * t ^ 2 * B ^ 2 = t * (μ + 2 * t * B ^ 2) := by ring
    have hneg2 : μ + 2 * t * B ^ 2 < 0 := by linarith
    have hprod_neg : t * (μ + 2 * t * B ^ 2) < 0 := mul_neg_of_pos_of_neg ht_pos hneg2
    linarith
  exact lt_of_le_of_lt havg hlt

/-- Exact finite-sum factoring of product weights over all `k`-step branch words `Fin k → Fin M.d`. -/
theorem mw_word_sum_prod (M : MatthewsWattsMap) (k : ℕ) (f : Fin M.d → ℝ) :
    ∑ w : Fin k → Fin M.d, ∏ j : Fin k, f (w j) = (∑ i : Fin M.d, f i) ^ k := by
  have h := (Fintype.prod_sum (fun (_ : Fin k) (i : Fin M.d) => f i)).symm
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-- Real-analytic moment generating function `g(t) = (1/d) ∑_i (|m_i| / d)^t` of the
single-step scaling factors of `M`. -/
noncomputable def mwMGF (M : MatthewsWattsMap) (t : ℝ) : ℝ :=
  (1 / (M.d : ℝ)) * ∑ i : Fin M.d, (((M.m i).natAbs : ℝ) / (M.d : ℝ)) ^ t

theorem mwMGF_pos (M : MatthewsWattsMap) (t : ℝ) : 0 < mwMGF M t := by
  unfold mwMGF
  have hd : 0 < (M.d : ℝ) := M.d_real_pos
  apply mul_pos (by positivity)
  apply Finset.sum_pos
  · intro i _
    have hm : (0 : ℝ) < ((M.m i).natAbs : ℝ) :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (M.hm_ne i))
    exact Real.rpow_pos_of_pos (div_pos hm hd) t
  · exact ⟨⟨0, M.d_pos⟩, Finset.mem_univ _⟩

private theorem real_finset_prod_rpow {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℝ) (t : ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∏ a ∈ s, f a) ^ t = ∏ a ∈ s, (f a) ^ t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ b ∈ s, f b :=
      Finset.prod_nonneg (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    rw [Real.mul_rpow ha0 hs0, ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

theorem mw_word_sum_rpow (M : MatthewsWattsMap) (k : ℕ) (t : ℝ) :
    (1 / (M.d : ℝ) ^ k) *
        ∑ w : Fin k → Fin M.d,
          (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ t =
      (mwMGF M t) ^ k := by
  have hd : (0 : ℝ) < (M.d : ℝ) := M.d_real_pos
  have hterm : ∀ w : Fin k → Fin M.d,
      (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ t =
        ∏ j : Fin k, (((M.m (w j)).natAbs : ℝ) / (M.d : ℝ)) ^ t := by
    intro w
    have hprod_eq :
        ((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k =
          ∏ j : Fin k, (((M.m (w j)).natAbs : ℝ) / (M.d : ℝ)) := by
      rw [mwProd_natAbs, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq, real_finset_prod_rpow _ _ _ (fun j _ => by positivity)]
  simp_rw [hterm]
  rw [mw_word_sum_prod M k (fun i => (((M.m i).natAbs : ℝ) / (M.d : ℝ)) ^ t)]
  unfold mwMGF
  rw [mul_pow, one_div_pow]

/-- Exact log-drift identity: `∑_i log(|m_i| / d) = log((∏ |m_i|) / d^d)`. -/
private theorem mw_sum_log_ratio (M : MatthewsWattsMap) :
    ∑ i : Fin M.d, Real.log (((M.m i).natAbs : ℝ) / (M.d : ℝ)) =
      Real.log ((∏ i : Fin M.d, ((M.m i).natAbs : ℝ)) / (M.d : ℝ) ^ M.d) := by
  have hd : (0 : ℝ) < (M.d : ℝ) := M.d_real_pos
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin M.d)),
      (((M.m i).natAbs : ℝ) / (M.d : ℝ)) ≠ 0 := by
    intro i _
    have hm : (0 : ℝ) < ((M.m i).natAbs : ℝ) :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (M.hm_ne i))
    exact ne_of_gt (div_pos hm hd)
  rw [← Real.log_prod hne, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Chernoff exponential-tilt lemma for Contractive Matthews–Watts maps (`∏ |m_i| < d^d`):
there exist `t > 0` and `α > 0` with `mwMGF M t * exp(t * α) < 1`. -/
theorem mw_chernoff_contractive (M : MatthewsWattsMap) (hcon : M.IsContractive) :
    ∃ t > 0, ∃ α > 0, mwMGF M t * Real.exp (t * α) < 1 := by
  have hdR : (0 : ℝ) < (M.d : ℝ) := M.d_real_pos
  have hprod_lt : (∏ i : Fin M.d, ((M.m i).natAbs : ℝ)) < (M.d : ℝ) ^ M.d := by
    have h1 : ((∏ i : Fin M.d, (M.m i).natAbs : ℕ) : ℝ) < ((M.d ^ M.d : ℕ) : ℝ) := by
      exact_mod_cast hcon
    simpa [Nat.cast_prod, Nat.cast_pow] using h1
  have hprod_pos : 0 < ∏ i : Fin M.d, ((M.m i).natAbs : ℝ) :=
    Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (Int.natAbs_pos.mpr (M.hm_ne i)))
  have hratio_pos : 0 < (∏ i : Fin M.d, ((M.m i).natAbs : ℝ)) / (M.d : ℝ) ^ M.d :=
    div_pos hprod_pos (pow_pos hdR M.d)
  have hratio_lt : (∏ i : Fin M.d, ((M.m i).natAbs : ℝ)) / (M.d : ℝ) ^ M.d < 1 :=
    (div_lt_one (pow_pos hdR M.d)).mpr hprod_lt
  have hsum_neg : ∑ i : Fin M.d, Real.log (((M.m i).natAbs : ℝ) / (M.d : ℝ)) < 0 := by
    rw [mw_sum_log_ratio]
    exact Real.log_neg hratio_pos hratio_lt
  set S := ∑ i : Fin M.d, Real.log (((M.m i).natAbs : ℝ) / (M.d : ℝ))
  set α := (-S) / (2 * (M.d : ℝ))
  have hα : 0 < α := div_pos (by linarith) (by positivity)
  have hshifted_neg :
      ∑ i : Fin M.d, (Real.log (((M.m i).natAbs : ℝ) / (M.d : ℝ)) + α) < 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hmul : (M.d : ℝ) * α = -S / 2 := by
      dsimp only [α]; field_simp
    linarith
  obtain ⟨t, ht, hlt⟩ :=
    exists_pos_avg_exp_lt_one M.d_pos
      (fun i => Real.log (((M.m i).natAbs : ℝ) / (M.d : ℝ)) + α) hshifted_neg
  refine ⟨t, ht, α, hα, ?_⟩
  have heq :
      mwMGF M t * Real.exp (t * α) =
        (1 / (M.d : ℝ)) *
          ∑ i : Fin M.d,
            Real.exp (t * (Real.log (((M.m i).natAbs : ℝ) / (M.d : ℝ)) + α)) := by
    unfold mwMGF
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hrpos : 0 < ((M.m i).natAbs : ℝ) / (M.d : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (M.hm_ne i))) hdR
    rw [Real.rpow_def_of_pos hrpos, ← Real.exp_add]
    congr 1
    ring
  rwa [heq]

/-- Chernoff exponential-tilt lemma for Expansive Matthews–Watts maps (`∏ |m_i| > d^d`):
there exist `t > 0` and `α > 0` with `mwMGF M (-t) * exp(t * α) < 1`. -/
theorem mw_chernoff_expansive (M : MatthewsWattsMap) (hexp : M.IsExpansive) :
    ∃ t > 0, ∃ α > 0, mwMGF M (-t) * Real.exp (t * α) < 1 := by
  have hdR : (0 : ℝ) < (M.d : ℝ) := M.d_real_pos
  have hprod_gt : (M.d : ℝ) ^ M.d < ∏ i : Fin M.d, ((M.m i).natAbs : ℝ) := by
    have h1 : ((M.d ^ M.d : ℕ) : ℝ) < ((∏ i : Fin M.d, (M.m i).natAbs : ℕ) : ℝ) := by
      exact_mod_cast hexp
    simpa [Nat.cast_prod, Nat.cast_pow] using h1
  have hratio_gt : 1 < (∏ i : Fin M.d, ((M.m i).natAbs : ℝ)) / (M.d : ℝ) ^ M.d :=
    (one_lt_div (pow_pos hdR M.d)).mpr hprod_gt
  have hsum_pos : 0 < ∑ i : Fin M.d, Real.log (((M.m i).natAbs : ℝ) / (M.d : ℝ)) := by
    rw [mw_sum_log_ratio]
    exact Real.log_pos hratio_gt
  set S := ∑ i : Fin M.d, Real.log (((M.m i).natAbs : ℝ) / (M.d : ℝ))
  set α := S / (2 * (M.d : ℝ))
  have hα : 0 < α := div_pos hsum_pos (by positivity)
  have hshifted_neg :
      ∑ i : Fin M.d, (-Real.log (((M.m i).natAbs : ℝ) / (M.d : ℝ)) + α) < 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hmul : (M.d : ℝ) * α = S / 2 := by
      dsimp only [α]; field_simp
    linarith
  obtain ⟨t, ht, hlt⟩ :=
    exists_pos_avg_exp_lt_one M.d_pos
      (fun i => -Real.log (((M.m i).natAbs : ℝ) / (M.d : ℝ)) + α) hshifted_neg
  refine ⟨t, ht, α, hα, ?_⟩
  have heq :
      mwMGF M (-t) * Real.exp (t * α) =
        (1 / (M.d : ℝ)) *
          ∑ i : Fin M.d,
            Real.exp (t * (-Real.log (((M.m i).natAbs : ℝ) / (M.d : ℝ)) + α)) := by
    unfold mwMGF
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hrpos : 0 < ((M.m i).natAbs : ℝ) / (M.d : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (M.hm_ne i))) hdR
    rw [Real.rpow_def_of_pos hrpos, ← Real.exp_add]
    congr 1
    ring
  rwa [heq]

/-- Exponential word-tail bound in the Contractive regime via finite Markov inequality. -/
theorem mw_contractive_bad_words_card (M : MatthewsWattsMap) (k : ℕ)
    {t α : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter (fun w : Fin k → Fin M.d =>
        Real.exp (-(α * (k : ℝ))) ≤
          ((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k)).card : ℝ) ≤
      (M.d : ℝ) ^ k * (mwMGF M t * Real.exp (t * α)) ^ k := by
  have hd : (0 : ℝ) < (M.d : ℝ) := M.d_real_pos
  set B := Finset.univ.filter (fun w : Fin k → Fin M.d =>
    Real.exp (-(α * (k : ℝ))) ≤ ((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k)
  have h1 : (B.card : ℝ) ≤
      ∑ w ∈ B, (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ t *
        Real.exp (t * α * (k : ℝ)) := by
    calc
      (B.card : ℝ) = ∑ _w ∈ B, (1 : ℝ) := by simp
      _ ≤ ∑ w ∈ B, (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ t *
            Real.exp (t * α * (k : ℝ)) := by
          apply Finset.sum_le_sum
          intro w hw
          have hge : Real.exp (-(α * (k : ℝ))) ≤
              ((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k := (Finset.mem_filter.mp hw).2
          have hrpow :
              (Real.exp (-(α * (k : ℝ)))) ^ t ≤
                (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ t :=
            Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) hge (le_of_lt ht)
          have hexp_mul :
              (Real.exp (-(α * (k : ℝ)))) ^ t * Real.exp (t * α * (k : ℝ)) = 1 := by
            rw [← Real.exp_mul, ← Real.exp_add]
            have hzero : -(α * (k : ℝ)) * t + t * α * (k : ℝ) = 0 := by ring
            rw [hzero, Real.exp_zero]
          calc
            (1 : ℝ) = (Real.exp (-(α * (k : ℝ)))) ^ t * Real.exp (t * α * (k : ℝ)) :=
              hexp_mul.symm
            _ ≤ (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ t *
                  Real.exp (t * α * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hrpow (le_of_lt (Real.exp_pos _))
  have h2 :
      ∑ w ∈ B, (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ t *
          Real.exp (t * α * (k : ℝ)) ≤
        ∑ w : Fin k → Fin M.d,
          (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ t *
            Real.exp (t * α * (k : ℝ)) := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro w
    have hpos : 0 < ((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k :=
      div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (mwProd_ne_zero M w))) (pow_pos hd k)
    exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hpos t)) (le_of_lt (Real.exp_pos _))
  have h3 :
      ∑ w : Fin k → Fin M.d,
          (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ t *
            Real.exp (t * α * (k : ℝ)) =
        (M.d : ℝ) ^ k * (mwMGF M t * Real.exp (t * α)) ^ k := by
    rw [← Finset.sum_mul]
    have hmgf := mw_word_sum_rpow M k t
    have hdk_ne : (M.d : ℝ) ^ k ≠ 0 := ne_of_gt (pow_pos hd k)
    have hsum_eq :
        ∑ w : Fin k → Fin M.d, (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ t =
          (M.d : ℝ) ^ k * (mwMGF M t) ^ k := by
      have := congrArg (fun z => (M.d : ℝ) ^ k * z) hmgf
      simpa [hdk_ne, mul_assoc] using this
    rw [hsum_eq, mul_pow, ← Real.exp_nat_mul]
    have harg : (k : ℝ) * (t * α) = t * α * (k : ℝ) := by ring
    rw [harg]
    ring
  linarith

/-- Exponential word-tail bound in the Expansive regime via finite Markov inequality. -/
theorem mw_expansive_bad_words_card (M : MatthewsWattsMap) (k : ℕ)
    {t α : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter (fun w : Fin k → Fin M.d =>
        ((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k ≤
          Real.exp (α * (k : ℝ)))).card : ℝ) ≤
      (M.d : ℝ) ^ k * (mwMGF M (-t) * Real.exp (t * α)) ^ k := by
  have hd : (0 : ℝ) < (M.d : ℝ) := M.d_real_pos
  set B := Finset.univ.filter (fun w : Fin k → Fin M.d =>
    ((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k ≤ Real.exp (α * (k : ℝ)))
  have h1 : (B.card : ℝ) ≤
      ∑ w ∈ B, (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ (-t) *
        Real.exp (t * α * (k : ℝ)) := by
    calc
      (B.card : ℝ) = ∑ _w ∈ B, (1 : ℝ) := by simp
      _ ≤ ∑ w ∈ B, (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ (-t) *
            Real.exp (t * α * (k : ℝ)) := by
          apply Finset.sum_le_sum
          intro w hw
          have hle : ((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k ≤
              Real.exp (α * (k : ℝ)) := (Finset.mem_filter.mp hw).2
          have hrpos : 0 < ((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k :=
            div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (mwProd_ne_zero M w))) (pow_pos hd k)
          have hrpow :
              (Real.exp (α * (k : ℝ))) ^ (-t) ≤
                (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ (-t) := by
            rw [Real.rpow_neg (le_of_lt (Real.exp_pos _)), Real.rpow_neg (le_of_lt hrpos)]
            exact inv_anti₀ (Real.rpow_pos_of_pos hrpos t)
              (Real.rpow_le_rpow (le_of_lt hrpos) hle (le_of_lt ht))
          have hexp_mul :
              (Real.exp (α * (k : ℝ))) ^ (-t) * Real.exp (t * α * (k : ℝ)) = 1 := by
            rw [← Real.exp_mul, ← Real.exp_add]
            have hzero : α * (k : ℝ) * (-t) + t * α * (k : ℝ) = 0 := by ring
            rw [hzero, Real.exp_zero]
          calc
            (1 : ℝ) = (Real.exp (α * (k : ℝ))) ^ (-t) * Real.exp (t * α * (k : ℝ)) :=
              hexp_mul.symm
            _ ≤ (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ (-t) *
                  Real.exp (t * α * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hrpow (le_of_lt (Real.exp_pos _))
  have h2 :
      ∑ w ∈ B, (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ (-t) *
          Real.exp (t * α * (k : ℝ)) ≤
        ∑ w : Fin k → Fin M.d,
          (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ (-t) *
            Real.exp (t * α * (k : ℝ)) := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro w
    have hpos : 0 < ((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k :=
      div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (mwProd_ne_zero M w))) (pow_pos hd k)
    exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hpos (-t))) (le_of_lt (Real.exp_pos _))
  have h3 :
      ∑ w : Fin k → Fin M.d,
          (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ (-t) *
            Real.exp (t * α * (k : ℝ)) =
        (M.d : ℝ) ^ k * (mwMGF M (-t) * Real.exp (t * α)) ^ k := by
    rw [← Finset.sum_mul]
    have hmgf := mw_word_sum_rpow M k (-t)
    have hdk_ne : (M.d : ℝ) ^ k ≠ 0 := ne_of_gt (pow_pos hd k)
    have hsum_eq :
        ∑ w : Fin k → Fin M.d, (((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k) ^ (-t) =
          (M.d : ℝ) ^ k * (mwMGF M (-t)) ^ k := by
      have := congrArg (fun z => (M.d : ℝ) ^ k * z) hmgf
      simpa [hdk_ne, mul_assoc] using this
    rw [hsum_eq, mul_pow, ← Real.exp_nat_mul]
    have harg : (k : ℝ) * (t * α) = t * α * (k : ℝ) := by ring
    rw [harg]
    ring
  linarith

/-- Interval-to-words counting bound via the universal `d`-adic parity-word bijection:
for any coprime Matthews–Watts map `M` and predicate `Bad` on `k`-step branch words,
at most `(X / d^k + 1) * #{w | Bad w}` integers in `[1, X]` have a `Bad` `k`-word. -/
theorem mw_card_Icc_filter_word (M : MatthewsWattsMap) (hcop : M.IsCoprime)
    (k X : ℕ) (Bad : (Fin k → Fin M.d) → Prop) [DecidablePred Bad] :
    ((Finset.Icc 1 X).filter (fun n : ℕ => Bad (mwWord M k (n : ℤ)))).card ≤
      (X / M.d ^ k + 1) * (Finset.univ.filter Bad).card := by
  have hdk_pos : 0 < M.d ^ k := pow_pos M.d_pos k
  let e := mwWordEquiv M hcop k
  let S := (Finset.Icc 1 X).filter (fun n : ℕ => Bad (mwWord M k (n : ℤ)))
  let B := Finset.univ.filter (fun a : Fin (M.d ^ k) => Bad (e a))
  have hB_card : B.card = (Finset.univ.filter Bad).card := by
    apply Finset.card_bij (fun a _ => e a)
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    · intro a₁ _ a₂ _ h
      exact e.injective h
    · intro w hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hw).2⟩
  rw [← hB_card]
  let rem : ℕ → Fin (M.d ^ k) := fun n => ⟨n % M.d ^ k, Nat.mod_lt n hdk_pos⟩
  have hmaps : ∀ n ∈ S, rem n ∈ B := by
    intro n hn
    have hbad : Bad (mwWord M k (n : ℤ)) := (Finset.mem_filter.mp hn).2
    have hw_eq : mwWord M k (n : ℤ) = e (rem n) := by
      change mwWord M k (n : ℤ) = mwWord M k ((n % M.d ^ k : ℕ) : ℤ)
      rw [mwWord_eq_iff_mod_pow M hcop k]
      have hmod1 : (n : ℤ) % (M.d : ℤ) ^ k = ((n % M.d ^ k : ℕ) : ℤ) := by
        exact_mod_cast (rfl : n % M.d ^ k = n % M.d ^ k)
      have hmod2 : ((n % M.d ^ k : ℕ) : ℤ) % (M.d : ℤ) ^ k = ((n % M.d ^ k : ℕ) : ℤ) :=
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast Nat.mod_lt n hdk_pos)
      rw [hmod1, hmod2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq ▸ hbad⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    ∑ a ∈ B, (S.filter (fun n => rem n = a)).card
        ≤ ∑ _a ∈ B, (X / M.d ^ k + 1) := by
          apply Finset.sum_le_sum
          intro a _
          have hinj :
              (S.filter (fun n => rem n = a)).card ≤
                (Finset.range (X / M.d ^ k + 1)).card := by
            apply Finset.card_le_card_of_injOn (fun n => n / M.d ^ k)
            · intro n hn
              have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
              have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).2
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnX))
            · intro n₁ hn₁ n₂ hn₂ hdiv
              dsimp only at hdiv
              have hr1 : n₁ % M.d ^ k = a.val :=
                congrArg Fin.val (Finset.mem_filter.mp hn₁).2
              have hr2 : n₂ % M.d ^ k = a.val :=
                congrArg Fin.val (Finset.mem_filter.mp hn₂).2
              have heq1 := Nat.div_add_mod n₁ (M.d ^ k)
              have heq2 := Nat.div_add_mod n₂ (M.d ^ k)
              rw [← heq1, ← heq2, hdiv, hr1, hr2]
          simpa [Finset.card_range] using hinj
    _ = (X / M.d ^ k + 1) * B.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Power-saving exception bound implies `HasNatDensityOne`. -/
theorem hasNatDensityOne_of_power_saving (P : ℕ → Prop)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hbound : ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ)) :
    HasNatDensityOne P := by
  intro M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (((M : ℝ) * C) ^ (1 / δ))
  refine ⟨max 2 N₁, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hMC_le : (M : ℝ) * C ≤ (N : ℝ) ^ δ := by
    have hlt : ((M : ℝ) * C) ^ (1 / δ) < (N : ℝ) :=
      lt_of_lt_of_le hN₁ (by exact_mod_cast hNN₁)
    have hrpow : (((M : ℝ) * C) ^ (1 / δ)) ^ δ ≤ (N : ℝ) ^ δ :=
      Real.rpow_le_rpow (by positivity) (le_of_lt hlt) (le_of_lt hδ)
    have hsimp : (((M : ℝ) * C) ^ (1 / δ)) ^ δ = (M : ℝ) * C := by
      rw [← Real.rpow_mul (by positivity)]
      have h1 : (1 / δ) * δ = 1 := by field_simp
      rw [h1, Real.rpow_one]
    linarith
  have hreal :
      ((M * ((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast
    calc
      (M : ℝ) * (((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℝ)
          ≤ (M : ℝ) * (C * (N : ℝ) ^ (1 - δ)) :=
            mul_le_mul_of_nonneg_left (hbound N hN2) (le_of_lt hMpos)
      _ = ((M : ℝ) * C) * (N : ℝ) ^ (1 - δ) := by ring
      _ ≤ (N : ℝ) ^ δ * (N : ℝ) ^ (1 - δ) :=
            mul_le_mul_of_nonneg_right hMC_le (by positivity)
      _ = (N : ℝ) := by
            rw [← Real.rpow_add hNpos]
            have h1 : δ + (1 - δ) = 1 := by ring
            rw [h1, Real.rpow_one]
  exact_mod_cast hreal

/-- Elementary log-to-power bound: for all `X ≥ 1`, `Real.log X ≤ 8 * X ^ (1 / 8)`. -/
private theorem log_le_eight_rpow_one_eighth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ ((1 : ℝ) / 8)) + 1 ≤ x ^ ((1 : ℝ) / 8) := by
    have := Real.add_one_le_exp (Real.log (x ^ ((1 : ℝ) / 8)))
    rw [Real.exp_log (Real.rpow_pos_of_pos hxpos _)] at this
    linarith
  rw [Real.log_rpow hxpos] at h1
  linarith

/-- Shared power-saving bound for the bad-word + small-`n` union at horizon
`k = ⌊c₀ * Real.log X⌋` where `c₀ = 1 / (8 * log(maxScale))`. -/
private theorem mw_bad_union_bound (M : MatthewsWattsMap) (hcop : M.IsCoprime)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (Bad : ∀ k : ℕ, (Fin k → Fin M.d) → Prop)
    (hBad_card : ∀ k : ℕ,
      ((Finset.univ.filter (Bad k)).card : ℝ) ≤ (M.d : ℝ) ^ k * ρ ^ k)
    (X : ℕ) (hX : 2 ≤ X) :
    let c₀ := 1 / (8 * Real.log (M.maxScale : ℝ))
    let k := Nat.floor (c₀ * Real.log (X : ℝ))
    let δ := min ((1 : ℝ) / 4) (c₀ * Real.log (1 / ρ))
    (((Finset.Icc 1 X).filter (fun n : ℕ =>
        (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4) ∨ Bad k (mwWord M k (n : ℤ)))).card : ℝ) ≤
      (2 + ρ⁻¹) * (X : ℝ) ^ (1 - δ) := by
  intro c₀ k δ
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hS2 : (2 : ℝ) ≤ (M.maxScale : ℝ) := by exact_mod_cast M.two_le_maxScale
  have hlogS_pos : 0 < Real.log (M.maxScale : ℝ) := Real.log_pos (by linarith)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hlog_invρ_pos : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ_pos).mpr hρ_lt)
  have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ c₀ * Real.log (1 / ρ) := min_le_right _ _
  -- Split the union into small n and bad-word n
  have hunion :
      ((Finset.Icc 1 X).filter (fun n : ℕ =>
          (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4) ∨ Bad k (mwWord M k (n : ℤ)))).card ≤
        ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4))).card +
          ((Finset.Icc 1 X).filter (fun n : ℕ => Bad k (mwWord M k (n : ℤ)))).card := by
    have hsub :
        (Finset.Icc 1 X).filter (fun n : ℕ =>
            (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4) ∨ Bad k (mwWord M k (n : ℤ))) ⊆
          (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4)) ∪
            (Finset.Icc 1 X).filter (fun n : ℕ => Bad k (mwWord M k (n : ℤ))) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, h1 | h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, h2⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  -- Bound 1: small n < X^(3/4)
  have hsmall :
      (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4))).card : ℝ) ≤
        (X : ℝ) ^ ((3 : ℝ) / 4) := by
    have hsub :
        (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4)) ⊆
          Finset.Icc 1 (Nat.floor ((X : ℝ) ^ ((3 : ℝ) / 4))) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hnlt : (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4) := (Finset.mem_filter.mp hn).2
      exact Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (le_of_lt hnlt)⟩
    have hcard :
        ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4))).card ≤
          Nat.floor ((X : ℝ) ^ ((3 : ℝ) / 4)) := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (by positivity))
  -- Bound 2: bad-word count via mw_card_Icc_filter_word
  have hk_le : (k : ℝ) ≤ c₀ * Real.log (X : ℝ) := Nat.floor_le (by positivity)
  have hk_gt : c₀ * Real.log (X : ℝ) - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one (c₀ * Real.log (X : ℝ))
    linarith
  have hdk_le : (M.d : ℝ) ^ k ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
    have hd_le_S : (M.d : ℝ) ≤ (M.maxScale : ℝ) := by exact_mod_cast le_max_left M.d M.maxAbsM
    calc
      (M.d : ℝ) ^ k ≤ (M.maxScale : ℝ) ^ k :=
        pow_le_pow_left₀ (le_of_lt M.d_real_pos) hd_le_S k
      _ = Real.exp ((k : ℝ) * Real.log (M.maxScale : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
      _ ≤ Real.exp ((c₀ * Real.log (X : ℝ)) * Real.log (M.maxScale : ℝ)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right hk_le (le_of_lt hlogS_pos)
      _ = Real.exp (((1 : ℝ) / 8) * Real.log (X : ℝ)) := by
        congr 1; dsimp only [c₀]; field_simp
      _ = (X : ℝ) ^ ((1 : ℝ) / 8) := by
        rw [Real.rpow_def_of_pos hXpos, mul_comm]
  have hρk_le : ρ ^ k ≤ ρ⁻¹ * (X : ℝ) ^ (-(c₀ * Real.log (1 / ρ))) := by
    have hlogρ : Real.log ρ = -Real.log (1 / ρ) := by
      rw [one_div, Real.log_inv, neg_neg]
    calc
      ρ ^ k = Real.exp ((k : ℝ) * Real.log ρ) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ_pos, mul_comm]
      _ = Real.exp (-(k : ℝ) * Real.log (1 / ρ)) := by rw [hlogρ]; ring_nf
      _ ≤ Real.exp (-(c₀ * Real.log (X : ℝ) - 1) * Real.log (1 / ρ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      _ = Real.exp (Real.log (1 / ρ)) *
            Real.exp (-(c₀ * Real.log (1 / ρ)) * Real.log (X : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      _ = ρ⁻¹ * (X : ℝ) ^ (-(c₀ * Real.log (1 / ρ))) := by
        rw [Real.exp_log (div_pos one_pos hρ_pos), one_div, Real.rpow_def_of_pos hXpos]
        congr 1; rw [mul_comm]
  have hbad :
      (((Finset.Icc 1 X).filter (fun n : ℕ => Bad k (mwWord M k (n : ℤ)))).card : ℝ) ≤
        ρ⁻¹ * (X : ℝ) ^ (1 - δ) + (X : ℝ) ^ ((1 : ℝ) / 8) := by
    have hnat := mw_card_Icc_filter_word M hcop k X (Bad k)
    have hcast :
        (((Finset.Icc 1 X).filter (fun n : ℕ => Bad k (mwWord M k (n : ℤ)))).card : ℝ) ≤
          ((X / M.d ^ k : ℕ) + 1 : ℝ) * ((Finset.univ.filter (Bad k)).card : ℝ) := by
      exact_mod_cast hnat
    have hdiv_le : ((X / M.d ^ k : ℕ) : ℝ) ≤ (X : ℝ) / (M.d : ℝ) ^ k := by
      have hd_pos : (0 : ℝ) < (M.d : ℝ) ^ k := pow_pos M.d_real_pos k
      rw [le_div_iff₀ hd_pos]
      have hnat_mul : (X / M.d ^ k) * M.d ^ k ≤ X := Nat.div_mul_le_self X (M.d ^ k)
      exact_mod_cast hnat_mul
    have hρk_le1 : ρ ^ k ≤ 1 := pow_le_one₀ (le_of_lt hρ_pos) (le_of_lt hρ_lt)
    have hdk_pos : (0 : ℝ) < (M.d : ℝ) ^ k := pow_pos M.d_real_pos k
    have hstep1 :
        (((Finset.Icc 1 X).filter (fun n : ℕ => Bad k (mwWord M k (n : ℤ)))).card : ℝ) ≤
          (X : ℝ) * ρ ^ k + (M.d : ℝ) ^ k * ρ ^ k := by
      calc
        (((Finset.Icc 1 X).filter (fun n : ℕ => Bad k (mwWord M k (n : ℤ)))).card : ℝ)
            ≤ ((X / M.d ^ k : ℕ) + 1 : ℝ) * ((Finset.univ.filter (Bad k)).card : ℝ) := hcast
        _ ≤ ((X : ℝ) / (M.d : ℝ) ^ k + 1) * ((M.d : ℝ) ^ k * ρ ^ k) := by
            apply mul_le_mul (by linarith) (hBad_card k) (Nat.cast_nonneg _) (by positivity)
        _ = (X : ℝ) * ρ ^ k + (M.d : ℝ) ^ k * ρ ^ k := by field_simp
    have hstep2 : (M.d : ℝ) ^ k * ρ ^ k ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
      calc
        (M.d : ℝ) ^ k * ρ ^ k ≤ (M.d : ℝ) ^ k * 1 :=
          mul_le_mul_of_nonneg_left hρk_le1 (le_of_lt hdk_pos)
        _ = (M.d : ℝ) ^ k := mul_one _
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := hdk_le
    have hstep3 : (X : ℝ) * ρ ^ k ≤ ρ⁻¹ * (X : ℝ) ^ (1 - δ) := by
      calc
        (X : ℝ) * ρ ^ k ≤ (X : ℝ) * (ρ⁻¹ * (X : ℝ) ^ (-(c₀ * Real.log (1 / ρ)))) :=
          mul_le_mul_of_nonneg_left hρk_le (le_of_lt hXpos)
        _ = ρ⁻¹ * ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-(c₀ * Real.log (1 / ρ)))) := by
          rw [Real.rpow_one]; ring
        _ = ρ⁻¹ * (X : ℝ) ^ (1 - c₀ * Real.log (1 / ρ)) := by
          rw [← Real.rpow_add hXpos, sub_eq_add_neg]
        _ ≤ ρ⁻¹ * (X : ℝ) ^ (1 - δ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    linarith
  have hX34_le : (X : ℝ) ^ ((3 : ℝ) / 4) ≤ (X : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hX18_le : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (X : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hunionR :
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
          (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4) ∨ Bad k (mwWord M k (n : ℤ)))).card : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4))).card : ℝ) +
          (((Finset.Icc 1 X).filter (fun n : ℕ => Bad k (mwWord M k (n : ℤ)))).card : ℝ) := by
    exact_mod_cast hunion
  linarith

/-- **Contractive Power-Saving Stopping-Time Theorem**: For EVERY coprime contractive
Matthews–Watts map `M` (`∏ |m_i| < d^d`), there exist `δ > 0`, `η ∈ (0, 1)`, `c₀ > 0`, `C > 0`
such that for all `X ≥ 2`, the number of `n ∈ [1, X]` failing to drop below `n^(1 - η)` within
`⌊c₀ * log X⌋` steps is `≤ C * X^(1 - δ)`. -/
theorem mw_contractive_stoppingTime_power_saving (M : MatthewsWattsMap)
    (hcop : M.IsCoprime) (hcon : M.IsContractive) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
            ((mwIter M k (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ (1 - η))).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨t, ht, α, hα, hρ_lt⟩ := mw_chernoff_contractive M hcon
  set ρ := mwMGF M t * Real.exp (t * α)
  have hρ_pos : 0 < ρ := mul_pos (mwMGF_pos M t) (Real.exp_pos _)
  have hS2 : (2 : ℝ) ≤ (M.maxScale : ℝ) := by exact_mod_cast M.two_le_maxScale
  have hlogS_pos : 0 < Real.log (M.maxScale : ℝ) := Real.log_pos (by linarith)
  set c₀ := 1 / (8 * Real.log (M.maxScale : ℝ))
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  set δ := min ((1 : ℝ) / 4) (c₀ * Real.log (1 / ρ))
  have hlog_invρ_pos : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ_pos).mpr hρ_lt)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (mul_pos hc₀_pos hlog_invρ_pos)
  set η := min ((1 : ℝ) / 4) (α * c₀ / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le14 : η ≤ 1 / 4 := min_le_left _ _
  have hη_lt1 : η < 1 := by linarith
  have h2η_le : 2 * η ≤ α * c₀ := by
    have := min_le_right ((1 : ℝ) / 4) (α * c₀ / 2)
    linarith
  -- Choose explicit threshold X₀ above which good words & n ≥ X^(3/4) guarantee drop < n^(1-η)
  set A_err := 8 * c₀ * (M.maxAbsR : ℝ)
  have hA_nonneg : 0 ≤ A_err := by positivity
  obtain ⟨X₁, hX₁⟩ := exists_nat_gt ((2 * A_err + 1) ^ ((16 : ℝ) / 5))
  obtain ⟨X₂, hX₂⟩ := exists_nat_gt ((2 * Real.exp α + 1) ^ (1 / η))
  obtain ⟨X₃, hX₃⟩ := exists_nat_gt (Real.exp (1 / c₀))
  set X₀ := max 2 (max X₁ (max X₂ X₃))
  have hX₀_pos : (0 : ℝ) < (X₀ : ℝ) := by
    exact_mod_cast (show 0 < X₀ by exact lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _))
  set C := max (2 + ρ⁻¹) ((X₀ : ℝ) ^ δ)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨δ, hδ_pos, η, hη_pos, hη_lt1, c₀, hc₀_pos, C, hC_pos, ?_⟩
  intro X hX2
  by_cases hX_large : X₀ ≤ X
  · -- Large X ≥ X₀: every failing n either has n < X^(3/4) or a bad k-word
    let Bad : ∀ k : ℕ, (Fin k → Fin M.d) → Prop :=
      fun k w => Real.exp (-(α * (k : ℝ))) ≤ ((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k
    set k := Nat.floor (c₀ * Real.log (X : ℝ))
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hk_ge1 : 1 ≤ k := by
      have hX3 : X₃ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) hX_large)
      have hlt : Real.exp (1 / c₀) < (X : ℝ) := lt_of_lt_of_le hX₃ (by exact_mod_cast hX3)
      have hlog : 1 / c₀ < Real.log (X : ℝ) := by
        rw [← Real.log_exp (1 / c₀)]
        exact Real.log_lt_log (Real.exp_pos _) hlt
      have h1 : ((1 : ℕ) : ℝ) ≤ c₀ * Real.log (X : ℝ) := by
        have := (div_lt_iff₀ hc₀_pos).mp hlog
        norm_num; linarith
      exact Nat.le_floor h1
    have hsub :
        (Finset.Icc 1 X).filter (fun n : ℕ =>
            ¬ ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ k ∧
              ((mwIter M k' (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ (1 - η)) ⊆
          (Finset.Icc 1 X).filter (fun n : ℕ =>
            (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4) ∨ Bad k (mwWord M k (n : ℤ))) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnot⟩
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      by_contra hgood
      push Not at hgood
      rcases hgood with ⟨hn_ge, hword_not⟩
      have hword_lt :
          ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) / (M.d : ℝ) ^ k <
            Real.exp (-(α * (k : ℝ))) := lt_of_not_ge hword_not
      apply hnot
      refine ⟨k, hk_ge1, le_refl k, ?_⟩
      -- Bound |mwIter M k n| from exact affine identity
      have haff := mwIter_affine M k (n : ℤ)
      have hdk_pos : (0 : ℝ) < (M.d : ℝ) ^ k := pow_pos M.d_real_pos k
      have hn_le : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (show 0 < n by have := (Finset.mem_Icc.mp hnI).1; omega)
      have hiter_le :
          ((mwIter M k (n : ℤ)).natAbs : ℝ) ≤
            (((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) / (M.d : ℝ) ^ k) * (n : ℝ) +
              |(mwConst M (mwWord M k (n : ℤ)) : ℝ)| / (M.d : ℝ) ^ k := by
        have haffR :
            (M.d : ℝ) ^ k * (mwIter M k (n : ℤ) : ℝ) =
              (mwProd M (mwWord M k (n : ℤ)) : ℝ) * (n : ℝ) +
                (mwConst M (mwWord M k (n : ℤ)) : ℝ) := by
          exact_mod_cast haff
        have habs_lhs :
            |(M.d : ℝ) ^ k * (mwIter M k (n : ℤ) : ℝ)| =
              (M.d : ℝ) ^ k * ((mwIter M k (n : ℤ)).natAbs : ℝ) := by
          rw [abs_mul, abs_of_pos hdk_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have habs_prod :
            |(mwProd M (mwWord M k (n : ℤ)) : ℝ) * (n : ℝ)| =
              ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) * (n : ℝ) := by
          rw [abs_mul, abs_of_pos hn_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have htri :
            (M.d : ℝ) ^ k * ((mwIter M k (n : ℤ)).natAbs : ℝ) ≤
              ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) * (n : ℝ) +
                |(mwConst M (mwWord M k (n : ℤ)) : ℝ)| := by
          rw [← habs_lhs, haffR, ← habs_prod]
          exact abs_add_le _ _
        rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀' hdk_pos]
        linarith
      -- Main term < (1/2) * n^(1-η)
      have hk_gt : c₀ * Real.log (X : ℝ) - 1 < (k : ℝ) := by
        have := Nat.lt_floor_add_one (c₀ * Real.log (X : ℝ))
        linarith
      have hexp_le : Real.exp (-(α * (k : ℝ))) ≤ Real.exp α * (X : ℝ) ^ (-(2 * η)) := by
        calc
          Real.exp (-(α * (k : ℝ)))
              ≤ Real.exp (-(α * (c₀ * Real.log (X : ℝ) - 1))) := by
                apply Real.exp_le_exp.mpr; nlinarith
          _ = Real.exp α * Real.exp (-(α * c₀) * Real.log (X : ℝ)) := by
                rw [← Real.exp_add]; congr 1; ring
          _ = Real.exp α * (X : ℝ) ^ (-(α * c₀)) := by
                rw [Real.rpow_def_of_pos hXpos]; congr 1; rw [mul_comm]
          _ ≤ Real.exp α * (X : ℝ) ^ (-(2 * η)) := by
                apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos α))
                exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      have hX2_ge : 2 * Real.exp α + 1 < (X : ℝ) ^ η := by
        have hX2_le : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_trans (le_max_right _ _) hX_large)
        have hlt : (2 * Real.exp α + 1) ^ (1 / η) < (X : ℝ) :=
          lt_of_lt_of_le hX₂ (by exact_mod_cast hX2_le)
        have hrpow := Real.rpow_lt_rpow (by positivity) hlt hη_pos
        rw [← Real.rpow_mul (by positivity)] at hrpow
        have h1 : (1 / η) * η = 1 := by field_simp
        rwa [h1, Real.rpow_one] at hrpow
      have hmain_lt :
          (((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) / (M.d : ℝ) ^ k) * (n : ℝ) <
            (1 / 2) * (n : ℝ) ^ (1 - η) := by
        have hn_split : (n : ℝ) = (n : ℝ) ^ η * (n : ℝ) ^ (1 - η) := by
          rw [← Real.rpow_add hn_pos]
          have : η + (1 - η) = 1 := by ring
          rw [this, Real.rpow_one]
        have hnη_le : (n : ℝ) ^ η ≤ (X : ℝ) ^ η :=
          Real.rpow_le_rpow (le_of_lt hn_pos) hn_le (le_of_lt hη_pos)
        have hcoeff_lt : Real.exp α * (X : ℝ) ^ (-(2 * η)) * (X : ℝ) ^ η < 1 / 2 := by
          have hmerge : (X : ℝ) ^ (-(2 * η)) * (X : ℝ) ^ η = ((X : ℝ) ^ η)⁻¹ := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_neg (le_of_lt hXpos)]
            congr 1; ring
          rw [mul_assoc, hmerge]
          have hposη : 0 < (X : ℝ) ^ η := Real.rpow_pos_of_pos hXpos η
          rw [← div_eq_mul_inv, div_lt_iff₀ hposη]
          linarith
        calc
          (((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) / (M.d : ℝ) ^ k) * (n : ℝ)
              < Real.exp (-(α * (k : ℝ))) * (n : ℝ) :=
                mul_lt_mul_of_pos_right hword_lt hn_pos
          _ ≤ (Real.exp α * (X : ℝ) ^ (-(2 * η))) * ((n : ℝ) ^ η * (n : ℝ) ^ (1 - η)) := by
                rw [← hn_split]
                exact mul_le_mul_of_nonneg_right hexp_le (le_of_lt hn_pos)
          _ ≤ (Real.exp α * (X : ℝ) ^ (-(2 * η))) * ((X : ℝ) ^ η * (n : ℝ) ^ (1 - η)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact mul_le_mul_of_nonneg_right hnη_le (by positivity)
          _ = (Real.exp α * (X : ℝ) ^ (-(2 * η)) * (X : ℝ) ^ η) * (n : ℝ) ^ (1 - η) := by ring
          _ < (1 / 2) * (n : ℝ) ^ (1 - η) :=
                mul_lt_mul_of_pos_right hcoeff_lt (Real.rpow_pos_of_pos hn_pos _)
      -- Error term ≤ (1/2) * n^(1-η)
      have herr_le :
          |(mwConst M (mwWord M k (n : ℤ)) : ℝ)| / (M.d : ℝ) ^ k ≤
            (1 / 2) * (n : ℝ) ^ (1 - η) := by
        have hk_le : (k : ℝ) ≤ c₀ * Real.log (X : ℝ) := Nat.floor_le (by positivity)
        have hSk_le : (M.maxScale : ℝ) ^ k ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
          calc
            (M.maxScale : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (M.maxScale : ℝ)) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
            _ ≤ Real.exp ((c₀ * Real.log (X : ℝ)) * Real.log (M.maxScale : ℝ)) := by
              apply Real.exp_le_exp.mpr
              exact mul_le_mul_of_nonneg_right hk_le (le_of_lt hlogS_pos)
            _ = Real.exp (((1 : ℝ) / 8) * Real.log (X : ℝ)) := by
              congr 1; dsimp only [c₀]; field_simp
            _ = (X : ℝ) ^ ((1 : ℝ) / 8) := by
              rw [Real.rpow_def_of_pos hXpos, mul_comm]
        have hdk_ge1 : (1 : ℝ) ≤ (M.d : ℝ) ^ k :=
          one_le_pow₀ (by exact_mod_cast (show 1 ≤ M.d by have := M.hd; omega))
        have herr1 :
            |(mwConst M (mwWord M k (n : ℤ)) : ℝ)| / (M.d : ℝ) ^ k ≤
              A_err * (X : ℝ) ^ ((1 : ℝ) / 4) := by
          calc
            |(mwConst M (mwWord M k (n : ℤ)) : ℝ)| / (M.d : ℝ) ^ k
                ≤ |(mwConst M (mwWord M k (n : ℤ)) : ℝ)| := div_le_self (abs_nonneg _) hdk_ge1
            _ ≤ (k : ℝ) * (M.maxAbsR : ℝ) * (M.maxScale : ℝ) ^ k := mwConst_abs_real_le M _
            _ ≤ (c₀ * (8 * (X : ℝ) ^ ((1 : ℝ) / 8))) * (M.maxAbsR : ℝ) *
                  (X : ℝ) ^ ((1 : ℝ) / 8) := by
                have hk_bound : (k : ℝ) ≤ c₀ * (8 * (X : ℝ) ^ ((1 : ℝ) / 8)) :=
                  le_trans hk_le
                    (mul_le_mul_of_nonneg_left (log_le_eight_rpow_one_eighth hX1)
                      (le_of_lt hc₀_pos))
                gcongr
            _ = A_err * ((X : ℝ) ^ ((1 : ℝ) / 8) * (X : ℝ) ^ ((1 : ℝ) / 8)) := by
                dsimp only [A_err]; ring
            _ = A_err * (X : ℝ) ^ ((1 : ℝ) / 4) := by
                rw [← Real.rpow_add hXpos]; congr 2; norm_num
        have hX1_ge : 2 * A_err + 1 < (X : ℝ) ^ ((5 : ℝ) / 16) := by
          have hX1_le : X₁ ≤ X := le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) hX_large)
          have hlt : (2 * A_err + 1) ^ ((16 : ℝ) / 5) < (X : ℝ) :=
            lt_of_lt_of_le hX₁ (by exact_mod_cast hX1_le)
          have hrpow := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 5 / 16)
          rw [← Real.rpow_mul (by positivity)] at hrpow
          have h1 : ((16 : ℝ) / 5) * (5 / 16) = 1 := by norm_num
          rwa [h1, Real.rpow_one] at hrpow
        have hn_lower : (X : ℝ) ^ ((9 : ℝ) / 16) ≤ (n : ℝ) ^ (1 - η) := by
          calc
            (X : ℝ) ^ ((9 : ℝ) / 16) = ((X : ℝ) ^ ((3 : ℝ) / 4)) ^ ((3 : ℝ) / 4) := by
              rw [← Real.rpow_mul (le_of_lt hXpos)]; congr 1; norm_num
            _ ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) hn_ge (by norm_num)
            _ ≤ (n : ℝ) ^ (1 - η) :=
              Real.rpow_le_rpow_of_exponent_le
                (by exact_mod_cast (show 1 ≤ n by exact (Finset.mem_Icc.mp hnI).1))
                (by linarith)
        have hA_step : A_err * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (1 / 2) * (X : ℝ) ^ ((9 : ℝ) / 16) := by
          have hsplit : (X : ℝ) ^ ((9 : ℝ) / 16) =
              (X : ℝ) ^ ((5 : ℝ) / 16) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_add hXpos]; congr 1; norm_num
          rw [hsplit]
          have hX14 : 0 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by positivity
          nlinarith
        linarith
      linarith
    have hcard_le :
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ¬ ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ k ∧
              ((mwIter M k' (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ (1 - η))).card : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4) ∨ Bad k (mwWord M k (n : ℤ)))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hunion_bound := mw_bad_union_bound M hcop hρ_pos hρ_lt Bad
      (fun k' => mw_contractive_bad_words_card M k' ht) X hX2
    have hC_ge : 2 + ρ⁻¹ ≤ C := le_max_left _ _
    exact le_trans hcard_le (le_trans hunion_bound
      (mul_le_mul_of_nonneg_right hC_ge (by positivity)))
  · -- Small 2 ≤ X < X₀: trivial bound card ≤ X ≤ X₀^δ * X^(1 - δ) ≤ C * X^(1 - δ)
    have hX_le : (X : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast (show X ≤ X₀ by omega)
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hcard_le_X :
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
              ((mwIter M k (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ (1 - η))).card : ℝ) ≤ (X : ℝ) := by
      have h1 :
          ((Finset.Icc 1 X).filter (fun n : ℕ =>
              ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
                ((mwIter M k (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ (1 - η))).card ≤
            (Finset.Icc 1 X).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at h1
      exact_mod_cast (show _ ≤ X by omega)
    have hX_split : (X : ℝ) = (X : ℝ) ^ δ * (X : ℝ) ^ (1 - δ) := by
      rw [← Real.rpow_add hXpos]
      have : δ + (1 - δ) = 1 := by ring
      rw [this, Real.rpow_one]
    have hpow_le : (X : ℝ) ^ δ ≤ C :=
      le_trans (Real.rpow_le_rpow (le_of_lt hXpos) hX_le (le_of_lt hδ_pos)) (le_max_right _ _)
    calc
      _ ≤ (X : ℝ) := hcard_le_X
      _ = (X : ℝ) ^ δ * (X : ℝ) ^ (1 - δ) := hX_split
      _ ≤ C * (X : ℝ) ^ (1 - δ) := mul_le_mul_of_nonneg_right hpow_le (by positivity)

/-- Immediate natural-density-1 corollary for every coprime contractive Matthews–Watts map:
almost every positive integer has finite stopping time `∃ k ≥ 1, |mwIter M k n| < n`
(in fact drops below `n^(1 - η)`). -/
theorem mw_contractive_stoppingTime_natDensityOne (M : MatthewsWattsMap)
    (hcop : M.IsCoprime) (hcon : M.IsContractive) :
    HasNatDensityOne (fun n : ℕ => ∃ k : ℕ, 1 ≤ k ∧ (mwIter M k (n : ℤ)).natAbs < n) := by
  obtain ⟨δ, hδ, η, hη, hη1, c₀, _hc₀, C, hC, hbound⟩ :=
    mw_contractive_stoppingTime_power_saving M hcop hcon
  have hpow_dens :
      HasNatDensityOne (fun n : ℕ =>
        ∃ k : ℕ, 1 ≤ k ∧ ((mwIter M k (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ (1 - η)) := by
    apply hasNatDensityOne_of_power_saving _ hδ hC
    intro X hX
    have hsub :
        (Finset.Icc 1 X).filter (fun n : ℕ =>
            ¬ ∃ k : ℕ, 1 ≤ k ∧ ((mwIter M k (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ (1 - η)) ⊆
          (Finset.Icc 1 X).filter (fun n : ℕ =>
            ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
              ((mwIter M k (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ (1 - η)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnot⟩
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      rintro ⟨k, hk1, _, hlt⟩
      exact hnot ⟨k, hk1, hlt⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hbound X hX)
  apply hasNatDensityOne_mono hpow_dens
  refine ⟨1, fun n hn ⟨k, hk1, hlt⟩ => ⟨k, hk1, ?_⟩⟩
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpow_lt : (n : ℝ) ^ (1 - η) < (n : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
  exact_mod_cast lt_trans hlt hrpow_lt

/-- **Expansive Power-Saving Growth Theorem**: For EVERY coprime expansive Matthews–Watts map `M`
(`∏ |m_i| > d^d`), there exist `δ > 0`, `η > 0`, `c₀ > 0`, `C > 0` such that for all `X ≥ 2`,
the number of `n ∈ [1, X]` failing to grow to `|mwIter M ⌊c₀ log X⌋ n| ≥ n^(1 + η)` (with
`1 ≤ ⌊c₀ log X⌋`) is `≤ C * X^(1 - δ)`. -/
theorem mw_expansive_growth_power_saving (M : MatthewsWattsMap)
    (hcop : M.IsCoprime) (hexp : M.IsExpansive) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ (1 ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
            (n : ℝ) ^ (1 + η) ≤
              ((mwIter M (Nat.floor (c₀ * Real.log (X : ℝ))) (n : ℤ)).natAbs : ℝ)))).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨t, ht, α, hα, hρ_lt⟩ := mw_chernoff_expansive M hexp
  set ρ := mwMGF M (-t) * Real.exp (t * α)
  have hρ_pos : 0 < ρ := mul_pos (mwMGF_pos M (-t)) (Real.exp_pos _)
  have hS2 : (2 : ℝ) ≤ (M.maxScale : ℝ) := by exact_mod_cast M.two_le_maxScale
  have hlogS_pos : 0 < Real.log (M.maxScale : ℝ) := Real.log_pos (by linarith)
  set c₀ := 1 / (8 * Real.log (M.maxScale : ℝ))
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  set δ := min ((1 : ℝ) / 4) (c₀ * Real.log (1 / ρ))
  have hlog_invρ_pos : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ_pos).mpr hρ_lt)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (mul_pos hc₀_pos hlog_invρ_pos)
  set η := α * c₀ / 2
  have hη_pos : 0 < η := by positivity
  set A_err := 8 * c₀ * (M.maxAbsR : ℝ)
  have hA_nonneg : 0 ≤ A_err := by positivity
  obtain ⟨X₁, hX₁⟩ := exists_nat_gt ((A_err + 1) ^ (2 : ℝ))
  obtain ⟨X₂, hX₂⟩ := exists_nat_gt ((2 * Real.exp α + 1) ^ (1 / η))
  obtain ⟨X₃, hX₃⟩ := exists_nat_gt (Real.exp (1 / c₀))
  set X₀ := max 2 (max X₁ (max X₂ X₃))
  have hX₀_pos : (0 : ℝ) < (X₀ : ℝ) := by
    exact_mod_cast (show 0 < X₀ by exact lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _))
  set C := max (2 + ρ⁻¹) ((X₀ : ℝ) ^ δ)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨δ, hδ_pos, η, hη_pos, c₀, hc₀_pos, C, hC_pos, ?_⟩
  intro X hX2
  by_cases hX_large : X₀ ≤ X
  · let Bad : ∀ k : ℕ, (Fin k → Fin M.d) → Prop :=
      fun k w => ((mwProd M w).natAbs : ℝ) / (M.d : ℝ) ^ k ≤ Real.exp (α * (k : ℝ))
    set k := Nat.floor (c₀ * Real.log (X : ℝ))
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hk_ge1 : 1 ≤ k := by
      have hX3 : X₃ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) hX_large)
      have hlt : Real.exp (1 / c₀) < (X : ℝ) := lt_of_lt_of_le hX₃ (by exact_mod_cast hX3)
      have hlog : 1 / c₀ < Real.log (X : ℝ) := by
        rw [← Real.log_exp (1 / c₀)]
        exact Real.log_lt_log (Real.exp_pos _) hlt
      have h1 : ((1 : ℕ) : ℝ) ≤ c₀ * Real.log (X : ℝ) := by
        have := (div_lt_iff₀ hc₀_pos).mp hlog
        norm_num; linarith
      exact Nat.le_floor h1
    have hsub :
        (Finset.Icc 1 X).filter (fun n : ℕ =>
            ¬ (1 ≤ k ∧ (n : ℝ) ^ (1 + η) ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ))) ⊆
          (Finset.Icc 1 X).filter (fun n : ℕ =>
            (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4) ∨ Bad k (mwWord M k (n : ℤ))) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnot⟩
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      by_contra hgood
      push Not at hgood
      rcases hgood with ⟨hn_ge, hword_not⟩
      have hword_gt :
          Real.exp (α * (k : ℝ)) <
            ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) / (M.d : ℝ) ^ k :=
        lt_of_not_ge hword_not
      apply hnot
      refine ⟨hk_ge1, ?_⟩
      have haff := mwIter_affine M k (n : ℤ)
      have hdk_pos : (0 : ℝ) < (M.d : ℝ) ^ k := pow_pos M.d_real_pos k
      have hn_le : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).2
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      -- Reverse triangle inequality from exact affine identity
      have hiter_ge :
          (((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) / (M.d : ℝ) ^ k) * (n : ℝ) -
              |(mwConst M (mwWord M k (n : ℤ)) : ℝ)| / (M.d : ℝ) ^ k ≤
            ((mwIter M k (n : ℤ)).natAbs : ℝ) := by
        have haffR :
            (M.d : ℝ) ^ k * (mwIter M k (n : ℤ) : ℝ) =
              (mwProd M (mwWord M k (n : ℤ)) : ℝ) * (n : ℝ) +
                (mwConst M (mwWord M k (n : ℤ)) : ℝ) := by
          exact_mod_cast haff
        have habs_lhs :
            |(M.d : ℝ) ^ k * (mwIter M k (n : ℤ) : ℝ)| =
              (M.d : ℝ) ^ k * ((mwIter M k (n : ℤ)).natAbs : ℝ) := by
          rw [abs_mul, abs_of_pos hdk_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have habs_prod :
            |(mwProd M (mwWord M k (n : ℤ)) : ℝ) * (n : ℝ)| =
              ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) * (n : ℝ) := by
          rw [abs_mul, abs_of_pos hn_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hrev :
            ((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) * (n : ℝ) -
                |(mwConst M (mwWord M k (n : ℤ)) : ℝ)| ≤
              (M.d : ℝ) ^ k * ((mwIter M k (n : ℤ)).natAbs : ℝ) := by
          have htri := abs_add_le ((M.d : ℝ) ^ k * (mwIter M k (n : ℤ) : ℝ))
            (-(mwConst M (mwWord M k (n : ℤ)) : ℝ))
          have hsub_eq :
              (M.d : ℝ) ^ k * (mwIter M k (n : ℤ) : ℝ) +
                  -(mwConst M (mwWord M k (n : ℤ)) : ℝ) =
                (mwProd M (mwWord M k (n : ℤ)) : ℝ) * (n : ℝ) := by linarith
          rw [hsub_eq, habs_prod, habs_lhs, abs_neg] at htri
          linarith
        rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀' hdk_pos]
        linarith
      -- Main term ≥ 2 * n^(1 + η)
      have hk_gt : c₀ * Real.log (X : ℝ) - 1 < (k : ℝ) := by
        have := Nat.lt_floor_add_one (c₀ * Real.log (X : ℝ))
        linarith
      have hexp_ge : Real.exp (-α) * (X : ℝ) ^ (2 * η) ≤ Real.exp (α * (k : ℝ)) := by
        calc
          Real.exp (-α) * (X : ℝ) ^ (2 * η)
              = Real.exp (-α) * Real.exp ((2 * η) * Real.log (X : ℝ)) := by
                rw [Real.rpow_def_of_pos hXpos]; congr 1; rw [mul_comm]
          _ = Real.exp (α * (c₀ * Real.log (X : ℝ) - 1)) := by
                rw [← Real.exp_add]; congr 1; dsimp only [η]; ring
          _ ≤ Real.exp (α * (k : ℝ)) := by
                apply Real.exp_le_exp.mpr; nlinarith
      have hX2_ge : 2 * Real.exp α + 1 < (X : ℝ) ^ η := by
        have hX2_le : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_trans (le_max_right _ _) hX_large)
        have hlt : (2 * Real.exp α + 1) ^ (1 / η) < (X : ℝ) :=
          lt_of_lt_of_le hX₂ (by exact_mod_cast hX2_le)
        have hrpow := Real.rpow_lt_rpow (by positivity) hlt hη_pos
        rw [← Real.rpow_mul (by positivity)] at hrpow
        have h1 : (1 / η) * η = 1 := by field_simp
        rwa [h1, Real.rpow_one] at hrpow
      have hmain_ge :
          2 * (n : ℝ) ^ (1 + η) ≤
            (((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) / (M.d : ℝ) ^ k) * (n : ℝ) := by
        have hn_split : (n : ℝ) ^ (1 + η) = (n : ℝ) ^ η * (n : ℝ) := by
          rw [Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
        have hnη_le : (n : ℝ) ^ η ≤ (X : ℝ) ^ η :=
          Real.rpow_le_rpow (le_of_lt hn_pos) hn_le (le_of_lt hη_pos)
        have hX2η : (X : ℝ) ^ (2 * η) = (X : ℝ) ^ η * (X : ℝ) ^ η := by
          rw [← Real.rpow_add hXpos]; congr 1; ring
        have h2_le : (2 : ℝ) ≤ Real.exp (-α) * (X : ℝ) ^ η := by
          rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos α)]
          linarith
        calc
          2 * (n : ℝ) ^ (1 + η)
              = 2 * ((n : ℝ) ^ η * (n : ℝ)) := by rw [hn_split]
          _ ≤ (Real.exp (-α) * (X : ℝ) ^ η) * ((X : ℝ) ^ η * (n : ℝ)) := by
              apply mul_le_mul h2_le (mul_le_mul_of_nonneg_right hnη_le (le_of_lt hn_pos))
                (by positivity) (by positivity)
          _ = (Real.exp (-α) * (X : ℝ) ^ (2 * η)) * (n : ℝ) := by rw [hX2η]; ring
          _ ≤ Real.exp (α * (k : ℝ)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hexp_ge (le_of_lt hn_pos)
          _ ≤ (((mwProd M (mwWord M k (n : ℤ))).natAbs : ℝ) / (M.d : ℝ) ^ k) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right (le_of_lt hword_gt) (le_of_lt hn_pos)
      -- Error term ≤ n^(1 + η)
      have herr_le :
          |(mwConst M (mwWord M k (n : ℤ)) : ℝ)| / (M.d : ℝ) ^ k ≤ (n : ℝ) ^ (1 + η) := by
        have hk_le : (k : ℝ) ≤ c₀ * Real.log (X : ℝ) := Nat.floor_le (by positivity)
        have hSk_le : (M.maxScale : ℝ) ^ k ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
          calc
            (M.maxScale : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (M.maxScale : ℝ)) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
            _ ≤ Real.exp ((c₀ * Real.log (X : ℝ)) * Real.log (M.maxScale : ℝ)) := by
              apply Real.exp_le_exp.mpr
              exact mul_le_mul_of_nonneg_right hk_le (le_of_lt hlogS_pos)
            _ = Real.exp (((1 : ℝ) / 8) * Real.log (X : ℝ)) := by
              congr 1; dsimp only [c₀]; field_simp
            _ = (X : ℝ) ^ ((1 : ℝ) / 8) := by
              rw [Real.rpow_def_of_pos hXpos, mul_comm]
        have hdk_ge1 : (1 : ℝ) ≤ (M.d : ℝ) ^ k :=
          one_le_pow₀ (by exact_mod_cast (show 1 ≤ M.d by have := M.hd; omega))
        have herr1 :
            |(mwConst M (mwWord M k (n : ℤ)) : ℝ)| / (M.d : ℝ) ^ k ≤
              A_err * (X : ℝ) ^ ((1 : ℝ) / 4) := by
          calc
            |(mwConst M (mwWord M k (n : ℤ)) : ℝ)| / (M.d : ℝ) ^ k
                ≤ |(mwConst M (mwWord M k (n : ℤ)) : ℝ)| := div_le_self (abs_nonneg _) hdk_ge1
            _ ≤ (k : ℝ) * (M.maxAbsR : ℝ) * (M.maxScale : ℝ) ^ k := mwConst_abs_real_le M _
            _ ≤ (c₀ * (8 * (X : ℝ) ^ ((1 : ℝ) / 8))) * (M.maxAbsR : ℝ) *
                  (X : ℝ) ^ ((1 : ℝ) / 8) := by
                have hk_bound : (k : ℝ) ≤ c₀ * (8 * (X : ℝ) ^ ((1 : ℝ) / 8)) :=
                  le_trans hk_le
                    (mul_le_mul_of_nonneg_left (log_le_eight_rpow_one_eighth hX1)
                      (le_of_lt hc₀_pos))
                gcongr
            _ = A_err * ((X : ℝ) ^ ((1 : ℝ) / 8) * (X : ℝ) ^ ((1 : ℝ) / 8)) := by
                dsimp only [A_err]; ring
            _ = A_err * (X : ℝ) ^ ((1 : ℝ) / 4) := by
                rw [← Real.rpow_add hXpos]; congr 2; norm_num
        have hX1_ge : A_err + 1 < (X : ℝ) ^ ((1 : ℝ) / 2) := by
          have hX1_le : X₁ ≤ X := le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) hX_large)
          have hlt : (A_err + 1) ^ (2 : ℝ) < (X : ℝ) :=
            lt_of_lt_of_le hX₁ (by exact_mod_cast hX1_le)
          have hrpow := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 1 / 2)
          rw [← Real.rpow_mul (by positivity)] at hrpow
          have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
          rwa [h1, Real.rpow_one] at hrpow
        have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + η) := by
          conv_lhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        have hA_step : A_err * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
          have hsplit : (X : ℝ) ^ ((3 : ℝ) / 4) =
              (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_add hXpos]; congr 1; norm_num
          rw [hsplit]
          have hX14 : 0 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by positivity
          nlinarith
        linarith
      linarith
    have hcard_le :
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ¬ (1 ≤ k ∧ (n : ℝ) ^ (1 + η) ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ)))).card : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            (n : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4) ∨ Bad k (mwWord M k (n : ℤ)))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hunion_bound := mw_bad_union_bound M hcop hρ_pos hρ_lt Bad
      (fun k' => mw_expansive_bad_words_card M k' ht) X hX2
    have hC_ge : 2 + ρ⁻¹ ≤ C := le_max_left _ _
    exact le_trans hcard_le (le_trans hunion_bound
      (mul_le_mul_of_nonneg_right hC_ge (by positivity)))
  · -- Small 2 ≤ X < X₀
    have hX_le : (X : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast (show X ≤ X₀ by omega)
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hcard_le_X :
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ¬ (1 ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
              (n : ℝ) ^ (1 + η) ≤
                ((mwIter M (Nat.floor (c₀ * Real.log (X : ℝ))) (n : ℤ)).natAbs : ℝ)))).card : ℝ) ≤
          (X : ℝ) := by
      have h1 := Finset.card_filter_le (Finset.Icc 1 X) (fun n : ℕ =>
        ¬ (1 ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
          (n : ℝ) ^ (1 + η) ≤
            ((mwIter M (Nat.floor (c₀ * Real.log (X : ℝ))) (n : ℤ)).natAbs : ℝ)))
      rw [Nat.card_Icc] at h1
      exact_mod_cast (show _ ≤ X by omega)
    have hX_split : (X : ℝ) = (X : ℝ) ^ δ * (X : ℝ) ^ (1 - δ) := by
      rw [← Real.rpow_add hXpos]
      have : δ + (1 - δ) = 1 := by ring
      rw [this, Real.rpow_one]
    have hpow_le : (X : ℝ) ^ δ ≤ C :=
      le_trans (Real.rpow_le_rpow (le_of_lt hXpos) hX_le (le_of_lt hδ_pos)) (le_max_right _ _)
    calc
      _ ≤ (X : ℝ) := hcard_le_X
      _ = (X : ℝ) ^ δ * (X : ℝ) ^ (1 - δ) := hX_split
      _ ≤ C * (X : ℝ) ^ (1 - δ) := mul_le_mul_of_nonneg_right hpow_le (by positivity)

/-- Immediate natural-density-1 corollary for every coprime expansive Matthews–Watts map:
almost every positive integer experiences superlinear finite-time escape `|mwIter M k n| ≥ n^(1 + η)`. -/
theorem mw_expansive_growth_natDensityOne (M : MatthewsWattsMap)
    (hcop : M.IsCoprime) (hexp : M.IsExpansive) :
    ∃ η : ℝ, 0 < η ∧ HasNatDensityOne (fun n : ℕ =>
      ∃ k : ℕ, 1 ≤ k ∧ (n : ℝ) ^ (1 + η) ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ)) := by
  obtain ⟨δ, hδ, η, hη, c₀, _hc₀, C, hC, hbound⟩ :=
    mw_expansive_growth_power_saving M hcop hexp
  refine ⟨η, hη, ?_⟩
  apply hasNatDensityOne_of_power_saving _ hδ hC
  intro X hX
  have hsub :
      (Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ ∃ k : ℕ, 1 ≤ k ∧ (n : ℝ) ^ (1 + η) ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ)) ⊆
        (Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ (1 ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
            (n : ℝ) ^ (1 + η) ≤
              ((mwIter M (Nat.floor (c₀ * Real.log (X : ℝ))) (n : ℤ)).natAbs : ℝ))) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnot⟩
    refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
    rintro ⟨hk1, hge⟩
    exact hnot ⟨Nat.floor (c₀ * Real.log (X : ℝ)), hk1, hge⟩
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hbound X hX)

end Pillar3PhaseTransition

/-!
## Pillar 4: Exact `ZMod N` Markov Chain & Stationary Measure Theory (`gcd(M.d, N) = 1`)
-/

section Pillar4MarkovChain

open scoped Classical

/-- Exact single-branch transition map on `ZMod N` for branch `i : Fin M.d`:
`a ↦ d⁻¹ * (m_i * a - r_i) (mod N)`. -/
def mwModBranchStep (M : MatthewsWattsMap) (N : ℕ) (i : Fin M.d) (a : ZMod N) : ZMod N :=
  (M.d : ZMod N)⁻¹ * ((M.m i : ZMod N) * a - (M.r i : ZMod N))

/-- Exact compatibility of `mwStep M` modulo `N` with `mwModBranchStep` whenever `gcd(M.d, N) = 1`. -/
theorem mwStep_cast_zmod (M : MatthewsWattsMap) {N : ℕ} (hcop : Nat.Coprime M.d N) (x : ℤ) :
    (mwStep M x : ZMod N) = mwModBranchStep M N (mwBranch M x) (x : ZMod N) := by
  unfold mwModBranchStep
  have hunit : (M.d : ZMod N)⁻¹ * (M.d : ZMod N) = 1 := by
    rw [mul_comm]
    exact ZMod.coe_mul_inv_eq_one M.d hcop
  have hcast :
      (M.d : ZMod N) * (mwStep M x : ZMod N) =
        (M.m (mwBranch M x) : ZMod N) * (x : ZMod N) - (M.r (mwBranch M x) : ZMod N) := by
    have h := congrArg (fun z : ℤ => (z : ZMod N)) (mwStep_mul_d M x)
    simpa [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using h
  calc
    (mwStep M x : ZMod N) = ((M.d : ZMod N)⁻¹ * (M.d : ZMod N)) * (mwStep M x : ZMod N) := by
      rw [hunit, one_mul]
    _ = (M.d : ZMod N)⁻¹ * ((M.d : ZMod N) * (mwStep M x : ZMod N)) := by ring
    _ = (M.d : ZMod N)⁻¹ *
          ((M.m (mwBranch M x) : ZMod N) * (x : ZMod N) - (M.r (mwBranch M x) : ZMod N)) := by
      rw [hcast]

/-- Each branch transition `mwModBranchStep M N i` is a bijection on `ZMod N` whenever
`gcd(M.d, N) = 1` and `gcd(M.m i, N) = 1`. -/
theorem mwModBranchStep_bijective (M : MatthewsWattsMap) {N : ℕ}
    (hcop_d : Nat.Coprime M.d N) (i : Fin M.d) (hcop_m : Int.gcd (M.m i) (N : ℤ) = 1) :
    Function.Bijective (mwModBranchStep M N i) := by
  have hcop_m_nat : Nat.Coprime (M.m i).natAbs N := by
    rw [Int.gcd_eq_natAbs] at hcop_m
    simpa [Nat.Coprime] using hcop_m
  have hd_inv : (M.d : ZMod N) * (M.d : ZMod N)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one M.d hcop_d
  have hm_unit : IsUnit (M.m i : ZMod N) := by
    have hnat_unit : IsUnit ((M.m i).natAbs : ZMod N) :=
      (ZMod.isUnit_iff_coprime (M.m i).natAbs N).mpr hcop_m_nat
    rcases Int.natAbs_eq (M.m i) with hpos | hneg
    · have hcast : (M.m i : ZMod N) = ((M.m i).natAbs : ZMod N) := by
        have := congrArg (fun z : ℤ => (z : ZMod N)) hpos
        simpa using this
      rw [hcast]
      exact hnat_unit
    · have hcast : (M.m i : ZMod N) = -((M.m i).natAbs : ZMod N) := by
        have := congrArg (fun z : ℤ => (z : ZMod N)) hneg
        simpa using this
      rw [hcast]
      exact hnat_unit.neg
  obtain ⟨um, hum⟩ := hm_unit
  let invFn : ZMod N → ZMod N :=
    fun b => (um⁻¹ : (ZMod N)ˣ) * ((M.d : ZMod N) * b + (M.r i : ZMod N))
  refine Function.bijective_iff_has_inverse.mpr ⟨invFn, ?_, ?_⟩
  · intro a
    dsimp only [invFn, mwModBranchStep]
    have hmul : (M.d : ZMod N) * ((M.d : ZMod N)⁻¹ * ((M.m i : ZMod N) * a - (M.r i : ZMod N))) =
        (M.m i : ZMod N) * a - (M.r i : ZMod N) := by
      rw [← mul_assoc, hd_inv, one_mul]
    rw [hmul, sub_add_cancel, ← hum, ← mul_assoc]
    have hinv : ((um⁻¹ : (ZMod N)ˣ) : ZMod N) * (um : ZMod N) = 1 := by
      exact_mod_cast Units.inv_mul um
    rw [hinv, one_mul]
  · intro b
    dsimp only [invFn, mwModBranchStep]
    have hmul :
        (M.m i : ZMod N) * (((um⁻¹ : (ZMod N)ˣ) : ZMod N) *
          ((M.d : ZMod N) * b + (M.r i : ZMod N))) =
          (M.d : ZMod N) * b + (M.r i : ZMod N) := by
      rw [← hum, ← mul_assoc]
      have hinv : (um : ZMod N) * ((um⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
        exact_mod_cast Units.mul_inv um
      rw [hinv, one_mul]
    rw [hmul, add_sub_cancel_right, ← mul_assoc, mul_comm (M.d : ZMod N)⁻¹ (M.d : ZMod N),
      hd_inv, one_mul]

/-- Backward (Koopman / expectation) `d`-branch Markov operator on `ZMod N`:
`(mwMarkovOp M N f)(a) = (1 / d) ∑_{i : Fin d} f(mwModBranchStep M N i a)`. -/
noncomputable def mwMarkovOp (M : MatthewsWattsMap) (N : ℕ)
    (f : ZMod N → ℝ) (a : ZMod N) : ℝ :=
  (1 / (M.d : ℝ)) * ∑ i : Fin M.d, f (mwModBranchStep M N i a)

/-- Forward (Perron–Frobenius / distribution pushforward) `d`-branch transfer operator on `ZMod N`:
`(mwTransferOp M N π)(b) = (1 / d) ∑_{a : ZMod N} ∑_{i : Fin d} [step_i(a) = b] · π(a)`. -/
noncomputable def mwTransferOp (M : MatthewsWattsMap) (N : ℕ) [NeZero N]
    (π : ZMod N → ℝ) (b : ZMod N) : ℝ :=
  (1 / (M.d : ℝ)) * ∑ a : ZMod N, ∑ i : Fin M.d,
    if mwModBranchStep M N i a = b then π a else 0

theorem mwMarkovOp_const_one (M : MatthewsWattsMap) (N : ℕ) :
    mwMarkovOp M N (fun _ => 1) = fun _ => 1 := by
  funext a
  unfold mwMarkovOp
  have hd : (M.d : ℝ) ≠ 0 := ne_of_gt M.d_real_pos
  simp [hd]

theorem mwMarkovOp_nonneg (M : MatthewsWattsMap) (N : ℕ) {f : ZMod N → ℝ}
    (hf : ∀ a, 0 ≤ f a) (a : ZMod N) : 0 ≤ mwMarkovOp M N f a := by
  unfold mwMarkovOp
  have hd : 0 < (M.d : ℝ) := M.d_real_pos
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hf _))

theorem mwTransferOp_nonneg (M : MatthewsWattsMap) (N : ℕ) [NeZero N] {π : ZMod N → ℝ}
    (hπ : ∀ a, 0 ≤ π a) (b : ZMod N) : 0 ≤ mwTransferOp M N π b := by
  unfold mwTransferOp
  have hd : 0 < (M.d : ℝ) := M.d_real_pos
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun i _ => ?_)))
  split_ifs
  · exact hπ a
  · exact le_refl 0

/-- Exact duality (adjointness) between `mwMarkovOp` and `mwTransferOp` on `ZMod N`:
`∑_a π(a) (P f)(a) = ∑_b (P^* π)(b) f(b)`. -/
theorem mwMarkovOp_adjoint (M : MatthewsWattsMap) (N : ℕ) [NeZero N]
    (π f : ZMod N → ℝ) :
    ∑ a : ZMod N, π a * mwMarkovOp M N f a =
      ∑ b : ZMod N, mwTransferOp M N π b * f b := by
  unfold mwMarkovOp mwTransferOp
  have h1 :
      ∑ a : ZMod N, π a * ((1 / (M.d : ℝ)) * ∑ i : Fin M.d, f (mwModBranchStep M N i a)) =
        (1 / (M.d : ℝ)) * ∑ a : ZMod N, ∑ i : Fin M.d, π a * f (mwModBranchStep M N i a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← mul_assoc, mul_comm (π a) (1 / (M.d : ℝ)), mul_assoc, Finset.mul_sum]
  have h2 :
      ∑ b : ZMod N,
          ((1 / (M.d : ℝ)) * ∑ a : ZMod N, ∑ i : Fin M.d,
              if mwModBranchStep M N i a = b then π a else 0) * f b =
        (1 / (M.d : ℝ)) * ∑ a : ZMod N, ∑ i : Fin M.d, π a * f (mwModBranchStep M N i a) := by
    calc
      ∑ b : ZMod N,
          ((1 / (M.d : ℝ)) * ∑ a : ZMod N, ∑ i : Fin M.d,
              if mwModBranchStep M N i a = b then π a else 0) * f b
          = (1 / (M.d : ℝ)) * ∑ b : ZMod N, ∑ a : ZMod N, ∑ i : Fin M.d,
              (if mwModBranchStep M N i a = b then π a else 0) * f b := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_mul]
      _ = (1 / (M.d : ℝ)) * ∑ a : ZMod N, ∑ b : ZMod N, ∑ i : Fin M.d,
              (if mwModBranchStep M N i a = b then π a else 0) * f b := by
            congr 1; exact Finset.sum_comm
      _ = (1 / (M.d : ℝ)) * ∑ a : ZMod N, ∑ i : Fin M.d, ∑ b : ZMod N,
              (if mwModBranchStep M N i a = b then π a else 0) * f b := by
            congr 1
            apply Finset.sum_congr rfl
            intro a _
            exact Finset.sum_comm
      _ = (1 / (M.d : ℝ)) * ∑ a : ZMod N, ∑ i : Fin M.d, π a * f (mwModBranchStep M N i a) := by
            congr 1
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro i _
            simp
  rw [h1, h2]

/-- Total-mass preservation for the forward transfer operator `mwTransferOp`. -/
theorem sum_mwTransferOp (M : MatthewsWattsMap) (N : ℕ) [NeZero N] (π : ZMod N → ℝ) :
    ∑ b : ZMod N, mwTransferOp M N π b = ∑ a : ZMod N, π a := by
  have hadj := mwMarkovOp_adjoint M N π (fun _ => 1)
  rw [mwMarkovOp_const_one] at hadj
  simpa using hadj.symm

/-- Arithmetic CRT bridge (Matthews & Watts 1985, Theorem 1): when `gcd(M.d, N) = 1`,
averaging `f(mwStep M x mod N)` over the `M.d` arithmetic lifts `a.val + t * N` (`t : Fin M.d`)
equals `mwMarkovOp M N f a` identically. -/
theorem mwMarkovOp_eq_avg_lifts (M : MatthewsWattsMap) {N : ℕ} [NeZero N]
    (hcop : Nat.Coprime M.d N) (f : ZMod N → ℝ) (a : ZMod N) :
    (1 / (M.d : ℝ)) *
        ∑ t : Fin M.d, f ((mwStep M ((a.val : ℤ) + (t.val : ℤ) * (N : ℤ)) : ZMod N)) =
      mwMarkovOp M N f a := by
  let g : Fin M.d → Fin M.d := fun t => mwBranch M ((a.val : ℤ) + (t.val : ℤ) * (N : ℤ))
  have hg_bij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨?_, rfl⟩
    intro t₁ t₂ ht
    have hmod := (mwBranch_eq_iff M _ _).mp ht
    have hdvd : (M.d : ℤ) ∣ (((t₁.val : ℤ) - (t₂.val : ℤ)) * (N : ℤ)) := by
      have hsub : ((a.val : ℤ) + (t₁.val : ℤ) * (N : ℤ)) -
          ((a.val : ℤ) + (t₂.val : ℤ) * (N : ℤ)) = ((t₁.val : ℤ) - (t₂.val : ℤ)) * (N : ℤ) := by
        ring
      rw [← hsub]
      exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
    have hdvd_nat : M.d ∣ ((t₁.val : ℤ) - (t₂.val : ℤ)).natAbs * N := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q.natAbs, ?_⟩
      have := congrArg Int.natAbs hq
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
    have hdvd_diff : M.d ∣ ((t₁.val : ℤ) - (t₂.val : ℤ)).natAbs :=
      hcop.dvd_of_dvd_mul_right hdvd_nat
    have hlt : ((t₁.val : ℤ) - (t₂.val : ℤ)).natAbs < M.d := by
      have h1 := t₁.isLt
      have h2 := t₂.isLt
      omega
    have hzero : ((t₁.val : ℤ) - (t₂.val : ℤ)).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt
    ext
    omega
  unfold mwMarkovOp
  congr 1
  have hstep : ∀ t : Fin M.d,
      f ((mwStep M ((a.val : ℤ) + (t.val : ℤ) * (N : ℤ)) : ZMod N)) =
        f (mwModBranchStep M N (g t) a) := by
    intro t
    rw [mwStep_cast_zmod M hcop]
    congr 2
    simp
  simp_rw [hstep]
  exact Fintype.sum_bijective g hg_bij _ _ (fun _ => rfl)

/-- **Doubly-Stochastic & Exact Uniform Stationarity Theorem**:
Whenever `gcd(M.d, N) = 1` and `∀ i, gcd(M.m i, N) = 1`:
1. `mwMarkovOp M N (fun _ => 1) = fun _ => 1` (row-stochastic),
2. `∑_a (mwMarkovOp M N f)(a) = ∑_a f(a)` (column-stochastic / doubly stochastic),
3. `mwTransferOp M N (fun _ => 1) = fun _ => 1` and the uniform distribution
   `fun _ => 1 / N` is an exact stationary eigenvector of `mwTransferOp M N`,
4. `mwMarkovOp M N` is an `L²` contraction on `ZMod N`. -/
theorem mwMarkovOp_doubly_stochastic (M : MatthewsWattsMap) {N : ℕ} [NeZero N]
    (hcop_d : Nat.Coprime M.d N) (hcop_m : ∀ i : Fin M.d, Int.gcd (M.m i) (N : ℤ) = 1) :
    mwMarkovOp M N (fun _ => 1) = (fun _ => 1) ∧
      (∀ f : ZMod N → ℝ, ∑ a : ZMod N, mwMarkovOp M N f a = ∑ a : ZMod N, f a) ∧
      mwTransferOp M N (fun _ => 1) = (fun _ => 1) ∧
      mwTransferOp M N (fun _ => (1 : ℝ) / (N : ℝ)) = (fun _ => (1 : ℝ) / (N : ℝ)) ∧
      (∀ f : ZMod N → ℝ, ∑ a : ZMod N, (mwMarkovOp M N f a) ^ 2 ≤ ∑ a : ZMod N, (f a) ^ 2) := by
  have hd : (M.d : ℝ) ≠ 0 := ne_of_gt M.d_real_pos
  have hd_pos : (0 : ℝ) < (M.d : ℝ) := M.d_real_pos
  have hmass : ∀ f : ZMod N → ℝ, ∑ a : ZMod N, mwMarkovOp M N f a = ∑ a : ZMod N, f a := by
    intro f
    unfold mwMarkovOp
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ i : Fin M.d,
        ∑ a : ZMod N, f (mwModBranchStep M N i a) = ∑ a : ZMod N, f a := by
      intro i
      exact Fintype.sum_bijective _ (mwModBranchStep_bijective M hcop_d i (hcop_m i)) _ _
        (fun _ => rfl)
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hstat1 : mwTransferOp M N (fun _ => 1) = fun _ => 1 := by
    funext b
    unfold mwTransferOp
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin M.d,
        (∑ a : ZMod N, if mwModBranchStep M N i a = b then (1 : ℝ) else 0) = 1 := by
      intro i
      obtain ⟨a₀, ha₀⟩ := (mwModBranchStep_bijective M hcop_d i (hcop_m i)).2 b
      have hinj := (mwModBranchStep_bijective M hcop_d i (hcop_m i)).1
      have hiff : ∀ a : ZMod N, (mwModBranchStep M N i a = b) ↔ a = a₀ := by
        intro a
        constructor
        · intro h; exact hinj (h.trans ha₀.symm)
        · intro h; rw [h, ha₀]
      simp_rw [hiff]
      simp
    simp_rw [hinner]
    simp [hd]
  have hstatUnif : mwTransferOp M N (fun _ => (1 : ℝ) / (N : ℝ)) = fun _ => (1 : ℝ) / (N : ℝ) := by
    funext b
    have hscale :
        mwTransferOp M N (fun _ => (1 : ℝ) / (N : ℝ)) b =
          ((1 : ℝ) / (N : ℝ)) * mwTransferOp M N (fun _ => 1) b := by
      unfold mwTransferOp
      rw [← mul_assoc, mul_comm ((1 : ℝ) / (N : ℝ)) (1 / (M.d : ℝ)), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    rw [hscale, hstat1]
    ring
  have hL2 : ∀ f : ZMod N → ℝ,
      ∑ a : ZMod N, (mwMarkovOp M N f a) ^ 2 ≤ ∑ a : ZMod N, (f a) ^ 2 := by
    intro f
    have hpt : ∀ a : ZMod N,
        (mwMarkovOp M N f a) ^ 2 ≤ mwMarkovOp M N (fun x => (f x) ^ 2) a := by
      intro a
      unfold mwMarkovOp
      let g : Fin M.d → ℝ := fun i => f (mwModBranchStep M N i a)
      have hcs : (∑ i : Fin M.d, g i) ^ 2 ≤ (M.d : ℝ) * ∑ i : Fin M.d, (g i) ^ 2 := by
        have hnonneg :
            (0 : ℝ) ≤ ∑ i : Fin M.d, ∑ j : Fin M.d, (g i - g j) ^ 2 :=
          Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
        have hexp :
            ∑ i : Fin M.d, ∑ j : Fin M.d, (g i - g j) ^ 2 =
              2 * ((M.d : ℝ) * ∑ i : Fin M.d, (g i) ^ 2) - 2 * (∑ i : Fin M.d, g i) ^ 2 := by
          have hsub : ∀ i j : Fin M.d, (g i - g j) ^ 2 = (g i) ^ 2 + (g j) ^ 2 - 2 * (g i * g j) := by
            intro i j; ring
          simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
            ← Finset.sum_mul]
          ring
        linarith
      have hsq :
          ((1 / (M.d : ℝ)) * ∑ i : Fin M.d, g i) ^ 2 =
            (1 / ((M.d : ℝ) ^ 2)) * (∑ i : Fin M.d, g i) ^ 2 := by
        ring
      change ((1 / (M.d : ℝ)) * ∑ i : Fin M.d, g i) ^ 2 ≤
        (1 / (M.d : ℝ)) * ∑ i : Fin M.d, (g i) ^ 2
      rw [hsq]
      calc
        (1 / (M.d : ℝ) ^ 2) * (∑ i : Fin M.d, g i) ^ 2
            ≤ (1 / (M.d : ℝ) ^ 2) * ((M.d : ℝ) * ∑ i : Fin M.d, (g i) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (1 / (M.d : ℝ)) * ∑ i : Fin M.d, (g i) ^ 2 := by
              field_simp
    calc
      ∑ a : ZMod N, (mwMarkovOp M N f a) ^ 2
          ≤ ∑ a : ZMod N, mwMarkovOp M N (fun x => (f x) ^ 2) a :=
            Finset.sum_le_sum (fun a _ => hpt a)
      _ = ∑ a : ZMod N, (f a) ^ 2 := hmass (fun x => (f x) ^ 2)
  exact ⟨mwMarkovOp_const_one M N, hmass, hstat1, hstatUnif, hL2⟩

end Pillar4MarkovChain

/-!
## Pillar 5: Exact Cycle Denominator Identity & Concrete Classic Instantiations
-/

section Pillar5CyclesAndInstances

open scoped Classical

private theorem sum_zmod_two (f : ZMod 2 → ℝ) :
    ∑ a : ZMod 2, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

private theorem sum_zmod_three (f : ZMod 3 → ℝ) :
    ∑ a : ZMod 3, f a = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private theorem sum_zmod_five (f : ZMod 5 → ℝ) :
    ∑ a : ZMod 5, f a = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

private theorem sum_zmod_seven (f : ZMod 7 → ℝ) :
    ∑ a : ZMod 7, f a = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 :=
  Fin.sum_univ_seven f

private theorem zmod_eq_iff_val {N : ℕ} [NeZero N] (a b : ZMod N) :
    a = b ↔ a.val = b.val :=
  ⟨congrArg ZMod.val, fun h => ZMod.val_injective N h⟩

private theorem mwModBranchStep_eq_of_mul (M : MatthewsWattsMap) {N : ℕ}
    (hcop : Nat.Coprime M.d N) (i : Fin M.d) (a b : ZMod N)
    (h : (M.m i : ZMod N) * a - (M.r i : ZMod N) = (M.d : ZMod N) * b) :
    mwModBranchStep M N i a = b := by
  unfold mwModBranchStep
  rw [h, ← mul_assoc, mul_comm (M.d : ZMod N)⁻¹ (M.d : ZMod N),
    ZMod.coe_mul_inv_eq_one M.d hcop, one_mul]

private theorem zmod2_cases {P : ZMod 2 → Prop} (h0 : P 0) (h1 : P 1) :
    ∀ x : ZMod 2, P x := by
  intro x; fin_cases x
  · exact h0
  · exact h1

private theorem zmod3_cases {P : ZMod 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ x : ZMod 3, P x := by
  intro x; fin_cases x
  · exact h0
  · exact h1
  · exact h2

private theorem zmod5_cases {P : ZMod 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ x : ZMod 5, P x := by
  intro x; fin_cases x
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private theorem zmod7_cases {P : ZMod 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ x : ZMod 7, P x := by
  intro x; fin_cases x
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

private theorem mwTransferOp_d2 (M : MatthewsWattsMap) (hd : M.d = 2)
    (N : ℕ) [NeZero N] (π : ZMod N → ℝ) (b : ZMod N) :
    mwTransferOp M N π b =
      (1 / 2) * ∑ a : ZMod N,
        ((if mwModBranchStep M N ⟨0, by omega⟩ a = b then π a else 0) +
         (if mwModBranchStep M N ⟨1, by omega⟩ a = b then π a else 0)) := by
  rcases M with ⟨d, hdd, m, hm, r, hc⟩
  dsimp at hd
  subst hd
  unfold mwTransferOp
  simp only [Nat.cast_ofNat]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact Fin.sum_univ_two _

private theorem mwTransferOp_d3 (M : MatthewsWattsMap) (hd : M.d = 3)
    (N : ℕ) [NeZero N] (π : ZMod N → ℝ) (b : ZMod N) :
    mwTransferOp M N π b =
      (1 / 3) * ∑ a : ZMod N,
        ((if mwModBranchStep M N ⟨0, by omega⟩ a = b then π a else 0) +
         (if mwModBranchStep M N ⟨1, by omega⟩ a = b then π a else 0) +
         (if mwModBranchStep M N ⟨2, by omega⟩ a = b then π a else 0)) := by
  rcases M with ⟨d, hdd, m, hm, r, hc⟩
  dsimp at hd
  subst hd
  unfold mwTransferOp
  simp only [Nat.cast_ofNat]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact Fin.sum_univ_three _

/-- Exact cycle denominator equation for any `k`-periodic orbit `mwIter M k x = x`:
`(d^k - mwProd M (mwWord M k x)) * x = mwConst M (mwWord M k x)`. -/
theorem mw_cycle_equation (M : MatthewsWattsMap) {k : ℕ} {x : ℤ}
    (hper : mwIter M k x = x) :
    ((M.d : ℤ) ^ k - mwProd M (mwWord M k x)) * x = mwConst M (mwWord M k x) := by
  have haff := mwIter_affine M k x
  rw [hper] at haff
  linarith

/-- Rational closed form for any `k`-periodic orbit whose denominator `d^k - mwProd M w ≠ 0`. -/
theorem mw_cycle_rational_formula (M : MatthewsWattsMap) {k : ℕ} {x : ℤ}
    (hper : mwIter M k x = x) (hne : mwProd M (mwWord M k x) ≠ (M.d : ℤ) ^ k) :
    (x : ℚ) = (mwConst M (mwWord M k x) : ℚ) /
      ((M.d : ℚ) ^ k - (mwProd M (mwWord M k x) : ℚ)) := by
  have heq := mw_cycle_equation M hper
  have hden_ne : (M.d : ℚ) ^ k - (mwProd M (mwWord M k x) : ℚ) ≠ 0 := by
    intro h0
    apply hne
    have hq : (mwProd M (mwWord M k x) : ℚ) = ((M.d : ℤ) ^ k : ℚ) := by
      push_cast; linarith
    exact_mod_cast hq
  rw [eq_div_iff hden_ne]
  have hq : (((M.d : ℤ) ^ k - mwProd M (mwWord M k x)) * x : ℚ) =
      (mwConst M (mwWord M k x) : ℚ) := by
    exact_mod_cast heq
  push_cast at hq
  linarith

/-- Exact uniqueness of periodic orbit per branch word whenever `mwProd M w ≠ d^k`. -/
theorem mw_cycle_unique_of_word (M : MatthewsWattsMap) {k : ℕ} (w : Fin k → Fin M.d)
    (hne : mwProd M w ≠ (M.d : ℤ) ^ k) {x y : ℤ}
    (hx : mwIter M k x = x) (hy : mwIter M k y = y)
    (hwx : mwWord M k x = w) (hwy : mwWord M k y = w) :
    x = y := by
  have eqx := mw_cycle_equation M hx
  have eqy := mw_cycle_equation M hy
  rw [hwx] at eqx
  rw [hwy] at eqy
  have hmul : ((M.d : ℤ) ^ k - mwProd M w) * (x - y) = 0 := by linarith
  have hden : (M.d : ℤ) ^ k - mwProd M w ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hxy : x - y = 0 := (mul_eq_zero.mp hmul).resolve_left hden
  linarith

/-- Non-vanishing of EVERY cycle denominator for EVERY coprime Matthews–Watts map and `k ≥ 1`. -/
theorem mw_coprime_cycle_denom_ne_zero (M : MatthewsWattsMap) (hcop : M.IsCoprime)
    {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Fin M.d) :
    mwProd M w ≠ (M.d : ℤ) ^ k := by
  intro heq
  have hcop_prod : Nat.Coprime (mwProd M w).natAbs (M.d ^ k) := mwProd_coprime M hcop w
  have hnat : (mwProd M w).natAbs = M.d ^ k := by
    have := congrArg Int.natAbs heq
    simpa [Int.natAbs_pow, Int.natAbs_natCast] using this
  rw [hnat] at hcop_prod
  have h1 : M.d ^ k = 1 := by
    simpa [Nat.Coprime] using hcop_prod
  have hge2 : 2 ≤ M.d ^ k := by
    calc
      2 ≤ M.d := M.hd
      _ = M.d ^ 1 := (pow_one M.d).symm
      _ ≤ M.d ^ k := Nat.pow_le_pow_right M.d_pos hk
  omega

/-- Injectivity of the branch-word map on `k`-periodic points of any coprime Matthews–Watts map. -/
theorem mw_coprime_cycle_word_inj (M : MatthewsWattsMap) (hcop : M.IsCoprime)
    {k : ℕ} (hk : 1 ≤ k) {x y : ℤ}
    (hx : mwIter M k x = x) (hy : mwIter M k y = y)
    (hw : mwWord M k x = mwWord M k y) : x = y :=
  mw_cycle_unique_of_word M (mwWord M k x)
    (mw_coprime_cycle_denom_ne_zero M hcop hk (mwWord M k x)) hx hy rfl hw.symm

/-- Universal finiteness of `k`-periodic points for every coprime Matthews–Watts map (`k ≥ 1`):
there are at most `M.d ^ k` integer `k`-periodic points. -/
theorem mw_coprime_periodic_card_le (M : MatthewsWattsMap) (hcop : M.IsCoprime)
    {k : ℕ} (hk : 1 ≤ k) (S : Finset ℤ) (hS : ∀ x ∈ S, mwIter M k x = x) :
    S.card ≤ M.d ^ k := by
  have hle : S.card ≤ (Finset.univ : Finset (Fin k → Fin M.d)).card := by
    apply Finset.card_le_card_of_injOn (mwWord M k)
    · intro _ _; exact Finset.mem_univ _
    · intro x hx y hy hw
      exact mw_coprime_cycle_word_inj M hcop hk (hS x hx) (hS y hy) hw
  simpa [Finset.card_univ, Fintype.card_fin] using hle

theorem mw_coprime_periodic_finite (M : MatthewsWattsMap) (hcop : M.IsCoprime)
    {k : ℕ} (hk : 1 ≤ k) :
    Set.Finite {x : ℤ | mwIter M k x = x} := by
  apply Set.Finite.of_finite_image (f := mwWord M k)
  · exact Set.toFinite _
  · intro x hx y hy hw
    exact mw_coprime_cycle_word_inj M hcop hk hx hy hw

/-!
### Concrete Classic Instantiations (6 Certified Maps)
-/

/-- 1. **Classic Compressed Collatz (`3n + 1`) Map** as a `d = 2` Matthews–Watts map:
`m = (1, 3)`, `r = (0, -1)`. -/
def collatzMW : MatthewsWattsMap where
  d := 2
  hd := by decide
  m := fun i => match i.val with | 0 => 1 | _ => 3
  hm_ne := by intro i; fin_cases i <;> decide
  r := fun i => match i.val with | 0 => 0 | _ => -1
  hcong := by intro i; fin_cases i <;> decide

theorem collatzMW_isCoprime : collatzMW.IsCoprime := by
  intro i; fin_cases i <;> decide

theorem collatzMW_isContractive : collatzMW.IsContractive := by
  unfold MatthewsWattsMap.IsContractive
  decide

/-- Exact pointwise agreement of `collatzMW` with `Collatz.Core.compStep` on all `n : ℕ`. -/
theorem mwStep_collatzMW_nat (n : ℕ) : mwStep collatzMW (n : ℤ) = (compStep n : ℤ) := by
  unfold mwStep mwBranch compStep collatzMW
  by_cases h : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    simp [hz, h]
  · have hz : (n : ℤ) % 2 = 1 := by omega
    simp [hz, h]

theorem mwIter_collatzMW_nat (k n : ℕ) : mwIter collatzMW k (n : ℤ) = (compIter k n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [mwIter_succ, mwStep_collatzMW_nat, ih, compIter_succ]

/-- Recovery of Terras power-saving stopping-time density `1` for `compIter` via `collatzMW`. -/
theorem collatzMW_stoppingTime_power_saving :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
            (compIter k n : ℝ) < (n : ℝ) ^ (1 - η))).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) := by
  simpa [mwIter_collatzMW_nat] using
    mw_contractive_stoppingTime_power_saving collatzMW collatzMW_isCoprime collatzMW_isContractive

theorem collatzMW_stoppingTime_natDensityOne :
    HasNatDensityOne (fun n : ℕ => ∃ k : ℕ, 1 ≤ k ∧ compIter k n < n) := by
  simpa [mwIter_collatzMW_nat] using
    mw_contractive_stoppingTime_natDensityOne collatzMW collatzMW_isCoprime collatzMW_isContractive

/-- All five classic integer cycles of `collatzMW` (`0`, `1`, `-1`, `-5`, `-17`) certified by kernel
reduction. -/
theorem collatzMW_five_classic_cycles :
    mwIter collatzMW 1 0 = 0 ∧
      mwIter collatzMW 2 1 = 1 ∧
      mwIter collatzMW 1 (-1) = -1 ∧
      mwIter collatzMW 3 (-5) = -5 ∧
      mwIter collatzMW 11 (-17) = -17 := by
  decide

/-- Exact unique non-uniform stationary distribution `(0, 1/3, 2/3)` of `collatzMW` modulo `3`
(where `gcd(m_1, 3) = gcd(3, 3) = 3 > 1`). -/
noncomputable def collatzMod3Stat (a : ZMod 3) : ℝ :=
  match a.val with
  | 0 => 0
  | 1 => 1 / 3
  | _ => 2 / 3

private theorem collatzMW_mod3_eval (π : ZMod 3 → ℝ) :
    mwTransferOp collatzMW 3 π 0 = (1 / 2) * π 0 ∧
      mwTransferOp collatzMW 3 π 1 = (1 / 2) * π 2 ∧
      mwTransferOp collatzMW 3 π 2 = (1 / 2) * π 0 + π 1 + (1 / 2) * π 2 := by
  have htab0 : ∀ a : ZMod 3, mwModBranchStep collatzMW 3 ⟨0, by decide⟩ a = 2 * a := by
    intro a; apply mwModBranchStep_eq_of_mul collatzMW (by decide)
    revert a; decide
  have htab1 : ∀ a : ZMod 3, mwModBranchStep collatzMW 3 ⟨1, by decide⟩ a = 2 := by
    intro a; apply mwModBranchStep_eq_of_mul collatzMW (by decide)
    revert a; decide
  have h20 : (2 : ZMod 3) * 0 = 0 := by decide
  have h21 : (2 : ZMod 3) * 1 = 2 := by decide
  have h22 : (2 : ZMod 3) * 2 = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [mwTransferOp_d2 collatzMW rfl 3 π _, sum_zmod_three]
    simp only [htab0, htab1, h20, h21, h22, zmod_eq_iff_val, ZMod.val_zero, ZMod.val_one,
      ZMod.val_ofNat]
    norm_num
  ring

theorem collatzMW_mod3_stationary :
    mwTransferOp collatzMW 3 collatzMod3Stat = collatzMod3Stat ∧
      ∑ a : ZMod 3, collatzMod3Stat a = 1 := by
  obtain ⟨e0, e1, e2⟩ := collatzMW_mod3_eval collatzMod3Stat
  have v0 : collatzMod3Stat 0 = 0 := rfl
  have v1 : collatzMod3Stat 1 = 1 / 3 := rfl
  have v2 : collatzMod3Stat 2 = 2 / 3 := rfl
  constructor
  · apply funext
    apply zmod3_cases
    · rw [e0, v0]; norm_num
    · rw [e1, v1, v2]; norm_num
    · rw [e2, v0, v1, v2]; norm_num
  · rw [sum_zmod_three, v0, v1, v2]; norm_num

theorem collatzMW_mod3_stationary_unique (π : ZMod 3 → ℝ)
    (hstat : mwTransferOp collatzMW 3 π = π) (hsum : ∑ a : ZMod 3, π a = 1) :
    π = collatzMod3Stat := by
  obtain ⟨e0, e1, e2⟩ := collatzMW_mod3_eval π
  have h0 : mwTransferOp collatzMW 3 π 0 = π 0 := congrFun hstat 0
  have h1 : mwTransferOp collatzMW 3 π 1 = π 1 := congrFun hstat 1
  have h2 : mwTransferOp collatzMW 3 π 2 = π 2 := congrFun hstat 2
  rw [sum_zmod_three] at hsum
  have v0 : collatzMod3Stat 0 = 0 := rfl
  have v1 : collatzMod3Stat 1 = 1 / 3 := rfl
  have v2 : collatzMod3Stat 2 = 2 / 3 := rfl
  apply funext
  apply zmod3_cases
  · rw [v0]; linarith
  · rw [v1]; linarith
  · rw [v2]; linarith

/-- Uniform stationary distribution for `collatzMW` modulo every `N` coprime to `6`. -/
theorem collatzMW_mod_coprime6_uniform {N : ℕ} [NeZero N] (hcop : Nat.Coprime 6 N) :
    mwTransferOp collatzMW N (fun _ => (1 : ℝ) / (N : ℝ)) = fun _ => (1 : ℝ) / (N : ℝ) := by
  have h2 : Nat.Coprime 2 N := Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) hcop
  have h3 : Nat.Coprime 3 N := Nat.Coprime.coprime_dvd_left (by decide : 3 ∣ 6) hcop
  have hm : ∀ i : Fin collatzMW.d, Int.gcd (collatzMW.m i) (N : ℤ) = 1 := by
    intro i
    fin_cases i
    · simp [collatzMW]
    · simp [collatzMW, Int.gcd_eq_natAbs, h3.gcd_eq_one]
  exact (mwMarkovOp_doubly_stochastic collatzMW h2 hm).2.2.2.1

/-- 2. **Classic Expansive `5n + 1` Map** (`d = 2`, `m = (1, 5)`, `r = (0, -1)`). -/
def fiveNPlusOneMW : MatthewsWattsMap where
  d := 2
  hd := by decide
  m := fun i => match i.val with | 0 => 1 | _ => 5
  hm_ne := by intro i; fin_cases i <;> decide
  r := fun i => match i.val with | 0 => 0 | _ => -1
  hcong := by intro i; fin_cases i <;> decide

theorem fiveNPlusOneMW_isCoprime : fiveNPlusOneMW.IsCoprime := by
  intro i; fin_cases i <;> decide

theorem fiveNPlusOneMW_isExpansive : fiveNPlusOneMW.IsExpansive := by
  unfold MatthewsWattsMap.IsExpansive
  decide

theorem fiveNPlusOneMW_growth_power_saving :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ (1 ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
            (n : ℝ) ^ (1 + η) ≤
              ((mwIter fiveNPlusOneMW (Nat.floor (c₀ * Real.log (X : ℝ))) (n : ℤ)).natAbs : ℝ)))).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) :=
  mw_expansive_growth_power_saving fiveNPlusOneMW fiveNPlusOneMW_isCoprime fiveNPlusOneMW_isExpansive

theorem fiveNPlusOneMW_growth_natDensityOne :
    ∃ η : ℝ, 0 < η ∧ HasNatDensityOne (fun n : ℕ =>
      ∃ k : ℕ, 1 ≤ k ∧ (n : ℝ) ^ (1 + η) ≤ ((mwIter fiveNPlusOneMW k (n : ℤ)).natAbs : ℝ)) :=
  mw_expansive_growth_natDensityOne fiveNPlusOneMW fiveNPlusOneMW_isCoprime fiveNPlusOneMW_isExpansive

/-- Three pairwise-disjoint positive cycles of `5n + 1`: `1` (`k = 5`), `13` (`k = 7`),
and `17` (`k = 7`), plus disjointness certificates. -/
theorem fiveNPlusOneMW_explicit_cycles :
    mwIter fiveNPlusOneMW 5 1 = 1 ∧
      mwIter fiveNPlusOneMW 7 13 = 13 ∧
      mwIter fiveNPlusOneMW 7 17 = 17 ∧
      (∀ j : Fin 5, mwIter fiveNPlusOneMW j.val 1 ≠ 13) ∧
      (∀ j : Fin 5, mwIter fiveNPlusOneMW j.val 1 ≠ 17) ∧
      (∀ j : Fin 7, mwIter fiveNPlusOneMW j.val 13 ≠ 17) := by
  decide

/-- Exact unique non-uniform stationary distribution `(0, 1/15, 2/15, 8/15, 4/15)` of
`fiveNPlusOneMW` modulo `5` (where `gcd(5, 5) = 5 > 1`). -/
noncomputable def fiveNPlusOneMod5Stat (a : ZMod 5) : ℝ :=
  match a.val with
  | 0 => 0
  | 1 => 1 / 15
  | 2 => 2 / 15
  | 3 => 8 / 15
  | _ => 4 / 15

private theorem fiveNPlusOneMW_mod5_eval (π : ZMod 5 → ℝ) :
    mwTransferOp fiveNPlusOneMW 5 π 0 = (1 / 2) * π 0 ∧
      mwTransferOp fiveNPlusOneMW 5 π 1 = (1 / 2) * π 2 ∧
      mwTransferOp fiveNPlusOneMW 5 π 2 = (1 / 2) * π 4 ∧
      mwTransferOp fiveNPlusOneMW 5 π 3 =
        (1 / 2) * π 0 + π 1 + (1 / 2) * π 2 + (1 / 2) * π 3 + (1 / 2) * π 4 ∧
      mwTransferOp fiveNPlusOneMW 5 π 4 = (1 / 2) * π 3 := by
  have htab0 : ∀ a : ZMod 5, mwModBranchStep fiveNPlusOneMW 5 ⟨0, by decide⟩ a = 3 * a := by
    intro a; apply mwModBranchStep_eq_of_mul fiveNPlusOneMW (by decide)
    revert a; decide
  have htab1 : ∀ a : ZMod 5, mwModBranchStep fiveNPlusOneMW 5 ⟨1, by decide⟩ a = 3 := by
    intro a; apply mwModBranchStep_eq_of_mul fiveNPlusOneMW (by decide)
    revert a; decide
  have h30 : (3 : ZMod 5) * 0 = 0 := by decide
  have h31 : (3 : ZMod 5) * 1 = 3 := by decide
  have h32 : (3 : ZMod 5) * 2 = 1 := by decide
  have h33 : (3 : ZMod 5) * 3 = 4 := by decide
  have h34 : (3 : ZMod 5) * 4 = 2 := by decide
  have hv1 : (1 : ZMod 5).val = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [mwTransferOp_d2 fiveNPlusOneMW rfl 5 π _, sum_zmod_five]
    simp only [htab0, htab1, h30, h31, h32, h33, h34, zmod_eq_iff_val, ZMod.val_zero, hv1,
      ZMod.val_ofNat]
    norm_num
  ring

theorem fiveNPlusOneMW_mod5_stationary :
    mwTransferOp fiveNPlusOneMW 5 fiveNPlusOneMod5Stat = fiveNPlusOneMod5Stat ∧
      ∑ a : ZMod 5, fiveNPlusOneMod5Stat a = 1 := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := fiveNPlusOneMW_mod5_eval fiveNPlusOneMod5Stat
  have v0 : fiveNPlusOneMod5Stat 0 = 0 := rfl
  have v1 : fiveNPlusOneMod5Stat 1 = 1 / 15 := rfl
  have v2 : fiveNPlusOneMod5Stat 2 = 2 / 15 := rfl
  have v3 : fiveNPlusOneMod5Stat 3 = 8 / 15 := rfl
  have v4 : fiveNPlusOneMod5Stat 4 = 4 / 15 := rfl
  constructor
  · apply funext
    apply zmod5_cases
    · rw [e0, v0]; norm_num
    · rw [e1, v1, v2]; norm_num
    · rw [e2, v2, v4]; norm_num
    · rw [e3, v0, v1, v2, v3, v4]; norm_num
    · rw [e4, v3, v4]; norm_num
  · rw [sum_zmod_five, v0, v1, v2, v3, v4]; norm_num

theorem fiveNPlusOneMW_mod5_stationary_unique (π : ZMod 5 → ℝ)
    (hstat : mwTransferOp fiveNPlusOneMW 5 π = π) (hsum : ∑ a : ZMod 5, π a = 1) :
    π = fiveNPlusOneMod5Stat := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := fiveNPlusOneMW_mod5_eval π
  have h0 : mwTransferOp fiveNPlusOneMW 5 π 0 = π 0 := congrFun hstat 0
  have h1 : mwTransferOp fiveNPlusOneMW 5 π 1 = π 1 := congrFun hstat 1
  have h2 : mwTransferOp fiveNPlusOneMW 5 π 2 = π 2 := congrFun hstat 2
  have h3 : mwTransferOp fiveNPlusOneMW 5 π 3 = π 3 := congrFun hstat 3
  have h4 : mwTransferOp fiveNPlusOneMW 5 π 4 = π 4 := congrFun hstat 4
  rw [sum_zmod_five] at hsum
  have v0 : fiveNPlusOneMod5Stat 0 = 0 := rfl
  have v1 : fiveNPlusOneMod5Stat 1 = 1 / 15 := rfl
  have v2 : fiveNPlusOneMod5Stat 2 = 2 / 15 := rfl
  have v3 : fiveNPlusOneMod5Stat 3 = 8 / 15 := rfl
  have v4 : fiveNPlusOneMod5Stat 4 = 4 / 15 := rfl
  apply funext
  apply zmod5_cases
  · rw [v0]; linarith
  · rw [v1]; linarith
  · rw [v2]; linarith
  · rw [v3]; linarith
  · rw [v4]; linarith

/-- 3. **Matthews–Watts 3-Branch Contractive Map** (`d = 3`, `m = (1, 2, 11)`, `r = (0, 2, 1)`):
`∏ |m_i| = 22 < 27 = 3^3`. -/
def matthewsWattsContractive3 : MatthewsWattsMap where
  d := 3
  hd := by decide
  m := fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 11
  hm_ne := by intro i; fin_cases i <;> decide
  r := fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 1
  hcong := by intro i; fin_cases i <;> decide

theorem matthewsWattsContractive3_isCoprime : matthewsWattsContractive3.IsCoprime := by
  intro i; fin_cases i <;> decide

theorem matthewsWattsContractive3_isContractive : matthewsWattsContractive3.IsContractive := by
  unfold MatthewsWattsMap.IsContractive
  decide

theorem matthewsWattsContractive3_stoppingTime_power_saving :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
            ((mwIter matthewsWattsContractive3 k (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ (1 - η))).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) :=
  mw_contractive_stoppingTime_power_saving matthewsWattsContractive3
    matthewsWattsContractive3_isCoprime matthewsWattsContractive3_isContractive

theorem matthewsWattsContractive3_stoppingTime_natDensityOne :
    HasNatDensityOne (fun n : ℕ =>
      ∃ k : ℕ, 1 ≤ k ∧ (mwIter matthewsWattsContractive3 k (n : ℤ)).natAbs < n) :=
  mw_contractive_stoppingTime_natDensityOne matthewsWattsContractive3
    matthewsWattsContractive3_isCoprime matthewsWattsContractive3_isContractive

theorem matthewsWattsContractive3_explicit_cycles :
    mwIter matthewsWattsContractive3 1 0 = 0 ∧
      mwIter matthewsWattsContractive3 1 (-2) = -2 ∧
      mwIter matthewsWattsContractive3 3 2 = 2 ∧
      mwIter matthewsWattsContractive3 3 (-15) = -15 := by
  decide

/-- Exact unique non-uniform stationary distribution `(2/3, 1/3)` of `matthewsWattsContractive3`
modulo `2` (where `gcd(m_1, 2) = gcd(2, 2) = 2 > 1`), reached in a SINGLE step from every
probability vector! -/
noncomputable def mwContractive3Mod2Stat (a : ZMod 2) : ℝ :=
  match a.val with
  | 0 => 2 / 3
  | _ => 1 / 3

theorem matthewsWattsContractive3_mod2_oneStep (π : ZMod 2 → ℝ) (hsum : ∑ a : ZMod 2, π a = 1) :
    mwTransferOp matthewsWattsContractive3 2 π = mwContractive3Mod2Stat := by
  have htab0 : ∀ a : ZMod 2, mwModBranchStep matthewsWattsContractive3 2 ⟨0, by decide⟩ a = a := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsWattsContractive3 (by decide); revert a; decide
  have htab1 : ∀ a : ZMod 2, mwModBranchStep matthewsWattsContractive3 2 ⟨1, by decide⟩ a = 0 := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsWattsContractive3 (by decide); revert a; decide
  have htab2 : ∀ a : ZMod 2, mwModBranchStep matthewsWattsContractive3 2 ⟨2, by decide⟩ a = a + 1 := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsWattsContractive3 (by decide); revert a; decide
  have h01 : (0 : ZMod 2) + 1 = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [sum_zmod_two] at hsum
  have v0 : mwContractive3Mod2Stat 0 = 2 / 3 := rfl
  have v1 : mwContractive3Mod2Stat 1 = 1 / 3 := rfl
  apply funext
  apply zmod2_cases
  · rw [mwTransferOp_d3 matthewsWattsContractive3 rfl 2 π 0, sum_zmod_two, v0]
    simp only [htab0, htab1, htab2, h01, h11, zmod_eq_iff_val, ZMod.val_zero, ZMod.val_one]
    norm_num
    linarith
  · rw [mwTransferOp_d3 matthewsWattsContractive3 rfl 2 π 1, sum_zmod_two, v1]
    simp only [htab0, htab1, htab2, h01, h11, zmod_eq_iff_val, ZMod.val_zero, ZMod.val_one]
    norm_num
    linarith

theorem matthewsWattsContractive3_mod2_stationary :
    mwTransferOp matthewsWattsContractive3 2 mwContractive3Mod2Stat = mwContractive3Mod2Stat ∧
      ∑ a : ZMod 2, mwContractive3Mod2Stat a = 1 := by
  have hsum : ∑ a : ZMod 2, mwContractive3Mod2Stat a = 1 := by
    rw [sum_zmod_two]
    have v0 : mwContractive3Mod2Stat 0 = 2 / 3 := rfl
    have v1 : mwContractive3Mod2Stat 1 = 1 / 3 := rfl
    rw [v0, v1]; norm_num
  exact ⟨matthewsWattsContractive3_mod2_oneStep _ hsum, hsum⟩

/-- 4. **Matthews–Watts 3-Branch Expansive Map** (`d = 3`, `m = (1, 4, 7)`, `r = (0, 1, 2)`):
`∏ |m_i| = 28 > 27 = 3^3`. -/
def matthewsWattsExpansive3 : MatthewsWattsMap where
  d := 3
  hd := by decide
  m := fun i => match i.val with | 0 => 1 | 1 => 4 | _ => 7
  hm_ne := by intro i; fin_cases i <;> decide
  r := fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 2
  hcong := by intro i; fin_cases i <;> decide

theorem matthewsWattsExpansive3_isCoprime : matthewsWattsExpansive3.IsCoprime := by
  intro i; fin_cases i <;> decide

theorem matthewsWattsExpansive3_isExpansive : matthewsWattsExpansive3.IsExpansive := by
  unfold MatthewsWattsMap.IsExpansive
  decide

theorem matthewsWattsExpansive3_growth_power_saving :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ (1 ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
            (n : ℝ) ^ (1 + η) ≤
              ((mwIter matthewsWattsExpansive3 (Nat.floor (c₀ * Real.log (X : ℝ))) (n : ℤ)).natAbs : ℝ)))).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) :=
  mw_expansive_growth_power_saving matthewsWattsExpansive3
    matthewsWattsExpansive3_isCoprime matthewsWattsExpansive3_isExpansive

theorem matthewsWattsExpansive3_growth_natDensityOne :
    ∃ η : ℝ, 0 < η ∧ HasNatDensityOne (fun n : ℕ =>
      ∃ k : ℕ, 1 ≤ k ∧ (n : ℝ) ^ (1 + η) ≤ ((mwIter matthewsWattsExpansive3 k (n : ℤ)).natAbs : ℝ)) :=
  mw_expansive_growth_natDensityOne matthewsWattsExpansive3
    matthewsWattsExpansive3_isCoprime matthewsWattsExpansive3_isExpansive

theorem matthewsWattsExpansive3_explicit_cycles :
    mwIter matthewsWattsExpansive3 1 0 = 0 ∧
      mwIter matthewsWattsExpansive3 1 1 = 1 ∧
      mwIter matthewsWattsExpansive3 2 (-3) = -3 ∧
      mwIter matthewsWattsExpansive3 3 11 = 11 ∧
      mwIter matthewsWattsExpansive3 3 13 = 13 := by
  decide

/-- Odd integers are forward-invariant under `matthewsWattsExpansive3`, explaining why
`1 mod 2` is an absorbing state with unique mod-2 stationary vector `(0, 1)`. -/
theorem matthewsWattsExpansive3_odd_invariant (x : ℤ) (hodd : x % 2 = 1) :
    mwStep matthewsWattsExpansive3 x % 2 = 1 := by
  have hmul : (3 : ℤ) * mwStep matthewsWattsExpansive3 x =
      matthewsWattsExpansive3.m (mwBranch matthewsWattsExpansive3 x) * x -
        matthewsWattsExpansive3.r (mwBranch matthewsWattsExpansive3 x) :=
    mwStep_mul_d matthewsWattsExpansive3 x
  generalize hi : mwBranch matthewsWattsExpansive3 x = i at hmul
  fin_cases i
  · change (3 : ℤ) * mwStep matthewsWattsExpansive3 x = 1 * x - 0 at hmul; omega
  · change (3 : ℤ) * mwStep matthewsWattsExpansive3 x = 4 * x - 1 at hmul; omega
  · change (3 : ℤ) * mwStep matthewsWattsExpansive3 x = 7 * x - 2 at hmul; omega

/-- Exact unique non-uniform absorbing stationary distribution `(0, 1)` of
`matthewsWattsExpansive3` modulo `2` (where `gcd(m_1, 2) = gcd(4, 2) = 2 > 1`). -/
noncomputable def mwExpansive3Mod2Stat (a : ZMod 2) : ℝ :=
  match a.val with
  | 0 => 0
  | _ => 1

private theorem matthewsWattsExpansive3_mod2_eval (π : ZMod 2 → ℝ) :
    mwTransferOp matthewsWattsExpansive3 2 π 0 = (2 / 3) * π 0 ∧
      mwTransferOp matthewsWattsExpansive3 2 π 1 = (1 / 3) * π 0 + π 1 := by
  have htab0 : ∀ a : ZMod 2, mwModBranchStep matthewsWattsExpansive3 2 ⟨0, by decide⟩ a = a := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsWattsExpansive3 (by decide); revert a; decide
  have htab1 : ∀ a : ZMod 2, mwModBranchStep matthewsWattsExpansive3 2 ⟨1, by decide⟩ a = 1 := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsWattsExpansive3 (by decide); revert a; decide
  have htab2 : ∀ a : ZMod 2, mwModBranchStep matthewsWattsExpansive3 2 ⟨2, by decide⟩ a = a := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsWattsExpansive3 (by decide); revert a; decide
  refine ⟨?_, ?_⟩ <;>
  · rw [mwTransferOp_d3 matthewsWattsExpansive3 rfl 2 π _, sum_zmod_two]
    simp only [htab0, htab1, htab2, zmod_eq_iff_val, ZMod.val_zero, ZMod.val_one]
    norm_num
    ring

theorem matthewsWattsExpansive3_mod2_stationary :
    mwTransferOp matthewsWattsExpansive3 2 mwExpansive3Mod2Stat = mwExpansive3Mod2Stat ∧
      ∑ a : ZMod 2, mwExpansive3Mod2Stat a = 1 := by
  obtain ⟨e0, e1⟩ := matthewsWattsExpansive3_mod2_eval mwExpansive3Mod2Stat
  have v0 : mwExpansive3Mod2Stat 0 = 0 := rfl
  have v1 : mwExpansive3Mod2Stat 1 = 1 := rfl
  constructor
  · apply funext
    apply zmod2_cases
    · rw [e0, v0]; norm_num
    · rw [e1, v0, v1]; norm_num
  · rw [sum_zmod_two, v0, v1]; norm_num

theorem matthewsWattsExpansive3_mod2_stationary_unique (π : ZMod 2 → ℝ)
    (hstat : mwTransferOp matthewsWattsExpansive3 2 π = π) (hsum : ∑ a : ZMod 2, π a = 1) :
    π = mwExpansive3Mod2Stat := by
  obtain ⟨e0, _⟩ := matthewsWattsExpansive3_mod2_eval π
  have h0 : mwTransferOp matthewsWattsExpansive3 2 π 0 = π 0 := congrFun hstat 0
  rw [sum_zmod_two] at hsum
  have v0 : mwExpansive3Mod2Stat 0 = 0 := rfl
  have v1 : mwExpansive3Mod2Stat 1 = 1 := rfl
  apply funext
  apply zmod2_cases
  · rw [v0]; linarith
  · rw [v1]; linarith

/-- 5. **Shifted Expansive `(1, 4, 7)` Sibling** (`d = 3`, `m = (1, 4, 7)`, `r = (0, 1, 5)`):
same slopes `28 > 27`, shifting `r_2 = 2 ↦ 5` breaks odd-invariance and produces the exact
non-uniform `(1/3, 2/3)` stationary distribution on `ZMod 2` in a single step! -/
def matthewsWattsExpansive3Skew : MatthewsWattsMap where
  d := 3
  hd := by decide
  m := fun i => match i.val with | 0 => 1 | 1 => 4 | _ => 7
  hm_ne := by intro i; fin_cases i <;> decide
  r := fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 5
  hcong := by intro i; fin_cases i <;> decide

theorem matthewsWattsExpansive3Skew_isCoprime : matthewsWattsExpansive3Skew.IsCoprime := by
  intro i; fin_cases i <;> decide

theorem matthewsWattsExpansive3Skew_isExpansive : matthewsWattsExpansive3Skew.IsExpansive := by
  unfold MatthewsWattsMap.IsExpansive
  decide

noncomputable def mwExpansive3SkewMod2Stat (a : ZMod 2) : ℝ :=
  match a.val with
  | 0 => 1 / 3
  | _ => 2 / 3

theorem matthewsWattsExpansive3Skew_mod2_oneStep (π : ZMod 2 → ℝ) (hsum : ∑ a : ZMod 2, π a = 1) :
    mwTransferOp matthewsWattsExpansive3Skew 2 π = mwExpansive3SkewMod2Stat := by
  have htab0 : ∀ a : ZMod 2, mwModBranchStep matthewsWattsExpansive3Skew 2 ⟨0, by decide⟩ a = a := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsWattsExpansive3Skew (by decide); revert a; decide
  have htab1 : ∀ a : ZMod 2, mwModBranchStep matthewsWattsExpansive3Skew 2 ⟨1, by decide⟩ a = 1 := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsWattsExpansive3Skew (by decide); revert a; decide
  have htab2 : ∀ a : ZMod 2, mwModBranchStep matthewsWattsExpansive3Skew 2 ⟨2, by decide⟩ a = a + 1 := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsWattsExpansive3Skew (by decide); revert a; decide
  have h01 : (0 : ZMod 2) + 1 = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [sum_zmod_two] at hsum
  have v0 : mwExpansive3SkewMod2Stat 0 = 1 / 3 := rfl
  have v1 : mwExpansive3SkewMod2Stat 1 = 2 / 3 := rfl
  apply funext
  apply zmod2_cases
  · rw [mwTransferOp_d3 matthewsWattsExpansive3Skew rfl 2 π 0, sum_zmod_two, v0]
    simp only [htab0, htab1, htab2, h01, h11, zmod_eq_iff_val, ZMod.val_zero, ZMod.val_one]
    norm_num
    linarith
  · rw [mwTransferOp_d3 matthewsWattsExpansive3Skew rfl 2 π 1, sum_zmod_two, v1]
    simp only [htab0, htab1, htab2, h01, h11, zmod_eq_iff_val, ZMod.val_zero, ZMod.val_one]
    norm_num
    linarith

theorem matthewsWattsExpansive3Skew_mod2_stationary :
    mwTransferOp matthewsWattsExpansive3Skew 2 mwExpansive3SkewMod2Stat = mwExpansive3SkewMod2Stat ∧
      ∑ a : ZMod 2, mwExpansive3SkewMod2Stat a = 1 := by
  have hsum : ∑ a : ZMod 2, mwExpansive3SkewMod2Stat a = 1 := by
    rw [sum_zmod_two]
    have v0 : mwExpansive3SkewMod2Stat 0 = 1 / 3 := rfl
    have v1 : mwExpansive3SkewMod2Stat 1 = 2 / 3 := rfl
    rw [v0, v1]; norm_num
  exact ⟨matthewsWattsExpansive3Skew_mod2_oneStep _ hsum, hsum⟩

/-- 6. **Matthews (1984) Classic Expansive 3-Branch Map (`matthewsLupei3`)**
(`d = 3`, `m = (7, 7, 1)`, `r = (0, -2, 2)`): `∏ |m_i| = 49 > 27 = 3^3`. -/
def matthewsLupei3 : MatthewsWattsMap where
  d := 3
  hd := by decide
  m := fun i => match i.val with | 0 => 7 | 1 => 7 | _ => 1
  hm_ne := by intro i; fin_cases i <;> decide
  r := fun i => match i.val with | 0 => 0 | 1 => -2 | _ => 2
  hcong := by intro i; fin_cases i <;> decide

theorem matthewsLupei3_isCoprime : matthewsLupei3.IsCoprime := by
  intro i; fin_cases i <;> decide

theorem matthewsLupei3_isExpansive : matthewsLupei3.IsExpansive := by
  unfold MatthewsWattsMap.IsExpansive
  decide

theorem matthewsLupei3_growth_power_saving :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ (1 ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
            (n : ℝ) ^ (1 + η) ≤
              ((mwIter matthewsLupei3 (Nat.floor (c₀ * Real.log (X : ℝ))) (n : ℤ)).natAbs : ℝ)))).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) :=
  mw_expansive_growth_power_saving matthewsLupei3 matthewsLupei3_isCoprime matthewsLupei3_isExpansive

theorem matthewsLupei3_growth_natDensityOne :
    ∃ η : ℝ, 0 < η ∧ HasNatDensityOne (fun n : ℕ =>
      ∃ k : ℕ, 1 ≤ k ∧ (n : ℝ) ^ (1 + η) ≤ ((mwIter matthewsLupei3 k (n : ℤ)).natAbs : ℝ)) :=
  mw_expansive_growth_natDensityOne matthewsLupei3 matthewsLupei3_isCoprime matthewsLupei3_isExpansive

/-- Explicit positive and negative cycles of `matthewsLupei3`:
`1` (`k = 5`), `9` (`k = 7`), `10` (`k = 7`), `-3` (`k = 2`), `-2` (`k = 2`). -/
theorem matthewsLupei3_explicit_cycles :
    mwIter matthewsLupei3 1 0 = 0 ∧
      mwIter matthewsLupei3 1 (-1) = -1 ∧
      mwIter matthewsLupei3 2 (-3) = -3 ∧
      mwIter matthewsLupei3 2 (-2) = -2 ∧
      mwIter matthewsLupei3 5 1 = 1 ∧
      mwIter matthewsLupei3 7 9 = 9 ∧
      mwIter matthewsLupei3 7 10 = 10 := by
  decide

/-- Parity invariance of `matthewsLupei3` (`mwStep matthewsLupei3 x % 2 = x % 2`), giving a
reducible mod-2 Markov chain where EVERY distribution on `ZMod 2` is stationary. -/
theorem matthewsLupei3_mod2_parity_invariant (x : ℤ) :
    mwStep matthewsLupei3 x % 2 = x % 2 := by
  have hmul : (3 : ℤ) * mwStep matthewsLupei3 x =
      matthewsLupei3.m (mwBranch matthewsLupei3 x) * x -
        matthewsLupei3.r (mwBranch matthewsLupei3 x) :=
    mwStep_mul_d matthewsLupei3 x
  generalize hi : mwBranch matthewsLupei3 x = i at hmul
  fin_cases i
  · change (3 : ℤ) * mwStep matthewsLupei3 x = 7 * x - 0 at hmul; omega
  · change (3 : ℤ) * mwStep matthewsLupei3 x = 7 * x - (-2) at hmul; omega
  · change (3 : ℤ) * mwStep matthewsLupei3 x = 1 * x - 2 at hmul; omega

theorem matthewsLupei3_mod2_all_stationary (π : ZMod 2 → ℝ) :
    mwTransferOp matthewsLupei3 2 π = π := by
  have htab0 : ∀ a : ZMod 2, mwModBranchStep matthewsLupei3 2 ⟨0, by decide⟩ a = a := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsLupei3 (by decide); revert a; decide
  have htab1 : ∀ a : ZMod 2, mwModBranchStep matthewsLupei3 2 ⟨1, by decide⟩ a = a := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsLupei3 (by decide); revert a; decide
  have htab2 : ∀ a : ZMod 2, mwModBranchStep matthewsLupei3 2 ⟨2, by decide⟩ a = a := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsLupei3 (by decide); revert a; decide
  apply funext
  apply zmod2_cases <;>
  · rw [mwTransferOp_d3 matthewsLupei3 rfl 2 π _, sum_zmod_two]
    simp only [htab0, htab1, htab2, zmod_eq_iff_val, ZMod.val_zero, ZMod.val_one]
    norm_num
    ring

/-- Exact non-uniform stationary distribution `(123/364, 15/364, 5/364, 135/364, 41/364, 45/364, 0)`
of `matthewsLupei3` modulo `7` (where `gcd(7, 7) = 7 > 1`). -/
noncomputable def matthewsLupei3Mod7Stat (a : ZMod 7) : ℝ :=
  match a.val with
  | 0 => 123 / 364
  | 1 => 15 / 364
  | 2 => 5 / 364
  | 3 => 135 / 364
  | 4 => 41 / 364
  | 5 => 45 / 364
  | _ => 0

theorem matthewsLupei3_mod7_stationary :
    mwTransferOp matthewsLupei3 7 matthewsLupei3Mod7Stat = matthewsLupei3Mod7Stat ∧
      ∑ a : ZMod 7, matthewsLupei3Mod7Stat a = 1 := by
  have htab0 : ∀ a : ZMod 7, mwModBranchStep matthewsLupei3 7 ⟨0, by decide⟩ a = 0 := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsLupei3 (by decide); revert a; decide
  have htab1 : ∀ a : ZMod 7, mwModBranchStep matthewsLupei3 7 ⟨1, by decide⟩ a = 3 := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsLupei3 (by decide); revert a; decide
  have htab2 : ∀ a : ZMod 7, mwModBranchStep matthewsLupei3 7 ⟨2, by decide⟩ a = 5 * a + 4 := by
    intro a; apply mwModBranchStep_eq_of_mul matthewsLupei3 (by decide); revert a; decide
  have h50 : (5 : ZMod 7) * 0 + 4 = 4 := by decide
  have h51 : (5 : ZMod 7) * 1 + 4 = 2 := by decide
  have h52 : (5 : ZMod 7) * 2 + 4 = 0 := by decide
  have h53 : (5 : ZMod 7) * 3 + 4 = 5 := by decide
  have h54 : (5 : ZMod 7) * 4 + 4 = 3 := by decide
  have h55 : (5 : ZMod 7) * 5 + 4 = 1 := by decide
  have h56 : (5 : ZMod 7) * 6 + 4 = 6 := by decide
  have v0 : matthewsLupei3Mod7Stat 0 = 123 / 364 := rfl
  have v1 : matthewsLupei3Mod7Stat 1 = 15 / 364 := rfl
  have v2 : matthewsLupei3Mod7Stat 2 = 5 / 364 := rfl
  have v3 : matthewsLupei3Mod7Stat 3 = 135 / 364 := rfl
  have v4 : matthewsLupei3Mod7Stat 4 = 41 / 364 := rfl
  have v5 : matthewsLupei3Mod7Stat 5 = 45 / 364 := rfl
  have v6 : matthewsLupei3Mod7Stat 6 = 0 := rfl
  have hv1 : (1 : ZMod 7).val = 1 := rfl
  constructor
  · apply funext
    apply zmod7_cases <;>
    · rw [mwTransferOp_d3 matthewsLupei3 rfl 7 matthewsLupei3Mod7Stat _, sum_zmod_seven]
      simp only [htab0, htab1, htab2, h50, h51, h52, h53, h54, h55, h56, zmod_eq_iff_val,
        ZMod.val_zero, hv1, ZMod.val_ofNat, v0, v1, v2, v3, v4, v5, v6]
      norm_num
  · rw [sum_zmod_seven, v0, v1, v2, v3, v4, v5, v6]
    norm_num

end Pillar5CyclesAndInstances
