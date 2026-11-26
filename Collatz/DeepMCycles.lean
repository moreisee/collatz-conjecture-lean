module

public import Collatz.DeepCycleBound
public import Collatz.LinearFormLog
public import Collatz.MCycleFiniteness
public import Collatz.RealInterpDet

import Collatz.ZeroEstimate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Sided Effective Linear Forms in `Real.log 2`, `Real.log 3` and Unconditional Deep `m`-Cycles (`m ≤ 18`)

This file extends Route C (`Collatz/LinearFormLog.lean`) in two major directions, **100% unconditionally**
(standard Lean foundations only):

1. **Full Two-Sided Effective Baker-Type Linear Form in `Real.log 2` and `Real.log 3` (All `k ≥ 1, S ≥ 1`)**:
   - Reverse-side Schneider–Rolle–Resultant determinant bound `schneider_det_abs_le_rev` for `2 ^ S < 3 ^ k`
     (`Λ' = k * Real.log 3 - S * Real.log 2 ≥ 0`), via column-telescoping perturbation (`abs_det_sub_le_of_col_perturbation`).
   - Effective reverse-side bound `linear_form_log2_log3_rev_effective` (`k ≥ 2 ^ 43`, coprime) and 2-step
     reverse continued-fraction push `cf_rev_push_to_3e24_of_pow_div30` to `3.47 × 10 ^ 24`.
   - **`linear_form_log2_log3_two_sided`**: for EVERY `1 ≤ k`, `1 ≤ S`,
     `Real.exp (-60000 * (Nat.log2 k + 1) ^ 4) ≤ |S * Real.log 2 - k * Real.log 3|`
     (plus `linear_form_log2_log3_two_sided_max`, `linear_form_log2_log3_two_sided_div30`, and the
     pure-power difference bound `abs_two_pow_sub_three_pow_lower_bound`).

2. **Sharp Real-Log Simons–de Weger Height Bound, Arc-Partition Order-Statistic Bound, & Unconditional Elimination of ALL Nontrivial `m`-Cycles for `1 ≤ m ≤ 18`**:
   - **`mCycle_sharp_real_log_height`**: replaces the crude `3 ^ 5 < 2 ^ 8` rationalizer with the exact
     real-logarithm chaining inequality
     `C.K * (Real.log 3 - Real.log 2) ≤ ((Real.log 3 / Real.log 2) ^ m - 1) * Real.log (C.x i₀ + 1)`
     for every `C : MCycle m` (`m ≥ 1`).
   - **`mCycle_log_gap_lt_sum_inv`** & **`mCycle_arc_partition_height`**: sharp subset arc-partition
     height inequality bounding `C.K` in terms of ANY nonempty subset `S ⊆ Fin m` of small local minima.
   - Unified unimodular semiconvergent Farey bootstrap combined with `linear_form_log2_log3_baker_unconditional`,
     proving **`no_nontrivial_mCycle_le_15_unconditional`** (pure `θ_m`) and
     **`no_nontrivial_mCycle_le_18_unconditional`** (exact mathematical wall at `N = 917,504` via arc-partition
     order statistics, covering ALL `1 ≤ m ≤ 18` plus named corollaries for `m = 7..18`)!
-/

@[expose] public section

open scoped BigOperators

/-!
## 1. Reverse-Side Schneider Perturbation Bound (`2 ^ S < 3 ^ k`)
-/

section ReverseSchneiderDet

private theorem abs_exp_sub_one_le_two_mul {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    |Real.exp z - 1| ≤ 2 * z := by
  have hge1 : 1 ≤ Real.exp z := Real.one_le_exp hz0
  rw [abs_of_nonneg (by linarith)]
  have hneg : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  have h1mz_pos : 0 < 1 - z := by linarith
  have hexp_le : Real.exp z ≤ (1 - z)⁻¹ := by
    have hinv := inv_anti₀ h1mz_pos hneg
    rwa [Real.exp_neg, inv_inv] at hinv
  have hrat : (1 - z)⁻¹ ≤ 1 + 2 * z := by
    rw [inv_le_comm₀ h1mz_pos (by linarith)]
    have hmul : (1 + 2 * z) * (1 - z) = 1 + z * (1 - 2 * z) := by ring
    have hprod_ge1 : 1 ≤ (1 + 2 * z) * (1 - z) := by nlinarith
    have h1 : (1 + 2 * z)⁻¹ * 1 ≤ (1 + 2 * z)⁻¹ * ((1 + 2 * z) * (1 - z)) :=
      mul_le_mul_of_nonneg_left hprod_ge1 (by positivity)
    rw [mul_one, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at h1
    exact h1
  linarith

private theorem sum_finProd_fst_deep (K L : ℕ) :
    (∑ j : Fin (K * L), (finProdFinEquiv.symm j).1.1) = L * (K * (K - 1) / 2) := by
  rw [Fintype.sum_equiv (finProdFinEquiv.symm) _ (fun p : Fin K × Fin L => p.1.1) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ => i) K]
  have h2 := Finset.sum_range_id_mul_two K
  have hdiv : ∑ i ∈ Finset.range K, i = K * (K - 1) / 2 := by omega
  rw [hdiv]

private theorem sum_finProd_snd_deep (K L : ℕ) :
    (∑ j : Fin (K * L), (finProdFinEquiv.symm j).2.1) = K * (L * (L - 1) / 2) := by
  rw [Fintype.sum_equiv (finProdFinEquiv.symm) _ (fun p : Fin K × Fin L => p.2.1) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i) L]
  have h2 := Finset.sum_range_id_mul_two L
  have hdiv : ∑ i ∈ Finset.range L, i = L * (L - 1) / 2 := by omega
  rw [hdiv]

/-- **Reverse-Side Combined Real-Variable Schneider Determinant Upper Bound**:
for `Λ' = k * Real.log 3 - S * Real.log 2 ≥ 0` with `((K - 1) * S₀ / k) * Λ' ≤ 1 / (2 * M)`,
we obtain `|det A| ≤ U₀ + 4 * U_pert * Λ'`. -/
theorem schneider_det_abs_le_rev {k S K L S₀ : ℕ}
    (hk : 0 < k) (hK : 1 ≤ K) (hL : 1 ≤ L)
    {X : ℝ} (hX : 0 < X)
    (hΛ' : 0 ≤ (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2)
    (hsmall : ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) *
      ((k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) ≤ 1 / (2 * ((K * L : ℕ) : ℝ)))
    (pts : Fin (K * L) → ℕ × ℕ)
    (hS₀ : ∀ i, (pts i).2 ≤ S₀)
    (ht_inj : Function.Injective (fun i : Fin (K * L) =>
      ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2))
    (ht_bnd : ∀ i : Fin (K * L),
      |((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2| ≤ X / 2) :
    let M := K * L
    let a := ((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4
    let Λ' := (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2
    |(schneiderRealMatrix k S K L pts).det| ≤
      (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
        (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (∏ i : Fin M, rowMax a L i.1) +
      4 * ((M : ℝ) * Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * Λ')) := by
  intro M a Λ'
  have hM_pos : 0 < M := Nat.mul_pos hK hL
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hMR_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos
  let t : Fin M → ℝ := fun i =>
    ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2
  let P : ℝ :=
    (k : ℝ) ^ (K * (L * (L - 1) / 2)) *
      Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ))
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  let B := schneiderPerturbedCenteredMatrix k S K L pts t
  let B₀ := schneiderCenteredMatrix K L t
  have hdetA : (schneiderRealMatrix k S K L pts).det = P * B.det :=
    schneiderRealMatrix_det_eq hk X pts
  have htri : |(schneiderRealMatrix k S K L pts).det| ≤ P * |B₀.det| + P * |B.det - B₀.det| := by
    rw [hdetA, abs_mul, abs_of_pos hP_pos, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hP_pos)
    have : B.det = B₀.det + (B.det - B₀.det) := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  -- Part 1: Unperturbed bound via `schneider_centered_det_bound`.
  have hpart1 : P * |B₀.det| ≤
      (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
        (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (∏ i : Fin M, rowMax a L i.1) := by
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
    calc
      P * |B₀.det| ≤ _ := hmul
      _ = (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
            ((k : ℝ) ^ (K * (L * (L - 1) / 2)) * (3 * X / 4) ^ (K * (L * (L - 1) / 2))) *
            (Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
              Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ))) *
            (∏ i : Fin M, rowMax a L i.1) := by dsimp only [P]; ring
      _ = _ := by rw [hpow_comb, hexp_comb]
  -- Part 2: Reverse-sign column-telescoping perturbation bound.
  let δ : ℝ := 1 / (2 * (M : ℝ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  let C₀ : Fin M → ℝ := fun j =>
    let p := finProdFinEquiv.symm j
    (X / 2) ^ p.2.1 * Real.exp ((p.1.1 : ℝ) * Real.log 2 * (X / 2))
  let C : Fin M → ℝ := fun j => Real.exp δ * C₀ j
  let ε' : ℝ := ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * Λ'
  have hC₀_nn : ∀ j, 0 ≤ C₀ j := fun j => by dsimp only [C₀]; positivity
  have hC_nn : ∀ j, 0 ≤ C j := fun j => by dsimp only [C]; exact mul_nonneg (le_of_lt (Real.exp_pos _)) (hC₀_nn j)
  have hε'_nn : 0 ≤ ε' := by dsimp only [ε']; positivity
  have hε'_le_δ : ε' ≤ δ := hsmall
  have hB₀_C₀ : ∀ i j, |B₀ i j| ≤ C₀ j := by
    intro i j
    simp only [B₀, schneiderCenteredMatrix, C₀, Matrix.of_apply, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)]
    have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
    apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ht_bnd i) _)
    · apply Real.exp_le_exp.mpr
      have ht_hi : t i ≤ X / 2 := (abs_le.mp (ht_bnd i)).2
      exact mul_le_mul_of_nonneg_left ht_hi (by positivity)
    · exact le_of_lt (Real.exp_pos _)
    · positivity
  have hB₀_bnd : ∀ i j, |B₀ i j| ≤ C j := by
    intro i j
    have h1 : 1 ≤ Real.exp δ := Real.one_le_exp (le_of_lt hδ_pos)
    calc
      |B₀ i j| ≤ C₀ j := hB₀_C₀ i j
      _ = 1 * C₀ j := (one_mul _).symm
      _ ≤ Real.exp δ * C₀ j := mul_le_mul_of_nonneg_right h1 (hC₀_nn j)
  have hz_bound : ∀ i j : Fin M,
      let z := ((finProdFinEquiv.symm j).1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) * Λ'
      0 ≤ z ∧ z ≤ ε' := by
    intro i j
    constructor
    · positivity
    · dsimp only [ε']
      have hp1 : ((finProdFinEquiv.symm j).1.1 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := (finProdFinEquiv.symm j).1.2; omega :
          (finProdFinEquiv.symm j).1.1 ≤ K - 1)
      have hs : ((pts i).2 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀ i
      have hmul1 := mul_le_mul hp1 hs (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul1 (Nat.cast_nonneg k)) hΛ'
  have hB_eq : ∀ i j : Fin M,
      B i j = B₀ i j * Real.exp (((finProdFinEquiv.symm j).1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) * Λ') := by
    intro i j
    simp only [B, B₀, schneiderPerturbedCenteredMatrix, schneiderCenteredMatrix, Matrix.of_apply]
    congr 2
    dsimp only [Λ']
    ring
  have hB_bnd : ∀ i j, |B i j| ≤ C j := by
    intro i j
    rw [hB_eq i j, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hz := hz_bound i j
    have hexp_le : Real.exp (((finProdFinEquiv.symm j).1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) * Λ') ≤
        Real.exp δ := Real.exp_le_exp.mpr (le_trans hz.2 hε'_le_δ)
    calc
      |B₀ i j| * Real.exp _ ≤ C₀ j * Real.exp δ :=
          mul_le_mul (hB₀_C₀ i j) hexp_le (le_of_lt (Real.exp_pos _)) (hC₀_nn j)
      _ = C j := mul_comm _ _
  have hdiff_bnd : ∀ i j, |B i j - B₀ i j| ≤ (2 * ε') * C j := by
    intro i j
    set z : ℝ := ((finProdFinEquiv.symm j).1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) * Λ'
    have hz := hz_bound i j
    have heq : B i j - B₀ i j = B₀ i j * (Real.exp z - 1) := by
      rw [hB_eq i j]; ring
    rw [heq, abs_mul]
    have hdiff_z : |Real.exp z - 1| ≤ 2 * z :=
      abs_exp_sub_one_le_two_mul hz.1 (le_trans (le_trans hz.2 hε'_le_δ) hδ_le_half)
    calc
      |B₀ i j| * |Real.exp z - 1|
          ≤ C j * (2 * z) := mul_le_mul (hB₀_bnd i j) hdiff_z (abs_nonneg _) (hC_nn j)
      _ ≤ C j * (2 * ε') := mul_le_mul_of_nonneg_left (by linarith [hz.2]) (hC_nn j)
      _ = (2 * ε') * C j := mul_comm _ _
  have hpert_B := abs_det_sub_le_of_col_perturbation B B₀ C (2 * ε') hC_nn (by positivity)
    hB_bnd hB₀_bnd hdiff_bnd
  have hC₀_prod : (∏ j : Fin M, C₀ j) =
      (X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) := by
    dsimp only [C₀]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_finProd_snd_deep K L, ← Real.exp_sum]
    congr 2
    have hsum :
        (∑ j : Fin M, ((finProdFinEquiv.symm j).1.1 : ℝ) * Real.log 2 * (X / 2)) =
        (X / 2) * Real.log 2 * ((∑ j : Fin M, (finProdFinEquiv.symm j).1.1 : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hsum, sum_finProd_fst_deep K L]
  have hC_prod_le : (∏ j : Fin M, C j) ≤ 2 * (∏ j : Fin M, C₀ j) := by
    have hprod_eq : (∏ j : Fin M, C j) = (Real.exp δ) ^ M * (∏ j : Fin M, C₀ j) := by
      dsimp only [C]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq]
    have hexp_M : (Real.exp δ) ^ M = Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp only [δ]
      field_simp [ne_of_gt hMR_pos]
    have hehalf_le2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      by_contra hgt
      push Not at hgt
      have hsq : (2 : ℝ) ^ 2 < (Real.exp (1 / 2 : ℝ)) ^ 2 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [h2] at hsq
      have := Real.exp_one_lt_d9
      norm_num at hsq
      linarith
    rw [hexp_M]
    exact mul_le_mul_of_nonneg_right hehalf_le2 (Finset.prod_nonneg (fun j _ => hC₀_nn j))
  have hpart2 : P * |B.det - B₀.det| ≤
      4 * ((M : ℝ) * Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * ε') := by
    have h1 : |B.det - B₀.det| ≤ (M : ℝ) * Real.sqrt (M : ℝ) ^ M * (2 * ε') * (2 * ∏ j : Fin M, C₀ j) :=
      le_trans hpert_B (mul_le_mul_of_nonneg_left hC_prod_le (by positivity))
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hP_pos)
    rw [hC₀_prod] at hmul
    have hpow_comb : (k : ℝ) ^ (K * (L * (L - 1) / 2)) *
        (X / 2) ^ (K * (L * (L - 1) / 2)) =
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) := by
      rw [← mul_pow]; congr 1; ring
    have hexp_comb :
        Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
          Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) =
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      P * |B.det - B₀.det| ≤ _ := hmul
      _ = 4 * ((M : ℝ) * Real.sqrt (M : ℝ) ^ M *
            ((k : ℝ) ^ (K * (L * (L - 1) / 2)) * (X / 2) ^ (K * (L * (L - 1) / 2))) *
            (Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
              Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ))) * ε') := by
            dsimp only [P]; ring
      _ = _ := by rw [hpow_comb, hexp_comb]
  linarith

end ReverseSchneiderDet

/-!
## 2. Reverse-Side Effective Linear Form & Full Two-Sided Baker-Type Theorem
-/

section TwoSidedLinearForm

private theorem log2_gt_69314_d : (69314 : ℝ) / 100000 < Real.log 2 := by
  have h := log2_gt_lo; unfold log2NumLo at h; linarith

private theorem log2_lt_69315_d : Real.log 2 < (69315 : ℝ) / 100000 := by
  have h := log2_lt_hi; unfold log2NumHi at h; linarith

private theorem log3_gt_109861_d : (109861 : ℝ) / 100000 < Real.log 3 := by
  have h := log3_gt_lo; unfold log3NumLo at h; linarith

private theorem log3_lt_109862_d : Real.log 3 < (109862 : ℝ) / 100000 := by
  have h := log3_lt_hi; unfold log3NumHi at h; linarith

private theorem exp_one_gt_27182_d : (27182 : ℝ) / 10000 < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private theorem exp_one_lt_27183_d : Real.exp 1 < (27183 : ℝ) / 10000 := by
  linarith [Real.exp_one_lt_d9]

private theorem exp_neg_one_lt_half_d : Real.exp (-1 : ℝ) < 1 / 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem real_prod_le_prod_fin_d {M : ℕ} {f g : Fin M → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    ∏ i : Fin M, f i ≤ ∏ i : Fin M, g i := by
  suffices h : ∀ s : Finset (Fin M), ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i _ => hf i)
    exact mul_le_mul (hfg a) ih hprod_nn (le_trans (hf a) (hfg a))

private theorem pow_div_fac_le_exp_d {A : ℝ} (hA : 0 ≤ A) (m : ℕ) :
    A ^ m / (m.factorial : ℝ) ≤ Real.exp A := by
  exact le_trans
    (Finset.single_le_sum (f := fun j => A ^ j / (j.factorial : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m)))
    (Real.sum_le_exp_of_nonneg hA (m + 1))

private theorem pow_div_fac_le_stirling_d {A : ℝ} (hA : 0 ≤ A) {m : ℕ} (hm : 1 ≤ m) :
    A ^ m / (m.factorial : ℝ) ≤ (Real.exp 1 * A / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hself : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1) ^ m := by
    have h := pow_div_fac_le_exp_d (le_of_lt hm_pos) m
    have hexp : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
    rwa [hexp] at h
  have hmul := mul_le_mul_of_nonneg_left hself (by positivity : 0 ≤ (A / (m : ℝ)) ^ m)
  have hlhs : (A / (m : ℝ)) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) = A ^ m / (m.factorial : ℝ) := by
    rw [div_pow]; field_simp [pow_ne_zero m (ne_of_gt hm_pos)]
  have hrhs : (A / (m : ℝ)) ^ m * (Real.exp 1) ^ m = (Real.exp 1 * A / (m : ℝ)) ^ m := by
    rw [← mul_pow]; congr 1; ring
  rwa [hlhs, hrhs] at hmul

private theorem poly4_le_two_pow_sub_one_d :
    ∀ K : ℕ, 44 ≤ K → 30 * 100000 * 43500 * K ^ 4 ≤ 69314 * 2 ^ (K - 1) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpow : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by
      have hn3 : 44 * n ^ 2 ≤ n ^ 3 := by nlinarith
      nlinarith
    have h2 : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hsub, pow_succ']
    calc
      30 * 100000 * 43500 * (n + 1) ^ 4
          ≤ 30 * 100000 * 43500 * (2 * n ^ 4) := Nat.mul_le_mul_left _ hpow
      _ = 2 * (30 * 100000 * 43500 * n ^ 4) := by ring
      _ ≤ 2 * (69314 * 2 ^ (n - 1)) := Nat.mul_le_mul_left _ ih
      _ = 69314 * 2 ^ (n + 1 - 1) := by rw [h2]; ring

private theorem bound_51K_le_exp_d :
    ∀ K : ℕ, 44 ≤ K → (51 : ℝ) * (K : ℝ) ≤ Real.exp ((176 / 1000 : ℝ) * (K : ℝ)) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    have hsplit : (176 / 1000 : ℝ) * (44 : ℕ) = (7 : ℕ) + (744 / 1000 : ℝ) := by norm_num
    rw [hsplit, Real.exp_add, ← mul_one ((7 : ℕ) : ℝ), Real.exp_nat_mul]
    have h7 : ((27182 / 10000 : ℝ) ^ 7) ≤ (Real.exp 1) ^ 7 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt exp_one_gt_27182_d) 7
    have hrem : (2089 : ℝ) / 1000 ≤ Real.exp (744 / 1000 : ℝ) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    have hmul := mul_le_mul h7 hrem (by norm_num) (by positivity)
    have hnum : (51 : ℝ) * (44 : ℕ) ≤ (27182 / 10000 : ℝ) ^ 7 * (2089 / 1000 : ℝ) := by norm_num
    linarith
  | succ n hn ih =>
    have hstep : (1 + 176 / 1000 : ℝ) ≤ Real.exp (176 / 1000 : ℝ) := by
      linarith [Real.add_one_le_exp (176 / 1000 : ℝ)]
    have hmul := mul_le_mul ih hstep (by norm_num) (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    have hexp_eq : (176 / 1000 : ℝ) * (n : ℝ) + (176 / 1000 : ℝ) =
        (176 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp_eq] at hmul
    have hnR : (44 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    exact le_trans (by push_cast; nlinarith) hmul

private theorem bound_68K_le_exp_d :
    ∀ K : ℕ, 44 ≤ K → (68 : ℝ) * (K : ℝ) ≤ Real.exp ((182 / 1000 : ℝ) * (K : ℝ)) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    have hsplit : (182 / 1000 : ℝ) * (44 : ℕ) = (8 : ℕ) + (8 / 1000 : ℝ) := by norm_num
    rw [hsplit, Real.exp_add, ← mul_one ((8 : ℕ) : ℝ), Real.exp_nat_mul]
    have h8 : ((27182 / 10000 : ℝ) ^ 8) ≤ (Real.exp 1) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt exp_one_gt_27182_d) 8
    have hrem : (1 + 8 / 1000 : ℝ) ≤ Real.exp (8 / 1000 : ℝ) := by
      linarith [Real.add_one_le_exp (8 / 1000 : ℝ)]
    have hmul := mul_le_mul h8 hrem (by norm_num) (by positivity)
    have hnum : (68 : ℝ) * (44 : ℕ) ≤ (27182 / 10000 : ℝ) ^ 8 * (1 + 8 / 1000 : ℝ) := by norm_num
    linarith
  | succ n hn ih =>
    have hstep : (1 + 182 / 1000 : ℝ) ≤ Real.exp (182 / 1000 : ℝ) := by
      linarith [Real.add_one_le_exp (182 / 1000 : ℝ)]
    have hmul := mul_le_mul ih hstep (by norm_num) (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    have hexp_eq : (182 / 1000 : ℝ) * (n : ℝ) + (182 / 1000 : ℝ) =
        (182 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp_eq] at hmul
    have hnR : (44 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    exact le_trans (by push_cast; nlinarith) hmul

private theorem bound_288K2_le_exp_d :
    ∀ K : ℕ, 44 ≤ K → (288 : ℝ) * (K : ℝ) ^ 2 ≤ Real.exp ((31 / 100 : ℝ) * (K : ℝ)) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    have hsplit : (31 / 100 : ℝ) * (44 : ℕ) = (13 : ℕ) + (64 / 100 : ℝ) := by norm_num
    rw [hsplit, Real.exp_add, ← mul_one ((13 : ℕ) : ℝ), Real.exp_nat_mul]
    have h13 : ((27182 / 10000 : ℝ) ^ 13) ≤ (Real.exp 1) ^ 13 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt exp_one_gt_27182_d) 13
    have hrem : (1 + 64 / 100 : ℝ) ≤ Real.exp (64 / 100 : ℝ) := by
      linarith [Real.add_one_le_exp (64 / 100 : ℝ)]
    have hmul := mul_le_mul h13 hrem (by norm_num) (by positivity)
    have hnum : (288 : ℝ) * ((44 : ℕ) : ℝ) ^ 2 ≤
        (27182 / 10000 : ℝ) ^ 13 * (1 + 64 / 100 : ℝ) := by norm_num
    linarith
  | succ n hn ih =>
    have hstep : (1 + 31 / 100 : ℝ) ≤ Real.exp (31 / 100 : ℝ) := by
      linarith [Real.add_one_le_exp (31 / 100 : ℝ)]
    have hmul := mul_le_mul ih hstep (by norm_num) (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    have hexp_eq : (31 / 100 : ℝ) * (n : ℝ) + (31 / 100 : ℝ) =
        (31 / 100 : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp_eq] at hmul
    have hnR : (44 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    exact le_trans (by push_cast; nlinarith) hmul

private theorem cut_factor_le_exp_d :
    Real.exp 1 * (59 / 5 : ℝ) / 140 ≤ Real.exp (-(147 / 100 : ℝ)) := by
  have he_half : Real.exp (1 / 2 : ℝ) ≤ 16488 / 10000 := by
    by_contra hlt; push Not at hlt
    have hsq := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 2 ≠ 0)
    have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h2] at hsq; norm_num at hsq; linarith [exp_one_lt_27183_d]
  have he_neg : Real.exp (-(3 / 100 : ℝ)) ≤ 100 / 103 := by
    rw [Real.exp_neg]
    have h1 : (103 / 100 : ℝ) ≤ Real.exp (3 / 100 : ℝ) := by
      linarith [Real.add_one_le_exp (3 / 100 : ℝ)]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 103 / 100) h1
    norm_num at hinv ⊢; exact hinv
  have h247 : Real.exp (247 / 100 : ℝ) ≤ 700 / 59 := by
    have hsplit : (247 / 100 : ℝ) = (1 + 1) + (1 / 2) + (-(3 / 100)) := by norm_num
    rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_add]
    have he1 : Real.exp 1 ≤ 27183 / 10000 := le_of_lt exp_one_lt_27183_d
    have h12 := mul_le_mul he1 he1 (le_of_lt (Real.exp_pos _)) (by norm_num)
    have h123 := mul_le_mul h12 he_half (le_of_lt (Real.exp_pos _)) (by norm_num)
    have h1234 := mul_le_mul h123 he_neg (le_of_lt (Real.exp_pos _)) (by norm_num)
    exact le_trans h1234 (by norm_num)
  have hmul : (59 / 700 : ℝ) * Real.exp (247 / 100 : ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h247 (by norm_num : (0 : ℝ) ≤ 59 / 700)
    norm_num at h ⊢; exact h
  have hmul2 : Real.exp 1 * (59 / 5 : ℝ) / 140 * Real.exp (147 / 100 : ℝ) ≤ 1 := by
    have heq : Real.exp 1 * (59 / 5 : ℝ) / 140 * Real.exp (147 / 100 : ℝ) =
        (59 / 700 : ℝ) * Real.exp (247 / 100 : ℝ) := by
      calc
        Real.exp 1 * (59 / 5 : ℝ) / 140 * Real.exp (147 / 100 : ℝ)
            = (59 / 700 : ℝ) * (Real.exp 1 * Real.exp (147 / 100 : ℝ)) := by ring
        _ = (59 / 700 : ℝ) * Real.exp (1 + 147 / 100) := by rw [← Real.exp_add]
        _ = (59 / 700 : ℝ) * Real.exp (247 / 100 : ℝ) := by norm_num
    rw [heq]; exact hmul
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp (147 / 100 : ℝ) := Real.exp_pos _
  have hstep := mul_le_mul_of_nonneg_right hmul2 (le_of_lt (inv_pos.mpr hpos))
  rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), mul_one, one_mul] at hstep
  exact hstep

private theorem prod_rowMax_family1_le_d {K : ℕ} (hK : 44 ≤ K) :
    let L := 288 * K
    let M := K * L
    let X : ℝ := ((68 * K : ℕ) : ℝ)
    let a := ((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4
    ∏ i : Fin M, rowMax a L i.1 ≤
      Real.exp (
        ((33 * (K : ℝ) ^ 2 + 288 * (K : ℝ)) * ((59 / 5 : ℝ) * (K : ℝ) ^ 2)) -
        (147 / 100 : ℝ) *
          (((288 * (K : ℝ) ^ 2 - 288 * (K : ℝ)) ^ 2 - (140 * (K : ℝ) ^ 2) ^ 2) / 2)) := by
  intro L M X a
  have hM_eq : M = 288 * K ^ 2 := by dsimp only [M, L]; ring
  have hK2 : 44 * K ≤ K ^ 2 := by nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha_nn : 0 ≤ a := by dsimp only [a, X]; positivity
  let A : ℝ := (59 / 5 : ℝ) * (K : ℝ) ^ 2
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have ha_le_A : a ≤ A := by
    dsimp only [a, A, X]
    have hK1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    have hX_eq : ((68 * K : ℕ) : ℝ) = 68 * (K : ℝ) := by push_cast; rfl
    rw [hX_eq]
    have h1 := mul_le_mul_of_nonneg_right hK1 (by positivity : 0 ≤ 68 * (K : ℝ))
    have h2 := mul_le_mul h1 (le_of_lt log2_lt_69315_d) (le_of_lt hlog2_pos) (by positivity)
    nlinarith
  have heA_le_33 : Real.exp 1 * A ≤ 33 * (K : ℝ) ^ 2 := by
    dsimp only [A]; nlinarith [exp_one_lt_27183_d, sq_nonneg (K : ℝ)]
  let c1 : ℕ := L - 1 + 33 * K ^ 2
  let c2 : ℕ := L - 1 + 140 * K ^ 2
  have hc1_le_c2 : c1 ≤ c2 := by dsimp only [c1, c2]; omega
  have hc2_le_M : c2 ≤ M := by dsimp only [c2, L]; rw [hM_eq]; omega
  let gNat : ℕ → ℝ := fun n =>
    if n < c1 then A else if n < c2 then 0 else -(147 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ)
  have hpoint : ∀ i : Fin M, rowMax a L i.1 ≤ Real.exp (gNat i.1) := by
    intro i; unfold rowMax; apply Finset.sup'_le; intro m hm
    have hm_lo : i.1 - (L - 1) ≤ m := (Finset.mem_Icc.mp hm).1
    have hpow_mono : a ^ m / (m.factorial : ℝ) ≤ A ^ m / (m.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ ha_nn ha_le_A m) (by positivity)
    dsimp only [gNat]
    by_cases h1 : i.1 < c1
    · simp only [h1, ite_true]
      exact le_trans hpow_mono (pow_div_fac_le_exp_d hA_nn m)
    · simp only [h1, ite_false]
      by_cases h2 : i.1 < c2
      · simp only [h2, ite_true, Real.exp_zero]
        have hm_ge : 33 * K ^ 2 ≤ m := by dsimp only [c1] at h1; omega
        have hm1 : 1 ≤ m := by nlinarith
        have hfrac_le1 : Real.exp 1 * A / (m : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (by omega))]
          have hmR : 33 * (K : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm_ge
          linarith
        exact le_trans hpow_mono (le_trans (pow_div_fac_le_stirling_d hA_nn hm1)
          (pow_le_one₀ (by positivity) hfrac_le1))
      · simp only [h2, ite_false]
        set d : ℕ := i.1 - (L - 1)
        have hd_ge : 140 * K ^ 2 ≤ d := by dsimp only [c2] at h2; omega
        have hm1 : 1 ≤ m := by nlinarith
        have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
        have hbase_le : Real.exp 1 * A / (m : ℝ) ≤ Real.exp (-(147 / 100 : ℝ)) := by
          have hmR : 140 * (K : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast le_trans hd_ge hm_lo
          have hstep1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.exp 1 * A) (by positivity) hmR
          have hstep2 : Real.exp 1 * A / (140 * (K : ℝ) ^ 2) = Real.exp 1 * (59 / 5 : ℝ) / 140 := by
            dsimp only [A]; field_simp [ne_of_gt hK2_pos]
          rw [hstep2] at hstep1; exact le_trans hstep1 cut_factor_le_exp_d
        have hpow1 := pow_le_pow_left₀ (by positivity) hbase_le m
        have hexp_le1 : Real.exp (-(147 / 100 : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by norm_num)
        have hpow2 := pow_le_pow_of_le_one (le_of_lt (Real.exp_pos _)) hexp_le1 hm_lo
        have hpow_eq : (Real.exp (-(147 / 100 : ℝ))) ^ d = Real.exp (-(147 / 100 : ℝ) * (d : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [hpow_eq] at hpow2
        exact le_trans hpow_mono (le_trans (pow_div_fac_le_stirling_d hA_nn hm1) (le_trans hpow1 hpow2))
  have hprod_le : ∏ i : Fin M, rowMax a L i.1 ≤ Real.exp (∑ n ∈ Finset.range M, gNat n) := by
    calc
      ∏ i : Fin M, rowMax a L i.1 ≤ ∏ i : Fin M, Real.exp (gNat i.1) :=
          real_prod_le_prod_fin_d (fun i => rowMax_nonneg ha_nn L i.1) hpoint
      _ = Real.exp (∑ i : Fin M, gNat i.1) := (Real.exp_sum _ _).symm
      _ = Real.exp (∑ n ∈ Finset.range M, gNat n) := by rw [Fin.sum_univ_eq_sum_range]
  refine le_trans hprod_le (Real.exp_le_exp.mpr ?_)
  rw [(Finset.sum_range_add_sum_Ico gNat hc2_le_M).symm,
    (Finset.sum_range_add_sum_Ico gNat hc1_le_c2).symm]
  have hsum1 : ∑ n ∈ Finset.range c1, gNat n = (c1 : ℝ) * A := by
    have hcongr : ∑ n ∈ Finset.range c1, gNat n = ∑ _n ∈ Finset.range c1, A :=
      Finset.sum_congr rfl fun n hn => by simp only [gNat, Finset.mem_range.mp hn, ite_true]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum2 : ∑ n ∈ Finset.Ico c1 c2, gNat n = 0 :=
    Finset.sum_eq_zero fun n hn => by
      simp only [gNat, not_lt.mpr (Finset.mem_Ico.mp hn).1, (Finset.mem_Ico.mp hn).2, ite_false, ite_true]
  let N₁ : ℕ := 140 * K ^ 2
  let N₂ : ℕ := M - (L - 1)
  have hL1_le_M : L - 1 ≤ M := by dsimp only [L]; rw [hM_eq]; omega
  have hN1_le_N2 : N₁ ≤ N₂ := by dsimp only [N₁, N₂, L]; rw [hM_eq]; omega
  have hsum3 : ∑ n ∈ Finset.Ico c2 M, gNat n =
      -(147 / 100 : ℝ) * ((∑ d ∈ Finset.Ico N₁ N₂, d : ℕ) : ℝ) := by
    have hc2_eq : c2 = N₁ + (L - 1) := by dsimp only [c2, N₁]; omega
    have hM_add : M = N₂ + (L - 1) := (Nat.sub_add_cancel hL1_le_M).symm
    have hcongr : ∑ n ∈ Finset.Ico c2 M, gNat n =
        ∑ n ∈ Finset.Ico (N₁ + (L - 1)) (N₂ + (L - 1)), -(147 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ) := by
      rw [← hc2_eq, ← hM_add]
      exact Finset.sum_congr rfl fun n hn => by
        have hge2 := (Finset.mem_Ico.mp hn).1
        simp only [gNat, not_lt.mpr (le_trans hc1_le_c2 hge2), not_lt.mpr hge2, ite_false]
    rw [hcongr, ← Finset.sum_Ico_add' (fun n => -(147 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ)) N₁ N₂ (L - 1)]
    rw [Finset.sum_congr rfl (fun d _ => by rw [Nat.add_sub_cancel]), ← Finset.mul_sum, Nat.cast_sum]
  rw [hsum1, hsum2, add_zero, hsum3]
  have hc1_le : (c1 : ℝ) ≤ 33 * (K : ℝ) ^ 2 + 288 * (K : ℝ) := by
    exact_mod_cast (by dsimp only [c1, L]; omega : c1 ≤ 33 * K ^ 2 + 288 * K)
  have hpart1 := mul_le_mul_of_nonneg_right hc1_le hA_nn
  have hsum_id_ge :
      ((288 * (K : ℝ) ^ 2 - 288 * (K : ℝ)) ^ 2 - (140 * (K : ℝ) ^ 2) ^ 2) / 2 ≤
        ((∑ d ∈ Finset.Ico N₁ N₂, d : ℕ) : ℝ) := by
    have h2sum : 2 * ∑ d ∈ Finset.Ico N₁ N₂, d = N₂ * (N₂ - 1) - N₁ * (N₁ - 1) := by
      have hs := Finset.sum_range_add_sum_Ico (fun d : ℕ => d) hN1_le_N2
      have h1 := Finset.sum_range_id_mul_two N₁
      have h2 := Finset.sum_range_id_mul_two N₂
      omega
    have hN2_sub1 : N₂ - 1 = 288 * K ^ 2 - 288 * K := by dsimp only [N₂, L]; rw [hM_eq]; omega
    have hN2_eq : N₂ = (288 * K ^ 2 - 288 * K) + 1 := by dsimp only [N₂, L]; rw [hM_eq]; omega
    have hsq_le_N2 : (288 * K ^ 2 - 288 * K) ^ 2 ≤ N₂ * (N₂ - 1) := by rw [hN2_sub1, hN2_eq]; nlinarith
    have hN1_le_sq : N₁ * (N₁ - 1) ≤ (140 * K ^ 2) ^ 2 := by
      dsimp only [N₁]; nlinarith [Nat.sub_le (140 * K ^ 2) 1]
    have hnat_le : (288 * K ^ 2 - 288 * K) ^ 2 - (140 * K ^ 2) ^ 2 ≤
        2 * ∑ d ∈ Finset.Ico N₁ N₂, d := by omega
    have hcast_le : (((288 * K ^ 2 - 288 * K) ^ 2 - (140 * K ^ 2) ^ 2 : ℕ) : ℝ) ≤
        ((2 * ∑ d ∈ Finset.Ico N₁ N₂, d : ℕ) : ℝ) := Nat.cast_le.mpr hnat_le
    have hsub1 : 288 * K ≤ 288 * K ^ 2 := by omega
    have hsub2 : (140 * K ^ 2) ^ 2 ≤ (288 * K ^ 2 - 288 * K) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [Nat.cast_sub hsub2, Nat.cast_pow, Nat.cast_sub hsub1] at hcast_le
    push_cast at hcast_le
    rw [← Nat.cast_sum] at hcast_le
    linarith
  dsimp only [A] at hpart1 ⊢
  nlinarith

private theorem family1_chooseL_le_d (K : ℕ) :
    ((K * (288 * K * (288 * K - 1) / 2) : ℕ) : ℝ) ≤ 41472 * (K : ℝ) ^ 3 := by
  have hdiv : 288 * K * (288 * K - 1) / 2 ≤ 41472 * K ^ 2 := by
    apply Nat.div_le_of_le_mul
    have hle := Nat.mul_le_mul_left (288 * K) (Nat.sub_le (288 * K) 1)
    have heq : 288 * K * (288 * K) = 2 * (41472 * K ^ 2) := by ring
    omega
  exact_mod_cast (calc
    K * (288 * K * (288 * K - 1) / 2) ≤ K * (41472 * K ^ 2) := Nat.mul_le_mul_left K hdiv
    _ = 41472 * K ^ 3 := by ring)

private theorem family1_chooseK_le_d (K : ℕ) :
    ((288 * K * (K * (K - 1) / 2) : ℕ) : ℝ) ≤ 144 * (K : ℝ) ^ 3 := by
  have hdiv : 2 * (K * (K - 1) / 2) ≤ K ^ 2 := by
    have h1 := Nat.mul_div_le (K * (K - 1)) 2
    have h2 := Nat.mul_le_mul_left K (Nat.sub_le K 1)
    have h3 : K * K = K ^ 2 := (sq K).symm
    omega
  exact_mod_cast (calc
    288 * K * (K * (K - 1) / 2) = 144 * K * (2 * (K * (K - 1) / 2)) := by ring
    _ ≤ 144 * K * K ^ 2 := Nat.mul_le_mul_left _ hdiv
    _ = 144 * K ^ 3 := by ring)

private theorem family1_exp_copy_le_d (K : ℕ) :
    Real.exp (((68 * K : ℕ) : ℝ) * Real.log 2 * ((288 * K * (K * (K - 1) / 2) : ℕ) : ℝ)) ≤
      Real.exp (68 * 144 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 4) := by
  apply Real.exp_le_exp.mpr
  have hX : ((68 * K : ℕ) : ℝ) = 68 * (K : ℝ) := by push_cast; rfl
  rw [hX]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 68 * (K : ℝ) * Real.log 2 ≤ 68 * (K : ℝ) * (69315 / 100000 : ℝ) := by
    nlinarith [log2_lt_69315_d]
  have h2 := mul_le_mul h1 (family1_chooseK_le_d K) (by positivity) (by positivity)
  linarith

private theorem family1_u0_lt_half_d {K k : ℕ} (hK44 : 44 ≤ K) (hk_lt : k < 2 ^ K) :
    let L := 288 * K
    let M := K * L
    let X : ℝ := ((68 * K : ℕ) : ℝ)
    (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
      (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) *
      Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
      (∏ i : Fin M, rowMax (((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4) L i.1) < 1 / 2 := by
  intro L M X
  have hKR : (44 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK44
  have hM_eq_R : (M : ℝ) = 288 * (K : ℝ) ^ 2 := by dsimp only [M, L]; push_cast; ring
  have hX_eq_R : X = 68 * (K : ℝ) := by dsimp only [X]; push_cast; rfl
  have hk_le_exp : (k : ℝ) ≤ Real.exp ((69315 / 100000 : ℝ) * (K : ℝ)) := by
    have hk_le_2K : (k : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast le_of_lt hk_lt
    have h2K : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2K] at hk_le_2K
    exact le_trans hk_le_2K (Real.exp_le_exp.mpr (by nlinarith [log2_lt_69315_d]))
  have hM_le_exp : (M : ℝ) ≤ Real.exp ((31 / 100 : ℝ) * (K : ℝ)) := by
    rw [hM_eq_R]; exact bound_288K2_le_exp_d K hK44
  have hF1 : (2 : ℝ) ^ (M - 1) ≤ Real.exp (288 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 2) := by
    have hpow_le : (2 : ℝ) ^ (M - 1) ≤ (2 : ℝ) ^ M :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le M 1)
    rw [show (2 : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]] at hpow_le
    refine le_trans hpow_le (Real.exp_le_exp.mpr ?_)
    rw [hM_eq_R]; nlinarith [log2_lt_69315_d, sq_nonneg (K : ℝ)]
  have hF2 : (M : ℝ) ^ M ≤ Real.exp (288 * (31 / 100 : ℝ) * (K : ℝ) ^ 3) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_exp M
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    rw [hM_eq_R]; ring_nf; exact le_rfl
  have hF3 : (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) ≤
      Real.exp (41472 * (86915 / 100000 : ℝ) * (K : ℝ) ^ 4) := by
    have hbase : 3 * (k : ℝ) * X / 4 ≤ Real.exp ((86915 / 100000 : ℝ) * (K : ℝ)) := by
      have hrew : 3 * (k : ℝ) * X / 4 = (k : ℝ) * ((51 : ℝ) * (K : ℝ)) := by rw [hX_eq_R]; ring
      rw [hrew]
      have hmul := mul_le_mul hk_le_exp (bound_51K_le_exp_d K hK44)
        (by positivity) (le_of_lt (Real.exp_pos _))
      rw [← Real.exp_add] at hmul
      exact le_trans hmul (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl))
    have h1 := pow_le_pow_left₀ (by positivity) hbase (K * (L * (L - 1) / 2))
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 := mul_le_mul_of_nonneg_right (family1_chooseL_le_d K)
      (by positivity : 0 ≤ (86915 / 100000 : ℝ) * (K : ℝ))
    linarith
  have h12 := mul_le_mul hF1 hF2 (by positivity) (le_of_lt (Real.exp_pos _))
  have h123 := mul_le_mul h12 hF3 (by positivity) (by positivity)
  have h1234 := mul_le_mul h123 (family1_exp_copy_le_d K) (by positivity) (by positivity)
  have ha_nn : 0 ≤ ((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num); dsimp only [X]; positivity
  have hrow_nn : 0 ≤ ∏ i : Fin M, rowMax (((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4) L i.1 :=
    Finset.prod_nonneg (fun i _ => rowMax_nonneg ha_nn L i.1)
  have h12345 := mul_le_mul h1234 (prod_rowMax_family1_le_d hK44) hrow_nn (by positivity)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at h12345
  have hexp_neg1 :
      288 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 2 +
      288 * (31 / 100 : ℝ) * (K : ℝ) ^ 3 +
      41472 * (86915 / 100000 : ℝ) * (K : ℝ) ^ 4 +
      68 * 144 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 4 +
      ((33 * (K : ℝ) ^ 2 + 288 * (K : ℝ)) * ((59 / 5 : ℝ) * (K : ℝ) ^ 2) -
        (147 / 100 : ℝ) *
          (((288 * (K : ℝ) ^ 2 - 288 * (K : ℝ)) ^ 2 - (140 * (K : ℝ) ^ 2) ^ 2) / 2)) ≤ -1 := by
    have hpoly :
        288 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 2 +
        288 * (31 / 100 : ℝ) * (K : ℝ) ^ 3 +
        41472 * (86915 / 100000 : ℝ) * (K : ℝ) ^ 4 +
        68 * 144 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 4 +
        ((33 * (K : ℝ) ^ 2 + 288 * (K : ℝ)) * ((59 / 5 : ℝ) * (K : ℝ) ^ 2) -
          (147 / 100 : ℝ) *
            (((288 * (K : ℝ) ^ 2 - 288 * (K : ℝ)) ^ 2 - (140 * (K : ℝ) ^ 2) ^ 2) / 2)) =
        (K : ℝ) ^ 3 * (-(33357264 / 10000 : ℝ) * (K : ℝ) + (12541536 / 100 : ℝ)) -
          (607642128 / 10000 : ℝ) * (K : ℝ) ^ 2 := by ring
    rw [hpoly]
    have hK3 : (44 : ℝ) ^ 3 ≤ (K : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hKR 3
    have hlin : -(33357264 / 10000 : ℝ) * (K : ℝ) + (12541536 / 100 : ℝ) ≤ -1 := by linarith
    nlinarith [sq_nonneg (K : ℝ)]
  exact lt_of_le_of_lt (le_trans h12345 (Real.exp_le_exp.mpr hexp_neg1)) exp_neg_one_lt_half_d

private theorem family1_four_upert_lt_half_d {K k : ℕ} {Λ' : ℝ}
    (hK44 : 44 ≤ K) (h2_le_k : 2 ^ (K - 1) ≤ k) (hk_lt : k < 2 ^ K)
    (hΛ'_pos : 0 < Λ') (hΛ'_lt : Λ' < Real.exp (-(43500 : ℝ) * (K : ℝ) ^ 4)) :
    let L := 288 * K
    let M := K * L
    let S₀ := 20 * K
    let X : ℝ := ((68 * K : ℕ) : ℝ)
    4 * ((M : ℝ) * Real.sqrt (M : ℝ) ^ M *
      ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
      Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
      (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * Λ')) < 1 / 2 := by
  intro L M S₀ X
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos _) h2_le_k
  have hKR : (44 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK44
  have hM_eq_R : (M : ℝ) = 288 * (K : ℝ) ^ 2 := by dsimp only [M, L]; push_cast; ring
  have hX_eq_R : X = 68 * (K : ℝ) := by dsimp only [X]; push_cast; rfl
  have hk_le_exp : (k : ℝ) ≤ Real.exp ((69315 / 100000 : ℝ) * (K : ℝ)) := by
    have hk_le_2K : (k : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast le_of_lt hk_lt
    rw [show (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]] at hk_le_2K
    exact le_trans hk_le_2K (Real.exp_le_exp.mpr (by nlinarith [log2_lt_69315_d]))
  have hM_le_exp : (M : ℝ) ≤ Real.exp ((31 / 100 : ℝ) * (K : ℝ)) := by
    rw [hM_eq_R]; exact bound_288K2_le_exp_d K hK44
  have hMKS_le_1 : (M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ)) ≤ 1 := by
    have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hrew : (M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ)) =
        ((M * (K - 1) * S₀ : ℕ) : ℝ) / (k : ℝ) := by push_cast; ring
    rw [hrew, div_le_one hkR_pos]
    have hpoly4 := poly4_le_two_pow_sub_one_d K hK44
    have hnat : M * (K - 1) * S₀ ≤ k := by
      have h1 : M * (K - 1) * S₀ ≤ 5760 * K ^ 4 := by
        dsimp only [M, L, S₀]
        have hsub := Nat.mul_le_mul_left (K * (288 * K)) (Nat.sub_le K 1)
        have hmul := Nat.mul_le_mul_right (20 * K) hsub
        have heq : K * (288 * K) * K * (20 * K) = 5760 * K ^ 4 := by ring
        omega
      have h2 : 5760 * K ^ 4 ≤ 2 ^ (K - 1) := by omega
      exact le_trans h1 (le_trans h2 h2_le_k)
    exact_mod_cast hnat
  have hsqrt_le : Real.sqrt (M : ℝ) ^ M ≤ Real.exp (288 * (31 / 100 : ℝ) * (K : ℝ) ^ 3) := by
    have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by dsimp only [M, L]; nlinarith : 1 ≤ M)
    have hsq : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
      calc
        Real.sqrt (M : ℝ) ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (M : ℝ) := Real.sqrt_sq (by linarith)
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_trans hsq hM_le_exp) M
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    rw [hM_eq_R]; ring_nf; exact le_rfl
  have hkX2_le : ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) ≤
      Real.exp (41472 * (87515 / 100000 : ℝ) * (K : ℝ) ^ 4) := by
    have hbase : (k : ℝ) * X / 2 ≤ Real.exp ((87515 / 100000 : ℝ) * (K : ℝ)) := by
      have hhalf : (k : ℝ) * X / 2 ≤ (k : ℝ) * ((68 : ℝ) * (K : ℝ)) := by
        rw [hX_eq_R]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hmul := mul_le_mul hk_le_exp (bound_68K_le_exp_d K hK44)
        (by positivity) (le_of_lt (Real.exp_pos _))
      rw [← Real.exp_add] at hmul
      exact le_trans hhalf (le_trans hmul (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl)))
    have h1 := pow_le_pow_left₀ (by positivity) hbase (K * (L * (L - 1) / 2))
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 := mul_le_mul_of_nonneg_right (family1_chooseL_le_d K)
      (by positivity : 0 ≤ (87515 / 100000 : ℝ) * (K : ℝ))
    linarith
  have hrearr :
      4 * ((M : ℝ) * Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * Λ')) =
      ((M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ))) *
        (4 * (Real.sqrt (M : ℝ) ^ M *
          ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
          Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * Λ')) := by ring
  rw [hrearr]
  have hcore_nn :
      0 ≤ 4 * (Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * Λ') := by
    have h1 : 0 ≤ Real.sqrt (M : ℝ) ^ M := pow_nonneg (Real.sqrt_nonneg _) _
    have h2 : 0 ≤ ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) := pow_nonneg (by dsimp only [X]; positivity) _
    have h3 : 0 ≤ Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) := le_of_lt (Real.exp_pos _)
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (le_of_lt hΛ'_pos)]
  have hdrop := mul_le_mul_of_nonneg_right hMKS_le_1 hcore_nn
  rw [one_mul] at hdrop
  have h4_le_exp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
    have hsq := pow_le_pow_left₀ (by norm_num) h2 2
    have he2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [he2] at hsq; norm_num at hsq; exact hsq
  have h12 := mul_le_mul hsqrt_le hkX2_le
    (pow_nonneg (by dsimp only [X]; positivity) _) (le_of_lt (Real.exp_pos _))
  have h123 := mul_le_mul h12 (family1_exp_copy_le_d K)
    (le_of_lt (Real.exp_pos _)) (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
  have h1234 := mul_le_mul h123 (le_of_lt hΛ'_lt) (le_of_lt hΛ'_pos)
    (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
      (le_of_lt (Real.exp_pos _)))
  have hcore_nn0 : 0 ≤ Real.sqrt (M : ℝ) ^ M *
      ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
      Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * Λ' := by
    have h1 : 0 ≤ Real.sqrt (M : ℝ) ^ M := pow_nonneg (Real.sqrt_nonneg _) _
    have h2 : 0 ≤ ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) := pow_nonneg (by dsimp only [X]; positivity) _
    have h3 : 0 ≤ Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) := le_of_lt (Real.exp_pos _)
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (le_of_lt hΛ'_pos)
  have h4mul := mul_le_mul h4_le_exp2 h1234 hcore_nn0 (le_of_lt (Real.exp_pos _))
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at h4mul
  have hexp_neg1 :
      (2 : ℝ) +
      (288 * (31 / 100 : ℝ) * (K : ℝ) ^ 3 +
       41472 * (87515 / 100000 : ℝ) * (K : ℝ) ^ 4 +
       68 * 144 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 4 +
       -(43500 : ℝ) * (K : ℝ) ^ 4) ≤ -1 := by
    have hpoly :
        288 * (31 / 100 : ℝ) * (K : ℝ) ^ 3 +
        41472 * (87515 / 100000 : ℝ) * (K : ℝ) ^ 4 +
        68 * 144 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 4 +
        -(43500 : ℝ) * (K : ℝ) ^ 4 =
        (K : ℝ) ^ 3 * (-(4184544 / 10000 : ℝ) * (K : ℝ) + (8928 / 100 : ℝ)) := by ring
    rw [hpoly]
    have hK3 : (44 : ℝ) ^ 3 ≤ (K : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hKR 3
    have hlin : -(4184544 / 10000 : ℝ) * (K : ℝ) + (8928 / 100 : ℝ) ≤ -1 := by linarith
    nlinarith
  exact lt_of_le_of_lt (le_trans hdrop (le_trans h4mul (Real.exp_le_exp.mpr hexp_neg1)))
    exp_neg_one_lt_half_d

/-- **Reverse-Side Effective Real-Variable Schneider–Rolle–Resultant Lower Bound (`k ≥ 2 ^ 43`, coprime)**:
for all `2 ^ 43 ≤ k`, `2 ^ S < 3 ^ k`, and `Nat.Coprime S k`,
`Real.exp (-43500 * (Nat.log2 k + 1) ^ 4) ≤ k * Real.log 3 - S * Real.log 2`. -/
theorem linear_form_log2_log3_rev_effective {k S : ℕ}
    (hk : 2 ^ 43 ≤ k) (hpow : 2 ^ S < 3 ^ k) (hcop : Nat.Coprime S k) :
    Real.exp (-(43500 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
      (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
  by_cases hS0 : S = 0
  · subst hS0
    have hlog3 : (1 : ℝ) < Real.log 3 := by linarith [log3_gt_109861_d]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hexp : Real.exp (-(43500 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log2 k + 1)) 4])
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    nlinarith
  by_contra hlt
  push Not at hlt
  set K : ℕ := Nat.log2 k + 1
  set L : ℕ := 288 * K
  set R : ℕ := 36 * K
  set S₀ : ℕ := 20 * K
  set R₁ : ℕ := 32 * K
  set R₂ : ℕ := 4 * K + 1
  set S₁ : ℕ := 18 * K
  set S₂ : ℕ := 2 * K + 1
  set M : ℕ := K * L
  set X : ℝ := ((68 * K : ℕ) : ℝ)
  set Λ' : ℝ := (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2
  have hk_pos : 0 < k := by positivity
  have hk_ge2 : 2 ≤ k := by omega
  have hS_pos : 1 ≤ S := by omega
  have h2_le_k : 2 ^ (K - 1) ≤ k := by simpa [K] using Nat.log2_self_le (by omega : k ≠ 0)
  have hk_lt_2K : k < 2 ^ K := Nat.lt_log2_self
  have hK44 : 44 ≤ K := by
    have h43_lt : 43 < K := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt hk hk_lt_2K)
    omega
  have hpoly4 := poly4_le_two_pow_sub_one_d K hK44
  have hS₀_le_k : S₀ ≤ k := by
    have hK2 : K ≤ K ^ 2 := by nlinarith
    have hK4 : K ^ 2 ≤ K ^ 4 := by nlinarith
    have h1 : 69314 * S₀ ≤ 69314 * 2 ^ (K - 1) := by dsimp only [S₀]; nlinarith
    exact le_trans (by omega : S₀ ≤ 2 ^ (K - 1)) h2_le_k
  -- Step 1 (ZeroEstimate): `1 ≤ |det A|`.
  obtain ⟨sel, hsel_inj, hdet_ge1⟩ :=
    schneider_exists_real_det_ge_one (k := k) (S := S) (K := K) (L := L)
      (R := R) (S₀ := S₀) (R₁ := R₁) (R₂ := R₂) (S₁ := S₁) (S₂ := S₂)
      hk_ge2 hS_pos hcop (by omega) (by dsimp only [L]; omega)
      (by dsimp only [R₁, R₂, R]; omega) (by dsimp only [S₁, S₂, S₀]; omega)
      (by dsimp only [L, R₁, S₁]; nlinarith)
      (by dsimp only [L, R₂, S₂]; rw [max_eq_left (by omega)]; nlinarith)
      (by omega) (by omega)
  let pts : Fin M → ℕ × ℕ := fun i => ((sel i).1.1, (sel i).2.1)
  have hdet_match :
      ((Matrix.det (fun i j : Fin (K * L) =>
        schneiderMatrix k S K L R S₀ (sel i) j) : ℤ) : ℝ) =
      (schneiderRealMatrix k S K L pts).det := by
    have hmap := RingHom.map_det (Int.castRingHom ℝ)
      (fun i j : Fin (K * L) => schneiderMatrix k S K L R S₀ (sel i) j)
    change (Int.castRingHom ℝ) _ = _
    rw [hmap]; congr 1; ext i j
    change ((schneiderMatrix k S K L R S₀ (sel i) j : ℤ) : ℝ) =
      schneiderRealMatrix k S K L pts i j
    simp only [schneiderMatrix, gridX, gridY, schneiderRealMatrix, Matrix.of_apply, pts]
    have hp1 : (finProdFinEquiv.symm j).1.1 = j.1 / L := rfl
    have hp2 : (finProdFinEquiv.symm j).2.1 = j.1 % L := rfl
    rw [hp1, hp2]; push_cast; rfl
  rw [hdet_match] at hdet_ge1
  -- Step 2: verify reverse-side hypotheses (`0 < Λ'`, `S / k ≤ 8 / 5`, smallness `≤ 1 / (2M)`).
  have hΛ'_pos : 0 < Λ' := by
    have hR : (2 : ℝ) ^ S < (3 : ℝ) ^ k := by exact_mod_cast hpow
    have hlog := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hSk_le : (S : ℝ) / (k : ℝ) ≤ 8 / 5 := by
    have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_le_iff₀ hkR_pos]
    have h1 : (S : ℝ) * Real.log 2 < (k : ℝ) * Real.log 3 := by linarith
    have h2 : (k : ℝ) * Real.log 3 < (k : ℝ) * (109862 / 100000 : ℝ) := by nlinarith [log3_lt_109862_d]
    have h3 : (8 / 5 : ℝ) * (k : ℝ) * (69314 / 100000 : ℝ) < (8 / 5 : ℝ) * (k : ℝ) * Real.log 2 := by
      nlinarith [log2_gt_69314_d]
    nlinarith
  have hsmall : ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * Λ' ≤ 1 / (2 * ((K * L : ℕ) : ℝ)) := by
    have hKS_le1 : ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr hk_pos)]
      have h1 : (K - 1) * S₀ ≤ 20 * K ^ 2 := by
        dsimp only [S₀]; have := Nat.sub_le K 1; nlinarith
      have h2 : 69314 * (20 * K ^ 2) ≤ 69314 * 2 ^ (K - 1) := by
        have hK4 : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      exact_mod_cast le_trans h1 (le_trans (by omega : 20 * K ^ 2 ≤ 2 ^ (K - 1)) h2_le_k)
    have hΛ'_le : Λ' ≤ 1 / (2 * ((K * L : ℕ) : ℝ)) := by
      have h2M_pos : (0 : ℝ) < 2 * ((K * L : ℕ) : ℝ) := by dsimp only [L]; positivity
      have hexp_ge : 2 * ((K * L : ℕ) : ℝ) ≤ Real.exp ((43500 : ℝ) * (K : ℝ) ^ 4) := by
        have hlin : 2 * ((K * L : ℕ) : ℝ) ≤ (43500 : ℝ) * (K : ℝ) ^ 4 + 1 := by
          have hKL : ((K * L : ℕ) : ℝ) = 288 * (K : ℝ) ^ 2 := by dsimp only [L]; push_cast; ring
          rw [hKL]
          have hKR : (44 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK44
          have hK2_le4 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := by
            have hK2_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
            have hsq : (K : ℝ) ^ 4 = (K : ℝ) ^ 2 * (K : ℝ) ^ 2 := by ring
            nlinarith
          nlinarith [sq_nonneg (K : ℝ)]
        exact le_trans hlin (Real.add_one_le_exp _)
      have hinv := inv_anti₀ h2M_pos hexp_ge
      rw [← Real.exp_neg, ← one_div] at hinv
      have hneg : -((43500 : ℝ) * (K : ℝ) ^ 4) = -(43500 : ℝ) * (K : ℝ) ^ 4 := by ring
      rw [hneg] at hinv
      exact le_trans (le_of_lt hlt) hinv
    calc
      ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * Λ' ≤ 1 * Λ' :=
          mul_le_mul_of_nonneg_right hKS_le1 (le_of_lt hΛ'_pos)
      _ = Λ' := one_mul _
      _ ≤ 1 / (2 * ((K * L : ℕ) : ℝ)) := hΛ'_le
  have hS₀_pts : ∀ i : Fin (K * L), (pts i).2 ≤ S₀ := fun i => le_of_lt (sel i).2.2
  have ht_inj : Function.Injective (fun i : Fin (K * L) =>
      ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2) := by
    intro i₁ i₂ heq
    have hkR_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_R : ((pts i₁).1 : ℝ) * (k : ℝ) + ((pts i₁).2 : ℝ) * (S : ℝ) =
        ((pts i₂).1 : ℝ) * (k : ℝ) + ((pts i₂).2 : ℝ) * (S : ℝ) := by
      have h1 : ((pts i₁).1 : ℝ) + ((pts i₁).2 : ℝ) * (S : ℝ) / (k : ℝ) =
          ((pts i₂).1 : ℝ) + ((pts i₂).2 : ℝ) * (S : ℝ) / (k : ℝ) := by linarith
      have h2 := congrArg (fun z => z * (k : ℝ)) h1
      field_simp [hkR_ne] at h2; linarith
    have hgrid_eq : gridX k S (sel i₁) = gridX k S (sel i₂) := by
      have hcast : ((gridX k S (sel i₁) : ℤ) : ℝ) = ((gridX k S (sel i₂) : ℤ) : ℝ) := by
        simp only [gridX, Int.cast_add, Int.cast_mul, Int.cast_natCast]; exact hsum_R
      exact Int.cast_injective hcast
    exact hsel_inj (gridX_injective hk_ge2 hcop hS₀_le_k (congrArg (Int.cast : ℤ → ℚ) hgrid_eq))
  have ht_bnd : ∀ i : Fin (K * L),
      |((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2| ≤ X / 2 := by
    intro i
    have hr_le : ((pts i).1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_of_lt (sel i).1.2
    have hs_le : ((pts i).2 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast le_of_lt (sel i).2.2
    have hsum_nn : 0 ≤ ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) := by positivity
    have hsum_le_X : ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) ≤ X := by
      have hprod := mul_le_mul hs_le hSk_le (by positivity) (by positivity)
      have hX_eq : X = (R : ℝ) + (S₀ : ℝ) * (8 / 5 : ℝ) := by dsimp only [X, R, S₀]; push_cast; ring
      have hrew : ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) = ((pts i).2 : ℝ) * ((S : ℝ) / (k : ℝ)) := by ring
      linarith
    rw [abs_le]; constructor <;> linarith
  have hmain := schneider_det_abs_le_rev hk_pos (by omega : 1 ≤ K) (by dsimp only [L]; omega : 1 ≤ L)
    (by dsimp only [X]; positivity) (le_of_lt hΛ'_pos) hsmall pts hS₀_pts ht_inj ht_bnd
  have hU0 := family1_u0_lt_half_d hK44 hk_lt_2K
  have hUpert := family1_four_upert_lt_half_d hK44 h2_le_k hk_lt_2K hΛ'_pos hlt
  linarith

/-- Reverse-side coprime `C = 30` tail bound for `k ≥ 2 ^ 43`. -/
theorem linear_form_log2_log3_rev_coprime_tail {k S : ℕ}
    (hk : 2 ^ 43 ≤ k) (hpow : 2 ^ S < 3 ^ k) (hcop : Nat.Coprime S k) :
    (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
  have heff := linear_form_log2_log3_rev_effective hk hpow hcop
  set K : ℕ := Nat.log2 k + 1
  have h2_le_k : 2 ^ (K - 1) ≤ k := by simpa [K] using Nat.log2_self_le (by omega : k ≠ 0)
  have hk_lt_2K : k < 2 ^ K := Nat.lt_log2_self
  have hK44 : 44 ≤ K := by
    have h43_lt : 43 < K := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt hk hk_lt_2K)
    omega
  have hpoly4 := poly4_le_two_pow_sub_one_d K hK44
  have hcomp : (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ Real.exp (-(43500 : ℝ) * (K : ℝ) ^ 4) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hnat_R : ((30 * 100000 * 43500 * K ^ 4 : ℕ) : ℝ) ≤ ((69314 * 2 ^ (K - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hpoly4
    push_cast at hnat_R
    have h2k_R : ((2 : ℝ) ^ (K - 1)) ≤ (k : ℝ) := by exact_mod_cast h2_le_k
    nlinarith [log2_gt_69314_d]
  exact le_trans hcomp heff

/-- Reverse-side unimodular Farey-sandwich step for `2 ^ S < 3 ^ k` (`0 < k * log 3 - S * log 2`). -/
private theorem real_farey_sandwich_step_rev {p₀ q₀ p₁ q₁ k S : ℕ}
    (hq1 : 0 < q₁)
    (hunimod : p₁ * q₀ = p₀ * q₁ + 1)
    (hhigh : (q₁ : ℝ) * Real.log 3 < (p₁ : ℝ) * Real.log 2)
    (hk : 0 < k)
    (hpos : 0 < (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2)
    (hbound : (q₀ : ℝ) * ((k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) <
      (k : ℝ) * ((q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2)) :
    q₁ + q₀ ≤ k := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_R : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hq1_R : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq1
  have hratio_hi : q₁ * S < p₁ * k := by
    have h1 : (q₁ : ℝ) * (S : ℝ) * Real.log 2 < (q₁ : ℝ) * (k : ℝ) * Real.log 3 := by nlinarith
    have h2 : (q₁ : ℝ) * (k : ℝ) * Real.log 3 < (p₁ : ℝ) * (k : ℝ) * Real.log 2 := by nlinarith
    have hltR : (q₁ : ℝ) * (S : ℝ) < (p₁ : ℝ) * (k : ℝ) := by nlinarith
    exact Nat.cast_lt.mp (by push_cast; exact hltR : ((q₁ * S : ℕ) : ℝ) < ((p₁ * k : ℕ) : ℝ))
  have hratio_lo : p₀ * k < q₀ * S := by
    have hdiff : ((q₀ : ℝ) * (S : ℝ) - (p₀ : ℝ) * (k : ℝ)) * Real.log 2 =
        (k : ℝ) * ((q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2) -
          (q₀ : ℝ) * ((k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) := by ring
    have hpos_mul : 0 < ((q₀ : ℝ) * (S : ℝ) - (p₀ : ℝ) * (k : ℝ)) * Real.log 2 := by linarith
    have hltR : (p₀ : ℝ) * (k : ℝ) < (q₀ : ℝ) * (S : ℝ) := by nlinarith
    exact Nat.cast_lt.mp (by push_cast; exact hltR : ((p₀ * k : ℕ) : ℝ) < ((q₀ * S : ℕ) : ℝ))
  let a : ℕ := q₀ * S - p₀ * k
  let b : ℕ := p₁ * k - q₁ * S
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  have huniZ : (p₁ : ℤ) * (q₀ : ℤ) - (p₀ : ℤ) * (q₁ : ℤ) = 1 := by
    have hZ : ((p₁ * q₀ : ℕ) : ℤ) = ((p₀ * q₁ + 1 : ℕ) : ℤ) := by exact_mod_cast hunimod
    push_cast at hZ; linarith
  have hk_eq : k = a * q₁ + b * q₀ := by
    have hZ : (k : ℤ) = (a : ℤ) * (q₁ : ℤ) + (b : ℤ) * (q₀ : ℤ) := by
      have haZ : (a : ℤ) = (q₀ : ℤ) * (S : ℤ) - (p₀ : ℤ) * (k : ℤ) := by
        dsimp only [a]; rw [Int.ofNat_sub (le_of_lt hratio_lo)]; push_cast; rfl
      have hbZ : (b : ℤ) = (p₁ : ℤ) * (k : ℤ) - (q₁ : ℤ) * (S : ℤ) := by
        dsimp only [b]; rw [Int.ofNat_sub (le_of_lt hratio_hi)]; push_cast; rfl
      rw [haZ, hbZ]
      linear_combination -(k : ℤ) * huniZ
    exact_mod_cast hZ
  have h1 : q₁ ≤ a * q₁ := Nat.le_mul_of_pos_left q₁ ha
  have h2 : q₀ ≤ b * q₀ := Nat.le_mul_of_pos_left q₀ hb
  omega

/-- Reverse-side integer-certified Farey push using 50-digit `Log23CF` brackets. -/
private theorem real_farey_push_rev_of_nat_certs {p₀ q₀ p₁ q₁ c e k₀ k S : ℕ}
    (hq0 : 0 < q₀) (hq1 : 0 < q₁) (hp1 : 0 < p₁) (hk0 : 0 < k₀)
    (hunimod : p₁ * q₀ = p₀ * q₁ + 1)
    (hhigh_nat : q₁ * log3NumHi ≤ p₁ * log2NumLo)
    (hgap_nat : p₀ * log2NumHi + c ≤ q₀ * log3NumLo)
    (hdom : q₀ * 10 ^ 50 ≤ k₀ * c * 2 ^ e)
    (hk_ge : k₀ ≤ k)
    (hpos : 0 < (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2)
    (hexp : (2 : ℝ) ^ e * ((k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) ≤ 1) :
    q₁ + q₀ ≤ k := by
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ 50 := by positivity
  have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hhigh : (q₁ : ℝ) * Real.log 3 < (p₁ : ℝ) * Real.log 2 := by
    have h := mul_log2_sub_mul_log3_gt_of_nat (c := 0) hp1 (by simpa using hhigh_nat)
    simp only [Nat.cast_zero, zero_div] at h; linarith
  have hgap : (c : ℝ) / (10 : ℝ) ^ 50 < (q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2 := by
    have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq0
    have h1 : (q₀ : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) < (q₀ : ℝ) * Real.log 3 :=
      mul_lt_mul_of_pos_left log3_gt_lo hq0_pos
    have h2 : (p₀ : ℝ) * Real.log 2 ≤ (p₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) :=
      mul_le_mul_of_nonneg_left (le_of_lt log2_lt_hi) (Nat.cast_nonneg p₀)
    have hnat : ((p₀ * log2NumHi + c : ℕ) : ℝ) ≤ ((q₀ * log3NumLo : ℕ) : ℝ) :=
      Nat.cast_le.mpr hgap_nat
    push_cast at hnat
    have hdiv := div_le_div_of_nonneg_right hnat (le_of_lt h10_pos)
    have hsub : (c : ℝ) / (10 : ℝ) ^ 50 ≤
        (q₀ : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) - (p₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) := by
      have hrew : ((p₀ : ℝ) * (log2NumHi : ℝ) + (c : ℝ)) / (10 : ℝ) ^ 50 =
          (p₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) + (c : ℝ) / (10 : ℝ) ^ 50 := by ring
      have hrew2 : ((q₀ : ℝ) * (log3NumLo : ℝ)) / (10 : ℝ) ^ 50 =
          (q₀ : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) := by ring
      linarith
    linarith
  have hΛ_le : (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 ≤ 1 / (2 : ℝ) ^ e := by
    rw [le_div_iff₀ h2e_pos]; linarith
  have hdom_R : ((q₀ * 10 ^ 50 : ℕ) : ℝ) ≤ ((k₀ * c * 2 ^ e : ℕ) : ℝ) := Nat.cast_le.mpr hdom
  push_cast at hdom_R
  have hk_R : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge
  have hstep1 : (q₀ : ℝ) / (2 : ℝ) ^ e ≤ (k₀ : ℝ) * ((c : ℝ) / (10 : ℝ) ^ 50) := by
    rw [div_le_iff₀ h2e_pos]
    have h1 : (q₀ : ℝ) * (10 : ℝ) ^ 50 ≤ ((k₀ : ℝ) * (c : ℝ)) * (2 : ℝ) ^ e := by linarith
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt h10_pos)
    have hlhs : (q₀ : ℝ) * (10 : ℝ) ^ 50 / (10 : ℝ) ^ 50 = (q₀ : ℝ) :=
      mul_div_cancel_right₀ _ (ne_of_gt h10_pos)
    have hrhs : (k₀ : ℝ) * (c : ℝ) * (2 : ℝ) ^ e / (10 : ℝ) ^ 50 =
        (k₀ : ℝ) * ((c : ℝ) / (10 : ℝ) ^ 50) * (2 : ℝ) ^ e := by ring
    linarith
  have hbound : (q₀ : ℝ) * ((k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) <
      (k : ℝ) * ((q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2) := by
    have hleft : (q₀ : ℝ) * ((k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) ≤ (q₀ : ℝ) / (2 : ℝ) ^ e := by
      have := mul_le_mul_of_nonneg_left hΛ_le (Nat.cast_nonneg q₀)
      rwa [mul_one_div] at this
    have hmid : (k₀ : ℝ) * ((c : ℝ) / (10 : ℝ) ^ 50) ≤ (k : ℝ) * ((c : ℝ) / (10 : ℝ) ^ 50) :=
      mul_le_mul_of_nonneg_right hk_R (by positivity)
    have hright : (k : ℝ) * ((c : ℝ) / (10 : ℝ) ^ 50) <
        (k : ℝ) * ((q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2) :=
      mul_lt_mul_of_pos_left hgap (Nat.cast_pos.mpr (by omega))
    linarith
  exact real_farey_sandwich_step_rev hq1 hunimod hhigh (by omega) hpos hbound

/-- Reverse-side unconditional gap for ALL `1 ≤ k < 16,266` with `2 ^ S < 3 ^ k`:
`1 / 2 ^ 25 < k * Real.log 3 - S * Real.log 2`. -/
theorem cf_rev_gap_gt_inv_two_pow_25_of_lt_16266 {k S : ℕ} (hk : 1 ≤ k) (hlt : k < 16266)
    (hpow : 2 ^ S < 3 ^ k) :
    (1 : ℝ) / ((2 : ℝ) ^ 25) < (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
  have hpos : 0 < (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
    have hR : (2 : ℝ) ^ S < (3 : ℝ) ^ k := by exact_mod_cast hpow
    have hlog := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  by_contra hle; push Not at hle
  have h25_pos : (0 : ℝ) < (2 : ℝ) ^ 25 := by positivity
  have hexp : (2 : ℝ) ^ 25 * ((k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hle (le_of_lt h25_pos)
    field_simp [ne_of_gt h25_pos] at this; linarith
  have h16266 : 16266 ≤ k :=
    real_farey_push_rev_of_nat_certs
      (p₀ := 1054) (q₀ := 665) (p₁ := 24727) (q₁ := 15601)
      (c := 4365000000000000000000000000000000000000000000) (e := 25) (k₀ := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)
      hk hpos hexp
  omega

/-- Reverse-side 2-step CF push (`971 ≤ k → 3.47 × 10 ^ 24 ≤ k`):
any `k ≥ 971` with `0 < k * Real.log 3 - S * Real.log 2 < 2 ^ (-(k : ℝ) / 30)` satisfies
`3,473,229,337,418,774,934,657,366 ≤ k`. -/
theorem cf_rev_push_to_3e24_of_pow_div30 {k S : ℕ} (hk : 971 ≤ k)
    (hpos : 0 < (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2)
    (hlt : (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 < (2 : ℝ) ^ (-(k : ℝ) / 30)) :
    3473229337418774934657366 ≤ k := by
  have h16266 : 16266 ≤ k := by
    have hpow := rpow_neg_div_le_inv_two_pow (k := k) (C := 30) (e := 25) (by omega) (by omega)
    have hle : (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 ≤ 1 / (2 : ℝ) ^ 25 :=
      le_trans (le_of_lt hlt) hpow
    have h25_pos : (0 : ℝ) < (2 : ℝ) ^ 25 := by positivity
    have hexp : (2 : ℝ) ^ 25 * ((k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hle (le_of_lt h25_pos)
      field_simp [ne_of_gt h25_pos] at this; linarith
    exact real_farey_push_rev_of_nat_certs
      (p₀ := 1054) (q₀ := 665) (p₁ := 24727) (q₁ := 15601)
      (c := 4365000000000000000000000000000000000000000000) (e := 25) (k₀ := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)
      (by omega) hpos hexp
  have hpow2 := rpow_neg_div_le_inv_two_pow (k := k) (C := 30) (e := 150) (by omega) (by omega)
  have hle2 : (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 ≤ 1 / (2 : ℝ) ^ 150 :=
    le_trans (le_of_lt hlt) hpow2
  have h150_pos : (0 : ℝ) < (2 : ℝ) ^ 150 := by positivity
  have hexp2 : (2 : ℝ) ^ 150 * ((k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hle2 (le_of_lt h150_pos)
    field_simp [ne_of_gt h150_pos] at this; linarith
  exact real_farey_push_rev_of_nat_certs
    (p₀ := 2727782575569043909543559) (q₀ := 1721039188200292347893905)
    (p₁ := 2777155680644301964114340) (q₁ := 1752190149218482586763461)
    (c := 17200000000000000000000000) (e := 150) (k₀ := 16266)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl)
    h16266 hpos hexp2

/-- **Unconditional Reverse-Side Linear Form Bound (`971 ≤ k`, no coprimality)**:
for all `971 ≤ k` and `2 ^ S < 3 ^ k`,
`(2 : ℝ) ^ (-(k : ℝ) / 30) ≤ k * Real.log 3 - S * Real.log 2`. -/
theorem linear_form_log2_log3_rev_unconditional {k S : ℕ}
    (hk : 971 ≤ k) (hpow : 2 ^ S < 3 ^ k) :
    (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
  set d := Nat.gcd S k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right S (by omega)
  set S' := S / d
  set k' := k / d
  have hS_eq : S = d * S' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left S k)).symm
  have hk_eq : k = d * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right S k)).symm
  have hcop : Nat.Coprime S' k' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hk'_pos : 0 < k' := Nat.pos_of_mul_pos_left (hk_eq ▸ (by omega : 0 < k))
  have hk'_le : k' ≤ k := by rw [hk_eq]; exact Nat.le_mul_of_pos_left k' hd_pos
  have hpow' : 2 ^ S' < 3 ^ k' := by
    by_contra hle; push Not at hle
    have hd_le := Nat.pow_le_pow_left hle d
    rw [← pow_mul, ← pow_mul, mul_comm k' d, mul_comm S' d, ← hS_eq, ← hk_eq] at hd_le
    omega
  have hpos' : 0 < (k' : ℝ) * Real.log 3 - (S' : ℝ) * Real.log 2 := by
    have hR : (2 : ℝ) ^ S' < (3 : ℝ) ^ k' := by exact_mod_cast hpow'
    have hlog := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  have hscale : (k' : ℝ) * Real.log 3 - (S' : ℝ) * Real.log 2 ≤
      (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
    have hfactor : (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 =
        (d : ℝ) * ((k' : ℝ) * Real.log 3 - (S' : ℝ) * Real.log 2) := by
      have hSR : (S : ℝ) = (d : ℝ) * (S' : ℝ) := by exact_mod_cast hS_eq
      have hkR : (k : ℝ) = (d : ℝ) * (k' : ℝ) := by exact_mod_cast hk_eq
      rw [hSR, hkR]; ring
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    rw [hfactor]; nlinarith
  have hmono_rpow : (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (2 : ℝ) ^ (-(k' : ℝ) / 30) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hk'R : (k' : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk'_le
    linarith
  by_cases h16266 : k' < 16266
  · have hgap := cf_rev_gap_gt_inv_two_pow_25_of_lt_16266 hk'_pos h16266 hpow'
    have hrpow := rpow_neg_div_le_inv_two_pow (k := k) (C := 30) (e := 25) (by omega) (by omega)
    linarith
  · by_cases h3e24 : k' < 3473229337418774934657366
    · have hge' : (2 : ℝ) ^ (-(k' : ℝ) / 30) ≤ (k' : ℝ) * Real.log 3 - (S' : ℝ) * Real.log 2 := by
        by_contra hcontra; push Not at hcontra
        have := cf_rev_push_to_3e24_of_pow_div30 (by omega) hpos' hcontra
        omega
      linarith
    · have hge' := linear_form_log2_log3_rev_coprime_tail
        (le_trans (by decide : 2 ^ 43 ≤ 3473229337418774934657366) (by omega)) hpow' hcop
      linarith

private theorem nat_log2_mono_d {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Nat.log2 a ≤ Nat.log2 b := by
  have hlt : 2 ^ Nat.log2 a < 2 ^ (Nat.log2 b + 1) :=
    lt_of_le_of_lt (le_trans (Nat.log2_self_le (by omega)) hab) Nat.lt_log2_self
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  omega

private theorem exp_le_baker_small_t_d :
    ∀ t : ℕ, 1 ≤ t → t ≤ 43 → 69315 * 2 ^ t ≤ 30 * 100000 * 60000 * t ^ 4 := by
  intro t ht1 ht43
  rcases (by omega : t ≤ 6 ∨ 7 ≤ t) with hsmall | hlarge
  · interval_cases t <;> norm_num
  · suffices hstep : ∀ d : ℕ, 7 ≤ 43 - d →
        69315 * 2 ^ (43 - d) ≤ 30 * 100000 * 60000 * (43 - d) ^ 4 by
      simpa [Nat.sub_sub_self ht43] using hstep (43 - t) (by omega)
    intro d
    induction d with
    | zero => intro _; norm_num
    | succ d ih =>
      intro h7
      have ih' := ih (by omega)
      set m := 43 - (d + 1)
      have hm_eq : 43 - d = m + 1 := by omega
      rw [hm_eq, pow_succ'] at ih'
      have hpow4 : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
        have hm2 : 7 * m ≤ m ^ 2 := by nlinarith
        have hm3 : 7 * m ^ 2 ≤ m ^ 3 := by nlinarith
        nlinarith
      have hmul : 2 * (69315 * 2 ^ m) ≤ 2 * (30 * 100000 * 60000 * m ^ 4) := by
        calc
          2 * (69315 * 2 ^ m) = 69315 * (2 * 2 ^ m) := by ring
          _ ≤ 30 * 100000 * 60000 * (m + 1) ^ 4 := ih'
          _ ≤ 30 * 100000 * 60000 * (2 * m ^ 4) := Nat.mul_le_mul_left _ hpow4
          _ = 2 * (30 * 100000 * 60000 * m ^ 4) := by ring
      omega

/-- **Unconditional All-`k ≥ 1` Reverse-Side Baker-Type Bound (Zero Threshold, No Coprimality)**:
for every `1 ≤ k` and `2 ^ S < 3 ^ k`,
`Real.exp (-60000 * (Nat.log2 k + 1) ^ 4) ≤ k * Real.log 3 - S * Real.log 2`. -/
theorem linear_form_log2_log3_rev_baker_unconditional {k S : ℕ}
    (hk : 1 ≤ k) (hpow : 2 ^ S < 3 ^ k) :
    Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
      (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
  set d := Nat.gcd S k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right S (by omega)
  set S' := S / d
  set k' := k / d
  have hS_eq : S = d * S' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left S k)).symm
  have hk_eq : k = d * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right S k)).symm
  have hcop : Nat.Coprime S' k' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hk'_pos : 0 < k' := Nat.pos_of_mul_pos_left (hk_eq ▸ (by omega : 0 < k))
  have hk'_le : k' ≤ k := by rw [hk_eq]; exact Nat.le_mul_of_pos_left k' hd_pos
  have hpow' : 2 ^ S' < 3 ^ k' := by
    by_contra hle; push Not at hle
    have hd_le := Nat.pow_le_pow_left hle d
    rw [← pow_mul, ← pow_mul, mul_comm k' d, mul_comm S' d, ← hS_eq, ← hk_eq] at hd_le
    omega
  have hscale : (k' : ℝ) * Real.log 3 - (S' : ℝ) * Real.log 2 ≤
      (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
    have hpos' : 0 < (k' : ℝ) * Real.log 3 - (S' : ℝ) * Real.log 2 := by
      have hR : (2 : ℝ) ^ S' < (3 : ℝ) ^ k' := by exact_mod_cast hpow'
      have hlog := Real.log_lt_log (by positivity) hR
      rw [Real.log_pow, Real.log_pow] at hlog; linarith
    have hfactor : (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 =
        (d : ℝ) * ((k' : ℝ) * Real.log 3 - (S' : ℝ) * Real.log 2) := by
      have hSR : (S : ℝ) = (d : ℝ) * (S' : ℝ) := by exact_mod_cast hS_eq
      have hkR : (k : ℝ) = (d : ℝ) * (k' : ℝ) := by exact_mod_cast hk_eq
      rw [hSR, hkR]; ring
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    rw [hfactor]; nlinarith
  have hmono_exp :
      Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
        Real.exp (-(60000 : ℝ) * ((Nat.log2 k' + 1 : ℕ) : ℝ) ^ 4) := by
    apply Real.exp_le_exp.mpr
    have hlog_mono : ((Nat.log2 k' + 1 : ℕ) : ℝ) ≤ ((Nat.log2 k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (nat_log2_mono_d hk'_pos hk'_le) 1
    have hpow4 := pow_le_pow_left₀ (by positivity) hlog_mono 4
    linarith
  refine le_trans hmono_exp (le_trans ?_ hscale)
  by_cases h16266 : k' < 16266
  · have hgap := cf_rev_gap_gt_inv_two_pow_25_of_lt_16266 hk'_pos h16266 hpow'
    have hexp_le : Real.exp (-(60000 : ℝ) * ((Nat.log2 k' + 1 : ℕ) : ℝ) ^ 4) ≤ 1 / (2 : ℝ) ^ 25 := by
      have h1_pow4 : (1 : ℝ) ≤ ((Nat.log2 k' + 1 : ℕ) : ℝ) ^ 4 :=
        one_le_pow₀ (by exact_mod_cast Nat.succ_pos (Nat.log2 k'))
      have h2_25 : (1 : ℝ) / (2 : ℝ) ^ 25 = Real.exp (-(25 : ℝ) * Real.log 2) := by
        rw [neg_mul, Real.exp_neg, ← one_div]; congr 1
        rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2_25]; apply Real.exp_le_exp.mpr; nlinarith [log2_lt_69315_d]
    exact le_trans hexp_le (le_of_lt hgap)
  · by_cases h43 : k' < 2 ^ 43
    · have hge' := linear_form_log2_log3_rev_unconditional (by omega : 971 ≤ k') hpow'
      set t : ℕ := Nat.log2 k' + 1
      have ht43 : t ≤ 43 := by
        have hlt := lt_of_le_of_lt (Nat.log2_self_le (by omega : k' ≠ 0)) h43
        have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
        omega
      have hdom := exp_le_baker_small_t_d t (Nat.succ_pos _) ht43
      have hcomp : Real.exp (-(60000 : ℝ) * (t : ℝ) ^ 4) ≤ (2 : ℝ) ^ (-(k' : ℝ) / 30) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        have hk'_lt : (k' : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast le_of_lt (Nat.lt_log2_self (n := k'))
        have hdom_R : ((69315 * 2 ^ t : ℕ) : ℝ) ≤ ((30 * 100000 * 60000 * t ^ 4 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hdom
        push_cast at hdom_R
        nlinarith [log2_lt_69315_d, Nat.cast_nonneg (α := ℝ) k']
      exact le_trans hcomp hge'
    · have heff := linear_form_log2_log3_rev_effective (by omega : 2 ^ 43 ≤ k') hpow' hcop
      refine le_trans ?_ heff
      apply Real.exp_le_exp.mpr
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log2 k' + 1)) 4]

private theorem two_pow_ne_three_pow {k S : ℕ} (hS : 1 ≤ S) : 2 ^ S ≠ 3 ^ k := by
  intro heq
  have h2dvd : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
  rw [heq] at h2dvd
  have hcop : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
  have h1 := hcop.gcd_eq_one
  have h2 := Nat.dvd_gcd (dvd_refl 2) h2dvd
  omega

/-- **Full Two-Sided Unconditional Effective Baker-Type Linear Form in `Real.log 2` and `Real.log 3`**:
for EVERY `1 ≤ k` and `1 ≤ S` (both `3 ^ k < 2 ^ S` and `2 ^ S < 3 ^ k`),
`Real.exp (-60000 * (Nat.log2 k + 1) ^ 4) ≤ |S * Real.log 2 - k * Real.log 3|`. -/
theorem linear_form_log2_log3_two_sided {k S : ℕ} (hk : 1 ≤ k) (hS : 1 ≤ S) :
    Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  have hne : 2 ^ S ≠ 3 ^ k := two_pow_ne_three_pow hS
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := linear_form_log2_log3_rev_baker_unconditional hk hlt
    exact le_trans h (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
  · have h := linear_form_log2_log3_baker_unconditional hk hgt
    exact le_trans h (le_abs_self _)

/-- Symmetric `max k S` form of the two-sided Baker-type linear form bound. -/
theorem linear_form_log2_log3_two_sided_max {k S : ℕ} (hk : 1 ≤ k) (hS : 1 ≤ S) :
    Real.exp (-(60000 : ℝ) * ((Nat.log2 (max k S) + 1 : ℕ) : ℝ) ^ 4) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  refine le_trans ?_ (linear_form_log2_log3_two_sided hk hS)
  apply Real.exp_le_exp.mpr
  have hlog : ((Nat.log2 k + 1 : ℕ) : ℝ) ≤ ((Nat.log2 (max k S) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (nat_log2_mono_d hk (le_max_left k S)) 1
  have hpow4 := pow_le_pow_left₀ (by positivity) hlog 4
  linarith

/-- Two-sided `C = 30` exponential lower bound for all `971 ≤ k` and `1 ≤ S`. -/
theorem linear_form_log2_log3_two_sided_div30 {k S : ℕ} (hk : 971 ≤ k) (hS : 1 ≤ S) :
    (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  have hne : 2 ^ S ≠ 3 ^ k := two_pow_ne_three_pow hS
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := linear_form_log2_log3_rev_unconditional hk hlt
    exact le_trans h (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
  · have h := linear_form_log2_log3_unconditional hk hgt
    exact le_trans h (le_abs_self _)

/-- **Two-Sided Effective Lower Bound on `|(2 : ℝ) ^ S - (3 : ℝ) ^ k|` (All `1 ≤ k, 1 ≤ S`)**:
`min (2 ^ S) (3 ^ k) * Real.exp (-60000 * (Nat.log2 k + 1) ^ 4) ≤ |2 ^ S - 3 ^ k|`. -/
theorem abs_two_pow_sub_three_pow_lower_bound {k S : ℕ} (hk : 1 ≤ k) (hS : 1 ≤ S) :
    min ((2 : ℝ) ^ S) ((3 : ℝ) ^ k) * Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
      |(2 : ℝ) ^ S - (3 : ℝ) ^ k| := by
  have hne : 2 ^ S ≠ 3 ^ k := two_pow_ne_three_pow hS
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hR : (2 : ℝ) ^ S < (3 : ℝ) ^ k := by exact_mod_cast hlt
    rw [min_eq_left (le_of_lt hR), abs_of_neg (by linarith), neg_sub]
    have hlog := linear_form_log2_log3_rev_baker_unconditional hk hlt
    have hratio : (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 ≤ ((3 : ℝ) ^ k - (2 : ℝ) ^ S) / (2 : ℝ) ^ S := by
      have hdiv_eq : Real.log ((3 : ℝ) ^ k / (2 : ℝ) ^ S) = (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have hle := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ k / (2 : ℝ) ^ S)
      rw [hdiv_eq] at hle
      have hsub : (3 : ℝ) ^ k / (2 : ℝ) ^ S - 1 = ((3 : ℝ) ^ k - (2 : ℝ) ^ S) / (2 : ℝ) ^ S := by
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ S)]
      linarith
    have hcomb := le_trans hlog hratio
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S)
    rwa [mul_div_cancel₀ _ (ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ S))] at hmul
  · have hR : (3 : ℝ) ^ k < (2 : ℝ) ^ S := by exact_mod_cast hgt
    rw [min_eq_right (le_of_lt hR), abs_of_pos (by linarith)]
    have hlog := linear_form_log2_log3_baker_unconditional hk hgt
    have hratio : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤ ((2 : ℝ) ^ S - (3 : ℝ) ^ k) / (3 : ℝ) ^ k := by
      have hdiv_eq : Real.log ((2 : ℝ) ^ S / (3 : ℝ) ^ k) = (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have hle := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ S / (3 : ℝ) ^ k)
      rw [hdiv_eq] at hle
      have hsub : (2 : ℝ) ^ S / (3 : ℝ) ^ k - 1 = ((2 : ℝ) ^ S - (3 : ℝ) ^ k) / (3 : ℝ) ^ k := by
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < (3 : ℝ) ^ k)]
      linarith
    have hcomb := le_trans hlog hratio
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ k)
    rwa [mul_div_cancel₀ _ (ne_of_gt (by positivity : (0 : ℝ) < (3 : ℝ) ^ k))] at hmul

end TwoSidedLinearForm

/-!
## 3. Sharp Real-Log Simons–de Weger Height Bound and Unconditional Elimination of ALL `m`-Cycles (`1 ≤ m ≤ 15`)
-/

section SharpDeepMCycles

/-- **Sharp Real-Log Simons–de Weger Height Bound (Unconditional, All `m ≥ 1`)**:
replaces the crude `3 ^ 5 < 2 ^ 8` rationalizer with the exact real-logarithm inequality
`C.K * (Real.log 3 - Real.log 2) ≤ ((Real.log 3 / Real.log 2) ^ m - 1) * Real.log (C.x i₀ + 1)`. -/
theorem mCycle_sharp_real_log_height {m : ℕ} (C : MCycle m) (i₀ : Fin m) :
    (C.K : ℝ) * (Real.log 3 - Real.log 2) ≤
      ((Real.log 3 / Real.log 2) ^ m - 1) * Real.log ((C.x i₀ + 1 : ℕ) : ℝ) := by
  set D := C.rotate i₀
  have hDK : D.K = C.K := C.rotate_K i₀
  have hDx0 : D.x ⟨0, C.hm⟩ = C.x i₀ := C.rotate_x_zero i₀
  rw [← hDK, ← hDx0]
  let P : ℕ → ℕ := fun r => ∑ j ∈ Finset.range r, if h : j < m then D.k ⟨j, h⟩ else 0
  have hP_succ : ∀ r (hr : r < m), P (r + 1) = P r + D.k ⟨r, hr⟩ := by
    intro r hr; dsimp only [P]; rw [Finset.sum_range_succ, dite_eq_left hr]
  have hP_m : P m = D.K := by
    unfold MCycle.K; dsimp only [P]
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < m then D.k ⟨j, h⟩ else 0)]
    exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  -- Pure-`ℕ` chaining: `2 ^ P j * (D.x j + 1) ≤ 3 ^ P j * (D.x 0 + 1)`.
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
  -- Real-log recurrence: `P (j + 1) * log 2 ≤ P j * log 3 + log (D.x 0 + 1)`.
  have hstep_log : ∀ j (hj : j < m),
      (P (j + 1) : ℝ) * Real.log 2 ≤ (P j : ℝ) * Real.log 3 + Real.log ((D.x ⟨0, C.hm⟩ + 1 : ℕ) : ℝ) := by
    intro j hj
    have h2kj : 2 ^ D.k ⟨j, hj⟩ ≤ D.x ⟨j, hj⟩ + 1 := by
      rw [D.hx_eq ⟨j, hj⟩]; exact Nat.le_mul_of_pos_left _ (D.hh_pos ⟨j, hj⟩)
    have hnat : 2 ^ P (j + 1) ≤ 3 ^ P j * (D.x ⟨0, C.hm⟩ + 1) := by
      rw [hP_succ j hj, pow_add]
      exact le_trans (Nat.mul_le_mul_left _ h2kj) (hchain j hj)
    have hR : (2 : ℝ) ^ P (j + 1) ≤ (3 : ℝ) ^ P j * ((D.x ⟨0, C.hm⟩ + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hlog := Real.log_le_log (by positivity) hR
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    exact hlog
  -- Induct on `r ≤ m` to solve the linear recurrence exactly!
  set β : ℝ := Real.log 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_pos : 0 < β := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hrec : ∀ r (hr : r ≤ m),
      (P r : ℝ) * (Real.log 3 - Real.log 2) ≤ (β ^ r - 1) * Real.log ((D.x ⟨0, C.hm⟩ + 1 : ℕ) : ℝ) := by
    intro r hr
    induction r with
    | zero => simp [P]
    | succ r ih =>
      have hr_lt : r < m := by omega
      have hprev := ih (le_of_lt hr_lt)
      have hstep := hstep_log r hr_lt
      have hstep_div : (P (r + 1) : ℝ) ≤ β * (P r : ℝ) + Real.log ((D.x ⟨0, C.hm⟩ + 1 : ℕ) : ℝ) / Real.log 2 := by
        have h := div_le_div_of_nonneg_right hstep (le_of_lt hlog2_pos)
        rw [mul_div_cancel_right₀ _ (ne_of_gt hlog2_pos), add_div, mul_div_assoc] at h
        have hcomm : (P r : ℝ) * (Real.log 3 / Real.log 2) = β * (P r : ℝ) := by dsimp only [β]; ring
        linarith
      have hdiff_pos : 0 < Real.log 3 - Real.log 2 := by
        linarith [log2_lt_69315_d, log3_gt_109861_d]
      have h1 := mul_le_mul_of_nonneg_right hstep_div (le_of_lt hdiff_pos)
      have h2 := mul_le_mul_of_nonneg_left hprev (le_of_lt hβ_pos)
      have hβ_sub : (Real.log 3 - Real.log 2) / Real.log 2 = β - 1 := by
        dsimp only [β]; field_simp [ne_of_gt hlog2_pos]
      have halg : β * (β ^ r - 1) + (β - 1) = β ^ (r + 1) - 1 := by rw [pow_succ']; ring
      calc
        (P (r + 1) : ℝ) * (Real.log 3 - Real.log 2)
            ≤ (β * (P r : ℝ) + Real.log ((D.x ⟨0, C.hm⟩ + 1 : ℕ) : ℝ) / Real.log 2) *
                (Real.log 3 - Real.log 2) := h1
        _ = β * ((P r : ℝ) * (Real.log 3 - Real.log 2)) +
              ((Real.log 3 - Real.log 2) / Real.log 2) * Real.log ((D.x ⟨0, C.hm⟩ + 1 : ℕ) : ℝ) := by ring
        _ ≤ β * ((β ^ r - 1) * Real.log ((D.x ⟨0, C.hm⟩ + 1 : ℕ) : ℝ)) +
              (β - 1) * Real.log ((D.x ⟨0, C.hm⟩ + 1 : ℕ) : ℝ) := by rw [hβ_sub]; linarith
        _ = (β * (β ^ r - 1) + (β - 1)) * Real.log ((D.x ⟨0, C.hm⟩ + 1 : ℕ) : ℝ) := by ring
        _ = (β ^ (r + 1) - 1) * Real.log ((D.x ⟨0, C.hm⟩ + 1 : ℕ) : ℝ) := by rw [halg]
  simpa [hP_m] using hrec m le_rfl

/-- Universal unconditional lower bound `2966 ≤ C.K` for every nontrivial `m`-cycle (`m ≥ 1`),
directly from `DeepCycleBound.nontrivial_cycle_length_ge_2966`. -/
theorem mCycle_K_ge_2966 {m : ℕ} (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : 2966 ≤ C.K :=
  (nontrivial_cycle_length_ge_2966 hnt (C.x_odd ⟨0, C.hm⟩) C.K_pos C.syracuseIter_K).2.1

/-- Every element of a nontrivial `m`-cycle is strictly greater than `1`. -/
private theorem mCycle_one_lt_x {m : ℕ} (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) (i : Fin m) :
    1 < C.x i := by
  have hpos := C.x_pos i
  by_contra hle
  have hxi1 : C.x i = 1 := by omega
  set D := C.rotate i
  have hD0 : D.x ⟨0, C.hm⟩ = 1 := by rw [C.rotate_x_zero i, hxi1]
  have hDall : ∀ j (hj : j < m), D.x ⟨j, hj⟩ = 1 := by
    intro j hj
    induction j with
    | zero => exact hD0
    | succ r ih =>
      have hr : r < m := by omega
      have hxr := ih hr
      have hx_eq := D.hx_eq ⟨r, hr⟩
      rw [hxr] at hx_eq
      have h2k : 2 ≤ 2 ^ D.k ⟨r, hr⟩ := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ D.k ⟨r, hr⟩ := Nat.pow_le_pow_right (by omega) (D.hk _)
      have hh_pos := D.hh_pos ⟨r, hr⟩
      have hhh1 : D.h ⟨r, hr⟩ = 1 := by nlinarith
      have hk1 : D.k ⟨r, hr⟩ = 1 :=
        Nat.pow_right_injective (by omega : 2 ≤ 2) (by simpa using (by nlinarith : 2 ^ D.k ⟨r, hr⟩ = 2))
      have hstep := D.hstep ⟨r, hr⟩
      rw [hhh1, hk1] at hstep
      have hfin : (⟨(r + 1) % m, Nat.mod_lt _ C.hm⟩ : Fin m) = ⟨r + 1, hj⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hfin] at hstep
      norm_num at hstep
      have h2l : 2 ≤ 2 ^ D.ℓ ⟨r, hr⟩ := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ D.ℓ ⟨r, hr⟩ := Nat.pow_le_pow_right (by omega) (D.hℓ _)
      have hnext_pos := D.x_pos ⟨r + 1, hj⟩
      nlinarith
  let j0 : ℕ := (m - i.val) % m
  have hj0 : j0 < m := Nat.mod_lt _ C.hm
  have hDj0 := hDall j0 hj0
  have hmod : (j0 + i.val) % m = 0 := by
    dsimp only [j0]; rw [Nat.mod_add_mod, Nat.sub_add_cancel (le_of_lt i.isLt), Nat.mod_self]
  have hCx0 : C.x ⟨0, C.hm⟩ = 1 := by
    change C.x ⟨(j0 + i.val) % m, Nat.mod_lt _ C.hm⟩ = 1 at hDj0
    rwa [show (⟨(j0 + i.val) % m, Nat.mod_lt _ C.hm⟩ : Fin m) = ⟨0, C.hm⟩ from Fin.ext hmod] at hDj0
  omega

/-- Universal unconditional element lower bound `917,505 ≤ C.x i` for EVERY nontrivial `m`-cycle
(`1 < C.x 0`) and EVERY `i : Fin m`, directly from `DeepCycleBound.syracuse_no_nontrivial_cycle_le_917504`. -/
theorem mCycle_min_ge_917505 {m : ℕ} (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) (i : Fin m) :
    917505 ≤ C.x i := by
  have h1 := mCycle_one_lt_x C hnt i
  by_contra hlt; push Not at hlt
  set D := C.rotate i
  have hper : SyracusePeriodic (C.x i) := by
    refine ⟨D.K, D.K_pos, ?_⟩
    have hcyc := D.syracuseIter_K
    rwa [C.rotate_x_zero i] at hcyc
  have heq1 := syracuse_no_nontrivial_cycle_le_917504 (C.x_odd i) (by omega) hper
  omega

/-- Sharp logarithmic gap upper bound `< m / C.x i₀` for every `C : MCycle m` at any minimum `i₀`. -/
theorem mCycle_log_gap_lt_m_div_min {m : ℕ} (C : MCycle m)
    {i₀ : Fin m} (hmin : ∀ i, C.x i₀ ≤ C.x i) :
    (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 < (m : ℝ) / (C.x i₀ : ℝ) := by
  set xmin := C.x i₀
  have hxmin_pos : 0 < xmin := C.x_pos i₀
  have hxmin_R : (0 : ℝ) < (xmin : ℝ) := Nat.cast_pos.mpr hxmin_pos
  have hprod_R : (2 : ℝ) ^ C.S * (xmin : ℝ) ^ m < (3 : ℝ) ^ C.K * ((xmin + 1 : ℕ) : ℝ) ^ m := by
    exact_mod_cast mCycle_product_bound C hxmin_pos hmin
  have hlog := Real.log_lt_log (by positivity) hprod_R
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hsub : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 <
      (m : ℝ) * (Real.log ((xmin + 1 : ℕ) : ℝ) - Real.log (xmin : ℝ)) := by linarith
  have hdiv_log : Real.log ((xmin + 1 : ℕ) : ℝ) - Real.log (xmin : ℝ) =
      Real.log (((xmin + 1 : ℕ) : ℝ) / (xmin : ℝ)) :=
    (Real.log_div (by positivity) (ne_of_gt hxmin_R)).symm
  have hle_inv : Real.log (((xmin + 1 : ℕ) : ℝ) / (xmin : ℝ)) ≤ 1 / (xmin : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((xmin + 1 : ℕ) : ℝ) / (xmin : ℝ))
    have heq : ((xmin + 1 : ℕ) : ℝ) / (xmin : ℝ) - 1 = 1 / (xmin : ℝ) := by
      push_cast; field_simp [ne_of_gt hxmin_R]; ring
    linarith
  rw [hdiv_log] at hsub
  have hstep := lt_of_lt_of_le hsub (mul_le_mul_of_nonneg_left hle_inv (Nat.cast_nonneg m))
  rwa [mul_one_div] at hstep

/-- Rational-bound certified Farey push (for `M_den * (S * log 2 - k * log 3) ≤ M_num`). -/
private theorem real_farey_push_of_rat_cert {p₀ q₀ p₁ q₁ c M_num M_den k₀ k S : ℕ}
    (hq0 : 0 < q₀) (hp1 : 0 < p₁) (hMden : 0 < M_den) (hk0 : 0 < k₀)
    (hunimod : p₁ * q₀ = p₀ * q₁ + 1)
    (hlow_nat : p₀ * log2NumHi ≤ q₀ * log3NumLo)
    (hgap_nat : q₁ * log3NumHi + c ≤ p₁ * log2NumLo)
    (hdom : q₁ * M_num * 10 ^ 50 ≤ k₀ * c * M_den)
    (hk_ge : k₀ ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hrat : (M_den : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤ (M_num : ℝ)) :
    q₁ + q₀ ≤ k := by
  have hlow := mul_log2_lt_mul_log3_of_nat hq0 hlow_nat
  have hgap := mul_log2_sub_mul_log3_gt_of_nat hp1 hgap_nat
  have hMden_pos : (0 : ℝ) < (M_den : ℝ) := Nat.cast_pos.mpr hMden
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ 50 := by positivity
  have hΛ_le : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤ (M_num : ℝ) / (M_den : ℝ) := by
    rw [le_div_iff₀ hMden_pos]; linarith
  have hdom_R : ((q₁ * M_num * 10 ^ 50 : ℕ) : ℝ) ≤ ((k₀ * c * M_den : ℕ) : ℝ) := Nat.cast_le.mpr hdom
  push_cast at hdom_R
  have hstep1 : (q₁ : ℝ) * ((M_num : ℝ) / (M_den : ℝ)) ≤ (k₀ : ℝ) * ((c : ℝ) / (10 : ℝ) ^ 50) := by
    rw [mul_div_assoc', div_le_iff₀ hMden_pos]
    have h2 := div_le_div_of_nonneg_right hdom_R (le_of_lt h10_pos)
    have hlhs : (q₁ : ℝ) * (M_num : ℝ) * (10 : ℝ) ^ 50 / (10 : ℝ) ^ 50 = (q₁ : ℝ) * (M_num : ℝ) :=
      mul_div_cancel_right₀ _ (ne_of_gt h10_pos)
    have hrhs : (k₀ : ℝ) * (c : ℝ) * (M_den : ℝ) / (10 : ℝ) ^ 50 =
        (k₀ : ℝ) * ((c : ℝ) / (10 : ℝ) ^ 50) * (M_den : ℝ) := by ring
    linarith
  have hk_R : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge
  have hbound : (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) <
      (k : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) := by
    have hleft := mul_le_mul_of_nonneg_left hΛ_le (Nat.cast_nonneg q₁)
    have hmid := mul_le_mul_of_nonneg_right hk_R (by positivity : (0 : ℝ) ≤ (c : ℝ) / (10 : ℝ) ^ 50)
    have hright : (k : ℝ) * ((c : ℝ) / (10 : ℝ) ^ 50) <
        (k : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) :=
      mul_lt_mul_of_pos_left hgap (Nat.cast_pos.mpr (by omega : 0 < k))
    linarith
  exact (real_farey_sandwich_step hunimod hlow (by omega) hpos hbound).2.1

/-- For every `m ≤ 15` and every `C : MCycle m`, `(C.K : ℝ) * Real.log 2 ≤ 1709 * Real.log (C.x i₀ + 1)`. -/
private theorem mCycle_log_xmin_ge_div_1709 {m : ℕ} (hm15 : m ≤ 15) (C : MCycle m) (i₀ : Fin m) :
    (C.K : ℝ) * Real.log 2 ≤ 1709 * Real.log ((C.x i₀ + 1 : ℕ) : ℝ) := by
  have hsharp := mCycle_sharp_real_log_height C i₀
  set β : ℝ := Real.log 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_lo : (1584962 / 1000000 : ℝ) < β := by
    dsimp only [β]; rw [lt_div_iff₀ hlog2_pos]
    have h1 := log2_lt_69315_d
    have h2 := log3_gt_lo; unfold log3NumLo at h2
    have h3 := log2_lt_hi; unfold log2NumHi at h3
    nlinarith
  have hβ_hi : β < (1584963 / 1000000 : ℝ) := by
    dsimp only [β]; rw [div_lt_iff₀ hlog2_pos]
    have h2 := log3_lt_hi; unfold log3NumHi at h2
    have h3 := log2_gt_lo; unfold log2NumLo at h3
    nlinarith
  have hβ_ge1 : (1 : ℝ) ≤ β := by linarith
  have hpow_le : β ^ m ≤ (1584963 / 1000000 : ℝ) ^ 15 := by
    calc
      β ^ m ≤ β ^ 15 := pow_le_pow_right₀ hβ_ge1 hm15
      _ ≤ (1584963 / 1000000 : ℝ) ^ 15 := pow_le_pow_left₀ (by linarith) (le_of_lt hβ_hi) 15
  have hratio_le : β ^ m - 1 ≤ 1709 * (β - 1) := by
    have hnum : (1584963 / 1000000 : ℝ) ^ 15 - 1 ≤ 1709 * (1584962 / 1000000 - 1) := by norm_num
    linarith
  have hlog_xmin_nn : 0 ≤ Real.log ((C.x i₀ + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ C.x i₀ + 1))
  have h1 : (C.K : ℝ) * (Real.log 3 - Real.log 2) ≤
      1709 * (β - 1) * Real.log ((C.x i₀ + 1 : ℕ) : ℝ) :=
    le_trans hsharp (mul_le_mul_of_nonneg_right hratio_le hlog_xmin_nn)
  have hβ1_eq : β - 1 = (Real.log 3 - Real.log 2) / Real.log 2 := by
    dsimp only [β]; field_simp [ne_of_gt hlog2_pos]
  rw [hβ1_eq] at h1
  have hdiff_pos : 0 < Real.log 3 - Real.log 2 := by linarith [log2_lt_69315_d, log3_gt_109861_d]
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
  have hrew : 1709 * ((Real.log 3 - Real.log 2) / Real.log 2) * Real.log ((C.x i₀ + 1 : ℕ) : ℝ) * Real.log 2 =
      1709 * Real.log ((C.x i₀ + 1 : ℕ) : ℝ) * (Real.log 3 - Real.log 2) := by
    field_simp [ne_of_gt hlog2_pos]
  rw [hrew] at hmul
  nlinarith

/-- Helper: from `C.K * Real.log 2 ≤ 1709 * Real.log (xmin + 1)` and `1709 * (e + 5) ≤ C.K`
(for `m ≤ 15`), deduce `(2 : ℝ) ^ e * (C.S * Real.log 2 - C.K * Real.log 3) ≤ 1`. -/
private theorem mCycle_two_pow_mul_gap_le_one {m e : ℕ} (hm15 : m ≤ 15) (C : MCycle m)
    {i₀ : Fin m} (hmin : ∀ i, C.x i₀ ≤ C.x i) (hKe : 1709 * (e + 5) ≤ C.K) :
    (2 : ℝ) ^ e * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤ 1 := by
  have hht := mCycle_log_xmin_ge_div_1709 hm15 C i₀
  have hgap := mCycle_log_gap_lt_m_div_min C hmin
  have hxmin_pos : 0 < C.x i₀ := C.x_pos i₀
  have h2_le_xmin1 : (2 : ℝ) ^ (e + 5) ≤ ((C.x i₀ + 1 : ℕ) : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_le : Real.log ((2 : ℝ) ^ (e + 5)) ≤ Real.log ((C.x i₀ + 1 : ℕ) : ℝ) := by
      rw [Real.log_pow]
      have hKe_R : (1709 : ℝ) * ((e + 5 : ℕ) : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hKe
      have hmul := mul_le_mul_of_nonneg_right hKe_R (le_of_lt hlog2_pos)
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
  have hm_le15 : (m : ℝ) ≤ 15 := by exact_mod_cast hm15
  have hgap2 : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 < 30 / ((C.x i₀ + 1 : ℕ) : ℝ) := by
    have h1 : (m : ℝ) / (C.x i₀ : ℝ) ≤ 15 / (C.x i₀ : ℝ) :=
      div_le_div_of_nonneg_right hm_le15 (Nat.cast_nonneg _)
    have h2 : (15 : ℝ) / (C.x i₀ : ℝ) ≤ 30 / ((C.x i₀ + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hxmin_pos) (by positivity)]
      have h1x : (1 : ℝ) ≤ (C.x i₀ : ℝ) := Nat.one_le_cast.mpr hxmin_pos
      push_cast; linarith
    linarith
  have h30_le : (30 : ℝ) * (2 : ℝ) ^ e ≤ ((C.x i₀ + 1 : ℕ) : ℝ) := by
    have hpow : (2 : ℝ) ^ (e + 5) = 32 * (2 : ℝ) ^ e := by rw [pow_add]; ring
    linarith [h2_le_xmin1, show (0 : ℝ) ≤ (2 : ℝ) ^ e by positivity]
  have hmul := mul_le_mul_of_nonneg_left (le_of_lt hgap2) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e)
  have hrew : (2 : ℝ) ^ e * (30 / ((C.x i₀ + 1 : ℕ) : ℝ)) =
      (30 * (2 : ℝ) ^ e) / ((C.x i₀ + 1 : ℕ) : ℝ) := by ring
  rw [hrew] at hmul
  exact le_trans hmul ((div_le_one (by positivity)).mpr h30_le)

private theorem baker_kills_1709 :
    ∀ t : ℕ, 82 ≤ t → 100000 * 1709 * (60000 * t ^ 4 + 4) ≤ 69314 * 2 ^ (t - 1) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpow4 : 60000 * (n + 1) ^ 4 + 4 ≤ 2 * (60000 * n ^ 4 + 4) := by
      have hn3 : 82 * n ^ 2 ≤ n ^ 3 := by nlinarith
      nlinarith
    have h2 : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hsub, pow_succ']
    calc
      100000 * 1709 * (60000 * (n + 1) ^ 4 + 4)
          ≤ 100000 * 1709 * (2 * (60000 * n ^ 4 + 4)) := Nat.mul_le_mul_left _ hpow4
      _ = 2 * (100000 * 1709 * (60000 * n ^ 4 + 4)) := by ring
      _ ≤ 2 * (69314 * 2 ^ (n - 1)) := Nat.mul_le_mul_left _ ih
      _ = 69314 * 2 ^ (n + 1 - 1) := by rw [h2]; ring

/-- **Unified Unconditional Simons–de Weger Elimination for ALL `1 ≤ m ≤ 15`**:
no nontrivial Collatz `m`-cycle (`1 < C.x 0`) exists for ANY `m ≤ 15`
(`m = 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15`), 100% unconditionally! -/
theorem no_nontrivial_mCycle_le_15_unconditional {m : ℕ} (hm15 : m ≤ 15)
    (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  rcases C.exists_min with ⟨i₀, hmin⟩
  have hK2966 : 2966 ≤ C.K := mCycle_K_ge_2966 C hnt
  have hmin917 : 917505 ≤ C.x i₀ := mCycle_min_ge_917505 C hnt i₀
  have hpow : 3 ^ C.K < 2 ^ C.S := mCycle_pow_lt C
  have hpos : 0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt hpow
  have hgap := mCycle_log_gap_lt_m_div_min C hmin
  have hrat917 : (917505 : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤ 15 := by
    have hm15_R : (m : ℝ) ≤ 15 := by exact_mod_cast hm15
    have hmin_R : (917505 : ℝ) ≤ (C.x i₀ : ℝ) := by exact_mod_cast hmin917
    have hdiv_le : (m : ℝ) / (C.x i₀ : ℝ) ≤ 15 / 917505 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (C.x_pos i₀)) (by norm_num : (0 : ℝ) < 917505)]
      nlinarith
    have hle : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤ 15 / 917505 :=
      le_trans (le_of_lt hgap) hdiv_le
    have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 917505)
    have h15 : (917505 : ℝ) * (15 / 917505 : ℝ) = 15 := by norm_num
    linarith
  -- Step 1 (`2,966 → 14,936`): semiconvergent `A(9, 21) = (22619, 14271)` paired with `(1054, 665)`.
  have hK14936 : 14936 ≤ C.K :=
    real_farey_push_of_rat_cert
      (p₀ := 1054) (q₀ := 665) (p₁ := 22619) (q₁ := 14271)
      (c := 10550280900000000000000000000000000000000000000) (M_num := 15) (M_den := 917505) (k₀ := 2966)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)
      hK2966 hpos hrat917
  -- Step 2 (`14,936 → 47,468`): convergent `B(9) = (24727, 15601)` paired with `(50508, 31867)`.
  have hK47468 : 47468 ≤ C.K :=
    real_farey_push_of_rat_cert
      (p₀ := 50508) (q₀ := 31867) (p₁ := 24727) (q₁ := 15601)
      (c := 1819458800000000000000000000000000000000000000) (M_num := 15) (M_den := 917505) (k₀ := 14936)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)
      hK14936 hpos hrat917
  -- Step 3 (`47,468 → 190,537`): `B(11) = (125743, 79335)` + `(176251, 111202)` via sharp height (`e = 22`).
  have hK190537 : 190537 ≤ C.K :=
    real_farey_push_of_nat_certs
      (p₀ := 176251) (q₀ := 111202) (p₁ := 125743) (q₁ := 79335)
      (c := 366472000000000000000000000000000000000000000) (e := 22) (k₀ := 47468)
      (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)
      hK47468 hpos (mCycle_two_pow_mul_gap_le_one hm15 C hmin (by omega))
  -- Step 4 (`190,537 → 10,781,274`): `B(13) = (301994, 190537)` + `(16785921, 10590737)` (`e = 25`).
  have hK10M : 10781274 ≤ C.K :=
    real_farey_push_of_nat_certs
      (p₀ := 16785921) (q₀ := 10590737) (p₁ := 301994) (q₁ := 190537)
      (c := 6450700000000000000000000000000000000000000) (e := 25) (k₀ := 190537)
      (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)
      hK190537 hpos (mCycle_two_pow_mul_gap_le_one hm15 C hmin (by omega))
  -- Step 5 (`10,781,274 → 3.47 × 10 ^ 24`): direct `Log23CF.cf_step_to_3e24` (`e = 149`).
  have hK3e24 : 3473229337418774934657366 ≤ C.K :=
    cf_step_to_3e24 (by omega) hpos (mCycle_two_pow_mul_gap_le_one hm15 C hmin (by omega))
  -- Final contradiction against `linear_form_log2_log3_baker_unconditional`!
  have hbaker := linear_form_log2_log3_baker_unconditional C.K_pos hpow
  have hgap30 : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 < 30 / ((C.x i₀ + 1 : ℕ) : ℝ) := by
    have hm15_R : (m : ℝ) ≤ 15 := by exact_mod_cast hm15
    have h1 : (m : ℝ) / (C.x i₀ : ℝ) ≤ 15 / (C.x i₀ : ℝ) :=
      div_le_div_of_nonneg_right hm15_R (Nat.cast_nonneg _)
    have h2 : (15 : ℝ) / (C.x i₀ : ℝ) ≤ 30 / ((C.x i₀ + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (C.x_pos i₀)) (by positivity)]
      have h1x : (1 : ℝ) ≤ (C.x i₀ : ℝ) := Nat.one_le_cast.mpr (C.x_pos i₀)
      push_cast; linarith
    linarith
  set t : ℕ := Nat.log2 C.K + 1
  have hexp_lt : Real.exp (-(60000 : ℝ) * (t : ℝ) ^ 4) * ((C.x i₀ + 1 : ℕ) : ℝ) < 30 := by
    have h := lt_of_le_of_lt hbaker hgap30
    rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < ((C.x i₀ + 1 : ℕ) : ℝ))] at h
  have hlog_lt := Real.log_lt_log (by positivity) hexp_lt
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp] at hlog_lt
  have hlog30_lt4 : Real.log (30 : ℝ) < 4 := by
    have hlt : (30 : ℝ) < Real.exp 4 := by
      have h2 : (27182 / 10000 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (le_of_lt exp_one_gt_27182_d) 4
      have he4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he4] at h2; norm_num at h2; linarith
    have := Real.log_lt_log (by norm_num) hlt
    rwa [Real.log_exp] at this
  have hlog_xmin_lt : Real.log ((C.x i₀ + 1 : ℕ) : ℝ) < 60000 * (t : ℝ) ^ 4 + 4 := by linarith
  have hht := mCycle_log_xmin_ge_div_1709 hm15 C i₀
  have hK_lt_R : (C.K : ℝ) * (69314 / 100000 : ℝ) < 1709 * (60000 * (t : ℝ) ^ 4 + 4) := by
    have h1 : (C.K : ℝ) * (69314 / 100000 : ℝ) < (C.K : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left log2_gt_69314_d (Nat.cast_pos.mpr C.K_pos)
    linarith
  have ht82 : 82 ≤ t := by
    have h2_81 : 2 ^ 81 < C.K := lt_of_lt_of_le (by decide : 2 ^ 81 < 3473229337418774934657366) hK3e24
    have hlt2 : 2 ^ 81 < 2 ^ t := lt_trans h2_81 Nat.lt_log2_self
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
    omega
  have h2_le_K : 2 ^ (t - 1) ≤ C.K := by simpa [t] using Nat.log2_self_le (by have := C.K_pos; omega)
  have hdom_R : ((100000 * 1709 * (60000 * t ^ 4 + 4) : ℕ) : ℝ) ≤ ((69314 * 2 ^ (t - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (baker_kills_1709 t ht82)
  push_cast at hdom_R
  have h2K_R : ((2 : ℝ) ^ (t - 1)) ≤ (C.K : ℝ) := by exact_mod_cast h2_le_K
  nlinarith

/-- **Unconditional No-7-Cycles Theorem**: no nontrivial Collatz 7-cycle exists. -/
theorem no_nontrivial_sevenCycle_unconditional (C : MCycle 7) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_mCycle_le_15_unconditional (by omega) C hnt

/-- **Unconditional No-8-Cycles Theorem**: no nontrivial Collatz 8-cycle exists. -/
theorem no_nontrivial_eightCycle_unconditional (C : MCycle 8) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_mCycle_le_15_unconditional (by omega) C hnt

/-- **Unconditional No-9-Cycles Theorem**: no nontrivial Collatz 9-cycle exists. -/
theorem no_nontrivial_nineCycle_unconditional (C : MCycle 9) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_mCycle_le_15_unconditional (by omega) C hnt

/-- **Unconditional No-10-Cycles Theorem**: no nontrivial Collatz 10-cycle exists. -/
theorem no_nontrivial_tenCycle_unconditional (C : MCycle 10) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_mCycle_le_15_unconditional (by omega) C hnt

/-- **Unconditional No-11-Cycles Theorem**: no nontrivial Collatz 11-cycle exists. -/
theorem no_nontrivial_elevenCycle_unconditional (C : MCycle 11) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_mCycle_le_15_unconditional (by omega) C hnt

/-- **Unconditional No-12-Cycles Theorem**: no nontrivial Collatz 12-cycle exists. -/
theorem no_nontrivial_twelveCycle_unconditional (C : MCycle 12) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_mCycle_le_15_unconditional (by omega) C hnt

/-- **Unconditional No-13-Cycles Theorem**: no nontrivial Collatz 13-cycle exists. -/
theorem no_nontrivial_thirteenCycle_unconditional (C : MCycle 13) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_mCycle_le_15_unconditional (by omega) C hnt

/-- **Unconditional No-14-Cycles Theorem**: no nontrivial Collatz 14-cycle exists. -/
theorem no_nontrivial_fourteenCycle_unconditional (C : MCycle 14) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_mCycle_le_15_unconditional (by omega) C hnt

/-- **Unconditional No-15-Cycles Theorem**: no nontrivial Collatz 15-cycle exists. -/
theorem no_nontrivial_fifteenCycle_unconditional (C : MCycle 15) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_mCycle_le_15_unconditional (by omega) C hnt

/-- **Unconditional 16-Cycle Lower Bound (`47,468 ≤ C.K`)**:
every nontrivial Collatz 16-cycle has at least `47,468` odd steps. -/
theorem sixteenCycle_K_ge_47468 (C : MCycle 16) (hnt : 1 < C.x ⟨0, C.hm⟩) : 47468 ≤ C.K := by
  rcases C.exists_min with ⟨i₀, hmin⟩
  have hK2966 : 2966 ≤ C.K := mCycle_K_ge_2966 C hnt
  have hmin917 : 917505 ≤ C.x i₀ := mCycle_min_ge_917505 C hnt i₀
  have hpos : 0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt (mCycle_pow_lt C)
  have hgap := mCycle_log_gap_lt_m_div_min C hmin
  have hrat917 : (917505 : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤ 16 := by
    have hmin_R : (917505 : ℝ) ≤ (C.x i₀ : ℝ) := by exact_mod_cast hmin917
    have hdiv_le : (16 : ℝ) / (C.x i₀ : ℝ) ≤ 16 / 917505 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmin_R
    rw [Nat.cast_ofNat] at hgap
    have hle : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤ 16 / 917505 :=
      le_trans (le_of_lt hgap) hdiv_le
    have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 917505)
    have h16 : (917505 : ℝ) * (16 / 917505 : ℝ) = 16 := by norm_num
    linarith
  have hK14936 : 14936 ≤ C.K :=
    real_farey_push_of_rat_cert
      (p₀ := 1054) (q₀ := 665) (p₁ := 22619) (q₁ := 14271)
      (c := 10550280900000000000000000000000000000000000000) (M_num := 16) (M_den := 917505) (k₀ := 2966)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hK2966 hpos hrat917
  have hK15601 : 15601 ≤ C.K :=
    real_farey_push_of_rat_cert
      (p₀ := 1054) (q₀ := 665) (p₁ := 23673) (q₁ := 14936)
      (c := 6184800000000000000000000000000000000000000000) (M_num := 16) (M_den := 917505) (k₀ := 14936)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hK14936 hpos hrat917
  exact real_farey_push_of_rat_cert
    (p₀ := 50508) (q₀ := 31867) (p₁ := 24727) (q₁ := 15601)
    (c := 1819458800000000000000000000000000000000000000) (M_num := 16) (M_den := 917505) (k₀ := 15601)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    hK15601 hpos hrat917

end SharpDeepMCycles

/-!
## 4. Sharp Arc-Partition Order-Statistic Bound & Unconditional Elimination of ALL `m`-Cycles (`1 ≤ m ≤ 18`)
-/

section ArcPartitionAndMLe18

/-- **Exact Per-Element Logarithmic Gap Bound**:
for every `C : MCycle m`, `C.S * Real.log 2 - C.K * Real.log 3 < ∑ i : Fin m, 1 / (C.x i : ℝ)`. -/
theorem mCycle_log_gap_lt_sum_inv {m : ℕ} (C : MCycle m) :
    (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 < ∑ i : Fin m, (1 : ℝ) / (C.x i : ℝ) := by
  -- Sum the strict per-block logarithmic inequality across all `i : Fin m`.
  have hstep_log : ∀ i : Fin m,
      ((C.k i + C.ℓ i : ℕ) : ℝ) * Real.log 2 + Real.log (C.x (C.nextIdx i) : ℝ) <
        (C.k i : ℝ) * Real.log 3 + Real.log ((C.x i + 1 : ℕ) : ℝ) := by
    intro i
    have h1 := C.hx_eq i
    have h2 := C.hstep i
    change 2 ^ C.ℓ i * C.x (C.nextIdx i) = C.h i * 3 ^ C.k i - 1 at h2
    have hpos3 : 1 ≤ C.h i * 3 ^ C.k i := Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by omega))
    have hnat : 2 ^ (C.k i + C.ℓ i) * C.x (C.nextIdx i) < 3 ^ C.k i * (C.x i + 1) := by
      calc
        2 ^ (C.k i + C.ℓ i) * C.x (C.nextIdx i)
            = 2 ^ C.k i * (2 ^ C.ℓ i * C.x (C.nextIdx i)) := by rw [pow_add, mul_assoc]
        _ = 2 ^ C.k i * (C.h i * 3 ^ C.k i - 1) := by rw [h2]
        _ < 2 ^ C.k i * (C.h i * 3 ^ C.k i) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
        _ = 3 ^ C.k i * (C.h i * 2 ^ C.k i) := by ring
        _ = 3 ^ C.k i * (C.x i + 1) := by rw [← h1]
    have hR : (2 : ℝ) ^ (C.k i + C.ℓ i) * (C.x (C.nextIdx i) : ℝ) <
        (3 : ℝ) ^ C.k i * ((C.x i + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hxi_pos : (0 : ℝ) < (C.x (C.nextIdx i) : ℝ) := Nat.cast_pos.mpr (C.x_pos _)
    have hlog := Real.log_lt_log (by positivity) hR
    rw [Real.log_mul (by positivity) (ne_of_gt hxi_pos),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
    exact hlog
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, C.hm⟩, Finset.mem_univ _⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hstep_log i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_lt
  have hnext_bij : Function.Bijective C.nextIdx := by
    refine (Finite.injective_iff_bijective).mp ?_
    intro a b hab
    have hval : (a.val + 1) % m = (b.val + 1) % m := congrArg Fin.val hab
    have ha := a.isLt; have hb := b.isLt
    by_cases ha1 : a.val + 1 = m <;> by_cases hb1 : b.val + 1 = m
    · exact Fin.ext (by omega)
    · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
  have hsum_x : ∑ i : Fin m, Real.log (C.x (C.nextIdx i) : ℝ) = ∑ i : Fin m, Real.log (C.x i : ℝ) :=
    Fintype.sum_bijective C.nextIdx hnext_bij _ _ (fun _ => rfl)
  have hsum_S : (∑ i : Fin m, ((C.k i + C.ℓ i : ℕ) : ℝ)) = (C.S : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
    unfold MCycle.S MCycle.K; rw [Finset.sum_add_distrib]
  have hsum_K : (∑ i : Fin m, (C.k i : ℝ)) = (C.K : ℝ) := by
    rw [← Nat.cast_sum]; rfl
  rw [hsum_x, hsum_S, hsum_K] at hsum_lt
  have hdiff_lt : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 <
      ∑ i : Fin m, (Real.log ((C.x i + 1 : ℕ) : ℝ) - Real.log (C.x i : ℝ)) := by
    rw [Finset.sum_sub_distrib]; linarith
  have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Real.log ((C.x i + 1 : ℕ) : ℝ) - Real.log (C.x i : ℝ) ≤ (1 : ℝ) / (C.x i : ℝ) := by
    intro i _
    have hxi_pos : (0 : ℝ) < (C.x i : ℝ) := Nat.cast_pos.mpr (C.x_pos i)
    rw [← Real.log_div (by positivity) (ne_of_gt hxi_pos)]
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((C.x i + 1 : ℕ) : ℝ) / (C.x i : ℝ))
    have heq : ((C.x i + 1 : ℕ) : ℝ) / (C.x i : ℝ) - 1 = 1 / (C.x i : ℝ) := by
      push_cast; field_simp [ne_of_gt hxi_pos]; ring
    linarith
  exact lt_of_lt_of_le hdiff_lt (Finset.sum_le_sum hterm_le)

/-- Superadditivity of `d ↦ β ^ d - 1` for `β ≥ 1`, `a, b ≥ 1`:
`(β ^ a - 1) + (β ^ b - 1) ≤ (β - 1) + (β ^ (a + b - 1) - 1)`. -/
private theorem beta_pow_superadd {β : ℝ} (hβ : 1 ≤ β) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (β ^ a - 1) + (β ^ b - 1) ≤ (β - 1) + (β ^ (a + b - 1) - 1) := by
  have ha1 : a = (a - 1) + 1 := by omega
  have hb1 : b = (b - 1) + 1 := by omega
  have hab : a + b - 1 = (a - 1) + (b - 1) + 1 := by omega
  have h1 : 1 ≤ β ^ (a - 1) := one_le_pow₀ hβ
  have h2 : 1 ≤ β ^ (b - 1) := one_le_pow₀ hβ
  have hprod : 0 ≤ β * (β ^ (a - 1) - 1) * (β ^ (b - 1) - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hexp_a : β ^ a = β * β ^ (a - 1) := by nth_rw 1 [ha1]; rw [pow_succ']
  have hexp_b : β ^ b = β * β ^ (b - 1) := by nth_rw 1 [hb1]; rw [pow_succ']
  have hexp_ab : β ^ (a + b - 1) = β * β ^ (a - 1) * β ^ (b - 1) := by
    rw [hab, pow_succ', pow_add]; ring
  rw [hexp_a, hexp_b, hexp_ab]
  linarith

/-- Iterated superadditivity: for any `r ≥ 1` and `d : Fin r → ℕ` with `∀ j, 1 ≤ d j` and
`∑ j, d j = m`, `∑ j, (β ^ (d j) - 1) ≤ (r - 1) * (β - 1) + (β ^ (m - r + 1) - 1)`. -/
private theorem sum_beta_pow_sub_one_le {β : ℝ} (hβ : 1 ≤ β) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ (d : Fin r → ℕ), (∀ j, 1 ≤ d j) →
      ∑ j : Fin r, (β ^ d j - 1) ≤
        ((r - 1 : ℕ) : ℝ) * (β - 1) + (β ^ ((∑ j : Fin r, d j) - r + 1) - 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro d hd
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add]
    have hsum : (∑ j : Fin 1, d j) = d 0 := Fin.sum_univ_one d
    have hsum' : (∑ j : Fin 1, (β ^ d j - 1)) = β ^ d 0 - 1 := Fin.sum_univ_one _
    rw [hsum, hsum', Nat.sub_add_cancel (hd 0)]
  | succ k hk ih =>
    intro d hd
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    set d' : Fin k → ℕ := fun j => d j.castSucc
    have hd' : ∀ j, 1 ≤ d' j := fun j => hd j.castSucc
    have hih := ih d' hd'
    set S' : ℕ := ∑ j : Fin k, d' j
    have hk_le_S' : k ≤ S' := by
      calc k = ∑ _j : Fin k, 1 := by simp
      _ ≤ ∑ j : Fin k, d' j := Finset.sum_le_sum (fun j _ => hd' j)
    have hsup := beta_pow_superadd hβ (a := S' - k + 1) (b := d (Fin.last k))
      (by omega) (hd (Fin.last k))
    have hsub_eq : (S' - k + 1) + d (Fin.last k) - 1 = S' + d (Fin.last k) - (k + 1) + 1 := by
      have := hd (Fin.last k); omega
    rw [hsub_eq] at hsup
    have hk_cast : (((k + 1 - 1 : ℕ) : ℝ)) = ((k - 1 : ℕ) : ℝ) + 1 := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this]; push_cast; rfl
    rw [hk_cast]
    dsimp only [S', d'] at hih hsup ⊢
    linarith

/-- Single-arc real-log height bound for an arc `[start, start + len)` inside `D : MCycle m`
(`start + len ≤ m`):
`(∑ t ∈ Ico start (start + len), D.k ⟨t, _⟩) * (log 3 - log 2) ≤ (β ^ len - 1) * log (D.x start + 1)`. -/
private theorem mCycle_arc_height_aux {m : ℕ} (D : MCycle m)
    {start len : ℕ} (hlen : start + len ≤ m) (hstart : start < m) :
    ((∑ r ∈ Finset.range len, if h : start + r < m then D.k ⟨start + r, h⟩ else 0 : ℕ) : ℝ) *
        (Real.log 3 - Real.log 2) ≤
      ((Real.log 3 / Real.log 2) ^ len - 1) * Real.log ((D.x ⟨start, hstart⟩ + 1 : ℕ) : ℝ) := by
  let P : ℕ → ℕ := fun u =>
    ∑ r ∈ Finset.range u, if h : start + r < m then D.k ⟨start + r, h⟩ else 0
  have hP_succ : ∀ u (hu : u < len), P (u + 1) = P u + D.k ⟨start + u, by omega⟩ := by
    intro u hu; dsimp only [P]; rw [Finset.sum_range_succ, dite_eq_left (by omega)]
  have hchain : ∀ u (hu : u < len),
      2 ^ P u * (D.x ⟨start + u, by omega⟩ + 1) ≤ 3 ^ P u * (D.x ⟨start, hstart⟩ + 1) := by
    intro u hu
    induction u with
    | zero => simp [P]
    | succ r ih =>
      have hr : r < len := by omega
      have hprev := ih hr
      have hstep := le_of_lt (mCycle_chain_step D ⟨start + r, by omega⟩)
      have hnext : D.nextIdx ⟨start + r, by omega⟩ = ⟨start + (r + 1), by omega⟩ :=
        Fin.ext (by
          change (start + r + 1) % m = start + (r + 1)
          rw [Nat.mod_eq_of_lt (by omega)]; ring)
      rw [hnext] at hstep
      rw [hP_succ r hr, pow_add, pow_add]
      have hmul :
          (2 ^ P r * 2 ^ D.k ⟨start + r, by omega⟩ * (D.x ⟨start + (r + 1), by omega⟩ + 1)) *
              (D.x ⟨start + r, by omega⟩ + 1) ≤
            (3 ^ P r * 3 ^ D.k ⟨start + r, by omega⟩ * (D.x ⟨start, hstart⟩ + 1)) *
              (D.x ⟨start + r, by omega⟩ + 1) := by
        calc
          (2 ^ P r * 2 ^ D.k ⟨start + r, by omega⟩ * (D.x ⟨start + (r + 1), by omega⟩ + 1)) *
              (D.x ⟨start + r, by omega⟩ + 1)
              = (2 ^ P r * (D.x ⟨start + r, by omega⟩ + 1)) *
                  (2 ^ D.k ⟨start + r, by omega⟩ * (D.x ⟨start + (r + 1), by omega⟩ + 1)) := by ring
          _ ≤ (3 ^ P r * (D.x ⟨start, hstart⟩ + 1)) *
                (3 ^ D.k ⟨start + r, by omega⟩ * (D.x ⟨start + r, by omega⟩ + 1)) :=
              Nat.mul_le_mul hprev hstep
          _ = (3 ^ P r * 3 ^ D.k ⟨start + r, by omega⟩ * (D.x ⟨start, hstart⟩ + 1)) *
                (D.x ⟨start + r, by omega⟩ + 1) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hstep_log : ∀ u (hu : u < len),
      (P (u + 1) : ℝ) * Real.log 2 ≤
        (P u : ℝ) * Real.log 3 + Real.log ((D.x ⟨start, hstart⟩ + 1 : ℕ) : ℝ) := by
    intro u hu
    have h2kj : 2 ^ D.k ⟨start + u, by omega⟩ ≤ D.x ⟨start + u, by omega⟩ + 1 := by
      rw [D.hx_eq ⟨start + u, by omega⟩]; exact Nat.le_mul_of_pos_left _ (D.hh_pos _)
    have hnat : 2 ^ P (u + 1) ≤ 3 ^ P u * (D.x ⟨start, hstart⟩ + 1) := by
      rw [hP_succ u hu, pow_add]
      exact le_trans (Nat.mul_le_mul_left _ h2kj) (hchain u hu)
    have hR : (2 : ℝ) ^ P (u + 1) ≤ (3 : ℝ) ^ P u * ((D.x ⟨start, hstart⟩ + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hlog := Real.log_le_log (by positivity) hR
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    exact hlog
  set β : ℝ := Real.log 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_pos : 0 < β := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hdiff_pos : 0 < Real.log 3 - Real.log 2 := by linarith [log2_lt_69315_d, log3_gt_109861_d]
  have hrec : ∀ u (hu : u ≤ len),
      (P u : ℝ) * (Real.log 3 - Real.log 2) ≤ (β ^ u - 1) * Real.log ((D.x ⟨start, hstart⟩ + 1 : ℕ) : ℝ) := by
    intro u hu
    induction u with
    | zero => simp [P]
    | succ r ih =>
      have hr : r < len := by omega
      have hprev := ih (le_of_lt hr)
      have hstep := hstep_log r hr
      have hstep_div : (P (r + 1) : ℝ) ≤
          β * (P r : ℝ) + Real.log ((D.x ⟨start, hstart⟩ + 1 : ℕ) : ℝ) / Real.log 2 := by
        have h := div_le_div_of_nonneg_right hstep (le_of_lt hlog2_pos)
        rw [mul_div_cancel_right₀ _ (ne_of_gt hlog2_pos), add_div, mul_div_assoc] at h
        have hcomm : (P r : ℝ) * (Real.log 3 / Real.log 2) = β * (P r : ℝ) := by dsimp only [β]; ring
        linarith
      have h1 := mul_le_mul_of_nonneg_right hstep_div (le_of_lt hdiff_pos)
      have h2 := mul_le_mul_of_nonneg_left hprev (le_of_lt hβ_pos)
      have hβ_sub : (Real.log 3 - Real.log 2) / Real.log 2 = β - 1 := by
        dsimp only [β]; field_simp [ne_of_gt hlog2_pos]
      have halg : β * (β ^ r - 1) + (β - 1) = β ^ (r + 1) - 1 := by rw [pow_succ']; ring
      calc
        (P (r + 1) : ℝ) * (Real.log 3 - Real.log 2)
            ≤ (β * (P r : ℝ) + Real.log ((D.x ⟨start, hstart⟩ + 1 : ℕ) : ℝ) / Real.log 2) *
                (Real.log 3 - Real.log 2) := h1
        _ = β * ((P r : ℝ) * (Real.log 3 - Real.log 2)) +
              ((Real.log 3 - Real.log 2) / Real.log 2) * Real.log ((D.x ⟨start, hstart⟩ + 1 : ℕ) : ℝ) := by ring
        _ ≤ β * ((β ^ r - 1) * Real.log ((D.x ⟨start, hstart⟩ + 1 : ℕ) : ℝ)) +
              (β - 1) * Real.log ((D.x ⟨start, hstart⟩ + 1 : ℕ) : ℝ) := by rw [hβ_sub]; linarith
        _ = (β ^ (r + 1) - 1) * Real.log ((D.x ⟨start, hstart⟩ + 1 : ℕ) : ℝ) := by rw [← halg]; ring
  exact hrec len le_rfl

/-- **Sharp Arc-Partition Subset Height Bound (All `m ≥ 1`, Any Nonempty Subset `S ⊆ Fin m`)**:
if `S : Finset (Fin m)` is nonempty and every `i ∈ S` satisfies `C.x i + 1 ≤ X_cap` (`1 ≤ X_cap`),
then partitioning the cycle into `S.card` arcs between elements of `S` yields:
`C.K * (Real.log 3 - Real.log 2) ≤ ((S.card - 1) * (β - 1) + (β ^ (m - S.card + 1) - 1)) * Real.log X_cap`. -/
theorem mCycle_arc_partition_height {m X_cap : ℕ} (C : MCycle m)
    (S : Finset (Fin m)) (hSne : S.Nonempty) (hX : 1 ≤ X_cap)
    (hS_le : ∀ i ∈ S, C.x i + 1 ≤ X_cap) :
    let β := Real.log 3 / Real.log 2
    (C.K : ℝ) * (Real.log 3 - Real.log 2) ≤
      (((S.card - 1 : ℕ) : ℝ) * (β - 1) + (β ^ (m - S.card + 1) - 1)) * Real.log (X_cap : ℝ) := by
  intro β
  rcases hSne with ⟨i₀, hi₀⟩
  -- Rotate `C` by `i₀` so `0` belongs to the rotated subset `S'`.
  set D := C.rotate i₀
  have hDK : D.K = C.K := C.rotate_K i₀
  rw [← hDK]
  let rotEquiv : Fin m ≃ Fin m :=
    { toFun := fun i => ⟨(i.val + (m - i₀.val)) % m, Nat.mod_lt _ C.hm⟩
      invFun := fun j => ⟨(j.val + i₀.val) % m, Nat.mod_lt _ C.hm⟩
      left_inv := fun i => Fin.ext (by
        simp only
        rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (le_of_lt i₀.isLt),
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      right_inv := fun j => Fin.ext (by
        simp only
        rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_cancel' (le_of_lt i₀.isLt),
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]) }
  let S' : Finset (Fin m) := S.map rotEquiv.toEmbedding
  have hS'_card : S'.card = S.card := Finset.card_map _
  have h0_mem : (⟨0, C.hm⟩ : Fin m) ∈ S' := by
    refine Finset.mem_map.mpr ⟨i₀, hi₀, Fin.ext ?_⟩
    simp only [rotEquiv, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
    rw [Nat.add_sub_cancel' (le_of_lt i₀.isLt), Nat.mod_self]
  have hS'_le : ∀ j ∈ S', D.x j + 1 ≤ X_cap := by
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    have hDx : D.x (rotEquiv i) = C.x i := by
      change C.x (rotEquiv.symm (rotEquiv i)) = C.x i
      rw [rotEquiv.symm_apply_apply]
    change D.x (rotEquiv i) + 1 ≤ X_cap
    rw [hDx]; exact hS_le i hi
  -- Sort the `r = S.card` indices of `S'` in `ℕ` as `0 = a 0 < a 1 < ... < a (r - 1) < m`.
  set r : ℕ := S.card
  have hr_pos : 1 ≤ r := Finset.Nonempty.card_pos ⟨i₀, hi₀⟩
  let A : Finset ℕ := S'.image Fin.val
  have hA_card : A.card = r := by
    rw [Finset.card_image_of_injective _ Fin.val_injective, hS'_card]
  let a : Fin r → ℕ := fun j => A.orderEmbOfFin hA_card j
  have ha_mono : StrictMono a := (A.orderEmbOfFin hA_card).strictMono
  have ha_mem : ∀ j : Fin r, a j ∈ A := fun j => A.orderEmbOfFin_mem hA_card j
  have ha_lt_m : ∀ j : Fin r, a j < m := by
    intro j; rcases Finset.mem_image.mp (ha_mem j) with ⟨x, _, hxe⟩; rw [← hxe]; exact x.isLt
  have ha_in_S' : ∀ j : Fin r, (⟨a j, ha_lt_m j⟩ : Fin m) ∈ S' := by
    intro j; rcases Finset.mem_image.mp (ha_mem j) with ⟨x, hxS', hxe⟩
    have : x = ⟨a j, ha_lt_m j⟩ := Fin.ext hxe
    rwa [← this]
  have ha0 : a ⟨0, by omega⟩ = 0 := by
    have h0A : (0 : ℕ) ∈ A := Finset.mem_image.mpr ⟨⟨0, C.hm⟩, h0_mem, rfl⟩
    rcases (A.range_orderEmbOfFin hA_card ▸ h0A : 0 ∈ Set.range (A.orderEmbOfFin hA_card)) with ⟨j, hj⟩
    by_cases hj0 : j = ⟨0, by omega⟩
    · rw [← hj0]; exact hj
    · have hlt : (⟨0, by omega⟩ : Fin r) < j := by
        show 0 < j.val; have : j.val ≠ 0 := fun h => hj0 (Fin.ext h); omega
      have := ha_mono hlt
      change a ⟨0, by omega⟩ < a j at this
      have hj' : a j = 0 := hj
      omega
  -- Extended endpoints `b 0 = 0 < b 1 < ... < b (r - 1) < b r = m` and arc lengths `d j = b (j + 1) - b j`.
  let b : ℕ → ℕ := fun j => if hj : j < r then a ⟨j, hj⟩ else m
  have hb_mono : ∀ j, j < r → b j < b (j + 1) := by
    intro j hj
    dsimp only [b]
    rw [dite_eq_left hj]
    by_cases hj1 : j + 1 < r
    · rw [dite_eq_left hj1]; exact ha_mono (by show j < j + 1; omega)
    · rw [dite_eq_right hj1]; exact ha_lt_m ⟨j, hj⟩
  have hb_le_m : ∀ j, j ≤ r → b j ≤ m := by
    intro j hj; dsimp only [b]
    by_cases hjr : j < r
    · rw [dite_eq_left hjr]; exact le_of_lt (ha_lt_m ⟨j, hjr⟩)
    · rw [dite_eq_right hjr]
  let d : Fin r → ℕ := fun j => b (j.val + 1) - b j.val
  have hd_pos : ∀ j : Fin r, 1 ≤ d j := fun j => by
    dsimp only [d]; have := hb_mono j.val j.isLt; omega
  have hr0 : 0 < r := by omega
  have hd_sum : ∑ j : Fin r, d j = m := by
    have htele : ∀ u (hu : u ≤ r), (∑ j ∈ Finset.range u, (b (j + 1) - b j)) = b u := by
      intro u hu
      induction u with
      | zero => simp [b, hr0, ha0]
      | succ u ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hlt := hb_mono u (by omega)
        omega
    have h1 : (∑ j : Fin r, d j) = ∑ j ∈ Finset.range r, (b (j + 1) - b j) :=
      Fin.sum_univ_eq_sum_range (fun j => b (j + 1) - b j) r
    rw [h1, htele r le_rfl]
    simp [b]
  -- Partition `D.K` across the `r` arcs `[b j, b (j + 1))`.
  let kExt : ℕ → ℕ := fun t => if h : t < m then D.k ⟨t, h⟩ else 0
  let K_arc : Fin r → ℕ := fun j => ∑ u ∈ Finset.range (d j), kExt (b j.val + u)
  have hK_sum : ∑ j : Fin r, K_arc j = D.K := by
    have htele_K : ∀ u (hu : u ≤ r),
        (∑ j ∈ Finset.range u, ∑ s ∈ Finset.range (b (j + 1) - b j), kExt (b j + s)) =
          ∑ t ∈ Finset.range (b u), kExt t := by
      intro u hu
      induction u with
      | zero => simp [b, hr0, ha0]
      | succ u ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hlt := hb_mono u (by omega)
        have hico : (∑ s ∈ Finset.range (b (u + 1) - b u), kExt (b u + s)) =
            ∑ t ∈ Finset.Ico (b u) (b (u + 1)), kExt t := by
          rw [Finset.sum_Ico_eq_sum_range]
        rw [hico, Finset.sum_range_add_sum_Ico kExt (le_of_lt hlt)]
    have h1 : (∑ j : Fin r, K_arc j) =
        ∑ j ∈ Finset.range r, ∑ s ∈ Finset.range (b (j + 1) - b j), kExt (b j + s) :=
      Fin.sum_univ_eq_sum_range (fun j => ∑ s ∈ Finset.range (b (j + 1) - b j), kExt (b j + s)) r
    rw [h1, htele_K r le_rfl]
    simp only [b, lt_irrefl, dite_false]
    unfold MCycle.K
    rw [← Fin.sum_univ_eq_sum_range kExt m]
    exact Finset.sum_congr rfl fun j _ => by simp [kExt, j.isLt]
  -- Bound each arc `j : Fin r` via `mCycle_arc_height_aux`.
  have hβ_ge1 : 1 ≤ β := by
    dsimp only [β]; rw [one_le_div (Real.log_pos (by norm_num))]
    linarith [log2_lt_69315_d, log3_gt_109861_d]
  have harc_bnd : ∀ j : Fin r,
      (K_arc j : ℝ) * (Real.log 3 - Real.log 2) ≤ (β ^ d j - 1) * Real.log (X_cap : ℝ) := by
    intro j
    have hbj_lt : b j.val < m := by
      dsimp only [b]; rw [dite_eq_left j.isLt]; exact ha_lt_m j
    have hbj_add : b j.val + d j ≤ m := by
      dsimp only [d]; have := hb_mono j.val j.isLt; have := hb_le_m (j.val + 1) (by omega); omega
    have haux := mCycle_arc_height_aux D hbj_add hbj_lt
    have hX_le : Real.log ((D.x ⟨b j.val, hbj_lt⟩ + 1 : ℕ) : ℝ) ≤ Real.log (X_cap : ℝ) := by
      apply Real.log_le_log (by positivity)
      have hmem : (⟨b j.val, hbj_lt⟩ : Fin m) ∈ S' := by
        have heq : (⟨b j.val, hbj_lt⟩ : Fin m) = ⟨a j, ha_lt_m j⟩ :=
          Fin.ext (by dsimp only [b]; rw [dite_eq_left j.isLt])
        rw [heq]; exact ha_in_S' j
      exact_mod_cast hS'_le _ hmem
    have hβpow_nn : 0 ≤ β ^ d j - 1 := by linarith [one_le_pow₀ hβ_ge1 (n := d j)]
    exact le_trans haux (mul_le_mul_of_nonneg_left hX_le hβpow_nn)
  -- Sum over `j : Fin r` and apply `sum_beta_pow_sub_one_le`.
  have hsum_arcs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => harc_bnd j)
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, hK_sum] at hsum_arcs
  have hsup := sum_beta_pow_sub_one_le hβ_ge1 hr_pos d hd_pos
  rw [hd_sum] at hsup
  have hlogX_nn : 0 ≤ Real.log (X_cap : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hX)
  exact le_trans hsum_arcs (mul_le_mul_of_nonneg_right hsup hlogX_nn)

/-- Monotonicity of `s ↦ (s - 1) * (β - 1) + (β ^ (m - s + 1) - 1)` in `s` (`r ≤ s ≤ m`). -/
private theorem arc_coeff_anti {β : ℝ} (hβ : 1 ≤ β) {m r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m) :
    ((s - 1 : ℕ) : ℝ) * (β - 1) + (β ^ (m - s + 1) - 1) ≤
      ((r - 1 : ℕ) : ℝ) * (β - 1) + (β ^ (m - r + 1) - 1) := by
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hkm : k < m := by omega
    have hprev := ih (le_of_lt hkm)
    have hstep : ((k + 1 - 1 : ℕ) : ℝ) * (β - 1) + (β ^ (m - (k + 1) + 1) - 1) ≤
        ((k - 1 : ℕ) : ℝ) * (β - 1) + (β ^ (m - k + 1) - 1) := by
      have hk1 : (((k + 1 - 1 : ℕ) : ℝ)) = ((k - 1 : ℕ) : ℝ) + 1 := by
        have : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [this]; push_cast; rfl
      have hpow_step : β ^ (m - k + 1) = β * β ^ (m - (k + 1) + 1) := by
        have : m - k + 1 = (m - (k + 1) + 1) + 1 := by omega
        rw [this, pow_succ']
      have hge1 : 1 ≤ β ^ (m - (k + 1) + 1) := one_le_pow₀ hβ
      rw [hk1, hpow_step]
      nlinarith
    exact le_trans hstep hprev

/-- Threshold order-statistic exclusion: if `m ≤ 18`, `1 ≤ r ≤ 18`, `sc` upper-bounds the arc
coefficient at `(18, r)`, and `sc * E < C.K`, then fewer than `r` elements of `C` satisfy
`C.x i + 1 < 2 ^ E`. -/
private theorem mCycle_small_card_lt {m r sc E : ℕ} (hm18 : m ≤ 18) (hr1 : 1 ≤ r)
    (hcoeff : ((r - 1 : ℕ) : ℝ) * ((1584962 / 1000000 : ℝ) - 1) +
        ((1584963 / 1000000 : ℝ) ^ (19 - r) - 1) ≤ (sc : ℝ) * ((1584962 / 1000000 : ℝ) - 1))
    (C : MCycle m) (hK_gt : sc * E < C.K) :
    (Finset.univ.filter (fun i : Fin m => C.x i + 1 < 2 ^ E)).card < r := by
  set S := Finset.univ.filter (fun i : Fin m => C.x i + 1 < 2 ^ E)
  by_cases hmr : m < r
  · have hle : S.card ≤ m := by
      calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := Fintype.card_fin m
    omega
  by_contra hge; push Not at hge
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_le : ∀ i ∈ S, C.x i + 1 ≤ 2 ^ E := fun i hi => le_of_lt (Finset.mem_filter.mp hi).2
  have harc := mCycle_arc_partition_height C S hSne (Nat.one_le_two_pow) hS_le
  set β : ℝ := Real.log 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_lo : (1584962 / 1000000 : ℝ) < β := by
    dsimp only [β]; rw [lt_div_iff₀ hlog2_pos]
    have h2 := log3_gt_lo; unfold log3NumLo at h2
    have h3 := log2_lt_hi; unfold log2NumHi at h3
    nlinarith
  have hβ_hi : β < (1584963 / 1000000 : ℝ) := by
    dsimp only [β]; rw [div_lt_iff₀ hlog2_pos]
    have h2 := log3_lt_hi; unfold log3NumHi at h2
    have h3 := log2_gt_lo; unfold log2NumLo at h3
    nlinarith
  have hβ_ge1 : 1 ≤ β := by linarith
  have hS_le_m : S.card ≤ m := by
    calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := Fintype.card_fin m
  have hanti := arc_coeff_anti hβ_ge1 hr1 hge hS_le_m
  have hpow_le : β ^ (m - r + 1) ≤ (1584963 / 1000000 : ℝ) ^ (19 - r) := by
    calc
      β ^ (m - r + 1) ≤ β ^ (19 - r) := pow_le_pow_right₀ hβ_ge1 (by omega)
      _ ≤ (1584963 / 1000000 : ℝ) ^ (19 - r) := pow_le_pow_left₀ (by linarith) (le_of_lt hβ_hi) _
  -- Check `(r - 1) * (β - 1) + (β ^ (m - r + 1) - 1) ≤ sc * (β - 1)`.
  have hsc_ge_r : (r - 1 : ℕ) ≤ sc := by
    have h19 : (1 : ℝ) ≤ (1584963 / 1000000 : ℝ) ^ (19 - r) := one_le_pow₀ (by norm_num)
    have hlt : ((r - 1 : ℕ) : ℝ) * ((1584962 / 1000000 : ℝ) - 1) ≤
        (sc : ℝ) * ((1584962 / 1000000 : ℝ) - 1) := by linarith
    have hrR : ((r - 1 : ℕ) : ℝ) ≤ (sc : ℝ) := by nlinarith
    exact Nat.cast_le.mp hrR
  have hcoeff_β : ((r - 1 : ℕ) : ℝ) * (β - 1) + (β ^ (m - r + 1) - 1) ≤ (sc : ℝ) * (β - 1) := by
    have hdiff_nn : (0 : ℝ) ≤ ((sc : ℝ) - ((r - 1 : ℕ) : ℝ)) := by
      have : ((r - 1 : ℕ) : ℝ) ≤ (sc : ℝ) := Nat.cast_le.mpr hsc_ge_r
      linarith
    have hmon : ((sc : ℝ) - ((r - 1 : ℕ) : ℝ)) * ((1584962 / 1000000 : ℝ) - 1) ≤
        ((sc : ℝ) - ((r - 1 : ℕ) : ℝ)) * (β - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hdiff_nn
    linarith
  have hlog2E : Real.log ((2 ^ E : ℕ) : ℝ) = (E : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2E_nn : 0 ≤ Real.log ((2 ^ E : ℕ) : ℝ) := by rw [hlog2E]; positivity
  have hcomb : (C.K : ℝ) * (Real.log 3 - Real.log 2) ≤ (sc : ℝ) * (β - 1) * ((E : ℝ) * Real.log 2) := by
    rw [← hlog2E]
    exact le_trans harc (mul_le_mul_of_nonneg_right (le_trans hanti hcoeff_β) hlog2E_nn)
  have hβ1_eq : (β - 1) * Real.log 2 = Real.log 3 - Real.log 2 := by
    dsimp only [β]; field_simp [ne_of_gt hlog2_pos]
  have hrhs_eq : (sc : ℝ) * (β - 1) * ((E : ℝ) * Real.log 2) =
      ((sc * E : ℕ) : ℝ) * (Real.log 3 - Real.log 2) := by
    push_cast
    calc
      (sc : ℝ) * (β - 1) * ((E : ℝ) * Real.log 2)
          = (sc : ℝ) * (E : ℝ) * ((β - 1) * Real.log 2) := by ring
      _ = (sc : ℝ) * (E : ℝ) * (Real.log 3 - Real.log 2) := by rw [hβ1_eq]
  rw [hrhs_eq] at hcomb
  have hdiff_pos : 0 < Real.log 3 - Real.log 2 := by linarith [log2_lt_69315_d, log3_gt_109861_d]
  have hK_le_R : (C.K : ℝ) ≤ ((sc * E : ℕ) : ℝ) := by nlinarith
  have hK_le : C.K ≤ sc * E := Nat.cast_le.mp hK_le_R
  omega

/-- Combined rational upper bound `M_den * (C.S * log 2 - C.K * log 3) ≤ M_num` from
`mCycle_small_card_lt` and any universal lower bound `L_lo ≤ C.x i`. -/
private theorem mCycle_rat_gap_of_small_card {m r E L_lo M_num M_den : ℕ}
    (hm18 : m ≤ 18) (hr1 : 1 ≤ r) (hE : 1 ≤ E) (hLlo : 1 ≤ L_lo) (hMd : 1 ≤ M_den)
    (C : MCycle m)
    (hx_lo : ∀ i : Fin m, L_lo ≤ C.x i)
    (hcard : (Finset.univ.filter (fun i : Fin m => C.x i + 1 < 2 ^ E)).card < r)
    (hdom : ((r - 1) * (2 ^ E - 1) + 18 * L_lo) * M_den ≤ M_num * L_lo * (2 ^ E - 1)) :
    (M_den : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤ (M_num : ℝ) := by
  set S := Finset.univ.filter (fun i : Fin m => C.x i + 1 < 2 ^ E)
  set T := Finset.univ.filter (fun i : Fin m => ¬ (C.x i + 1 < 2 ^ E))
  have hgap := mCycle_log_gap_lt_sum_inv C
  have hsplit : ∑ i : Fin m, (1 : ℝ) / (C.x i : ℝ) =
      (∑ i ∈ S, (1 : ℝ) / (C.x i : ℝ)) + (∑ i ∈ T, (1 : ℝ) / (C.x i : ℝ)) := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => C.x i + 1 < 2 ^ E)
      (fun i => (1 : ℝ) / (C.x i : ℝ))).symm
  have h2E_pos : 1 ≤ 2 ^ E - 1 := by
    have : 2 ≤ 2 ^ E := by calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hE
    omega
  have hS_bnd : ∑ i ∈ S, (1 : ℝ) / (C.x i : ℝ) ≤ ((r - 1 : ℕ) : ℝ) / (L_lo : ℝ) := by
    have h1 : ∑ i ∈ S, (1 : ℝ) / (C.x i : ℝ) ≤ ∑ _i ∈ S, (1 : ℝ) / (L_lo : ℝ) := by
      apply Finset.sum_le_sum; intro i _
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hLlo) (Nat.cast_le.mpr (hx_lo i))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at h1
    have hcard_le : (S.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : S.card ≤ r - 1)
    exact le_trans h1 (div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _))
  have hT_bnd : ∑ i ∈ T, (1 : ℝ) / (C.x i : ℝ) ≤ (18 : ℝ) / ((2 ^ E - 1 : ℕ) : ℝ) := by
    have h1 : ∑ i ∈ T, (1 : ℝ) / (C.x i : ℝ) ≤ ∑ _i ∈ T, (1 : ℝ) / ((2 ^ E - 1 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum; intro i hi
      have hge : 2 ^ E ≤ C.x i + 1 := not_lt.mp (Finset.mem_filter.mp hi).2
      have hge' : 2 ^ E - 1 ≤ C.x i := by omega
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr h2E_pos) (Nat.cast_le.mpr hge')
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at h1
    have hT_le : T.card ≤ 18 := by
      calc T.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := Fintype.card_fin m
      _ ≤ 18 := hm18
    have hT_R : (T.card : ℝ) ≤ (18 : ℝ) := by exact_mod_cast hT_le
    exact le_trans h1 (div_le_div_of_nonneg_right hT_R (Nat.cast_nonneg _))
  have hrat_sum : ((r - 1 : ℕ) : ℝ) / (L_lo : ℝ) + (18 : ℝ) / ((2 ^ E - 1 : ℕ) : ℝ) ≤
      (M_num : ℝ) / (M_den : ℝ) := by
    have hL_pos : (0 : ℝ) < (L_lo : ℝ) := Nat.cast_pos.mpr hLlo
    have h2_pos : (0 : ℝ) < ((2 ^ E - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr h2E_pos
    have hM_pos : (0 : ℝ) < (M_den : ℝ) := Nat.cast_pos.mpr hMd
    rw [div_add_div _ _ (ne_of_gt hL_pos) (ne_of_gt h2_pos),
      div_le_div_iff₀ (mul_pos hL_pos h2_pos) hM_pos]
    have hdom_R : ((((r - 1) * (2 ^ E - 1) + 18 * L_lo) * M_den : ℕ) : ℝ) ≤
        ((M_num * L_lo * (2 ^ E - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hdom
    have hrew_l : ((((r - 1) * (2 ^ E - 1) + 18 * L_lo) * M_den : ℕ) : ℝ) =
        (((r - 1 : ℕ) : ℝ) * ((2 ^ E - 1 : ℕ) : ℝ) + (L_lo : ℝ) * 18) * (M_den : ℝ) := by
      push_cast; ring
    have hrew_r : ((M_num * L_lo * (2 ^ E - 1) : ℕ) : ℝ) =
        (M_num : ℝ) * ((L_lo : ℝ) * ((2 ^ E - 1 : ℕ) : ℝ)) := by
      push_cast; ring
    linarith
  have hΛ_le : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤ (M_num : ℝ) / (M_den : ℝ) := by
    linarith [hgap, hsplit, hS_bnd, hT_bnd, hrat_sum]
  have hM_pos : (0 : ℝ) < (M_den : ℝ) := Nat.cast_pos.mpr hMd
  have hmul := mul_le_mul_of_nonneg_left hΛ_le (le_of_lt hM_pos)
  rwa [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at hmul

private theorem baker_kills_6810 :
    ∀ t : ℕ, 82 ≤ t → 100000 * 6810 * (60000 * t ^ 4 + 4) ≤ 69314 * 2 ^ (t - 1) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpow4 : 60000 * (n + 1) ^ 4 + 4 ≤ 2 * (60000 * n ^ 4 + 4) := by
      have hn3 : 82 * n ^ 2 ≤ n ^ 3 := by nlinarith
      nlinarith
    have h2 : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hsub, pow_succ']
    calc
      100000 * 6810 * (60000 * (n + 1) ^ 4 + 4)
          ≤ 100000 * 6810 * (2 * (60000 * n ^ 4 + 4)) := Nat.mul_le_mul_left _ hpow4
      _ = 2 * (100000 * 6810 * (60000 * n ^ 4 + 4)) := by ring
      _ ≤ 2 * (69314 * 2 ^ (n - 1)) := Nat.mul_le_mul_left _ ih
      _ = 69314 * 2 ^ (n + 1 - 1) := by rw [h2]; ring

/-- For every `m ≤ 18` and every `C : MCycle m`, `(C.K : ℝ) * Real.log 2 ≤ 6810 * Real.log (C.x i₀ + 1)`. -/
private theorem mCycle_log_xmin_ge_div_6810 {m : ℕ} (hm18 : m ≤ 18) (C : MCycle m) (i₀ : Fin m) :
    (C.K : ℝ) * Real.log 2 ≤ 6810 * Real.log ((C.x i₀ + 1 : ℕ) : ℝ) := by
  have hsharp := mCycle_sharp_real_log_height C i₀
  set β : ℝ := Real.log 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_lo : (1584962 / 1000000 : ℝ) < β := by
    dsimp only [β]; rw [lt_div_iff₀ hlog2_pos]
    have h2 := log3_gt_lo; unfold log3NumLo at h2
    have h3 := log2_lt_hi; unfold log2NumHi at h3
    nlinarith
  have hβ_hi : β < (1584963 / 1000000 : ℝ) := by
    dsimp only [β]; rw [div_lt_iff₀ hlog2_pos]
    have h2 := log3_lt_hi; unfold log3NumHi at h2
    have h3 := log2_gt_lo; unfold log2NumLo at h3
    nlinarith
  have hβ_ge1 : (1 : ℝ) ≤ β := by linarith
  have hpow_le : β ^ m ≤ (1584963 / 1000000 : ℝ) ^ 18 :=
    le_trans (pow_le_pow_right₀ hβ_ge1 hm18) (pow_le_pow_left₀ (by linarith) (le_of_lt hβ_hi) 18)
  have hratio_le : β ^ m - 1 ≤ 6810 * (β - 1) := by
    have hnum : (1584963 / 1000000 : ℝ) ^ 18 - 1 ≤ 6810 * (1584962 / 1000000 - 1) := by norm_num
    linarith
  have hlog_xmin_nn : 0 ≤ Real.log ((C.x i₀ + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ C.x i₀ + 1))
  have h1 : (C.K : ℝ) * (Real.log 3 - Real.log 2) ≤
      6810 * (β - 1) * Real.log ((C.x i₀ + 1 : ℕ) : ℝ) :=
    le_trans hsharp (mul_le_mul_of_nonneg_right hratio_le hlog_xmin_nn)
  have hβ1_eq : β - 1 = (Real.log 3 - Real.log 2) / Real.log 2 := by
    dsimp only [β]; field_simp [ne_of_gt hlog2_pos]
  rw [hβ1_eq] at h1
  have hdiff_pos : 0 < Real.log 3 - Real.log 2 := by linarith [log2_lt_69315_d, log3_gt_109861_d]
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
  have hrew : 6810 * ((Real.log 3 - Real.log 2) / Real.log 2) * Real.log ((C.x i₀ + 1 : ℕ) : ℝ) * Real.log 2 =
      6810 * Real.log ((C.x i₀ + 1 : ℕ) : ℝ) * (Real.log 3 - Real.log 2) := by
    field_simp [ne_of_gt hlog2_pos]
  rw [hrew] at hmul
  nlinarith

/-- **Unified Unconditional Simons–de Weger Elimination for ALL `1 ≤ m ≤ 18` (Exact Frontier at `N = 917,504`)**:
combining `mCycle_arc_partition_height`, `mCycle_log_gap_lt_sum_inv`, `DeepCycleBound`
(`K ≥ 2,966`, `C.x i ≥ 917,505`), a 6-step unimodular Farey bootstrap to `3.47 × 10 ^ 24`, and
`linear_form_log2_log3_baker_unconditional`, NO nontrivial Collatz `m`-cycle (`1 < C.x 0`) exists
for ANY `m ≤ 18` (`m = 1, 2, ..., 18`), **100% unconditionally**! -/
theorem no_nontrivial_mCycle_le_18_unconditional {m : ℕ} (hm18 : m ≤ 18)
    (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  have hK2966 : 2966 ≤ C.K := mCycle_K_ge_2966 C hnt
  have hmin917 : ∀ i : Fin m, 917505 ≤ C.x i := fun i => mCycle_min_ge_917505 C hnt i
  have hpow : 3 ^ C.K < 2 ^ C.S := mCycle_pow_lt C
  have hpos : 0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt hpow
  -- Step 1 (`2,966 → 15,601`): `r = 10, sc = 116, E = 25` → `10^6 * Λ ≤ 11` → semi `(23673, 14936) + (1054, 665)`.
  have hK15601 : 15601 ≤ C.K := by
    have hcard := mCycle_small_card_lt (r := 10) (sc := 116) (E := 25) hm18 (by omega)
      (by norm_num) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card (M_num := 11) (M_den := 1000000)
      hm18 (by omega) (by omega) (by omega) (by omega) C hmin917 hcard (by decide)
    exact real_farey_push_of_rat_cert
      (p₀ := 1054) (q₀ := 665) (p₁ := 23673) (q₁ := 14936)
      (c := 6184869800000000000000000000000000000000000000) (M_num := 11) (M_den := 1000000) (k₀ := 2966)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hK2966 hpos hrat
  -- Step 2 (`15,601 → 47,468`): `r = 7, sc = 434, E = 35` → `10^6 * Λ ≤ 7` → conv `(24727, 15601) + (50508, 31867)`.
  have hK47468 : 47468 ≤ C.K := by
    have hcard := mCycle_small_card_lt (r := 7) (sc := 434) (E := 35) hm18 (by omega)
      (by norm_num) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card (M_num := 7) (M_den := 1000000)
      hm18 (by omega) (by omega) (by omega) (by omega) C hmin917 hcard (by decide)
    exact real_farey_push_of_rat_cert
      (p₀ := 50508) (q₀ := 31867) (p₁ := 24727) (q₁ := 15601)
      (c := 1819458800000000000000000000000000000000000000) (M_num := 7) (M_den := 1000000) (k₀ := 15601)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hK15601 hpos hrat
  -- Step 3 (`47,468 → 79,335`): `r = 4, sc = 1712, E = 27` → `10^6 * Λ ≤ 4` → semi `(75235, 47468) + (50508, 31867)`.
  have hK79335 : 79335 ≤ C.K := by
    have hcard := mCycle_small_card_lt (r := 4) (sc := 1712) (E := 27) hm18 (by omega)
      (by norm_num) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card (M_num := 4) (M_den := 1000000)
      hm18 (by omega) (by omega) (by omega) (by omega) C hmin917 hcard (by decide)
    exact real_farey_push_of_rat_cert
      (p₀ := 50508) (q₀ := 31867) (p₁ := 75235) (q₁ := 47468)
      (c := 1092965400000000000000000000000000000000000000) (M_num := 4) (M_den := 1000000) (k₀ := 47468)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hK47468 hpos hrat
  -- Step 4 (`79,335 → 190,537`): `r = 3, sc = 2712, E = 29` → `10^7 * Λ ≤ 25` → conv `(125743, 79335) + (176251, 111202)`.
  have hK190537 : 190537 ≤ C.K := by
    have hcard := mCycle_small_card_lt (r := 3) (sc := 2712) (E := 29) hm18 (by omega)
      (by norm_num) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card (M_num := 25) (M_den := 10000000)
      hm18 (by omega) (by omega) (by omega) (by omega) C hmin917 hcard (by decide)
    exact real_farey_push_of_rat_cert
      (p₀ := 176251) (q₀ := 111202) (p₁ := 125743) (q₁ := 79335)
      (c := 366472000000000000000000000000000000000000000) (M_num := 25) (M_den := 10000000) (k₀ := 79335)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hK79335 hpos hrat
  -- Step 5 (`190,537 → 10,781,274`): first `r = 1, E = 27` gives `∀ i, 2^27 - 1 ≤ C.x i`,
  -- then `r = 2, E = 44` gives `2^26 * Λ ≤ 1` → conv `(301994, 190537) + (16785921, 10590737)`.
  have hK10M : 10781274 ≤ C.K := by
    have hcard1 := mCycle_small_card_lt (r := 1) (sc := 6810) (E := 27) hm18 (by omega)
      (by norm_num) C (by omega)
    have hx_ge_27 : ∀ i : Fin m, 2 ^ 27 - 1 ≤ C.x i := by
      intro i
      have hempty : Finset.univ.filter (fun j : Fin m => C.x j + 1 < 2 ^ 27) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      have hnot : ¬ (C.x i + 1 < 2 ^ 27) := fun h => by
        have hmem : i ∈ Finset.univ.filter (fun j : Fin m => C.x j + 1 < 2 ^ 27) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
        rw [hempty] at hmem; exact Finset.notMem_empty i hmem
      omega
    have hcard2 := mCycle_small_card_lt (r := 2) (sc := 4298) (E := 44) hm18 (by omega)
      (by norm_num) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card (M_num := 1) (M_den := 2 ^ 26)
      hm18 (by omega) (by omega) (by decide) (by decide) C hx_ge_27 hcard2 (by decide)
    exact real_farey_push_of_rat_cert
      (p₀ := 16785921) (q₀ := 10590737) (p₁ := 301994) (q₁ := 190537)
      (c := 6450700000000000000000000000000000000000000) (M_num := 1) (M_den := 2 ^ 26) (k₀ := 190537)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hK190537 hpos hrat
  -- Step 6 (`10,781,274 → 3.47 × 10 ^ 24`): `r = 1, E = 154` gives `2^149 * Λ ≤ 1` → `Log23CF.cf_step_to_3e24`.
  have hK3e24 : 3473229337418774934657366 ≤ C.K := by
    have hcard1 := mCycle_small_card_lt (r := 1) (sc := 6810) (E := 154) hm18 (by omega)
      (by norm_num) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card (M_num := 1) (M_den := 2 ^ 149)
      hm18 (by omega) (by omega) (by omega) (by decide) C hmin917 hcard1
      (Nat.le_of_ble_eq_true rfl)
    have hexp : (2 : ℝ) ^ 149 * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤ 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hrat
      exact hrat
    exact cf_step_to_3e24 (by omega) hpos hexp
  -- Final contradiction against `linear_form_log2_log3_baker_unconditional`!
  rcases C.exists_min with ⟨i₀, hmin⟩
  have hbaker := linear_form_log2_log3_baker_unconditional C.K_pos hpow
  have hgap := mCycle_log_gap_lt_m_div_min C hmin
  have hgap36 : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 < 36 / ((C.x i₀ + 1 : ℕ) : ℝ) := by
    have hm18_R : (m : ℝ) ≤ 18 := by exact_mod_cast hm18
    have h1 : (m : ℝ) / (C.x i₀ : ℝ) ≤ 18 / (C.x i₀ : ℝ) :=
      div_le_div_of_nonneg_right hm18_R (Nat.cast_nonneg _)
    have h2 : (18 : ℝ) / (C.x i₀ : ℝ) ≤ 36 / ((C.x i₀ + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (C.x_pos i₀)) (by positivity)]
      have h1x : (1 : ℝ) ≤ (C.x i₀ : ℝ) := Nat.one_le_cast.mpr (C.x_pos i₀)
      push_cast; linarith
    linarith
  set t : ℕ := Nat.log2 C.K + 1
  have hexp_lt : Real.exp (-(60000 : ℝ) * (t : ℝ) ^ 4) * ((C.x i₀ + 1 : ℕ) : ℝ) < 36 := by
    have h := lt_of_le_of_lt hbaker hgap36
    rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < ((C.x i₀ + 1 : ℕ) : ℝ))] at h
  have hlog_lt := Real.log_lt_log (by positivity) hexp_lt
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp] at hlog_lt
  have hlog36_lt4 : Real.log (36 : ℝ) < 4 := by
    have hlt : (36 : ℝ) < Real.exp 4 := by
      have h2 : (27182 / 10000 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (le_of_lt exp_one_gt_27182_d) 4
      have he4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he4] at h2; norm_num at h2; linarith
    have := Real.log_lt_log (by norm_num) hlt
    rwa [Real.log_exp] at this
  have hlog_xmin_lt : Real.log ((C.x i₀ + 1 : ℕ) : ℝ) < 60000 * (t : ℝ) ^ 4 + 4 := by linarith
  have hht := mCycle_log_xmin_ge_div_6810 hm18 C i₀
  have hK_lt_R : (C.K : ℝ) * (69314 / 100000 : ℝ) < 6810 * (60000 * (t : ℝ) ^ 4 + 4) := by
    have h1 : (C.K : ℝ) * (69314 / 100000 : ℝ) < (C.K : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left log2_gt_69314_d (Nat.cast_pos.mpr C.K_pos)
    linarith
  have ht82 : 82 ≤ t := by
    have h2_81 : 2 ^ 81 < C.K := lt_of_lt_of_le (by decide : 2 ^ 81 < 3473229337418774934657366) hK3e24
    have hlt2 : 2 ^ 81 < 2 ^ t := lt_trans h2_81 Nat.lt_log2_self
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
    omega
  have h2_le_K : 2 ^ (t - 1) ≤ C.K := by simpa [t] using Nat.log2_self_le (by have := C.K_pos; omega)
  have hdom_R : ((100000 * 6810 * (60000 * t ^ 4 + 4) : ℕ) : ℝ) ≤ ((69314 * 2 ^ (t - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (baker_kills_6810 t ht82)
  push_cast at hdom_R
  have h2K_R : ((2 : ℝ) ^ (t - 1)) ≤ (C.K : ℝ) := by exact_mod_cast h2_le_K
  nlinarith

/-- **Unconditional No-16-Cycles Theorem**: no nontrivial Collatz 16-cycle exists. -/
theorem no_nontrivial_sixteenCycle_unconditional (C : MCycle 16) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_mCycle_le_18_unconditional (by omega) C hnt

/-- **Unconditional No-17-Cycles Theorem**: no nontrivial Collatz 17-cycle exists. -/
theorem no_nontrivial_seventeenCycle_unconditional (C : MCycle 17) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_mCycle_le_18_unconditional (by omega) C hnt

/-- **Unconditional No-18-Cycles Theorem**: no nontrivial Collatz 18-cycle exists. -/
theorem no_nontrivial_eighteenCycle_unconditional (C : MCycle 18) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_mCycle_le_18_unconditional (by omega) C hnt

end ArcPartitionAndMLe18

end
