module

public import Collatz.CollatzLIL
public import Collatz.CollatzDonskerReflection

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Unconditional Chung's (1948) "Other" Law of the Iterated Logarithm (`π / √8`) for Collatz Orbits

This module proves **Chung's (1948) "Other" Law of the Iterated Logarithm (`π / √8`)** unconditionally
for all three Collatz dynamical systems — **Compressed Collatz (`T^k`)**, **Standard Collatz (`C^k`)**,
and **Syracuse (`S^k`)** — across the full `4.82×`-past-Terras horizon (`0 < c < 2 / log(4/3)` for `T^k`,
`0 < c < 3 / log(4/3)` for `C^k`, and `0 < c < 1 / log(4/3)` for `S^k`), both on finite prefixes
`[1, X]` / `oddIcc X` and in natural density `1` (`HasNatDensityOne`) on all of `ℕ`, and unites them
with `Collatz.CollatzLIL` into the **Master Twin-LIL Envelope Dichotomy** (`√2` vs `π / √8`):

1. **§1 (`DiscreteCosineMartingaleAndSmallBall`)**:
   - Exact finite-sum discrete cosine martingale identity (`ssrw_cosine_martingale_eq`):
     `E[cos(π W_n / (2 M)) · 1_{∀ j ≤ n, |W_j| < M}] = (cos(π / (2 M)))^n` for every `M ≥ 1`;
   - Exact small-ball lower and upper bounds (`ssrw_small_ball_lower`, `ssrw_small_ball_upper`) and
     sharp Chung-scale exponential bounds (`ssrw_small_ball_exp_bounds`) via elementary `Real.cos` and
     `Real.log` inequalities;
   - Complete SSRW Chung's Other LIL (`ssrw_chung_lil_lower`, `ssrw_chung_lil_upper`) via geometric
     Borel–Cantelli I (with MVT telescoping) and super-geometric disjoint-block Borel–Cantelli II.
2. **§2 (`CompressedChungLIL`)**:
   - Exact centering identity for Compressed Collatz `T^k`: `log(3/2) - (1/2) log(3/4) = +(1/2) log 3`,
     `-log 2 - (1/2) log(3/4) = -(1/2) log 3`;
   - Unconditional Compressed Chung's Other LIL (`compressed_chung_lil_Icc`,
     `compressed_chung_lil_natDensityOne`) with exact constant `π / √8` at scale `(log 3 / 2) √(j / log log j)`.
3. **§3 (`StandardAndSyracuseChungLIL`)**:
   - Unconditional Standard Collatz `C^k` Chung's Other LIL (`standard_chung_lil_Icc`,
     `standard_chung_lil_natDensityOne`) with exact scale `(√2 log 6 / (3 √3)) √(j / log log j)`;
   - Unconditional Syracuse `S^k` Chung's Other LIL (`syracuse_chung_lil_odd_Icc`,
     `syracuse_chung_lil_Icc`, `syracuse_chung_lil_natDensityOne`) via exact coin-flip waiting-time
     coupling (`t_k = 2 k - Z_k`) with exact scale `(√2 log 2) √(j / log log j)`.
4. **§4 (`TwinLILEnvelopeDichotomy`)**:
   - Unified `HasNatDensityOne` Master Twin-LIL Envelope Dichotomy
     (`collatz_twin_lil_envelope_dichotomy_natDensityOne`, `collatz_all_three_chung_lil_natDensityOne`)
     showing Collatz orbits simultaneously attain the upper LIL peak `√(2 j log log j)` and the lower
     Chung small-ball trough `(π / √8) √(j / log log j)` on a single natural-density-`1` set of `ℕ`.
-/

@[expose] public section

noncomputable section

/-! ## §1. Exact Discrete Cosine Martingale, Small-Ball Bounds (`π^2 / 8`), & SSRW Chung LIL -/

section DiscreteCosineMartingaleAndSmallBall

open scoped Classical

/-- Canonical Chung small-ball scaling function `√(j / log log j)`. -/
def chungScale (j : ℕ) : ℝ :=
  Real.sqrt ((j : ℝ) / Real.log (Real.log (j : ℝ)))

private theorem log_log_pos_of_ge_sixteen_ch {x : ℝ} (hx : 16 ≤ x) : 0 < Real.log (Real.log x) := by
  have he2 : Real.exp (Real.exp 1) < 16 := by
    have hlog2 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog16 : Real.exp 1 < Real.log 16 := by
      have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.exp_one_lt_d9, hlog2, h16]
    have hexp := Real.exp_lt_exp.mpr hlog16
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 16)] at hexp
  have h1 : Real.exp 1 < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos _) (lt_of_lt_of_le he2 hx)
    rwa [Real.log_exp] at this
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rw [Real.log_exp] at h2
  linarith only [h2]

private theorem chungScale_pos_of_ge_sixteen_ch {j : ℕ} (hj : 16 ≤ j) : 0 < chungScale j := by
  unfold chungScale
  apply Real.sqrt_pos.mpr
  exact div_pos (Nat.cast_pos.mpr (by omega)) (log_log_pos_of_ge_sixteen_ch (by exact_mod_cast hj))

private theorem chungScale_tendsto_atTop_ch :
    Filter.Tendsto (fun j : ℕ => chungScale j) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro B
  refine ⟨max 16 (⌈(2 * (max B 1) ^ 2) ^ 2⌉₊ + 2), fun j hj => ?_⟩
  have hj16 : 16 ≤ j := le_trans (le_max_left _ _) hj
  have hjR : (16 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj16
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (j : ℝ)) := log_log_pos_of_ge_sixteen_ch hjR
  have hlog_le : Real.log (j : ℝ) ≤ 2 * Real.sqrt (j : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hj_pos)
    have h2 : Real.log (j : ℝ) = 2 * Real.log (Real.sqrt (j : ℝ)) := by
      calc Real.log (j : ℝ) = Real.log (Real.sqrt (j : ℝ) ^ 2) := by rw [Real.sq_sqrt (le_of_lt hj_pos)]
        _ = 2 * Real.log (Real.sqrt (j : ℝ)) := by rw [Real.log_pow]; norm_num
    linarith only [h1, h2]
  have hll_le : Real.log (Real.log (j : ℝ)) ≤ 2 * Real.sqrt (j : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.log_pos (by linarith : (1 : ℝ) < (j : ℝ)))
    linarith only [h1, hlog_le]
  have hdiv_ge : Real.sqrt (j : ℝ) / 2 ≤ (j : ℝ) / Real.log (Real.log (j : ℝ)) := by
    rw [div_le_div_iff₀ two_pos hll_pos]
    have hsq : Real.sqrt (j : ℝ) * Real.sqrt (j : ℝ) = (j : ℝ) := Real.mul_self_sqrt (le_of_lt hj_pos)
    nlinarith only [hll_le, hsq, Real.sqrt_pos.mpr hj_pos]
  have hrt_ge : 2 * (max B 1) ^ 2 ≤ Real.sqrt (j : ℝ) := by
    have h1 : (2 * (max B 1) ^ 2) ^ 2 ≤ (j : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have := le_trans (le_max_right _ _) hj; omega))
    have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at h2
  have hsq_ge : (max B 1) ^ 2 ≤ (j : ℝ) / Real.log (Real.log (j : ℝ)) := by
    linarith only [hdiv_ge, hrt_ge]
  have hch_ge : max B 1 ≤ chungScale j := by
    unfold chungScale
    have h1 := Real.sqrt_le_sqrt hsq_ge
    rwa [Real.sqrt_sq (le_trans zero_le_one (le_max_right B 1))] at h1
  exact le_trans (le_max_left B 1) hch_ge

/-- **Theorem 1.1 (`ssrw_cosine_martingale_eq`) — Exact 3-Line Discrete Cosine Martingale**:
For every `n : ℕ` and every integer `M ≥ 1`:
`E[cos(π W_n / (2 M)) · 1_{∀ j ≤ n, |W_j| < M}] = (cos(π / (2 M))) ^ n`. -/
theorem ssrw_cosine_martingale_eq (n : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ssrwExp n (fun w =>
      if ∀ j ≤ n, |ssrwPos j w| < (M : ℤ)
      then Real.cos (Real.pi * (ssrwPos n w : ℝ) / (2 * (M : ℝ)))
      else 0) = (Real.cos (Real.pi / (2 * (M : ℝ)))) ^ n := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  induction n with
  | zero =>
      unfold ssrwExp
      have hcard : (Finset.univ : Finset (Fin 0 → Bool)).card = 1 := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; simp
      have hval : ∀ w : Fin 0 → Bool,
          (if ∀ j ≤ 0, |ssrwPos j w| < (M : ℤ)
           then Real.cos (Real.pi * (ssrwPos 0 w : ℝ) / (2 * (M : ℝ)))
           else 0) = 1 := by
        intro w
        have hall : (∀ j ≤ 0, |ssrwPos j w| < (M : ℤ)) ↔ True := iff_true_intro (fun j hj => by
          have hj0 : j = 0 := by omega
          subst hj0; rw [ssrwPos_zero, abs_zero]; exact_mod_cast hM)
        simp only [hall, ↓reduceIte, ssrwPos_zero, Int.cast_zero, mul_zero, zero_div, Real.cos_zero]
      simp_rw [hval]
      rw [Finset.sum_const, hcard, one_smul, pow_zero, pow_zero, div_one]
  | succ n ih =>
      rw [ssrwExp_split_add n 1]
      -- Compute the inner average over the final coin flip `w₂ : Fin 1 → Bool`!
      have hinner : ∀ w₁ : Fin n → Bool,
          ssrwExp 1 (fun w₂ =>
            if ∀ j ≤ n + 1, |ssrwPos j ((ssrwSplitEquiv n 1).symm (w₁, w₂))| < (M : ℤ)
            then Real.cos (Real.pi * (ssrwPos (n + 1) ((ssrwSplitEquiv n 1).symm (w₁, w₂)) : ℝ) / (2 * (M : ℝ)))
            else 0) =
          Real.cos (Real.pi / (2 * (M : ℝ))) *
            (if ∀ j ≤ n, |ssrwPos j w₁| < (M : ℤ)
             then Real.cos (Real.pi * (ssrwPos n w₁ : ℝ) / (2 * (M : ℝ)))
             else 0) := by
        intro w₁
        -- Evaluate `ssrwPos j` on `(ssrwSplitEquiv n 1).symm (w₁, w₂)`!
        have hpos_le : ∀ (w₂ : Fin 1 → Bool) (j : ℕ), j ≤ n →
            ssrwPos j ((ssrwSplitEquiv n 1).symm (w₁, w₂)) = ssrwPos j w₁ := by
          intro w₂ j hj; unfold ssrwPos
          symm
          refine Finset.sum_nbij (fun i : Fin n => ⟨i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
          · intro i hi
            have hij : i.val < j := (Finset.mem_filter.mp hi).2
            exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, Fin.ext rfl⟩
          · intro i _; simp [ssrwSplitEquiv, i.isLt]
        have hpos_succ : ∀ w₂ : Fin 1 → Bool,
            ssrwPos (n + 1) ((ssrwSplitEquiv n 1).symm (w₁, w₂)) = ssrwPos n w₁ + ssrwStep (w₂ ⟨0, by omega⟩) := by
          intro w₂
          rw [ssrwPos_succ (by omega : n < n + 1), hpos_le w₂ n le_rfl]
          congr 2; simp [ssrwSplitEquiv]
        -- Expand `ssrwExp 1 g = (g (fun _ => true) + g (fun _ => false)) / 2`!
        have hexp1 : ∀ g : (Fin 1 → Bool) → ℝ,
            ssrwExp 1 g = (g (fun _ => true) + g (fun _ => false)) / 2 := by
          intro g; unfold ssrwExp
          have hsum : ∑ w₂ : Fin 1 → Bool, g w₂ = g (fun _ => true) + g (fun _ => false) := by
            let e : Bool ≃ (Fin 1 → Bool) :=
              { toFun := fun b _ => b
                invFun := fun f => f ⟨0, by omega⟩
                left_inv := fun _ => rfl
                right_inv := fun f => funext fun i => by have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hi] }
            rw [← Fintype.sum_equiv e (fun b => g (e b)) g (fun _ => rfl)]
            simp [e]
          rw [hsum, pow_one]
        rw [hexp1]
        by_cases hstay : ∀ j ≤ n, |ssrwPos j w₁| < (M : ℤ)
        · have hst_true : (∀ j ≤ n, |ssrwPos j w₁| < (M : ℤ)) ↔ True := iff_true_intro hstay
          simp only [hst_true, ↓reduceIte]
          have hxn : |ssrwPos n w₁| < (M : ℤ) := hstay n le_rfl
          -- Evaluate the `true` branch (`W_{n+1} = W_n + 1`): boundary `W_n + 1 = M` gives `cos(π/2) = 0`!
          have htrue_val :
              (if ∀ j ≤ n + 1, |ssrwPos j ((ssrwSplitEquiv n 1).symm (w₁, fun _ => true))| < (M : ℤ)
               then Real.cos (Real.pi * (ssrwPos (n + 1) ((ssrwSplitEquiv n 1).symm (w₁, fun _ => true)) : ℝ) / (2 * (M : ℝ)))
               else 0) =
              Real.cos (Real.pi * ((ssrwPos n w₁ : ℝ) + 1) / (2 * (M : ℝ))) := by
            have hwn1 : ssrwPos (n + 1) ((ssrwSplitEquiv n 1).symm (w₁, fun _ => true)) = ssrwPos n w₁ + 1 := by
              rw [hpos_succ]; simp [ssrwStep]
            by_cases hbd : ssrwPos n w₁ + 1 = (M : ℤ)
            · have hnot : ¬ ∀ j ≤ n + 1, |ssrwPos j ((ssrwSplitEquiv n 1).symm (w₁, fun _ => true))| < (M : ℤ) := by
                intro h; have h1 := h (n + 1) le_rfl; rw [hwn1, hbd, abs_of_pos (by omega)] at h1; omega
              simp only [hnot, ↓reduceIte]
              have hcast : (ssrwPos n w₁ : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hbd
              rw [hcast, show Real.pi * (M : ℝ) / (2 * (M : ℝ)) = Real.pi / 2 by field_simp [hMne], Real.cos_pi_div_two]
            · have hall : (∀ j ≤ n + 1, |ssrwPos j ((ssrwSplitEquiv n 1).symm (w₁, fun _ => true))| < (M : ℤ)) ↔ True :=
                iff_true_intro (fun j hj => by
                  by_cases hjn : j ≤ n
                  · rw [hpos_le _ j hjn]; exact hstay j hjn
                  · have hjeq : j = n + 1 := by omega
                    subst hjeq; rw [hwn1]; rw [abs_lt] at hxn ⊢; omega)
              simp only [hall, ↓reduceIte, hwn1, Int.cast_add, Int.cast_one]
          -- Evaluate the `false` branch (`W_{n+1} = W_n - 1`): boundary `W_n - 1 = -M` gives `cos(-π/2) = 0`!
          have hfalse_val :
              (if ∀ j ≤ n + 1, |ssrwPos j ((ssrwSplitEquiv n 1).symm (w₁, fun _ => false))| < (M : ℤ)
               then Real.cos (Real.pi * (ssrwPos (n + 1) ((ssrwSplitEquiv n 1).symm (w₁, fun _ => false)) : ℝ) / (2 * (M : ℝ)))
               else 0) =
              Real.cos (Real.pi * ((ssrwPos n w₁ : ℝ) - 1) / (2 * (M : ℝ))) := by
            have hwn1 : ssrwPos (n + 1) ((ssrwSplitEquiv n 1).symm (w₁, fun _ => false)) = ssrwPos n w₁ - 1 := by
              rw [hpos_succ]; simp [ssrwStep]; ring
            by_cases hbd : ssrwPos n w₁ - 1 = -(M : ℤ)
            · have hnot : ¬ ∀ j ≤ n + 1, |ssrwPos j ((ssrwSplitEquiv n 1).symm (w₁, fun _ => false))| < (M : ℤ) := by
                intro h; have h1 := h (n + 1) le_rfl; rw [hwn1, hbd, abs_neg, abs_of_pos (by omega)] at h1; omega
              simp only [hnot, ↓reduceIte]
              have hcast : (ssrwPos n w₁ : ℝ) - 1 = -(M : ℝ) := by exact_mod_cast hbd
              rw [hcast, show Real.pi * -(M : ℝ) / (2 * (M : ℝ)) = -(Real.pi / 2) by field_simp [hMne],
                Real.cos_neg, Real.cos_pi_div_two]
            · have hall : (∀ j ≤ n + 1, |ssrwPos j ((ssrwSplitEquiv n 1).symm (w₁, fun _ => false))| < (M : ℤ)) ↔ True :=
                iff_true_intro (fun j hj => by
                  by_cases hjn : j ≤ n
                  · rw [hpos_le _ j hjn]; exact hstay j hjn
                  · have hjeq : j = n + 1 := by omega
                    subst hjeq; rw [hwn1]; rw [abs_lt] at hxn ⊢; omega)
              simp only [hall, ↓reduceIte, hwn1, Int.cast_sub, Int.cast_one]
          rw [htrue_val, hfalse_val]
          have hadd : Real.pi * ((ssrwPos n w₁ : ℝ) + 1) / (2 * (M : ℝ)) =
              Real.pi * (ssrwPos n w₁ : ℝ) / (2 * (M : ℝ)) + Real.pi / (2 * (M : ℝ)) := by ring
          have hsub : Real.pi * ((ssrwPos n w₁ : ℝ) - 1) / (2 * (M : ℝ)) =
              Real.pi * (ssrwPos n w₁ : ℝ) / (2 * (M : ℝ)) - Real.pi / (2 * (M : ℝ)) := by ring
          rw [hadd, hsub, Real.cos_add, Real.cos_sub]; ring
        · have hnot1 : ¬ ∀ j ≤ n + 1, |ssrwPos j ((ssrwSplitEquiv n 1).symm (w₁, fun _ => true))| < (M : ℤ) := by
            intro h; apply hstay; intro j hj; have := h j (by omega); rwa [hpos_le _ j hj] at this
          have hnot2 : ¬ ∀ j ≤ n + 1, |ssrwPos j ((ssrwSplitEquiv n 1).symm (w₁, fun _ => false))| < (M : ℤ) := by
            intro h; apply hstay; intro j hj; have := h j (by omega); rwa [hpos_le _ j hj] at this
          simp only [hstay, hnot1, hnot2, ↓reduceIte, add_zero, zero_div, mul_zero]
      simp_rw [hinner]
      have hfactor : ssrwExp n (fun w₁ => Real.cos (Real.pi / (2 * (M : ℝ))) *
          (if ∀ j ≤ n, |ssrwPos j w₁| < (M : ℤ)
           then Real.cos (Real.pi * (ssrwPos n w₁ : ℝ) / (2 * (M : ℝ)))
           else 0)) =
          Real.cos (Real.pi / (2 * (M : ℝ))) *
            ssrwExp n (fun w₁ =>
              if ∀ j ≤ n, |ssrwPos j w₁| < (M : ℤ)
              then Real.cos (Real.pi * (ssrwPos n w₁ : ℝ) / (2 * (M : ℝ)))
              else 0) := by
        unfold ssrwExp; rw [← Finset.mul_sum, mul_div_assoc]
      rw [hfactor, ih, pow_succ']

/-- **Theorem 1.2 (`ssrw_small_ball_lower`) — Exact 1-Line Small-Ball Lower Bound (`π^2 / 8`)**:
For every `n : ℕ` and every `M ≥ 1`:
`(cos(π / (2 M))) ^ n ≤ P(∀ j ≤ n, |W_j| < M)`. -/
theorem ssrw_small_ball_lower (n : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    (Real.cos (Real.pi / (2 * (M : ℝ)))) ^ n ≤
      ssrwProb n (fun w => ∀ j ≤ n, |ssrwPos j w| < (M : ℤ)) := by
  rw [← ssrw_cosine_martingale_eq n hM, ← ssrwExp_indicator]
  unfold ssrwExp
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum; intro w _
  by_cases hstay : ∀ j ≤ n, |ssrwPos j w| < (M : ℤ)
  · have hst_true : (∀ j ≤ n, |ssrwPos j w| < (M : ℤ)) ↔ True := iff_true_intro hstay
    simp only [hst_true, ↓reduceIte]; exact Real.cos_le_one _
  · simp only [hstay, ↓reduceIte, le_rfl]

/-- **Theorem 1.3 (`ssrw_small_ball_upper`) — Exact 1-Line Small-Ball Upper Bound (`π^2 / 8`)**:
For every `n : ℕ` and integers `1 ≤ M < M'`:
`P(∀ j ≤ n, |W_j| < M) ≤ (cos(π / (2 M'))) ^ n / cos(π (M - 1) / (2 M'))`. -/
theorem ssrw_small_ball_upper (n : ℕ) {M M' : ℕ} (hM : 1 ≤ M) (hMM' : M < M') :
    ssrwProb n (fun w => ∀ j ≤ n, |ssrwPos j w| < (M : ℤ)) ≤
      (Real.cos (Real.pi / (2 * (M' : ℝ)))) ^ n /
        Real.cos (Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ))) := by
  have hM'pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg_lt : Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ)) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hlt : ((M - 1 : ℕ) : ℝ) < (M' : ℝ) := by exact_mod_cast (show M - 1 < M' by omega)
    nlinarith only [hlt, Real.pi_pos]
  have harg_nn : 0 ≤ Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ)) := by positivity
  have hcos_pos : 0 < Real.cos (Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ))) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [harg_nn, Real.pi_pos], harg_lt⟩
  rw [le_div_iff₀ hcos_pos, ← ssrw_cosine_martingale_eq n (by omega : 1 ≤ M'), ← ssrwExp_indicator]
  unfold ssrwExp; rw [mul_comm, ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum; intro w _
  by_cases hstay : ∀ j ≤ n, |ssrwPos j w| < (M : ℤ)
  · have hst_true : (∀ j ≤ n, |ssrwPos j w| < (M : ℤ)) ↔ True := iff_true_intro hstay
    have hstay' : (∀ j ≤ n, |ssrwPos j w| < (M' : ℤ)) ↔ True := iff_true_intro (fun j hj => by
      have := hstay j hj; omega)
    simp only [hst_true, hstay', ↓reduceIte, mul_one]
    have habs_le : |(ssrwPos n w : ℝ)| ≤ ((M - 1 : ℕ) : ℝ) := by
      have h1 : |ssrwPos n w| ≤ ((M - 1 : ℕ) : ℤ) := by have := hstay n le_rfl; omega
      exact_mod_cast h1
    have harg_abs : |Real.pi * (ssrwPos n w : ℝ) / (2 * (M' : ℝ))| ≤ Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ)) := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < 2 * (M' : ℝ) by positivity)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs_le (le_of_lt Real.pi_pos)) (by positivity)
    rw [← Real.cos_abs (Real.pi * (ssrwPos n w : ℝ) / (2 * (M' : ℝ)))]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, le_trans harg_abs (le_trans (le_of_lt harg_lt) (by linarith [Real.pi_pos]))⟩
      ⟨harg_nn, le_trans (le_of_lt harg_lt) (by linarith [Real.pi_pos])⟩
      harg_abs
  · have hst_false : (∀ j ≤ n, |ssrwPos j w| < (M : ℤ)) ↔ False := iff_false_intro hstay
    simp only [hst_false, ↓reduceIte, mul_zero]
    by_cases hstay' : ∀ j ≤ n, |ssrwPos j w| < (M' : ℤ)
    · have hst' : (∀ j ≤ n, |ssrwPos j w| < (M' : ℤ)) ↔ True := iff_true_intro hstay'
      simp only [hst', ↓reduceIte]
      have habs : |Real.pi * (ssrwPos n w : ℝ) / (2 * (M' : ℝ))| < Real.pi / 2 := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < 2 * (M' : ℝ) by positivity),
          div_lt_div_iff₀ (by positivity) two_pos]
        have h1 : |(ssrwPos n w : ℝ)| < (M' : ℝ) := by exact_mod_cast (hstay' n le_rfl)
        nlinarith only [h1, Real.pi_pos]
      exact le_of_lt (Real.cos_pos_of_mem_Ioo (abs_lt.mp habs))
    · simp only [hstay', ↓reduceIte, le_rfl]

/-! #### Elementary `Real.cos` & `Real.log` Sharp Taylor Bounds (Zero Infinite Series) -/

private theorem sin_le_self_ch {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hmono : MonotoneOn (fun t : ℝ => t - Real.sin t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub Real.continuous_sin).continuousOn
    · exact (differentiable_id.sub Real.differentiable_sin).differentiableOn
    · intro t _
      have hd : HasDerivAt (fun u : ℝ => u - Real.sin u) (1 - Real.cos t) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
      rw [hd.deriv]; linarith [Real.cos_le_one t]
  have h0 := hmono Set.self_mem_Ici hx hx
  simp only [sub_zero, Real.sin_zero] at h0; linarith only [h0]

private theorem cos_ge_one_sub_sq_div_two_ch {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hmono : MonotoneOn (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    · exact (Real.differentiable_cos.sub ((differentiable_const 1).sub ((differentiable_pow 2).div_const 2))).differentiableOn
    · intro t ht
      have ht0 : 0 ≤ t := by simp only [interior_Ici, Set.mem_Ioi] at ht; exact le_of_lt ht
      have hd : HasDerivAt (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) (-Real.sin t - (0 - 2 * t ^ (2 - 1) / 2)) t :=
        (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
      rw [hd.deriv]; have hs := sin_le_self_ch ht0; norm_num; linarith only [hs]
  have h0 := hmono Set.self_mem_Ici hx hx
  simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, sub_self] at h0
  linarith only [h0]

private theorem sin_ge_sub_cube_div_six_ch {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hmono : MonotoneOn (fun t : ℝ => Real.sin t - (t - t ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
    · exact (Real.differentiable_sin.sub (differentiable_id.sub ((differentiable_pow 3).div_const 6))).differentiableOn
    · intro t ht
      have ht0 : 0 ≤ t := by simp only [interior_Ici, Set.mem_Ioi] at ht; exact le_of_lt ht
      have hd : HasDerivAt (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6)) (Real.cos t - (1 - 3 * t ^ (3 - 1) / 6)) t :=
        (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))
      rw [hd.deriv]; have hc := cos_ge_one_sub_sq_div_two_ch ht0; norm_num; linarith only [hc]
  have h0 := hmono Set.self_mem_Ici hx hx
  simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
  linarith only [h0]

private theorem cos_le_one_sub_sq_div_two_add_ch {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun t : ℝ => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_const.sub ((continuous_pow 2).div_const 2)).add ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
    · exact ((((differentiable_const 1).sub ((differentiable_pow 2).div_const 2)).add ((differentiable_pow 4).div_const 24)).sub Real.differentiable_cos).differentiableOn
    · intro t ht
      have ht0 : 0 ≤ t := by simp only [interior_Ici, Set.mem_Ioi] at ht; exact le_of_lt ht
      have hd : HasDerivAt (fun u : ℝ => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
          ((0 - 2 * t ^ (2 - 1) / 2 + 4 * t ^ (4 - 1) / 24) - -Real.sin t) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      rw [hd.deriv]; have hs := sin_ge_sub_cube_div_six_ch ht0; norm_num; linarith only [hs]
  have h0 := hmono Set.self_mem_Ici hx hx
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), zero_div, sub_zero, add_zero, Real.cos_zero, sub_self] at h0
  linarith only [h0]

private theorem log_cos_upper_ch {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.log (Real.cos x) ≤ -(x ^ 2 / 2) + x ^ 4 / 24 := by
  have hcos_pos : 0 < Real.cos x := by
    have h := cos_ge_one_sub_sq_div_two_ch hx0; nlinarith only [h, hx0, hx1]
  have h1 := Real.log_le_sub_one_of_pos hcos_pos
  have h2 := cos_le_one_sub_sq_div_two_add_ch hx0
  linarith only [h1, h2]

private theorem log_cos_lower_ch {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    -(x ^ 2 / 2) - x ^ 4 / 2 ≤ Real.log (Real.cos x) := by
  set u : ℝ := x ^ 2 / 2
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu1 : u ≤ 1 / 2 := by dsimp only [u]; nlinarith only [hx0, hx1]
  have h1u : 0 < 1 - u := by linarith only [hu1]
  have hcos_ge : 1 - u ≤ Real.cos x := cos_ge_one_sub_sq_div_two_ch hx0
  have hlog_mono : Real.log (1 - u) ≤ Real.log (Real.cos x) := Real.log_le_log h1u hcos_ge
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hinv
  have hbound : (1 - u)⁻¹ - 1 ≤ u + 2 * u ^ 2 := by
    rw [inv_eq_one_div, show 1 / (1 - u) - 1 = u / (1 - u) by field_simp [ne_of_gt h1u]; ring]
    rw [div_le_iff₀ h1u]; nlinarith only [hu0, hu1]
  have hsub_eq : u + 2 * u ^ 2 = x ^ 2 / 2 + x ^ 4 / 2 := by dsimp only [u]; ring
  have hu_def : u = x ^ 2 / 2 := rfl
  linarith only [hlog_mono, hinv, hbound, hsub_eq, hu_def]

/-- **Theorem 1.4 (`ssrw_small_ball_exp_bounds`) — Sharp Exponential Chung Small-Ball Bounds (`π^2 / 8`)**:
1. Lower: for `1 ≤ M` with `π / (2 M) ≤ 1`,
   `exp(-(π^2 / 8) (n / M^2) (1 + π^2 / (4 M^2))) ≤ P(∀ j ≤ n, |W_j| < M)`;
2. Upper: for `1 ≤ M < M'` with `π / (2 M') ≤ 1`,
   `P(∀ j ≤ n, |W_j| < M) ≤ exp(-(π^2 / 8) (n / M'^2) (1 - π^2 / (48 M'^2))) / cos(π (M - 1) / (2 M'))`. -/
theorem ssrw_small_ball_exp_bounds :
    (∀ (n : ℕ) {M : ℕ}, 1 ≤ M → Real.pi / (2 * (M : ℝ)) ≤ 1 →
      Real.exp (-(Real.pi ^ 2 / 8) * ((n : ℝ) / (M : ℝ) ^ 2) * (1 + Real.pi ^ 2 / (4 * (M : ℝ) ^ 2))) ≤
        ssrwProb n (fun w => ∀ j ≤ n, |ssrwPos j w| < (M : ℤ))) ∧
    (∀ (n : ℕ) {M M' : ℕ}, 1 ≤ M → M < M' → Real.pi / (2 * (M' : ℝ)) ≤ 1 →
      ssrwProb n (fun w => ∀ j ≤ n, |ssrwPos j w| < (M : ℤ)) ≤
        Real.exp (-(Real.pi ^ 2 / 8) * ((n : ℝ) / (M' : ℝ) ^ 2) * (1 - Real.pi ^ 2 / (48 * (M' : ℝ) ^ 2))) /
          Real.cos (Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ)))) := by
  constructor
  · intro n M hM hx1
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    set x : ℝ := Real.pi / (2 * (M : ℝ))
    have hx0 : 0 ≤ x := by dsimp only [x]; positivity
    have hcos_pos : 0 < Real.cos x := by have := cos_ge_one_sub_sq_div_two_ch hx0; nlinarith only [this, hx0, hx1]
    have hlog := log_cos_lower_ch hx0 hx1
    have hpow : Real.exp ((n : ℝ) * Real.log (Real.cos x)) = (Real.cos x) ^ n := by
      rw [Real.exp_nat_mul, Real.exp_log hcos_pos]
    have harg_eq : (n : ℝ) * (-(x ^ 2 / 2) - x ^ 4 / 2) =
        -(Real.pi ^ 2 / 8) * ((n : ℝ) / (M : ℝ) ^ 2) * (1 + Real.pi ^ 2 / (4 * (M : ℝ) ^ 2)) := by
      dsimp only [x]; field_simp [ne_of_gt hMpos]; ring
    have hexp_le : Real.exp (-(Real.pi ^ 2 / 8) * ((n : ℝ) / (M : ℝ) ^ 2) * (1 + Real.pi ^ 2 / (4 * (M : ℝ) ^ 2))) ≤
        (Real.cos x) ^ n := by
      rw [← harg_eq, ← hpow]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n))
    exact le_trans hexp_le (ssrw_small_ball_lower n hM)
  · intro n M M' hM hMM' hx1
    have hM'pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr (by omega)
    set x : ℝ := Real.pi / (2 * (M' : ℝ))
    have hx0 : 0 ≤ x := by dsimp only [x]; positivity
    have hcos_pos : 0 < Real.cos x := by have := cos_ge_one_sub_sq_div_two_ch hx0; nlinarith only [this, hx0, hx1]
    have hlog := log_cos_upper_ch hx0 hx1
    have hpow : Real.exp ((n : ℝ) * Real.log (Real.cos x)) = (Real.cos x) ^ n := by
      rw [Real.exp_nat_mul, Real.exp_log hcos_pos]
    have harg_eq : (n : ℝ) * (-(x ^ 2 / 2) + x ^ 4 / 24) =
        -(Real.pi ^ 2 / 8) * ((n : ℝ) / (M' : ℝ) ^ 2) * (1 - Real.pi ^ 2 / (48 * (M' : ℝ) ^ 2)) := by
      dsimp only [x]; field_simp [ne_of_gt hM'pos]; ring
    have hexp_ge : (Real.cos x) ^ n ≤
        Real.exp (-(Real.pi ^ 2 / 8) * ((n : ℝ) / (M' : ℝ) ^ 2) * (1 - Real.pi ^ 2 / (48 * (M' : ℝ) ^ 2))) := by
      rw [← harg_eq, ← hpow]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n))
    have harg_lt : Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ)) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have hlt : ((M - 1 : ℕ) : ℝ) < (M' : ℝ) := by exact_mod_cast (show M - 1 < M' by omega)
      nlinarith only [hlt, Real.pi_pos]
    have hden_pos : 0 < Real.cos (Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ))) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith only [show (0 : ℝ) ≤ Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ)) by positivity, Real.pi_pos], harg_lt⟩
    exact le_trans (ssrw_small_ball_upper n hM hMM') (div_le_div_of_nonneg_right hexp_ge (le_of_lt hden_pos))

/-! #### Elementary MVT Telescoping Bound & Disjoint-Block SSRW Independence -/

private theorem hasDerivAt_rpow_pos_ch {x p : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => u ^ p) (p * x ^ (p - 1)) x := by
  have hd : HasDerivAt (fun u : ℝ => Real.exp (p * Real.log u))
      (Real.exp (p * Real.log x) * (p * x⁻¹)) x :=
    ((Real.hasDerivAt_log (ne_of_gt hx)).const_mul p).exp
  have hval : Real.exp (p * Real.log x) * (p * x⁻¹) = p * x ^ (p - 1) := by
    rw [Real.rpow_sub hx, Real.rpow_one, Real.rpow_def_of_pos hx, mul_comm p (Real.log x), div_eq_mul_inv]
    ring
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun u hu => by
    dsimp only; rw [Real.rpow_def_of_pos hu, mul_comm])

/-- Elementary finite `p`-series tail bound via MVT on `x ↦ x ^ (-s)`:
for every `s > 0` and `2 ≤ r₁ ≤ r₂`, `∑_{r = r₁}^{r₂} r^{-(1 + s)} ≤ (1 / s) * (r₁ - 1)^{-s}`. -/
private theorem sum_rpow_neg_succ_le_ch {s : ℝ} (hs : 0 < s) {r₁ r₂ : ℕ} (hr₁ : 2 ≤ r₁) :
    ∑ r ∈ Finset.Icc r₁ r₂, (r : ℝ) ^ (-(1 + s)) ≤ (1 / s) * ((r₁ - 1 : ℕ) : ℝ) ^ (-s) := by
  have hstep : ∀ r : ℕ, 2 ≤ r →
      (r : ℝ) ^ (-(1 + s)) ≤ (1 / s) * (((r - 1 : ℕ) : ℝ) ^ (-s) - (r : ℝ) ^ (-s)) := by
    intro r hr
    have hr_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : ((r - 1 : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast (show r - 1 < r by omega)
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-s)) (Set.Icc ((r - 1 : ℕ) : ℝ) (r : ℝ)) :=
      fun x hx => (hasDerivAt_rpow_pos_ch (lt_of_lt_of_le hr_pos hx.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo ((r - 1 : ℕ) : ℝ) (r : ℝ),
        HasDerivAt (fun u : ℝ => u ^ (-s)) (-s * x ^ (-s - 1)) x :=
      fun x hx => hasDerivAt_rpow_pos_ch (lt_trans hr_pos hx.1)
    rcases exists_hasDerivAt_eq_slope (fun x => x ^ (-s)) (fun x => -s * x ^ (-s - 1)) hlt hcont hderiv with ⟨ξ, hξ, hslope⟩
    have hsub1 : (r : ℝ) - ((r - 1 : ℕ) : ℝ) = 1 := by
      have : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show r = (r - 1) + 1 by omega)
      linarith only [this]
    rw [hsub1, div_one] at hslope
    have hξ_pos : 0 < ξ := lt_trans hr_pos hξ.1
    have hpow_le : (r : ℝ) ^ (-(1 + s)) ≤ ξ ^ (-s - 1) := by
      rw [show -(1 + s) = -s - 1 by ring]
      have h1 : ξ ^ (1 + s) ≤ (r : ℝ) ^ (1 + s) :=
        Real.rpow_le_rpow (le_of_lt hξ_pos) (le_of_lt hξ.2) (by positivity)
      rw [show (-s - 1 : ℝ) = -(1 + s) by ring, Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hξ_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _) h1
    have heq : ((r - 1 : ℕ) : ℝ) ^ (-s) - (r : ℝ) ^ (-s) = s * ξ ^ (-s - 1) := by linarith only [hslope]
    rw [heq, one_div, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]
    exact hpow_le
  by_cases h12 : r₂ < r₁
  · rw [Finset.Icc_eq_empty_of_lt h12, Finset.sum_empty]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hle : ∑ r ∈ Finset.Icc r₁ r₂, (r : ℝ) ^ (-(1 + s)) ≤
        ∑ r ∈ Finset.Icc r₁ r₂, (1 / s) * (((r - 1 : ℕ) : ℝ) ^ (-s) - (r : ℝ) ^ (-s)) :=
      Finset.sum_le_sum fun r hr => hstep r (le_trans hr₁ (Finset.mem_Icc.mp hr).1)
    rw [← Finset.mul_sum] at hle
    have htele : ∀ n : ℕ, r₁ ≤ n →
        ∑ r ∈ Finset.Icc r₁ n, (((r - 1 : ℕ) : ℝ) ^ (-s) - (r : ℝ) ^ (-s)) =
          ((r₁ - 1 : ℕ) : ℝ) ^ (-s) - (n : ℝ) ^ (-s) := by
      intro n hn; induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
          have hI : Finset.Icc r₁ (n + 1) = insert (n + 1) (Finset.Icc r₁ n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : n + 1 ∉ Finset.Icc r₁ n := by simp
          rw [hI, Finset.sum_insert hnot, ih, show n + 1 - 1 = n by omega]; ring
    rw [htele r₂ (not_lt.mp h12)] at hle
    have hnn : 0 ≤ (r₂ : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmul := mul_le_mul_of_nonneg_left (show ((r₁ - 1 : ℕ) : ℝ) ^ (-s) - (r₂ : ℝ) ^ (-s) ≤ ((r₁ - 1 : ℕ) : ℝ) ^ (-s) by linarith only [hnn]) (by positivity : (0 : ℝ) ≤ 1 / s)
    linarith only [hle, hmul]

private theorem ssrwProb_proj_prefix_ch {m M : ℕ} (hmM : m ≤ M) (Q : (Fin m → Bool) → Prop) :
    ssrwProb m Q = ssrwProb M (fun w => Q (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmM
  simp_rw [← ssrwExp_indicator]
  rw [ssrwExp_split_add m r]
  congr 1; funext w₀
  have hfeq : (fun w₂ : Fin r → Bool =>
      @ite ℝ (Q (fun i => ((ssrwSplitEquiv m r).symm (w₀, w₂)) ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩))
        (Classical.propDecidable _) 1 0) =
      fun _ => @ite ℝ (Q w₀) (Classical.propDecidable _) 1 0 := by
    funext w₂
    have hproj : (fun i : Fin m => ((ssrwSplitEquiv m r).symm (w₀, w₂)) ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩) = w₀ := by
      funext i; simp [ssrwSplitEquiv, i.isLt]
    rw [hproj]
  rw [hfeq]; unfold ssrwExp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]

private theorem ssrwProb_finset_exists_le_sum_ch {ι : Type*} {N : ℕ} (S : Finset ι)
    (E : ι → (Fin N → Bool) → Prop) :
    ssrwProb N (fun w => ∃ i ∈ S, E i w) ≤ ∑ i ∈ S, ssrwProb N (E i) := by
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
      unfold ssrwProb; simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 : ssrwProb N (fun w => ∃ i ∈ insert a s, E i w) ≤
          ssrwProb N (E a) + ssrwProb N (fun w => ∃ i ∈ s, E i w) := by
        refine le_trans (ssrwProb_mono N ?_) (ssrwProb_union_le N _ _)
        intro w ⟨i, hi, hEi⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact Or.inl hEi
        · exact Or.inr ⟨i, his, hEi⟩
      linarith only [h1, ih]

private theorem mono_le_of_step_ch {t : ℕ → ℕ} {K : ℕ} (h : ∀ s < K, t s ≤ t (s + 1))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ K) : t a ≤ t b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact le_trans (ih (by omega)) (h b (by omega))

/-- Exact independence of disjoint coordinate blocks on `Fin m → Bool`:
if `t : ℕ → ℕ` is nondecreasing with `t K ≤ m` and `E s` depends on the block `[t s, t (s + 1))`,
then `P(∀ s < K, E s (block_s w)) = ∏_{s < K} P(E s)`. -/
private theorem ssrwProb_disjoint_blocks_ch :
    ∀ (K m : ℕ) (t : ℕ → ℕ) (hinc : ∀ s < K, t s ≤ t (s + 1)) (hle : t K ≤ m)
      (E : ∀ s : ℕ, (Fin (t (s + 1) - t s) → Bool) → Prop),
        ssrwProb m (fun w => ∀ s (hs : s < K),
          E s (fun i => w ⟨t s + i.val, by
            have := i.isLt
            have h1 : t (s + 1) ≤ t K := mono_le_of_step_ch hinc (by omega) le_rfl
            omega⟩)) =
        ∏ s ∈ Finset.range K, ssrwProb (t (s + 1) - t s) (E s) := by
  intro K; induction K with
  | zero =>
      intro m t hinc hle E
      simp only [Finset.range_zero, Finset.prod_empty]
      rw [ssrwProb_congr m (fun _ => iff_true_intro fun s hs => by omega)]
      unfold ssrwProb
      rw [Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  | succ K ih =>
      intro m t hinc hle E
      have htK_le_K1 : t K ≤ t (K + 1) := hinc K (by omega)
      have htK_le_m : t K ≤ m := le_trans htK_le_K1 hle
      have hinc' : ∀ s < K, t s ≤ t (s + 1) := fun s hs => hinc s (by omega)
      have hmono_le : ∀ {s : ℕ}, s < K → t (s + 1) ≤ t K :=
        fun hs => mono_le_of_step_ch hinc' (by omega) le_rfl
      -- Project from `m` down to `t (K + 1)` first via `ssrwProb_proj_prefix_ch`!
      rw [Finset.prod_range_succ, ← ih (t K) t hinc' le_rfl E]
      set L := t (K + 1) - t K
      have htK1 : t (K + 1) = t K + L := by omega
      have hproj : ssrwProb m (fun w => ∀ s (hs : s < K + 1),
            E s (fun i => w ⟨t s + i.val, by have := i.isLt; have := mono_le_of_step_ch hinc (by omega : s + 1 ≤ K + 1) le_rfl; omega⟩)) =
          ssrwProb (t K + L) (fun w =>
            (∀ s (hs : s < K), E s (fun i => w ⟨t s + i.val, by have := i.isLt; have := hmono_le hs; omega⟩)) ∧
            E K (fun i => w ⟨t K + i.val, by have := i.isLt; omega⟩)) := by
        rw [ssrwProb_proj_prefix_ch (show t K + L ≤ m by omega)]
        apply ssrwProb_congr; intro w; constructor
        · intro hall
          refine ⟨fun s hs => hall s (by omega), hall K (by omega)⟩
        · rintro ⟨hpre, hlast⟩ s hs
          by_cases h : s = K
          · subst h; exact hlast
          · exact hpre s (by omega)
      rw [hproj]
      simp_rw [← ssrwExp_indicator]
      rw [ssrwExp_split_add (t K) L]
      have hinner : ∀ w₁ : Fin (t K) → Bool,
          ssrwExp L (fun w₂ =>
            @ite ℝ ((∀ s (hs : s < K), E s (fun i => ((ssrwSplitEquiv (t K) L).symm (w₁, w₂)) ⟨t s + i.val, by have := i.isLt; have := hmono_le hs; omega⟩)) ∧
              E K (fun i => ((ssrwSplitEquiv (t K) L).symm (w₁, w₂)) ⟨t K + i.val, by have := i.isLt; omega⟩))
              (Classical.propDecidable _) 1 0) =
          (@ite ℝ (∀ s (hs : s < K), E s (fun i => w₁ ⟨t s + i.val, by have := i.isLt; have := hmono_le hs; omega⟩))
            (Classical.propDecidable _) 1 0) *
          ssrwExp L (fun w₂ => @ite ℝ (E K w₂) (Classical.propDecidable _) 1 0) := by
        intro w₁
        have hproj1 : ∀ s (hs : s < K) (w₂ : Fin L → Bool),
            (fun i : Fin (t (s + 1) - t s) => ((ssrwSplitEquiv (t K) L).symm (w₁, w₂)) ⟨t s + i.val, by have := i.isLt; have := hmono_le hs; omega⟩) =
            (fun i => w₁ ⟨t s + i.val, by have := i.isLt; have := hmono_le hs; omega⟩) := by
          intro s hs w₂; funext i
          have hlt : t s + i.val < t K := by have := i.isLt; have := hmono_le hs; omega
          simp [ssrwSplitEquiv, hlt]
        have hproj2 : ∀ w₂ : Fin L → Bool,
            (fun i : Fin L => ((ssrwSplitEquiv (t K) L).symm (w₁, w₂)) ⟨t K + i.val, by have := i.isLt; omega⟩) = w₂ := by
          intro w₂; funext i
          have hnot : ¬ t K + i.val < t K := by omega
          simp [ssrwSplitEquiv, hnot]
        unfold ssrwExp; rw [← mul_div_assoc, Finset.mul_sum]; congr 1
        apply Finset.sum_congr rfl; intro w₂ _
        have hiff : ((∀ (s : ℕ) (hs : s < K), E s (fun i => ((ssrwSplitEquiv (t K) L).symm (w₁, w₂)) ⟨t s + i.val, by have := i.isLt; have := hmono_le hs; omega⟩)) ∧
            E K (fun i => ((ssrwSplitEquiv (t K) L).symm (w₁, w₂)) ⟨t K + i.val, by have := i.isLt; omega⟩)) ↔
            ((∀ (s : ℕ) (hs : s < K), E s (fun i => w₁ ⟨t s + i.val, by have := i.isLt; have := hmono_le hs; omega⟩)) ∧ E K w₂) := by
          constructor
          · rintro ⟨h1, h2⟩; refine ⟨fun s hs => ?_, ?_⟩
            · have := h1 s hs; rwa [hproj1 s hs w₂] at this
            · rwa [hproj2 w₂] at h2
          · rintro ⟨h1, h2⟩; refine ⟨fun s hs => ?_, ?_⟩
            · rw [hproj1 s hs w₂]; exact h1 s hs
            · rw [hproj2 w₂]; exact h2
        simp only [hiff]
        by_cases hp1 : ∀ s (hs : s < K), E s (fun i => w₁ ⟨t s + i.val, by have := i.isLt; have := hmono_le hs; omega⟩)
        · have hp1t : (∀ s (hs : s < K), E s (fun i => w₁ ⟨t s + i.val, by have := i.isLt; have := hmono_le hs; omega⟩)) ↔ True := iff_true_intro hp1
          by_cases hp2 : E K w₂
          · have hp2t : E K w₂ ↔ True := iff_true_intro hp2
            simp only [hp1t, hp2t, and_self, ↓reduceIte, mul_one]
          · have hp2f : E K w₂ ↔ False := iff_false_intro hp2
            simp only [hp1t, hp2f, and_false, ↓reduceIte, mul_zero]
        · have hp1f : (∀ s (hs : s < K), E s (fun i => w₁ ⟨t s + i.val, by have := i.isLt; have := hmono_le hs; omega⟩)) ↔ False := iff_false_intro hp1
          simp only [hp1f, false_and, ↓reduceIte, zero_mul]
      simp_rw [hinner]
      unfold ssrwExp; rw [← Finset.sum_mul, div_mul_eq_mul_div, ← mul_div_assoc]

private theorem ssrw_chung_lower_term_ch {j M r : ℕ} {α δ θ C_cos B : ℝ}
    (hα_pos : 0 < α) (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 4) (hθ_gt1 : 1 < θ)
    (hpoly_margin : (1 + δ / 2) * (θ * α ^ 2) ≤ (1 - δ / 16) ^ 2 * (1 - δ) ^ 2)
    (hCcos : C_cos = 1 / Real.cos (Real.pi * (1 - δ / 2) / 2))
    (hr_pos : 0 < r) (hj16 : 16 ≤ j)
    (hθr_ge16 : (16 : ℝ) + 1 ≤ θ ^ r) (hθr_geδ : 16 / δ + 1 ≤ θ ^ r)
    (hsub1 : θ ^ r - 1 ≤ (j : ℝ)) (hlog2 : 2 * Real.log 2 / Real.log θ ≤ (r : ℝ))
    (hB_ge : 16 / δ ≤ B)
    (hB_sq : B ^ 2 = (Real.pi ^ 2 / 8) * (α ^ 2 * θ * θ ^ r / Real.log (Real.log (j : ℝ))))
    (hM_def : M = ⌊B⌋₊ + 1) :
    ssrwProb j (fun w => ∀ i ≤ j, |ssrwPos i w| < (M : ℤ)) ≤
      C_cos * (Real.log θ / 2) ^ (-(1 + δ / 2)) * (r : ℝ) ^ (-(1 + δ / 2)) := by
  have hθr_pos : 0 < θ ^ r := pow_pos (by linarith only [hθ_gt1]) r
  have hlogθ : 0 < Real.log θ := Real.log_pos hθ_gt1
  have hll_pos : 0 < Real.log (Real.log (j : ℝ)) := log_log_pos_of_ge_sixteen_ch (by exact_mod_cast hj16)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB_ge
  have hM_ge1 : 1 ≤ M := by omega
  have hM_gt_B : B < (M : ℝ) := by rw [hM_def]; push_cast; exact Nat.lt_floor_add_one B
  have hM_le_B1 : (M : ℝ) ≤ B + 1 := by rw [hM_def]; push_cast; linarith [Nat.floor_le (le_of_lt hB_pos)]
  set M' : ℕ := ⌈(M : ℝ) / (1 - δ / 2)⌉₊ + 1
  have h1d2_pos : 0 < 1 - δ / 2 := by linarith only [hδ_lt]
  have h1d_pos : 0 < 1 - δ := by linarith only [hδ_lt]
  have hM'_ge_div : (M : ℝ) / (1 - δ / 2) ≤ (M' : ℝ) := by
    dsimp only [M']; push_cast; linarith [Nat.le_ceil ((M : ℝ) / (1 - δ / 2))]
  have hM'_gt_M : M < M' := by
    have hlt : (M : ℝ) < (M : ℝ) / (1 - δ / 2) := by
      rw [lt_div_iff₀ h1d2_pos]; nlinarith only [hδ_pos, (Nat.cast_pos.mpr hM_ge1 : (0 : ℝ) < (M : ℝ))]
    exact_mod_cast (lt_of_lt_of_le hlt hM'_ge_div)
  have hM'_gt_64 : (64 : ℝ) < (M' : ℝ) := by
    have h1 : (64 : ℝ) < 16 / δ := by rw [lt_div_iff₀ hδ_pos]; linarith only [hδ_lt]
    have h2 : (M : ℝ) < (M' : ℝ) := Nat.cast_lt.mpr hM'_gt_M
    linarith only [h1, hB_ge, hM_gt_B, h2]
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := by linarith only [hM'_gt_64]
  have hpi_le1 : Real.pi / (2 * (M' : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.pi_lt_four, hM'_gt_64]
  have hM'_le_B : (M' : ℝ) ≤ B / (1 - δ) := by
    have hceil : (M' : ℝ) ≤ (M : ℝ) / (1 - δ / 2) + 2 := by
      dsimp only [M']; push_cast; linarith [Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg M) (le_of_lt h1d2_pos))]
    have hdiv1 : (M : ℝ) / (1 - δ / 2) ≤ (B + 1) / (1 - δ / 2) :=
      div_le_div_of_nonneg_right hM_le_B1 (le_of_lt h1d2_pos)
    have h4 : 1 / (1 - δ / 2) + 2 ≤ 4 := by
      have : 1 / (1 - δ / 2) ≤ 2 := by rw [div_le_iff₀ h1d2_pos]; linarith only [hδ_lt]
      linarith only [this]
    have hstep1 : (M' : ℝ) ≤ B / (1 - δ / 2) + 4 := by
      have : (B + 1) / (1 - δ / 2) = B / (1 - δ / 2) + 1 / (1 - δ / 2) := by ring
      linarith only [hceil, hdiv1, h4, this]
    have hstep2 : (4 : ℝ) ≤ (δ / 4) * B := by
      have := (div_le_iff₀ hδ_pos).mp hB_ge; linarith only [this]
    have hstep3 : 1 / (1 - δ / 2) + δ / 4 ≤ 1 / (1 - δ) := by
      have h1 : (1 - δ) + (δ / 4) * (1 - δ / 2) * (1 - δ) ≤ 1 - δ / 2 := by
        nlinarith only [hδ_pos, hδ_lt, sq_nonneg δ]
      have hprod : 0 < (1 - δ / 2) * (1 - δ) := mul_pos h1d2_pos h1d_pos
      have heq : (1 / (1 - δ / 2) + δ / 4) * ((1 - δ / 2) * (1 - δ)) =
          (1 - δ) + (δ / 4) * (1 - δ / 2) * (1 - δ) := by
        have h1d2_ne : 1 - δ / 2 ≠ 0 := ne_of_gt h1d2_pos
        calc (1 / (1 - δ / 2) + δ / 4) * ((1 - δ / 2) * (1 - δ))
            = (1 / (1 - δ / 2) * (1 - δ / 2)) * (1 - δ) + (δ / 4) * (1 - δ / 2) * (1 - δ) := by ring
          _ = (1 - δ) + (δ / 4) * (1 - δ / 2) * (1 - δ) := by rw [one_div_mul_cancel h1d2_ne, one_mul]
      have heq2 : (1 / (1 - δ)) * ((1 - δ / 2) * (1 - δ)) = 1 - δ / 2 := by
        field_simp [ne_of_gt h1d_pos]
      nlinarith only [h1, hprod, heq, heq2]
    have hmul := mul_le_mul_of_nonneg_right hstep3 (le_of_lt hB_pos)
    linarith only [hstep1, hstep2, hmul,
      show (1 / (1 - δ / 2) + δ / 4) * B = B / (1 - δ / 2) + (δ / 4) * B by ring,
      show (1 / (1 - δ)) * B = B / (1 - δ) by ring]
  have hcos_den_pos : 0 < Real.cos (Real.pi * (1 - δ / 2) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith only [Real.pi_pos, hδ_lt], by nlinarith only [Real.pi_pos, hδ_pos]⟩
  have hcos_ge : Real.cos (Real.pi * (1 - δ / 2) / 2) ≤
      Real.cos (Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ))) := by
    have harg_le : Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ)) ≤ Real.pi * (1 - δ / 2) / 2 := by
      have hnum : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      have hratio : ((M - 1 : ℕ) : ℝ) / (M' : ℝ) ≤ 1 - δ / 2 := by
        rw [div_le_iff₀ hM'_pos]
        have h1 := (div_le_iff₀ h1d2_pos).mp hM'_ge_div
        linarith only [hnum, h1]
      have heq1 : Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ)) =
          (Real.pi / 2) * (((M - 1 : ℕ) : ℝ) / (M' : ℝ)) := by ring
      have heq2 : Real.pi * (1 - δ / 2) / 2 = (Real.pi / 2) * (1 - δ / 2) := by ring
      rw [heq1, heq2]; exact mul_le_mul_of_nonneg_left hratio (by positivity)
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, le_trans harg_le (by nlinarith only [Real.pi_pos, hδ_pos])⟩
      ⟨by nlinarith only [Real.pi_pos, hδ_lt], by nlinarith only [Real.pi_pos, hδ_pos]⟩
      harg_le
  have hsb := ssrw_small_ball_exp_bounds.2 j hM_ge1 hM'_gt_M hpi_le1
  have hexp_le : -(Real.pi ^ 2 / 8) * ((j : ℝ) / (M' : ℝ) ^ 2) *
        (1 - Real.pi ^ 2 / (48 * (M' : ℝ) ^ 2)) ≤
      -(1 + δ / 2) * Real.log (Real.log (j : ℝ)) := by
    have hj_ratio : 1 - δ / 16 ≤ (j : ℝ) / θ ^ r := by
      rw [le_div_iff₀ hθr_pos]
      have h1 : 1 ≤ (δ / 16) * θ ^ r := by
        have := (div_le_iff₀ hδ_pos).mp (show 16 / δ ≤ θ ^ r by linarith only [hθr_geδ])
        linarith only [this]
      linarith only [hsub1, h1]
    have hcorr : 1 - δ / 16 ≤ 1 - Real.pi ^ 2 / (48 * (M' : ℝ) ^ 2) := by
      have h1 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
      have h2 : (16 / δ) < (M' : ℝ) := by
        have : (M : ℝ) < (M' : ℝ) := Nat.cast_lt.mpr hM'_gt_M
        linarith only [hB_ge, hM_gt_B, this]
      have h3 : (48 : ℝ) * (M' : ℝ) ^ 2 ≥ 16 * (16 / δ) := by nlinarith only [h2, hM'_gt_64, hδ_pos]
      have h4 : Real.pi ^ 2 / (48 * (M' : ℝ) ^ 2) ≤ δ / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
        have h5 : (16 : ℝ) ≤ (48 * (M' : ℝ) ^ 2) * (δ / 16) := by
          have h6 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ δ / 16 by positivity)
          have h7 : 16 * (16 / δ) * (δ / 16) = 16 := by field_simp [ne_of_gt hδ_pos]
          linarith only [h6, h7]
        nlinarith only [h1, h5]
      linarith only [h4]
    have hmain_ge : ((1 - δ) ^ 2 / (θ * α ^ 2)) * ((j : ℝ) / θ ^ r) * Real.log (Real.log (j : ℝ)) ≤
        (Real.pi ^ 2 / 8) * ((j : ℝ) / (M' : ℝ) ^ 2) := by
      have hM'_sq : (M' : ℝ) ^ 2 ≤ B ^ 2 / (1 - δ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (le_of_lt hM'_pos) hM'_le_B 2
        rwa [div_pow] at h1
      have hdiv_ge : (1 - δ) ^ 2 / B ^ 2 ≤ 1 / (M' : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hB_pos) (sq_pos_of_pos hM'_pos), one_mul]
        linarith only [(le_div_iff₀ (sq_pos_of_pos h1d_pos)).mp hM'_sq]
      have hmul := mul_le_mul_of_nonneg_left hdiv_ge (show (0 : ℝ) ≤ (Real.pi ^ 2 / 8) * (j : ℝ) by positivity)
      have hLHS : (Real.pi ^ 2 / 8) * (j : ℝ) * ((1 - δ) ^ 2 / B ^ 2) =
          ((1 - δ) ^ 2 / (θ * α ^ 2)) * ((j : ℝ) / θ ^ r) * Real.log (Real.log (j : ℝ)) := by
        rw [hB_sq]; field_simp [ne_of_gt Real.pi_pos, ne_of_gt hα_pos, ne_of_gt hθr_pos, ne_of_gt hll_pos, show θ ≠ 0 by linarith]
      have hRHS : (Real.pi ^ 2 / 8) * (j : ℝ) * (1 / (M' : ℝ) ^ 2) =
          (Real.pi ^ 2 / 8) * ((j : ℝ) / (M' : ℝ) ^ 2) := by ring
      linarith only [hmul, hLHS, hRHS]
    have hprod1 : (1 + δ / 2) * Real.log (Real.log (j : ℝ)) ≤
        ((1 - δ / 16) ^ 2 * ((1 - δ) ^ 2 / (θ * α ^ 2))) * Real.log (Real.log (j : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hll_pos)
      have h1 : 1 + δ / 2 ≤ (1 - δ / 16) ^ 2 * (1 - δ) ^ 2 / (θ * α ^ 2) :=
        (le_div_iff₀ (by positivity)).mpr hpoly_margin
      linarith only [h1, show (1 - δ / 16) ^ 2 * (1 - δ) ^ 2 / (θ * α ^ 2) =
        (1 - δ / 16) ^ 2 * ((1 - δ) ^ 2 / (θ * α ^ 2)) by ring]
    have hprod2 : (1 - δ / 16) ^ 2 * ((1 - δ) ^ 2 / (θ * α ^ 2)) * Real.log (Real.log (j : ℝ)) ≤
        ((1 - δ) ^ 2 / (θ * α ^ 2)) * ((j : ℝ) / θ ^ r) * Real.log (Real.log (j : ℝ)) *
          (1 - Real.pi ^ 2 / (48 * (M' : ℝ) ^ 2)) := by
      have hmul := mul_le_mul hj_ratio hcorr (by linarith only [hδ_lt]) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_left hmul
        (show (0 : ℝ) ≤ ((1 - δ) ^ 2 / (θ * α ^ 2)) * Real.log (Real.log (j : ℝ)) by positivity)
      linarith only [hmul2]
    have hprod3 := mul_le_mul_of_nonneg_right hmain_ge
      (by linarith only [hcorr, hδ_lt] : (0 : ℝ) ≤ 1 - Real.pi ^ 2 / (48 * (M' : ℝ) ^ 2))
    linarith only [hprod1, hprod2, hprod3]
  have hll_ge : Real.log ((r : ℝ) * (Real.log θ / 2)) ≤ Real.log (Real.log (j : ℝ)) := by
    have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    have hj_half : θ ^ r / 2 ≤ (j : ℝ) := by linarith only [hsub1, hθr_ge16]
    have hlog_j : (r : ℝ) * (Real.log θ / 2) ≤ Real.log (j : ℝ) := by
      have h1 : Real.log (θ ^ r / 2) ≤ Real.log (j : ℝ) :=
        Real.log_le_log (by positivity) hj_half
      rw [Real.log_div (ne_of_gt hθr_pos) two_ne_zero, Real.log_pow] at h1
      have h2 : 2 * Real.log 2 ≤ (r : ℝ) * Real.log θ := (div_le_iff₀ hlogθ).mp hlog2
      linarith only [h1, h2]
    exact Real.log_le_log (by positivity) hlog_j
  have hexp_r : Real.exp (-(1 + δ / 2) * Real.log (Real.log (j : ℝ))) ≤
      (Real.log θ / 2) ^ (-(1 + δ / 2)) * (r : ℝ) ^ (-(1 + δ / 2)) := by
    have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    have h1 : Real.exp (-(1 + δ / 2) * Real.log (Real.log (j : ℝ))) ≤
        Real.exp (-(1 + δ / 2) * Real.log ((r : ℝ) * (Real.log θ / 2))) :=
      Real.exp_le_exp.mpr (by nlinarith only [hll_ge, hδ_pos])
    have h2 : Real.exp (-(1 + δ / 2) * Real.log ((r : ℝ) * (Real.log θ / 2))) =
        ((r : ℝ) * (Real.log θ / 2)) ^ (-(1 + δ / 2)) := by
      rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    rw [h2, Real.mul_rpow (le_of_lt hr_posR) (by positivity)] at h1
    linarith only [h1]
  have hnum_le : Real.exp (-(Real.pi ^ 2 / 8) * ((j : ℝ) / (M' : ℝ) ^ 2) *
        (1 - Real.pi ^ 2 / (48 * (M' : ℝ) ^ 2))) ≤
      (Real.log θ / 2) ^ (-(1 + δ / 2)) * (r : ℝ) ^ (-(1 + δ / 2)) :=
    le_trans (Real.exp_le_exp.mpr hexp_le) hexp_r
  have hdiv_le : Real.exp (-(Real.pi ^ 2 / 8) * ((j : ℝ) / (M' : ℝ) ^ 2) *
        (1 - Real.pi ^ 2 / (48 * (M' : ℝ) ^ 2))) /
        Real.cos (Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ))) ≤
      ((Real.log θ / 2) ^ (-(1 + δ / 2)) * (r : ℝ) ^ (-(1 + δ / 2))) /
        Real.cos (Real.pi * (1 - δ / 2) / 2) :=
    div_le_div₀ (by positivity) hnum_le hcos_den_pos hcos_ge
  have heq_rhs : ((Real.log θ / 2) ^ (-(1 + δ / 2)) * (r : ℝ) ^ (-(1 + δ / 2))) /
        Real.cos (Real.pi * (1 - δ / 2) / 2) =
      C_cos * (Real.log θ / 2) ^ (-(1 + δ / 2)) * (r : ℝ) ^ (-(1 + δ / 2)) := by
    rw [hCcos]; ring
  linarith only [hsb, hdiv_le, heq_rhs]

/-- **Theorem 1.5 (`ssrw_chung_lil_lower`) — Uniform SSRW Chung's Other LIL Lower Bound (`liminf ≥ π / √8`)**:
For every `ε > 0` and `γ > 0`, there exists `m_min ≥ 16` such that for ALL `m₁ ≥ m_min` and ALL `m ≥ m₁`:
`ssrwProb m (∃ j ∈ Icc m₁ m, ∀ i ≤ j, |W_i| ≤ (π / √8 - ε) √(j / log log j)) ≤ γ`. -/
theorem ssrw_chung_lil_lower {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ m_min : ℕ, 16 ≤ m_min ∧ ∀ {m₁ m : ℕ}, m_min ≤ m₁ → m₁ ≤ m →
      ssrwProb m (fun w =>
        ∃ j ∈ Finset.Icc m₁ m, ∀ i ≤ j, |(ssrwPos i w : ℝ)| ≤ (Real.pi / Real.sqrt 8 - ε) * chungScale j) ≤ γ := by
  set c_star : ℝ := Real.pi / Real.sqrt 8
  have hcstar_pos : 0 < c_star := by dsimp only [c_star]; positivity
  by_cases hneg : c_star - ε ≤ 0
  · -- When `c_star - ε ≤ 0`, `|W_1| = 1 > 0 ≥ (c_star - ε) * chungScale j` for EVERY walk!
    refine ⟨16, le_rfl, fun {m₁ m} hm₁ h1m => ?_⟩
    have h0 : ssrwProb m (fun w =>
        ∃ j ∈ Finset.Icc m₁ m, ∀ i ≤ j, |(ssrwPos i w : ℝ)| ≤ (c_star - ε) * chungScale j) = 0 := by
      have hemp : ∀ (w : Fin m → Bool),
          ¬ (∃ j ∈ Finset.Icc m₁ m, ∀ i ≤ j, |(ssrwPos i w : ℝ)| ≤ (c_star - ε) * chungScale j) := by
        rintro w ⟨j, hj, hall⟩
        have hj16 : 16 ≤ j := le_trans hm₁ (Finset.mem_Icc.mp hj).1
        have h1 := hall 1 (by omega)
        have hw1 : |(ssrwPos 1 w : ℝ)| = 1 := by
          rw [ssrwPos_succ (by omega : 0 < m), ssrwPos_zero, zero_add]
          cases w ⟨0, by omega⟩ <;> simp [ssrwStep]
        have hsc := chungScale_pos_of_ge_sixteen_ch hj16
        nlinarith only [h1, hw1, hneg, hsc]
      rw [ssrwProb_congr m (fun w => iff_false_intro (hemp w))]
      unfold ssrwProb; simp
    linarith only [h0, hγ]
  · have hclo_pos : 0 < c_star - ε := not_le.mp hneg
    set α : ℝ := (c_star - ε) / c_star
    have hα_pos : 0 < α := div_pos hclo_pos hcstar_pos
    have hα_lt1 : α < 1 := (div_lt_one hcstar_pos).mpr (by linarith only [hε])
    set δ : ℝ := (1 - α) / 4
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith only [hα_lt1]
    have hδ_lt : δ < 1 / 4 := by dsimp only [δ]; linarith only [hα_pos]
    set θ : ℝ := 1 + δ
    have hθ_gt1 : 1 < θ := by dsimp only [θ]; linarith only [hδ_pos]
    have hlogθ : 0 < Real.log θ := Real.log_pos hθ_gt1
    -- Key polynomial inequality: `(1 + δ / 2) * (θ * α ^ 2) ≤ (1 - δ / 16) ^ 2 * (1 - δ) ^ 2`!
    have hpoly_margin : (1 + δ / 2) * (θ * α ^ 2) ≤ (1 - δ / 16) ^ 2 * (1 - δ) ^ 2 := by
      have hα_eq : α = 1 - 4 * δ := by dsimp only [δ]; ring
      have h1 : (1 + δ / 2) * θ * α ≤ (1 - δ) ^ 2 := by
        dsimp only [θ]; rw [hα_eq]; nlinarith only [hδ_pos, hδ_lt, sq_nonneg δ]
      have h2 : α ≤ (1 - δ / 16) ^ 2 := by
        rw [hα_eq]; nlinarith only [hδ_pos, sq_nonneg δ]
      have hmul := mul_le_mul h1 h2 (le_of_lt hα_pos) (sq_nonneg (1 - δ))
      linarith only [hmul]
    -- Fixed positive denominator `cos(π (1 - δ / 2) / 2)`!
    have hcos_den_pos : 0 < Real.cos (Real.pi * (1 - δ / 2) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hδ_lt], by nlinarith [Real.pi_pos, hδ_pos]⟩
    set C_cos : ℝ := 1 / Real.cos (Real.pi * (1 - δ / 2) / 2)
    have hCcos_pos : 0 < C_cos := by dsimp only [C_cos]; positivity
    set C_pre : ℝ := C_cos * (Real.log θ / 2) ^ (-(1 + δ / 2)) * (2 / δ)
    have hCpre_pos : 0 < C_pre := by
      dsimp only [C_pre]; exact mul_pos (mul_pos hCcos_pos (Real.rpow_pos_of_pos (by positivity) _)) (by positivity)
    -- Threshold `J_thr` where `(c_star - ε) * chungScale j ≥ 16 / δ`.
    have ⟨J_thr, hJ_thr⟩ := (Filter.tendsto_atTop_atTop.mp chungScale_tendsto_atTop_ch) ((16 / δ) / (c_star - ε))
    -- Choose `r_min ≥ 2` large enough for all asymptotic inequalities and the telescoping tail `≤ γ`.
    have ⟨r_pow, hr_pow⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hθ_gt1))
      (max 16 (max (J_thr : ℝ) (16 / δ)) + 1)
    set r_min : ℕ := max 2 (max r_pow (max (⌈2 * Real.log 2 / Real.log θ⌉₊ + 1)
      (⌈(C_pre / γ) ^ (2 / δ)⌉₊ + 2)))
    have hr_min_ge2 : 2 ≤ r_min := le_max_left _ _
    have hr_min_pow : r_pow ≤ r_min := le_trans (le_max_left _ _) (le_max_right _ _)
    have hr_min_log2 : 2 * Real.log 2 / Real.log θ ≤ (r_min : ℝ) := by
      have h1 : ⌈2 * Real.log 2 / Real.log θ⌉₊ ≤ r_min :=
        le_trans (by omega : ⌈2 * Real.log 2 / Real.log θ⌉₊ ≤ ⌈2 * Real.log 2 / Real.log θ⌉₊ + 1)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
    have hr_min_tail : C_pre * ((r_min - 1 : ℕ) : ℝ) ^ (-(δ / 2)) ≤ γ := by
      have h1 : ⌈(C_pre / γ) ^ (2 / δ)⌉₊ + 2 ≤ r_min :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have h2 : (C_pre / γ) ^ (2 / δ) ≤ ((r_min - 1 : ℕ) : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
      have hr1_pos : (0 : ℝ) < ((r_min - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h3 : (((C_pre / γ) ^ (2 / δ)) ^ (δ / 2)) ≤ ((r_min - 1 : ℕ) : ℝ) ^ (δ / 2) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h2 (by positivity)
      rw [← Real.rpow_mul (by positivity), show (2 / δ) * (δ / 2) = 1 by field_simp [ne_of_gt hδ_pos],
        Real.rpow_one] at h3
      rw [Real.rpow_neg (le_of_lt hr1_pos), ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hr1_pos _)]
      have h4 := (div_le_iff₀ hγ).mp h3
      linarith only [h4]
    -- Choose `m_min := max 16 (⌈θ ^ r_min⌉₊ + 1)`.
    refine ⟨max 16 (⌈θ ^ r_min⌉₊ + 1), le_max_left _ _, fun {m₁ m} hm₁ h1m => ?_⟩
    have hm₁_ge16 : 16 ≤ m₁ := le_trans (le_max_left _ _) hm₁
    have hm₁_pow : θ ^ r_min ≤ (m₁ : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have := le_trans (le_max_right _ _) hm₁; omega))
    set R_max : ℕ := ⌊Real.log (m : ℝ) / Real.log θ⌋₊
    let jr : ℕ → ℕ := fun r => ⌊θ ^ r⌋₊
    let Br : ℕ → ℝ := fun r => (c_star - ε) * Real.sqrt (θ * θ ^ r / Real.log (Real.log (jr r : ℝ)))
    let Mr : ℕ → ℕ := fun r => ⌊Br r⌋₊ + 1
    -- Cover the bad event by the union over `r ∈ Icc r_min R_max` of `∀ i ≤ jr r, |W_i| < Mr r`!
    have hcover : ssrwProb m (fun w =>
          ∃ j ∈ Finset.Icc m₁ m, ∀ i ≤ j, |(ssrwPos i w : ℝ)| ≤ (c_star - ε) * chungScale j) ≤
        ssrwProb m (fun w =>
          ∃ r ∈ Finset.Icc r_min R_max, ∀ i ≤ jr r, |ssrwPos i w| < (Mr r : ℤ)) := by
      apply ssrwProb_mono m
      rintro w ⟨j, hj, hall⟩
      have hj_lo : m₁ ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_hi : j ≤ m := (Finset.mem_Icc.mp hj).2
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      set r : ℕ := ⌊Real.log (j : ℝ) / Real.log θ⌋₊
      have hr_ge : r_min ≤ r := by
        apply Nat.le_floor
        rw [le_div_iff₀ hlogθ]
        have h1 : Real.log (θ ^ r_min) ≤ Real.log (j : ℝ) :=
          Real.log_le_log (pow_pos (by linarith) _) (le_trans hm₁_pow (Nat.cast_le.mpr hj_lo))
        rwa [Real.log_pow] at h1
      have hr_le : r ≤ R_max := by
        apply Nat.floor_mono
        exact div_le_div_of_nonneg_right (Real.log_le_log hj_pos (Nat.cast_le.mpr hj_hi)) (le_of_lt hlogθ)
      have hθr_le_j : θ ^ r ≤ (j : ℝ) := by
        have h1 : (r : ℝ) ≤ Real.log (j : ℝ) / Real.log θ :=
          Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ j by omega))) (le_of_lt hlogθ))
        have h2 : Real.log (θ ^ r) ≤ Real.log (j : ℝ) := by
          rw [Real.log_pow]; exact (le_div_iff₀ hlogθ).mp h1
        exact (Real.log_le_log_iff (pow_pos (by linarith) _) hj_pos).mp h2
      have hj_lt_θr1 : (j : ℝ) < θ * θ ^ r := by
        have h1 : Real.log (j : ℝ) / Real.log θ < (r : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : Real.log (j : ℝ) < Real.log (θ ^ (r + 1)) := by
          rw [Real.log_pow, Nat.cast_add, Nat.cast_one]; exact (div_lt_iff₀ hlogθ).mp h1
        have h3 := (Real.log_lt_log_iff hj_pos (pow_pos (by linarith) _)).mp h2
        rwa [pow_succ'] at h3
      have hjr_le_j : jr r ≤ j := Nat.floor_le_of_le hθr_le_j
      have hθr_big : max 16 (max (J_thr : ℝ) (16 / δ)) + 1 ≤ θ ^ r := hr_pow r (le_trans hr_min_pow hr_ge)
      have hjr_ge16 : 16 ≤ jr r := by
        have h1 : (16 : ℝ) ≤ θ ^ r := by linarith [le_max_left (16 : ℝ) (max (J_thr : ℝ) (16 / δ)), hθr_big]
        exact Nat.le_floor h1
      have hll_pos : 0 < Real.log (Real.log (jr r : ℝ)) := log_log_pos_of_ge_sixteen_ch (by exact_mod_cast hjr_ge16)
      have hll_le : Real.log (Real.log (jr r : ℝ)) ≤ Real.log (Real.log (j : ℝ)) := by
        apply Real.log_le_log
        · exact Real.log_pos (by exact_mod_cast (show 1 < jr r by omega))
        · exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hjr_le_j)
      have hsc_le : chungScale j ≤ Real.sqrt (θ * θ ^ r / Real.log (Real.log (jr r : ℝ))) := by
        unfold chungScale
        apply Real.sqrt_le_sqrt
        exact div_le_div₀ (by positivity) (le_of_lt hj_lt_θr1) hll_pos hll_le
      refine ⟨r, Finset.mem_Icc.mpr ⟨hr_ge, hr_le⟩, fun i hi => ?_⟩
      have hwi := hall i (le_trans hi hjr_le_j)
      have hlt : |(ssrwPos i w : ℝ)| < (Mr r : ℝ) := by
        have hB : |(ssrwPos i w : ℝ)| ≤ Br r :=
          le_trans hwi (mul_le_mul_of_nonneg_left hsc_le (le_of_lt hclo_pos))
        have hM : Br r < (Mr r : ℝ) := by dsimp only [Mr]; push_cast; exact Nat.lt_floor_add_one (Br r)
        linarith only [hB, hM]
      exact_mod_cast hlt
    -- Bound each term `r ∈ Icc r_min R_max` by `C_cos * (log θ / 2)^(-(1 + δ/2)) * r^(-(1 + δ/2))`!
    have hterm : ∀ r ∈ Finset.Icc r_min R_max,
        ssrwProb m (fun w => ∀ i ≤ jr r, |ssrwPos i w| < (Mr r : ℤ)) ≤
          C_cos * (Real.log θ / 2) ^ (-(1 + δ / 2)) * (r : ℝ) ^ (-(1 + δ / 2)) := by
      intro r hr
      have hr_ge : r_min ≤ r := (Finset.mem_Icc.mp hr).1
      have hr_le : r ≤ R_max := (Finset.mem_Icc.mp hr).2
      have hθr_big : max 16 (max (J_thr : ℝ) (16 / δ)) + 1 ≤ θ ^ r := hr_pow r (le_trans hr_min_pow hr_ge)
      have hθr_pos : 0 < θ ^ r := pow_pos (by linarith) r
      have hθr_ge16 : (16 : ℝ) + 1 ≤ θ ^ r := by
        linarith [le_max_left (16 : ℝ) (max (J_thr : ℝ) (16 / δ)), hθr_big]
      have hθr_geJ : (J_thr : ℝ) + 1 ≤ θ ^ r := by
        linarith [le_max_left (J_thr : ℝ) (16 / δ), le_max_right (16 : ℝ) (max (J_thr : ℝ) (16 / δ)), hθr_big]
      have hθr_geδ : 16 / δ + 1 ≤ θ ^ r := by
        linarith [le_max_right (J_thr : ℝ) (16 / δ), le_max_right (16 : ℝ) (max (J_thr : ℝ) (16 / δ)), hθr_big]
      have hjr_ge16 : 16 ≤ jr r := Nat.le_floor (show ((16 : ℕ) : ℝ) ≤ θ ^ r by norm_num; linarith only [hθr_ge16])
      have hjr_geJ : J_thr ≤ jr r := Nat.le_floor (by linarith only [hθr_geJ])
      have hjr_le_θr : (jr r : ℝ) ≤ θ ^ r := Nat.floor_le (le_of_lt hθr_pos)
      have hθr_sub1_le_jr : θ ^ r - 1 ≤ (jr r : ℝ) := by
        have h := Nat.lt_floor_add_one (θ ^ r); linarith only [h]
      have hjr_le_m : jr r ≤ m := by
        have h1 : (r : ℝ) ≤ Real.log (m : ℝ) / Real.log θ :=
          le_trans (Nat.cast_le.mpr hr_le) (Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))) (le_of_lt hlogθ)))
        have h2 : Real.log (θ ^ r) ≤ Real.log (m : ℝ) := by rw [Real.log_pow]; exact (le_div_iff₀ hlogθ).mp h1
        have h3 : θ ^ r ≤ (m : ℝ) := (Real.log_le_log_iff hθr_pos (Nat.cast_pos.mpr (by omega))).mp h2
        exact Nat.floor_le_of_le h3
      -- Project `ssrwProb m` to `ssrwProb (jr r)`!
      have hproj : ssrwProb m (fun w => ∀ i ≤ jr r, |ssrwPos i w| < (Mr r : ℤ)) =
          ssrwProb (jr r) (fun w => ∀ i ≤ jr r, |ssrwPos i w| < (Mr r : ℤ)) := by
        rw [ssrwProb_proj_prefix_ch hjr_le_m]
        apply ssrwProb_congr; intro w
        have heq_pos : ∀ i ≤ jr r, ssrwPos i (fun k : Fin (jr r) => w ⟨k.val, lt_of_lt_of_le k.isLt hjr_le_m⟩) = ssrwPos i w := by
          intro i hi; unfold ssrwPos
          refine Finset.sum_nbij (fun k : Fin (jr r) => ⟨k.val, lt_of_lt_of_le k.isLt hjr_le_m⟩) ?_ ?_ ?_ ?_
          · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
          · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
          · intro k hk
            have hki : k.val < i := (Finset.mem_filter.mp hk).2
            exact ⟨⟨k.val, lt_of_lt_of_le hki hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩, Fin.ext rfl⟩
          · intro k _; rfl
        constructor
        · intro h i hi; rw [heq_pos i hi]; exact h i hi
        · intro h i hi; rw [← heq_pos i hi]; exact h i hi
      rw [hproj]
      -- Lower bound `Br r ≥ 16 / δ` and compute `(Br r) ^ 2`!
      have hll_pos : 0 < Real.log (Real.log (jr r : ℝ)) := log_log_pos_of_ge_sixteen_ch (by exact_mod_cast hjr_ge16)
      have hBr_ge : 16 / δ ≤ Br r := by
        have hch_le : chungScale (jr r) ≤ Real.sqrt (θ * θ ^ r / Real.log (Real.log (jr r : ℝ))) := by
          unfold chungScale; apply Real.sqrt_le_sqrt
          apply div_le_div_of_nonneg_right _ (le_of_lt hll_pos)
          nlinarith only [hjr_le_θr, hθr_pos, hθ_gt1]
        have h1 : (16 / δ) / (c_star - ε) ≤ chungScale (jr r) := hJ_thr (jr r) hjr_geJ
        have h2 := mul_le_mul_of_nonneg_left (le_trans h1 hch_le) (le_of_lt hclo_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hclo_pos)] at h2
      have hBr_sq : Br r ^ 2 = (Real.pi ^ 2 / 8) * (α ^ 2 * θ * θ ^ r / Real.log (Real.log (jr r : ℝ))) := by
        dsimp only [Br]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hc_sq : (c_star - ε) ^ 2 = α ^ 2 * (Real.pi ^ 2 / 8) := by
          have h1 : c_star - ε = α * c_star := by dsimp only [α]; field_simp [ne_of_gt hcstar_pos]
          rw [h1, mul_pow]; congr 1
          dsimp only [c_star]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
        rw [hc_sq]; ring
      exact ssrw_chung_lower_term_ch hα_pos hδ_pos hδ_lt hθ_gt1 hpoly_margin rfl (by omega) hjr_ge16
        hθr_ge16 hθr_geδ hθr_sub1_le_jr (le_trans hr_min_log2 (Nat.cast_le.mpr hr_ge)) hBr_ge hBr_sq rfl
    -- Union bound over `Finset.Icc r_min R_max` + `sum_rpow_neg_succ_le_ch`!
    have hunion := ssrwProb_finset_exists_le_sum_ch (N := m) (Finset.Icc r_min R_max)
      (fun r w => ∀ i ≤ jr r, |ssrwPos i w| < (Mr r : ℤ))
    have hsum_le : ∑ r ∈ Finset.Icc r_min R_max,
          ssrwProb m (fun w => ∀ i ≤ jr r, |ssrwPos i w| < (Mr r : ℤ)) ≤
        ∑ r ∈ Finset.Icc r_min R_max,
          C_cos * (Real.log θ / 2) ^ (-(1 + δ / 2)) * (r : ℝ) ^ (-(1 + δ / 2)) :=
      Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum_le
    have htele := sum_rpow_neg_succ_le_ch (show (0 : ℝ) < δ / 2 by positivity) hr_min_ge2 (r₂ := R_max)
    have hmul_tele := mul_le_mul_of_nonneg_left htele
      (show (0 : ℝ) ≤ C_cos * (Real.log θ / 2) ^ (-(1 + δ / 2)) by
        exact mul_nonneg (le_of_lt hCcos_pos) (Real.rpow_nonneg (by positivity) _))
    have hpre_eq : C_cos * (Real.log θ / 2) ^ (-(1 + δ / 2)) * (1 / (δ / 2) * ((r_min - 1 : ℕ) : ℝ) ^ (-(δ / 2))) =
        C_pre * ((r_min - 1 : ℕ) : ℝ) ^ (-(δ / 2)) := by
      dsimp only [C_pre]; field_simp [ne_of_gt hδ_pos]
    exact le_trans hcover (le_trans hunion (le_trans hsum_le (le_trans hmul_tele (by linarith only [hpre_eq, hr_min_tail]))))

private theorem ssrwPos_shift_ch {m a L : ℕ} (h : a + L ≤ m) (w : Fin m → Bool) {i : ℕ} (hi : i ≤ L) :
    ssrwPos (a + i) w - ssrwPos a w =
      ssrwPos i (fun r : Fin L => w ⟨a + r.val, by have := r.isLt; omega⟩) := by
  induction i with
  | zero => rw [add_zero, sub_self, ssrwPos_zero]
  | succ i ih =>
      rw [← add_assoc, ssrwPos_succ (by omega : a + i < m), ssrwPos_succ (by omega : i < L)]
      have h1 := ih (by omega)
      linarith only [h1]

private theorem prod_one_sub_le_exp_neg_sum_ch {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf1 : ∀ i ∈ S, f i ≤ 1) :
    ∏ i ∈ S, (1 - f i) ≤ Real.exp (-(∑ i ∈ S, f i)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, neg_add, Real.exp_add]
      have ha1 : 0 ≤ 1 - f a := by linarith [hf1 a (Finset.mem_insert_self a s)]
      have hexp_a : 1 - f a ≤ Real.exp (-f a) := by linarith [Real.add_one_le_exp (-f a)]
      have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - f i) :=
        Finset.prod_nonneg fun i hi => by linarith [hf1 i (Finset.mem_insert_of_mem hi)]
      exact mul_le_mul hexp_a (ih fun i hi => hf1 i (Finset.mem_insert_of_mem hi)) hprod_nn (le_of_lt (Real.exp_pos _))

private theorem ssrw_chung_block_lower_ch {L M t_next s_next s_hi1 : ℕ}
    {ε c_star c_mid κ κ' β α_u : ℝ}
    (hε : 0 < ε) (hcstar : c_star = Real.pi / Real.sqrt 8)
    (hcmid : c_mid = c_star + ε / 3) (hκ : κ = (c_star / c_mid) ^ 2)
    (hκ_pos : 0 < κ) (hκ_lt_κ' : κ < κ') (hκ'_pos : 0 < κ')
    (hβ_pos : 0 < β) (hαu : α_u = κ' * β)
    (hL_le : L ≤ t_next) (ht16 : 16 ≤ t_next) (hs_le : s_next ≤ s_hi1) (hs_pos : 0 < s_next)
    (ht_exp : (t_next : ℝ) ≤ Real.exp ((s_next : ℝ) ^ β))
    (hM_def : M = ⌊(c_star + ε / 2) * chungScale t_next⌋₊)
    (hch_ge : max (6 / ε) (max (4 / c_mid) ((4 / (κ' / κ - 1) + 4) / c_mid)) ≤ chungScale t_next) :
    (s_hi1 : ℝ) ^ (-α_u) ≤ ssrwProb L (fun w_blk => ∀ i ≤ L, |ssrwPos i w_blk| < (M : ℤ)) := by
  have hcstar_pos : 0 < c_star := by rw [hcstar]; positivity
  have hcmid_pos : 0 < c_mid := by linarith only [hcmid, hcstar_pos, hε]
  have hch_pos : 0 < chungScale t_next := chungScale_pos_of_ge_sixteen_ch ht16
  have hM_ge_mid : c_mid * chungScale t_next ≤ (M : ℝ) := by
    have h1 : 6 / ε ≤ chungScale t_next := le_trans (le_max_left _ _) hch_ge
    have h2 : 1 ≤ (ε / 6) * chungScale t_next := by
      have := (div_le_iff₀ hε).mp h1; linarith only [this]
    have h3 : (c_star + ε / 2) * chungScale t_next - 1 ≤ (M : ℝ) := by
      rw [hM_def]; linarith [Nat.lt_floor_add_one ((c_star + ε / 2) * chungScale t_next)]
    rw [hcmid]; linarith only [h2, h3]
  have hM_ge4 : (4 : ℝ) ≤ (M : ℝ) := by
    have h1 : 4 / c_mid ≤ chungScale t_next :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hch_ge)
    have h2 := (div_le_iff₀ hcmid_pos).mp h1
    linarith only [h2, hM_ge_mid]
  have hM_ge1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := by linarith only [hM_ge4]
    exact_mod_cast this
  have hpi_le1 : Real.pi / (2 * (M : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith only [hM_ge4])]; linarith [Real.pi_lt_four, hM_ge4]
  have hsb := ssrw_small_ball_exp_bounds.1 L hM_ge1 hpi_le1
  have hll_pos : 0 < Real.log (Real.log (t_next : ℝ)) :=
    log_log_pos_of_ge_sixteen_ch (by exact_mod_cast ht16)
  have hcorr_le : 1 + Real.pi ^ 2 / (4 * (M : ℝ) ^ 2) ≤ κ' / κ := by
    have hgap_pos : 0 < κ' / κ - 1 := by
      have : 1 < κ' / κ := (one_lt_div hκ_pos).mpr hκ_lt_κ'
      linarith only [this]
    have h1 : (4 / (κ' / κ - 1) + 4) / c_mid ≤ chungScale t_next :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hch_ge)
    have h2 : 4 / (κ' / κ - 1) ≤ (M : ℝ) := by
      have := (div_le_iff₀ hcmid_pos).mp h1; linarith only [this, hM_ge_mid]
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_ge4]
    have h3 : Real.pi ^ 2 / (4 * (M : ℝ) ^ 2) ≤ κ' / κ - 1 := by
      rw [div_le_iff₀ (by positivity)]
      have h4 := (div_le_iff₀ hgap_pos).mp h2
      nlinarith only [hpi2, hM2, h4, hgap_pos]
    linarith only [h3]
  have hmain_le : (Real.pi ^ 2 / 8) * ((L : ℝ) / (M : ℝ) ^ 2) ≤
      κ * Real.log (Real.log (t_next : ℝ)) := by
    have hsq : (c_mid * chungScale t_next) ^ 2 ≤ (M : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hM_ge_mid 2
    have hcsq : (c_mid * chungScale t_next) ^ 2 =
        c_mid ^ 2 * ((t_next : ℝ) / Real.log (Real.log (t_next : ℝ))) := by
      unfold chungScale; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hL_cast : (L : ℝ) ≤ (t_next : ℝ) := Nat.cast_le.mpr hL_le
    have h1 : (L : ℝ) / (M : ℝ) ^ 2 ≤
        (t_next : ℝ) / (c_mid ^ 2 * ((t_next : ℝ) / Real.log (Real.log (t_next : ℝ)))) := by
      rw [← hcsq]
      exact div_le_div₀ (Nat.cast_nonneg _) hL_cast (by rw [hcsq]; positivity) hsq
    have htn_pos : (0 : ℝ) < (t_next : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsimp : (Real.pi ^ 2 / 8) *
          ((t_next : ℝ) / (c_mid ^ 2 * ((t_next : ℝ) / Real.log (Real.log (t_next : ℝ))))) =
        κ * Real.log (Real.log (t_next : ℝ)) := by
      rw [hκ, hcstar, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
      field_simp [ne_of_gt hcmid_pos, ne_of_gt htn_pos, ne_of_gt hll_pos]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 8)
    linarith only [hmul, hsimp]
  have hll_le_hi : Real.log (Real.log (t_next : ℝ)) ≤ β * Real.log (s_hi1 : ℝ) := by
    have htn_pos : (0 : ℝ) < (t_next : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : Real.log (t_next : ℝ) ≤ (s_next : ℝ) ^ β := by
      have := Real.log_le_log htn_pos ht_exp; rwa [Real.log_exp] at this
    have h3 : Real.log (Real.log (t_next : ℝ)) ≤ β * Real.log (s_next : ℝ) := by
      have := Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < t_next by omega))) h2
      rwa [Real.log_rpow (Nat.cast_pos.mpr hs_pos)] at this
    have h4 : Real.log (s_next : ℝ) ≤ Real.log (s_hi1 : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hs_pos) (Nat.cast_le.mpr hs_le)
    nlinarith only [h3, h4, hβ_pos]
  have hexp_le : (Real.pi ^ 2 / 8) * ((L : ℝ) / (M : ℝ) ^ 2) *
        (1 + Real.pi ^ 2 / (4 * (M : ℝ) ^ 2)) ≤ α_u * Real.log (s_hi1 : ℝ) := by
    have h1 := mul_le_mul hmain_le hcorr_le (by positivity) (by positivity)
    have h2 : κ * Real.log (Real.log (t_next : ℝ)) * (κ' / κ) = κ' * Real.log (Real.log (t_next : ℝ)) := by
      field_simp [ne_of_gt hκ_pos]
    have h3 : κ' * Real.log (Real.log (t_next : ℝ)) ≤ α_u * Real.log (s_hi1 : ℝ) := by
      rw [hαu]; nlinarith only [hll_le_hi, hκ'_pos]
    linarith only [h1, h2, h3]
  have hrpow_eq : (s_hi1 : ℝ) ^ (-α_u) = Real.exp (-(α_u * Real.log (s_hi1 : ℝ))) := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega))]; congr 1; ring
  rw [hrpow_eq]
  exact le_trans (Real.exp_le_exp.mpr (by linarith only [hexp_le])) hsb

/-- **Theorem 1.6 (`ssrw_chung_lil_upper`) — Uniform SSRW Chung's Other LIL Upper Bound (`liminf ≤ π / √8`)**:
For every `ε > 0`, `γ > 0`, and `θ ∈ (0, 1)`, there exists `m_min ≥ 16` such that for ALL `m ≥ m_min`
and ALL `16 ≤ m₁` with `(m₁ : ℝ) ≤ (m : ℝ) ^ θ`:
`ssrwProb m (∀ j ∈ Icc m₁ m, ∃ i ≤ j, (π / √8 + ε) √(j / log log j) < |W_i|) ≤ γ`. -/
theorem ssrw_chung_lil_upper {ε γ θ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ m_min : ℕ, 16 ≤ m_min ∧ ∀ {m₁ m : ℕ}, m_min ≤ m → 16 ≤ m₁ → (m₁ : ℝ) ≤ (m : ℝ) ^ θ →
      ssrwProb m (fun w =>
        ∀ j ∈ Finset.Icc m₁ m, ∃ i ≤ j, (Real.pi / Real.sqrt 8 + ε) * chungScale j < |(ssrwPos i w : ℝ)|) ≤ γ := by
  set c_star : ℝ := Real.pi / Real.sqrt 8
  have hcstar_pos : 0 < c_star := by dsimp only [c_star]; positivity
  set c_mid : ℝ := c_star + ε / 3
  have hcmid_pos : 0 < c_mid := by dsimp only [c_mid]; linarith only [hcstar_pos, hε]
  set κ : ℝ := (c_star / c_mid) ^ 2
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hκ_lt1 : κ < 1 := by
    dsimp only [κ]
    have h1 : c_star / c_mid < 1 := (div_lt_one hcmid_pos).mpr (by dsimp only [c_mid]; linarith only [hε])
    have h2 : 0 < c_star / c_mid := div_pos hcstar_pos hcmid_pos
    nlinarith only [h1, h2]
  set κ' : ℝ := (1 + κ) / 2
  have hκ'_pos : 0 < κ' := by dsimp only [κ']; linarith only [hκ_pos]
  have hκ_lt_κ' : κ < κ' := by dsimp only [κ']; linarith only [hκ_lt1]
  have hκ'_lt1 : κ' < 1 := by dsimp only [κ']; linarith only [hκ_lt1]
  set β : ℝ := (1 + 1 / κ') / 2
  have hβ_gt1 : 1 < β := by
    have h1 : 1 < 1 / κ' := (one_lt_div hκ'_pos).mpr hκ'_lt1
    dsimp only [β]; linarith only [h1]
  have hβ_pos : 0 < β := by linarith only [hβ_gt1]
  set ν : ℝ := β - 1
  have hν_pos : 0 < ν := by dsimp only [ν]; linarith only [hβ_gt1]
  set α_u : ℝ := κ' * β
  have hαu_eq : α_u = (1 + κ') / 2 := by dsimp only [α_u, β]; field_simp [ne_of_gt hκ'_pos]; ring
  have hαu_pos : 0 < α_u := by rw [hαu_eq]; linarith only [hκ'_pos]
  have hαu_lt1 : α_u < 1 := by rw [hαu_eq]; linarith only [hκ'_lt1]
  -- Super-geometric epoch sequence `t s := ⌊exp(s ^ β)⌋₊`.
  let t : ℕ → ℕ := fun s => ⌊Real.exp ((s : ℝ) ^ β)⌋₊
  have ht_mono : ∀ s₁ s₂ : ℕ, s₁ ≤ s₂ → t s₁ ≤ t s₂ := by
    intro s₁ s₂ h12; apply Nat.floor_mono; apply Real.exp_le_exp.mpr
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h12) (le_of_lt hβ_pos)
  -- Elementary MVT lower bound `(s + 1)^β - s^β ≥ s^ν` for `s ≥ 1`.
  have hpow_diff : ∀ s : ℕ, 1 ≤ s → (s : ℝ) ^ ν ≤ ((s + 1 : ℕ) : ℝ) ^ β - (s : ℝ) ^ β := by
    intro s hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hlt : (s : ℝ) < ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (show s < s + 1 by omega)
    have hcont : ContinuousOn (fun x : ℝ => x ^ β) (Set.Icc (s : ℝ) ((s + 1 : ℕ) : ℝ)) :=
      fun x hx => (hasDerivAt_rpow_pos_ch (lt_of_lt_of_le hs_pos hx.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo (s : ℝ) ((s + 1 : ℕ) : ℝ),
        HasDerivAt (fun u : ℝ => u ^ β) (β * x ^ (β - 1)) x :=
      fun x hx => hasDerivAt_rpow_pos_ch (lt_trans hs_pos hx.1)
    rcases exists_hasDerivAt_eq_slope (fun x => x ^ β) (fun x => β * x ^ (β - 1)) hlt hcont hderiv with ⟨ξ, hξ, hslope⟩
    have hsub1 : ((s + 1 : ℕ) : ℝ) - (s : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hslope
    have h1 : (s : ℝ) ^ ν ≤ ξ ^ ν := Real.rpow_le_rpow (le_of_lt hs_pos) (le_of_lt hξ.1) (le_of_lt hν_pos)
    have h2 : (s : ℝ) ^ ν ≤ β * ξ ^ ν := by
      have : 0 ≤ ξ ^ ν := Real.rpow_nonneg (le_of_lt (lt_trans hs_pos hξ.1)) _
      nlinarith only [h1, hβ_gt1, this]
    dsimp only [ν] at h2 ⊢; linarith only [hslope, h2]
  -- Choose `s_0` so all per-block asymptotic estimates hold for every `s ≥ s_0`!
  set K_exp : ℕ := ⌈3 / ν⌉₊ + 1
  have hKexp_ge1 : 1 ≤ K_exp := by dsimp only [K_exp]; omega
  set C_pref : ℝ := 144 * β / (ε / 4) ^ 2
  have hCpref_pos : 0 < C_pref := by dsimp only [C_pref]; positivity
  have ⟨J_u, hJ_u⟩ := (Filter.tendsto_atTop_atTop.mp chungScale_tendsto_atTop_ch)
    (max (6 / ε) (max (4 / c_mid) ((4 / (κ' / κ - 1) + 4) / c_mid)))
  have hlog_ju : 0 < max (Real.log (max 16 (J_u : ℝ) + 1)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set s_0 : ℕ := max 2 (max (⌈(max (Real.log (max 16 (J_u : ℝ) + 1)) 1) ^ (1 / β)⌉₊ + 1)
    (max (⌈C_pref * (K_exp : ℝ) ^ K_exp⌉₊ + 1) (⌈12 / γ⌉₊ + 2)))
  have hs0_ge2 : 2 ≤ s_0 := le_max_left _ _
  -- Check `η := 1 - θ ^ (1 / β) ∈ (0, 1)`.
  set η : ℝ := 1 - θ ^ (1 / β)
  have hθpow_pos : 0 < θ ^ (1 / β) := Real.rpow_pos_of_pos hθ0 _
  have hθpow_lt1 : θ ^ (1 / β) < 1 := Real.rpow_lt_one (le_of_lt hθ0) hθ1 (by positivity)
  have hη_pos : 0 < η := by dsimp only [η]; linarith only [hθpow_lt1]
  have hη_lt1 : η < 1 := by dsimp only [η]; linarith only [hθpow_pos]
  -- Choose `L_min` (lower bound on `(log m) ^ (1 / β)`) large enough for the disjoint-block product `≤ γ / 2`!
  set B_tail : ℝ := max (Real.log (2 / γ)) 1
  have hBtail_pos : 0 < B_tail := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set L_min : ℝ := max (max (6 / η) (((s_0 : ℝ) + 2) / (1 - η / 2) + 2))
    (((2 / η) * B_tail) ^ (1 / (1 - α_u)) + 4)
  have hLmin_ge4 : 4 ≤ L_min := by
    have h1 : (0 : ℝ) ≤ ((2 / η) * B_tail) ^ (1 / (1 - α_u)) := Real.rpow_nonneg (by positivity) _
    exact le_trans (by linarith only [h1]) (le_max_right _ _)
  -- Set `m_min := max 16 (⌈Real.exp (L_min ^ β)⌉₊ + 1)`.
  refine ⟨max 16 (⌈Real.exp (L_min ^ β)⌉₊ + 1), le_max_left _ _, fun {m₁ m} hm hm₁ hm₁_le => ?_⟩
  have hm_ge16 : 16 ≤ m := le_trans (le_max_left _ _) hm
  have hm_exp : Real.exp (L_min ^ β) ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have := le_trans (le_max_right _ _) hm; omega))
  have hlogm_ge : L_min ^ β ≤ Real.log (m : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hm_exp
    rwa [Real.log_exp] at h1
  have hlogm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith only [hLmin_ge4]) _) hlogm_ge
  have hL_ge : L_min ≤ (Real.log (m : ℝ)) ^ (1 / β) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith only [hLmin_ge4]) _) hlogm_ge (by positivity : (0 : ℝ) ≤ 1 / β)
    rwa [← Real.rpow_mul (by linarith only [hLmin_ge4]), mul_one_div_cancel (ne_of_gt hβ_pos), Real.rpow_one] at h1
  -- Set `s_lo` and `s_hi`!
  set s_lo : ℕ := max s_0 (⌈(Real.log (m₁ : ℝ)) ^ (1 / β)⌉₊ + 1)
  set s_hi : ℕ := ⌊(Real.log (m : ℝ)) ^ (1 / β)⌋₊ - 1
  have hs_lo_ge_s0 : s_0 ≤ s_lo := le_max_left _ _
  have hs_hi1_eq : s_hi + 1 = ⌊(Real.log (m : ℝ)) ^ (1 / β)⌋₊ := by
    have hfl : 4 ≤ ⌊(Real.log (m : ℝ)) ^ (1 / β)⌋₊ := Nat.le_floor (le_trans hLmin_ge4 hL_ge)
    dsimp only [s_hi]; omega
  have hs_hi1_ge : (Real.log (m : ℝ)) ^ (1 / β) - 1 ≤ ((s_hi + 1 : ℕ) : ℝ) := by
    rw [hs_hi1_eq]; linarith [Nat.lt_floor_add_one ((Real.log (m : ℝ)) ^ (1 / β))]
  -- Prove `s_lo ≤ (1 - η / 2) * (s_hi + 1)`!
  have hs_lo_le_frac : (s_lo : ℝ) ≤ (1 - η / 2) * ((s_hi + 1 : ℕ) : ℝ) := by
    have h1 : (1 - η / 2) * ((Real.log (m : ℝ)) ^ (1 / β) - 1) ≤ (1 - η / 2) * ((s_hi + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hs_hi1_ge (by linarith only [hη_lt1])
    have hs0_bound : (s_0 : ℝ) ≤ (1 - η / 2) * ((Real.log (m : ℝ)) ^ (1 / β) - 1) := by
      have hL1 : ((s_0 : ℝ) + 2) / (1 - η / 2) + 2 ≤ (Real.log (m : ℝ)) ^ (1 / β) :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
      have h2 : ((s_0 : ℝ) + 2) / (1 - η / 2) ≤ (Real.log (m : ℝ)) ^ (1 / β) - 1 := by linarith only [hL1]
      have h3 := (div_le_iff₀ (show 0 < 1 - η / 2 by linarith only [hη_lt1])).mp h2
      linarith only [h3]
    have hm1_bound : ((⌈(Real.log (m₁ : ℝ)) ^ (1 / β)⌉₊ + 1 : ℕ) : ℝ) ≤
        (1 - η / 2) * ((Real.log (m : ℝ)) ^ (1 / β) - 1) := by
      have hlogm1_pos : 0 < Real.log (m₁ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m₁ by omega))
      have hlogm1_le : Real.log (m₁ : ℝ) ≤ θ * Real.log (m : ℝ) := by
        have h2 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hm₁_le
        rwa [Real.log_rpow (Nat.cast_pos.mpr (by omega))] at h2
      have hrpow_le : (Real.log (m₁ : ℝ)) ^ (1 / β) ≤ (1 - η) * (Real.log (m : ℝ)) ^ (1 / β) := by
        have h2 := Real.rpow_le_rpow (le_of_lt hlogm1_pos) hlogm1_le (by positivity : (0 : ℝ) ≤ 1 / β)
        rw [Real.mul_rpow (le_of_lt hθ0) (le_of_lt hlogm_pos)] at h2
        dsimp only [η]; linarith only [h2]
      have hceil : ((⌈(Real.log (m₁ : ℝ)) ^ (1 / β)⌉₊ + 1 : ℕ) : ℝ) ≤ (Real.log (m₁ : ℝ)) ^ (1 / β) + 2 := by
        push_cast; linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg (le_of_lt hlogm1_pos) (1 / β))]
      have hL_eta : 6 / η ≤ (Real.log (m : ℝ)) ^ (1 / β) :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
      have h6 : 6 ≤ η * (Real.log (m : ℝ)) ^ (1 / β) := by
        linarith only [(div_le_iff₀ hη_pos).mp hL_eta]
      nlinarith only [hrpow_le, hceil, h6, hη_pos, hη_lt1]
    have hmax_le : (s_lo : ℝ) ≤ (1 - η / 2) * ((Real.log (m : ℝ)) ^ (1 / β) - 1) := by
      dsimp only [s_lo]; rw [Nat.cast_max]; exact max_le hs0_bound hm1_bound
    linarith only [hmax_le, h1]
  have hs_lo_le_hi : s_lo ≤ s_hi := by
    have hlt : (s_lo : ℝ) < ((s_hi + 1 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((s_hi + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith only [hs_lo_le_frac, hη_pos, hpos]
    have hltN : s_lo < s_hi + 1 := by exact_mod_cast hlt
    omega
  -- Check `m₁ ≤ t (s + 1) ≤ m` and `max 16 J_u ≤ t (s + 1)` for all `s ∈ Icc s_lo s_hi`!
  have ht_bounds : ∀ s ∈ Finset.Icc s_lo s_hi, m₁ ≤ t (s + 1) ∧ t (s + 1) ≤ m ∧ 16 ≤ t (s + 1) ∧ J_u ≤ t (s + 1) ∧ 1 ≤ t s := by
    intro s hs
    have hs_ge_lo : s_lo ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_le_hi : s ≤ s_hi := (Finset.mem_Icc.mp hs).2
    have hs_ge_s0 : s_0 ≤ s := le_trans hs_lo_ge_s0 hs_ge_lo
    have hs_ge2 : 2 ≤ s := le_trans hs0_ge2 hs_ge_s0
    have hts_ge1 : 1 ≤ t s := by
      apply Nat.le_floor
      have h1 : (0 : ℝ) ≤ (s : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg _) _
      push_cast; linarith [Real.add_one_le_exp ((s : ℝ) ^ β)]
    have ht_le_m : t (s + 1) ≤ m := by
      apply Nat.floor_le_of_le
      have h1 : ((s + 1 : ℕ) : ℝ) ≤ (Real.log (m : ℝ)) ^ (1 / β) := by
        have h2 : s + 1 ≤ s_hi + 1 := by omega
        rw [hs_hi1_eq] at h2
        exact le_trans (Nat.cast_le.mpr h2) (Nat.floor_le (Real.rpow_nonneg (le_of_lt hlogm_pos) _))
      have h2 : ((s + 1 : ℕ) : ℝ) ^ β ≤ Real.log (m : ℝ) := by
        have h3 := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (le_of_lt hβ_pos)
        rwa [← Real.rpow_mul (le_of_lt hlogm_pos), one_div_mul_cancel (ne_of_gt hβ_pos), Real.rpow_one] at h3
      have h3 := Real.exp_le_exp.mpr h2
      rwa [Real.exp_log (Nat.cast_pos.mpr (by omega))] at h3
    have hm1_le_t : m₁ ≤ t (s + 1) := by
      apply Nat.le_floor
      have h1 : (Real.log (m₁ : ℝ)) ^ (1 / β) ≤ (s : ℝ) := by
        have h2 : ⌈(Real.log (m₁ : ℝ)) ^ (1 / β)⌉₊ ≤ s :=
          le_trans (by omega : ⌈(Real.log (m₁ : ℝ)) ^ (1 / β)⌉₊ ≤ ⌈(Real.log (m₁ : ℝ)) ^ (1 / β)⌉₊ + 1)
            (le_trans (le_max_right _ _) hs_ge_lo)
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h2)
      have hlogm1_nn : 0 ≤ Real.log (m₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m₁ by omega))
      have h2 : Real.log (m₁ : ℝ) ≤ (s : ℝ) ^ β := by
        have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hlogm1_nn _) h1 (le_of_lt hβ_pos)
        rwa [← Real.rpow_mul hlogm1_nn, one_div_mul_cancel (ne_of_gt hβ_pos), Real.rpow_one] at h3
      have h3 : (s : ℝ) ^ β ≤ ((s + 1 : ℕ) : ℝ) ^ β :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) (le_of_lt hβ_pos)
      have h4 := Real.exp_le_exp.mpr (le_trans h2 h3)
      rwa [Real.exp_log (Nat.cast_pos.mpr (by omega))] at h4
    have hJu_le_t : max 16 (J_u : ℝ) + 1 ≤ Real.exp (((s + 1 : ℕ) : ℝ) ^ β) := by
      have h1 : (max (Real.log (max 16 (J_u : ℝ) + 1)) 1) ^ (1 / β) ≤ (s : ℝ) := by
        have h2 : ⌈(max (Real.log (max 16 (J_u : ℝ) + 1)) 1) ^ (1 / β)⌉₊ ≤ s :=
          le_trans (by omega : ⌈(max (Real.log (max 16 (J_u : ℝ) + 1)) 1) ^ (1 / β)⌉₊ ≤
              ⌈(max (Real.log (max 16 (J_u : ℝ) + 1)) 1) ^ (1 / β)⌉₊ + 1)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs_ge_s0))
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h2)
      have h2 : Real.log (max 16 (J_u : ℝ) + 1) ≤ ((s + 1 : ℕ) : ℝ) ^ β := by
        have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hlog_ju) _) h1 (le_of_lt hβ_pos)
        rw [← Real.rpow_mul (le_of_lt hlog_ju), one_div_mul_cancel (ne_of_gt hβ_pos), Real.rpow_one] at h3
        have h4 : (s : ℝ) ^ β ≤ ((s + 1 : ℕ) : ℝ) ^ β :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) (le_of_lt hβ_pos)
        exact le_trans (le_max_left _ _) (le_trans h3 h4)
      have h3 := Real.exp_le_exp.mpr h2
      rwa [Real.exp_log (by positivity)] at h3
    have h16_le : 16 ≤ t (s + 1) :=
      Nat.le_floor (le_trans (show ((16 : ℕ) : ℝ) ≤ max 16 (J_u : ℝ) + 1 by
        norm_num; linarith [le_max_left (16 : ℝ) (J_u : ℝ)]) hJu_le_t)
    have hJ_le : J_u ≤ t (s + 1) := Nat.le_floor (by linarith [le_max_right (16 : ℝ) (J_u : ℝ), hJu_le_t])
    exact ⟨hm1_le_t, ht_le_m, h16_le, hJ_le, hts_ge1⟩
  -- Define prefix thresholds `lam s` and block barriers `Ms s`.
  let lam : ℕ → ℝ := fun s => (ε / 4) * chungScale (t (s + 1))
  let Ms : ℕ → ℕ := fun s => ⌊(c_star + ε / 2) * chungScale (t (s + 1))⌋₊
  -- Define shifted disjoint-block grid `t' k := t (s_lo + k)` for `k ≤ K := s_hi + 1 - s_lo`.
  set K : ℕ := s_hi + 1 - s_lo
  let t' : ℕ → ℕ := fun k => t (s_lo + k)
  have ht'_inc : ∀ k < K, t' k ≤ t' (k + 1) := fun k _ => ht_mono _ _ (by omega)
  have ht'_K_le_m : t' K ≤ m := by
    have h1 : s_lo + K = s_hi + 1 := by omega
    dsimp only [t']; rw [h1]
    exact (ht_bounds s_hi (Finset.mem_Icc.mpr ⟨hs_lo_le_hi, le_rfl⟩)).2.1
  let E_fail : ∀ k : ℕ, (Fin (t' (k + 1) - t' k) → Bool) → Prop :=
    fun k w_blk => ¬ (∀ i ≤ t' (k + 1) - t' k, |ssrwPos i w_blk| < (Ms (s_lo + k) : ℤ))
  -- Core deterministic inclusion:
  -- `Bad ⊆ (∃ s ∈ Icc s_lo s_hi, ∃ i ≤ t s, lam s ≤ |W_i|) ∪ (∀ k < K, E_fail k (block_k w))`!
  have hsplit : ssrwProb m (fun w =>
        ∀ j ∈ Finset.Icc m₁ m, ∃ i ≤ j, (c_star + ε) * chungScale j < |(ssrwPos i w : ℝ)|) ≤
      ssrwProb m (fun w => ∃ s ∈ Finset.Icc s_lo s_hi, ∃ i ≤ t s, lam s ≤ |(ssrwPos i w : ℝ)|) +
      ssrwProb m (fun w => ∀ k (hk : k < K),
        E_fail k (fun r => w ⟨t' k + r.val, by
          have := r.isLt
          have h1 : t' (k + 1) ≤ t' K := ht_mono _ _ (by omega)
          omega⟩)) := by
    refine le_trans (ssrwProb_mono m ?_) (ssrwProb_union_le m _ _)
    intro w hbad
    by_cases hpre : ∃ s ∈ Finset.Icc s_lo s_hi, ∃ i ≤ t s, lam s ≤ |(ssrwPos i w : ℝ)|
    · exact Or.inl hpre
    · right
      push Not at hpre
      intro k hk hgood
      set s := s_lo + k
      have hs_mem : s ∈ Finset.Icc s_lo s_hi := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have htb := ht_bounds s hs_mem
      have hts_le_m : t (s + 1) ≤ m := htb.2.1
      have hts_inc : t s ≤ t (s + 1) := ht_mono s (s + 1) (by omega)
      have h1 : t' k = t s := rfl
      have h2 : t' (k + 1) = t (s + 1) := by dsimp only [t']; congr 1
      -- Show `∀ i ≤ t (s + 1), |W_i| ≤ (c_star + ε) * chungScale (t (s + 1))`, contradicting `hbad`!
      rcases hbad (t (s + 1)) (Finset.mem_Icc.mpr ⟨htb.1, htb.2.1⟩) with ⟨i, hi, hbig⟩
      have hsc_pos : 0 < chungScale (t (s + 1)) := chungScale_pos_of_ge_sixteen_ch htb.2.2.1
      by_cases hi_pre : i ≤ t s
      · have hlt := hpre s hs_mem i hi_pre
        dsimp only [lam] at hlt
        nlinarith only [hlt, hbig, hcstar_pos, hε, hsc_pos]
      · have hi_gt : t s ≤ i := by omega
        set d := i - t s
        have hd_le : d ≤ t' (k + 1) - t' k := by omega
        have hshift := ssrwPos_shift_ch (show t' k + (t' (k + 1) - t' k) ≤ m by omega) w hd_le
        have hd_add : t' k + d = i := by omega
        rw [hd_add] at hshift
        have hblk : |(ssrwPos d (fun r : Fin (t' (k + 1) - t' k) => w ⟨t' k + r.val, by have := r.isLt; omega⟩) : ℝ)| <
            (Ms s : ℝ) := by exact_mod_cast (hgood d hd_le)
        have hMs_le : (Ms s : ℝ) ≤ (c_star + ε / 2) * chungScale (t (s + 1)) :=
          Nat.floor_le (by positivity)
        have hbase : |(ssrwPos (t s) w : ℝ)| < lam s := hpre s hs_mem (t s) le_rfl
        have htri : |(ssrwPos i w : ℝ)| ≤ |(ssrwPos (t s) w : ℝ)| + |((ssrwPos i w - ssrwPos (t s) w : ℤ) : ℝ)| := by
          have : (ssrwPos i w : ℝ) = (ssrwPos (t s) w : ℝ) + ((ssrwPos i w - ssrwPos (t s) w : ℤ) : ℝ) := by push_cast; ring
          rw [this]; exact abs_add_le _ _
        have hshift_eq : ssrwPos i w - ssrwPos (t s) w =
            ssrwPos d (fun r : Fin (t' (k + 1) - t' k) => w ⟨t' k + r.val, by have := r.isLt; omega⟩) := hshift
        rw [hshift_eq] at htri
        dsimp only [lam] at hbase
        nlinarith only [htri, hbase, hblk, hMs_le, hbig, hε, hsc_pos]
  -- Bound Term 1 (`≤ γ / 2`) via `ssrw_etemadi_maximal` + `sum_rpow_neg_succ_le_ch`!
  have hterm1 : ssrwProb m (fun w => ∃ s ∈ Finset.Icc s_lo s_hi, ∃ i ≤ t s, lam s ≤ |(ssrwPos i w : ℝ)|) ≤ γ / 2 := by
    have hunion := ssrwProb_finset_exists_le_sum_ch (N := m) (Finset.Icc s_lo s_hi)
      (fun s w => ∃ i ≤ t s, lam s ≤ |(ssrwPos i w : ℝ)|)
    have heach : ∀ s ∈ Finset.Icc s_lo s_hi,
        ssrwProb m (fun w => ∃ i ≤ t s, lam s ≤ |(ssrwPos i w : ℝ)|) ≤ 6 * (s : ℝ) ^ (-(1 + (1 : ℝ))) := by
      intro s hs
      have hs_ge_s0 : s_0 ≤ s := le_trans hs_lo_ge_s0 (Finset.mem_Icc.mp hs).1
      have hs_ge2 : 2 ≤ s := le_trans hs0_ge2 hs_ge_s0
      have htb := ht_bounds s hs
      have hts_le_m : t s ≤ m := le_trans (ht_mono s (s + 1) (by omega)) htb.2.1
      have hproj : ssrwProb m (fun w => ∃ i ≤ t s, lam s ≤ |(ssrwPos i w : ℝ)|) =
          ssrwProb (t s) (fun w => ∃ i ≤ t s, lam s ≤ |(ssrwPos i w : ℝ)|) := by
        rw [ssrwProb_proj_prefix_ch hts_le_m]
        apply ssrwProb_congr; intro w
        have heq_pos : ∀ i ≤ t s, ssrwPos i (fun k : Fin (t s) => w ⟨k.val, lt_of_lt_of_le k.isLt hts_le_m⟩) = ssrwPos i w := by
          intro i hi; unfold ssrwPos
          refine Finset.sum_nbij (fun k : Fin (t s) => ⟨k.val, lt_of_lt_of_le k.isLt hts_le_m⟩) ?_ ?_ ?_ ?_
          · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
          · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
          · intro k hk
            have hki : k.val < i := (Finset.mem_filter.mp hk).2
            exact ⟨⟨k.val, lt_of_lt_of_le hki hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩, Fin.ext rfl⟩
          · intro k _; rfl
        constructor
        · rintro ⟨i, hi, hle⟩; refine ⟨i, hi, ?_⟩; rwa [heq_pos i hi]
        · rintro ⟨i, hi, hle⟩; refine ⟨i, hi, ?_⟩; rwa [← heq_pos i hi]
      rw [hproj]
      have hsc_pos : 0 < chungScale (t (s + 1)) := chungScale_pos_of_ge_sixteen_ch htb.2.2.1
      have het := ssrw_etemadi_maximal htb.2.2.2.2 (show 0 ≤ lam s by dsimp only [lam]; positivity)
      -- Prove `2 * log s ≤ (lam s)^2 / (18 * t s)`!
      have hexp_ge : 2 * Real.log (s : ℝ) ≤ (lam s) ^ 2 / (18 * (t s : ℝ)) := by
        have hts_pos : (0 : ℝ) < (t s : ℝ) := Nat.cast_pos.mpr htb.2.2.2.2
        have hts1_pos : (0 : ℝ) < (t (s + 1) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hll_pos : 0 < Real.log (Real.log (t (s + 1) : ℝ)) :=
          log_log_pos_of_ge_sixteen_ch (by exact_mod_cast htb.2.2.1)
        have hlam_sq : (lam s) ^ 2 = (ε / 4) ^ 2 * ((t (s + 1) : ℝ) / Real.log (Real.log (t (s + 1) : ℝ))) := by
          dsimp only [lam, chungScale]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        -- Bound `log log (t (s + 1)) ≤ 2 * β * s`!
        have hll_le : Real.log (Real.log (t (s + 1) : ℝ)) ≤ 2 * β * (s : ℝ) := by
          have h1 : (t (s + 1) : ℝ) ≤ Real.exp (((s + 1 : ℕ) : ℝ) ^ β) := Nat.floor_le (le_of_lt (Real.exp_pos _))
          have h2 : Real.log (t (s + 1) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ β := by
            have := Real.log_le_log hts1_pos h1; rwa [Real.log_exp] at this
          have h3 : Real.log (Real.log (t (s + 1) : ℝ)) ≤ β * Real.log ((s + 1 : ℕ) : ℝ) := by
            have := Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < t (s + 1) by omega))) h2
            rwa [Real.log_rpow (Nat.cast_pos.mpr (by omega))] at this
          have h4 : Real.log ((s + 1 : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
            have hlog := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (show 0 < s + 1 by omega))
            have hs1 : ((s + 1 : ℕ) : ℝ) ≤ 2 * (s : ℝ) + 1 := by push_cast; linarith [show (2 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs_ge2]
            linarith only [hlog, hs1]
          nlinarith only [h3, h4, hβ_pos]
        -- Bound `(t (s + 1)) / (t s) ≥ (1 / 2) * exp(s ^ ν)`!
        have hratio_ge : Real.exp ((s : ℝ) ^ ν) / 2 ≤ (t (s + 1) : ℝ) / (t s : ℝ) := by
          have h1 : Real.exp (((s + 1 : ℕ) : ℝ) ^ β) / 2 ≤ (t (s + 1) : ℝ) := by
            have hfl : Real.exp (((s + 1 : ℕ) : ℝ) ^ β) - 1 ≤ (t (s + 1) : ℝ) := by
              linarith [Nat.lt_floor_add_one (Real.exp (((s + 1 : ℕ) : ℝ) ^ β))]
            have hge2 : (2 : ℝ) ≤ Real.exp (((s + 1 : ℕ) : ℝ) ^ β) := by
              have h16 : (16 : ℝ) ≤ (t (s + 1) : ℝ) := by exact_mod_cast htb.2.2.1
              have hle : (t (s + 1) : ℝ) ≤ Real.exp (((s + 1 : ℕ) : ℝ) ^ β) := Nat.floor_le (le_of_lt (Real.exp_pos _))
              linarith only [h16, hle]
            linarith only [hfl, hge2]
          have h2 : (t s : ℝ) ≤ Real.exp ((s : ℝ) ^ β) := Nat.floor_le (le_of_lt (Real.exp_pos _))
          have h3 : Real.exp ((s : ℝ) ^ ν) * Real.exp ((s : ℝ) ^ β) ≤ Real.exp (((s + 1 : ℕ) : ℝ) ^ β) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hpow_diff s (by omega)])
          rw [div_le_div_iff₀ two_pos hts_pos]
          have h4 := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos ((s : ℝ) ^ ν)))
          linarith only [h1, h3, h4]
        -- Bound `exp(s ^ ν) ≥ (s : ℝ) ^ 3 / K_exp ^ K_exp ≥ C_pref * s ^ 2`!
        have hexp_s : C_pref * (s : ℝ) ^ 2 ≤ Real.exp ((s : ℝ) ^ ν) := by
          have hu_nn : 0 ≤ (s : ℝ) ^ ν := Real.rpow_nonneg (Nat.cast_nonneg _) _
          have hKpos : (0 : ℝ) < (K_exp : ℝ) := Nat.cast_pos.mpr hKexp_ge1
          have h1 : ((s : ℝ) ^ ν / (K_exp : ℝ)) ^ K_exp ≤ Real.exp ((s : ℝ) ^ ν) := by
            have hbase : (s : ℝ) ^ ν / (K_exp : ℝ) ≤ Real.exp ((s : ℝ) ^ ν / (K_exp : ℝ)) := by
              linarith [Real.add_one_le_exp ((s : ℝ) ^ ν / (K_exp : ℝ))]
            have hpow := pow_le_pow_left₀ (by positivity) hbase K_exp
            rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (ne_of_gt hKpos)] at hpow
            exact hpow
          have h3_le : (3 : ℝ) ≤ ν * (K_exp : ℝ) := by
            have h2 : 3 / ν ≤ (K_exp : ℝ) := by
              dsimp only [K_exp]; push_cast; linarith [Nat.le_ceil (3 / ν)]
            linarith only [(div_le_iff₀ hν_pos).mp h2]
          have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
          have hcube : (s : ℝ) ^ 3 ≤ ((s : ℝ) ^ ν) ^ K_exp := by
            rw [← Real.rpow_natCast ((s : ℝ) ^ ν), ← Real.rpow_mul (Nat.cast_nonneg s),
              ← Real.rpow_natCast (s : ℝ) 3]
            exact Real.rpow_le_rpow_of_exponent_le hs_ge1 (by push_cast; exact h3_le)
          have hs_big : C_pref * (K_exp : ℝ) ^ K_exp ≤ (s : ℝ) := by
            have h2 : ⌈C_pref * (K_exp : ℝ) ^ K_exp⌉₊ ≤ s :=
              le_trans (by omega : ⌈C_pref * (K_exp : ℝ) ^ K_exp⌉₊ ≤ ⌈C_pref * (K_exp : ℝ) ^ K_exp⌉₊ + 1)
                (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs_ge_s0)))
            exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h2)
          rw [div_pow] at h1
          have h4 := (div_le_iff₀ (pow_pos hKpos K_exp)).mp (le_trans (div_le_div_of_nonneg_right hcube (pow_nonneg (le_of_lt hKpos) _)) h1)
          have h5 : C_pref * (s : ℝ) ^ 2 * (K_exp : ℝ) ^ K_exp ≤ (s : ℝ) ^ 3 := by
            have h6 := mul_le_mul_of_nonneg_right hs_big (sq_nonneg (s : ℝ))
            linarith only [h6, show (s : ℝ) * (s : ℝ) ^ 2 = (s : ℝ) ^ 3 by ring]
          have h6 : C_pref * (s : ℝ) ^ 2 * (K_exp : ℝ) ^ K_exp ≤ Real.exp ((s : ℝ) ^ ν) * (K_exp : ℝ) ^ K_exp :=
            le_trans h5 h4
          exact le_of_mul_le_mul_right h6 (pow_pos hKpos K_exp)
        have hlogs_le : Real.log (s : ℝ) ≤ (s : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (show 0 < s by omega))]
        rw [hlam_sq, mul_div_assoc, div_div, show Real.log (Real.log (t (s + 1) : ℝ)) * (18 * (t s : ℝ)) =
            (18 * Real.log (Real.log (t (s + 1) : ℝ))) * (t s : ℝ) by ring, ← div_div]
        have hstep : (ε / 4) ^ 2 * ((Real.exp ((s : ℝ) ^ ν) / 2) / (18 * (2 * β * (s : ℝ)))) ≤
            (ε / 4) ^ 2 * ((t (s + 1) : ℝ) / (18 * Real.log (Real.log (t (s + 1) : ℝ))) / (t s : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_div, div_div]
          have hnum : Real.exp ((s : ℝ) ^ ν) / 2 * (18 * Real.log (Real.log (t (s + 1) : ℝ))) ≤
              (t (s + 1) : ℝ) / (t s : ℝ) * (18 * (2 * β * (s : ℝ))) := by
            exact mul_le_mul hratio_ge (by nlinarith only [hll_le]) (by positivity) (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 := mul_le_mul_of_nonneg_right hnum (le_of_lt hts_pos)
          have h2 : (t (s + 1) : ℝ) / (t s : ℝ) * (18 * (2 * β * (s : ℝ))) * (t s : ℝ) =
              (t (s + 1) : ℝ) * (18 * (2 * β * (s : ℝ))) := by field_simp [ne_of_gt hts_pos]
          linarith only [h1, h2]
        have hstep2 : 2 * (s : ℝ) ≤ (ε / 4) ^ 2 * ((Real.exp ((s : ℝ) ^ ν) / 2) / (18 * (2 * β * (s : ℝ)))) := by
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
          have hmul := mul_le_mul_of_nonneg_left hexp_s
            (show (0 : ℝ) ≤ (ε / 4) ^ 2 / (72 * β * (s : ℝ)) by positivity)
          have hLHS : (ε / 4) ^ 2 / (72 * β * (s : ℝ)) * (C_pref * (s : ℝ) ^ 2) = 2 * (s : ℝ) := by
            dsimp only [C_pref]; field_simp [ne_of_gt hε, ne_of_gt hβ_pos, ne_of_gt hs_pos]; ring
          have hRHS : (ε / 4) ^ 2 / (72 * β * (s : ℝ)) * Real.exp ((s : ℝ) ^ ν) =
              (ε / 4) ^ 2 * ((Real.exp ((s : ℝ) ^ ν) / 2) / (18 * (2 * β * (s : ℝ)))) := by
            field_simp [ne_of_gt hβ_pos, ne_of_gt hs_pos]; ring
          linarith only [hmul, hLHS, hRHS]
        linarith only [hlogs_le, hstep, hstep2]
      have hexp_rpow : Real.exp (-((lam s) ^ 2 / (18 * (t s : ℝ)))) ≤ (s : ℝ) ^ (-(1 + (1 : ℝ))) := by
        have h1 : Real.exp (-((lam s) ^ 2 / (18 * (t s : ℝ)))) ≤ Real.exp (-(2 * Real.log (s : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith only [hexp_ge])
        have h2 : Real.exp (-(2 * Real.log (s : ℝ))) = (s : ℝ) ^ (-(1 + (1 : ℝ))) := by
          rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega))]; congr 1; ring
        rwa [h2] at h1
      exact le_trans het (mul_le_mul_of_nonneg_left hexp_rpow (show (0 : ℝ) ≤ 6 by norm_num))
    have hsum := Finset.sum_le_sum heach
    rw [← Finset.mul_sum] at hsum
    have htele := sum_rpow_neg_succ_le_ch zero_lt_one (le_trans hs0_ge2 hs_lo_ge_s0) (r₂ := s_hi)
    have htail : 6 * (1 / 1 * ((s_lo - 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) ≤ γ / 2 := by
      have h1 : ⌈12 / γ⌉₊ + 2 ≤ s_lo :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs_lo_ge_s0))
      have h2 : 12 / γ ≤ ((s_lo - 1 : ℕ) : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
      have hpos : (0 : ℝ) < ((s_lo - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_one, one_mul, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ hpos two_pos]
      have h3 := (div_le_iff₀ hγ).mp h2
      linarith only [h3]
    exact le_trans hunion (le_trans hsum (le_trans (mul_le_mul_of_nonneg_left htele (show (0 : ℝ) ≤ 6 by norm_num)) htail))
  -- Bound Term 2 (`≤ γ / 2`) via `ssrwProb_disjoint_blocks_ch` + `ssrw_small_ball_exp_bounds.1`!
  have hterm2 : ssrwProb m (fun w => ∀ k (hk : k < K),
        E_fail k (fun r => w ⟨t' k + r.val, by
          have := r.isLt; have h1 : t' (k + 1) ≤ t' K := ht_mono _ _ (by omega); omega⟩)) ≤ γ / 2 := by
    rw [ssrwProb_disjoint_blocks_ch K m t' ht'_inc ht'_K_le_m E_fail]
    -- Rewrite `ssrwProb L (E_fail k) = 1 - p k` where `p k = ssrwProb L (stay < Ms (s_lo + k))`!
    let p : ℕ → ℝ := fun k => ssrwProb (t' (k + 1) - t' k)
      (fun w_blk => ∀ i ≤ t' (k + 1) - t' k, |ssrwPos i w_blk| < (Ms (s_lo + k) : ℤ))
    have hcompl : ∀ k ∈ Finset.range K, ssrwProb (t' (k + 1) - t' k) (E_fail k) = 1 - p k :=
      fun k _ => ssrwProb_compl _ _
    rw [Finset.prod_congr rfl hcompl]
    have hprod_le := prod_one_sub_le_exp_neg_sum_ch (Finset.range K) p
      (fun k _ => ssrwProb_le_one _ _)
    -- Lower bound each `p k ≥ ((s_hi + 1 : ℕ) : ℝ) ^ (-α_u)` via `ssrw_chung_block_lower_ch`!
    have hp_ge : ∀ k ∈ Finset.range K, ((s_hi + 1 : ℕ) : ℝ) ^ (-α_u) ≤ p k := by
      intro k hk
      have hk_lt : k < K := Finset.mem_range.mp hk
      set s := s_lo + k
      have hs_mem : s ∈ Finset.Icc s_lo s_hi := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have htb := ht_bounds s hs_mem
      have hL_le : t' (k + 1) - t' k ≤ t (s + 1) := by
        have h1 : t' (k + 1) = t (s + 1) := by dsimp only [t']; congr 1
        omega
      exact ssrw_chung_block_lower_ch hε rfl rfl rfl hκ_pos hκ_lt_κ' hκ'_pos hβ_pos rfl
        hL_le htb.2.2.1 (by omega) (by omega) (Nat.floor_le (le_of_lt (Real.exp_pos _))) rfl
        (hJ_u (t (s + 1)) htb.2.2.2.1)
    have hsum_ge : (K : ℝ) * ((s_hi + 1 : ℕ) : ℝ) ^ (-α_u) ≤ ∑ k ∈ Finset.range K, p k := by
      have h1 := Finset.sum_le_sum hp_ge
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      exact h1
    have hK_ge : (η / 2) * ((s_hi + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      have h1 : (K : ℝ) = ((s_hi + 1 : ℕ) : ℝ) - (s_lo : ℝ) := by
        dsimp only [K]; rw [Nat.cast_sub (by omega)]
      linarith only [h1, hs_lo_le_frac]
    have hsum_ge_log : Real.log (2 / γ) ≤ ∑ k ∈ Finset.range K, p k := by
      have hshi_pos : (0 : ℝ) < ((s_hi + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (η / 2) * ((s_hi + 1 : ℕ) : ℝ) ^ (1 - α_u) ≤ (K : ℝ) * ((s_hi + 1 : ℕ) : ℝ) ^ (-α_u) := by
        have hmul := mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg (le_of_lt hshi_pos) (-α_u))
        have hrpow : ((s_hi + 1 : ℕ) : ℝ) * ((s_hi + 1 : ℕ) : ℝ) ^ (-α_u) = ((s_hi + 1 : ℕ) : ℝ) ^ (1 - α_u) := by
          calc ((s_hi + 1 : ℕ) : ℝ) * ((s_hi + 1 : ℕ) : ℝ) ^ (-α_u)
              = ((s_hi + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((s_hi + 1 : ℕ) : ℝ) ^ (-α_u) := by rw [Real.rpow_one]
            _ = ((s_hi + 1 : ℕ) : ℝ) ^ (1 - α_u) := by rw [← Real.rpow_add hshi_pos, sub_eq_add_neg]
        rw [mul_assoc, hrpow] at hmul; exact hmul
      have h2 : ((2 / η) * B_tail) ^ (1 / (1 - α_u)) ≤ ((s_hi + 1 : ℕ) : ℝ) := by
        have hL2 : ((2 / η) * B_tail) ^ (1 / (1 - α_u)) + 4 ≤ (Real.log (m : ℝ)) ^ (1 / β) :=
          le_trans (le_max_right _ _) hL_ge
        linarith only [hL2, hs_hi1_ge]
      have h3 : (2 / η) * B_tail ≤ ((s_hi + 1 : ℕ) : ℝ) ^ (1 - α_u) := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h2 (show 0 ≤ 1 - α_u by linarith only [hαu_lt1])
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith only [hαu_lt1]), Real.rpow_one] at hpow
      have h4 : B_tail ≤ (η / 2) * ((s_hi + 1 : ℕ) : ℝ) ^ (1 - α_u) := by
        have hmul := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ η / 2 by positivity)
        have hsimp : (η / 2) * ((2 / η) * B_tail) = B_tail := by field_simp [ne_of_gt hη_pos]
        linarith only [hmul, hsimp]
      exact le_trans (le_max_left _ _) (le_trans h4 (le_trans h1 hsum_ge))
    have hexp_half : Real.exp (-(∑ k ∈ Finset.range K, p k)) ≤ γ / 2 := by
      calc Real.exp (-(∑ k ∈ Finset.range K, p k))
          ≤ Real.exp (-Real.log (2 / γ)) := Real.exp_le_exp.mpr (by linarith only [hsum_ge_log])
        _ = γ / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    exact le_trans hprod_le hexp_half
  linarith only [hsplit, hterm1, hterm2]

/-- **Theorem 1.7 (`ssrw_small_ball_single_tendsto_zero`) — Single-Time Small-Ball Vanishing**:
For EVERY fixed constant `C > 0` and tolerance `γ > 0`, there exists `m_min ≥ 16` such that for
ALL `m ≥ m_min`, `ssrwProb m (∀ i ≤ m, |W_i| ≤ C * chungScale m) ≤ γ`.
Used to extend Chung's lower bound across the entire top range `[m_cut, ⌊c log n⌋₊]` (`4.82×` past Terras!). -/
theorem ssrw_small_ball_single_tendsto_zero {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) :
    ∃ m_min : ℕ, 16 ≤ m_min ∧ ∀ {m : ℕ}, m_min ≤ m →
      ssrwProb m (fun w => ∀ i ≤ m, |(ssrwPos i w : ℝ)| ≤ C * chungScale m) ≤ γ := by
  have ⟨J_0, hJ_0⟩ := (Filter.tendsto_atTop_atTop.mp chungScale_tendsto_atTop_ch) (max (2 / C) (4 / C))
  set α : ℝ := Real.pi ^ 2 / (144 * C ^ 2)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  set m_min : ℕ := max 16 (max J_0 (⌈Real.exp ((2 / γ) ^ (1 / α))⌉₊ + 1))
  refine ⟨m_min, le_max_left _ _, fun {m} hm => ?_⟩
  have hm16 : 16 ≤ m := le_trans (le_max_left _ _) hm
  have hmJ : J_0 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hm_exp : Real.exp ((2 / γ) ^ (1 / α)) ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm); omega))
  set M : ℕ := ⌊C * chungScale m⌋₊ + 1
  set M' : ℕ := 2 * M
  have hch_ge : max (2 / C) (4 / C) ≤ chungScale m := hJ_0 m hmJ
  have hCch_ge4 : 4 ≤ C * chungScale m := by
    have := (div_le_iff₀ hC).mp (le_trans (le_max_right _ _) hch_ge); linarith only [this]
  have hM_ge1 : 1 ≤ M := by dsimp only [M]; omega
  have hM_lt_M' : M < M' := by dsimp only [M']; omega
  have hM_gt : C * chungScale m < (M : ℝ) := by dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _
  have hM_le : (M : ℝ) ≤ (3 / 2) * (C * chungScale m) := by
    have h1 : (M : ℝ) ≤ C * chungScale m + 1 := by
      have hnn : 0 ≤ C * chungScale m := by linarith only [hCch_ge4]
      dsimp only [M]; push_cast; linarith [Nat.floor_le hnn]
    linarith only [h1, hCch_ge4]
  have hM'_le : (M' : ℝ) ≤ 3 * (C * chungScale m) := by dsimp only [M']; push_cast; linarith only [hM_le]
  have hM'_ge8 : (8 : ℝ) ≤ (M' : ℝ) := by dsimp only [M']; push_cast; linarith only [hM_gt, hCch_ge4]
  have hpi_le1 : Real.pi / (2 * (M' : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.pi_lt_four, hM'_ge8]
  have hmono : ssrwProb m (fun w => ∀ i ≤ m, |(ssrwPos i w : ℝ)| ≤ C * chungScale m) ≤
      ssrwProb m (fun w => ∀ i ≤ m, |ssrwPos i w| < (M : ℤ)) := by
    apply ssrwProb_mono m; intro w h i hi
    have h1 : |(ssrwPos i w : ℝ)| < (M : ℝ) := lt_of_le_of_lt (h i hi) hM_gt
    exact_mod_cast h1
  have hsb := ssrw_small_ball_exp_bounds.2 m hM_ge1 hM_lt_M' hpi_le1
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ))) := by
    have harg_le : Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ)) ≤ Real.pi / 4 := by
      have h1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      dsimp only [M']; push_cast; nlinarith only [h1, Real.pi_pos]
    have hcos_mono := Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, le_trans harg_le (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ harg_le
    rw [Real.cos_pi_div_four] at hcos_mono
    have hrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      have := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2); rwa [Real.sqrt_one] at this
    linarith only [hcos_mono, hrt2]
  have hll_pos : 0 < Real.log (Real.log (m : ℝ)) := log_log_pos_of_ge_sixteen_ch (by exact_mod_cast hm16)
  have hexp_le : -(Real.pi ^ 2 / 8) * ((m : ℝ) / (M' : ℝ) ^ 2) * (1 - Real.pi ^ 2 / (48 * (M' : ℝ) ^ 2)) ≤
      -(α * Real.log (Real.log (m : ℝ))) := by
    have hcorr : (1 / 2 : ℝ) ≤ 1 - Real.pi ^ 2 / (48 * (M' : ℝ) ^ 2) := by
      have h1 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
      have h2 : Real.pi ^ 2 / (48 * (M' : ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith only [h1, hM'_ge8]
      linarith only [h2]
    have hsq : (M' : ℝ) ^ 2 ≤ 9 * C ^ 2 * ((m : ℝ) / Real.log (Real.log (m : ℝ))) := by
      have h1 := pow_le_pow_left₀ (by linarith only [hM'_ge8]) hM'_le 2
      unfold chungScale at h1
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
      linarith only [h1]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_ge : Real.log (Real.log (m : ℝ)) / (9 * C ^ 2) ≤ (m : ℝ) / (M' : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hsq (le_of_lt hll_pos)
      have h2 : Real.log (Real.log (m : ℝ)) * (9 * C ^ 2 * ((m : ℝ) / Real.log (Real.log (m : ℝ)))) =
          (m : ℝ) * (9 * C ^ 2) := by field_simp [ne_of_gt hll_pos]
      linarith only [h1, h2]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hdiv_ge (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 8)) hcorr
      (by norm_num) (by positivity)
    have hsimp : Real.pi ^ 2 / 8 * (Real.log (Real.log (m : ℝ)) / (9 * C ^ 2)) * (1 / 2) =
        α * Real.log (Real.log (m : ℝ)) := by dsimp only [α]; ring
    linarith only [h1, hsimp]
  have hexp_bound : Real.exp (-(α * Real.log (Real.log (m : ℝ)))) ≤ γ / 2 := by
    have hlog_m : (2 / γ) ^ (1 / α) ≤ Real.log (m : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hm_exp; rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    have h1 : Real.exp (-(α * Real.log (Real.log (m : ℝ)))) = (Real.log (m : ℝ)) ^ (-α) := by
      rw [Real.rpow_def_of_pos hlog_pos]; congr 1; ring
    rw [h1, Real.rpow_neg (le_of_lt hlog_pos), inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _) two_pos]
    have h2 : 2 / γ ≤ (Real.log (m : ℝ)) ^ α := by
      have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hlog_m (le_of_lt hα_pos)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hα_pos), Real.rpow_one] at h3
    have h3 := (div_le_iff₀ hγ).mp h2
    linarith only [h3]
  have hdiv := div_le_div₀ (by positivity) (le_trans (Real.exp_le_exp.mpr hexp_le) hexp_bound)
    (by norm_num : (0 : ℝ) < 1 / 2) hcos_ge
  have hsimp : (γ / 2) / (1 / 2) = γ := by ring
  linarith only [hmono, hsb, hdiv, hsimp]

end DiscreteCosineMartingaleAndSmallBall

/-! ## §2. Unconditional Chung's Other LIL (`π / √8`) for Compressed Collatz (`T^k`) -/

section CompressedChungLIL

open scoped Classical

/-- Centered Compressed Collatz log-orbit drift:
`compDrift j n = log(T^j(n)) - log n + j * (log(4/3) / 2)`. -/
def compDrift (j n : ℕ) : ℝ :=
  Real.log (compIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2)

/-- Exact Chung scaling function for Compressed Collatz `T^k`:
`(log 3 / 2) * √(j / log log j)`. -/
def compChungScale (j : ℕ) : ℝ :=
  (Real.log 3 / 2) * chungScale j

/-- Normalized Chung small-ball minimum for Compressed Collatz `T^k` over `j ∈ [m₁, m₂]`:
`min_{j ∈ [m₁, m₂]} (max_{i ≤ j} |compDrift i n|) / compChungScale j`. -/
def compChungMin (m₁ m₂ n : ℕ) : ℝ :=
  if h : m₁ ≤ m₂ then
    (Finset.Icc m₁ m₂).inf' (Finset.nonempty_Icc.mpr h)
      (fun j => ((Finset.range (j + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero j)) (fun i => |compDrift i n|)) / compChungScale j)
  else 0

/-! #### Reusable Bridges: Normalized `inf'` ↔ Raw Quantifiers, `HasNatDensityOne`, & Terras Coupling -/

private theorem chungMin_abs_sub_le_iff_ch (f sc : ℕ → ℝ) {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂)
    (hsc : ∀ j ∈ Finset.Icc m₁ m₂, 0 < sc j) (c_star ε : ℝ) :
    |(Finset.Icc m₁ m₂).inf' (Finset.nonempty_Icc.mpr h12)
        (fun j => ((Finset.range (j + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero j)) (fun i => |f i|)) / sc j) - c_star| ≤ ε ↔
    ((∀ j ∈ Finset.Icc m₁ m₂, ∃ i ≤ j, (c_star - ε) * sc j ≤ |f i|) ∧
     (∃ j ∈ Finset.Icc m₁ m₂, ∀ i ≤ j, |f i| ≤ (c_star + ε) * sc j)) := by
  rw [abs_sub_le_iff]
  have h1 : c_star - ε ≤ (Finset.Icc m₁ m₂).inf' (Finset.nonempty_Icc.mpr h12)
        (fun j => ((Finset.range (j + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero j)) (fun i => |f i|)) / sc j) ↔
      ∀ j ∈ Finset.Icc m₁ m₂, ∃ i ≤ j, (c_star - ε) * sc j ≤ |f i| := by
    rw [Finset.le_inf'_iff]
    constructor
    · intro hall j hj
      have hdiv := (le_div_iff₀ (hsc j hj)).mp (hall j hj)
      rcases Finset.exists_mem_eq_sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero j)) (fun i => |f i|) with ⟨i, hi, heq⟩
      exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), by linarith only [hdiv, heq]⟩
    · intro hall j hj
      rcases hall j hj with ⟨i, hi, hle⟩
      rw [le_div_iff₀ (hsc j hj)]
      exact le_trans hle (Finset.le_sup' (fun k => |f k|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have h2 : (Finset.Icc m₁ m₂).inf' (Finset.nonempty_Icc.mpr h12)
        (fun j => ((Finset.range (j + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero j)) (fun i => |f i|)) / sc j) ≤ c_star + ε ↔
      ∃ j ∈ Finset.Icc m₁ m₂, ∀ i ≤ j, |f i| ≤ (c_star + ε) * sc j := by
    rw [Finset.inf'_le_iff]
    constructor
    · rintro ⟨j, hj, hle⟩
      refine ⟨j, hj, fun i hi => ?_⟩
      have hsup := (div_le_iff₀ (hsc j hj)).mp hle
      exact le_trans (Finset.le_sup' (fun k => |f k|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) hsup
    · rintro ⟨j, hj, hall⟩
      refine ⟨j, hj, (div_le_iff₀ (hsc j hj)).mpr ?_⟩
      rw [Finset.sup'_le_iff]
      intro i hi
      exact hall i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  constructor
  · intro ⟨hlo, hhi⟩; exact ⟨h1.mp (by linarith only [hhi]), h2.mp (by linarith only [hlo])⟩
  · intro ⟨hlo, hhi⟩; exact ⟨by linarith only [h2.mpr hhi], by linarith only [h1.mpr hlo]⟩

private theorem hasNatDensityOne_of_Icc_tail_ch {P : ℕ → Prop}
    (h : ∀ {γ : ℝ}, 0 < γ → ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
      ∃ (d : DecidablePred P), 1 - γ ≤ ((@Finset.filter _ P d (Finset.Icc 1 X)).card : ℝ) / (X : ℝ)) :
    HasNatDensityOne P := by
  rw [hasNatDensityOne_iff_tendsto_one, Metric.tendsto_atTop]
  intro γ hγ
  rcases h (show 0 < γ / 2 by positivity) with ⟨X₀, hX₀⟩
  refine ⟨max X₀ 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  rcases hX₀ (le_trans (le_max_left _ _) hX) with ⟨d, hd⟩
  have hlo : 1 - γ / 2 ≤ ((@Finset.filter _ P (Classical.decPred P) (Finset.Icc 1 X)).card : ℝ) / (X : ℝ) := by
    have hfeq : @Finset.filter _ P (Classical.decPred P) (Finset.Icc 1 X) = @Finset.filter _ P d (Finset.Icc 1 X) := by
      ext n; simp only [Finset.mem_filter]
    have hcard : (@Finset.filter _ P (Classical.decPred P) (Finset.Icc 1 X)).card =
        (@Finset.filter _ P d (Finset.Icc 1 X)).card := congrArg Finset.card hfeq
    rw [hcard]; exact hd
  have hhi : ((@Finset.filter _ P (Classical.decPred P) (Finset.Icc 1 X)).card : ℝ) / (X : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hX1)]
    have hcard : (@Finset.filter _ P (Classical.decPred P) (Finset.Icc 1 X)).card ≤ (Finset.Icc 1 X).card :=
      @Finset.card_filter_le _ (Finset.Icc 1 X) P (Classical.decPred P)
    have hIcc : (Finset.Icc 1 X).card = X := by simp
    exact_mod_cast (le_trans hcard (le_of_eq hIcc))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hlo, hhi, hγ]

private theorem card_filter_block_compParityVec_ch (m b : ℕ) (Q : (Fin m → Bool) → Prop) :
    ((Finset.Icc (b * 2 ^ m + 1) ((b + 1) * 2 ^ m)).filter (fun n => Q (compParityVec m n))).card =
      ((Finset.univ : Finset (Fin m → Bool)).filter Q).card := by
  set M := 2 ^ m
  have hM_pos : 0 < M := pow_pos (by norm_num) m
  let e1 : Fin M ≃ (Fin m → Bool) := Equiv.ofBijective (fun r : Fin M => compParityVec m r.val) (compParityVec_bijective m)
  refine Finset.card_bij (fun n _ => compParityVec m n) ?_ ?_ ?_
  · intro n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hn).2⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1
    have hmod_eq : (⟨n₁ % M, Nat.mod_lt n₁ hM_pos⟩ : Fin M) = ⟨n₂ % M, Nat.mod_lt n₂ hM_pos⟩ := by
      apply e1.injective
      change compParityVec m (n₁ % 2 ^ m) = compParityVec m (n₂ % 2 ^ m)
      rw [compParityVec_mod, compParityVec_mod]; exact heq
    have hmod : n₁ % M = n₂ % M := congrArg Fin.val hmod_eq
    have hbm : (b + 1) * M = b * M + M := by ring
    have hsub1 : n₁ - b * M ∈ Set.Icc 1 M := ⟨by omega, by omega⟩
    have hsub2 : n₂ - b * M ∈ Set.Icc 1 M := ⟨by omega, by omega⟩
    have hdiv1 : n₁ = b * M + (n₁ - b * M) := by omega
    have hdiv2 : n₂ = b * M + (n₂ - b * M) := by omega
    have hlt1 : n₁ - b * M ≤ M := hsub1.2
    have hlt2 : n₂ - b * M ≤ M := hsub2.2
    have hge1 : 1 ≤ n₁ - b * M := hsub1.1
    have hge2 : 1 ≤ n₂ - b * M := hsub2.1
    have hm1 : n₁ % M = if n₁ - b * M = M then 0 else n₁ - b * M := by
      split_ifs with h
      · have : n₁ = (b + 1) * M := by nlinarith
        rw [this, Nat.mul_mod_left]
      · conv_lhs => rw [hdiv1]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hm2 : n₂ % M = if n₂ - b * M = M then 0 else n₂ - b * M := by
      split_ifs with h
      · have : n₂ = (b + 1) * M := by nlinarith
        rw [this, Nat.mul_mod_left]
      · conv_lhs => rw [hdiv2]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm1, hm2] at hmod
    split_ifs at hmod with ha hb <;> omega
  · intro w hw
    rcases e1.surjective w with ⟨r, hr⟩
    set n : ℕ := if r.val = 0 then (b + 1) * M else b * M + r.val
    have hn_mem : n ∈ Finset.Icc (b * M + 1) ((b + 1) * M) := by
      rw [Finset.mem_Icc]; dsimp only [n]
      have hrlt : r.val < M := r.isLt
      have hbm : (b + 1) * M = b * M + M := by ring
      split_ifs <;> omega
    have hn_mod : n % M = r.val := by
      dsimp only [n]; split_ifs with h0
      · rw [Nat.mul_mod_left, h0]
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hvec : compParityVec m n = w := by
      rw [← compParityVec_mod m n, show n % 2 ^ m = r.val from hn_mod]
      exact hr
    exact ⟨n, Finset.mem_filter.mpr ⟨hn_mem, by rw [hvec]; exact (Finset.mem_filter.mp hw).2⟩, hvec⟩

/-- Exact Terras modular coupling on `[1, X]`:
`|probIcc X (Q ∘ compParityVec m) - ssrwProb m Q| ≤ 2^m / X`. -/
private theorem probIcc_compParityVec_sub_ssrwProb_le_ch {X m : ℕ} (hX : 1 ≤ X)
    (Q : (Fin m → Bool) → Prop) :
    |(((Finset.Icc 1 X).filter (fun n => Q (compParityVec m n))).card : ℝ) / (X : ℝ) - ssrwProb m Q| ≤
      ((2 : ℝ) ^ m) / (X : ℝ) := by
  set M := 2 ^ m
  have hM_pos : 0 < M := pow_pos (by norm_num) m
  set q := X / M
  set r := X % M
  have hX_eq : X = q * M + r := (Nat.div_add_mod' X M).symm
  have hr_lt : r < M := Nat.mod_lt X hM_pos
  set cQ := ((Finset.univ : Finset (Fin m → Bool)).filter Q).card
  have hcQ_le : cQ ≤ M := by
    have h1 : cQ ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    exact h1
  have hfull : ∀ k : ℕ,
      ((Finset.Icc 1 (k * M)).filter (fun n => Q (compParityVec m n))).card = k * cQ := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        have hsplit : Finset.Icc 1 ((k + 1) * M) = Finset.Icc 1 (k * M) ∪ Finset.Icc (k * M + 1) ((k + 1) * M) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]
          have : (k + 1) * M = k * M + M := by ring
          omega
        have hdisj : Disjoint (Finset.Icc 1 (k * M)) (Finset.Icc (k * M + 1) ((k + 1) * M)) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          ih, card_filter_block_compParityVec_ch m k Q]; ring
  have hsplitX : Finset.Icc 1 X = Finset.Icc 1 (q * M) ∪ Finset.Icc (q * M + 1) X := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisjX : Disjoint (Finset.Icc 1 (q * M)) (Finset.Icc (q * M + 1) X) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hcard_eq : ((Finset.Icc 1 X).filter (fun n => Q (compParityVec m n))).card =
      q * cQ + ((Finset.Icc (q * M + 1) X).filter (fun n => Q (compParityVec m n))).card := by
    rw [hsplitX, Finset.filter_union, Finset.card_union_of_disjoint (hdisjX.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      hfull q]
  have hrem_le : ((Finset.Icc (q * M + 1) X).filter (fun n => Q (compParityVec m n))).card ≤ r := by
    have h1 := Finset.card_filter_le (Finset.Icc (q * M + 1) X) (fun n => Q (compParityVec m n))
    have h2 : (Finset.Icc (q * M + 1) X).card = r := by rw [Nat.card_Icc]; omega
    omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hssrw : ssrwProb m Q = (cQ : ℝ) / ((2 : ℝ) ^ m) := rfl
  have hM_cast : (M : ℝ) = (2 : ℝ) ^ m := by dsimp only [M]; norm_cast
  have hX_ssrw : (X : ℝ) * ssrwProb m Q = (q : ℝ) * (cQ : ℝ) + (r : ℝ) * ((cQ : ℝ) / (M : ℝ)) := by
    rw [hssrw, ← hM_cast, show (X : ℝ) = (q : ℝ) * (M : ℝ) + (r : ℝ) by exact_mod_cast hX_eq]
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM_pos)
    field_simp [hMne]
  have hfrac_le1 : (cQ : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hM_pos)]; exact_mod_cast hcQ_le
  have hfrac_nn : 0 ≤ (cQ : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg cQ) (Nat.cast_nonneg M)
  have habs_num : |(((Finset.Icc 1 X).filter (fun n => Q (compParityVec m n))).card : ℝ) - (X : ℝ) * ssrwProb m Q| ≤ (M : ℝ) := by
    rw [hcard_eq, hX_ssrw, abs_le]; push_cast
    have hremR : (((Finset.Icc (q * M + 1) X).filter (fun n => Q (compParityVec m n))).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrem_le
    have hrM : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_of_lt hr_lt)
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hrc_le : (r : ℝ) * ((cQ : ℝ) / (M : ℝ)) ≤ (r : ℝ) := by nlinarith only [hfrac_le1, hr_nn]
    have hrc_nn : 0 ≤ (r : ℝ) * ((cQ : ℝ) / (M : ℝ)) := mul_nonneg hr_nn hfrac_nn
    have hcard_nn : (0 : ℝ) ≤ (((Finset.Icc (q * M + 1) X).filter (fun n => Q (compParityVec m n))).card : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith only [hremR, hrM, hrc_le, hrc_nn, hcard_nn]
  have hdiv : |(((Finset.Icc 1 X).filter (fun n => Q (compParityVec m n))).card : ℝ) / (X : ℝ) - ssrwProb m Q| =
      |(((Finset.Icc 1 X).filter (fun n => Q (compParityVec m n))).card : ℝ) - (X : ℝ) * ssrwProb m Q| / (X : ℝ) := by
    calc |(((Finset.Icc 1 X).filter (fun n => Q (compParityVec m n))).card : ℝ) / (X : ℝ) - ssrwProb m Q|
        = |((((Finset.Icc 1 X).filter (fun n => Q (compParityVec m n))).card : ℝ) - (X : ℝ) * ssrwProb m Q) / (X : ℝ)| := by
          rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hX_pos)]
      _ = |(((Finset.Icc 1 X).filter (fun n => Q (compParityVec m n))).card : ℝ) - (X : ℝ) * ssrwProb m Q| / (X : ℝ) := by
          rw [abs_div, abs_of_pos hX_pos]
  rw [hdiv, ← hM_cast]
  exact div_le_div_of_nonneg_right habs_num (le_of_lt hX_pos)

/-! #### Exact Compressed Collatz Centering & Deterministic Orbit Lower Bound -/

private theorem compStep_pos_ch {x : ℕ} (hx : 1 ≤ x) : 1 ≤ compStep x := by
  unfold compStep; split_ifs <;> omega

private theorem compIter_pos_ch {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : 1 ≤ compIter j n := by
  induction j with
  | zero => simpa [compIter_zero] using hn
  | succ j ih => rw [compIter_succ']; exact compStep_pos_ch ih

private theorem compIter_ge_div_pow_two_ch (n j : ℕ) :
    (n : ℝ) / (2 : ℝ) ^ j ≤ (compIter j n : ℝ) := by
  induction j with
  | zero => simp [compIter_zero]
  | succ j ih =>
      rw [compIter_succ', pow_succ, ← div_div]
      have hstep : (compIter j n : ℝ) / 2 ≤ (compStep (compIter j n) : ℝ) := by
        unfold compStep; split_ifs with hev
        · have h2 : 2 * (compIter j n / 2) = compIter j n := by omega
          have h2R : (2 : ℝ) * ((compIter j n / 2 : ℕ) : ℝ) = (compIter j n : ℝ) := by exact_mod_cast h2
          linarith only [h2R]
        · have h2 : 2 * ((3 * compIter j n + 1) / 2) = 3 * compIter j n + 1 := by omega
          have h2R : (2 : ℝ) * (((3 * compIter j n + 1) / 2 : ℕ) : ℝ) = 3 * (compIter j n : ℝ) + 1 := by exact_mod_cast h2
          have hnn : (0 : ℝ) ≤ (compIter j n : ℝ) := Nat.cast_nonneg _
          linarith only [h2R, hnn]
      exact le_trans (div_le_div_of_nonneg_right ih (by norm_num)) hstep

private theorem compStep_drift_diff_ch {x : ℕ} (hx : 1 ≤ x) :
    0 ≤ Real.log (compStep x : ℝ) - Real.log (x : ℝ) + Real.log (4 / 3 : ℝ) / 2 -
          (Real.log 3 / 2) * (ssrwStep (decide (x % 2 = 1)) : ℝ) ∧
    Real.log (compStep x : ℝ) - Real.log (x : ℝ) + Real.log (4 / 3 : ℝ) / 2 -
          (Real.log 3 / 2) * (ssrwStep (decide (x % 2 = 1)) : ℝ) ≤ 1 / (3 * (x : ℝ)) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  by_cases hev : x % 2 = 0
  · have hdec : decide (x % 2 = 1) = false := by simp [hev]
    have hstep : (compStep x : ℝ) = (x : ℝ) / 2 := by
      unfold compStep; simp only [hev, ↓reduceIte]
      have h2 : 2 * (x / 2) = x := by omega
      have h2R : (2 : ℝ) * ((x / 2 : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast h2
      linarith only [h2R]
    rw [hdec, hstep, Real.log_div (ne_of_gt hx_pos) two_ne_zero, hlog43]
    have hst : (ssrwStep false : ℝ) = -1 := by simp [ssrwStep]
    rw [hst]
    have hzero : Real.log (x : ℝ) - Real.log 2 - Real.log (x : ℝ) + (2 * Real.log 2 - Real.log 3) / 2 -
        Real.log 3 / 2 * -1 = 0 := by ring
    rw [hzero]; exact ⟨le_rfl, by positivity⟩
  · have hodd : x % 2 = 1 := by omega
    have hdec : decide (x % 2 = 1) = true := by simp [hodd]
    have hstep : (compStep x : ℝ) = (3 / 2 : ℝ) * (x : ℝ) * (1 + 1 / (3 * (x : ℝ))) := by
      unfold compStep; simp only [hev, ↓reduceIte]
      have h2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      have h2R : (2 : ℝ) * (((3 * x + 1) / 2 : ℕ) : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast h2
      field_simp [ne_of_gt hx_pos]; linarith only [h2R]
    have h1u_pos : 0 < 1 + 1 / (3 * (x : ℝ)) := by positivity
    rw [hdec, hstep, Real.log_mul (by positivity) (ne_of_gt h1u_pos),
      Real.log_mul (by norm_num) (ne_of_gt hx_pos),
      Real.log_div (by norm_num) (by norm_num), hlog43]
    have hst : (ssrwStep true : ℝ) = 1 := by simp [ssrwStep]
    rw [hst]
    have heq : Real.log 3 - Real.log 2 + Real.log (x : ℝ) + Real.log (1 + 1 / (3 * (x : ℝ))) -
        Real.log (x : ℝ) + (2 * Real.log 2 - Real.log 3) / 2 - Real.log 3 / 2 * 1 =
        Real.log (1 + 1 / (3 * (x : ℝ))) := by ring
    rw [heq]
    refine ⟨Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (3 * (x : ℝ)) by positivity]), ?_⟩
    have hle := Real.log_le_sub_one_of_pos h1u_pos
    linarith only [hle]

/-- **Theorem 2.1 (`compDrift_sub_ssrwPos_bounds`) — Exact Centering Identity for Compressed Collatz `T^k`**:
For every `n ≥ 1` and `j ≤ m`:
`0 ≤ compDrift j n - (log 3 / 2) * W_j(compParityVec m n) ≤ ∑_{i < j} 1 / (3 * T^i(n))`. -/
theorem compDrift_sub_ssrwPos_bounds {n m j : ℕ} (hn : 1 ≤ n) (hjm : j ≤ m) :
    0 ≤ compDrift j n - (Real.log 3 / 2) * (ssrwPos j (compParityVec m n) : ℝ) ∧
    compDrift j n - (Real.log 3 / 2) * (ssrwPos j (compParityVec m n) : ℝ) ≤
      ∑ i ∈ Finset.range j, 1 / (3 * (compIter i n : ℝ)) := by
  induction j with
  | zero =>
      simp [compDrift, compIter_zero, ssrwPos_zero]
  | succ j ih =>
      have ⟨hlo, hhi⟩ := ih (by omega)
      have hstep := compStep_drift_diff_ch (compIter_pos_ch hn j)
      have hpos_succ : ssrwPos (j + 1) (compParityVec m n) =
          ssrwPos j (compParityVec m n) + ssrwStep (decide (compIter j n % 2 = 1)) := by
        rw [ssrwPos_succ (by omega : j < m)]; rfl
      have hdrift_succ : compDrift (j + 1) n = compDrift j n +
          (Real.log (compStep (compIter j n) : ℝ) - Real.log (compIter j n : ℝ) + Real.log (4 / 3 : ℝ) / 2) := by
        unfold compDrift; rw [compIter_succ']; push_cast; ring
      rw [hdrift_succ, hpos_succ, Int.cast_add, mul_add, Finset.sum_range_succ]
      constructor <;> linarith only [hlo, hhi, hstep.1, hstep.2]

/-- Deterministic transfer from an SSRW Chung event on `Fin m_cut → Bool` to any process `f`
tracking `σ * ssrwPos j w` within error `E` up to `m_cut`! Reusable across `T^k`, `C^k`, and `S^k`. -/
private theorem chung_det_transfer_ch {a_lo a_X m_cut_lo m_cut b_X a b : ℕ}
    {c_star ε σ R E C_top : ℝ} (f : ℕ → ℝ) (w : Fin m_cut → Bool)
    (hcstar_pos : 0 < c_star) (hε : 0 < ε) (hσ_pos : 0 < σ) (hR_pos : 0 < R)
    (ha_lo_16 : 16 ≤ a_lo) (ha_ge : a_lo ≤ a) (ha_le : a ≤ a_X)
    (haX_le_cutlo : a_X ≤ m_cut_lo) (hcutlo_le_cut : m_cut_lo ≤ m_cut)
    (hb_ge : m_cut_lo ≤ b) (hb_le : b ≤ b_X) (hbX_le : (b_X : ℝ) ≤ R * (m_cut : ℝ))
    (hCtop_ge : (c_star + 1) * Real.sqrt R + 2 ≤ C_top)
    (hE_eps : ∀ j, a_lo ≤ j → E ≤ (ε / 2) * (σ * chungScale j))
    (hE_sig : E ≤ σ * chungScale m_cut)
    (herr : ∀ i ≤ m_cut, |f i - σ * (ssrwPos i w : ℝ)| ≤ E)
    (hnot1 : ∀ j ∈ Finset.Icc a_lo m_cut, ∃ i ≤ j, (c_star - ε / 2) * chungScale j < |(ssrwPos i w : ℝ)|)
    (hnot2 : ∃ i ≤ m_cut, C_top * chungScale m_cut < |(ssrwPos i w : ℝ)|)
    (hnot3 : ∃ j ∈ Finset.Icc a_X m_cut_lo, ∀ i ≤ j, |(ssrwPos i w : ℝ)| ≤ (c_star + ε / 2) * chungScale j) :
    (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (c_star - ε) * (σ * chungScale j) ≤ |f i|) ∧
    (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |f i| ≤ (c_star + ε) * (σ * chungScale j)) := by
  have ha_lo_le_aX : a_lo ≤ a_X := le_trans ha_ge ha_le
  have hlower : ∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (c_star - ε) * (σ * chungScale j) ≤ |f i| := by
    intro j hj
    have hj_lo : a ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_hi : j ≤ b := (Finset.mem_Icc.mp hj).2
    have hE1 : E ≤ (ε / 2) * (σ * chungScale j) := hE_eps j (le_trans ha_ge hj_lo)
    by_cases hj_cut : j ≤ m_cut
    · rcases hnot1 j (Finset.mem_Icc.mpr ⟨le_trans ha_ge hj_lo, hj_cut⟩) with ⟨i, hi, hbig⟩
      refine ⟨i, hi, ?_⟩
      have hei := herr i (le_trans hi hj_cut)
      have htri : σ * |(ssrwPos i w : ℝ)| - E ≤ |f i| := by
        have h1 := abs_sub_abs_le_abs_sub (σ * (ssrwPos i w : ℝ)) (f i)
        rw [abs_mul, abs_of_pos hσ_pos, abs_sub_comm] at h1
        linarith only [h1, hei]
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hbig) (le_of_lt hσ_pos)
      linarith only [htri, hmul, hE1, show σ * ((c_star - ε / 2) * chungScale j) = (c_star - ε / 2) * (σ * chungScale j) by ring]
    · rcases hnot2 with ⟨i, hi, hbig⟩
      refine ⟨i, by omega, ?_⟩
      have hei := herr i hi
      have htri : σ * |(ssrwPos i w : ℝ)| - E ≤ |f i| := by
        have h1 := abs_sub_abs_le_abs_sub (σ * (ssrwPos i w : ℝ)) (f i)
        rw [abs_mul, abs_of_pos hσ_pos, abs_sub_comm] at h1
        linarith only [h1, hei]
      have hch_ratio : chungScale j ≤ Real.sqrt R * chungScale m_cut := by
        unfold chungScale
        rw [← Real.sqrt_mul (le_of_lt hR_pos)]
        apply Real.sqrt_le_sqrt
        have hll_pos : 0 < Real.log (Real.log (m_cut : ℝ)) :=
          log_log_pos_of_ge_sixteen_ch (by exact_mod_cast (show 16 ≤ m_cut by omega))
        have hll_le : Real.log (Real.log (m_cut : ℝ)) ≤ Real.log (Real.log (j : ℝ)) := by
          apply Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < m_cut by omega)))
          exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
        have hj_le : (j : ℝ) ≤ R * (m_cut : ℝ) :=
          le_trans (Nat.cast_le.mpr (le_trans hj_hi hb_le)) hbX_le
        rw [show R * ((m_cut : ℝ) / Real.log (Real.log (m_cut : ℝ))) = (R * (m_cut : ℝ)) / Real.log (Real.log (m_cut : ℝ)) by ring]
        exact div_le_div₀ (by positivity) hj_le hll_pos hll_le
      have hscj_pos : 0 < σ * chungScale j := mul_pos hσ_pos (chungScale_pos_of_ge_sixteen_ch (by omega))
      have hchm_pos : 0 < chungScale m_cut := chungScale_pos_of_ge_sixteen_ch (by omega)
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hbig) (le_of_lt hσ_pos)
      have hmul2 := mul_le_mul_of_nonneg_left hch_ratio (show 0 ≤ σ * (c_star + 1) by positivity)
      have hCtop_mul := mul_le_mul_of_nonneg_right hCtop_ge (show 0 ≤ σ * chungScale m_cut by positivity)
      nlinarith only [htri, hmul, hmul2, hCtop_mul, hE_sig, hscj_pos, hchm_pos, hσ_pos, hcstar_pos, hε]
  have hupper : ∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |f i| ≤ (c_star + ε) * (σ * chungScale j) := by
    rcases hnot3 with ⟨j, hj, hall⟩
    have hj_lo : a_X ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_hi : j ≤ m_cut_lo := (Finset.mem_Icc.mp hj).2
    refine ⟨j, Finset.mem_Icc.mpr ⟨le_trans ha_le hj_lo, le_trans hj_hi hb_ge⟩, fun i hi => ?_⟩
    have hei := herr i (le_trans hi (le_trans hj_hi hcutlo_le_cut))
    have htri : |f i| ≤ σ * |(ssrwPos i w : ℝ)| + E := by
      have h1 := abs_add_le (f i - σ * (ssrwPos i w : ℝ)) (σ * (ssrwPos i w : ℝ))
      rw [sub_add_cancel, abs_mul, abs_of_pos hσ_pos] at h1
      linarith only [h1, hei]
    have hE1 : E ≤ (ε / 2) * (σ * chungScale j) := hE_eps j (le_trans ha_lo_le_aX hj_lo)
    have hmul := mul_le_mul_of_nonneg_left (hall i hi) (le_of_lt hσ_pos)
    linarith only [htri, hmul, hE1, show σ * ((c_star + ε / 2) * chungScale j) = (c_star + ε / 2) * (σ * chungScale j) by ring]
  exact ⟨hlower, hupper⟩

private theorem probIcc_good_ge_of_bad_sub_ch {X m_cut N_lo : ℕ} {γ : ℝ}
    (hX1 : 1 ≤ X) (Good : ℕ → Prop) [DecidablePred Good] (BadW : (Fin m_cut → Bool) → Prop)
    (himp : ∀ n ∈ Finset.Icc N_lo X, ¬ BadW (compParityVec m_cut n) → Good n)
    (hNlo : (N_lo : ℝ) / (X : ℝ) ≤ γ / 6)
    (hBadW : ssrwProb m_cut BadW ≤ γ / 2)
    (hterras_err : (2 : ℝ) ^ m_cut / (X : ℝ) ≤ γ / 6)
    (hγ : 0 < γ) :
    1 - γ ≤ (((Finset.Icc 1 X).filter Good).card : ℝ) / (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hbad_sub : (Finset.Icc 1 X).filter (fun n => ¬ Good n) ⊆
      Finset.Icc 1 (N_lo - 1) ∪ (Finset.Icc 1 X).filter (fun n => BadW (compParityVec m_cut n)) := by
    intro n hn
    have hn_mem := (Finset.mem_filter.mp hn).1
    have hngood := (Finset.mem_filter.mp hn).2
    rw [Finset.mem_union]
    by_cases hlt : n < N_lo
    · left; rw [Finset.mem_Icc]; have := Finset.mem_Icc.mp hn_mem; omega
    · right; refine Finset.mem_filter.mpr ⟨hn_mem, ?_⟩
      by_contra hnbad
      exact hngood (himp n (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hn_mem).2⟩) hnbad)
  have hbad_card : (((Finset.Icc 1 X).filter (fun n => ¬ Good n)).card : ℝ) ≤
      (N_lo : ℝ) + (((Finset.Icc 1 X).filter (fun n => BadW (compParityVec m_cut n))).card : ℝ) := by
    have h1 := Finset.card_le_card hbad_sub
    have h2 := Finset.card_union_le (Finset.Icc 1 (N_lo - 1)) ((Finset.Icc 1 X).filter (fun n => BadW (compParityVec m_cut n)))
    have h3 : (Finset.Icc 1 (N_lo - 1)).card ≤ N_lo := by rw [Nat.card_Icc]; omega
    exact_mod_cast (le_trans h1 (le_trans h2 (Nat.add_le_add_right h3 _)))
  have hcompl_card : (((Finset.Icc 1 X).filter Good).card : ℝ) +
      (((Finset.Icc 1 X).filter (fun n => ¬ Good n)).card : ℝ) = (X : ℝ) := by
    have hunion : (Finset.Icc 1 X).filter Good ∪ (Finset.Icc 1 X).filter (fun n => ¬ Good n) = Finset.Icc 1 X := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint ((Finset.Icc 1 X).filter Good) ((Finset.Icc 1 X).filter (fun n => ¬ Good n)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hcard : ((Finset.Icc 1 X).filter Good).card + ((Finset.Icc 1 X).filter (fun n => ¬ Good n)).card = X := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]; simp
    exact_mod_cast hcard
  have hterras := probIcc_compParityVec_sub_ssrwProb_le_ch hX1 BadW
  have hter_le : (((Finset.Icc 1 X).filter (fun n => BadW (compParityVec m_cut n))).card : ℝ) / (X : ℝ) -
      ssrwProb m_cut BadW ≤ (2 : ℝ) ^ m_cut / (X : ℝ) := (abs_le.mp hterras).2
  have hbad_div : (((Finset.Icc 1 X).filter (fun n => ¬ Good n)).card : ℝ) / (X : ℝ) ≤ γ := by
    have h1 : (((Finset.Icc 1 X).filter (fun n => ¬ Good n)).card : ℝ) / (X : ℝ) ≤
        (N_lo : ℝ) / (X : ℝ) + (((Finset.Icc 1 X).filter (fun n => BadW (compParityVec m_cut n))).card : ℝ) / (X : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hbad_card (le_of_lt hX_pos)
    linarith only [h1, hter_le, hNlo, hBadW, hterras_err, hγ]
  have hgood_div : (((Finset.Icc 1 X).filter Good).card : ℝ) / (X : ℝ) =
      1 - (((Finset.Icc 1 X).filter (fun n => ¬ Good n)).card : ℝ) / (X : ℝ) := by
    field_simp [ne_of_gt hX_pos]; linarith only [hcompl_card]
  linarith only [hgood_div, hbad_div]

private theorem comp_orbit_err_le_one_ch {X m_cut N_lo : ℕ} {c₁ : ℝ}
    (hX1 : 1 ≤ X) (hc₁_pos : 0 < c₁) (hm_pos_nat : 1 ≤ m_cut)
    (hL16 : 16 ≤ Real.log (X : ℝ)) (hL100 : 100 * c₁ + 10 ≤ Real.log (X : ℝ))
    (hm_le_cL : (m_cut : ℝ) ≤ c₁ * Real.log (X : ℝ))
    (h2m_le : (2 : ℝ) ^ m_cut ≤ (X : ℝ) ^ (1 / 3 : ℝ))
    (hNlo : N_lo = ⌈(X : ℝ) / Real.log (X : ℝ)⌉₊)
    {n j : ℕ} (hn : n ∈ Finset.Icc N_lo X) (hj : j ≤ m_cut) :
    |compDrift j n - (Real.log 3 / 2) * (ssrwPos j (compParityVec m_cut n) : ℝ)| ≤ 1 := by
  set L : ℝ := Real.log (X : ℝ)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hL_pos : 0 < L := by linarith only [hL16]
  have hn_ge : (X : ℝ) / L ≤ (n : ℝ) := by
    rw [hNlo] at hn; exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
  have hn1 : 1 ≤ n := by
    have hXL : 1 ≤ (X : ℝ) / L := by
      rw [one_le_div hL_pos]; linarith [Real.log_le_sub_one_of_pos hX_pos]
    exact_mod_cast (le_trans hXL hn_ge)
  have hbounds := compDrift_sub_ssrwPos_bounds hn1 hj
  rw [abs_of_nonneg hbounds.1]
  have hX23_big : c₁ * L ^ 2 ≤ (X : ℝ) ^ (2 / 3 : ℝ) := by
    rw [Real.rpow_def_of_pos hX_pos, show Real.log (X : ℝ) * (2 / 3 : ℝ) = (2 / 3 : ℝ) * L by dsimp only [L]; ring]
    have h1 : ((2 / 9 : ℝ) * L) ^ 3 ≤ Real.exp ((2 / 3 : ℝ) * L) := by
      have hbase : (2 / 9 : ℝ) * L ≤ Real.exp ((2 / 9 : ℝ) * L) := by
        linarith [Real.add_one_le_exp ((2 / 9 : ℝ) * L)]
      have hpow := pow_le_pow_left₀ (by positivity) hbase 3
      rw [← Real.exp_nat_mul] at hpow
      have heq : (3 : ℕ) * ((2 / 9 : ℝ) * L) = (2 / 3 : ℝ) * L := by push_cast; ring
      rwa [heq] at hpow
    have h8 : c₁ ≤ (8 / 729 : ℝ) * L := by linarith only [hL100, hc₁_pos]
    have hmul := mul_le_mul_of_nonneg_right h8 (sq_nonneg L)
    have hcube : c₁ * L ^ 2 ≤ ((2 / 9 : ℝ) * L) ^ 3 := by
      linarith only [hmul, show ((2 / 9 : ℝ) * L) ^ 3 = (8 / 729 : ℝ) * L * L ^ 2 by ring]
    exact le_trans hcube h1
  have hX_split : (X : ℝ) / (X : ℝ) ^ (1 / 3 : ℝ) = (X : ℝ) ^ (2 / 3 : ℝ) := by
    calc (X : ℝ) / (X : ℝ) ^ (1 / 3 : ℝ) = (X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = (X : ℝ) ^ ((1 : ℝ) - 1 / 3) := by rw [← Real.rpow_sub hX_pos]
      _ = (X : ℝ) ^ (2 / 3 : ℝ) := by norm_num
  have hterm_le : ∀ i ∈ Finset.range j, 1 / (3 * (compIter i n : ℝ)) ≤ 1 / (m_cut : ℝ) := by
    intro i hi
    have hi_lt : i < m_cut := lt_of_lt_of_le (Finset.mem_range.mp hi) hj
    have hcomp_ge : (n : ℝ) / (2 : ℝ) ^ m_cut ≤ (compIter i n : ℝ) := by
      have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m_cut := pow_le_pow_right₀ (by norm_num) (le_of_lt hi_lt)
      exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hpow)
        (compIter_ge_div_pow_two_ch n i)
    have h1 : (X : ℝ) ^ (2 / 3 : ℝ) / L ≤ (n : ℝ) / (2 : ℝ) ^ m_cut := by
      have hdiv1 : (X : ℝ) / L / (X : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ m_cut := by
        have h2 := mul_le_mul_of_nonneg_right hn_ge (show 0 ≤ 1 / (2 : ℝ) ^ m_cut by positivity)
        have h3 := div_le_div_of_nonneg_left (show 0 ≤ (X : ℝ) / L by positivity) (by positivity) h2m_le
        linarith only [h2, h3, show (X : ℝ) / L * (1 / (2 : ℝ) ^ m_cut) = (X : ℝ) / L / (2 : ℝ) ^ m_cut by ring,
          show (n : ℝ) * (1 / (2 : ℝ) ^ m_cut) = (n : ℝ) / (2 : ℝ) ^ m_cut by ring]
      have h4 : (X : ℝ) / L / (X : ℝ) ^ (1 / 3 : ℝ) = (X : ℝ) ^ (2 / 3 : ℝ) / L := by
        rw [div_right_comm, hX_split]
      linarith only [hdiv1, h4]
    have hm_le_X23 : (m_cut : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) / L := by
      rw [le_div_iff₀ hL_pos]; nlinarith only [hm_le_cL, hX23_big, hL_pos]
    have hcomp_ge2 : (m_cut : ℝ) ≤ (compIter i n : ℝ) := le_trans hm_le_X23 (le_trans h1 hcomp_ge)
    have hm_pos : (0 : ℝ) < (m_cut : ℝ) := Nat.cast_pos.mpr hm_pos_nat
    exact div_le_div_of_nonneg_left zero_le_one hm_pos (by linarith only [hcomp_ge2, hm_pos])
  have hsum := Finset.sum_le_sum hterm_le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hj_le_m : (j : ℝ) * (1 / (m_cut : ℝ)) ≤ 1 := by
    have hm_pos : (0 : ℝ) < (m_cut : ℝ) := Nat.cast_pos.mpr hm_pos_nat
    rw [mul_one_div, div_le_one hm_pos]; exact_mod_cast hj
  exact le_trans hbounds.2 (le_trans hsum hj_le_m)

private theorem ssrw_chung_bad_union_ch {a_lo a_X m_cut_lo m_cut : ℕ} {ε γ C_top : ℝ}
    (hm_lo : ssrwProb m_cut (fun w => ∃ j ∈ Finset.Icc a_lo m_cut, ∀ i ≤ j,
      |(ssrwPos i w : ℝ)| ≤ (Real.pi / Real.sqrt 8 - ε / 2) * chungScale j) ≤ γ / 6)
    (hm_top : ssrwProb m_cut (fun w => ∀ i ≤ m_cut, |(ssrwPos i w : ℝ)| ≤ C_top * chungScale m_cut) ≤ γ / 6)
    (hm_up : ssrwProb m_cut_lo (fun w => ∀ j ∈ Finset.Icc a_X m_cut_lo, ∃ i ≤ j,
      (Real.pi / Real.sqrt 8 + ε / 2) * chungScale j < |(ssrwPos i w : ℝ)|) ≤ γ / 6)
    (hcut : m_cut_lo ≤ m_cut) :
    ssrwProb m_cut (fun w =>
      (∃ j ∈ Finset.Icc a_lo m_cut, ∀ i ≤ j, |(ssrwPos i w : ℝ)| ≤ (Real.pi / Real.sqrt 8 - ε / 2) * chungScale j) ∨
      (∀ i ≤ m_cut, |(ssrwPos i w : ℝ)| ≤ C_top * chungScale m_cut) ∨
      (∀ j ∈ Finset.Icc a_X m_cut_lo, ∃ i ≤ j, (Real.pi / Real.sqrt 8 + ε / 2) * chungScale j < |(ssrwPos i w : ℝ)|)) ≤ γ / 2 := by
  have h3 : ssrwProb m_cut (fun w => ∀ j ∈ Finset.Icc a_X m_cut_lo, ∃ i ≤ j,
        (Real.pi / Real.sqrt 8 + ε / 2) * chungScale j < |(ssrwPos i w : ℝ)|) ≤ γ / 6 := by
    have hproj : ssrwProb m_cut (fun w => ∀ j ∈ Finset.Icc a_X m_cut_lo, ∃ i ≤ j,
          (Real.pi / Real.sqrt 8 + ε / 2) * chungScale j < |(ssrwPos i w : ℝ)|) =
        ssrwProb m_cut_lo (fun w => ∀ j ∈ Finset.Icc a_X m_cut_lo, ∃ i ≤ j,
          (Real.pi / Real.sqrt 8 + ε / 2) * chungScale j < |(ssrwPos i w : ℝ)|) := by
      rw [ssrwProb_proj_prefix_ch hcut]
      apply ssrwProb_congr; intro w
      have heq : ∀ i ≤ m_cut_lo, ssrwPos i (fun k : Fin m_cut_lo => w ⟨k.val, lt_of_lt_of_le k.isLt hcut⟩) = ssrwPos i w := by
        intro i hi; unfold ssrwPos
        refine Finset.sum_nbij (fun k : Fin m_cut_lo => ⟨k.val, lt_of_lt_of_le k.isLt hcut⟩) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
        · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
        · intro k hk; have hki : k.val < i := (Finset.mem_filter.mp hk).2
          exact ⟨⟨k.val, lt_of_lt_of_le hki hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩, Fin.ext rfl⟩
        · intro k _; rfl
      constructor
      · intro h j hj; rcases h j hj with ⟨i, hi, hlt⟩
        exact ⟨i, hi, by rw [heq i (le_trans hi (Finset.mem_Icc.mp hj).2)]; exact hlt⟩
      · intro h j hj; rcases h j hj with ⟨i, hi, hlt⟩
        exact ⟨i, hi, by rw [← heq i (le_trans hi (Finset.mem_Icc.mp hj).2)]; exact hlt⟩
    rw [hproj]; exact hm_up
  have hu1 := ssrwProb_union_le m_cut
    (fun w => ∃ j ∈ Finset.Icc a_lo m_cut, ∀ i ≤ j, |(ssrwPos i w : ℝ)| ≤ (Real.pi / Real.sqrt 8 - ε / 2) * chungScale j)
    (fun w => (∀ i ≤ m_cut, |(ssrwPos i w : ℝ)| ≤ C_top * chungScale m_cut) ∨
      (∀ j ∈ Finset.Icc a_X m_cut_lo, ∃ i ≤ j, (Real.pi / Real.sqrt 8 + ε / 2) * chungScale j < |(ssrwPos i w : ℝ)|))
  have hu2 := ssrwProb_union_le m_cut
    (fun w => ∀ i ≤ m_cut, |(ssrwPos i w : ℝ)| ≤ C_top * chungScale m_cut)
    (fun w => ∀ j ∈ Finset.Icc a_X m_cut_lo, ∃ i ≤ j, (Real.pi / Real.sqrt 8 + ε / 2) * chungScale j < |(ssrwPos i w : ℝ)|)
  linarith only [hu1, hu2, hm_lo, hm_top, h3]

/-- **Theorem 2.2 (`compressed_chung_lil_Icc`) — Unconditional Compressed Collatz Chung's Other LIL on `[1, X]`**:
For EVERY `c > 0` (covering the full `4.82×`-past-Terras range `0 < c < 2 / log(4/3)`), EVERY `ε > 0`,
and EVERY `γ > 0`, there exists `X₀` such that for all `X ≥ X₀`, at least `(1 - γ) * X` integers
`n ∈ [1, X]` satisfy BOTH the raw unfolded Chung small-ball LIL AND
`|compChungMin ⌊(log n)^(1/4)⌋₊ ⌊c log n⌋₊ n - π / √8| ≤ ε` at scale `(log 3 / 2) √(j / log log j)`. -/
theorem compressed_chung_lil_Icc {c ε γ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
      1 - γ ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
          let b := ⌊c * Real.log (n : ℝ)⌋₊
          (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * compChungScale j ≤ |compDrift i n|) ∧
          (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |compDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * compChungScale j) ∧
          |compChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε)).card : ℝ) / (X : ℝ) := by
  set c_star : ℝ := Real.pi / Real.sqrt 8
  have hcstar_pos : 0 < c_star := by dsimp only [c_star]; positivity
  set σ : ℝ := Real.log 3 / 2
  have hσ_pos : 0 < σ := by
    dsimp only [σ]; exact div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3)) two_pos
  set c₁ : ℝ := min c (1 / (3 * Real.log 2))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₁_pos : 0 < c₁ := lt_min hc (by positivity)
  have hc₁_le_c : c₁ ≤ c := min_le_left _ _
  have hc₁_le_terras : c₁ ≤ 1 / (3 * Real.log 2) := min_le_right _ _
  set C_top : ℝ := (c_star + 1) * Real.sqrt (2 * c / c₁) + 2
  have hCtop_pos : 0 < C_top := by dsimp only [C_top]; positivity
  -- Invoke the three §1 SSRW Chung LIL theorems with tolerance `γ / 6` each!
  rcases ssrw_chung_lil_lower (show 0 < ε / 2 by positivity) (show 0 < γ / 6 by positivity) with ⟨m_lo, hm_lo16, hm_lo⟩
  rcases ssrw_small_ball_single_tendsto_zero hCtop_pos (show 0 < γ / 6 by positivity) with ⟨m_top, hm_top16, hm_top⟩
  rcases ssrw_chung_lil_upper (show 0 < ε / 2 by positivity) (show 0 < γ / 6 by positivity)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) with ⟨m_up, hm_up16, hm_up⟩
  rcases (Filter.tendsto_atTop_atTop.mp chungScale_tendsto_atTop_ch) (max (2 / (ε * σ)) (2 / σ)) with ⟨J_err, hJ_err⟩
  -- Choose `L₀` large enough so all asymptotic window & error bounds hold for `L = log X ≥ L₀`!
  set M_lo : ℕ := max 16 (max m_lo J_err)
  set M_cut : ℕ := max 16 (max m_up m_top)
  set L₀ : ℝ := max (max 16 (max (12 / γ) (100 * c₁ + 10)))
    (max (2 * ((M_lo : ℝ) + 1) ^ 4)
      (max ((2 / c₁) * ((M_cut : ℝ) + 1)) (max (4 / c₁) ((4 / c₁) ^ 2))))
  have hL0_ge16 : 16 ≤ L₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨⌈Real.exp L₀⌉₊ + 2, fun {X} hX => ?_⟩
  have hX_ge_exp : Real.exp L₀ ≤ (X : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L₀ ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hX_ge_exp; rwa [Real.log_exp] at h1
  have hL_ge16 : 16 ≤ L := le_trans hL0_ge16 hL_ge
  have hL_pos : 0 < L := by linarith only [hL_ge16]
  have hlogL_le : Real.log L ≤ L / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
    have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
      calc Real.log L = Real.log (Real.sqrt L ^ 2) := by rw [Real.sq_sqrt (le_of_lt hL_pos)]
        _ = 2 * Real.log (Real.sqrt L) := by rw [Real.log_pow]; norm_num
    have h4 : (4 : ℝ) ≤ Real.sqrt L := by
      have := Real.sqrt_le_sqrt hL_ge16
      rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (le_of_lt hL_pos)
    nlinarith only [h1, h2, h4, hsq]
  -- Window parameters on `Fin m_cut → Bool`:
  set a_lo : ℕ := ⌊(L / 2) ^ (1 / 4 : ℝ)⌋₊
  set a_X : ℕ := ⌊L ^ (1 / 4 : ℝ)⌋₊
  set m_cut_lo : ℕ := ⌊(c₁ / 2) * L⌋₊
  set m_cut : ℕ := ⌊c₁ * L⌋₊
  set b_X : ℕ := ⌊c * L⌋₊
  have ha_lo_ge : M_lo ≤ a_lo := by
    apply Nat.le_floor
    have h1 : 2 * ((M_lo : ℝ) + 1) ^ 4 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
    have h2 : ((M_lo : ℝ) + 1) ^ 4 ≤ L / 2 := by linarith only [h1]
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast ((M_lo : ℝ) + 1) 4, ← Real.rpow_mul (by positivity)] at h3
    norm_num at h3; linarith only [h3]
  have ha_lo_16 : 16 ≤ a_lo := le_trans (le_max_left _ _) ha_lo_ge
  have ha_lo_mlo : m_lo ≤ a_lo := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha_lo_ge
  have ha_lo_Jerr : J_err ≤ a_lo := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha_lo_ge
  have ha_lo_le_aX : a_lo ≤ a_X := Nat.floor_mono (Real.rpow_le_rpow (by positivity) (by linarith only [hL_pos]) (by norm_num))
  have hm_cut_lo_ge : M_cut ≤ m_cut_lo := by
    apply Nat.le_floor
    have h1 : (2 / c₁) * ((M_cut : ℝ) + 1) ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c₁ / 2 by positivity)
    have hsimp : (c₁ / 2) * ((2 / c₁) * ((M_cut : ℝ) + 1)) = (M_cut : ℝ) + 1 := by field_simp [ne_of_gt hc₁_pos]
    linarith only [hmul, hsimp]
  have hm_cut_lo_16 : 16 ≤ m_cut_lo := le_trans (le_max_left _ _) hm_cut_lo_ge
  have hm_cut_lo_mup : m_up ≤ m_cut_lo := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_cut_lo_ge
  have hm_cut_lo_mtop : m_top ≤ m_cut_lo := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_cut_lo_ge
  have hm_cut_lo_le_cut : m_cut_lo ≤ m_cut := Nat.floor_mono (by nlinarith only [hc₁_pos, hL_pos])
  have hm_cut_ge_top : m_top ≤ m_cut := le_trans hm_cut_lo_mtop hm_cut_lo_le_cut
  have haX_le_half : (a_X : ℝ) ≤ (m_cut_lo : ℝ) ^ (1 / 2 : ℝ) := by
    have h4c : 4 / c₁ ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
    have h4csq : (4 / c₁) ^ 2 ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
    have hcL1 : 1 ≤ (c₁ / 4) * L := by
      have := (div_le_iff₀ hc₁_pos).mp h4c; linarith only [this]
    have hsqrtL : Real.sqrt L ≤ (c₁ / 4) * L := by
      have hrt := Real.sqrt_le_sqrt h4csq
      rw [Real.sqrt_sq (by positivity)] at hrt
      have h1 := (div_le_iff₀ hc₁_pos).mp hrt
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (le_of_lt hL_pos)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg L)
      have h3 : 4 * Real.sqrt L ≤ c₁ * (Real.sqrt L * Real.sqrt L) := by
        linarith only [h2, show Real.sqrt L * c₁ * Real.sqrt L = c₁ * (Real.sqrt L * Real.sqrt L) by ring]
      rw [hsq] at h3; linarith only [h3]
    have hm_ge : Real.sqrt L ≤ (m_cut_lo : ℝ) := by
      have hfl : (c₁ / 2) * L - 1 ≤ (m_cut_lo : ℝ) := by linarith [Nat.lt_floor_add_one ((c₁ / 2) * L)]
      linarith only [hfl, hcL1, hsqrtL]
    have haX_le : (a_X : ℝ) ≤ L ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have hrpow : L ^ (1 / 4 : ℝ) = (Real.sqrt L) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hL_pos)]; norm_num
    rw [hrpow] at haX_le
    exact le_trans haX_le (Real.rpow_le_rpow (Real.sqrt_nonneg _) hm_ge (by norm_num))
  have haX_le_mcut_lo : a_X ≤ m_cut_lo := by
    have hm_ge1 : (1 : ℝ) ≤ (m_cut_lo : ℝ) := by exact_mod_cast (show 1 ≤ m_cut_lo by omega)
    have h1 : (m_cut_lo : ℝ) ^ (1 / 2 : ℝ) ≤ (m_cut_lo : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact_mod_cast (le_trans haX_le_half h1)
  have ha_lo_le_cut : a_lo ≤ m_cut := le_trans ha_lo_le_aX (le_trans haX_le_mcut_lo hm_cut_lo_le_cut)
  have hbX_le_ratio : (b_X : ℝ) ≤ (2 * c / c₁) * (m_cut : ℝ) := by
    have h4c : 4 / c₁ ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
    have hcL2 : 2 ≤ c₁ * L := by have := (div_le_iff₀ hc₁_pos).mp h4c; linarith only [this]
    have hm_ge : (c₁ / 2) * L ≤ (m_cut : ℝ) := by
      have hfl : c₁ * L - 1 ≤ (m_cut : ℝ) := by linarith [Nat.lt_floor_add_one (c₁ * L)]
      linarith only [hfl, hcL2]
    have hb_le : (b_X : ℝ) ≤ c * L := Nat.floor_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hm_ge (show 0 ≤ 2 * c / c₁ by positivity)
    have hsimp : (2 * c / c₁) * ((c₁ / 2) * L) = c * L := by field_simp [ne_of_gt hc₁_pos]
    linarith only [hb_le, hmul, hsimp]
  -- Define the combined bad SSRW event on `Fin m_cut → Bool`:
  let BadW : (Fin m_cut → Bool) → Prop := fun w =>
    (∃ j ∈ Finset.Icc a_lo m_cut, ∀ i ≤ j, |(ssrwPos i w : ℝ)| ≤ (Real.pi / Real.sqrt 8 - ε / 2) * chungScale j) ∨
    (∀ i ≤ m_cut, |(ssrwPos i w : ℝ)| ≤ C_top * chungScale m_cut) ∨
    (∀ j ∈ Finset.Icc a_X m_cut_lo, ∃ i ≤ j, (Real.pi / Real.sqrt 8 + ε / 2) * chungScale j < |(ssrwPos i w : ℝ)|)
  have hBadW_prob : ssrwProb m_cut BadW ≤ γ / 2 :=
    ssrw_chung_bad_union_ch (hm_lo ha_lo_mlo ha_lo_le_cut) (hm_top hm_cut_ge_top)
      (hm_up hm_cut_lo_mup (le_trans ha_lo_16 ha_lo_le_aX) haX_le_half) hm_cut_lo_le_cut
  -- Bound the Terras coupling error `2 ^ m_cut / X ≤ γ / 6`!
  have h2m_le : (2 : ℝ) ^ m_cut ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
    have hm_le : (m_cut : ℝ) ≤ (1 / (3 * Real.log 2)) * L :=
      le_trans (Nat.floor_le (by positivity)) (mul_le_mul_of_nonneg_right hc₁_le_terras (le_of_lt hL_pos))
    have hlog_le : (m_cut : ℝ) * Real.log 2 ≤ (1 / 3 : ℝ) * L := by
      have hmul := mul_le_mul_of_nonneg_right hm_le (le_of_lt hlog2_pos)
      have hsimp : 1 / (3 * Real.log 2) * L * Real.log 2 = 1 / 3 * L := by field_simp [ne_of_gt hlog2_pos]
      linarith only [hmul, hsimp]
    calc (2 : ℝ) ^ m_cut = Real.exp ((m_cut : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log two_pos]
      _ ≤ Real.exp ((1 / 3 : ℝ) * L) := Real.exp_le_exp.mpr hlog_le
      _ = (X : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
  have hterras_err : (2 : ℝ) ^ m_cut / (X : ℝ) ≤ γ / 6 := by
    have hdiv_le : (2 : ℝ) ^ m_cut / (X : ℝ) ≤ Real.exp (-((2 / 3 : ℝ) * L)) := by
      rw [div_le_iff₀ hX_pos]
      have hprod : Real.exp (-((2 / 3 : ℝ) * L)) * (X : ℝ) = (X : ℝ) ^ (1 / 3 : ℝ) := by
        calc Real.exp (-((2 / 3 : ℝ) * L)) * (X : ℝ)
            = Real.exp (-((2 / 3 : ℝ) * L)) * Real.exp L := by rw [Real.exp_log hX_pos]
          _ = Real.exp ((1 / 3 : ℝ) * L) := by rw [← Real.exp_add]; congr 1; ring
          _ = (X : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
      linarith only [h2m_le, hprod]
    have h12γ : 12 / γ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge
    have hexp_inv : Real.exp (-((2 / 3 : ℝ) * L)) ≤ γ / 6 := by
      have h1 : (2 / 3 : ℝ) * L ≤ Real.exp ((2 / 3 : ℝ) * L) := by linarith [Real.add_one_le_exp ((2 / 3 : ℝ) * L)]
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 6)]
      have h2 := (div_le_iff₀ hγ).mp h12γ
      nlinarith only [h1, h2, hγ]
    exact le_trans hdiv_le hexp_inv
  -- Deterministic orbit error bound for all `n ∈ [N_lo, X]` and `j ≤ m_cut`!
  set N_lo : ℕ := ⌈(X : ℝ) / L⌉₊
  have hL100 : 100 * c₁ + 10 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge
  have horbit_err : ∀ n ∈ Finset.Icc N_lo X, ∀ j ≤ m_cut,
      |compDrift j n - σ * (ssrwPos j (compParityVec m_cut n) : ℝ)| ≤ 1 :=
    fun _ hn _ hj => comp_orbit_err_le_one_ch hX1 hc₁_pos
      (le_trans (by omega : 1 ≤ 16) (le_trans hm_cut_lo_16 hm_cut_lo_le_cut))
      hL_ge16 hL100 (Nat.floor_le (by positivity)) h2m_le rfl hn hj
  -- Deterministic verification: every `n ∈ [N_lo, X]` with `¬ BadW (compParityVec m_cut n)` is GOOD!
  have hgood_of_not_bad : ∀ n ∈ Finset.Icc N_lo X, ¬ BadW (compParityVec m_cut n) →
      let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
      let b := ⌊c * Real.log (n : ℝ)⌋₊
      (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * compChungScale j ≤ |compDrift i n|) ∧
      (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |compDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * compChungScale j) ∧
      |compChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε := by
    intro n hn hnbad
    have hn_lo : (X : ℝ) / L ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
    have hn_hi : (n : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
    have hlogn_ge : L / 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.log ((X : ℝ) / L) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hn_lo
      rw [Real.log_div (ne_of_gt hX_pos) (ne_of_gt hL_pos)] at h1
      linarith only [h1, hlogL_le]
    have hlogn_le : Real.log (n : ℝ) ≤ L := Real.log_le_log (lt_of_lt_of_le (by positivity) hn_lo) hn_hi
    set a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
    set b := ⌊c * Real.log (n : ℝ)⌋₊
    have ha_ge : a_lo ≤ a := Nat.floor_mono (Real.rpow_le_rpow (by positivity) hlogn_ge (by norm_num))
    have ha_le : a ≤ a_X := Nat.floor_mono (Real.rpow_le_rpow (by positivity) hlogn_le (by norm_num))
    have hb_ge : m_cut_lo ≤ b := Nat.floor_mono (by nlinarith only [hc₁_le_c, hlogn_ge, hc₁_pos, hL_pos])
    have hb_le : b ≤ b_X := Nat.floor_mono (by nlinarith only [hc, hlogn_le])
    have hab : a ≤ b := le_trans ha_le (le_trans haX_le_mcut_lo hb_ge)
    have hnot1 : ∀ j ∈ Finset.Icc a_lo m_cut, ∃ i ≤ j, (c_star - ε / 2) * chungScale j < |(ssrwPos i (compParityVec m_cut n) : ℝ)| := by
      intro j hj; by_contra h; push Not at h; exact hnbad (Or.inl ⟨j, hj, h⟩)
    have hnot2 : ∃ i ≤ m_cut, C_top * chungScale m_cut < |(ssrwPos i (compParityVec m_cut n) : ℝ)| := by
      by_contra h; push Not at h; exact hnbad (Or.inr (Or.inl h))
    have hnot3 : ∃ j ∈ Finset.Icc a_X m_cut_lo, ∀ i ≤ j, |(ssrwPos i (compParityVec m_cut n) : ℝ)| ≤ (c_star + ε / 2) * chungScale j := by
      by_contra h; push Not at h; exact hnbad (Or.inr (Or.inr h))
    have hE_eps : ∀ j, a_lo ≤ j → (1 : ℝ) ≤ (ε / 2) * (σ * chungScale j) := by
      intro j hj
      have hch := le_trans (le_max_left _ _) (hJ_err j (le_trans ha_lo_Jerr hj))
      have h1 := (div_le_iff₀ (mul_pos hε hσ_pos)).mp hch
      linarith only [h1]
    have hE_sig : (1 : ℝ) ≤ σ * chungScale m_cut := by
      have hch := le_trans (le_max_right _ _) (hJ_err m_cut (le_trans ha_lo_Jerr ha_lo_le_cut))
      have h1 := (div_le_iff₀ hσ_pos).mp hch
      linarith only [h1]
    have ⟨hlower, hupper⟩ := chung_det_transfer_ch (fun i => compDrift i n) (compParityVec m_cut n)
      hcstar_pos hε hσ_pos (by positivity : 0 < 2 * c / c₁)
      ha_lo_16 ha_ge ha_le haX_le_mcut_lo hm_cut_lo_le_cut hb_ge hb_le hbX_le_ratio
      le_rfl hE_eps hE_sig (horbit_err n hn) hnot1 hnot2 hnot3
    have hmin : |compChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε := by
      unfold compChungMin; simp only [hab, ↓reduceDIte]
      exact (chungMin_abs_sub_le_iff_ch (fun i => compDrift i n) compChungScale hab
        (fun j hj => mul_pos hσ_pos (chungScale_pos_of_ge_sixteen_ch (by have := (Finset.mem_Icc.mp hj).1; omega)))
        (Real.pi / Real.sqrt 8) ε).mpr ⟨hlower, hupper⟩
    exact ⟨hlower, hupper, hmin⟩
  have hNlo_div : (N_lo : ℝ) / (X : ℝ) ≤ γ / 6 := by
    have hNlo_le : (N_lo : ℝ) ≤ (X : ℝ) / L + 1 := by
      dsimp only [N_lo]; linarith [Nat.ceil_lt_add_one (show 0 ≤ (X : ℝ) / L by positivity)]
    have h12γ : 12 / γ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge
    have h1L : 1 / L ≤ γ / 12 := by
      rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 12)]
      have := (div_le_iff₀ hγ).mp h12γ; linarith only [this]
    have h1X : 1 / (X : ℝ) ≤ γ / 12 := by
      have hLX : L ≤ (X : ℝ) := by linarith [Real.log_le_sub_one_of_pos hX_pos]
      exact le_trans (div_le_div_of_nonneg_left zero_le_one hL_pos hLX) h1L
    calc (N_lo : ℝ) / (X : ℝ) ≤ ((X : ℝ) / L + 1) / (X : ℝ) := div_le_div_of_nonneg_right hNlo_le (le_of_lt hX_pos)
      _ = 1 / L + 1 / (X : ℝ) := by field_simp [ne_of_gt hX_pos, ne_of_gt hL_pos]
      _ ≤ γ / 6 := by linarith only [h1L, h1X]
  exact probIcc_good_ge_of_bad_sub_ch hX1
    (fun n : ℕ =>
      let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
      let b := ⌊c * Real.log (n : ℝ)⌋₊
      (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * compChungScale j ≤ |compDrift i n|) ∧
      (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |compDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * compChungScale j) ∧
      |compChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε)
    BadW hgood_of_not_bad hNlo_div hBadW_prob hterras_err hγ

/-- **Theorem 2.3 (`compressed_chung_lil_natDensityOne`) — Natural Density `1` Compressed Collatz Chung's Other LIL**:
For EVERY `c > 0` (covering `0 < c < 2 / log(4/3)`, `4.82×` past Terras) and EVERY `ε > 0`,
the set of `n ∈ ℕ` satisfying Chung's Other LIL (`π / √8`) for Compressed Collatz `T^k` on
`[⌊(log n)^(1/4)⌋₊, ⌊c log n⌋₊]` has natural density `1` (`HasNatDensityOne`). -/
theorem compressed_chung_lil_natDensityOne {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
      let b := ⌊c * Real.log (n : ℝ)⌋₊
      (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * compChungScale j ≤ |compDrift i n|) ∧
      (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |compDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * compChungScale j) ∧
      |compChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε) := by
  refine hasNatDensityOne_of_Icc_tail_ch (fun {_} hγ => ?_)
  rcases compressed_chung_lil_Icc hc hε hγ with ⟨X₀, hX₀⟩
  exact ⟨X₀, fun hX => ⟨_, hX₀ hX⟩⟩

end CompressedChungLIL

/-! ## §3. Unconditional Chung's Other LIL (`π / √8`) for Standard (`C^k`) & Syracuse (`S^k`) -/

section StandardAndSyracuseChungLIL

open scoped Classical

/-! ### Part 3A: Standard Collatz (`C^k`) Chung's Other LIL at Scale `(√2 log 6 / (3 √3)) √(j / log log j)` -/

/-- Centered Standard Collatz log-orbit drift:
`collatzDrift j n = log(C^j(n)) - log n + j * (log(4/3) / 3)`. -/
def collatzDrift (j n : ℕ) : ℝ :=
  Real.log (collatzIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 3)

/-- Exact Chung scaling function for Standard Collatz `C^k`:
`(√2 * log 6 / (3 * √3)) * √(j / log log j)`. -/
def collatzChungScale (j : ℕ) : ℝ :=
  (Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * chungScale j

/-- Normalized Chung small-ball minimum for Standard Collatz `C^k` over `j ∈ [m₁, m₂]`. -/
def collatzChungMin (m₁ m₂ n : ℕ) : ℝ :=
  if h : m₁ ≤ m₂ then
    (Finset.Icc m₁ m₂).inf' (Finset.nonempty_Icc.mpr h)
      (fun j => ((Finset.range (j + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero j)) (fun i => |collatzDrift i n|)) / collatzChungScale j)
  else 0

private theorem log_log_gt_one_of_ge_sixteen_ch {x : ℝ} (hx : 16 ≤ x) : 1 < Real.log (Real.log x) := by
  have he2 : Real.exp (Real.exp 1) < 16 := by
    have hlog2 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog16 : Real.exp 1 < Real.log 16 := by
      have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.exp_one_lt_d9, hlog2, h16]
    have hexp := Real.exp_lt_exp.mpr hlog16
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 16)] at hexp
  have h1 : Real.exp 1 < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos _) (lt_of_lt_of_le he2 hx)
    rwa [Real.log_exp] at this
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

private theorem chungScale_le_sqrt_of_ge_sixteen_ch {j : ℕ} (hj : 16 ≤ j) :
    chungScale j ≤ Real.sqrt (j : ℝ) := by
  unfold chungScale
  apply Real.sqrt_le_sqrt
  have hll : 1 < Real.log (Real.log (j : ℝ)) := log_log_gt_one_of_ge_sixteen_ch (by exact_mod_cast hj)
  exact div_le_self (Nat.cast_nonneg j) (le_of_lt hll)

private theorem compOddCount_succ_ch (r n : ℕ) :
    compOddCount (r + 1) n = compOddCount r n + if compIter r n % 2 = 0 then 0 else 1 := by
  induction r generalizing n with
  | zero => by_cases h : n % 2 = 0 <;> simp [compOddCount, compIter_zero, h]
  | succ r ih =>
      conv_lhs => rw [compOddCount]
      conv_rhs => rw [compOddCount]
      rw [compIter_succ, ih (compStep n)]; omega

private theorem ssrwPos_compParityVec_eq_ch {n m r : ℕ} (hrm : r ≤ m) :
    ssrwPos r (compParityVec m n) = 2 * (compOddCount r n : ℤ) - (r : ℤ) := by
  induction r with
  | zero => simp [ssrwPos_zero, compOddCount]
  | succ r ih =>
      rw [ssrwPos_succ (by omega : r < m), ih (by omega), compOddCount_succ_ch]
      change 2 * (compOddCount r n : ℤ) - (r : ℤ) + ssrwStep (decide (compIter r n % 2 = 1)) =
        2 * ((compOddCount r n + if compIter r n % 2 = 0 then 0 else 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)
      by_cases hev : compIter r n % 2 = 0
      · have hdec : decide (compIter r n % 2 = 1) = false := by simp [hev]
        rw [hdec]; simp only [ssrwStep, hev, ↓reduceIte, add_zero]; push_cast; ring
      · have hodd : compIter r n % 2 = 1 := by omega
        have hdec : decide (compIter r n % 2 = 1) = true := by simp [hodd]
        rw [hdec]; simp only [ssrwStep, hev, ↓reduceIte]; push_cast; ring

/-- **Theorem 3.1 (`collatzDrift_landmark_eq`) — Exact Centering Identity for Standard Collatz `C^k` at Landmarks**:
At every landmark `τ(r, n) = r + compOddCount r n` (`r ≤ m`):
`collatzDrift (r + compOddCount r n) n - (log 6 / 3) * W_r = compDrift r n - (log 3 / 2) * W_r`. -/
theorem collatzDrift_landmark_eq {n m r : ℕ} (hrm : r ≤ m) :
    collatzDrift (r + compOddCount r n) n - (Real.log 6 / 3) * (ssrwPos r (compParityVec m n) : ℝ) =
      compDrift r n - (Real.log 3 / 2) * (ssrwPos r (compParityVec m n) : ℝ) := by
  unfold collatzDrift compDrift
  rw [collatzIter_compIter]
  have hw : (ssrwPos r (compParityVec m n) : ℝ) = 2 * (compOddCount r n : ℝ) - (r : ℝ) := by
    exact_mod_cast ssrwPos_compParityVec_eq_ch hrm
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hw, hlog6, hlog43]; push_cast; ring

private theorem collatzDrift_between_landmark_ch {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    ∃ r ≤ s, r + compOddCount r n ≤ s ∧ s < (r + 1) + compOddCount (r + 1) n ∧
      |collatzDrift s n - collatzDrift (r + compOddCount r n) n| ≤ 3 := by
  -- Find `r ≤ s` with `τ r ≤ s < τ (r + 1)` by induction on `s`!
  have hex : ∃ r ≤ s, r + compOddCount r n ≤ s ∧ s < (r + 1) + compOddCount (r + 1) n := by
    induction s with
    | zero =>
        refine ⟨0, le_rfl, by simp [compOddCount], ?_⟩
        rw [compOddCount_succ_ch]; omega
    | succ s ih =>
        rcases ih with ⟨r, hrs, hlo, hhi⟩
        by_cases heq : s + 1 = (r + 1) + compOddCount (r + 1) n
        · refine ⟨r + 1, by omega, by omega, ?_⟩
          rw [compOddCount_succ_ch (r + 1) n]; omega
        · exact ⟨r, by omega, by omega, by omega⟩
  rcases hex with ⟨r, hrs, hlo, hhi⟩
  refine ⟨r, hrs, hlo, hhi, ?_⟩
  by_cases hse : s = r + compOddCount r n
  · rw [hse, sub_self, abs_zero]; norm_num
  · have hstep_eq : compOddCount (r + 1) n = compOddCount r n + if compIter r n % 2 = 0 then 0 else 1 :=
      compOddCount_succ_ch r n
    have hodd : compIter r n % 2 ≠ 0 := by intro hev; simp only [hev, ↓reduceIte, add_zero] at hstep_eq; omega
    have hs_eq : s = (r + compOddCount r n) + 1 := by
      simp only [hodd, ↓reduceIte] at hstep_eq; omega
    rw [hs_eq]
    have hiter : collatzIter ((r + compOddCount r n) + 1) n = 3 * compIter r n + 1 := by
      rw [collatzIter_succ', collatzIter_compIter]
      unfold collatzStep; simp only [hodd, ↓reduceIte]
    have hx_ge1 : 1 ≤ compIter r n := compIter_pos_ch hn r
    have hx_pos : (0 : ℝ) < (compIter r n : ℝ) := Nat.cast_pos.mpr hx_ge1
    have hdiff : collatzDrift ((r + compOddCount r n) + 1) n - collatzDrift (r + compOddCount r n) n =
        Real.log ((3 * (compIter r n : ℝ) + 1) / (compIter r n : ℝ)) + Real.log (4 / 3 : ℝ) / 3 := by
      unfold collatzDrift
      rw [hiter, collatzIter_compIter, Real.log_div (by positivity) (ne_of_gt hx_pos)]
      push_cast; ring
    rw [hdiff]
    have hlog1_nn : 0 ≤ Real.log ((3 * (compIter r n : ℝ) + 1) / (compIter r n : ℝ)) :=
      Real.log_nonneg ((one_le_div hx_pos).mpr (by linarith only [hx_pos]))
    have hlog1_le : Real.log ((3 * (compIter r n : ℝ) + 1) / (compIter r n : ℝ)) ≤ 2 := by
      have h4 : (3 * (compIter r n : ℝ) + 1) / (compIter r n : ℝ) ≤ 4 := by
        rw [div_le_iff₀ hx_pos]; linarith [show (1 : ℝ) ≤ (compIter r n : ℝ) by exact_mod_cast hx_ge1]
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
        norm_num; linarith only [h2]
      exact le_trans (Real.log_le_log (by positivity) h4) hlog4
    have hlog43_nn : 0 ≤ Real.log (4 / 3 : ℝ) / 3 :=
      div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    have hlog43_le : Real.log (4 / 3 : ℝ) / 3 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      linarith only [h]
    rw [abs_of_nonneg (by linarith only [hlog1_nn, hlog43_nn])]
    linarith only [hlog1_le, hlog43_le]

private theorem exists_first_exit_ssrw_ch {m r : ℕ} (hrm : r ≤ m) (w : Fin m → Bool)
    {M : ℝ} (hM : 0 < M) (hex : ∃ j ≤ r, M ≤ |(ssrwPos j w : ℝ)|) :
    ∃ j₀ ≤ r, M ≤ |(ssrwPos j₀ w : ℝ)| ∧ |(ssrwPos j₀ w : ℝ)| ≤ M + 1 := by
  let P : ℕ → Prop := fun j => M ≤ |(ssrwPos j w : ℝ)|
  have hexP : ∃ j, P j := by rcases hex with ⟨j, _, hj⟩; exact ⟨j, hj⟩
  set j₀ := Nat.find hexP
  have hj₀_P : M ≤ |(ssrwPos j₀ w : ℝ)| := Nat.find_spec hexP
  have hj₀_le : j₀ ≤ r := by
    rcases hex with ⟨j, hjr, hjP⟩; exact le_trans (Nat.find_min' hexP hjP) hjr
  refine ⟨j₀, hj₀_le, hj₀_P, ?_⟩
  rcases Nat.eq_zero_or_pos j₀ with hj0 | hjpos
  · rw [hj0, ssrwPos_zero, Int.cast_zero, abs_zero] at hj₀_P; linarith only [hM, hj₀_P]
  · have hprev : |(ssrwPos (j₀ - 1) w : ℝ)| < M := by
      by_contra h; exact Nat.find_min hexP (show j₀ - 1 < j₀ by omega) (not_lt.mp h)
    have hsucc : ssrwPos j₀ w = ssrwPos (j₀ - 1) w + ssrwStep (w ⟨j₀ - 1, by omega⟩) := by
      have heq : j₀ = (j₀ - 1) + 1 := by omega
      conv_lhs => rw [heq]
      exact ssrwPos_succ (by omega : j₀ - 1 < m) w
    have hstep1 : |(ssrwStep (w ⟨j₀ - 1, by omega⟩) : ℝ)| ≤ 1 := by
      cases w ⟨j₀ - 1, by omega⟩ <;> simp [ssrwStep]
    have htri : |(ssrwPos j₀ w : ℝ)| ≤ |(ssrwPos (j₀ - 1) w : ℝ)| + |(ssrwStep (w ⟨j₀ - 1, by omega⟩) : ℝ)| := by
      rw [hsucc, Int.cast_add]; exact abs_add_le _ _
    linarith only [hprev, hstep1, htri]

private theorem standard_chung_det_transfer_ch {n a_lo a_X m_cut_lo m_cut b_X a b : ℕ}
    {ε δ_tc R C_top : ℝ}
    (hn1 : 1 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ_tc) (hδ1 : δ_tc ≤ 1 / 8)
    (hδ_eps : δ_tc * (Real.pi / Real.sqrt 8 + ε) ≤ ε / 4)
    (hR_pos : 0 < R) (hCtop_ge : (Real.pi / Real.sqrt 8 + 1) * Real.sqrt R + 2 ≤ C_top)
    (ha_lo_16 : 16 ≤ a_lo) (ha_ge : 2 * a_lo ≤ a) (ha_le : a ≤ a_X)
    (haX_le_cutlo : a_X ≤ m_cut_lo) (hcutlo_le_cut : 2 * m_cut_lo ≤ m_cut)
    (hb_ge : 2 * m_cut_lo ≤ b) (hb_le : b ≤ b_X)
    (hbX_le : (b_X : ℝ) ≤ R * ((3 / 2 : ℝ) * (m_cut : ℝ)))
    (ha_lo_big : 16 / δ_tc ≤ (a_lo : ℝ))
    (ha_lo_ll : Real.log 2 / δ_tc ≤ Real.log (Real.log (a_lo : ℝ)))
    (ha_lo_rt : ((Real.pi / Real.sqrt 8 + ε / 4 + C_top + 4) / (δ_tc / 4)) ^ 2 ≤ (a_lo : ℝ))
    (hE_eps : ∀ k, a_lo ≤ k → (4 : ℝ) ≤ (ε / 4) * collatzChungScale k)
    (hE_sig : (1 : ℝ) ≤ (Real.log 6 / 3) * chungScale m_cut)
    (herr : ∀ r ≤ m_cut, |compDrift r n - (Real.log 3 / 2) * (ssrwPos r (compParityVec m_cut n) : ℝ)| ≤ 1)
    (hnot1 : ∀ r ∈ Finset.Icc a_lo m_cut, ∃ j ≤ r, (Real.pi / Real.sqrt 8 - ε / 2) * chungScale r < |(ssrwPos j (compParityVec m_cut n) : ℝ)|)
    (hnot2 : ∃ j ≤ m_cut, C_top * chungScale m_cut < |(ssrwPos j (compParityVec m_cut n) : ℝ)|)
    (hnot3 : ∃ r ∈ Finset.Icc a_X m_cut_lo, ∀ j ≤ r, |(ssrwPos j (compParityVec m_cut n) : ℝ)| ≤ (Real.pi / Real.sqrt 8 + ε / 4) * chungScale r) :
    (∀ k ∈ Finset.Icc a b, ∃ s ≤ k, (Real.pi / Real.sqrt 8 - ε) * collatzChungScale k ≤ |collatzDrift s n|) ∧
    (∃ k ∈ Finset.Icc a b, ∀ s ≤ k, |collatzDrift s n| ≤ (Real.pi / Real.sqrt 8 + ε) * collatzChungScale k) := by
  set c_star : ℝ := Real.pi / Real.sqrt 8
  have hcstar_pos : 0 < c_star := by dsimp only [c_star]; positivity
  have hC_pos : 0 < C_top := by nlinarith only [hCtop_ge, Real.sqrt_nonneg R, hcstar_pos]
  set σ_L : ℝ := Real.log 6 / 3
  have hσL_pos : 0 < σ_L := div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 6)) (by norm_num)
  have hσC_eq : ∀ k, collatzChungScale k = σ_L * Real.sqrt (2 / 3 : ℝ) * chungScale k := by
    intro k; unfold collatzChungScale; dsimp only [σ_L]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hσC_pos : ∀ k, 16 ≤ k → 0 < collatzChungScale k := by
    intro k hk; rw [hσC_eq k]; exact mul_pos (mul_pos hσL_pos (by positivity)) (chungScale_pos_of_ge_sixteen_ch hk)
  set w := compParityVec m_cut n
  have hland_err : ∀ r ≤ m_cut, |collatzDrift (r + compOddCount r n) n - σ_L * (ssrwPos r w : ℝ)| ≤ 1 := by
    intro r hr; rw [collatzDrift_landmark_eq hr]; exact herr r hr
  have hland_time : ∀ r ≤ m_cut, 2 * ((r + compOddCount r n : ℕ) : ℝ) = 3 * (r : ℝ) + (ssrwPos r w : ℝ) := by
    intro r hr
    have h1 : 2 * ((r + compOddCount r n : ℕ) : ℤ) = 3 * (r : ℤ) + ssrwPos r w := by
      dsimp only [w]; have h2 := ssrwPos_compParityVec_eq_ch (n := n) hr; omega
    exact_mod_cast h1
  -- (1) Lower bound on ALL `k ∈ Icc a b`!
  have hlower : ∀ k ∈ Finset.Icc a b, ∃ s ≤ k, (c_star - ε) * collatzChungScale k ≤ |collatzDrift s n| := by
    intro k hk
    have hk_lo : a ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_hi : k ≤ b := (Finset.mem_Icc.mp hk).2
    have hk_ge_2alo : 2 * a_lo ≤ k := le_trans ha_ge hk_lo
    by_cases hneg : c_star - ε ≤ 0
    · refine ⟨0, Nat.zero_le k, ?_⟩
      have hsc := hσC_pos k (by omega)
      have habs : (0 : ℝ) ≤ |collatzDrift 0 n| := abs_nonneg _
      nlinarith only [hneg, hsc, habs]
    · have hclo_pos : 0 < c_star - ε := not_le.mp hneg
      set k_cut : ℕ := ⌊(3 / 2 : ℝ) * (1 + δ_tc / 2) * (m_cut : ℝ)⌋₊
      by_cases hk_le_cut : k ≤ k_cut
      · -- Bottom range: first-exit time change on `r_lo := ⌊(2 / 3) * (1 - δ_tc / 2) * k⌋₊ ≤ m_cut`!
        set r_lo : ℕ := ⌊(2 / 3 : ℝ) * (1 - δ_tc / 2) * (k : ℝ)⌋₊
        have hrlo_le_mcut : r_lo ≤ m_cut := by
          apply Nat.floor_le_of_le
          have hk_cast : (k : ℝ) ≤ (3 / 2 : ℝ) * (1 + δ_tc / 2) * (m_cut : ℝ) :=
            le_trans (Nat.cast_le.mpr hk_le_cut) (Nat.floor_le (by positivity))
          have hprod : (2 / 3 : ℝ) * (1 - δ_tc / 2) * ((3 / 2 : ℝ) * (1 + δ_tc / 2)) ≤ 1 := by
            nlinarith only [hδ0, sq_nonneg δ_tc]
          have h1 := mul_le_mul_of_nonneg_left hk_cast (show 0 ≤ (2 / 3 : ℝ) * (1 - δ_tc / 2) by linarith only [hδ1])
          nlinarith only [h1, hprod, (Nat.cast_nonneg m_cut : (0 : ℝ) ≤ (m_cut : ℝ))]
        have hrlo_ge_lin : (2 / 3 : ℝ) * (1 - δ_tc) * (k : ℝ) ≤ (r_lo : ℝ) := by
          have hfl : (2 / 3 : ℝ) * (1 - δ_tc / 2) * (k : ℝ) - 1 ≤ (r_lo : ℝ) := by
            dsimp only [r_lo]; linarith [Nat.lt_floor_add_one ((2 / 3 : ℝ) * (1 - δ_tc / 2) * (k : ℝ))]
          have hk_big : 16 / δ_tc ≤ (k : ℝ) := le_trans ha_lo_big (Nat.cast_le.mpr (by omega))
          have h1 : 1 ≤ (δ_tc / 3) * (k : ℝ) := by have := (div_le_iff₀ hδ0).mp hk_big; linarith only [this]
          linarith only [hfl, h1]
        have hrlo_ge_alo : a_lo ≤ r_lo := by
          have h1 : (a_lo : ℝ) ≤ (2 / 3 : ℝ) * (1 - δ_tc) * (k : ℝ) := by
            have hk2 : (2 : ℝ) * (a_lo : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_2alo
            nlinarith only [hk2, hδ1]
          exact_mod_cast (le_trans h1 hrlo_ge_lin)
        have hrlo_le_k : r_lo ≤ k := by
          apply Nat.floor_le_of_le; nlinarith only [hδ0, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
        -- Compare `chungScale r_lo ≥ √(1 - δ_tc) * √(2 / 3) * chungScale k`!
        have hch_lo : Real.sqrt (1 - δ_tc) * Real.sqrt (2 / 3 : ℝ) * chungScale k ≤ chungScale r_lo := by
          unfold chungScale
          rw [← Real.sqrt_mul (by linarith only [hδ1]), ← Real.sqrt_mul (by nlinarith only [hδ1])]
          apply Real.sqrt_le_sqrt
          have hll_pos : 0 < Real.log (Real.log (r_lo : ℝ)) :=
            log_log_pos_of_ge_sixteen_ch (by exact_mod_cast (show 16 ≤ r_lo by omega))
          have hll_le : Real.log (Real.log (r_lo : ℝ)) ≤ Real.log (Real.log (k : ℝ)) := by
            apply Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < r_lo by omega)))
            exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hrlo_le_k)
          have hnum : (1 - δ_tc) * (2 / 3 : ℝ) * (k : ℝ) ≤ (r_lo : ℝ) := by linarith only [hrlo_ge_lin]
          rw [show (1 - δ_tc) * (2 / 3 : ℝ) * ((k : ℝ) / Real.log (Real.log (k : ℝ))) =
              ((1 - δ_tc) * (2 / 3 : ℝ) * (k : ℝ)) / Real.log (Real.log (k : ℝ)) by ring]
          exact div_le_div₀ (by positivity) hnum hll_pos hll_le
        -- Set threshold `M := ((c_star - ε) * collatzChungScale k + 1) / σ_L`.
        set M : ℝ := ((c_star - ε) * collatzChungScale k + 1) / σ_L
        have hM_pos : 0 < M := by
          have := hσC_pos k (by omega); dsimp only [M]; positivity
        have hM_le_rlo : M ≤ (c_star - ε / 2) * chungScale r_lo := by
          rw [div_le_iff₀ hσL_pos]
          have h1d : 1 - δ_tc ≤ Real.sqrt (1 - δ_tc) := by
            have hnn : 0 ≤ 1 - δ_tc := by linarith only [hδ1]
            have hle1 : 1 - δ_tc ≤ 1 := by linarith only [hδ0]
            have hsq : (1 - δ_tc) ^ 2 ≤ 1 - δ_tc := by nlinarith only [hnn, hle1]
            have hrt := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq hnn] at hrt
          have hsc_pos : 0 < collatzChungScale k := hσC_pos k (by omega)
          have h4 := hE_eps k (by omega)
          have hmul := mul_le_mul_of_nonneg_left hch_lo (show 0 ≤ σ_L * (c_star - ε / 2) by nlinarith only [hσL_pos, hclo_pos, hε])
          have hEq : σ_L * (c_star - ε / 2) * (Real.sqrt (1 - δ_tc) * Real.sqrt (2 / 3 : ℝ) * chungScale k) =
              (c_star - ε / 2) * Real.sqrt (1 - δ_tc) * collatzChungScale k := by rw [hσC_eq k]; ring
          have hcoeff : c_star - 3 * ε / 4 ≤ (c_star - ε / 2) * Real.sqrt (1 - δ_tc) := by
            have hstep1 : c_star - 3 * ε / 4 ≤ (c_star - ε / 2) * (1 - δ_tc) := by
              nlinarith only [hδ_eps, hδ0, hε, hclo_pos]
            have hstep2 : (c_star - ε / 2) * (1 - δ_tc) ≤ (c_star - ε / 2) * Real.sqrt (1 - δ_tc) :=
              mul_le_mul_of_nonneg_left h1d (by linarith only [hclo_pos, hε])
            linarith only [hstep1, hstep2]
          have hmul2 := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hsc_pos)
          linarith only [hmul, hEq, hmul2, h4, show σ_L * (c_star - ε / 2) * chungScale r_lo = (c_star - ε / 2) * chungScale r_lo * σ_L by ring]
        -- Find FIRST exit `j₀ ≤ r_lo` where `M ≤ |W_{j₀}| ≤ M + 1`!
        rcases hnot1 r_lo (Finset.mem_Icc.mpr ⟨hrlo_ge_alo, hrlo_le_mcut⟩) with ⟨j_ex, hj_ex, hbig_ex⟩
        have hex_M : ∃ j ≤ r_lo, M ≤ |(ssrwPos j w : ℝ)| := ⟨j_ex, hj_ex, le_trans hM_le_rlo (le_of_lt hbig_ex)⟩
        rcases exists_first_exit_ssrw_ch hrlo_le_mcut w hM_pos hex_M with ⟨j₀, hj₀_le, hj₀_ge, hj₀_hi⟩
        -- Verify `τ(j₀, n) ≤ k`!
        have htau_le : j₀ + compOddCount j₀ n ≤ k := by
          have h2tau := hland_time j₀ (le_trans hj₀_le hrlo_le_mcut)
          have hW_le : (ssrwPos j₀ w : ℝ) ≤ M + 1 := le_trans (le_abs_self _) hj₀_hi
          have hM_rt : M + 1 ≤ δ_tc * (k : ℝ) := by
            have hchk : chungScale k ≤ Real.sqrt (k : ℝ) := chungScale_le_sqrt_of_ge_sixteen_ch (by omega)
            have hM_le_ch : M ≤ (c_star + 1) * Real.sqrt (k : ℝ) := by
              have hsc_le : collatzChungScale k ≤ σ_L * Real.sqrt (k : ℝ) := by
                rw [hσC_eq k]
                have hrt23 : Real.sqrt (2 / 3 : ℝ) ≤ 1 := by
                  have := Real.sqrt_le_sqrt (by norm_num : (2 / 3 : ℝ) ≤ 1); rwa [Real.sqrt_one] at this
                have hchp := chungScale_pos_of_ge_sixteen_ch (show 16 ≤ k by omega)
                have h1 : Real.sqrt (2 / 3 : ℝ) * chungScale k ≤ Real.sqrt (k : ℝ) := by nlinarith only [hchk, hrt23, hchp]
                have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hσL_pos)
                linarith only [h2, show σ_L * Real.sqrt (2 / 3 : ℝ) * chungScale k = σ_L * (Real.sqrt (2 / 3 : ℝ) * chungScale k) by ring]
              have h1_le_sig : (1 : ℝ) ≤ σ_L * Real.sqrt (k : ℝ) := by
                have hlog6 : (1 : ℝ) ≤ Real.log 6 := by
                  have h2 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
                  have h3 : (1 : ℝ) < Real.log 3 := by
                    have h9 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
                    have := Real.log_lt_log (Real.exp_pos 1) h9; rwa [Real.log_exp] at this
                  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
                    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
                  linarith only [h2, h3, h6]
                have hrt4 : (4 : ℝ) ≤ Real.sqrt (k : ℝ) := by
                  have := Real.sqrt_le_sqrt (show (16 : ℝ) ≤ (k : ℝ) by exact_mod_cast (show 16 ≤ k by omega))
                  rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
                dsimp only [σ_L]; nlinarith only [hlog6, hrt4]
              rw [div_le_iff₀ hσL_pos]
              nlinarith only [hsc_le, h1_le_sig, hclo_pos, hε, hσL_pos]
            have hrt_big : (c_star + 2) / δ_tc ≤ Real.sqrt (k : ℝ) := by
              have h1 : ((c_star + ε / 4 + C_top + 4) / (δ_tc / 4)) ^ 2 ≤ (k : ℝ) :=
                le_trans ha_lo_rt (Nat.cast_le.mpr (by omega))
              have h2 := Real.sqrt_le_sqrt h1
              rw [Real.sqrt_sq (by positivity)] at h2
              have hnum : c_star + 2 ≤ c_star + ε / 4 + C_top + 4 := by linarith only [hε, hC_pos]
              have h3 : (c_star + 2) / δ_tc ≤ (c_star + ε / 4 + C_top + 4) / (δ_tc / 4) := by
                rw [div_le_div_iff₀ hδ0 (by positivity)]; nlinarith only [hnum, hδ0, hcstar_pos]
              exact le_trans h3 h2
            have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg k)
            have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ0).mp hrt_big) (Real.sqrt_nonneg (k : ℝ))
            have hmul2 : (c_star + 2) * Real.sqrt (k : ℝ) ≤ δ_tc * (k : ℝ) := by
              have hrew : Real.sqrt (k : ℝ) * δ_tc * Real.sqrt (k : ℝ) = δ_tc * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
              rw [hsq] at hrew; linarith only [hmul, hrew]
            have hrt1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
              have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (show 1 ≤ k by omega))
              rwa [Real.sqrt_one] at this
            nlinarith only [hM_le_ch, hmul2, hrt1, hδ0]
          have hrlo_upper : (r_lo : ℝ) ≤ (2 / 3 : ℝ) * (1 - δ_tc / 2) * (k : ℝ) :=
            Nat.floor_le (by nlinarith only [hδ1, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))])
          have h2le : 2 * ((j₀ + compOddCount j₀ n : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
            have hj₀R : (j₀ : ℝ) ≤ (r_lo : ℝ) := Nat.cast_le.mpr hj₀_le
            linarith only [h2tau, hW_le, hM_rt, hrlo_upper, hj₀R]
          have hleR : ((j₀ + compOddCount j₀ n : ℕ) : ℝ) ≤ (k : ℝ) := by linarith only [h2le]
          exact_mod_cast hleR
        refine ⟨j₀ + compOddCount j₀ n, htau_le, ?_⟩
        have herr0 := hland_err j₀ (le_trans hj₀_le hrlo_le_mcut)
        have htri : σ_L * |(ssrwPos j₀ w : ℝ)| - 1 ≤ |collatzDrift (j₀ + compOddCount j₀ n) n| := by
          have h1 := abs_sub_abs_le_abs_sub (σ_L * (ssrwPos j₀ w : ℝ)) (collatzDrift (j₀ + compOddCount j₀ n) n)
          rw [abs_mul, abs_of_pos hσL_pos, abs_sub_comm] at h1
          linarith only [h1, herr0]
        have hmul := mul_le_mul_of_nonneg_left hj₀_ge (le_of_lt hσL_pos)
        have hM_mul : σ_L * M = (c_star - ε) * collatzChungScale k + 1 := by
          dsimp only [M]; field_simp [ne_of_gt hσL_pos]
        linarith only [htri, hmul, hM_mul]
      · -- Top range `k > k_cut`: single-time first-exit at `m_cut`!
        have hMtop_pos : 0 < C_top * chungScale m_cut :=
          mul_pos hC_pos (chungScale_pos_of_ge_sixteen_ch (by omega))
        have hex_top : ∃ j ≤ m_cut, C_top * chungScale m_cut ≤ |(ssrwPos j w : ℝ)| := by
          rcases hnot2 with ⟨j, hj, hbig⟩; exact ⟨j, hj, le_of_lt hbig⟩
        rcases exists_first_exit_ssrw_ch le_rfl w hMtop_pos hex_top with ⟨j₀, hj₀_le, hj₀_ge, hj₀_hi⟩
        have htau_le : j₀ + compOddCount j₀ n ≤ k := by
          have h2tau := hland_time j₀ hj₀_le
          have hW_le : (ssrwPos j₀ w : ℝ) ≤ C_top * chungScale m_cut + 1 := le_trans (le_abs_self _) hj₀_hi
          have hchm : chungScale m_cut ≤ Real.sqrt (m_cut : ℝ) := chungScale_le_sqrt_of_ge_sixteen_ch (by omega)
          have hrt_big : (C_top + 1) / ((3 / 2 : ℝ) * δ_tc) ≤ Real.sqrt (m_cut : ℝ) := by
            have h1 : ((c_star + ε / 4 + C_top + 4) / (δ_tc / 4)) ^ 2 ≤ (m_cut : ℝ) :=
              le_trans ha_lo_rt (Nat.cast_le.mpr (by omega))
            have h2 := Real.sqrt_le_sqrt h1
            rw [Real.sqrt_sq (by positivity)] at h2
            have h3 : (C_top + 1) / ((3 / 2 : ℝ) * δ_tc) ≤ (c_star + ε / 4 + C_top + 4) / (δ_tc / 4) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith only [hcstar_pos, hε, hC_pos, hδ0]
            exact le_trans h3 h2
          have hsq : Real.sqrt (m_cut : ℝ) * Real.sqrt (m_cut : ℝ) = (m_cut : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
          have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hrt_big) (Real.sqrt_nonneg (m_cut : ℝ))
          have hmul2 : (C_top + 1) * Real.sqrt (m_cut : ℝ) ≤ (3 / 2 : ℝ) * δ_tc * (m_cut : ℝ) := by
            have hrew : Real.sqrt (m_cut : ℝ) * ((3 / 2 : ℝ) * δ_tc) * Real.sqrt (m_cut : ℝ) =
                (3 / 2 : ℝ) * δ_tc * (Real.sqrt (m_cut : ℝ) * Real.sqrt (m_cut : ℝ)) := by ring
            rw [hsq] at hrew; linarith only [hmul, hrew]
          have hrt1 : (1 : ℝ) ≤ Real.sqrt (m_cut : ℝ) := by
            have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (m_cut : ℝ) by exact_mod_cast (show 1 ≤ m_cut by omega))
            rwa [Real.sqrt_one] at this
          have hW_small : C_top * chungScale m_cut + 1 ≤ (3 / 2 : ℝ) * δ_tc * (m_cut : ℝ) := by
            nlinarith only [hchm, hmul2, hrt1, hC_pos, hδ0]
          have hk_ge_cut : (3 / 2 : ℝ) * (1 + δ_tc / 2) * (m_cut : ℝ) < (k : ℝ) := by
            have hk_gt : k_cut + 1 ≤ k := by omega
            have hfl : (3 / 2 : ℝ) * (1 + δ_tc / 2) * (m_cut : ℝ) < (k_cut : ℝ) + 1 := Nat.lt_floor_add_one _
            have hcast : (k_cut : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_gt
            linarith only [hfl, hcast]
          have hj₀R : (j₀ : ℝ) ≤ (m_cut : ℝ) := Nat.cast_le.mpr hj₀_le
          have hleR : ((j₀ + compOddCount j₀ n : ℕ) : ℝ) ≤ (k : ℝ) := by
            linarith only [h2tau, hW_le, hW_small, hk_ge_cut, hj₀R]
          exact_mod_cast hleR
        refine ⟨j₀ + compOddCount j₀ n, htau_le, ?_⟩
        have herr0 := hland_err j₀ hj₀_le
        have htri : σ_L * |(ssrwPos j₀ w : ℝ)| - 1 ≤ |collatzDrift (j₀ + compOddCount j₀ n) n| := by
          have h1 := abs_sub_abs_le_abs_sub (σ_L * (ssrwPos j₀ w : ℝ)) (collatzDrift (j₀ + compOddCount j₀ n) n)
          rw [abs_mul, abs_of_pos hσL_pos, abs_sub_comm] at h1
          linarith only [h1, herr0]
        -- Compare `collatzChungScale k ≤ σ_L * √R * chungScale m_cut`!
        have hch_ratio : Real.sqrt (2 / 3 : ℝ) * chungScale k ≤ Real.sqrt R * chungScale m_cut := by
          unfold chungScale
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3), ← Real.sqrt_mul (le_of_lt hR_pos)]
          apply Real.sqrt_le_sqrt
          have hll_pos : 0 < Real.log (Real.log (m_cut : ℝ)) :=
            log_log_pos_of_ge_sixteen_ch (by exact_mod_cast (show 16 ≤ m_cut by omega))
          have hm_le_k : m_cut ≤ k := by
            have h1 : (m_cut : ℝ) ≤ (3 / 2 : ℝ) * (1 + δ_tc / 2) * (m_cut : ℝ) := by
              nlinarith only [hδ0, (Nat.cast_nonneg m_cut : (0 : ℝ) ≤ (m_cut : ℝ))]
            have h2 : m_cut ≤ k_cut := Nat.le_floor h1
            omega
          have hll_le : Real.log (Real.log (m_cut : ℝ)) ≤ Real.log (Real.log (k : ℝ)) := by
            apply Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < m_cut by omega)))
            exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hm_le_k)
          have hnum : (2 / 3 : ℝ) * (k : ℝ) ≤ R * (m_cut : ℝ) := by
            have hk_le_bX : (k : ℝ) ≤ (b_X : ℝ) := Nat.cast_le.mpr (le_trans hk_hi hb_le)
            linarith only [hk_le_bX, hbX_le]
          rw [show (2 / 3 : ℝ) * ((k : ℝ) / Real.log (Real.log (k : ℝ))) = ((2 / 3 : ℝ) * (k : ℝ)) / Real.log (Real.log (k : ℝ)) by ring,
            show R * ((m_cut : ℝ) / Real.log (Real.log (m_cut : ℝ))) = (R * (m_cut : ℝ)) / Real.log (Real.log (m_cut : ℝ)) by ring]
          exact div_le_div₀ (by positivity) hnum hll_pos hll_le
        have hmul := mul_le_mul_of_nonneg_left hj₀_ge (le_of_lt hσL_pos)
        have hmul2 := mul_le_mul_of_nonneg_left hch_ratio (show 0 ≤ σ_L * (c_star + 1) by positivity)
        have hCtop_mul := mul_le_mul_of_nonneg_right hCtop_ge (show 0 ≤ σ_L * chungScale m_cut by positivity)
        have hsc_pos : 0 < collatzChungScale k := hσC_pos k (by omega)
        have hchm_pos : 0 < chungScale m_cut := chungScale_pos_of_ge_sixteen_ch (by omega)
        rw [hσC_eq k] at hsc_pos ⊢
        nlinarith only [htri, hmul, hmul2, hCtop_mul, hE_sig, hsc_pos, hchm_pos, hσL_pos, hcstar_pos, hε]
  -- (2) Upper bound: pick `k := τ(r, n)` directly from the SSRW witness `r ∈ Icc a_X m_cut_lo`!
  have hupper : ∃ k ∈ Finset.Icc a b, ∀ s ≤ k, |collatzDrift s n| ≤ (c_star + ε) * collatzChungScale k := by
    rcases hnot3 with ⟨r, hr, hall⟩
    have hr_lo : a_X ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_hi : r ≤ m_cut_lo := (Finset.mem_Icc.mp hr).2
    have hr_mcut : r ≤ m_cut := by omega
    set k : ℕ := r + compOddCount r n
    have h2k := hland_time r hr_mcut
    have hWr_abs : |(ssrwPos r w : ℝ)| ≤ (c_star + ε / 4) * chungScale r := hall r le_rfl
    have hWr_small : |(ssrwPos r w : ℝ)| ≤ δ_tc * (r : ℝ) := by
      have hchr : chungScale r ≤ Real.sqrt (r : ℝ) := chungScale_le_sqrt_of_ge_sixteen_ch (by omega)
      have hrt_big : (c_star + ε / 4) / δ_tc ≤ Real.sqrt (r : ℝ) := by
        have h1 : ((c_star + ε / 4 + C_top + 4) / (δ_tc / 4)) ^ 2 ≤ (r : ℝ) :=
          le_trans ha_lo_rt (Nat.cast_le.mpr (by omega))
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq (by positivity)] at h2
        have h3 : (c_star + ε / 4) / δ_tc ≤ (c_star + ε / 4 + C_top + 4) / (δ_tc / 4) := by
          rw [div_le_div_iff₀ hδ0 (by positivity)]; nlinarith only [hcstar_pos, hε, hC_pos, hδ0]
        exact le_trans h3 h2
      have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ0).mp hrt_big) (Real.sqrt_nonneg (r : ℝ))
      have hmul2 : (c_star + ε / 4) * Real.sqrt (r : ℝ) ≤ δ_tc * (r : ℝ) := by
        have hrew : Real.sqrt (r : ℝ) * δ_tc * Real.sqrt (r : ℝ) = δ_tc * (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) := by ring
        rw [hsq] at hrew; linarith only [hmul, hrew]
      nlinarith only [hWr_abs, hchr, hmul2, hcstar_pos, hε]
    have hr_le_k : r ≤ k := Nat.le_add_right r _
    have hk_le_2r : k ≤ 2 * r := by
      have h1 : (k : ℝ) ≤ 2 * (r : ℝ) := by
        have habs := (abs_le.mp hWr_small).2
        dsimp only [k]
        nlinarith only [h2k, habs, hδ1, (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))]
      exact_mod_cast h1
    have hk_mem : k ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_trans ha_le (le_trans hr_lo hr_le_k), le_trans hk_le_2r (by omega)⟩
    -- Compare `chungScale r ≤ (1 + δ_tc) * √(2 / 3) * chungScale k`!
    have hch_up : chungScale r ≤ (1 + δ_tc) * Real.sqrt (2 / 3 : ℝ) * chungScale k := by
      have hk_ge_3d : ((3 - δ_tc) / 2) * (r : ℝ) ≤ (k : ℝ) := by
        have habs := (abs_le.mp hWr_small).1; linarith only [h2k, habs]
      have hll_pos_r : 0 < Real.log (Real.log (r : ℝ)) :=
        log_log_pos_of_ge_sixteen_ch (by exact_mod_cast (show 16 ≤ r by omega))
      have hll_pos_k : 0 < Real.log (Real.log (k : ℝ)) :=
        log_log_pos_of_ge_sixteen_ch (by exact_mod_cast (show 16 ≤ k by omega))
      have hll_ratio : Real.log (Real.log (k : ℝ)) ≤ (1 + δ_tc) * Real.log (Real.log (r : ℝ)) := by
        have hlogk : Real.log (k : ℝ) ≤ 2 * Real.log (r : ℝ) := by
          have h1 : Real.log (k : ℝ) ≤ Real.log (2 * (r : ℝ)) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hk_le_2r)
          rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr (by omega))] at h1
          have h2 : Real.log 2 ≤ Real.log (r : ℝ) :=
            Real.log_le_log two_pos (by exact_mod_cast (show 2 ≤ r by omega))
          linarith only [h1, h2]
        have hloglog : Real.log (Real.log (k : ℝ)) ≤ Real.log (Real.log (r : ℝ)) + Real.log 2 := by
          have h1 : Real.log (Real.log (k : ℝ)) ≤ Real.log (2 * Real.log (r : ℝ)) :=
            Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < k by omega))) hlogk
          rw [Real.log_mul two_ne_zero (ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < r by omega))))] at h1
          linarith only [h1]
        have hll_ge_alo : Real.log (Real.log (a_lo : ℝ)) ≤ Real.log (Real.log (r : ℝ)) :=
          Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < a_lo by omega)))
            (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega)))
        have hlog2_le : Real.log 2 ≤ δ_tc * Real.log (Real.log (r : ℝ)) := by
          have := (div_le_iff₀ hδ0).mp (le_trans ha_lo_ll hll_ge_alo); linarith only [this]
        linarith only [hloglog, hlog2_le]
      unfold chungScale
      rw [← Real.sqrt_sq (by linarith only [hδ0] : 0 ≤ 1 + δ_tc),
        ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      have hpoly : (1 + δ_tc) ≤ (1 + δ_tc) ^ 2 * (1 - δ_tc / 3) := by
        nlinarith only [hδ0, hδ1, sq_nonneg δ_tc]
      have hstep1 : (r : ℝ) / Real.log (Real.log (r : ℝ)) ≤
          ((1 + δ_tc) / ((3 - δ_tc) / 2)) * ((k : ℝ) / Real.log (Real.log (k : ℝ))) := by
        rw [div_mul_div_comm]
        rw [div_le_div_iff₀ hll_pos_r (mul_pos (by linarith only [hδ1]) hll_pos_k)]
        have hmul := mul_le_mul hk_ge_3d hll_ratio (le_of_lt hll_pos_k) (by positivity)
        linarith only [hmul, show (r : ℝ) * ((3 - δ_tc) / 2 * Real.log (Real.log (k : ℝ))) =
          ((3 - δ_tc) / 2 * (r : ℝ)) * Real.log (Real.log (k : ℝ)) by ring,
          show (1 + δ_tc) * (k : ℝ) * Real.log (Real.log (r : ℝ)) =
          (k : ℝ) * ((1 + δ_tc) * Real.log (Real.log (r : ℝ))) by ring]
      have hfrac : (1 + δ_tc) / ((3 - δ_tc) / 2) ≤ (1 + δ_tc) ^ 2 * (2 / 3 : ℝ) := by
        rw [div_le_iff₀ (by linarith only [hδ1])]
        have heq : (1 + δ_tc) ^ 2 * (2 / 3 : ℝ) * ((3 - δ_tc) / 2) = (1 + δ_tc) ^ 2 * (1 - δ_tc / 3) := by ring
        linarith only [hpoly, heq]
      have hmul := mul_le_mul_of_nonneg_right hfrac (show 0 ≤ (k : ℝ) / Real.log (Real.log (k : ℝ)) by positivity)
      linarith only [hstep1, hmul]
    refine ⟨k, hk_mem, fun s hs => ?_⟩
    rcases collatzDrift_between_landmark_ch hn1 s with ⟨j, _, hj_lo, hj_hi, hbtw⟩
    have hj_le_r : j ≤ r := by
      by_contra hgt
      have hr1_le : r + 1 ≤ j := by omega
      have hmono_tau : ∀ a b : ℕ, a ≤ b → a + compOddCount a n ≤ b + compOddCount b n := by
        intro a b hab; induction b, hab using Nat.le_induction with
        | base => exact le_rfl
        | succ b hab ih => rw [compOddCount_succ_ch]; omega
      have h1 := hmono_tau (r + 1) j hr1_le
      have h2 : k < (r + 1) + compOddCount (r + 1) n := by
        dsimp only [k]; rw [compOddCount_succ_ch]; omega
      omega
    have herr_j := hland_err j (le_trans hj_le_r hr_mcut)
    have htri : |collatzDrift s n| ≤ σ_L * |(ssrwPos j w : ℝ)| + 4 := by
      have h1 := abs_add_le (collatzDrift s n - collatzDrift (j + compOddCount j n) n)
        (collatzDrift (j + compOddCount j n) n)
      rw [sub_add_cancel] at h1
      have h2 := abs_add_le (collatzDrift (j + compOddCount j n) n - σ_L * (ssrwPos j w : ℝ))
        (σ_L * (ssrwPos j w : ℝ))
      rw [sub_add_cancel, abs_mul, abs_of_pos hσL_pos] at h2
      linarith only [h1, h2, hbtw, herr_j]
    have hWj := hall j hj_le_r
    have h4 := hE_eps k (by omega)
    have hsc_pos := hσC_pos k (by omega)
    have hmul1 := mul_le_mul_of_nonneg_left hWj (le_of_lt hσL_pos)
    have hmul2 := mul_le_mul_of_nonneg_left hch_up (show 0 ≤ σ_L * (c_star + ε / 4) by positivity)
    have hEq : σ_L * (c_star + ε / 4) * ((1 + δ_tc) * Real.sqrt (2 / 3 : ℝ) * chungScale k) =
        (c_star + ε / 4) * (1 + δ_tc) * collatzChungScale k := by rw [hσC_eq k]; ring
    have hcoeff : (c_star + ε / 4) * (1 + δ_tc) ≤ c_star + 3 * ε / 4 := by
      nlinarith only [hδ_eps, hδ0, hε, hcstar_pos]
    have hmul3 := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hsc_pos)
    linarith only [htri, hmul1, hmul2, hEq, hmul3, h4]
  exact ⟨hlower, hupper⟩

/-- **Theorem 3.2 (`standard_chung_lil_Icc`) — Unconditional Standard Collatz (`C^k`) Chung's Other LIL on `[1, X]`**:
For EVERY `c > 0` (covering the full `4.82×`-past-Terras range `0 < c < 3 / log(4/3)`), EVERY `ε > 0`,
and EVERY `γ > 0`, there exists `X₀` such that for all `X ≥ X₀`, at least `(1 - γ) * X` integers
`n ∈ [1, X]` satisfy Chung's Other LIL (`π / √8`) for Standard Collatz `C^k` at exact scale
`(√2 * log 6 / (3 * √3)) * √(j / log log j)` on `[⌊(log n)^(1/4)⌋₊, ⌊c log n⌋₊]`. -/
theorem standard_chung_lil_Icc {c ε γ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
      1 - γ ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
          let b := ⌊c * Real.log (n : ℝ)⌋₊
          (∀ k ∈ Finset.Icc a b, ∃ s ≤ k, (Real.pi / Real.sqrt 8 - ε) * collatzChungScale k ≤ |collatzDrift s n|) ∧
          (∃ k ∈ Finset.Icc a b, ∀ s ≤ k, |collatzDrift s n| ≤ (Real.pi / Real.sqrt 8 + ε) * collatzChungScale k) ∧
          |collatzChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε)).card : ℝ) / (X : ℝ) := by
  set c_star : ℝ := Real.pi / Real.sqrt 8
  have hcstar_pos : 0 < c_star := by dsimp only [c_star]; positivity
  set σ_L : ℝ := Real.log 6 / 3
  have hσL_pos : 0 < σ_L := div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 6)) (by norm_num)
  set σ_C : ℝ := Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)
  have hσC_pos : 0 < σ_C := by
    dsimp only [σ_C]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (Real.log_pos (by norm_num : (1 : ℝ) < 6)))
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
  set c₁ : ℝ := min c (1 / (3 * Real.log 2))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₁_pos : 0 < c₁ := lt_min hc (by positivity)
  have hc₁_le_c : c₁ ≤ c := min_le_left _ _
  have hc₁_le_terras : c₁ ≤ 1 / (3 * Real.log 2) := min_le_right _ _
  set δ_tc : ℝ := min (1 / 8) (ε / (4 * c_star + 4 * ε))
  have hδ0 : 0 < δ_tc := lt_min (by norm_num) (by positivity)
  have hδ1 : δ_tc ≤ 1 / 8 := min_le_left _ _
  have hδ_eps : δ_tc * (c_star + ε) ≤ ε / 4 := by
    have h1 : δ_tc ≤ ε / (4 * c_star + 4 * ε) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ c_star + ε by positivity)
    have hsimp : ε / (4 * c_star + 4 * ε) * (c_star + ε) = ε / 4 := by
      have hne : 4 * c_star + 4 * ε ≠ 0 := by positivity
      field_simp [hne]
    linarith only [h2, hsimp]
  set R : ℝ := 4 * c / (3 * c₁)
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  set C_top : ℝ := (c_star + 1) * Real.sqrt R + 2
  have hCtop_pos : 0 < C_top := by dsimp only [C_top]; positivity
  -- Invoke the three §1 SSRW Chung LIL theorems with tolerance `γ / 6` each!
  rcases ssrw_chung_lil_lower (show 0 < ε / 2 by positivity) (show 0 < γ / 6 by positivity) with ⟨m_lo, hm_lo16, hm_lo⟩
  rcases ssrw_small_ball_single_tendsto_zero hCtop_pos (show 0 < γ / 6 by positivity) with ⟨m_top, hm_top16, hm_top⟩
  rcases ssrw_chung_lil_upper (show 0 < ε / 4 by positivity) (show 0 < γ / 6 by positivity)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) with ⟨m_up, hm_up16, hm_up⟩
  rcases (Filter.tendsto_atTop_atTop.mp chungScale_tendsto_atTop_ch) (max (16 / (ε * σ_C)) (1 / σ_L)) with ⟨J_err, hJ_err⟩
  set M_lo : ℕ := max 16 (max m_lo (max J_err (max (⌈16 / δ_tc⌉₊ + 1)
    (max (⌈Real.exp (Real.exp (Real.log 2 / δ_tc))⌉₊ + 1)
      (⌈((c_star + ε / 4 + C_top + 4) / (δ_tc / 4)) ^ 2⌉₊ + 1)))))
  set M_cut : ℕ := max 16 (max m_up m_top)
  set L₀ : ℝ := max (max 16 (max (12 / γ) (100 * c₁ + 10)))
    (max (2 * (2 * (M_lo : ℝ) + 4) ^ 4)
      (max ((4 / c₁) * ((M_cut : ℝ) + 2)) (max (8 / c₁) ((8 / c₁) ^ 2))))
  have hL0_ge16 : 16 ≤ L₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨⌈Real.exp L₀⌉₊ + 2, fun {X} hX => ?_⟩
  have hX_ge_exp : Real.exp L₀ ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L₀ ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hX_ge_exp; rwa [Real.log_exp] at h1
  have hL_ge16 : 16 ≤ L := le_trans hL0_ge16 hL_ge
  have hL_pos : 0 < L := by linarith only [hL_ge16]
  have hlogL_le : Real.log L ≤ L / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
    have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
      calc Real.log L = Real.log (Real.sqrt L ^ 2) := by rw [Real.sq_sqrt (le_of_lt hL_pos)]
        _ = 2 * Real.log (Real.sqrt L) := by rw [Real.log_pow]; norm_num
    have h4 : (4 : ℝ) ≤ Real.sqrt L := by
      have := Real.sqrt_le_sqrt hL_ge16
      rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (le_of_lt hL_pos)
    nlinarith only [h1, h2, h4, hsq]
  set a_lo : ℕ := ⌊(L / 2) ^ (1 / 4 : ℝ)⌋₊ / 2
  set a_X : ℕ := ⌊L ^ (1 / 4 : ℝ)⌋₊
  set m_cut_lo : ℕ := ⌊(c₁ / 4) * L⌋₊
  set m_cut : ℕ := ⌊c₁ * L⌋₊
  set b_X : ℕ := ⌊c * L⌋₊
  have ha_lo_ge : M_lo ≤ a_lo := by
    have h1 : 2 * (2 * (M_lo : ℝ) + 4) ^ 4 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
    have h2 : (2 * (M_lo : ℝ) + 4) ^ 4 ≤ L / 2 := by linarith only [h1]
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (2 * (M_lo : ℝ) + 4) 4, ← Real.rpow_mul (by positivity)] at h3
    norm_num at h3
    have hfl : 2 * M_lo + 4 ≤ ⌊(L / 2) ^ (1 / 4 : ℝ)⌋₊ := Nat.le_floor (by push_cast; linarith only [h3])
    dsimp only [a_lo]; omega
  have ha_lo_16 : 16 ≤ a_lo := le_trans (le_max_left _ _) ha_lo_ge
  have ha_lo_mlo : m_lo ≤ a_lo := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha_lo_ge
  have ha_lo_Jerr : J_err ≤ a_lo := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ha_lo_ge
  have ha_lo_le_aX : a_lo ≤ a_X := by
    have h1 : ⌊(L / 2) ^ (1 / 4 : ℝ)⌋₊ ≤ a_X :=
      Nat.floor_mono (Real.rpow_le_rpow (by positivity) (by linarith only [hL_pos]) (by norm_num))
    dsimp only [a_lo]; omega
  have hm_cut_lo_ge : M_cut ≤ m_cut_lo := by
    apply Nat.le_floor
    have h1 : (4 / c₁) * ((M_cut : ℝ) + 2) ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c₁ / 4 by positivity)
    have hsimp : (c₁ / 4) * ((4 / c₁) * ((M_cut : ℝ) + 2)) = (M_cut : ℝ) + 2 := by field_simp [ne_of_gt hc₁_pos]
    linarith only [hmul, hsimp]
  have hm_cut_lo_16 : 16 ≤ m_cut_lo := le_trans (le_max_left _ _) hm_cut_lo_ge
  have hm_cut_lo_mup : m_up ≤ m_cut_lo := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_cut_lo_ge
  have hm_cut_lo_mtop : m_top ≤ m_cut_lo := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_cut_lo_ge
  have h2m_cut_lo_le : 2 * m_cut_lo ≤ m_cut := by
    have h1 : (m_cut_lo : ℝ) ≤ (c₁ / 4) * L := Nat.floor_le (by positivity)
    have h2 : 2 * (m_cut_lo : ℝ) ≤ c₁ * L := by nlinarith only [h1, hc₁_pos, hL_pos]
    exact Nat.le_floor (by push_cast; linarith only [h2])
  have hm_cut_lo_le_cut : m_cut_lo ≤ m_cut := by omega
  have hm_cut_ge_top : m_top ≤ m_cut := le_trans hm_cut_lo_mtop hm_cut_lo_le_cut
  have haX_le_half : (a_X : ℝ) ≤ (m_cut_lo : ℝ) ^ (1 / 2 : ℝ) := by
    have h8c : 8 / c₁ ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
    have h8csq : (8 / c₁) ^ 2 ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
    have hcL1 : 1 ≤ (c₁ / 8) * L := by have := (div_le_iff₀ hc₁_pos).mp h8c; linarith only [this]
    have hsqrtL : Real.sqrt L ≤ (c₁ / 8) * L := by
      have hrt := Real.sqrt_le_sqrt h8csq
      rw [Real.sqrt_sq (by positivity)] at hrt
      have h1 := (div_le_iff₀ hc₁_pos).mp hrt
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (le_of_lt hL_pos)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg L)
      have h3 : 8 * Real.sqrt L ≤ c₁ * (Real.sqrt L * Real.sqrt L) := by
        linarith only [h2, show Real.sqrt L * c₁ * Real.sqrt L = c₁ * (Real.sqrt L * Real.sqrt L) by ring]
      rw [hsq] at h3; linarith only [h3]
    have hm_ge : Real.sqrt L ≤ (m_cut_lo : ℝ) := by
      have hfl : (c₁ / 4) * L - 1 ≤ (m_cut_lo : ℝ) := by linarith [Nat.lt_floor_add_one ((c₁ / 4) * L)]
      linarith only [hfl, hcL1, hsqrtL]
    have haX_le : (a_X : ℝ) ≤ L ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have hrpow : L ^ (1 / 4 : ℝ) = (Real.sqrt L) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hL_pos)]; norm_num
    rw [hrpow] at haX_le
    exact le_trans haX_le (Real.rpow_le_rpow (Real.sqrt_nonneg _) hm_ge (by norm_num))
  have haX_le_mcut_lo : a_X ≤ m_cut_lo := by
    have hm_ge1 : (1 : ℝ) ≤ (m_cut_lo : ℝ) := by exact_mod_cast (show 1 ≤ m_cut_lo by omega)
    have h1 : (m_cut_lo : ℝ) ^ (1 / 2 : ℝ) ≤ (m_cut_lo : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact_mod_cast (le_trans haX_le_half h1)
  have ha_lo_le_cut : a_lo ≤ m_cut := le_trans ha_lo_le_aX (le_trans haX_le_mcut_lo hm_cut_lo_le_cut)
  have hbX_le_ratio : (b_X : ℝ) ≤ R * ((3 / 2 : ℝ) * (m_cut : ℝ)) := by
    have h8c : 8 / c₁ ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
    have hcL2 : 2 ≤ c₁ * L := by have := (div_le_iff₀ hc₁_pos).mp h8c; linarith only [this]
    have hm_ge : (c₁ / 2) * L ≤ (m_cut : ℝ) := by
      have hfl : c₁ * L - 1 ≤ (m_cut : ℝ) := by linarith [Nat.lt_floor_add_one (c₁ * L)]
      linarith only [hfl, hcL2]
    have hb_le : (b_X : ℝ) ≤ c * L := Nat.floor_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hm_ge (show 0 ≤ R * (3 / 2 : ℝ) by positivity)
    have hsimp : R * (3 / 2 : ℝ) * ((c₁ / 2) * L) = c * L := by dsimp only [R]; field_simp [ne_of_gt hc₁_pos]; ring
    linarith only [hb_le, hmul, hsimp, show R * ((3 / 2 : ℝ) * (m_cut : ℝ)) = R * (3 / 2 : ℝ) * (m_cut : ℝ) by ring]
  -- Combined bad SSRW event on `Fin m_cut → Bool`:
  let BadW : (Fin m_cut → Bool) → Prop := fun w =>
    (∃ r ∈ Finset.Icc a_lo m_cut, ∀ j ≤ r, |(ssrwPos j w : ℝ)| ≤ (Real.pi / Real.sqrt 8 - ε / 2) * chungScale r) ∨
    (∀ j ≤ m_cut, |(ssrwPos j w : ℝ)| ≤ C_top * chungScale m_cut) ∨
    (∀ r ∈ Finset.Icc a_X m_cut_lo, ∃ j ≤ r, (Real.pi / Real.sqrt 8 + ε / 4) * chungScale r < |(ssrwPos j w : ℝ)|)
  have hBadW_prob : ssrwProb m_cut BadW ≤ γ / 2 := by
    have h1 := hm_lo ha_lo_mlo ha_lo_le_cut
    have h2 := hm_top hm_cut_ge_top
    have h3_lo := hm_up hm_cut_lo_mup (le_trans ha_lo_16 ha_lo_le_aX) haX_le_half
    have h3 : ssrwProb m_cut (fun w => ∀ r ∈ Finset.Icc a_X m_cut_lo, ∃ j ≤ r,
          (Real.pi / Real.sqrt 8 + ε / 4) * chungScale r < |(ssrwPos j w : ℝ)|) ≤ γ / 6 := by
      have hproj : ssrwProb m_cut (fun w => ∀ r ∈ Finset.Icc a_X m_cut_lo, ∃ j ≤ r,
            (Real.pi / Real.sqrt 8 + ε / 4) * chungScale r < |(ssrwPos j w : ℝ)|) =
          ssrwProb m_cut_lo (fun w => ∀ r ∈ Finset.Icc a_X m_cut_lo, ∃ j ≤ r,
            (Real.pi / Real.sqrt 8 + ε / 4) * chungScale r < |(ssrwPos j w : ℝ)|) := by
        rw [ssrwProb_proj_prefix_ch hm_cut_lo_le_cut]
        apply ssrwProb_congr; intro w
        have heq : ∀ j ≤ m_cut_lo, ssrwPos j (fun k : Fin m_cut_lo => w ⟨k.val, lt_of_lt_of_le k.isLt hm_cut_lo_le_cut⟩) = ssrwPos j w := by
          intro j hj; unfold ssrwPos
          refine Finset.sum_nbij (fun k : Fin m_cut_lo => ⟨k.val, lt_of_lt_of_le k.isLt hm_cut_lo_le_cut⟩) ?_ ?_ ?_ ?_
          · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
          · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
          · intro k hk; have hkj : k.val < j := (Finset.mem_filter.mp hk).2
            exact ⟨⟨k.val, lt_of_lt_of_le hkj hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, Fin.ext rfl⟩
          · intro k _; rfl
        constructor
        · intro h r hr; rcases h r hr with ⟨j, hj, hlt⟩
          exact ⟨j, hj, by rw [heq j (le_trans hj (Finset.mem_Icc.mp hr).2)]; exact hlt⟩
        · intro h r hr; rcases h r hr with ⟨j, hj, hlt⟩
          exact ⟨j, hj, by rw [← heq j (le_trans hj (Finset.mem_Icc.mp hr).2)]; exact hlt⟩
      rw [hproj]; exact h3_lo
    have hu1 := ssrwProb_union_le m_cut
      (fun w => ∃ r ∈ Finset.Icc a_lo m_cut, ∀ j ≤ r, |(ssrwPos j w : ℝ)| ≤ (Real.pi / Real.sqrt 8 - ε / 2) * chungScale r)
      (fun w => (∀ j ≤ m_cut, |(ssrwPos j w : ℝ)| ≤ C_top * chungScale m_cut) ∨
        (∀ r ∈ Finset.Icc a_X m_cut_lo, ∃ j ≤ r, (Real.pi / Real.sqrt 8 + ε / 4) * chungScale r < |(ssrwPos j w : ℝ)|))
    have hu2 := ssrwProb_union_le m_cut
      (fun w => ∀ j ≤ m_cut, |(ssrwPos j w : ℝ)| ≤ C_top * chungScale m_cut)
      (fun w => ∀ r ∈ Finset.Icc a_X m_cut_lo, ∃ j ≤ r, (Real.pi / Real.sqrt 8 + ε / 4) * chungScale r < |(ssrwPos j w : ℝ)|)
    linarith only [hu1, hu2, h1, h2, h3]
  -- Terras coupling error `2 ^ m_cut / X ≤ γ / 6`:
  have h2m_le : (2 : ℝ) ^ m_cut ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
    have hm_le : (m_cut : ℝ) ≤ (1 / (3 * Real.log 2)) * L :=
      le_trans (Nat.floor_le (by positivity)) (mul_le_mul_of_nonneg_right hc₁_le_terras (le_of_lt hL_pos))
    have hlog_le : (m_cut : ℝ) * Real.log 2 ≤ (1 / 3 : ℝ) * L := by
      have hmul := mul_le_mul_of_nonneg_right hm_le (le_of_lt hlog2_pos)
      have hsimp : 1 / (3 * Real.log 2) * L * Real.log 2 = 1 / 3 * L := by field_simp [ne_of_gt hlog2_pos]
      linarith only [hmul, hsimp]
    calc (2 : ℝ) ^ m_cut = Real.exp ((m_cut : ℝ) * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
      _ ≤ Real.exp ((1 / 3 : ℝ) * L) := Real.exp_le_exp.mpr hlog_le
      _ = (X : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
  have hterras_err : (2 : ℝ) ^ m_cut / (X : ℝ) ≤ γ / 6 := by
    have hdiv_le : (2 : ℝ) ^ m_cut / (X : ℝ) ≤ Real.exp (-((2 / 3 : ℝ) * L)) := by
      rw [div_le_iff₀ hX_pos]
      have hprod : Real.exp (-((2 / 3 : ℝ) * L)) * (X : ℝ) = (X : ℝ) ^ (1 / 3 : ℝ) := by
        calc Real.exp (-((2 / 3 : ℝ) * L)) * (X : ℝ)
            = Real.exp (-((2 / 3 : ℝ) * L)) * Real.exp L := by rw [Real.exp_log hX_pos]
          _ = Real.exp ((1 / 3 : ℝ) * L) := by rw [← Real.exp_add]; congr 1; ring
          _ = (X : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
      linarith only [h2m_le, hprod]
    have h12γ : 12 / γ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge
    have hexp_inv : Real.exp (-((2 / 3 : ℝ) * L)) ≤ γ / 6 := by
      have h1 : (2 / 3 : ℝ) * L ≤ Real.exp ((2 / 3 : ℝ) * L) := by linarith [Real.add_one_le_exp ((2 / 3 : ℝ) * L)]
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 6)]
      have h2 := (div_le_iff₀ hγ).mp h12γ
      nlinarith only [h1, h2, hγ]
    exact le_trans hdiv_le hexp_inv
  set N_lo : ℕ := ⌈(X : ℝ) / L⌉₊
  have hL100 : 100 * c₁ + 10 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge
  have ha_lo_big : 16 / δ_tc ≤ (a_lo : ℝ) := by
    have h1 : ⌈16 / δ_tc⌉₊ ≤ a_lo :=
      le_trans (by omega : ⌈16 / δ_tc⌉₊ ≤ ⌈16 / δ_tc⌉₊ + 1)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ha_lo_ge))))
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have ha_lo_ll : Real.log 2 / δ_tc ≤ Real.log (Real.log (a_lo : ℝ)) := by
    have h1 : ⌈Real.exp (Real.exp (Real.log 2 / δ_tc))⌉₊ ≤ a_lo :=
      le_trans (by omega : ⌈Real.exp (Real.exp (Real.log 2 / δ_tc))⌉₊ ≤ ⌈Real.exp (Real.exp (Real.log 2 / δ_tc))⌉₊ + 1)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ha_lo_ge)))))
    have h2 : Real.exp (Real.exp (Real.log 2 / δ_tc)) ≤ (a_lo : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
    have h3 : Real.exp (Real.log 2 / δ_tc) ≤ Real.log (a_lo : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
    have h4 := Real.log_le_log (Real.exp_pos _) h3; rwa [Real.log_exp] at h4
  have ha_lo_rt : ((c_star + ε / 4 + C_top + 4) / (δ_tc / 4)) ^ 2 ≤ (a_lo : ℝ) := by
    have h1 : ⌈((c_star + ε / 4 + C_top + 4) / (δ_tc / 4)) ^ 2⌉₊ ≤ a_lo :=
      le_trans (by omega : ⌈((c_star + ε / 4 + C_top + 4) / (δ_tc / 4)) ^ 2⌉₊ ≤ ⌈((c_star + ε / 4 + C_top + 4) / (δ_tc / 4)) ^ 2⌉₊ + 1)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ha_lo_ge)))))
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have hgood_of_not_bad : ∀ n ∈ Finset.Icc N_lo X, ¬ BadW (compParityVec m_cut n) →
      let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
      let b := ⌊c * Real.log (n : ℝ)⌋₊
      (∀ k ∈ Finset.Icc a b, ∃ s ≤ k, (Real.pi / Real.sqrt 8 - ε) * collatzChungScale k ≤ |collatzDrift s n|) ∧
      (∃ k ∈ Finset.Icc a b, ∀ s ≤ k, |collatzDrift s n| ≤ (Real.pi / Real.sqrt 8 + ε) * collatzChungScale k) ∧
      |collatzChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε := by
    intro n hn hnbad
    have hn_lo : (X : ℝ) / L ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
    have hn_hi : (n : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
    have hn1 : 1 ≤ n := by
      have hXL : 1 ≤ (X : ℝ) / L := by rw [one_le_div hL_pos]; linarith [Real.log_le_sub_one_of_pos hX_pos]
      exact_mod_cast (le_trans hXL hn_lo)
    have hlogn_ge : L / 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.log ((X : ℝ) / L) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hn_lo
      rw [Real.log_div (ne_of_gt hX_pos) (ne_of_gt hL_pos)] at h1; linarith only [h1, hlogL_le]
    have hlogn_le : Real.log (n : ℝ) ≤ L := Real.log_le_log (lt_of_lt_of_le (by positivity) hn_lo) hn_hi
    set a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
    set b := ⌊c * Real.log (n : ℝ)⌋₊
    have ha_ge : 2 * a_lo ≤ a := by
      have h1 : ⌊(L / 2) ^ (1 / 4 : ℝ)⌋₊ ≤ a := Nat.floor_mono (Real.rpow_le_rpow (by positivity) hlogn_ge (by norm_num))
      dsimp only [a_lo]; omega
    have ha_le : a ≤ a_X := Nat.floor_mono (Real.rpow_le_rpow (by positivity) hlogn_le (by norm_num))
    have hb_ge : 2 * m_cut_lo ≤ b := by
      have h1 : (m_cut_lo : ℝ) ≤ (c₁ / 4) * L := Nat.floor_le (by positivity)
      have h2 : 2 * (m_cut_lo : ℝ) ≤ c * Real.log (n : ℝ) := by nlinarith only [h1, hc₁_le_c, hlogn_ge, hc₁_pos, hL_pos]
      exact Nat.le_floor (by push_cast; linarith only [h2])
    have hb_le : b ≤ b_X := Nat.floor_mono (by nlinarith only [hc, hlogn_le])
    have hab : a ≤ b := by omega
    have hnot1 : ∀ r ∈ Finset.Icc a_lo m_cut, ∃ j ≤ r, (Real.pi / Real.sqrt 8 - ε / 2) * chungScale r < |(ssrwPos j (compParityVec m_cut n) : ℝ)| := by
      intro r hr; by_contra h; push Not at h; exact hnbad (Or.inl ⟨r, hr, h⟩)
    have hnot2 : ∃ j ≤ m_cut, C_top * chungScale m_cut < |(ssrwPos j (compParityVec m_cut n) : ℝ)| := by
      by_contra h; push Not at h; exact hnbad (Or.inr (Or.inl h))
    have hnot3 : ∃ r ∈ Finset.Icc a_X m_cut_lo, ∀ j ≤ r, |(ssrwPos j (compParityVec m_cut n) : ℝ)| ≤ (Real.pi / Real.sqrt 8 + ε / 4) * chungScale r := by
      by_contra h; push Not at h; exact hnbad (Or.inr (Or.inr h))
    have hE_eps : ∀ k, a_lo ≤ k → (4 : ℝ) ≤ (ε / 4) * collatzChungScale k := by
      intro k hk
      have hch := le_trans (le_max_left _ _) (hJ_err k (le_trans ha_lo_Jerr hk))
      have h1 := (div_le_iff₀ (mul_pos hε hσC_pos)).mp hch
      unfold collatzChungScale; dsimp only [σ_C] at h1; linarith only [h1]
    have hE_sig : (1 : ℝ) ≤ (Real.log 6 / 3) * chungScale m_cut := by
      have hch := le_trans (le_max_right _ _) (hJ_err m_cut (le_trans ha_lo_Jerr ha_lo_le_cut))
      have h1 := (div_le_iff₀ hσL_pos).mp hch
      dsimp only [σ_L] at h1; linarith only [h1]
    have herr : ∀ r ≤ m_cut, |compDrift r n - (Real.log 3 / 2) * (ssrwPos r (compParityVec m_cut n) : ℝ)| ≤ 1 :=
      fun _ hr => comp_orbit_err_le_one_ch hX1 hc₁_pos
        (le_trans (by omega : 1 ≤ 16) (le_trans hm_cut_lo_16 hm_cut_lo_le_cut))
        hL_ge16 hL100 (Nat.floor_le (by positivity)) h2m_le rfl hn hr
    have ⟨hlower, hupper⟩ := standard_chung_det_transfer_ch hn1 hε hδ0 hδ1 hδ_eps hR_pos le_rfl
      ha_lo_16 ha_ge ha_le haX_le_mcut_lo h2m_cut_lo_le hb_ge hb_le hbX_le_ratio
      ha_lo_big ha_lo_ll ha_lo_rt hE_eps hE_sig herr hnot1 hnot2 hnot3
    have hmin : |collatzChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε := by
      unfold collatzChungMin; simp only [hab, ↓reduceDIte]
      exact (chungMin_abs_sub_le_iff_ch (fun i => collatzDrift i n) collatzChungScale hab
        (fun k hk => mul_pos hσC_pos (chungScale_pos_of_ge_sixteen_ch (by have := (Finset.mem_Icc.mp hk).1; omega)))
        (Real.pi / Real.sqrt 8) ε).mpr ⟨hlower, hupper⟩
    exact ⟨hlower, hupper, hmin⟩
  have hNlo_div : (N_lo : ℝ) / (X : ℝ) ≤ γ / 6 := by
    have hNlo_le : (N_lo : ℝ) ≤ (X : ℝ) / L + 1 := by
      dsimp only [N_lo]; linarith [Nat.ceil_lt_add_one (show 0 ≤ (X : ℝ) / L by positivity)]
    have h12γ : 12 / γ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge
    have h1L : 1 / L ≤ γ / 12 := by
      rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 12)]
      have := (div_le_iff₀ hγ).mp h12γ; linarith only [this]
    have h1X : 1 / (X : ℝ) ≤ γ / 12 := by
      have hLX : L ≤ (X : ℝ) := by linarith [Real.log_le_sub_one_of_pos hX_pos]
      exact le_trans (div_le_div_of_nonneg_left zero_le_one hL_pos hLX) h1L
    calc (N_lo : ℝ) / (X : ℝ) ≤ ((X : ℝ) / L + 1) / (X : ℝ) := div_le_div_of_nonneg_right hNlo_le (le_of_lt hX_pos)
      _ = 1 / L + 1 / (X : ℝ) := by field_simp [ne_of_gt hX_pos, ne_of_gt hL_pos]
      _ ≤ γ / 6 := by linarith only [h1L, h1X]
  exact probIcc_good_ge_of_bad_sub_ch hX1
    (fun n : ℕ =>
      let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
      let b := ⌊c * Real.log (n : ℝ)⌋₊
      (∀ k ∈ Finset.Icc a b, ∃ s ≤ k, (Real.pi / Real.sqrt 8 - ε) * collatzChungScale k ≤ |collatzDrift s n|) ∧
      (∃ k ∈ Finset.Icc a b, ∀ s ≤ k, |collatzDrift s n| ≤ (Real.pi / Real.sqrt 8 + ε) * collatzChungScale k) ∧
      |collatzChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε)
    BadW hgood_of_not_bad hNlo_div hBadW_prob hterras_err hγ

/-- **Theorem 3.3 (`standard_chung_lil_natDensityOne`) — Natural Density `1` Standard Collatz (`C^k`) Chung's Other LIL**:
For EVERY `c > 0` (covering `0 < c < 3 / log(4/3)`, `4.82×` past Terras) and EVERY `ε > 0`,
the set of `n ∈ ℕ` satisfying Chung's Other LIL (`π / √8`) for Standard Collatz `C^k` at exact scale
`(√2 * log 6 / (3 * √3)) * √(j / log log j)` on `[⌊(log n)^(1/4)⌋₊, ⌊c log n⌋₊]` has natural density `1`. -/
theorem standard_chung_lil_natDensityOne {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
      let b := ⌊c * Real.log (n : ℝ)⌋₊
      (∀ k ∈ Finset.Icc a b, ∃ s ≤ k, (Real.pi / Real.sqrt 8 - ε) * collatzChungScale k ≤ |collatzDrift s n|) ∧
      (∃ k ∈ Finset.Icc a b, ∀ s ≤ k, |collatzDrift s n| ≤ (Real.pi / Real.sqrt 8 + ε) * collatzChungScale k) ∧
      |collatzChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε) := by
  refine hasNatDensityOne_of_Icc_tail_ch (fun {_} hγ => ?_)
  rcases standard_chung_lil_Icc hc hε hγ with ⟨X₀, hX₀⟩
  exact ⟨X₀, fun hX => ⟨_, hX₀ hX⟩⟩

/-! ### Part 3B: Syracuse (`S^k`) Chung's Other LIL at Scale `(√2 log 2) √(j / log log j)` -/

/-- Exact Chung scaling function for Syracuse `S^k`:
`(√2 * log 2) * √(j / log log j)` (matching `syrLILScale` in `Collatz.CollatzLIL`). -/
def syrChungScale (j : ℕ) : ℝ :=
  Real.sqrt 2 * Real.log 2 * chungScale j

/-- Normalized Chung small-ball minimum for Syracuse `S^k` over `j ∈ [m₁, m₂]`. -/
def syrChungMin (m₁ m₂ n : ℕ) : ℝ :=
  if h : m₁ ≤ m₂ then
    (Finset.Icc m₁ m₂).inf' (Finset.nonempty_Icc.mpr h)
      (fun j => ((Finset.range (j + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero j)) (fun i => |syrDrift i n|)) / syrChungScale j)
  else 0

/-! #### Self-Contained Coin-Flip Waiting-Time Bijection (`t_k = 2 k - Z_k`) -/

private def geomGapsAux_ch : ℕ → List Bool → List ℕ
  | _, [] => []
  | acc, true :: rest => (acc + 1) :: geomGapsAux_ch 0 rest
  | acc, false :: rest => geomGapsAux_ch (acc + 1) rest

private def geomGaps_ch (bs : List Bool) : List ℕ :=
  geomGapsAux_ch 0 bs

private def encodeGaps_ch : List ℕ → List Bool
  | [] => []
  | g :: rest => List.replicate (g - 1) false ++ true :: encodeGaps_ch rest

private theorem geomGapsAux_length_ch : ∀ (acc : ℕ) (bs : List Bool),
    (geomGapsAux_ch acc bs).length = bs.count true
  | _, [] => rfl
  | acc, true :: rest => by simp [geomGapsAux_ch, geomGapsAux_length_ch 0 rest]
  | acc, false :: rest => by simp [geomGapsAux_ch, geomGapsAux_length_ch (acc + 1) rest]

private theorem geomGaps_length_ch (bs : List Bool) : (geomGaps_ch bs).length = bs.count true :=
  geomGapsAux_length_ch 0 bs

private theorem geomGapsAux_pos_ch : ∀ (acc : ℕ) (bs : List Bool) (g : ℕ),
    g ∈ geomGapsAux_ch acc bs → 1 ≤ g
  | _, [], _, hg => by simp [geomGapsAux_ch] at hg
  | acc, true :: rest, g, hg => by
      simp only [geomGapsAux_ch, List.mem_cons] at hg
      rcases hg with rfl | hrest
      · omega
      · exact geomGapsAux_pos_ch 0 rest g hrest
  | acc, false :: rest, g, hg => geomGapsAux_pos_ch (acc + 1) rest g hg

private theorem geomGapsAux_sum_le_ch : ∀ (acc : ℕ) (bs : List Bool),
    (geomGapsAux_ch acc bs).sum ≤ acc + bs.length
  | _, [] => by simp [geomGapsAux_ch]
  | acc, true :: rest => by
      simp only [geomGapsAux_ch, List.sum_cons, List.length_cons]
      have := geomGapsAux_sum_le_ch 0 rest; omega
  | acc, false :: rest => by
      simp only [geomGapsAux_ch, List.length_cons]
      have := geomGapsAux_sum_le_ch (acc + 1) rest; omega

private theorem encodeGaps_length_ch : ∀ (gs : List ℕ), (∀ g ∈ gs, 1 ≤ g) →
    (encodeGaps_ch gs).length = gs.sum
  | [], _ => rfl
  | g :: rest, hpos => by
      have hg1 : 1 ≤ g := hpos g (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem g hx)
      simp [encodeGaps_ch, encodeGaps_length_ch rest hrest]; omega

private theorem geomGapsAux_replicate_false_ch : ∀ (k acc : ℕ) (bs : List Bool),
    geomGapsAux_ch acc (List.replicate k false ++ bs) = geomGapsAux_ch (acc + k) bs
  | 0, acc, bs => by simp
  | k + 1, acc, bs => by
      rw [List.replicate_succ, List.cons_append, geomGapsAux_ch, geomGapsAux_replicate_false_ch k (acc + 1) bs]
      congr 1; omega

private theorem geomGaps_encodeGaps_append_ch : ∀ (gs : List ℕ) (tail : List Bool),
    (∀ g ∈ gs, 1 ≤ g) →
    geomGaps_ch (encodeGaps_ch gs ++ tail) = gs ++ geomGaps_ch tail
  | [], tail, _ => by simp [encodeGaps_ch]
  | g :: rest, tail, hpos => by
      have hg1 : 1 ≤ g := hpos g (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem g hx)
      unfold geomGaps_ch encodeGaps_ch
      rw [List.append_assoc, geomGapsAux_replicate_false_ch, List.cons_append, geomGapsAux_ch,
        show 0 + (g - 1) + 1 = g by omega]
      exact congrArg (g :: ·) (geomGaps_encodeGaps_append_ch rest tail hrest)

private theorem list_sum_take_le_ch (l : List ℕ) (k : ℕ) : (l.take k).sum ≤ l.sum := by
  conv_rhs => rw [← List.take_append_drop k l]
  rw [List.sum_append]; omega

private theorem syracuseVals_take_ch : ∀ (m k N : ℕ), k ≤ m → (syracuseVals m N).take k = syracuseVals k N
  | 0, k, N, hk => by
      have hk0 : k = 0 := by omega
      subst hk0; simp [syracuseVals]
  | m + 1, 0, _, _ => by simp [syracuseVals]
  | m + 1, k + 1, N, hk => by
      simp only [syracuseVals, List.take_succ_cons]
      exact congrArg _ (syracuseVals_take_ch m k _ (by omega))

private theorem encodeGaps_geomGaps_take_append_drop_ch :
    ∀ (acc : ℕ) (bs : List Bool) (m : ℕ), m ≤ bs.count true → (m = 0 → acc = 0) →
      List.replicate acc false ++ bs =
        encodeGaps_ch ((geomGapsAux_ch acc bs).take m) ++ bs.drop (((geomGapsAux_ch acc bs).take m).sum - acc) ∧
        (1 ≤ m → acc ≤ ((geomGapsAux_ch acc bs).take m).sum)
  | acc, [], m, hm, hacc0 => by
      have hm0 : m = 0 := by simp at hm; omega
      have ha0 : acc = 0 := hacc0 hm0
      subst hm0; subst ha0; simp [geomGapsAux_ch, encodeGaps_ch]
  | acc, true :: rest, 0, _, hacc0 => by
      have ha0 : acc = 0 := hacc0 rfl
      subst ha0; simp [geomGapsAux_ch, encodeGaps_ch]
  | acc, true :: rest, m + 1, hm, _ => by
      simp only [List.count_cons_self] at hm
      have ih := encodeGaps_geomGaps_take_append_drop_ch 0 rest m (by omega) (fun _ => rfl)
      simp only [geomGapsAux_ch, List.take_succ_cons, encodeGaps_ch, List.sum_cons]
      have hdrop : (true :: rest).drop (acc + 1 + ((geomGapsAux_ch 0 rest).take m).sum - acc) =
          rest.drop (((geomGapsAux_ch 0 rest).take m).sum) := by
        rw [show acc + 1 + ((geomGapsAux_ch 0 rest).take m).sum - acc =
          ((geomGapsAux_ch 0 rest).take m).sum + 1 by omega, List.drop_succ_cons]
      rw [hdrop, show acc + 1 - 1 = acc by omega, List.append_assoc, List.cons_append]
      constructor
      · congr 1; simpa using ih.1
      · intro _; omega
  | acc, false :: rest, 0, _, hacc0 => by
      have ha0 : acc = 0 := hacc0 rfl
      subst ha0; simp [geomGapsAux_ch, encodeGaps_ch]
  | acc, false :: rest, m + 1, hm, _ => by
      simp at hm
      have ih := encodeGaps_geomGaps_take_append_drop_ch (acc + 1) rest (m + 1) hm (fun h => absurd h (Nat.succ_ne_zero m))
      have hge := ih.2 (by omega)
      simp only [geomGapsAux_ch]
      have hrep : List.replicate acc false ++ false :: rest = List.replicate (acc + 1) false ++ rest := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      have hdrop : (false :: rest).drop (((geomGapsAux_ch (acc + 1) rest).take (m + 1)).sum - acc) =
          rest.drop (((geomGapsAux_ch (acc + 1) rest).take (m + 1)).sum - (acc + 1)) := by
        rw [show ((geomGapsAux_ch (acc + 1) rest).take (m + 1)).sum - acc =
          (((geomGapsAux_ch (acc + 1) rest).take (m + 1)).sum - (acc + 1)) + 1 by omega, List.drop_succ_cons]
      rw [hrep, hdrop]
      exact ⟨ih.1, fun _ => by omega⟩

private theorem geomGaps_take_prefix_eq_ch (bs : List Bool) {m : ℕ} (hm : m ≤ bs.count true) :
    bs = encodeGaps_ch ((geomGaps_ch bs).take m) ++ bs.drop (((geomGaps_ch bs).take m).sum) := by
  have h := (encodeGaps_geomGaps_take_append_drop_ch 0 bs m hm (fun _ => rfl)).1
  simpa [geomGaps_ch] using h

private theorem count_true_take_encodeGaps_ch :
    ∀ (gs : List ℕ) (tail : List Bool) (j : ℕ),
      (∀ g ∈ gs, 1 ≤ g) → j ≤ gs.length →
      ((encodeGaps_ch gs ++ tail).take ((gs.take j).sum)).count true = j
  | [], _, j, _, hj => by
      have hj0 : j = 0 := by simpa using hj
      subst hj0; simp
  | g :: rest, tail, 0, _, _ => by simp
  | g :: rest, tail, j + 1, hpos, hj => by
      have hg1 : 1 ≤ g := hpos g (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem g hx)
      simp only [encodeGaps_ch, List.take_succ_cons, List.sum_cons, List.append_assoc, List.cons_append]
      have hlen1 : (List.replicate (g - 1) false ++ [true]).length = g := by simp; omega
      have hrew : List.replicate (g - 1) false ++ true :: (encodeGaps_ch rest ++ tail) =
          (List.replicate (g - 1) false ++ [true]) ++ (encodeGaps_ch rest ++ tail) := by
        simp [List.append_assoc]
      rw [hrew, List.take_append, List.take_of_length_le (by omega), hlen1, Nat.add_sub_cancel_left,
        List.count_append, List.count_append, List.count_replicate, List.count_singleton]
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, Bool.false_eq_true, zero_add]
      rw [count_true_take_encodeGaps_ch rest tail j hrest (by simp at hj; omega)]; omega

private theorem count_true_take_between_gaps_ch (bs : List Bool) {m j k : ℕ}
    (hm : m ≤ bs.count true) (hj : j < m)
    (hlo : ((geomGaps_ch bs).take j).sum ≤ k)
    (hhi : k < ((geomGaps_ch bs).take (j + 1)).sum) :
    (bs.take k).count true = j := by
  set gs : List ℕ := (geomGaps_ch bs).take m
  have hgs_len : gs.length = m := by
    rw [List.length_take, geomGaps_length_ch, Nat.min_eq_left hm]
  have hgs_pos : ∀ g ∈ gs, 1 ≤ g := fun g hg =>
    geomGapsAux_pos_ch 0 bs g (List.mem_of_mem_take hg)
  have htake_j : gs.take j = (geomGaps_ch bs).take j := by
    dsimp only [gs]; rw [List.take_take, Nat.min_eq_left (by omega)]
  have htake_j1 : gs.take (j + 1) = (geomGaps_ch bs).take (j + 1) := by
    dsimp only [gs]; rw [List.take_take, Nat.min_eq_left (by omega)]
  have hbs_eq : bs = encodeGaps_ch gs ++ bs.drop gs.sum := geomGaps_take_prefix_eq_ch bs hm
  have hsplit_gs : gs = gs.take j ++ gs[j]'(by omega) :: gs.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j gs]
    congr 1; exact (List.cons_getElem_drop_succ (h := by omega)).symm
  have hpos_j : 1 ≤ gs[j]'(by omega) := hgs_pos _ (List.getElem_mem _)
  have htake_j1_eq : (gs.take (j + 1)).sum = (gs.take j).sum + gs[j]'(by omega) := by
    rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton]
  have hpos_pre : ∀ g ∈ gs.take j, 1 ≤ g := fun g hg => hgs_pos g (List.mem_of_mem_take hg)
  have hlen_pre : (encodeGaps_ch (gs.take j)).length = (gs.take j).sum :=
    encodeGaps_length_ch _ hpos_pre
  have henc_append : ∀ l₁ l₂ : List ℕ, encodeGaps_ch (l₁ ++ l₂) = encodeGaps_ch l₁ ++ encodeGaps_ch l₂ := by
    intro l₁; induction l₁ with
    | nil => intro _; simp [encodeGaps_ch]
    | cons a as ih => intro l₂; simp [encodeGaps_ch, ih l₂, List.append_assoc]
  have hbs_split : bs = encodeGaps_ch (gs.take j) ++
      (List.replicate (gs[j]'(by omega) - 1) false ++ (true :: (encodeGaps_ch (gs.drop (j + 1)) ++ bs.drop gs.sum))) := by
    conv_lhs => rw [hbs_eq]
    have henc_split : encodeGaps_ch gs =
        encodeGaps_ch (gs.take j) ++ (List.replicate (gs[j]'(by omega) - 1) false ++ true :: encodeGaps_ch (gs.drop (j + 1))) := by
      conv_lhs => rw [hsplit_gs]; rw [henc_append, encodeGaps_ch]
    rw [henc_split, List.append_assoc, List.append_assoc, List.cons_append]
  rw [← htake_j] at hlo
  rw [← htake_j1, htake_j1_eq] at hhi
  have hk_sub_le : k - (gs.take j).sum ≤ gs[j]'(by omega) - 1 := by omega
  conv_lhs => rw [hbs_split]
  rw [List.take_append, List.take_of_length_le (by omega), hlen_pre,
    List.take_append_of_le_length (by simp; omega), List.take_replicate,
    List.count_append, List.count_replicate]
  simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero]
  have hcnt := count_true_take_encodeGaps_ch (gs.take j) [] j hpos_pre (by rw [List.length_take]; omega)
  simp only [List.append_nil, List.take_take, min_self] at hcnt
  rwa [List.take_of_length_le (by rw [hlen_pre])] at hcnt

private theorem ssrwPos_eq_two_mul_count_true_sub_ch {L : ℕ} (w : Fin L → Bool) {k : ℕ} (hk : k ≤ L) :
    ssrwPos k w = 2 * (((List.ofFn w).take k).count true : ℤ) - (k : ℤ) := by
  induction k with
  | zero => simp [ssrwPos_zero]
  | succ k ih =>
      have hkL : k < L := by omega
      rw [ssrwPos_succ hkL w, ih (by omega)]
      have htake : (List.ofFn w).take (k + 1) = (List.ofFn w).take k ++ [w ⟨k, hkL⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      rw [htake, List.count_append, List.count_singleton]
      cases hwk : w ⟨k, hkL⟩ <;> simp [ssrwStep] <;> ring

private theorem ssrwProb_count_true_lt_le_ch {m : ℕ} (hm : 1 ≤ m) :
    ssrwProb (4 * m) (fun w => (List.ofFn w).count true < m) ≤ Real.exp (-(m : ℝ) / 2) := by
  have hsub : ssrwProb (4 * m) (fun w => (List.ofFn w).count true < m) ≤
      ssrwProb (4 * m) (fun w => (2 * (m : ℝ)) ≤ (ssrwPos (4 * m) w : ℝ)) := by
    rw [← ssrwProb_neg (N := 4 * m) (E := fun w => (2 * (m : ℝ)) ≤ (ssrwPos (4 * m) w : ℝ))]
    apply ssrwProb_mono; intro w hw
    rw [ssrwPos_neg, Int.cast_neg, ssrwPos_eq_two_mul_count_true_sub_ch w le_rfl]
    have htake : (List.ofFn w).take (4 * m) = List.ofFn w := List.take_of_length_le (by simp)
    rw [htake]
    have hcnt : ((List.ofFn w).count true : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hw
    push_cast; linarith only [hcnt]
  have h1 := ssrw_hoeffding_one_sided (N := 4 * m) (by omega) (lam := 2 * (m : ℝ)) (by positivity)
  have hratio : -((2 * (m : ℝ)) ^ 2 / (2 * ((4 * m : ℕ) : ℝ))) = -(m : ℝ) / 2 := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hm_ne]; ring
  rw [hratio] at h1
  exact le_trans hsub h1

private theorem card_fin_ofFn_prefix_ch {L : ℕ} (p : List Bool) (hp : p.length ≤ L) :
    ((Finset.univ : Finset (Fin L → Bool)).filter (fun w => (List.ofFn w).take p.length = p)).card =
      2 ^ (L - p.length) := by
  set S : ℕ := p.length
  let e : (Fin (L - S) → Bool) → (Fin L → Bool) := fun tail i =>
    if hi : i.val < S then p[i.val]'(by omega) else tail ⟨i.val - S, by have := i.isLt; omega⟩
  have he_mem : ∀ tail, (List.ofFn (e tail)).take S = p := by
    intro tail; apply List.ext_getElem
    · simp [S, Nat.min_eq_left hp]
    · intro i h1 _; have hiS : i < S := by simp [S, Nat.min_eq_left hp] at h1; exact h1
      simp [e, hiS]
  have he_inj : Function.Injective e := by
    intro t₁ t₂ heq; funext j
    have hjL : S + j.val < L := by have := j.isLt; omega
    have hnot : ¬ S + j.val < S := by omega
    have h := congrFun heq ⟨S + j.val, hjL⟩
    simp only [e, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at h; exact h
  have hbij : ((Finset.univ : Finset (Fin L → Bool)).filter (fun w => (List.ofFn w).take S = p)).card =
      (Finset.univ : Finset (Fin (L - S) → Bool)).card := by
    symm; refine Finset.card_bij (fun tail _ => e tail) ?_ ?_ ?_
    · intro tail _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_mem tail⟩
    · intro t₁ _ t₂ _ h; exact he_inj h
    · intro w hw
      have htake : (List.ofFn w).take S = p := (Finset.mem_filter.mp hw).2
      refine ⟨fun j => w ⟨S + j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i.val < S
      · simp only [e, hi, ↓reduceDIte]
        have hget : ((List.ofFn w).take S)[i.val]'(by simp [Nat.min_eq_left hp]; exact hi) =
            p[i.val]'(by omega) := by congr 1
        simpa [List.getElem_take] using hget.symm
      · simp only [e, hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private theorem syrTupleLawTrunc_eq_ssrwProb_geomGaps_ch {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (P : List ℕ → Prop) :
    syrTupleLawTrunc m P (L + 1) =
      ssrwProb L (fun w => m ≤ (List.ofFn w).count true ∧ P ((geomGaps_ch (List.ofFn w)).take m)) := by
  have hm0 : m ≠ 0 := by omega
  unfold syrTupleLawTrunc; simp only [hm0, ↓reduceIte]
  set Good : Finset (Fin L → Bool) :=
    (Finset.univ : Finset (Fin L → Bool)).filter (fun w =>
      m ≤ (List.ofFn w).count true ∧ P ((geomGaps_ch (List.ofFn w)).take m))
  have hsum_card : (Good.card : ℝ) =
      ∑ S ∈ Finset.range (L + 1),
        ∑ _u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
            (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
          ((2 : ℝ) ^ (L - S)) := by
    have hmem_S : ∀ w ∈ Good, ((geomGaps_ch (List.ofFn w)).take m).sum ∈ Finset.range (L + 1) := by
      intro w _
      rw [Finset.mem_range]
      have h1 : ((geomGaps_ch (List.ofFn w)).take m).sum ≤ (geomGaps_ch (List.ofFn w)).sum :=
        list_sum_take_le_ch _ _
      have h2 := geomGapsAux_sum_le_ch 0 (List.ofFn w)
      simp only [zero_add, List.length_ofFn] at h2
      dsimp only [geomGaps_ch] at h1 ⊢; omega
    have hcard_nat : Good.card =
        ∑ S ∈ Finset.range (L + 1),
          (Good.filter (fun w => ((geomGaps_ch (List.ofFn w)).take m).sum = S)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun w => ((geomGaps_ch (List.ofFn w)).take m).sum) hmem_S]
    rw [hcard_nat, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro S hS
    have hSL : S ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS)
    set U_S : Finset (Fin m → Fin S) :=
      (Finset.univ : Finset (Fin m → Fin S)).filter
        (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1)))
    have hfiber_nat : (Good.filter (fun w => ((geomGaps_ch (List.ofFn w)).take m).sum = S)).card =
        ∑ _u ∈ U_S, 2 ^ (L - S) := by
      set Good_S : Finset (Fin L → Bool) := Good.filter (fun w => ((geomGaps_ch (List.ofFn w)).take m).sum = S)
      by_cases hS0 : S = 0
      · subst hS0
        have hG0 : Good_S = ∅ := by
          ext w; simp only [Good_S, Good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hcnt, _⟩, hsum0⟩
          set gs := (geomGaps_ch (List.ofFn w)).take m
          have hlen : gs.length = m := by rw [List.length_take, geomGaps_length_ch, Nat.min_eq_left hcnt]
          have hpos0 : 1 ≤ gs[0]'(by omega) := geomGapsAux_pos_ch 0 _ _ (List.mem_of_mem_take (List.getElem_mem _))
          have hle_sum : gs[0]'(by omega) ≤ gs.sum := List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.getElem_mem _)
          omega
        have hU0 : U_S = ∅ := by
          ext u; simp only [U_S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact fun _ => absurd (u ⟨0, by omega⟩).isLt (by omega)
        rw [hG0, hU0]; simp
      · have hSpos : 0 < S := Nat.pos_of_ne_zero hS0
        let toU : (Fin L → Bool) → (Fin m → Fin S) := fun w i =>
          if h1 : i.val < ((geomGaps_ch (List.ofFn w)).take m).length then
            if h2 : ((geomGaps_ch (List.ofFn w)).take m)[i.val]'h1 - 1 < S then
              ⟨((geomGaps_ch (List.ofFn w)).take m)[i.val]'h1 - 1, h2⟩
            else ⟨0, hSpos⟩
          else ⟨0, hSpos⟩
        have htoU_val : ∀ w (hw : w ∈ Good_S), ∀ i : Fin m,
            ((toU w i).val + 1) = ((geomGaps_ch (List.ofFn w)).take m)[i.val]'(by
              have hcnt := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.1
              rw [List.length_take, geomGaps_length_ch, Nat.min_eq_left hcnt]; exact i.isLt) := by
          intro w hw i
          rcases Finset.mem_filter.mp hw with ⟨hwG, hsumS⟩
          have hcnt := (Finset.mem_filter.mp hwG).2.1
          set gs := (geomGaps_ch (List.ofFn w)).take m
          have hlen : gs.length = m := by rw [List.length_take, geomGaps_length_ch, Nat.min_eq_left hcnt]
          have hi_lt : i.val < gs.length := by omega
          have hpos_i : 1 ≤ gs[i.val]'hi_lt := geomGapsAux_pos_ch 0 _ _ (List.mem_of_mem_take (List.getElem_mem hi_lt))
          have hle_sum : gs[i.val]'hi_lt ≤ S := by
            rw [← hsumS]; exact List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.getElem_mem hi_lt)
          have hsub_lt : gs[i.val]'hi_lt - 1 < S := by omega
          dsimp only [toU]; dsimp only [gs] at hi_lt hsub_lt hpos_i; simp only [hi_lt, hsub_lt, ↓reduceDIte]; omega
        have htoU_ofFn : ∀ w ∈ Good_S,
            List.ofFn (fun i : Fin m => (toU w i).val + 1) = (geomGaps_ch (List.ofFn w)).take m := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwG, _⟩
          have hcnt := (Finset.mem_filter.mp hwG).2.1
          apply List.ext_getElem
          · rw [List.length_ofFn, List.length_take, geomGaps_length_ch, Nat.min_eq_left hcnt]
          · intro i h1 _
            rw [List.length_ofFn] at h1
            simp only [List.getElem_ofFn]; exact htoU_val w hw ⟨i, h1⟩
        have hsum_ofFn_all : ∀ (k : ℕ) (f : Fin k → ℕ), ∑ i : Fin k, f i = (List.ofFn f).sum := by
          intro k; induction k with
          | zero => intro _; simp
          | succ k ih => intro f; rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]
        have htoU_mem : ∀ w ∈ Good_S, toU w ∈ U_S := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwG, hsumS⟩
          have hP := (Finset.mem_filter.mp hwG).2.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [hsum_ofFn_all m (fun i : Fin m => (toU w i).val + 1), htoU_ofFn w hw, hsumS]
          · rw [htoU_ofFn w hw]; exact hP
        rw [Finset.card_eq_sum_card_fiberwise htoU_mem]
        apply Finset.sum_congr rfl; intro u hu
        rcases Finset.mem_filter.mp hu with ⟨_, hu_sum, hu_P⟩
        set gs_u : List ℕ := List.ofFn (fun i : Fin m => (u i).val + 1)
        have hgs_u_pos : ∀ g ∈ gs_u, 1 ≤ g := by
          intro g hg; rcases List.mem_ofFn.mp hg with ⟨i, rfl⟩; omega
        have hgs_u_sum : gs_u.sum = S := by dsimp only [gs_u]; rw [← hsum_ofFn_all m, hu_sum]
        have hgs_u_len : gs_u.length = m := List.length_ofFn
        have henc_len : (encodeGaps_ch gs_u).length = S := by rw [encodeGaps_length_ch gs_u hgs_u_pos, hgs_u_sum]
        have hfiber_eq : Good_S.filter (fun w => toU w = u) =
            (Finset.univ : Finset (Fin L → Bool)).filter (fun w => (List.ofFn w).take (encodeGaps_ch gs_u).length = encodeGaps_ch gs_u) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hw, rfl⟩
            have hwG := (Finset.mem_filter.mp hw).1
            have hcnt := (Finset.mem_filter.mp hwG).2.1
            have hgs_eq : (geomGaps_ch (List.ofFn w)).take m = gs_u := (htoU_ofFn w hw).symm
            have hpref := geomGaps_take_prefix_eq_ch (List.ofFn w) hcnt
            rw [hgs_eq] at hpref
            conv_lhs => rw [hpref]
            rw [List.take_left]
          · intro htake
            have hbs : List.ofFn w = encodeGaps_ch gs_u ++ (List.ofFn w).drop S := by
              conv_lhs => rw [← List.take_append_drop S (List.ofFn w)]
              rw [← henc_len, htake, henc_len]
            have hgaps : geomGaps_ch (List.ofFn w) = gs_u ++ geomGaps_ch ((List.ofFn w).drop S) := by
              conv_lhs => rw [hbs]; exact geomGaps_encodeGaps_append_ch gs_u _ hgs_u_pos
            have htake_m : (geomGaps_ch (List.ofFn w)).take m = gs_u := by
              rw [hgaps, ← hgs_u_len, List.take_left]
            have hcnt : m ≤ (List.ofFn w).count true := by
              rw [← geomGaps_length_ch, hgaps, List.length_append, hgs_u_len]; omega
            have hw_in : w ∈ Good_S := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnt, ?_⟩, ?_⟩
              · rw [htake_m]; exact hu_P
              · rw [htake_m, hgs_u_sum]
            refine ⟨hw_in, ?_⟩
            funext i; apply Fin.ext
            have hv := htoU_val w hw_in i
            have hgi : ((geomGaps_ch (List.ofFn w)).take m)[i.val]'(by rw [htake_m, hgs_u_len]; exact i.isLt) = (u i).val + 1 := by
              simp only [htake_m, gs_u, List.getElem_ofFn]
            omega
        rw [hfiber_eq, card_fin_ofFn_prefix_ch (encodeGaps_ch gs_u) (by omega), henc_len]
    rw [hfiber_nat, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro _ _; push_cast; rfl
  have hssrw_eq : ssrwProb L (fun w => m ≤ (List.ofFn w).count true ∧ P ((geomGaps_ch (List.ofFn w)).take m)) =
      (Good.card : ℝ) / (2 : ℝ) ^ L := by
    unfold ssrwProb; congr 3; ext w; simp [Good]
  rw [hssrw_eq, hsum_card, Finset.sum_div]
  apply Finset.sum_congr rfl; intro S hS
  have hSL : S ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS)
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro _ _
  rw [one_div, inv_pow, ← one_div, div_eq_div_iff (by positivity) (by positivity)]
  rw [one_mul, ← pow_add, Nat.sub_add_cancel hSL]

private theorem syrTupleLaw_le_ssrwProb_add_exp_ch {m : ℕ} (hm : 1 ≤ m) (P : List ℕ → Prop) :
    syrTupleLaw m P ≤
      ssrwProb (4 * m) (fun w => m ≤ (List.ofFn w).count true ∧ P ((geomGaps_ch (List.ofFn w)).take m)) +
        Real.exp (-(m : ℝ) / 2) := by
  have hhoeff := ssrwProb_count_true_lt_le_ch hm
  have hle_all : ∀ L : ℕ, syrTupleLawTrunc m P L ≤
      syrTupleLawTrunc m P (4 * m + 1) + ssrwProb (4 * m) (fun w₀ => (List.ofFn w₀).count true < m) := by
    intro L
    by_cases hL : L ≤ 4 * m + 1
    · have hmono : syrTupleLawTrunc m P L ≤ syrTupleLawTrunc m P (4 * m + 1) := by
        unfold syrTupleLawTrunc; simp only [show m ≠ 0 by omega, ↓reduceIte]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hL)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      linarith only [hmono, ssrwProb_nonneg (4 * m) (fun w₀ => (List.ofFn w₀).count true < m)]
    · set M : ℕ := L - 1
      have hLM : L = M + 1 := by omega
      have h4m_le_M : 4 * m ≤ M := by omega
      rw [hLM, syrTupleLawTrunc_eq_ssrwProb_geomGaps_ch hm M P,
        syrTupleLawTrunc_eq_ssrwProb_geomGaps_ch hm (4 * m) P]
      rw [ssrwProb_proj_prefix_ch h4m_le_M (fun w₀ => m ≤ (List.ofFn w₀).count true ∧ P ((geomGaps_ch (List.ofFn w₀)).take m)),
        ssrwProb_proj_prefix_ch h4m_le_M (fun w₀ => (List.ofFn w₀).count true < m)]
      refine le_trans (ssrwProb_mono M ?_) (ssrwProb_union_le M _ _)
      intro w ⟨_, hPw⟩
      set w₀ : Fin (4 * m) → Bool := fun i => w ⟨i.val, lt_of_lt_of_le i.isLt h4m_le_M⟩
      by_cases hcnt₀ : (List.ofFn w₀).count true < m
      · exact Or.inr hcnt₀
      · left; have hge₀ : m ≤ (List.ofFn w₀).count true := not_lt.mp hcnt₀
        refine ⟨hge₀, ?_⟩
        have hpref_w : List.ofFn w = List.ofFn w₀ ++ (List.ofFn w).drop (4 * m) := by
          conv_lhs => rw [← List.take_append_drop (4 * m) (List.ofFn w)]
          congr 1; apply List.ext_getElem
          · simp [Nat.min_eq_left h4m_le_M]
          · intro i _ _; simp [w₀]
        have htake_eq : (geomGaps_ch (List.ofFn w)).take m = (geomGaps_ch (List.ofFn w₀)).take m := by
          set gs₀ := (geomGaps_ch (List.ofFn w₀)).take m
          have hgs₀_pos : ∀ g ∈ gs₀, 1 ≤ g := fun g hg => geomGapsAux_pos_ch 0 _ g (List.mem_of_mem_take hg)
          have hgs₀_len : gs₀.length = m := by rw [List.length_take, geomGaps_length_ch, Nat.min_eq_left hge₀]
          have hw₀_eq := geomGaps_take_prefix_eq_ch (List.ofFn w₀) hge₀
          rw [hpref_w, hw₀_eq, List.append_assoc, geomGaps_encodeGaps_append_ch gs₀ _ hgs₀_pos,
            List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        rwa [← htake_eq]
  have hsup : syrTupleLaw m P ≤
      syrTupleLawTrunc m P (4 * m + 1) + ssrwProb (4 * m) (fun w₀ => (List.ofFn w₀).count true < m) := by
    unfold syrTupleLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩; exact hle_all L
  rw [syrTupleLawTrunc_eq_ssrwProb_geomGaps_ch hm (4 * m) P] at hsup
  linarith only [hsup, hhoeff]

/-- Exact waiting-time coupling identities between SSRW `W_s` and geometric-gap Syracuse walk
`Z_j = 2 j - (gs.take j).sum` at and between waiting times `t_j = (gs.take j).sum`. -/
private theorem ssrwPos_at_and_between_gaps_ch {L m : ℕ} (w : Fin L → Bool)
    (hm : m ≤ (List.ofFn w).count true) :
    let gs := (geomGaps_ch (List.ofFn w)).take m
    (∀ k ≤ m, (gs.take k).sum ≤ L ∧ ssrwPos ((gs.take k).sum) w = 2 * (k : ℤ) - ((gs.take k).sum : ℤ)) ∧
    (∀ k ≤ m, ∀ s < (gs.take k).sum, ∃ j < k,
      |(ssrwPos s w : ℝ)| ≤
        max |(2 * (j : ℤ) - ((gs.take j).sum : ℤ) : ℝ)|
            |(2 * ((j + 1 : ℕ) : ℤ) - ((gs.take (j + 1)).sum : ℤ) : ℝ)| + 1) ∧
    (∀ s ≤ L, ∀ k ≤ m, k ≤ ((List.ofFn w).take s).count true → (gs.take k).sum ≤ s) := by
  set gs := (geomGaps_ch (List.ofFn w)).take m
  have hgs_len : gs.length = m := by rw [List.length_take, geomGaps_length_ch, Nat.min_eq_left hm]
  have hgs_pos : ∀ g ∈ gs, 1 ≤ g := fun g hg => geomGapsAux_pos_ch 0 _ g (List.mem_of_mem_take hg)
  have hgs_sum_le : gs.sum ≤ L := by
    have h1 := list_sum_take_le_ch (geomGaps_ch (List.ofFn w)) m
    have h2 := geomGapsAux_sum_le_ch 0 (List.ofFn w)
    simp only [zero_add, List.length_ofFn] at h2
    dsimp only [gs, geomGaps_ch] at h1 ⊢; omega
  have htake_eq : ∀ k ≤ m, gs.take k = (geomGaps_ch (List.ofFn w)).take k := by
    intro k hk; dsimp only [gs]; rw [List.take_take, Nat.min_eq_left hk]
  have hat : ∀ k ≤ m, (gs.take k).sum ≤ L ∧ ssrwPos ((gs.take k).sum) w = 2 * (k : ℤ) - ((gs.take k).sum : ℤ) := by
    intro k hk
    have hsum_le : (gs.take k).sum ≤ L := le_trans (list_sum_take_le_ch gs k) hgs_sum_le
    refine ⟨hsum_le, ?_⟩
    rw [ssrwPos_eq_two_mul_count_true_sub_ch w hsum_le]
    have hpref := geomGaps_take_prefix_eq_ch (List.ofFn w) hm
    have hcnt : ((List.ofFn w).take (gs.take k).sum).count true = k := by
      conv_lhs => rw [hpref]
      exact count_true_take_encodeGaps_ch gs _ k hgs_pos (by omega)
    rw [hcnt]
  have hbetween : ∀ k ≤ m, ∀ s < (gs.take k).sum, ∃ j < k,
      |(ssrwPos s w : ℝ)| ≤
        max |(2 * (j : ℤ) - ((gs.take j).sum : ℤ) : ℝ)|
            |(2 * ((j + 1 : ℕ) : ℤ) - ((gs.take (j + 1)).sum : ℤ) : ℝ)| + 1 := by
    intro k hk s hs
    -- Find `j < k` with `(gs.take j).sum ≤ s < (gs.take (j + 1)).sum` by induction on `k`!
    have hex : ∃ j < k, (gs.take j).sum ≤ s ∧ s < (gs.take (j + 1)).sum := by
      induction k with
      | zero => simp at hs
      | succ k ih =>
          by_cases hlt : s < (gs.take k).sum
          · rcases ih (by omega) hlt with ⟨j, hjk, hlo, hhi⟩; exact ⟨j, by omega, hlo, hhi⟩
          · exact ⟨k, Nat.lt_succ_self k, not_lt.mp hlt, hs⟩
    rcases hex with ⟨j, hjk, hlo, hhi⟩
    refine ⟨j, hjk, ?_⟩
    have hs_le_L : s ≤ L := le_trans (le_of_lt hs) (hat k hk).1
    rw [ssrwPos_eq_two_mul_count_true_sub_ch w hs_le_L]
    have hcnt : ((List.ofFn w).take s).count true = j := by
      rw [htake_eq j (by omega)] at hlo
      rw [htake_eq (j + 1) (by omega)] at hhi
      exact count_true_take_between_gaps_ch (List.ofFn w) hm (by omega) hlo hhi
    rw [hcnt]
    have hloR : ((gs.take j).sum : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hlo
    have hhiR : (s : ℝ) + 1 ≤ ((gs.take (j + 1)).sum : ℝ) := by exact_mod_cast (show s + 1 ≤ (gs.take (j + 1)).sum by omega)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one]
    have hle1 : (2 * (j : ℝ) - (s : ℝ)) ≤ 2 * (j : ℝ) - ((gs.take j).sum : ℝ) := by linarith only [hloR]
    have hge1 : 2 * ((j : ℝ) + 1) - ((gs.take (j + 1)).sum : ℝ) - 1 ≤ 2 * (j : ℝ) - (s : ℝ) := by linarith only [hhiR]
    have habs_le : |2 * (j : ℝ) - (s : ℝ)| ≤
        max |2 * (j : ℝ) - ((gs.take j).sum : ℝ)| |2 * ((j : ℝ) + 1) - ((gs.take (j + 1)).sum : ℝ)| + 1 := by
      rw [abs_le]
      have h1 : 2 * (j : ℝ) - ((gs.take j).sum : ℝ) ≤ |2 * (j : ℝ) - ((gs.take j).sum : ℝ)| := le_abs_self _
      have h2 : -(2 * ((j : ℝ) + 1) - ((gs.take (j + 1)).sum : ℝ)) ≤ |2 * ((j : ℝ) + 1) - ((gs.take (j + 1)).sum : ℝ)| := neg_le_abs _
      constructor
      · linarith [le_max_right |2 * (j : ℝ) - ((gs.take j).sum : ℝ)| |2 * ((j : ℝ) + 1) - ((gs.take (j + 1)).sum : ℝ)|, hge1, h2]
      · linarith [le_max_left |2 * (j : ℝ) - ((gs.take j).sum : ℝ)| |2 * ((j : ℝ) + 1) - ((gs.take (j + 1)).sum : ℝ)|, hle1, h1]
    exact habs_le
  have hwait_le : ∀ s ≤ L, ∀ k ≤ m, k ≤ ((List.ofFn w).take s).count true → (gs.take k).sum ≤ s := by
    intro s _ k hk hcnt
    by_contra hgt
    have hs_lt : s < (gs.take k).sum := not_le.mp hgt
    have hex : ∃ j < k, (gs.take j).sum ≤ s ∧ s < (gs.take (j + 1)).sum := by
      clear hk hcnt hgt
      induction k with
      | zero => simp at hs_lt
      | succ k ih =>
          by_cases hlt : s < (gs.take k).sum
          · rcases ih hlt with ⟨j, hjk, hlo, hhi⟩; exact ⟨j, by omega, hlo, hhi⟩
          · exact ⟨k, Nat.lt_succ_self k, not_lt.mp hlt, hs_lt⟩
    rcases hex with ⟨j, hjk, hlo, hhi⟩
    rw [htake_eq j (by omega)] at hlo
    rw [htake_eq (j + 1) (by omega)] at hhi
    have hc := count_true_take_between_gaps_ch (List.ofFn w) hm (by omega) hlo hhi
    omega
  exact ⟨hat, hbetween, hwait_le⟩

/-! #### Syracuse Walk Chung LIL on `syrTupleLaw` via Waiting-Time Transfer -/

private theorem syrTupleLaw_chung_bad_le_ch {a_lo a_X m_cut_lo m_cut : ℕ}
    {ε γ δ_tc C_top : ℝ}
    (hε : 0 < ε) (hε_hi : ε ≤ Real.pi / Real.sqrt 8 / 2)
    (hδ0 : 0 < δ_tc) (hδ1 : δ_tc ≤ 1 / 16)
    (hδ_eps : δ_tc * (Real.pi / Real.sqrt 8 + ε) ≤ ε / 16)
    (hCtop_pos : 0 < C_top)
    (ha_lo_16 : 16 ≤ a_lo) (ha_lo_le_aX : a_lo ≤ a_X) (haX_le_cutlo : a_X ≤ m_cut_lo) (hcutlo_le_cut : m_cut_lo ≤ m_cut)
    (ha_lo_big : 16 / δ_tc ≤ (a_lo : ℝ))
    (ha_lo_ll : Real.log 2 / δ_tc ≤ Real.log (Real.log (a_lo : ℝ)))
    (ha_lo_rt : ((Real.pi / Real.sqrt 8 + ε + 2 * C_top + 4) * Real.sqrt 2 / (δ_tc / 4)) ^ 2 ≤ (a_lo : ℝ))
    (h1_eps : ∀ s, ⌊2 * (1 - δ_tc / 2) * (a_lo : ℝ)⌋₊ ≤ s → (1 : ℝ) ≤ (ε / 8) * chungScale s)
    (h1_top : (1 : ℝ) ≤ (2 - Real.sqrt 2) * C_top * chungScale m_cut)
    (hs_lo_prob : ssrwProb (2 * m_cut) (fun w =>
      ∃ s ∈ Finset.Icc ⌊2 * (1 - δ_tc / 2) * (a_lo : ℝ)⌋₊ (2 * m_cut),
        ∀ i ≤ s, |(ssrwPos i w : ℝ)| ≤ (Real.pi / Real.sqrt 8 - ε / 4) * chungScale s) ≤ γ / 6)
    (hs_top_prob : ssrwProb m_cut (fun w =>
      ∀ i ≤ m_cut, |(ssrwPos i w : ℝ)| ≤ (2 * C_top) * chungScale m_cut) ≤ γ / 6)
    (hs_up_prob : ssrwProb ⌊2 * (1 - 2 * δ_tc) * (m_cut_lo : ℝ)⌋₊ (fun w =>
      ∀ s ∈ Finset.Icc (⌈2 * (1 + 2 * δ_tc) * (a_X : ℝ)⌉₊) ⌊2 * (1 - 2 * δ_tc) * (m_cut_lo : ℝ)⌋₊,
        ∃ i ≤ s, (Real.pi / Real.sqrt 8 + ε / 4) * chungScale s < |(ssrwPos i w : ℝ)|) ≤ γ / 6) :
    syrTupleLaw m_cut (fun gs =>
      (4 * m_cut < gs.sum) ∨
      (∃ k ∈ Finset.Icc a_lo m_cut, ∀ j ≤ k,
        |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)| ≤ (Real.pi / Real.sqrt 8 - ε / 2) * Real.sqrt 2 * chungScale k) ∨
      (∀ j ≤ m_cut, |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)| ≤ C_top * Real.sqrt 2 * chungScale m_cut) ∨
      (∀ k ∈ Finset.Icc a_X m_cut_lo, ∃ j ≤ k,
        (Real.pi / Real.sqrt 8 + ε / 2) * Real.sqrt 2 * chungScale k < |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)|)) ≤
      γ / 2 + Real.exp (-(m_cut : ℝ) / 2) := by
  set c_star : ℝ := Real.pi / Real.sqrt 8
  have hcstar_pos : 0 < c_star := by dsimp only [c_star]; positivity
  have hclo2_pos : 0 < c_star - ε / 2 := by linarith only [hcstar_pos, hε_hi]
  have hm_ge1 : 1 ≤ m_cut := by omega
  set s_lo : ℕ := ⌊2 * (1 - δ_tc / 2) * (a_lo : ℝ)⌋₊
  set s_cut : ℕ := 2 * m_cut
  set s_X : ℕ := ⌈2 * (1 + 2 * δ_tc) * (a_X : ℝ)⌉₊
  set s_cut_lo : ℕ := ⌊2 * (1 - 2 * δ_tc) * (m_cut_lo : ℝ)⌋₊
  have hs_cut_le : s_cut ≤ 4 * m_cut := by omega
  have hm_le_4m : m_cut ≤ 4 * m_cut := by omega
  have hs_cut_lo_le : s_cut_lo ≤ 4 * m_cut := by
    have h1 : s_cut_lo ≤ 2 * m_cut_lo := Nat.floor_le_of_le (by push_cast; nlinarith only [hδ0, (Nat.cast_nonneg m_cut_lo : (0 : ℝ) ≤ (m_cut_lo : ℝ))])
    omega
  -- Lift the 3 SSRW bad probabilities to `Fin (4 * m_cut) → Bool`!
  have hproj_pos : ∀ {M : ℕ} (hM : M ≤ 4 * m_cut) (w : Fin (4 * m_cut) → Bool) (i : ℕ), i ≤ M →
      ssrwPos i (fun k : Fin M => w ⟨k.val, lt_of_lt_of_le k.isLt hM⟩) = ssrwPos i w := by
    intro M hM w i hi; unfold ssrwPos
    refine Finset.sum_nbij (fun k : Fin M => ⟨k.val, lt_of_lt_of_le k.isLt hM⟩) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
    · intro k hk; have hki : k.val < i := (Finset.mem_filter.mp hk).2
      exact ⟨⟨k.val, lt_of_lt_of_le hki hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩, Fin.ext rfl⟩
    · intro k _; rfl
  let E1 : (Fin (4 * m_cut) → Bool) → Prop := fun w =>
    ∃ s ∈ Finset.Icc s_lo s_cut, ∀ i ≤ s, |(ssrwPos i w : ℝ)| ≤ (c_star - ε / 4) * chungScale s
  let E2 : (Fin (4 * m_cut) → Bool) → Prop := fun w =>
    ∀ i ≤ m_cut, |(ssrwPos i w : ℝ)| ≤ (2 * C_top) * chungScale m_cut
  let E3 : (Fin (4 * m_cut) → Bool) → Prop := fun w =>
    ∀ s ∈ Finset.Icc s_X s_cut_lo, ∃ i ≤ s, (c_star + ε / 4) * chungScale s < |(ssrwPos i w : ℝ)|
  have hE1 : ssrwProb (4 * m_cut) E1 ≤ γ / 6 := by
    have hEq : ssrwProb (4 * m_cut) E1 = ssrwProb s_cut (fun w =>
        ∃ s ∈ Finset.Icc s_lo s_cut, ∀ i ≤ s, |(ssrwPos i w : ℝ)| ≤ (c_star - ε / 4) * chungScale s) := by
      rw [ssrwProb_proj_prefix_ch hs_cut_le]; apply ssrwProb_congr; intro w; constructor
      · rintro ⟨s, hs, h⟩; exact ⟨s, hs, fun i hi => by rw [hproj_pos hs_cut_le w i (le_trans hi (Finset.mem_Icc.mp hs).2)]; exact h i hi⟩
      · rintro ⟨s, hs, h⟩; exact ⟨s, hs, fun i hi => by rw [← hproj_pos hs_cut_le w i (le_trans hi (Finset.mem_Icc.mp hs).2)]; exact h i hi⟩
    rw [hEq]; exact hs_lo_prob
  have hE2 : ssrwProb (4 * m_cut) E2 ≤ γ / 6 := by
    have hEq : ssrwProb (4 * m_cut) E2 = ssrwProb m_cut (fun w => ∀ i ≤ m_cut, |(ssrwPos i w : ℝ)| ≤ (2 * C_top) * chungScale m_cut) := by
      rw [ssrwProb_proj_prefix_ch hm_le_4m]; apply ssrwProb_congr; intro w; constructor
      · intro h i hi; rw [hproj_pos hm_le_4m w i hi]; exact h i hi
      · intro h i hi; rw [← hproj_pos hm_le_4m w i hi]; exact h i hi
    rw [hEq]; exact hs_top_prob
  have hE3 : ssrwProb (4 * m_cut) E3 ≤ γ / 6 := by
    have hEq : ssrwProb (4 * m_cut) E3 = ssrwProb s_cut_lo (fun w =>
        ∀ s ∈ Finset.Icc s_X s_cut_lo, ∃ i ≤ s, (c_star + ε / 4) * chungScale s < |(ssrwPos i w : ℝ)|) := by
      rw [ssrwProb_proj_prefix_ch hs_cut_lo_le]; apply ssrwProb_congr; intro w; constructor
      · intro h s hs; rcases h s hs with ⟨i, hi, hlt⟩
        exact ⟨i, hi, by rw [hproj_pos hs_cut_lo_le w i (le_trans hi (Finset.mem_Icc.mp hs).2)]; exact hlt⟩
      · intro h s hs; rcases h s hs with ⟨i, hi, hlt⟩
        exact ⟨i, hi, by rw [← hproj_pos hs_cut_lo_le w i (le_trans hi (Finset.mem_Icc.mp hs).2)]; exact hlt⟩
    rw [hEq]; exact hs_up_prob
  -- Deterministic implication on `Fin (4 * m_cut) → Bool`: `m_cut ≤ count true ∧ BadZ gs → E1 w ∨ E2 w ∨ E3 w`!
  have himp : ∀ w : Fin (4 * m_cut) → Bool,
      (m_cut ≤ (List.ofFn w).count true ∧
        let gs := (geomGaps_ch (List.ofFn w)).take m_cut
        (4 * m_cut < gs.sum) ∨
        (∃ k ∈ Finset.Icc a_lo m_cut, ∀ j ≤ k,
          |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)| ≤ (c_star - ε / 2) * Real.sqrt 2 * chungScale k) ∨
        (∀ j ≤ m_cut, |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)| ≤ C_top * Real.sqrt 2 * chungScale m_cut) ∨
        (∀ k ∈ Finset.Icc a_X m_cut_lo, ∃ j ≤ k,
          (c_star + ε / 2) * Real.sqrt 2 * chungScale k < |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)|)) →
      E1 w ∨ E2 w ∨ E3 w := by
    intro w ⟨hcnt, hbad⟩
    set gs := (geomGaps_ch (List.ofFn w)).take m_cut
    have ⟨hat, hbtw, hwait_le⟩ := ssrwPos_at_and_between_gaps_ch w hcnt
    have hsum_le : gs.sum ≤ 4 * m_cut := by
      have h1 := list_sum_take_le_ch (geomGaps_ch (List.ofFn w)) m_cut
      have h2 := geomGapsAux_sum_le_ch 0 (List.ofFn w)
      simp only [zero_add, List.length_ofFn] at h2
      dsimp only [gs, geomGaps_ch] at h1 ⊢; omega
    rcases hbad with hsum_gt | hbr1 | hbr2 | hbr3
    · omega
    · -- Branch 1 → `E1 w`!
      left
      rcases hbr1 with ⟨k, hk, hall⟩
      have hk_lo : a_lo ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_hi : k ≤ m_cut := (Finset.mem_Icc.mp hk).2
      set s_k : ℕ := ⌊2 * (1 - δ_tc / 2) * (k : ℝ)⌋₊
      have hsk_mem : s_k ∈ Finset.Icc s_lo s_cut := by
        rw [Finset.mem_Icc]; constructor
        · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk_lo) (by linarith only [hδ1]))
        · apply Nat.floor_le_of_le
          have hkR : (k : ℝ) ≤ (m_cut : ℝ) := Nat.cast_le.mpr hk_hi
          dsimp only [s_cut]; push_cast; nlinarith only [hkR, hδ0, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
      have hsk_ge : 2 * (1 - δ_tc) * (k : ℝ) ≤ (s_k : ℝ) := by
        have hfl : 2 * (1 - δ_tc / 2) * (k : ℝ) - 1 ≤ (s_k : ℝ) := by
          dsimp only [s_k]; linarith [Nat.lt_floor_add_one (2 * (1 - δ_tc / 2) * (k : ℝ))]
        have hk_big : 16 / δ_tc ≤ (k : ℝ) := le_trans ha_lo_big (Nat.cast_le.mpr hk_lo)
        have h1 : 1 ≤ δ_tc * (k : ℝ) := by have := (div_le_iff₀ hδ0).mp hk_big; linarith only [this]
        linarith only [hfl, h1]
      have hsk_le_2k : s_k ≤ 2 * k :=
        Nat.floor_le_of_le (by push_cast; nlinarith only [hδ0, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))])
      -- Show `s_k < (gs.take k).sum`!
      have hsk_lt_tk : s_k < (gs.take k).sum := by
        have hZk := hall k le_rfl
        have hchk : chungScale k ≤ Real.sqrt (k : ℝ) := chungScale_le_sqrt_of_ge_sixteen_ch (by omega)
        have hrt_big : (c_star - ε / 2) * Real.sqrt 2 / (δ_tc / 2) ≤ Real.sqrt (k : ℝ) := by
          have h1 : ((c_star + ε + 2 * C_top + 4) * Real.sqrt 2 / (δ_tc / 4)) ^ 2 ≤ (k : ℝ) :=
            le_trans ha_lo_rt (Nat.cast_le.mpr hk_lo)
          have h2 := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_sq (by positivity)] at h2
          have h3 : (c_star - ε / 2) * Real.sqrt 2 / (δ_tc / 2) ≤
              (c_star + ε + 2 * C_top + 4) * Real.sqrt 2 / (δ_tc / 4) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hrt2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
            have ha : (c_star - ε / 2) * (δ_tc / 4) ≤ (c_star + ε + 2 * C_top + 4) * (δ_tc / 2) := by
              nlinarith only [hcstar_pos, hε, hCtop_pos, hδ0]
            have hb := mul_le_mul_of_nonneg_right ha hrt2
            linarith only [hb,
              show (c_star - ε / 2) * (δ_tc / 4) * Real.sqrt 2 = (c_star - ε / 2) * Real.sqrt 2 * (δ_tc / 4) by ring,
              show (c_star + ε + 2 * C_top + 4) * (δ_tc / 2) * Real.sqrt 2 =
                (c_star + ε + 2 * C_top + 4) * Real.sqrt 2 * (δ_tc / 2) by ring]
          exact le_trans h3 h2
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ (show 0 < δ_tc / 2 by positivity)).mp hrt_big) (Real.sqrt_nonneg (k : ℝ))
        have hmul2 : (c_star - ε / 2) * Real.sqrt 2 * Real.sqrt (k : ℝ) ≤ (δ_tc / 2) * (k : ℝ) := by
          have hrew : Real.sqrt (k : ℝ) * (δ_tc / 2) * Real.sqrt (k : ℝ) = (δ_tc / 2) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
          rw [hsq] at hrew; linarith only [hmul, hrew]
        have hZk_le : (2 * (k : ℝ) - ((gs.take k).sum : ℝ)) ≤ (δ_tc / 2) * (k : ℝ) := by
          have h1 : 2 * (k : ℝ) - ((gs.take k).sum : ℝ) ≤ |2 * (k : ℝ) - ((gs.take k).sum : ℝ)| := le_abs_self _
          have hZk' : |2 * (k : ℝ) - ((gs.take k).sum : ℝ)| ≤ (c_star - ε / 2) * Real.sqrt 2 * chungScale k := by
            simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hZk
          have hmul3 := mul_le_mul_of_nonneg_left hchk (mul_nonneg (le_of_lt hclo2_pos) (Real.sqrt_nonneg 2))
          linarith only [h1, hZk', hmul3, hmul2]
        have hsk_upper : (s_k : ℝ) ≤ 2 * (1 - δ_tc / 2) * (k : ℝ) := Nat.floor_le (by nlinarith only [hδ1, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))])
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hltR : (s_k : ℝ) < ((gs.take k).sum : ℝ) := by nlinarith only [hsk_upper, hZk_le, hδ0, hk_pos]
        exact_mod_cast hltR
      -- Compare `√2 * chungScale k ≤ (1 + 2 * δ_tc) * chungScale s_k`!
      have hch_cmp : Real.sqrt 2 * chungScale k ≤ (1 + 2 * δ_tc) * chungScale s_k := by
        have hk_le_sk : k ≤ s_k := by
          have h1 : (k : ℝ) ≤ 2 * (1 - δ_tc) * (k : ℝ) := by nlinarith only [hδ1, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
          exact_mod_cast (le_trans h1 hsk_ge)
        have hll_pos_k : 0 < Real.log (Real.log (k : ℝ)) := log_log_pos_of_ge_sixteen_ch (by exact_mod_cast (show 16 ≤ k by omega))
        have hll_pos_s : 0 < Real.log (Real.log (s_k : ℝ)) := log_log_pos_of_ge_sixteen_ch (by exact_mod_cast (show 16 ≤ s_k by omega))
        have hll_ratio : Real.log (Real.log (s_k : ℝ)) ≤ (1 + δ_tc) * Real.log (Real.log (k : ℝ)) := by
          have hlogs : Real.log (s_k : ℝ) ≤ 2 * Real.log (k : ℝ) := by
            have h1 : Real.log (s_k : ℝ) ≤ Real.log (2 * (k : ℝ)) :=
              Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hsk_le_2k)
            rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr (by omega))] at h1
            have h2 : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log two_pos (by exact_mod_cast (show 2 ≤ k by omega))
            linarith only [h1, h2]
          have hll1 : Real.log (Real.log (s_k : ℝ)) ≤ Real.log (Real.log (k : ℝ)) + Real.log 2 := by
            have h1 : Real.log (Real.log (s_k : ℝ)) ≤ Real.log (2 * Real.log (k : ℝ)) :=
              Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < s_k by omega))) hlogs
            rw [Real.log_mul two_ne_zero (ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < k by omega))))] at h1
            linarith only [h1]
          have hll_ge : Real.log (Real.log (a_lo : ℝ)) ≤ Real.log (Real.log (k : ℝ)) :=
            Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < a_lo by omega)))
              (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hk_lo))
          have hlog2_le : Real.log 2 ≤ δ_tc * Real.log (Real.log (k : ℝ)) := by
            have := (div_le_iff₀ hδ0).mp (le_trans ha_lo_ll hll_ge); linarith only [this]
          linarith only [hll1, hlog2_le]
        unfold chungScale
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_sq (by linarith only [hδ0] : 0 ≤ 1 + 2 * δ_tc),
          ← Real.sqrt_mul (sq_nonneg _)]
        apply Real.sqrt_le_sqrt
        have hpoly : 1 + δ_tc ≤ (1 + 2 * δ_tc) ^ 2 * (1 - δ_tc) := by
          have h2 : 0 ≤ 2 * δ_tc * (1 - 2 * δ_tc ^ 2) := by nlinarith only [hδ0, hδ1]
          nlinarith only [h2, sq_nonneg δ_tc]
        have hstep1 : 2 * ((k : ℝ) / Real.log (Real.log (k : ℝ))) ≤
            ((1 + δ_tc) / (1 - δ_tc)) * ((s_k : ℝ) / Real.log (Real.log (s_k : ℝ))) := by
          rw [← mul_div_assoc, div_mul_div_comm, div_le_div_iff₀ hll_pos_k (mul_pos (by linarith only [hδ1]) hll_pos_s)]
          have hmul := mul_le_mul hsk_ge hll_ratio (le_of_lt hll_pos_s) (by positivity)
          linarith only [hmul, show (2 * (k : ℝ)) * ((1 - δ_tc) * Real.log (Real.log (s_k : ℝ))) =
            (2 * (1 - δ_tc) * (k : ℝ)) * Real.log (Real.log (s_k : ℝ)) by ring,
            show (1 + δ_tc) * (s_k : ℝ) * Real.log (Real.log (k : ℝ)) =
            (s_k : ℝ) * ((1 + δ_tc) * Real.log (Real.log (k : ℝ))) by ring]
        have hfrac : (1 + δ_tc) / (1 - δ_tc) ≤ (1 + 2 * δ_tc) ^ 2 := (div_le_iff₀ (by linarith only [hδ1])).mpr hpoly
        have hmul := mul_le_mul_of_nonneg_right hfrac (show 0 ≤ (s_k : ℝ) / Real.log (Real.log (s_k : ℝ)) by positivity)
        linarith only [hstep1, hmul]
      refine ⟨s_k, hsk_mem, fun i hi => ?_⟩
      rcases hbtw k hk_hi i (lt_of_le_of_lt hi hsk_lt_tk) with ⟨j, hjk, hwi⟩
      have hj1 := hall j (le_of_lt hjk)
      have hj2 := hall (j + 1) hjk
      have hmax : max |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)|
          |((2 * ((j + 1 : ℕ) : ℤ) - ((gs.take (j + 1)).sum : ℤ)) : ℝ)| ≤ (c_star - ε / 2) * Real.sqrt 2 * chungScale k :=
        max_le hj1 hj2
      have h1e := h1_eps s_k (Finset.mem_Icc.mp hsk_mem).1
      have hmul := mul_le_mul_of_nonneg_left hch_cmp (le_of_lt hclo2_pos)
      have hchs_pos : 0 < chungScale s_k := chungScale_pos_of_ge_sixteen_ch (by
        have h1 : (16 : ℝ) ≤ 2 * (1 - δ_tc) * (k : ℝ) := by
          have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 16 ≤ k by omega)
          nlinarith only [hk16, hδ1]
        exact_mod_cast (le_trans h1 hsk_ge))
      have hcoeff : (c_star - ε / 2) * (1 + 2 * δ_tc) ≤ c_star - 3 * ε / 8 := by
        nlinarith only [hδ_eps, hδ0, hε, hclo2_pos]
      have hmul2 := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hchs_pos)
      linarith only [hwi, hmax, h1e, hmul, hmul2,
        show (c_star - ε / 2) * (Real.sqrt 2 * chungScale k) = (c_star - ε / 2) * Real.sqrt 2 * chungScale k by ring,
        show (c_star - ε / 2) * ((1 + 2 * δ_tc) * chungScale s_k) = (c_star - ε / 2) * (1 + 2 * δ_tc) * chungScale s_k by ring]
    · -- Branch 2 → `E2 w`!
      right; left
      have htm_gt : m_cut < (gs.take m_cut).sum := by
        have hZm := hbr2 m_cut le_rfl
        have hchm : chungScale m_cut ≤ Real.sqrt (m_cut : ℝ) := chungScale_le_sqrt_of_ge_sixteen_ch (by omega)
        have hrt_big : C_top * Real.sqrt 2 / (1 / 2 : ℝ) ≤ Real.sqrt (m_cut : ℝ) := by
          have h1 : ((c_star + ε + 2 * C_top + 4) * Real.sqrt 2 / (δ_tc / 4)) ^ 2 ≤ (m_cut : ℝ) :=
            le_trans ha_lo_rt (Nat.cast_le.mpr (by omega))
          have h2 := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_sq (by positivity)] at h2
          have h3 : C_top * Real.sqrt 2 / (1 / 2 : ℝ) ≤ (c_star + ε + 2 * C_top + 4) * Real.sqrt 2 / (δ_tc / 4) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have hrt2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
            have ha : C_top * (δ_tc / 4) ≤ (c_star + ε + 2 * C_top + 4) * (1 / 2 : ℝ) := by
              nlinarith only [hcstar_pos, hε, hCtop_pos, hδ0, hδ1]
            have hb := mul_le_mul_of_nonneg_right ha hrt2
            linarith only [hb,
              show C_top * (δ_tc / 4) * Real.sqrt 2 = C_top * Real.sqrt 2 * (δ_tc / 4) by ring,
              show (c_star + ε + 2 * C_top + 4) * (1 / 2 : ℝ) * Real.sqrt 2 =
                (c_star + ε + 2 * C_top + 4) * Real.sqrt 2 * (1 / 2 : ℝ) by ring]
          exact le_trans h3 h2
        have hsq : Real.sqrt (m_cut : ℝ) * Real.sqrt (m_cut : ℝ) = (m_cut : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)).mp hrt_big) (Real.sqrt_nonneg (m_cut : ℝ))
        have hmul2 : C_top * Real.sqrt 2 * Real.sqrt (m_cut : ℝ) ≤ (1 / 2 : ℝ) * (m_cut : ℝ) := by
          have hrew : Real.sqrt (m_cut : ℝ) * (1 / 2 : ℝ) * Real.sqrt (m_cut : ℝ) = (1 / 2 : ℝ) * (Real.sqrt (m_cut : ℝ) * Real.sqrt (m_cut : ℝ)) := by ring
          rw [hsq] at hrew; linarith only [hmul, hrew]
        have hZm' : 2 * (m_cut : ℝ) - ((gs.take m_cut).sum : ℝ) ≤ (1 / 2 : ℝ) * (m_cut : ℝ) := by
          have h1 : 2 * (m_cut : ℝ) - ((gs.take m_cut).sum : ℝ) ≤ |2 * (m_cut : ℝ) - ((gs.take m_cut).sum : ℝ)| := le_abs_self _
          have h2 : |2 * (m_cut : ℝ) - ((gs.take m_cut).sum : ℝ)| ≤ C_top * Real.sqrt 2 * chungScale m_cut := by
            simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hZm
          have hmul3 := mul_le_mul_of_nonneg_left hchm (mul_nonneg (le_of_lt hCtop_pos) (Real.sqrt_nonneg 2))
          linarith only [h1, h2, hmul3, hmul2]
        have hm_pos : (0 : ℝ) < (m_cut : ℝ) := Nat.cast_pos.mpr hm_ge1
        have hltR : (m_cut : ℝ) < ((gs.take m_cut).sum : ℝ) := by linarith only [hZm', hm_pos]
        exact_mod_cast hltR
      intro i hi
      rcases hbtw m_cut le_rfl i (lt_of_le_of_lt hi htm_gt) with ⟨j, hjm, hwi⟩
      have hmax := max_le (hbr2 j (le_of_lt hjm)) (hbr2 (j + 1) hjm)
      linarith only [hwi, hmax, h1_top,
        show (2 - Real.sqrt 2) * C_top * chungScale m_cut = 2 * C_top * chungScale m_cut - C_top * Real.sqrt 2 * chungScale m_cut by ring]
    · -- Branch 3 → `E3 w`!
      right; right
      by_contra hnotE3
      dsimp only [E3] at hnotE3
      push Not at hnotE3
      rcases hnotE3 with ⟨s₀, hs₀, hall⟩
      have hs₀_lo : s_X ≤ s₀ := (Finset.mem_Icc.mp hs₀).1
      have hs₀_hi : s₀ ≤ s_cut_lo := (Finset.mem_Icc.mp hs₀).2
      have hs₀_le_4m : s₀ ≤ 4 * m_cut := le_trans hs₀_hi hs_cut_lo_le
      set k : ℕ := ((List.ofFn w).take s₀).count true
      have hWs₀ := ssrwPos_eq_two_mul_count_true_sub_ch w hs₀_le_4m
      have hWs₀_abs : |2 * (k : ℝ) - (s₀ : ℝ)| ≤ (c_star + ε / 4) * chungScale s₀ := by
        have h1 := hall s₀ le_rfl
        rw [hWs₀] at h1
        simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h1
      have hs₀_ge_alo : a_lo ≤ s₀ := by
        have h1 : (a_lo : ℝ) ≤ 2 * (1 + 2 * δ_tc) * (a_X : ℝ) := by
          have ha : (a_lo : ℝ) ≤ (a_X : ℝ) := Nat.cast_le.mpr ha_lo_le_aX
          nlinarith only [ha, hδ0, (Nat.cast_nonneg a_lo : (0 : ℝ) ≤ (a_lo : ℝ))]
        exact_mod_cast (le_trans h1 (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hs₀_lo)))
      have hWs₀_small : |2 * (k : ℝ) - (s₀ : ℝ)| ≤ δ_tc * (s₀ : ℝ) := by
        have hchs : chungScale s₀ ≤ Real.sqrt (s₀ : ℝ) := chungScale_le_sqrt_of_ge_sixteen_ch (by omega)
        have hrt_big : (c_star + ε / 4) / δ_tc ≤ Real.sqrt (s₀ : ℝ) := by
          have h1 : ((c_star + ε + 2 * C_top + 4) * Real.sqrt 2 / (δ_tc / 4)) ^ 2 ≤ (s₀ : ℝ) :=
            le_trans ha_lo_rt (Nat.cast_le.mpr hs₀_ge_alo)
          have h2 := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_sq (by positivity)] at h2
          have hrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
            have := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2); rwa [Real.sqrt_one] at this
          have h3 : (c_star + ε / 4) / δ_tc ≤ (c_star + ε + 2 * C_top + 4) * Real.sqrt 2 / (δ_tc / 4) := by
            rw [div_le_div_iff₀ hδ0 (by positivity)]
            have ha : c_star + ε / 4 ≤ (c_star + ε + 2 * C_top + 4) * Real.sqrt 2 := by
              nlinarith only [hcstar_pos, hε, hCtop_pos, hrt2_ge1]
            have hb : (c_star + ε / 4) * (δ_tc / 4) ≤ (c_star + ε + 2 * C_top + 4) * Real.sqrt 2 * δ_tc := by
              nlinarith only [ha, hδ0, hcstar_pos, hε]
            exact hb
          exact le_trans h3 h2
        have hsq : Real.sqrt (s₀ : ℝ) * Real.sqrt (s₀ : ℝ) = (s₀ : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ0).mp hrt_big) (Real.sqrt_nonneg (s₀ : ℝ))
        have hmul2 : (c_star + ε / 4) * Real.sqrt (s₀ : ℝ) ≤ δ_tc * (s₀ : ℝ) := by
          have hrew : Real.sqrt (s₀ : ℝ) * δ_tc * Real.sqrt (s₀ : ℝ) = δ_tc * (Real.sqrt (s₀ : ℝ) * Real.sqrt (s₀ : ℝ)) := by ring
          rw [hsq] at hrew; linarith only [hmul, hrew]
        nlinarith only [hWs₀_abs, hchs, hmul2, hcstar_pos, hε]
      have h2k_lo : (1 - δ_tc) * (s₀ : ℝ) ≤ 2 * (k : ℝ) := by linarith only [(abs_le.mp hWs₀_small).1]
      have h2k_hi : 2 * (k : ℝ) ≤ (1 + δ_tc) * (s₀ : ℝ) := by linarith only [(abs_le.mp hWs₀_small).2]
      have hk_mem : k ∈ Finset.Icc a_X m_cut_lo := by
        rw [Finset.mem_Icc]; constructor
        · have hsX_le : 2 * (1 + 2 * δ_tc) * (a_X : ℝ) ≤ (s₀ : ℝ) :=
            le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hs₀_lo)
          have h1 : 2 * (a_X : ℝ) ≤ 2 * (k : ℝ) := by
            have hpoly : 1 ≤ (1 - δ_tc) * (1 + 2 * δ_tc) := by nlinarith only [hδ0, hδ1]
            have hmul := mul_le_mul_of_nonneg_left hsX_le (show 0 ≤ 1 - δ_tc by linarith only [hδ1])
            nlinarith only [h2k_lo, hmul, hpoly, (Nat.cast_nonneg a_X : (0 : ℝ) ≤ (a_X : ℝ))]
          exact_mod_cast (show (a_X : ℝ) ≤ (k : ℝ) by linarith only [h1])
        · have hs_le : (s₀ : ℝ) ≤ 2 * (1 - 2 * δ_tc) * (m_cut_lo : ℝ) :=
            le_trans (Nat.cast_le.mpr hs₀_hi) (Nat.floor_le (by nlinarith only [hδ1, (Nat.cast_nonneg m_cut_lo : (0 : ℝ) ≤ (m_cut_lo : ℝ))]))
          have h1 : 2 * (k : ℝ) ≤ 2 * (m_cut_lo : ℝ) := by
            have hpoly : (1 + δ_tc) * (1 - 2 * δ_tc) ≤ 1 := by nlinarith only [hδ0, hδ1]
            have hmul := mul_le_mul_of_nonneg_left hs_le (show 0 ≤ 1 + δ_tc by linarith only [hδ0])
            nlinarith only [h2k_hi, hmul, hpoly, (Nat.cast_nonneg m_cut_lo : (0 : ℝ) ≤ (m_cut_lo : ℝ))]
          exact_mod_cast (show (k : ℝ) ≤ (m_cut_lo : ℝ) by linarith only [h1])
      rcases hbr3 k hk_mem with ⟨j, hjk, hbig⟩
      have hj_le_m : j ≤ m_cut := le_trans hjk (le_trans (Finset.mem_Icc.mp hk_mem).2 hcutlo_le_cut)
      have ht_le_s0 : (gs.take j).sum ≤ s₀ := hwait_le s₀ hs₀_le_4m j hj_le_m hjk
      have hZj_eq := (hat j hj_le_m).2
      have hZj_le : |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)| ≤ (c_star + ε / 4) * chungScale s₀ := by
        have h1 := hall ((gs.take j).sum) ht_le_s0
        dsimp only [gs] at h1 ⊢
        rw [hZj_eq] at h1
        simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h1
      -- Compare `chungScale s₀ ≤ (1 + δ_tc) * √2 * chungScale k`!
      have hk_le_s0 : k ≤ s₀ := by
        have h1 : (k : ℝ) ≤ (s₀ : ℝ) := by nlinarith only [h2k_hi, hδ1, (Nat.cast_nonneg s₀ : (0 : ℝ) ≤ (s₀ : ℝ))]
        exact_mod_cast h1
      have hch_up : chungScale s₀ ≤ (1 + δ_tc) * Real.sqrt 2 * chungScale k := by
        unfold chungScale
        rw [← Real.sqrt_sq (by linarith only [hδ0] : 0 ≤ 1 + δ_tc), ← Real.sqrt_mul (sq_nonneg _),
          ← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        have hll_pos_k : 0 < Real.log (Real.log (k : ℝ)) :=
          log_log_pos_of_ge_sixteen_ch (by exact_mod_cast (show 16 ≤ k by have := (Finset.mem_Icc.mp hk_mem).1; omega))
        have hll_le : Real.log (Real.log (k : ℝ)) ≤ Real.log (Real.log (s₀ : ℝ)) :=
          Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < k by have := (Finset.mem_Icc.mp hk_mem).1; omega)))
            (Real.log_le_log (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk_mem).1; omega)) (Nat.cast_le.mpr hk_le_s0))
        have hs0_le : (s₀ : ℝ) ≤ (1 + δ_tc) ^ 2 * 2 * (k : ℝ) := by
          have hpoly : 1 ≤ (1 + δ_tc) ^ 2 * (1 - δ_tc) := by nlinarith only [hδ0, hδ1, sq_nonneg δ_tc]
          have hmul := mul_le_mul_of_nonneg_left h2k_lo (sq_nonneg (1 + δ_tc))
          nlinarith only [hmul, hpoly, (Nat.cast_nonneg s₀ : (0 : ℝ) ≤ (s₀ : ℝ))]
        rw [show (1 + δ_tc) ^ 2 * 2 * ((k : ℝ) / Real.log (Real.log (k : ℝ))) =
            ((1 + δ_tc) ^ 2 * 2 * (k : ℝ)) / Real.log (Real.log (k : ℝ)) by ring]
        exact div_le_div₀ (by positivity) hs0_le hll_pos_k hll_le
      have hmul := mul_le_mul_of_nonneg_left hch_up (show 0 ≤ c_star + ε / 4 by positivity)
      have hcoeff : (c_star + ε / 4) * (1 + δ_tc) ≤ c_star + ε / 2 := by nlinarith only [hδ_eps, hδ0, hε, hcstar_pos]
      have hchk_pos : 0 < Real.sqrt 2 * chungScale k :=
        mul_pos (Real.sqrt_pos.mpr two_pos) (chungScale_pos_of_ge_sixteen_ch (by have := (Finset.mem_Icc.mp hk_mem).1; omega))
      have hmul2 := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hchk_pos)
      linarith only [hbig, hZj_le, hmul, hmul2,
        show (c_star + ε / 4) * ((1 + δ_tc) * Real.sqrt 2 * chungScale k) =
          (c_star + ε / 4) * (1 + δ_tc) * (Real.sqrt 2 * chungScale k) by ring,
        show (c_star + ε / 2) * Real.sqrt 2 * chungScale k = (c_star + ε / 2) * (Real.sqrt 2 * chungScale k) by ring]
  -- Finish via `syrTupleLaw_le_ssrwProb_add_exp_ch` + union bound!
  have hlaw := syrTupleLaw_le_ssrwProb_add_exp_ch hm_ge1 (fun gs =>
    (4 * m_cut < gs.sum) ∨
    (∃ k ∈ Finset.Icc a_lo m_cut, ∀ j ≤ k,
      |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)| ≤ (c_star - ε / 2) * Real.sqrt 2 * chungScale k) ∨
    (∀ j ≤ m_cut, |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)| ≤ C_top * Real.sqrt 2 * chungScale m_cut) ∨
    (∀ k ∈ Finset.Icc a_X m_cut_lo, ∃ j ≤ k,
      (c_star + ε / 2) * Real.sqrt 2 * chungScale k < |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)|))
  have hmono : ssrwProb (4 * m_cut) (fun w => m_cut ≤ (List.ofFn w).count true ∧ _) ≤
      ssrwProb (4 * m_cut) (fun w => E1 w ∨ E2 w ∨ E3 w) := ssrwProb_mono (4 * m_cut) himp
  have hu1 := ssrwProb_union_le (4 * m_cut) E1 (fun w => E2 w ∨ E3 w)
  have hu2 := ssrwProb_union_le (4 * m_cut) E2 E3
  linarith only [hlaw, hmono, hu1, hu2, hE1, hE2, hE3]

private theorem stripTwos_two_pow_mul_odd_ch {N : ℕ} (hodd : Odd N) (v : ℕ) :
    stripTwos (2 ^ v * N) = N := by
  induction v with
  | zero =>
      rw [pow_zero, one_mul]
      exact stripTwos_odd_self (Nat.odd_iff.mp hodd)
  | succ v ih =>
      have hpos : 0 < 2 ^ (v + 1) * N := by
        rcases hodd with ⟨k, rfl⟩; positivity
      have hev : (2 ^ (v + 1) * N) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
      rw [stripTwos_even (Nat.ne_of_gt hpos) hev]
      have hdiv : 2 ^ (v + 1) * N / 2 = 2 ^ v * N := by rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ two_pos]
      rwa [hdiv]

private theorem syrDrift_two_pow_mul_odd_ch {N : ℕ} (hodd : Odd N) (v j : ℕ) :
    syrDrift j (2 ^ v * N) = syrDrift j N - (v : ℝ) * Real.log 2 := by
  unfold syrDrift
  rw [stripTwos_two_pow_mul_odd_ch hodd v, stripTwos_odd_self (Nat.odd_iff.mp hodd)]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by rcases hodd with ⟨k, rfl⟩; omega)
  push_cast
  rw [Real.log_mul (by positivity) (ne_of_gt hNpos), Real.log_pow]
  ring

private theorem syr_chung_det_transfer_ch {a_lo a_X m_cut_lo m_cut b_X a b : ℕ}
    {ε R E C_top : ℝ} (f : ℕ → ℝ) (gs : List ℕ)
    (hε : 0 < ε) (hR_pos : 0 < R) (hCtop_ge : (Real.pi / Real.sqrt 8 + 1) * Real.sqrt R + 2 ≤ C_top)
    (ha_lo_16 : 16 ≤ a_lo) (ha_ge : a_lo ≤ a) (ha_le : a ≤ a_X)
    (haX_le_cutlo : a_X ≤ m_cut_lo) (hcutlo_le_cut : m_cut_lo ≤ m_cut)
    (hb_ge : m_cut_lo ≤ b) (hb_le : b ≤ b_X) (hbX_le : (b_X : ℝ) ≤ R * (m_cut : ℝ))
    (hE_eps : ∀ j, a_lo ≤ j → E ≤ (ε / 2) * syrChungScale j)
    (hE_sig : E ≤ syrChungScale m_cut)
    (herr : ∀ i ≤ m_cut, |f i - Real.log 2 * ((2 * (i : ℤ) - ((gs.take i).sum : ℤ)) : ℝ)| ≤ E)
    (hnot1 : ∀ k ∈ Finset.Icc a_lo m_cut, ∃ j ≤ k,
      (Real.pi / Real.sqrt 8 - ε / 2) * Real.sqrt 2 * chungScale k < |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)|)
    (hnot2 : ∃ j ≤ m_cut, C_top * Real.sqrt 2 * chungScale m_cut < |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)|)
    (hnot3 : ∃ k ∈ Finset.Icc a_X m_cut_lo, ∀ j ≤ k,
      |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)| ≤ (Real.pi / Real.sqrt 8 + ε / 2) * Real.sqrt 2 * chungScale k) :
    (∀ k ∈ Finset.Icc a b, ∃ j ≤ k, (Real.pi / Real.sqrt 8 - ε) * syrChungScale k ≤ |f j|) ∧
    (∃ k ∈ Finset.Icc a b, ∀ j ≤ k, |f j| ≤ (Real.pi / Real.sqrt 8 + ε) * syrChungScale k) := by
  set c_star : ℝ := Real.pi / Real.sqrt 8
  have hcstar_pos : 0 < c_star := by dsimp only [c_star]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha_lo_le_aX : a_lo ≤ a_X := le_trans ha_ge ha_le
  have hlower : ∀ k ∈ Finset.Icc a b, ∃ j ≤ k, (c_star - ε) * syrChungScale k ≤ |f j| := by
    intro k hk
    have hk_lo : a ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_hi : k ≤ b := (Finset.mem_Icc.mp hk).2
    have hE1 := hE_eps k (le_trans ha_ge hk_lo)
    by_cases hk_cut : k ≤ m_cut
    · rcases hnot1 k (Finset.mem_Icc.mpr ⟨le_trans ha_ge hk_lo, hk_cut⟩) with ⟨j, hj, hbig⟩
      refine ⟨j, hj, ?_⟩
      have hei := herr j (le_trans hj hk_cut)
      have htri : Real.log 2 * |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)| - E ≤ |f j| := by
        have h1 := abs_sub_abs_le_abs_sub (Real.log 2 * ((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)) (f j)
        rw [abs_mul, abs_of_pos hlog2_pos,
          abs_sub_comm (Real.log 2 * ((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)) (f j)] at h1
        linarith only [h1, hei]
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hbig) (le_of_lt hlog2_pos)
      have heq : Real.log 2 * ((c_star - ε / 2) * Real.sqrt 2 * chungScale k) = (c_star - ε / 2) * syrChungScale k := by
        unfold syrChungScale; ring
      linarith only [htri, hmul, heq, hE1]
    · rcases hnot2 with ⟨j, hj, hbig⟩
      refine ⟨j, by omega, ?_⟩
      have hei := herr j hj
      have htri : Real.log 2 * |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)| - E ≤ |f j| := by
        have h1 := abs_sub_abs_le_abs_sub (Real.log 2 * ((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)) (f j)
        rw [abs_mul, abs_of_pos hlog2_pos,
          abs_sub_comm (Real.log 2 * ((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)) (f j)] at h1
        linarith only [h1, hei]
      have hch_ratio : chungScale k ≤ Real.sqrt R * chungScale m_cut := by
        unfold chungScale
        rw [← Real.sqrt_mul (le_of_lt hR_pos)]
        apply Real.sqrt_le_sqrt
        have hll_pos : 0 < Real.log (Real.log (m_cut : ℝ)) :=
          log_log_pos_of_ge_sixteen_ch (by exact_mod_cast (show 16 ≤ m_cut by omega))
        have hll_le : Real.log (Real.log (m_cut : ℝ)) ≤ Real.log (Real.log (k : ℝ)) :=
          Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < m_cut by omega)))
            (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega)))
        have hk_le : (k : ℝ) ≤ R * (m_cut : ℝ) := le_trans (Nat.cast_le.mpr (le_trans hk_hi hb_le)) hbX_le
        rw [show R * ((m_cut : ℝ) / Real.log (Real.log (m_cut : ℝ))) = (R * (m_cut : ℝ)) / Real.log (Real.log (m_cut : ℝ)) by ring]
        exact div_le_div₀ (by positivity) hk_le hll_pos hll_le
      have hsc_k_pos : 0 < syrChungScale k :=
        mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) hlog2_pos) (chungScale_pos_of_ge_sixteen_ch (by omega))
      have hsc_m_pos : 0 < syrChungScale m_cut :=
        mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) hlog2_pos) (chungScale_pos_of_ge_sixteen_ch (by omega))
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hbig) (le_of_lt hlog2_pos)
      have heq_m : Real.log 2 * (C_top * Real.sqrt 2 * chungScale m_cut) = C_top * syrChungScale m_cut := by
        unfold syrChungScale; ring
      have hsc_ratio : syrChungScale k ≤ Real.sqrt R * syrChungScale m_cut := by
        have h1 := mul_le_mul_of_nonneg_left hch_ratio (show 0 ≤ Real.sqrt 2 * Real.log 2 by positivity)
        unfold syrChungScale; linarith only [h1,
          show Real.sqrt 2 * Real.log 2 * (Real.sqrt R * chungScale m_cut) = Real.sqrt R * (Real.sqrt 2 * Real.log 2 * chungScale m_cut) by ring]
      have hCtop_mul := mul_le_mul_of_nonneg_right hCtop_ge (le_of_lt hsc_m_pos)
      have hmul2 := mul_le_mul_of_nonneg_left hsc_ratio (show 0 ≤ c_star + 1 by positivity)
      nlinarith only [htri, hmul, heq_m, hCtop_mul, hmul2, hE_sig, hsc_k_pos, hsc_m_pos, hcstar_pos, hε]
  have hupper : ∃ k ∈ Finset.Icc a b, ∀ j ≤ k, |f j| ≤ (c_star + ε) * syrChungScale k := by
    rcases hnot3 with ⟨k, hk, hall⟩
    have hk_lo : a_X ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_hi : k ≤ m_cut_lo := (Finset.mem_Icc.mp hk).2
    refine ⟨k, Finset.mem_Icc.mpr ⟨le_trans ha_le hk_lo, le_trans hk_hi hb_ge⟩, fun j hj => ?_⟩
    have hei := herr j (le_trans hj (le_trans hk_hi hcutlo_le_cut))
    have htri : |f j| ≤ Real.log 2 * |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)| + E := by
      have h1 := abs_add_le (f j - Real.log 2 * ((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ))
        (Real.log 2 * ((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ))
      rw [sub_add_cancel, abs_mul, abs_of_pos hlog2_pos] at h1; linarith only [h1, hei]
    have hE1 := hE_eps k (le_trans ha_lo_le_aX hk_lo)
    have hmul := mul_le_mul_of_nonneg_left (hall j hj) (le_of_lt hlog2_pos)
    have heq : Real.log 2 * ((c_star + ε / 2) * Real.sqrt 2 * chungScale k) = (c_star + ε / 2) * syrChungScale k := by
      unfold syrChungScale; ring
    linarith only [htri, hmul, heq, hE1]
  exact ⟨hlower, hupper⟩

private theorem syracuse_chung_lil_odd_shifted_ch {c ε γ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hγ : 0 < γ)
    (v : ℕ) :
    ∃ Y₀ : ℕ, ∀ {Y : ℕ}, Y₀ ≤ Y →
      1 - γ ≤
        probOddIcc Y (fun N : ℕ =>
          let n := 2 ^ v * N
          let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
          let b := ⌊c * Real.log (n : ℝ)⌋₊
          (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * syrChungScale j ≤ |syrDrift i n|) ∧
          (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |syrDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * syrChungScale j) ∧
          |syrChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε) := by
  -- Reduce `ε` to `ε' := min ε (c_star / 2)` so `c_star - ε' / 2 > 0` automatically!
  set c_star : ℝ := Real.pi / Real.sqrt 8
  have hcstar_pos : 0 < c_star := by dsimp only [c_star]; positivity
  set ε' : ℝ := min ε (c_star / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by positivity)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_half : ε' ≤ c_star / 2 := min_le_right _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set σ_S : ℝ := Real.sqrt 2 * Real.log 2
  have hσS_pos : 0 < σ_S := mul_pos (Real.sqrt_pos.mpr two_pos) hlog2_pos
  set E_err : ℝ := 1 + (v : ℝ) * Real.log 2
  have hEerr_pos : 0 < E_err := by dsimp only [E_err]; positivity
  set c₁ : ℝ := min c (1 / (12 * Real.log 2))
  have hc₁_pos : 0 < c₁ := lt_min hc (by positivity)
  have hc₁_le_c : c₁ ≤ c := min_le_left _ _
  have hc₁_le_base : c₁ ≤ 1 / (12 * Real.log 2) := min_le_right _ _
  set R : ℝ := 4 * c / c₁
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  set C_top : ℝ := (c_star + 1) * Real.sqrt R + 2
  have hCtop_pos : 0 < C_top := by dsimp only [C_top]; positivity
  set δ_tc : ℝ := min (1 / 16) (ε' / (16 * (c_star + ε')))
  have hδ0 : 0 < δ_tc := lt_min (by norm_num) (by positivity)
  have hδ1 : δ_tc ≤ 1 / 16 := min_le_left _ _
  have hδ_eps : δ_tc * (c_star + ε') ≤ ε' / 16 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 16 : ℝ) (ε' / (16 * (c_star + ε')))) (by positivity : 0 ≤ c_star + ε')
    have hsimp : ε' / (16 * (c_star + ε')) * (c_star + ε') = ε' / 16 := by
      have hne : 16 * (c_star + ε') ≠ 0 := by positivity
      field_simp [hne]
    linarith only [h1, hsimp]
  -- Invoke the three §1 SSRW Chung LIL theorems with tolerance `γ / 12` each (so `γ / 2` total with TV + exp + prefix)!
  rcases ssrw_chung_lil_lower (show 0 < ε' / 4 by positivity) (show 0 < γ / 12 by positivity) with ⟨m_lo, hm_lo16, hm_lo⟩
  rcases ssrw_small_ball_single_tendsto_zero (show 0 < 2 * C_top by positivity) (show 0 < γ / 12 by positivity) with ⟨m_top, hm_top16, hm_top⟩
  rcases ssrw_chung_lil_upper (show 0 < ε' / 4 by positivity) (show 0 < γ / 12 by positivity)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) with ⟨m_up, hm_up16, hm_up⟩
  have h2m_rt2_pos : 0 < 2 - Real.sqrt 2 := by
    have h1 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' two_pos]; norm_num
    linarith only [h1]
  rcases (Filter.tendsto_atTop_atTop.mp chungScale_tendsto_atTop_ch)
    (max (max (2 * E_err / (ε' * σ_S)) (E_err / σ_S))
      (max (8 / ε') (1 / ((2 - Real.sqrt 2) * C_top)))) with ⟨J_err, hJ_err⟩
  set M_lo : ℕ := max 16 (max m_lo (max J_err (max (⌈16 / δ_tc⌉₊ + 1)
    (max (⌈Real.exp (Real.exp (Real.log 2 / δ_tc))⌉₊ + 1)
      (⌈((c_star + ε' + 2 * C_top + 4) * Real.sqrt 2 / (δ_tc / 4)) ^ 2⌉₊ + 1)))))
  set M_cut : ℕ := max 16 (max m_up (max m_top (⌈2 * Real.log (12 / γ)⌉₊ + 2)))
  set S_v : ℝ := (v : ℝ) * Real.log 2
  have hSv_nn : 0 ≤ S_v := by dsimp only [S_v]; positivity
  set L₀ : ℝ := max (max 1000 (max (20000 / γ) (max (200 * c₁ + 20) (2 * S_v + 16))))
    (max (2 * ((M_lo : ℝ) + 2) ^ 4)
      (max ((2 / c₁) * ((M_cut : ℝ) + 4)) (max (16 / c₁) ((16 / c₁) ^ 2))))
  have hL0_ge1000 : 1000 ≤ L₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨⌈Real.exp L₀⌉₊ + 4, fun {Y} hY => ?_⟩
  have hY_ge_exp : Real.exp L₀ ≤ (Y : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
  have hY1 : 1 ≤ Y := by omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  set L : ℝ := Real.log (Y : ℝ)
  have hL_ge : L₀ ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hY_ge_exp; rwa [Real.log_exp] at h1
  have hL_ge1000 : 1000 ≤ L := le_trans hL0_ge1000 hL_ge
  have hL_pos : 0 < L := by linarith only [hL_ge1000]
  have hlogL_le : Real.log L ≤ L / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
    have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
      calc Real.log L = Real.log (Real.sqrt L ^ 2) := by rw [Real.sq_sqrt (le_of_lt hL_pos)]
        _ = 2 * Real.log (Real.sqrt L) := by rw [Real.log_pow]; norm_num
    have h4 : (4 : ℝ) ≤ Real.sqrt L := by
      have := Real.sqrt_le_sqrt (show (16 : ℝ) ≤ L by linarith only [hL_ge1000])
      rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (le_of_lt hL_pos)
    nlinarith only [h1, h2, h4, hsq]
  have hSv_le_L : S_v ≤ L / 2 := by
    have h1 : 2 * S_v + 16 ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hL_ge
    linarith only [h1]
  -- Window parameters: note `log(2^v * N) ∈ [L / 2, 2 * L]` for all `N ∈ [Y / L, Y]`!
  set a_lo : ℕ := ⌊(L / 2) ^ (1 / 4 : ℝ)⌋₊
  set a_X : ℕ := ⌊(2 * L) ^ (1 / 4 : ℝ)⌋₊
  set m_cut_lo : ℕ := ⌊(c₁ / 2) * L⌋₊
  set m_cut : ℕ := ⌊c₁ * L⌋₊
  set b_X : ℕ := ⌊c * (2 * L)⌋₊
  have ha_lo_ge : M_lo ≤ a_lo := by
    apply Nat.le_floor
    have h1 : 2 * ((M_lo : ℝ) + 2) ^ 4 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
    have h2 : ((M_lo : ℝ) + 2) ^ 4 ≤ L / 2 := by linarith only [h1]
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast ((M_lo : ℝ) + 2) 4, ← Real.rpow_mul (by positivity)] at h3
    norm_num at h3; linarith only [h3]
  have ha_lo_16 : 16 ≤ a_lo := le_trans (le_max_left _ _) ha_lo_ge
  have ha_lo_mlo : m_lo ≤ a_lo := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha_lo_ge
  have ha_lo_Jerr : J_err ≤ a_lo := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ha_lo_ge
  have ha_lo_le_aX : a_lo ≤ a_X := Nat.floor_mono (Real.rpow_le_rpow (by positivity) (by linarith only [hL_pos]) (by norm_num))
  have hm_cut_lo_ge : M_cut ≤ m_cut_lo := by
    apply Nat.le_floor
    have h1 : (2 / c₁) * ((M_cut : ℝ) + 4) ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c₁ / 2 by positivity)
    have hsimp : (c₁ / 2) * ((2 / c₁) * ((M_cut : ℝ) + 4)) = (M_cut : ℝ) + 4 := by field_simp [ne_of_gt hc₁_pos]
    linarith only [hmul, hsimp]
  have hm_cut_lo_16 : 16 ≤ m_cut_lo := le_trans (le_max_left _ _) hm_cut_lo_ge
  have hm_cut_lo_mup : m_up ≤ m_cut_lo := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_cut_lo_ge
  have hm_cut_lo_mtop : m_top ≤ m_cut_lo := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm_cut_lo_ge
  have hm_cut_lo_le_cut : m_cut_lo ≤ m_cut := Nat.floor_mono (by nlinarith only [hc₁_pos, hL_pos])
  have hm_cut_ge_top : m_top ≤ m_cut := le_trans hm_cut_lo_mtop hm_cut_lo_le_cut
  -- Check `s_X ≤ s_cut_lo ^ (1 / 2)` for `ssrw_chung_lil_upper`!
  set s_lo : ℕ := ⌊2 * (1 - δ_tc / 2) * (a_lo : ℝ)⌋₊
  set s_X : ℕ := ⌈2 * (1 + 2 * δ_tc) * (a_X : ℝ)⌉₊
  set s_cut_lo : ℕ := ⌊2 * (1 - 2 * δ_tc) * (m_cut_lo : ℝ)⌋₊
  have hs_lo_ge : a_lo ≤ s_lo := by
    have h1 : (a_lo : ℝ) ≤ 2 * (1 - δ_tc / 2) * (a_lo : ℝ) := by nlinarith only [hδ1, (Nat.cast_nonneg a_lo : (0 : ℝ) ≤ (a_lo : ℝ))]
    exact Nat.le_floor h1
  have hs_cut_lo_ge : m_cut_lo ≤ s_cut_lo := by
    have h1 : (m_cut_lo : ℝ) ≤ 2 * (1 - 2 * δ_tc) * (m_cut_lo : ℝ) := by nlinarith only [hδ1, (Nat.cast_nonneg m_cut_lo : (0 : ℝ) ≤ (m_cut_lo : ℝ))]
    exact Nat.le_floor h1
  have hsX_le_half : (s_X : ℝ) ≤ (s_cut_lo : ℝ) ^ (1 / 2 : ℝ) := by
    have h16csq : (16 / c₁) ^ 2 ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
    have hsqrtL : 16 * Real.sqrt L ≤ c₁ * L := by
      have hrt := Real.sqrt_le_sqrt h16csq
      rw [Real.sqrt_sq (by positivity)] at hrt
      have h1 := (div_le_iff₀ hc₁_pos).mp hrt
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (le_of_lt hL_pos)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg L)
      have h3 : 16 * Real.sqrt L ≤ c₁ * (Real.sqrt L * Real.sqrt L) := by
        linarith only [h2, show Real.sqrt L * c₁ * Real.sqrt L = c₁ * (Real.sqrt L * Real.sqrt L) by ring]
      rw [hsq] at h3; exact h3
    have hsX_le : (s_X : ℝ) ≤ 3 * L ^ (1 / 4 : ℝ) := by
      have haX_le : (a_X : ℝ) ≤ (2 * L) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
      have hceil : (s_X : ℝ) ≤ 2 * (1 + 2 * δ_tc) * (a_X : ℝ) + 1 := by
        dsimp only [s_X]; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * (1 + 2 * δ_tc) * (a_X : ℝ) by positivity)]
      have h214 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (6 / 5 : ℝ) := by
        have h1 : (2 : ℝ) ≤ (6 / 5 : ℝ) ^ 4 := by norm_num
        have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (6 / 5 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h2
        norm_num at h2; exact h2
      have hL14_ge4 : (4 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
        have h1 : (4 : ℝ) ^ 4 ≤ L := by norm_num; linarith only [hL_ge1000]
        have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h2
        norm_num at h2; exact h2
      have h2L : (2 * L) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) (le_of_lt hL_pos)
      have haX2 : (a_X : ℝ) ≤ (6 / 5 : ℝ) * L ^ (1 / 4 : ℝ) := by
        rw [h2L] at haX_le
        have hmul := mul_le_mul_of_nonneg_right h214 (Real.rpow_nonneg (le_of_lt hL_pos) (1 / 4 : ℝ))
        linarith only [haX_le, hmul]
      have hcoef : 2 * (1 + 2 * δ_tc) ≤ (9 / 4 : ℝ) := by linarith only [hδ1]
      have hmul := mul_le_mul hcoef haX2 (Nat.cast_nonneg _) (by norm_num)
      linarith only [hceil, hmul, hL14_ge4]
    have hs_ge_9 : 9 * Real.sqrt L ≤ (s_cut_lo : ℝ) := by
      have hm_ge7 : 7 * Real.sqrt L ≤ (m_cut_lo : ℝ) := by
        have hfl : (c₁ / 2) * L - 1 ≤ (m_cut_lo : ℝ) := by linarith [Nat.lt_floor_add_one ((c₁ / 2) * L)]
        have hrt1 : (1 : ℝ) ≤ Real.sqrt L := by
          have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ L by linarith only [hL_ge1000]); rwa [Real.sqrt_one] at this
        linarith only [hfl, hsqrtL, hrt1]
      have hfl2 : 2 * (1 - 2 * δ_tc) * (m_cut_lo : ℝ) - 1 ≤ (s_cut_lo : ℝ) := by
        dsimp only [s_cut_lo]; linarith [Nat.lt_floor_add_one (2 * (1 - 2 * δ_tc) * (m_cut_lo : ℝ))]
      have hrt1 : (1 : ℝ) ≤ Real.sqrt L := by
        have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ L by linarith only [hL_ge1000]); rwa [Real.sqrt_one] at this
      nlinarith only [hm_ge7, hfl2, hδ1, hrt1]
    have hrpow : 3 * L ^ (1 / 4 : ℝ) = (9 * Real.sqrt L) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (le_of_lt hL_pos)]
      have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
        rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h9]; norm_num
    rw [hrpow] at hsX_le
    exact le_trans hsX_le (Real.rpow_le_rpow (by positivity) hs_ge_9 (by norm_num))
  have haX_le_mcut_lo : a_X ≤ m_cut_lo := by
    have h16csq : (16 / c₁) ^ 2 ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
    have hrt := Real.sqrt_le_sqrt h16csq; rw [Real.sqrt_sq (by positivity)] at hrt
    have h16 := (div_le_iff₀ hc₁_pos).mp hrt
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (le_of_lt hL_pos)
    have hmul := mul_le_mul_of_nonneg_right h16 (Real.sqrt_nonneg L)
    have h16rt : 16 * Real.sqrt L ≤ c₁ * L := by
      have hrew : Real.sqrt L * c₁ * Real.sqrt L = c₁ * (Real.sqrt L * Real.sqrt L) := by ring
      rw [hsq] at hrew; linarith only [hmul, hrew]
    have haX_le_rt : (a_X : ℝ) ≤ 2 * Real.sqrt L := by
      have h1 : (a_X : ℝ) ≤ (2 * L) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
      have h2L : (2 * L) ^ (1 / 4 : ℝ) ≤ (2 * L) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge1000]) (by norm_num)
      have hrt2 : (2 * L) ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt L := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul two_pos.le]
        have h : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith only [h, Real.sqrt_nonneg L]
      linarith only [h1, h2L, hrt2]
    have hm_ge : 2 * Real.sqrt L ≤ (m_cut_lo : ℝ) := by
      have hfl : (c₁ / 2) * L - 1 ≤ (m_cut_lo : ℝ) := by linarith [Nat.lt_floor_add_one ((c₁ / 2) * L)]
      have hrt1 : (1 : ℝ) ≤ Real.sqrt L := by
        have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ L by linarith only [hL_ge1000]); rwa [Real.sqrt_one] at this
      linarith only [hfl, h16rt, hrt1]
    exact_mod_cast (le_trans haX_le_rt hm_ge)
  have hbX_le_ratio : (b_X : ℝ) ≤ R * (m_cut : ℝ) := by
    have h16c : 16 / c₁ ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
    have hcL2 : 2 ≤ c₁ * L := by have := (div_le_iff₀ hc₁_pos).mp h16c; linarith only [this]
    have hm_ge : (c₁ / 2) * L ≤ (m_cut : ℝ) := by
      have hfl : c₁ * L - 1 ≤ (m_cut : ℝ) := by linarith [Nat.lt_floor_add_one (c₁ * L)]
      linarith only [hfl, hcL2]
    have hb_le : (b_X : ℝ) ≤ c * (2 * L) := Nat.floor_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hm_ge (le_of_lt hR_pos)
    have hsimp : R * ((c₁ / 2) * L) = c * (2 * L) := by dsimp only [R]; field_simp [ne_of_gt hc₁_pos]; ring
    linarith only [hb_le, hmul, hsimp]
  -- Define bad tuple predicate `BadZ` on `List ℕ` and bound `syrTupleLaw m_cut BadZ ≤ γ / 4 + exp(-m_cut / 2)`!
  let BadZ : List ℕ → Prop := fun gs =>
    (4 * m_cut < gs.sum) ∨
    (∃ k ∈ Finset.Icc a_lo m_cut, ∀ j ≤ k,
      |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)| ≤ (Real.pi / Real.sqrt 8 - ε' / 2) * Real.sqrt 2 * chungScale k) ∨
    (∀ j ≤ m_cut, |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)| ≤ C_top * Real.sqrt 2 * chungScale m_cut) ∨
    (∀ k ∈ Finset.Icc a_X m_cut_lo, ∃ j ≤ k,
      (Real.pi / Real.sqrt 8 + ε' / 2) * Real.sqrt 2 * chungScale k < |((2 * (j : ℤ) - ((gs.take j).sum : ℤ)) : ℝ)|)
  have ha_lo_big : 16 / δ_tc ≤ (a_lo : ℝ) := by
    have h1 : ⌈16 / δ_tc⌉₊ ≤ a_lo :=
      le_trans (by omega : ⌈16 / δ_tc⌉₊ ≤ ⌈16 / δ_tc⌉₊ + 1)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ha_lo_ge))))
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have ha_lo_ll : Real.log 2 / δ_tc ≤ Real.log (Real.log (a_lo : ℝ)) := by
    have h1 : ⌈Real.exp (Real.exp (Real.log 2 / δ_tc))⌉₊ ≤ a_lo :=
      le_trans (by omega : ⌈Real.exp (Real.exp (Real.log 2 / δ_tc))⌉₊ ≤ ⌈Real.exp (Real.exp (Real.log 2 / δ_tc))⌉₊ + 1)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ha_lo_ge)))))
    have h2 : Real.exp (Real.exp (Real.log 2 / δ_tc)) ≤ (a_lo : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
    have h3 : Real.exp (Real.log 2 / δ_tc) ≤ Real.log (a_lo : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
    have h4 := Real.log_le_log (Real.exp_pos _) h3; rwa [Real.log_exp] at h4
  have ha_lo_rt : ((c_star + ε' + 2 * C_top + 4) * Real.sqrt 2 / (δ_tc / 4)) ^ 2 ≤ (a_lo : ℝ) := by
    have h1 : ⌈((c_star + ε' + 2 * C_top + 4) * Real.sqrt 2 / (δ_tc / 4)) ^ 2⌉₊ ≤ a_lo :=
      le_trans (by omega : ⌈((c_star + ε' + 2 * C_top + 4) * Real.sqrt 2 / (δ_tc / 4)) ^ 2⌉₊ ≤
          ⌈((c_star + ε' + 2 * C_top + 4) * Real.sqrt 2 / (δ_tc / 4)) ^ 2⌉₊ + 1)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ha_lo_ge)))))
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have h1_eps : ∀ s, s_lo ≤ s → (1 : ℝ) ≤ (ε' / 8) * chungScale s := by
    intro s hs
    have hch := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (hJ_err s (le_trans ha_lo_Jerr (le_trans hs_lo_ge hs))))
    have h1 := (div_le_iff₀ hε'_pos).mp hch; linarith only [h1]
  have h1_top : (1 : ℝ) ≤ (2 - Real.sqrt 2) * C_top * chungScale m_cut := by
    have hch := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (hJ_err m_cut (le_trans ha_lo_Jerr (by omega))))
    have h1 := (div_le_iff₀ (mul_pos h2m_rt2_pos hCtop_pos)).mp hch; linarith only [h1]
  have hBadZ_law : syrTupleLaw m_cut BadZ ≤ γ / 4 + Real.exp (-(m_cut : ℝ) / 2) := by
    have hs_lo_p : ssrwProb (2 * m_cut) (fun w =>
        ∃ s ∈ Finset.Icc ⌊2 * (1 - δ_tc / 2) * (a_lo : ℝ)⌋₊ (2 * m_cut),
          ∀ i ≤ s, |(ssrwPos i w : ℝ)| ≤ (Real.pi / Real.sqrt 8 - ε' / 4) * chungScale s) ≤ (γ / 2) / 6 := by
      have hs_lo_le_2m : s_lo ≤ 2 * m_cut :=
        Nat.floor_le_of_le (by
          have h1 : (a_lo : ℝ) ≤ (m_cut : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast; nlinarith only [h1, hδ0, (Nat.cast_nonneg a_lo : (0 : ℝ) ≤ (a_lo : ℝ))])
      have h := hm_lo (le_trans ha_lo_mlo hs_lo_ge) hs_lo_le_2m
      linarith only [h]
    have hs_top_p : ssrwProb m_cut (fun w => ∀ i ≤ m_cut, |(ssrwPos i w : ℝ)| ≤ 2 * C_top * chungScale m_cut) ≤ (γ / 2) / 6 := by
      have h := hm_top hm_cut_ge_top
      linarith only [h]
    have hs_up_p : ssrwProb ⌊2 * (1 - 2 * δ_tc) * (m_cut_lo : ℝ)⌋₊ (fun w =>
        ∀ s ∈ Finset.Icc ⌈2 * (1 + 2 * δ_tc) * (a_X : ℝ)⌉₊ ⌊2 * (1 - 2 * δ_tc) * (m_cut_lo : ℝ)⌋₊,
          ∃ i ≤ s, (Real.pi / Real.sqrt 8 + ε' / 4) * chungScale s < |(ssrwPos i w : ℝ)|) ≤ (γ / 2) / 6 := by
      have ha : (a_lo : ℝ) ≤ (s_X : ℝ) := by
        have h1 : (a_lo : ℝ) ≤ 2 * (1 + 2 * δ_tc) * (a_X : ℝ) := by
          have hle : (a_lo : ℝ) ≤ (a_X : ℝ) := Nat.cast_le.mpr ha_lo_le_aX
          nlinarith only [hle, hδ0, (Nat.cast_nonneg a_lo : (0 : ℝ) ≤ (a_lo : ℝ))]
        exact le_trans h1 (Nat.le_ceil _)
      have ha_le_sX : a_lo ≤ s_X := by exact_mod_cast ha
      have h := hm_up (le_trans hm_cut_lo_mup hs_cut_lo_ge) (by omega : 16 ≤ s_X) hsX_le_half
      linarith only [h]
    have h1 := syrTupleLaw_chung_bad_le_ch (γ := γ / 2) hε'_pos hε'_le_half hδ0 hδ1 hδ_eps hCtop_pos
      ha_lo_16 ha_lo_le_aX haX_le_mcut_lo hm_cut_lo_le_cut ha_lo_big ha_lo_ll ha_lo_rt h1_eps h1_top
      hs_lo_p hs_top_p hs_up_p
    linarith only [h1]
  have hexp_m : Real.exp (-(m_cut : ℝ) / 2) ≤ γ / 12 := by
    have hm_ge : 2 * Real.log (12 / γ) ≤ (m_cut : ℝ) := by
      have h1 : ⌈2 * Real.log (12 / γ)⌉₊ ≤ m_cut :=
        le_trans (by omega : ⌈2 * Real.log (12 / γ)⌉₊ ≤ ⌈2 * Real.log (12 / γ)⌉₊ + 2)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans hm_cut_lo_ge hm_cut_lo_le_cut))))
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
    calc Real.exp (-(m_cut : ℝ) / 2) ≤ Real.exp (-Real.log (12 / γ)) := Real.exp_le_exp.mpr (by linarith only [hm_ge])
      _ = γ / 12 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  -- Apply `tv_tuple_base_odd_Icc`!
  have hm_le_sixth : m_cut ≤ ⌊(1 / 6 : ℝ) * L / Real.log 2⌋₊ := by
    apply Nat.floor_mono
    have h1 : c₁ ≤ (1 / 6 : ℝ) / Real.log 2 := by
      have : (1 : ℝ) / (12 * Real.log 2) ≤ (1 / 6 : ℝ) / Real.log 2 := by
        rw [div_le_div_iff₀ (by positivity) hlog2_pos]; linarith only [hlog2_pos]
      exact le_trans hc₁_le_base this
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hL_pos)
    linarith only [hmul, show (1 / 6 : ℝ) / Real.log 2 * L = (1 / 6 : ℝ) * L / Real.log 2 by ring]
  have htv := tv_tuple_base_odd_Icc hL_ge1000 hm_le_sixth BadZ
  have htv_err : 34 * Real.exp (-(9 / 1000 : ℝ) * L) + 4 / L ≤ γ / 4 := by
    have h20000γ : 20000 / γ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge
    have h1 : 4 / L ≤ γ / 8 := by
      rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 8)]
      have := (div_le_iff₀ hγ).mp h20000γ; linarith only [this]
    have h2 : 34 * Real.exp (-(9 / 1000 : ℝ) * L) ≤ γ / 8 := by
      have he : ((9 / 2000 : ℝ) * L) ^ 2 ≤ Real.exp ((9 / 1000 : ℝ) * L) := by
        have hbase : (9 / 2000 : ℝ) * L ≤ Real.exp ((9 / 2000 : ℝ) * L) := by
          linarith [Real.add_one_le_exp ((9 / 2000 : ℝ) * L)]
        have hpow := pow_le_pow_left₀ (by positivity) hbase 2
        rw [← Real.exp_nat_mul] at hpow
        have heq : (2 : ℕ) * ((9 / 2000 : ℝ) * L) = (9 / 1000 : ℝ) * L := by push_cast; ring
        rwa [heq] at hpow
      have hge1 : 34 * (8 / γ) ≤ ((9 / 2000 : ℝ) * L) ^ 2 := by
        have hγL : 20000 ≤ γ * L := by have := (div_le_iff₀ hγ).mp h20000γ; linarith only [this]
        have h1000 : 1000 ≤ L := hL_ge1000
        have hL2 : 20000 * 1000 ≤ γ * L ^ 2 := by nlinarith only [hγL, h1000, hγ]
        have hdiv : 34 * 8 ≤ γ * ((9 / 2000 : ℝ) * L) ^ 2 := by nlinarith only [hL2, hγ]
        have h3 := (div_le_iff₀ hγ).mpr (by linarith only [hdiv] : 34 * 8 ≤ ((9 / 2000 : ℝ) * L) ^ 2 * γ)
        linarith only [h3, show 34 * (8 / γ) = (34 * 8) / γ by ring]
      have h3 := le_trans hge1 he
      have h4 : 34 * 8 ≤ γ * Real.exp ((9 / 1000 : ℝ) * L) := by
        have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hγ)
        have hsimp : γ * (34 * (8 / γ)) = 34 * 8 := by field_simp [ne_of_gt hγ]
        linarith only [hmul, hsimp]
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith only [h4])
    linarith only [h1, h2]
  have hBadZ_odd : probOddIcc Y (fun N => BadZ (syracuseVals m_cut N)) ≤ 7 * γ / 12 := by
    have h1 := (abs_le.mp htv).2
    linarith only [h1, hBadZ_law, hexp_m, htv_err]
  -- Deterministic orbit + Chung transfer for all `N ∈ oddIcc Y` with `N ≥ ⌈Y / L⌉₊` and `¬ BadZ (syracuseVals m_cut N)`!
  set N_lo : ℕ := ⌈(Y : ℝ) / L⌉₊
  have hgood_of_not_bad : ∀ N ∈ oddIcc Y, N_lo ≤ N → ¬ BadZ (syracuseVals m_cut N) →
      let n := 2 ^ v * N
      let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
      let b := ⌊c * Real.log (n : ℝ)⌋₊
      (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * syrChungScale j ≤ |syrDrift i n|) ∧
      (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |syrDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * syrChungScale j) ∧
      |syrChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε := by
    intro N hN hNlo hnbad
    have hoddN : Odd N := (Finset.mem_filter.mp hN).2
    have hN_le_Y : N ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).2
    have hN_ge_YL : (Y : ℝ) / L ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hNlo)
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge_YL
    have hlogN_ge : L / 2 ≤ Real.log (N : ℝ) := by
      have h1 : Real.log ((Y : ℝ) / L) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN_ge_YL
      rw [Real.log_div (ne_of_gt hY_pos) (ne_of_gt hL_pos)] at h1; linarith only [h1, hlogL_le]
    have hlogN_le : Real.log (N : ℝ) ≤ L := Real.log_le_log hN_pos (Nat.cast_le.mpr hN_le_Y)
    set n := 2 ^ v * N
    have hlogn_eq : Real.log (n : ℝ) = Real.log (N : ℝ) + S_v := by
      dsimp only [n, S_v]; push_cast
      rw [Real.log_mul (by positivity) (ne_of_gt hN_pos), Real.log_pow]; ring
    have hlogn_ge : L / 2 ≤ Real.log (n : ℝ) := by linarith only [hlogn_eq, hlogN_ge, hSv_nn]
    have hlogn_le : Real.log (n : ℝ) ≤ 2 * L := by linarith only [hlogn_eq, hlogN_le, hSv_le_L, hL_pos]
    set a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
    set b := ⌊c * Real.log (n : ℝ)⌋₊
    have ha_ge : a_lo ≤ a := Nat.floor_mono (Real.rpow_le_rpow (by positivity) hlogn_ge (by norm_num))
    have ha_le : a ≤ a_X := Nat.floor_mono (Real.rpow_le_rpow (by positivity) hlogn_le (by norm_num))
    have hb_ge : m_cut_lo ≤ b := Nat.floor_mono (by nlinarith only [hc₁_le_c, hlogn_ge, hc₁_pos, hL_pos])
    have hb_le : b ≤ b_X := Nat.floor_mono (by nlinarith only [hc, hlogn_le])
    have hab : a ≤ b := le_trans ha_le (le_trans haX_le_mcut_lo hb_ge)
    -- Extract `sum ≤ 4 * m_cut` and the 3 non-bad walk properties!
    have hsum_le : (syracuseVals m_cut N).sum ≤ 4 * m_cut := by
      by_contra hgt; exact hnbad (Or.inl (not_le.mp hgt))
    have hnot1 : ∀ k ∈ Finset.Icc a_lo m_cut, ∃ j ≤ k,
        (c_star - ε' / 2) * Real.sqrt 2 * chungScale k < |((2 * (j : ℤ) - (((syracuseVals m_cut N).take j).sum : ℤ)) : ℝ)| := by
      intro k hk; by_contra h; push Not at h; exact hnbad (Or.inr (Or.inl ⟨k, hk, h⟩))
    have hnot2 : ∃ j ≤ m_cut, C_top * Real.sqrt 2 * chungScale m_cut <
        |((2 * (j : ℤ) - (((syracuseVals m_cut N).take j).sum : ℤ)) : ℝ)| := by
      by_contra h; push Not at h; exact hnbad (Or.inr (Or.inr (Or.inl h)))
    have hnot3 : ∃ k ∈ Finset.Icc a_X m_cut_lo, ∀ j ≤ k,
        |((2 * (j : ℤ) - (((syracuseVals m_cut N).take j).sum : ℤ)) : ℝ)| ≤ (c_star + ε' / 2) * Real.sqrt 2 * chungScale k := by
      by_contra h; push Not at h; exact hnbad (Or.inr (Or.inr (Or.inr h)))
    -- Deterministic orbit lower bound `syracuseIter i N ≥ m_cut` for all `i < m_cut`!
    have hmin_orb : ∀ i < m_cut, (m_cut : ℝ) ≤ (syracuseIter i N : ℝ) := by
      intro i hi
      have hlin := log_syracuseIter_ge_linear (k := i) hoddN
      have hSi_le : (syracuseVals i N).sum ≤ 4 * m_cut := by
        rw [← syracuseVals_take_ch m_cut i N (le_of_lt hi)]
        exact le_trans (list_sum_take_le_ch _ _) hsum_le
      have h4m_log2 : ((syracuseVals i N).sum : ℝ) * Real.log 2 ≤ (1 / 3 : ℝ) * L := by
        have h1 : ((syracuseVals i N).sum : ℝ) ≤ 4 * (m_cut : ℝ) := by exact_mod_cast hSi_le
        have h2 : (m_cut : ℝ) ≤ (1 / (12 * Real.log 2)) * L :=
          le_trans (Nat.floor_le (by positivity)) (mul_le_mul_of_nonneg_right hc₁_le_base (le_of_lt hL_pos))
        have h12 : ((syracuseVals i N).sum : ℝ) ≤ 4 * ((1 / (12 * Real.log 2)) * L) := by linarith only [h1, h2]
        have h3 := mul_le_mul_of_nonneg_right h12 (le_of_lt hlog2_pos)
        have hsimp : 4 * (1 / (12 * Real.log 2) * L) * Real.log 2 = (1 / 3 : ℝ) * L := by field_simp [ne_of_gt hlog2_pos]; ring
        linarith only [h3, hsimp]
      have hlog_ge : (1 / 6 : ℝ) * L ≤ Real.log (syracuseIter i N : ℝ) := by
        have hi_log3 : (0 : ℝ) ≤ (i : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
        linarith only [hlin, hlogN_ge, h4m_log2, hi_log3]
      have hm_le_exp : (m_cut : ℝ) ≤ Real.exp ((1 / 6 : ℝ) * L) := by
        have hm_le : (m_cut : ℝ) ≤ c₁ * L := Nat.floor_le (by positivity)
        have h1 : ((1 / 12 : ℝ) * L) ^ 2 ≤ Real.exp ((1 / 6 : ℝ) * L) := by
          have hbase : (1 / 12 : ℝ) * L ≤ Real.exp ((1 / 12 : ℝ) * L) := by linarith [Real.add_one_le_exp ((1 / 12 : ℝ) * L)]
          have hpow := pow_le_pow_left₀ (by positivity) hbase 2
          rw [← Real.exp_nat_mul] at hpow
          have heq : (2 : ℕ) * ((1 / 12 : ℝ) * L) = (1 / 6 : ℝ) * L := by push_cast; ring
          rwa [heq] at hpow
        have hL200 : 200 * c₁ + 20 ≤ L :=
          le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hL_ge
        have hsq : c₁ * L ≤ ((1 / 12 : ℝ) * L) ^ 2 := by nlinarith only [hL200, hc₁_pos, hL_pos]
        exact le_trans hm_le (le_trans hsq h1)
      have hexp := Real.exp_le_exp.mpr hlog_ge
      rw [Real.exp_log (Nat.cast_pos.mpr (syracuseIter_pos (by rcases hoddN with ⟨k, rfl⟩; omega) i))] at hexp
      exact le_trans hm_le_exp hexp
    -- Orbit error bound `|syrDrift i (2^v * N) - log 2 * Z_i| ≤ E_err` for all `i ≤ m_cut`!
    have herr : ∀ i ≤ m_cut,
        |syrDrift i n - Real.log 2 * ((2 * (i : ℤ) - (((syracuseVals m_cut N).take i).sum : ℤ)) : ℝ)| ≤ E_err := by
      intro i hi
      have hm_pos : (0 : ℝ) < (m_cut : ℝ) := Nat.cast_pos.mpr (by omega)
      have happ := log_syracuseIter_approx (k := i) hoddN hm_pos (fun j hj => hmin_orb j (lt_of_lt_of_le hj hi))
      have htake : (syracuseVals m_cut N).take i = syracuseVals i N := syracuseVals_take_ch m_cut i N hi
      have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have hdiff_eq : syrDrift i N - Real.log 2 * ((2 * (i : ℤ) - (((syracuseVals m_cut N).take i).sum : ℤ)) : ℝ) =
          Real.log (syracuseIter i N : ℝ) -
            (Real.log (N : ℝ) + (i : ℝ) * Real.log 3 - ((syracuseVals i N).sum : ℝ) * Real.log 2) := by
        rw [syrDrift_of_odd hoddN, htake, hlog43]
        simp only [Int.cast_natCast]; ring
      have hle1 : (i : ℝ) / (3 * (m_cut : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (i : ℝ) ≤ (m_cut : ℝ) from Nat.cast_le.mpr hi]
      have herr_N : |syrDrift i N - Real.log 2 * ((2 * (i : ℤ) - (((syracuseVals m_cut N).take i).sum : ℤ)) : ℝ)| ≤ 1 := by
        rw [hdiff_eq, abs_of_nonneg happ.1]; exact le_trans happ.2 hle1
      have hshift := syrDrift_two_pow_mul_odd_ch hoddN v i
      dsimp only [n]
      rw [hshift]
      have htri : |syrDrift i N - (v : ℝ) * Real.log 2 - Real.log 2 * ((2 * (i : ℤ) - (((syracuseVals m_cut N).take i).sum : ℤ)) : ℝ)| ≤
          |syrDrift i N - Real.log 2 * ((2 * (i : ℤ) - (((syracuseVals m_cut N).take i).sum : ℤ)) : ℝ)| + |(v : ℝ) * Real.log 2| := by
        have : syrDrift i N - (v : ℝ) * Real.log 2 - Real.log 2 * ((2 * (i : ℤ) - (((syracuseVals m_cut N).take i).sum : ℤ)) : ℝ) =
            (syrDrift i N - Real.log 2 * ((2 * (i : ℤ) - (((syracuseVals m_cut N).take i).sum : ℤ)) : ℝ)) + -((v : ℝ) * Real.log 2) := by ring
        rw [this]; exact le_trans (abs_add_le _ _) (by rw [abs_neg])
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg v) (le_of_lt hlog2_pos))] at htri
      dsimp only [E_err]; linarith only [htri, herr_N]
    have hE_eps : ∀ j, a_lo ≤ j → E_err ≤ (ε' / 2) * syrChungScale j := by
      intro j hj
      have hch := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (hJ_err j (le_trans ha_lo_Jerr hj)))
      have h1 := (div_le_iff₀ (mul_pos hε'_pos hσS_pos)).mp hch
      unfold syrChungScale; dsimp only [σ_S] at h1; linarith only [h1]
    have hE_sig : E_err ≤ syrChungScale m_cut := by
      have hch := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (hJ_err m_cut (le_trans ha_lo_Jerr (by omega))))
      have h1 := (div_le_iff₀ hσS_pos).mp hch
      unfold syrChungScale; dsimp only [σ_S] at h1; linarith only [h1]
    have ⟨hlower', hupper'⟩ := syr_chung_det_transfer_ch (fun i => syrDrift i n) (syracuseVals m_cut N)
      hε'_pos hR_pos le_rfl ha_lo_16 ha_ge ha_le haX_le_mcut_lo hm_cut_lo_le_cut hb_ge hb_le hbX_le_ratio
      hE_eps hE_sig herr hnot1 hnot2 hnot3
    -- Relax `ε' ≤ ε`!
    have hlower : ∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (c_star - ε) * syrChungScale j ≤ |syrDrift i n| := by
      intro j hj; rcases hlower' j hj with ⟨i, hi, hle⟩
      have hsc : 0 < syrChungScale j := mul_pos hσS_pos (chungScale_pos_of_ge_sixteen_ch (by have := (Finset.mem_Icc.mp hj).1; omega))
      exact ⟨i, hi, le_trans (mul_le_mul_of_nonneg_right (by linarith only [hε'_le_ε]) (le_of_lt hsc)) hle⟩
    have hupper : ∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |syrDrift i n| ≤ (c_star + ε) * syrChungScale j := by
      rcases hupper' with ⟨j, hj, hall⟩
      have hsc : 0 < syrChungScale j := mul_pos hσS_pos (chungScale_pos_of_ge_sixteen_ch (by have := (Finset.mem_Icc.mp hj).1; omega))
      exact ⟨j, hj, fun i hi => le_trans (hall i hi) (mul_le_mul_of_nonneg_right (by linarith only [hε'_le_ε]) (le_of_lt hsc))⟩
    have hmin : |syrChungMin a b n - c_star| ≤ ε := by
      unfold syrChungMin; simp only [hab, ↓reduceDIte]
      exact (chungMin_abs_sub_le_iff_ch (fun i => syrDrift i n) syrChungScale hab
        (fun j hj => mul_pos hσS_pos (chungScale_pos_of_ge_sixteen_ch (by have := (Finset.mem_Icc.mp hj).1; omega)))
        c_star ε).mpr ⟨hlower, hupper⟩
    exact ⟨hlower, hupper, hmin⟩
  -- Combine `N < N_lo` and `BadZ (syracuseVals m_cut N)` on `oddIcc Y`!
  set Good := fun N : ℕ =>
    let n := 2 ^ v * N
    let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
    let b := ⌊c * Real.log (n : ℝ)⌋₊
    (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * syrChungScale j ≤ |syrDrift i n|) ∧
    (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |syrDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * syrChungScale j) ∧
    |syrChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε
  have hbad_sub : (oddIcc Y).filter (fun N => ¬ Good N) ⊆
      Finset.Icc 1 (N_lo - 1) ∪ (oddIcc Y).filter (fun N => BadZ (syracuseVals m_cut N)) := by
    intro N hN
    simp only [Finset.mem_filter] at hN
    rcases hN with ⟨hN_odd, hng⟩
    rw [Finset.mem_union]
    by_cases hlt : N < N_lo
    · left; rw [Finset.mem_Icc]; have := Finset.mem_Icc.mp (Finset.mem_filter.mp hN_odd).1; omega
    · right; simp only [Finset.mem_filter]; refine ⟨hN_odd, ?_⟩
      by_contra hnbad; exact hng (hgood_of_not_bad N hN_odd (by omega) hnbad)
  have hodd_pos : (0 : ℝ) < ((oddIcc Y).card : ℝ) := by
    rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  have hodd_ge : (Y : ℝ) / 2 ≤ ((oddIcc Y).card : ℝ) := by
    rw [oddIcc_card_eq]; have h : Y ≤ 2 * ((Y + 1) / 2) := by omega
    have hR : (Y : ℝ) ≤ 2 * (((Y + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith only [hR]
  have hNlo_div : (N_lo : ℝ) / ((oddIcc Y).card : ℝ) ≤ γ / 4 := by
    have hNlo_le : (N_lo : ℝ) ≤ (Y : ℝ) / L + 1 := by
      dsimp only [N_lo]; linarith [Nat.ceil_lt_add_one (show 0 ≤ (Y : ℝ) / L by positivity)]
    have h20000γ : 20000 / γ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge
    have h1L : 2 / L ≤ γ / 8 := by
      rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 8)]
      have := (div_le_iff₀ hγ).mp h20000γ; linarith only [this]
    have h1Y : 2 / (Y : ℝ) ≤ γ / 8 := by
      have hLY : L ≤ (Y : ℝ) := by linarith [Real.log_le_sub_one_of_pos hY_pos]
      exact le_trans (div_le_div_of_nonneg_left (by norm_num) hL_pos hLY) h1L
    calc (N_lo : ℝ) / ((oddIcc Y).card : ℝ) ≤ ((Y : ℝ) / L + 1) / ((Y : ℝ) / 2) :=
          div_le_div₀ (by positivity) hNlo_le (by positivity) hodd_ge
      _ = 2 / L + 2 / (Y : ℝ) := by field_simp [ne_of_gt hY_pos, ne_of_gt hL_pos]
      _ ≤ γ / 4 := by linarith only [h1L, h1Y]
  have hcompl_odd : (((oddIcc Y).filter Good).card : ℝ) +
      (((oddIcc Y).filter (fun N => ¬ Good N)).card : ℝ) = ((oddIcc Y).card : ℝ) := by
    have hunion : (oddIcc Y).filter Good ∪ (oddIcc Y).filter (fun N => ¬ Good N) = oddIcc Y := by
      ext N; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : Good N <;> simp [h]
    have hdisj : Disjoint ((oddIcc Y).filter Good) ((oddIcc Y).filter (fun N => ¬ Good N)) := by
      rw [Finset.disjoint_left]; intro N h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    have hcard : ((oddIcc Y).filter Good).card + ((oddIcc Y).filter (fun N => ¬ Good N)).card = (oddIcc Y).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast hcard
  have hbad_card : (((oddIcc Y).filter (fun N => ¬ Good N)).card : ℝ) ≤
      (N_lo : ℝ) + (((oddIcc Y).filter (fun N => BadZ (syracuseVals m_cut N))).card : ℝ) := by
    have h1 := Finset.card_le_card hbad_sub
    have h2 := Finset.card_union_le (Finset.Icc 1 (N_lo - 1)) ((oddIcc Y).filter (fun N => BadZ (syracuseVals m_cut N)))
    have h3 : (Finset.Icc 1 (N_lo - 1)).card ≤ N_lo := by rw [Nat.card_Icc]; omega
    exact_mod_cast (le_trans h1 (le_trans h2 (Nat.add_le_add_right h3 _)))
  have hbad_div : (((oddIcc Y).filter (fun N => ¬ Good N)).card : ℝ) / ((oddIcc Y).card : ℝ) ≤ γ := by
    have h1 : (((oddIcc Y).filter (fun N => ¬ Good N)).card : ℝ) / ((oddIcc Y).card : ℝ) ≤
        (N_lo : ℝ) / ((oddIcc Y).card : ℝ) +
        (((oddIcc Y).filter (fun N => BadZ (syracuseVals m_cut N))).card : ℝ) / ((oddIcc Y).card : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hbad_card (le_of_lt hodd_pos)
    have h2 : (((oddIcc Y).filter (fun N => BadZ (syracuseVals m_cut N))).card : ℝ) / ((oddIcc Y).card : ℝ) =
        probOddIcc Y (fun N => BadZ (syracuseVals m_cut N)) := by
      unfold probOddIcc; congr 3; ext N; simp only [Finset.mem_filter]
    linarith only [h1, h2, hNlo_div, hBadZ_odd, hγ]
  have hgood_div : probOddIcc Y Good =
      1 - (((oddIcc Y).filter (fun N => ¬ Good N)).card : ℝ) / ((oddIcc Y).card : ℝ) := by
    have hfeq : (((oddIcc Y).filter Good).card : ℝ) / ((oddIcc Y).card : ℝ) = probOddIcc Y Good := by
      unfold probOddIcc; congr 3; ext N; simp only [Finset.mem_filter]
    rw [← hfeq, eq_sub_iff_add_eq, ← add_div, hcompl_odd, div_self (ne_of_gt hodd_pos)]
  linarith only [hgood_div, hbad_div]

/-- **Theorem 3.4 (`syracuse_chung_lil_odd_Icc`) — Unconditional Odd Syracuse (`S^k`) Chung's Other LIL**:
For EVERY `c > 0` (covering `0 < c < 1 / log(4/3)` — `4.82×` past Terras), EVERY `ε > 0`, and EVERY `γ > 0`,
for all sufficiently large `X`, `probOddIcc X` of Chung's Other LIL (`π / √8`) at scale `(√2 log 2) √(j / log log j)`
is `≥ 1 - γ`. -/
theorem syracuse_chung_lil_odd_Icc {c ε γ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
      1 - γ ≤
        probOddIcc X (fun N : ℕ =>
          let a := ⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊
          let b := ⌊c * Real.log (N : ℝ)⌋₊
          (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * syrChungScale j ≤ |syrDrift i N|) ∧
          (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |syrDrift i N| ≤ (Real.pi / Real.sqrt 8 + ε) * syrChungScale j) ∧
          |syrChungMin a b N - Real.pi / Real.sqrt 8| ≤ ε) := by
  rcases syracuse_chung_lil_odd_shifted_ch hc hε hγ 0 with ⟨X₀, hX₀⟩
  refine ⟨X₀, fun {X} hX => ?_⟩
  have h1 := hX₀ hX
  have hcongr : probOddIcc X (fun N : ℕ =>
        let n : ℕ := 2 ^ 0 * N
        let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
        let b := ⌊c * Real.log (n : ℝ)⌋₊
        (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * syrChungScale j ≤ |syrDrift i n|) ∧
        (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |syrDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * syrChungScale j) ∧
        |syrChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε) =
      probOddIcc X (fun N : ℕ =>
        let a := ⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊
        let b := ⌊c * Real.log (N : ℝ)⌋₊
        (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * syrChungScale j ≤ |syrDrift i N|) ∧
        (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |syrDrift i N| ≤ (Real.pi / Real.sqrt 8 + ε) * syrChungScale j) ∧
        |syrChungMin a b N - Real.pi / Real.sqrt 8| ≤ ε) := by
    apply probOddIcc_congr; intro N _; simp only [pow_zero, one_mul]
  rwa [← hcongr]

/-- **Theorem 3.5 (`syracuse_chung_lil_Icc`) — Unconditional Syracuse (`S^k`) Chung's Other LIL on ALL `[1, X]`**:
Lifts `syracuse_chung_lil_odd_shifted_ch` via exact `2^v`-shell decomposition (`n = 2^v * stripTwos n`)
to ALL integers `n ∈ [1, X]` for every `c > 0` (covering `0 < c < 1 / log(4/3)`). -/
theorem syracuse_chung_lil_Icc {c ε γ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
      1 - γ ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
          let b := ⌊c * Real.log (n : ℝ)⌋₊
          (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * syrChungScale j ≤ |syrDrift i n|) ∧
          (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |syrDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * syrChungScale j) ∧
          |syrChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε)).card : ℝ) / (X : ℝ) := by
  let P : ℕ → Prop := fun n =>
    let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
    let b := ⌊c * Real.log (n : ℝ)⌋₊
    (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * syrChungScale j ≤ |syrDrift i n|) ∧
    (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |syrDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * syrChungScale j) ∧
    |syrChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε
  -- Choose `K₂` with `2 ^ K₂ ≥ 4 / γ` (`1 / 2^K₂ ≤ γ / 4`)!
  set K₂ : ℕ := ⌈4 / γ⌉₊ + 1
  have h2K₂_ge : 4 / γ ≤ (2 : ℝ) ^ K₂ := by
    have hnat : K₂ ≤ 2 ^ K₂ := le_of_lt Nat.lt_two_pow_self
    have h1 : 4 / γ ≤ (K₂ : ℝ) := by dsimp only [K₂]; push_cast; linarith [Nat.le_ceil (4 / γ)]
    exact le_trans h1 (by exact_mod_cast hnat)
  -- For each shell `v < K₂`, extract a uniform threshold `Y_v` from `syracuse_chung_lil_odd_shifted_ch` with tolerance `γ / 4`!
  have hshell_ex : ∀ v : ℕ, ∃ Y₀ : ℕ, ∀ {Y : ℕ}, Y₀ ≤ Y →
      1 - γ / 4 ≤ probOddIcc Y (fun N => P (2 ^ v * N)) :=
    fun v => syracuse_chung_lil_odd_shifted_ch hc hε (show 0 < γ / 4 by positivity) v
  choose Y_thr hY_thr using hshell_ex
  set Y_max : ℕ := (Finset.range K₂).sup Y_thr + 1
  set X₀ : ℕ := max (2 ^ K₂ * Y_max + 1) (⌈4 * (K₂ : ℝ) / γ⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  have hX1 : 1 ≤ X := by
    have : 2 ^ K₂ * Y_max + 1 ≤ X := le_trans (le_max_left _ _) hX
    omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  -- Decompose bad `n ∈ [1, X]` into `twoVal n ≥ K₂` and shells `v < K₂`!
  have hsub_tot : (Finset.Icc 1 X).filter (fun n => ¬ P n) ⊆
      (Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n) ∪
      (Finset.range K₂).biUnion (fun v =>
        ((oddIcc (X / 2 ^ v)).filter (fun N => ¬ P (2 ^ v * N))).image (fun N => 2 ^ v * N)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    rcases hn with ⟨hn_Icc, hn_bad⟩
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn_Icc).1
    have hn_le : n ≤ X := (Finset.mem_Icc.mp hn_Icc).2
    rw [Finset.mem_union]
    by_cases hv : K₂ ≤ twoVal n
    · left; simp only [Finset.mem_filter]; exact ⟨hn_Icc, hv⟩
    · right
      rw [Finset.mem_biUnion]
      refine ⟨twoVal n, Finset.mem_range.mpr (not_le.mp hv), Finset.mem_image.mpr ?_⟩
      refine ⟨stripTwos n, ?_, twoVal_mul_stripTwos n⟩
      simp only [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [oddIcc, Finset.mem_filter, Finset.mem_Icc]
        have hpos_st : 1 ≤ stripTwos n := stripTwos_pos hn_pos
        have hmul_eq : 2 ^ twoVal n * stripTwos n = n := twoVal_mul_stripTwos n
        have hle_div : stripTwos n ≤ X / 2 ^ twoVal n := by
          rw [Nat.le_div_iff_mul_le (pow_pos two_pos _)]; rw [mul_comm]; omega
        exact ⟨⟨hpos_st, hle_div⟩, Nat.odd_iff.mpr (stripTwos_mod_two hn_pos)⟩
      · rw [twoVal_mul_stripTwos n]; exact hn_bad
  -- Bound tail `card {n ∈ [1, X] | K₂ ≤ twoVal n} ≤ X / 2 ^ K₂`:
  have htail_card : ((Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n)).card ≤ X / 2 ^ K₂ := by
    have hsub : (Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n) ⊆
        (Finset.Icc 1 (X / 2 ^ K₂)).image (fun q => 2 ^ K₂ * q) := by
      intro n hn
      have hn_Icc := (Finset.mem_filter.mp hn).1
      have htv := (Finset.mem_filter.mp hn).2
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hn_Icc).1
      have hn_le : n ≤ X := (Finset.mem_Icc.mp hn_Icc).2
      have hdvd : 2 ^ K₂ ∣ n := by
        have h1 := twoVal_mul_stripTwos n
        have h2 : 2 ^ K₂ ∣ 2 ^ twoVal n := Nat.pow_dvd_pow 2 htv
        exact dvd_trans h2 ⟨stripTwos n, h1.symm⟩
      rcases hdvd with ⟨q, hq⟩
      rw [Finset.mem_image]
      refine ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hq.symm⟩
      · by_contra h0; have : q = 0 := by omega
        subst this; simp at hq; omega
      · rw [Nat.le_div_iff_mul_le (pow_pos two_pos _), mul_comm]; omega
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
  -- Bound each shell `v < K₂` via `hY_thr v`:
  have hshell_card : ∀ v ∈ Finset.range K₂,
      (((oddIcc (X / 2 ^ v)).filter (fun N => ¬ P (2 ^ v * N))).card : ℝ) ≤
        (γ / 4) * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
    intro v hv
    have hv_lt : v < K₂ := Finset.mem_range.mp hv
    have hY_ge : Y_thr v ≤ X / 2 ^ v := by
      have h1 : Y_thr v ≤ Y_max := by
        have hsup : Y_thr v ≤ (Finset.range K₂).sup Y_thr := Finset.le_sup hv
        dsimp only [Y_max]; omega
      have h2 : 2 ^ K₂ * Y_max ≤ X := by have := le_trans (le_max_left _ _) hX; omega
      have hpow : 2 ^ v ≤ 2 ^ K₂ := Nat.pow_le_pow_right two_pos (le_of_lt hv_lt)
      have h3 : 2 ^ v * Y_thr v ≤ X := le_trans (Nat.mul_le_mul hpow h1) h2
      rw [Nat.le_div_iff_mul_le (pow_pos two_pos _), mul_comm]; exact h3
    have hgood := hY_thr v hY_ge
    set Y := X / 2 ^ v
    have hY1 : 1 ≤ Y := by
      have h2 : 2 ^ K₂ * 1 ≤ X := by
        have := le_trans (le_max_left _ _) hX
        have hYmax1 : 1 ≤ Y_max := by dsimp only [Y_max]; omega
        nlinarith
      have hpow : 2 ^ v ≤ 2 ^ K₂ := Nat.pow_le_pow_right two_pos (le_of_lt hv_lt)
      rw [Nat.le_div_iff_mul_le (pow_pos two_pos _)]; nlinarith
    have hodd_pos : (0 : ℝ) < ((oddIcc Y).card : ℝ) := by rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
    have hcompl : (((oddIcc Y).filter (fun N => P (2 ^ v * N))).card : ℝ) +
        (((oddIcc Y).filter (fun N => ¬ P (2 ^ v * N))).card : ℝ) = ((oddIcc Y).card : ℝ) := by
      have hunion : (oddIcc Y).filter (fun N => P (2 ^ v * N)) ∪ (oddIcc Y).filter (fun N => ¬ P (2 ^ v * N)) = oddIcc Y := by
        ext N; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : P (2 ^ v * N) <;> simp [h]
      have hdisj : Disjoint ((oddIcc Y).filter (fun N => P (2 ^ v * N))) ((oddIcc Y).filter (fun N => ¬ P (2 ^ v * N))) := by
        rw [Finset.disjoint_left]; intro N h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      have hc : ((oddIcc Y).filter (fun N => P (2 ^ v * N))).card + ((oddIcc Y).filter (fun N => ¬ P (2 ^ v * N))).card = (oddIcc Y).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      exact_mod_cast hc
    have hgood_eq : (((oddIcc Y).filter (fun N => P (2 ^ v * N))).card : ℝ) / ((oddIcc Y).card : ℝ) =
        probOddIcc Y (fun N => P (2 ^ v * N)) := by
      unfold probOddIcc; congr 3; ext N; simp only [Finset.mem_filter]
    have hdiv : (((oddIcc Y).filter (fun N => ¬ P (2 ^ v * N))).card : ℝ) / ((oddIcc Y).card : ℝ) ≤ γ / 4 := by
      have h1 : (((oddIcc Y).filter (fun N => P (2 ^ v * N))).card : ℝ) / ((oddIcc Y).card : ℝ) +
          (((oddIcc Y).filter (fun N => ¬ P (2 ^ v * N))).card : ℝ) / ((oddIcc Y).card : ℝ) = 1 := by
        rw [← add_div, hcompl, div_self (ne_of_gt hodd_pos)]
      linarith only [h1, hgood_eq, hgood]
    exact (div_le_iff₀ hodd_pos).mp hdiv
  -- Sum over shells `v < K₂` using `∑ (oddIcc (X / 2^v)).card ≤ X + K₂`:
  have hodd_sum : ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) + (K₂ : ℝ) := by
    have hterm : ∀ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) * (1 / 2 : ℝ) ^ (v + 1) + 1 := by
      intro v _
      rw [oddIcc_card_eq]
      have h1 : (((X / 2 ^ v + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ v : ℕ) : ℝ) / 2 + 1 := by
        have hnat : 2 * ((X / 2 ^ v + 1) / 2) ≤ X / 2 ^ v + 1 := Nat.mul_div_le _ 2
        have hR : 2 * (((X / 2 ^ v + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ v : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        linarith only [hR]
      have h2 : ((X / 2 ^ v : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ v := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X (2 ^ v)
      have h3 : (X : ℝ) / (2 : ℝ) ^ v / 2 = (X : ℝ) * (1 / 2 : ℝ) ^ (v + 1) := by rw [pow_succ, one_div_pow]; ring
      linarith only [h1, h2, h3]
    have hgeom : ∑ v ∈ Finset.range K₂, (1 / 2 : ℝ) ^ (v + 1) ≤ 1 := by
      have hsum : ∑ v ∈ Finset.range K₂, (1 / 2 : ℝ) ^ (v + 1) = 1 - (1 / 2 : ℝ) ^ K₂ := by
        induction K₂ with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      linarith only [hsum, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K₂]
    calc ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ)
        ≤ ∑ v ∈ Finset.range K₂, ((X : ℝ) * (1 / 2 : ℝ) ^ (v + 1) + 1) := Finset.sum_le_sum hterm
      _ = (X : ℝ) * (∑ v ∈ Finset.range K₂, (1 / 2 : ℝ) ^ (v + 1)) + (K₂ : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ (X : ℝ) * 1 + (K₂ : ℝ) := add_le_add (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg X)) le_rfl
      _ = (X : ℝ) + (K₂ : ℝ) := by rw [mul_one]
  have hbad_card : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤
      (X : ℝ) / (2 : ℝ) ^ K₂ + (γ / 4) * ((X : ℝ) + (K₂ : ℝ)) := by
    have hnat1 : ((Finset.Icc 1 X).filter (fun n => ¬ P n)).card ≤
        X / 2 ^ K₂ + ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).filter (fun N => ¬ P (2 ^ v * N))).card := by
      calc _ ≤ ((Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n)).card +
              ((Finset.range K₂).biUnion (fun v =>
                ((oddIcc (X / 2 ^ v)).filter (fun N => ¬ P (2 ^ v * N))).image (fun N => 2 ^ v * N))).card :=
            le_trans (Finset.card_le_card hsub_tot) (Finset.card_union_le _ _)
        _ ≤ X / 2 ^ K₂ + ∑ v ∈ Finset.range K₂,
              (((oddIcc (X / 2 ^ v)).filter (fun N => ¬ P (2 ^ v * N))).image (fun N => 2 ^ v * N)).card :=
            Nat.add_le_add htail_card Finset.card_biUnion_le
        _ ≤ X / 2 ^ K₂ + ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).filter (fun N => ¬ P (2 ^ v * N))).card :=
            Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_image_le) _
    have hR1 : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤
        ((X / 2 ^ K₂ : ℕ) : ℝ) + ∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).filter (fun N => ¬ P (2 ^ v * N))).card : ℝ) := by
      exact_mod_cast hnat1
    have hdiv_le : ((X / 2 ^ K₂ : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K₂ := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X (2 ^ K₂)
    have hsum_sh : ∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).filter (fun N => ¬ P (2 ^ v * N))).card : ℝ) ≤
        (γ / 4) * ((X : ℝ) + (K₂ : ℝ)) := by
      calc _ ≤ ∑ v ∈ Finset.range K₂, (γ / 4) * ((oddIcc (X / 2 ^ v)).card : ℝ) := Finset.sum_le_sum hshell_card
        _ = (γ / 4) * ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (γ / 4) * ((X : ℝ) + (K₂ : ℝ)) := mul_le_mul_of_nonneg_left hodd_sum (by positivity)
    linarith only [hR1, hdiv_le, hsum_sh]
  have hbad_div : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) / (X : ℝ) ≤ γ := by
    have h1 : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) / (X : ℝ) ≤
        1 / (2 : ℝ) ^ K₂ + (γ / 4) + (γ / 4) * ((K₂ : ℝ) / (X : ℝ)) := by
      have hle := div_le_div_of_nonneg_right hbad_card (le_of_lt hX_pos)
      have heq : ((X : ℝ) / (2 : ℝ) ^ K₂ + γ / 4 * ((X : ℝ) + (K₂ : ℝ))) / (X : ℝ) =
          1 / (2 : ℝ) ^ K₂ + (γ / 4) + (γ / 4) * ((K₂ : ℝ) / (X : ℝ)) := by
        field_simp [ne_of_gt hX_pos, (by positivity : (2 : ℝ) ^ K₂ ≠ 0)]; ring
      linarith only [hle, heq]
    have h2 : 1 / (2 : ℝ) ^ K₂ ≤ γ / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      have := (div_le_iff₀ hγ).mp h2K₂_ge; linarith only [this]
    have h3 : (K₂ : ℝ) / (X : ℝ) ≤ 1 := by
      have hK_le_X : (K₂ : ℝ) ≤ (X : ℝ) := by
        have hK1 : (K₂ : ℝ) ≤ (2 : ℝ) ^ K₂ := by exact_mod_cast (le_of_lt Nat.lt_two_pow_self)
        have hY1 : 2 ^ K₂ ≤ X := by
          have := le_trans (le_max_left _ _) hX
          have hYm : 1 ≤ Y_max := by dsimp only [Y_max]; omega
          nlinarith
        exact le_trans hK1 (by exact_mod_cast hY1)
      exact (div_le_one hX_pos).mpr hK_le_X
    nlinarith only [h1, h2, h3, hγ]
  have hcompl_all : (((Finset.Icc 1 X).filter P).card : ℝ) +
      (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) = (X : ℝ) := by
    have hunion : (Finset.Icc 1 X).filter P ∪ (Finset.Icc 1 X).filter (fun n => ¬ P n) = Finset.Icc 1 X := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : P n <;> simp [h]
    have hdisj : Disjoint ((Finset.Icc 1 X).filter P) ((Finset.Icc 1 X).filter (fun n => ¬ P n)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    have hcard : ((Finset.Icc 1 X).filter P).card + ((Finset.Icc 1 X).filter (fun n => ¬ P n)).card = X := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]; simp
    exact_mod_cast hcard
  have hgood_div : (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) =
      1 - (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) / (X : ℝ) := by
    rw [eq_sub_iff_add_eq, ← add_div, hcompl_all, div_self (ne_of_gt hX_pos)]
  have hcard_eq : ((Finset.Icc 1 X).filter P).card =
      ((Finset.Icc 1 X).filter (fun n : ℕ =>
        let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
        let b := ⌊c * Real.log (n : ℝ)⌋₊
        (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * syrChungScale j ≤ |syrDrift i n|) ∧
        (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |syrDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * syrChungScale j) ∧
        |syrChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε)).card :=
    congrArg Finset.card (by ext n; simp only [Finset.mem_filter, P])
  rw [← hcard_eq]
  linarith only [hgood_div, hbad_div]

/-- **Theorem 3.6 (`syracuse_chung_lil_natDensityOne`) — Natural Density `1` Syracuse (`S^k`) Chung's Other LIL**:
For EVERY `c > 0` (covering `0 < c < 1 / log(4/3)` — `4.82×` past Terras) and EVERY `ε > 0`,
the set of `n ∈ ℕ` satisfying Chung's Other LIL (`π / √8`) for Syracuse `S^k` at exact scale
`(√2 * log 2) * √(j / log log j)` on `[⌊(log n)^(1/4)⌋₊, ⌊c log n⌋₊]` has natural density `1`. -/
theorem syracuse_chung_lil_natDensityOne {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
      let b := ⌊c * Real.log (n : ℝ)⌋₊
      (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * syrChungScale j ≤ |syrDrift i n|) ∧
      (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |syrDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * syrChungScale j) ∧
      |syrChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε) := by
  refine hasNatDensityOne_of_Icc_tail_ch (fun {_} hγ => ?_)
  rcases syracuse_chung_lil_Icc hc hε hγ with ⟨X₀, hX₀⟩
  exact ⟨X₀, fun hX => ⟨_, hX₀ hX⟩⟩

end StandardAndSyracuseChungLIL

/-! ## §4. Master Twin-LIL Envelope Dichotomy (`√2` vs `π / √8`) in Natural Density `1` -/

section TwinLILEnvelopeDichotomy

open scoped Classical

private theorem hasNatDensityOne_and_ch {P Q : ℕ → Prop}
    (hP : HasNatDensityOne P) (hQ : HasNatDensityOne Q) :
    HasNatDensityOne (fun n => P n ∧ Q n) := by
  rw [hasNatDensityOne_iff_tendsto_one] at hP hQ ⊢
  rw [Metric.tendsto_atTop] at hP hQ ⊢
  intro ε hε
  rcases hP (ε / 2) (by positivity) with ⟨N₁, hN₁⟩
  rcases hQ (ε / 2) (by positivity) with ⟨N₂, hN₂⟩
  refine ⟨max 1 (max N₁ N₂), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hp0 := (abs_lt.mp (by simpa [Real.dist_eq] using hN₁ N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)))).1
  have hq0 := (abs_lt.mp (by simpa [Real.dist_eq] using hN₂ N (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)))).1
  have hP_card : (@Finset.filter _ P (Classical.decPred P) (Finset.Icc 1 N)).card =
      ((Finset.Icc 1 N).filter P).card := congrArg Finset.card (by ext n; simp only [Finset.mem_filter])
  have hQ_card : (@Finset.filter _ Q (Classical.decPred Q) (Finset.Icc 1 N)).card =
      ((Finset.Icc 1 N).filter Q).card := congrArg Finset.card (by ext n; simp only [Finset.mem_filter])
  have hPQ_card : (@Finset.filter _ (fun n => P n ∧ Q n) (Classical.decPred _) (Finset.Icc 1 N)).card =
      ((Finset.Icc 1 N).filter (fun n => P n ∧ Q n)).card := congrArg Finset.card (by ext n; simp only [Finset.mem_filter])
  rw [hP_card] at hp0
  rw [hQ_card] at hq0
  have hcard_ge : ((Finset.Icc 1 N).filter P).card + ((Finset.Icc 1 N).filter Q).card ≤
      N + ((Finset.Icc 1 N).filter (fun n => P n ∧ Q n)).card := by
    have h1 := Finset.card_union_add_card_inter ((Finset.Icc 1 N).filter P) ((Finset.Icc 1 N).filter Q)
    have hunion : ((Finset.Icc 1 N).filter P ∪ (Finset.Icc 1 N).filter Q).card ≤ N := by
      have hsub : (Finset.Icc 1 N).filter P ∪ (Finset.Icc 1 N).filter Q ⊆ Finset.Icc 1 N :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hinter : (Finset.Icc 1 N).filter P ∩ (Finset.Icc 1 N).filter Q =
        (Finset.Icc 1 N).filter (fun n => P n ∧ Q n) := by
      ext n; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
    rw [hinter] at h1; omega
  have hcard_le : ((Finset.Icc 1 N).filter (fun n => P n ∧ Q n)).card ≤ N :=
    le_trans (Finset.card_filter_le _ _) (by simp)
  have hgeR : (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) +
      (((Finset.Icc 1 N).filter Q).card : ℝ) / (N : ℝ) - 1 ≤
      (((Finset.Icc 1 N).filter (fun n => P n ∧ Q n)).card : ℝ) / (N : ℝ) := by
    have hR : (((Finset.Icc 1 N).filter P).card : ℝ) + (((Finset.Icc 1 N).filter Q).card : ℝ) ≤
        (N : ℝ) + (((Finset.Icc 1 N).filter (fun n => P n ∧ Q n)).card : ℝ) := by exact_mod_cast hcard_ge
    have hdiv := div_le_div_of_nonneg_right hR (le_of_lt hN_pos)
    rw [add_div, add_div, div_self (ne_of_gt hN_pos)] at hdiv
    linarith only [hdiv]
  have hleR : (((Finset.Icc 1 N).filter (fun n => P n ∧ Q n)).card : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]; exact_mod_cast hcard_le
  rw [hPQ_card, Real.dist_eq, abs_lt]
  constructor <;> linarith only [hp0, hq0, hgeR, hleR, hε]

/-- **Theorem 4.1 (`collatz_all_three_chung_lil_natDensityOne`) — Simultaneous All-Three-Systems Chung's Other LIL (`π / √8`)**:
For EVERY `c_S, c_T, c_C > 0` (covering the full `4.82×`-past-Terras horizons `0 < c_S < 1 / log(4/3)`,
`0 < c_T < 2 / log(4/3)`, `0 < c_C < 3 / log(4/3)`) and EVERY `ε > 0`, a SINGLE natural-density-`1`
set of `n ∈ ℕ` simultaneously satisfies Chung's Other LIL (`π / √8`) across:
1. **Syracuse `S^k`** at scale `(√2 log 2) √(j / log log j)`,
2. **Compressed Collatz `T^k`** at scale `(log 3 / 2) √(j / log log j)`, and
3. **Standard Collatz `C^k`** at scale `(√2 log 6 / (3 √3)) √(j / log log j)`. -/
theorem collatz_all_three_chung_lil_natDensityOne {c_S c_T c_C ε : ℝ}
    (hcS : 0 < c_S) (hcT : 0 < c_T) (hcC : 0 < c_C) (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
      let bS := ⌊c_S * Real.log (n : ℝ)⌋₊
      let bT := ⌊c_T * Real.log (n : ℝ)⌋₊
      let bC := ⌊c_C * Real.log (n : ℝ)⌋₊
      ((∀ j ∈ Finset.Icc a bS, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * syrChungScale j ≤ |syrDrift i n|) ∧
       (∃ j ∈ Finset.Icc a bS, ∀ i ≤ j, |syrDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * syrChungScale j) ∧
       |syrChungMin a bS n - Real.pi / Real.sqrt 8| ≤ ε) ∧
      ((∀ j ∈ Finset.Icc a bT, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * compChungScale j ≤ |compDrift i n|) ∧
       (∃ j ∈ Finset.Icc a bT, ∀ i ≤ j, |compDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * compChungScale j) ∧
       |compChungMin a bT n - Real.pi / Real.sqrt 8| ≤ ε) ∧
      ((∀ k ∈ Finset.Icc a bC, ∃ s ≤ k, (Real.pi / Real.sqrt 8 - ε) * collatzChungScale k ≤ |collatzDrift s n|) ∧
       (∃ k ∈ Finset.Icc a bC, ∀ s ≤ k, |collatzDrift s n| ≤ (Real.pi / Real.sqrt 8 + ε) * collatzChungScale k) ∧
       |collatzChungMin a bC n - Real.pi / Real.sqrt 8| ≤ ε)) :=
  hasNatDensityOne_and_ch (syracuse_chung_lil_natDensityOne hcS hε)
    (hasNatDensityOne_and_ch (compressed_chung_lil_natDensityOne hcT hε)
      (standard_chung_lil_natDensityOne hcC hε))

/-- **Theorem 4.2 (`collatz_twin_lil_envelope_dichotomy_natDensityOne`) — Master Twin-LIL Envelope Dichotomy (`√2` vs `π / √8`)**:
For EVERY `0 < c < 1 / log(4/3)` (`4.82×` past Terras) and EVERY `ε > 0`, on a SINGLE natural-density-`1`
set of ALL `n ∈ ℕ`, Collatz orbits SIMULTANEOUSLY satisfy BOTH twin laws of the iterated logarithm:
1. **Khintchine–Kolmogorov Upper LIL Peak (`√2` envelope + both `+1` & `-1` oscillations)** from `Collatz.CollatzLIL`:
   - `∀ j ∈ [a_n, b_n], |log(S^j(stripTwos n)) - log n + j log(4/3)| ≤ (1 + ε) (√2 log 2) √(2 j log log j)`,
   - `∃ j₁ ∈ [a_n, b_n]` attaining `+(1 - ε) (√2 log 2) √(2 j₁ log log j₁)`,
   - `∃ j₂ ∈ [a_n, b_n]` attaining `-(1 - ε) (√2 log 2) √(2 j₂ log log j₂)`;
2. **Chung (1948) Lower Small-Ball Trough (`π / √8`)** across ALL THREE Collatz systems (`S^k`, `T^k`, `C^k`):
   - Syracuse `S^k` on `[a_n, b_n]` at scale `(√2 log 2) √(j / log log j)`,
   - Compressed `T^k` on `[a_n, b_n]` at scale `(log 3 / 2) √(j / log log j)`,
   - Standard `C^k` on `[a_n, b_n]` at scale `(√2 log 6 / (3 √3)) √(j / log log j)`. -/
theorem collatz_twin_lil_envelope_dichotomy_natDensityOne {c ε : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
      let b := ⌊c * Real.log (n : ℝ)⌋₊
      -- (1) Upper LIL peak (`√2`) & two-sided oscillation (`+1` and `-1`) for Syracuse `S^k`:
      ((∀ j ∈ Finset.Icc a b,
          |Real.log (syracuseIter j (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤
            (1 + ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j : ℝ) * Real.log (Real.log (j : ℝ))))) ∧
       (∃ j₁ ∈ Finset.Icc a b,
          (1 - ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j₁ : ℝ) * Real.log (Real.log (j₁ : ℝ)))) ≤
            Real.log (syracuseIter j₁ (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j₁ : ℝ) * Real.log (4 / 3 : ℝ)) ∧
       (∃ j₂ ∈ Finset.Icc a b,
          (1 - ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j₂ : ℝ) * Real.log (Real.log (j₂ : ℝ)))) ≤
            -(Real.log (syracuseIter j₂ (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j₂ : ℝ) * Real.log (4 / 3 : ℝ)))) ∧
      -- (2) Lower Chung small-ball trough (`π / √8`) for Syracuse `S^k`, Compressed `T^k`, and Standard `C^k`:
      (((∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * syrChungScale j ≤ |syrDrift i n|) ∧
        (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |syrDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * syrChungScale j) ∧
        |syrChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε) ∧
       ((∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * compChungScale j ≤ |compDrift i n|) ∧
        (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |compDrift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * compChungScale j) ∧
        |compChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε) ∧
       ((∀ k ∈ Finset.Icc a b, ∃ s ≤ k, (Real.pi / Real.sqrt 8 - ε) * collatzChungScale k ≤ |collatzDrift s n|) ∧
        (∃ k ∈ Finset.Icc a b, ∀ s ≤ k, |collatzDrift s n| ≤ (Real.pi / Real.sqrt 8 + ε) * collatzChungScale k) ∧
        |collatzChungMin a b n - Real.pi / Real.sqrt 8| ≤ ε))) :=
  hasNatDensityOne_and_ch
    (collatz_syracuse_lil_oscillation_natDensityOne hc0 hc1 hε)
    (collatz_all_three_chung_lil_natDensityOne hc0 hc0 hc0 hε)

end TwinLILEnvelopeDichotomy

end

end
