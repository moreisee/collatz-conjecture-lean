module

public import Collatz.TaoProp114
public import Collatz.TaoSumCondMixing
public import Collatz.TaoNaturalDensityCore

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Weak-`L²` Pushforward Engine for Quantitative Collatz Natural Density

This module establishes the unified quantitative engine powering both Upgrade A
(superpolynomial natural-density savings `O_{ε, A}(X / (log X)^A)` for every `n^ε`)
and Upgrade B (sharp polynomial coupling `upperNatDensity E ≤ C_ε * (upperLogDensity E)^(1/2 - ε)`
and `upperNatDensity E_{N₀} ≤ C_ε * (log N₀)^(-1/10 + ε)`), using purely finite sums over
`Finset` and strictly standard Lean foundations:

1. **`C`-Free Total Sum-Conditioned Mixing (`sum_osc3_syrSumWeight_superpoly`)**:
   Working directly on the unnormalized weights `W_{n, S} = syrSumWeight n S` (never dividing
   by `syrSumProb n S`), we prove that for every `A : ℕ` there exists `C_tot(A) > 0`
   (independent of `C`, `L`, `m`, `n`) such that
   `∑ S ∈ Finset.range L, osc3 m n h (syrSumWeight n S) ≤ C_tot(A) * m^(-A)` for all `1 ≤ m ≤ n`.
2. **Elementary Weak-`L²` (`L^∞ + L¹`) Decomposition (`syrSumWeight_weakL2_decomp`) & `Q_m ≤ 528 m^4`**:
   Using the exact rational expectation `𝔼[3^r * 2^(-S_r)] = 1` (since `∑_{a ≥ 1} 4^(-a) = 1/3`),
   Markov's inequality, and stopping-time prefix–suffix splitting with `TaoProp114.syrIntOffset_injective`,
   we decompose `syrSumWeight m S₂ = W_good S₂ + W_bad S₂` for any `Λ ≥ 1` with:
   - Pointwise `L^∞` bulk: `∑_{S₂ < L} W_good S₂ Z ≤ 4 * m^2 * Λ / 3^m`;
   - Total `L¹` spike tail: `∑_{S₂ < L} ∑_Z W_bad S₂ Z ≤ 2 * m / Λ`.
   An immediate 10-line dyadic-shell corollary proves `syrMeasure_L2_poly_bound`:
   `3^m * ∑ Z : ZMod (3^m), (syrMeasure m Z)^2 ≤ 528 * m^4` for all `m ≥ 1`.
3. **Master Two-Predicate Weak-`L²` Pushforward (`syr_pushforward_dyadic_weakL2_bound`) &
   `1 / √n`-Weighted Scale-Overlap Lemma (`syr_scale_average_inv_sqrt_le_logRatio`)**:
   Eliminates both the `3^m` coarse loss and the `e^(2 C^2)` normalization loss simultaneously.
-/

@[expose] public section

/-!
## 1. `C`-Free Total Sum-Conditioned Fine-Scale Mixing
-/

section TotalSumCondMixing

open scoped Classical

private theorem pow_sixteen_div_27_le_rpow_neg (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((16 / 27 : ℝ) ^ n) ≤ C * (n : ℝ) ^ (-(A : ℝ)) := by
  set c : ℝ := Real.log (27 / 16 : ℝ)
  have hc_pos : 0 < c := Real.log_pos (by norm_num)
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  refine ⟨((A : ℝ) / c) ^ A, by positivity, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstep : (c / (A : ℝ)) * (n : ℝ) ≤ Real.exp ((c / (A : ℝ)) * (n : ℝ)) := by
    have h := Real.add_one_le_exp ((c / (A : ℝ)) * (n : ℝ))
    linarith
  have hpow : ((c / (A : ℝ)) * (n : ℝ)) ^ A ≤ (Real.exp ((c / (A : ℝ)) * (n : ℝ))) ^ A :=
    pow_le_pow_left₀ (by positivity) hstep A
  have hexp_eq : (Real.exp ((c / (A : ℝ)) * (n : ℝ))) ^ A = (27 / 16 : ℝ) ^ n := by
    rw [← Real.exp_nat_mul]
    have harg : (A : ℝ) * ((c / (A : ℝ)) * (n : ℝ)) = (n : ℝ) * c := by
      field_simp [ne_of_gt hA_pos]
    rw [harg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hexp_eq, mul_pow] at hpow
  have hinv_eq : (16 / 27 : ℝ) ^ n = ((27 / 16 : ℝ) ^ n)⁻¹ := by
    rw [← inv_pow, inv_div]
  have hrpow_eq : (n : ℝ) ^ (-(A : ℝ)) = ((n : ℝ) ^ A)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hn_pos), Real.rpow_natCast]
  rw [hinv_eq, hrpow_eq]
  have hca_pos : 0 < (c / (A : ℝ)) ^ A := by positivity
  have hmul_pos : 0 < (c / (A : ℝ)) ^ A * (n : ℝ) ^ A := by positivity
  have h27_pos : 0 < (27 / 16 : ℝ) ^ n := by positivity
  have hinv_le : ((27 / 16 : ℝ) ^ n)⁻¹ ≤ ((c / (A : ℝ)) ^ A * (n : ℝ) ^ A)⁻¹ :=
    (inv_le_inv₀ h27_pos hmul_pos).mpr hpow
  have hrhs_eq : ((c / (A : ℝ)) ^ A * (n : ℝ) ^ A)⁻¹ = ((A : ℝ) / c) ^ A * ((n : ℝ) ^ A)⁻¹ := by
    rw [mul_inv, ← inv_pow, inv_div]
  rwa [hrhs_eq] at hinv_le

private theorem sum_osc3_syrSumWeight_le_two {m n : ℕ} (h : m ≤ n) (L : ℕ) :
    ∑ S ∈ Finset.range L, osc3 m n h (syrSumWeight n S) ≤ 2 := by
  have hterm : ∀ S : ℕ, osc3 m n h (syrSumWeight n S) ≤ 2 * syrSumProb n S := by
    intro S
    refine le_trans (osc3_le_two_mul_l1 h (syrSumWeight n S)) ?_
    have habs : ∑ Y : ZMod (3 ^ n), |syrSumWeight n S Y| = syrSumProb n S := by
      rw [← sum_syrSumWeight_eq_syrSumProb n S]
      exact Finset.sum_congr rfl fun Y _ => abs_of_nonneg (syrSumWeight_nonneg n S Y)
    rw [habs]
  calc
    ∑ S ∈ Finset.range L, osc3 m n h (syrSumWeight n S)
        ≤ ∑ S ∈ Finset.range L, 2 * syrSumProb n S := Finset.sum_le_sum fun S _ => hterm S
    _ = 2 * ∑ S ∈ Finset.range L, syrSumProb n S := by rw [← Finset.mul_sum]
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (sum_syrSumProb_le_one n L) (by norm_num)
    _ = 2 := mul_one 2

private theorem sum_osc3_syrSumWeight_telescope {m k n : ℕ} (hm : 1 ≤ m)
    (hmk : m ≤ k) (hkn : k ≤ n) (L : ℕ) :
    ∑ S ∈ Finset.range L, osc3 m n (le_trans hmk hkn) (syrSumWeight n S) ≤
      (∑ S ∈ Finset.range L, osc3 k n hkn (syrSumWeight n S)) +
      (∑ S ∈ Finset.range L, osc3 m k hmk (syrSumWeight k S)) := by
  have hk : 1 ≤ k := le_trans hm hmk
  have hstep1 :
      ∑ S ∈ Finset.range L, osc3 m n (le_trans hmk hkn) (syrSumWeight n S) ≤
        (∑ S ∈ Finset.range L, osc3 k n hkn (syrSumWeight n S)) +
        ∑ S ∈ Finset.range L,
          osc3 m k hmk (projPush3 k n hkn (syrSumWeight n S)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun S _ => osc3_telescope_general hmk hkn (syrSumWeight n S)
  have hproj_osc : ∀ S : ℕ,
      osc3 m k hmk (projPush3 k n hkn (syrSumWeight n S)) ≤
        ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - k) (S - S2) * osc3 m k hmk (syrSumWeight k S2) := by
    intro S
    have hfun : projPush3 k n hkn (syrSumWeight n S) =
        fun Z => ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - k) (S - S2) * syrSumWeight k S2 Z :=
      funext fun Z => projThreePow_syrSumWeight hk hkn S Z
    rw [hfun]
    refine le_trans (osc3_sum_le (Finset.range (S + 1)) hmk
      (fun S2 Z => syrSumProb (n - k) (S - S2) * syrSumWeight k S2 Z)) ?_
    apply Finset.sum_le_sum; intro S2 _
    rw [osc3_smul, abs_of_nonneg (syrSumProb_nonneg (n - k) (S - S2))]
  have hswap :
      ∑ S ∈ Finset.range L,
        ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - k) (S - S2) * osc3 m k hmk (syrSumWeight k S2) ≤
      ∑ S2 ∈ Finset.range L, osc3 m k hmk (syrSumWeight k S2) := by
    have hpad : ∀ S ∈ Finset.range L,
        ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - k) (S - S2) * osc3 m k hmk (syrSumWeight k S2) =
        ∑ S2 ∈ Finset.range L,
          if S2 ≤ S then syrSumProb (n - k) (S - S2) * osc3 m k hmk (syrSumWeight k S2) else 0 := by
      intro S hS
      have hSL : S < L := Finset.mem_range.mp hS
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext S2; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    apply Finset.sum_le_sum; intro S2 hS2
    have hS2L : S2 < L := Finset.mem_range.mp hS2
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hprob_sum :
        ∑ S ∈ (Finset.range L).filter (fun S : ℕ => S2 ≤ S), syrSumProb (n - k) (S - S2) ≤ 1 := by
      have hbij :
          ∑ S ∈ (Finset.range L).filter (fun S : ℕ => S2 ≤ S), syrSumProb (n - k) (S - S2) =
          ∑ t ∈ Finset.range (L - S2), syrSumProb (n - k) t := by
        refine Finset.sum_bij (fun S _ => S - S2) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_range] at hS ⊢
          omega
        · intro S₁ hS₁ S₂' hS₂' heq
          simp only [Finset.mem_filter, Finset.mem_range] at hS₁ hS₂'
          omega
        · intro t ht
          have htL : t < L - S2 := Finset.mem_range.mp ht
          refine ⟨t + S2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      rw [hbij]
      exact sum_syrSumProb_le_one (n - k) (L - S2)
    have hosc_nn := osc3_nonneg hmk (syrSumWeight k S2)
    calc
      (∑ S ∈ (Finset.range L).filter (fun S : ℕ => S2 ≤ S), syrSumProb (n - k) (S - S2)) *
          osc3 m k hmk (syrSumWeight k S2)
          ≤ 1 * osc3 m k hmk (syrSumWeight k S2) :=
            mul_le_mul_of_nonneg_right hprob_sum hosc_nn
      _ = osc3 m k hmk (syrSumWeight k S2) := one_mul _
  have hstep2 := le_trans (Finset.sum_le_sum fun S _ => hproj_osc S) hswap
  linarith

private theorem sum_osc3_syrSumWeight_close (A : ℕ) (hA : 1 ≤ A) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ m n L : ℕ, 1 ≤ m → (h : m ≤ n) → 9 * n ≤ 10 * m →
        ∑ S ∈ Finset.range L, osc3 m n h (syrSumWeight n S) ≤ C₀ * (m : ℝ) ^ (-(A : ℝ)) := by
  obtain ⟨CA1, hCA1_pos, hclose⟩ := osc3_syrSumWeight_close_regime (A + 1)
  obtain ⟨Cexp, hCexp_pos, hexp⟩ := pow_sixteen_div_27_le_rpow_neg A hA
  refine ⟨4 * CA1 + 2 * Cexp, by positivity, fun m n L hm hmn h9n => ?_⟩
  have hn1 : 1 ≤ n := le_trans hm hmn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L) (fun S : ℕ => S < 4 * n)]
  have hlo :
      ∑ S ∈ (Finset.range L).filter (fun S : ℕ => S < 4 * n), osc3 m n hmn (syrSumWeight n S) ≤
        4 * CA1 * (n : ℝ) ^ (-(A : ℝ)) := by
    have hcard : ((Finset.range L).filter (fun S : ℕ => S < 4 * n)).card ≤ 4 * n := by
      have hsub : (Finset.range L).filter (fun S : ℕ => S < 4 * n) ⊆ Finset.range (4 * n) := by
        intro S hS; exact Finset.mem_range.mpr (Finset.mem_filter.mp hS).2
      simpa using Finset.card_le_card hsub
    have hsum_le :
        ∑ S ∈ (Finset.range L).filter (fun S : ℕ => S < 4 * n), osc3 m n hmn (syrSumWeight n S) ≤
          ∑ _S ∈ (Finset.range L).filter (fun S : ℕ => S < 4 * n),
            CA1 * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun S _ => hclose m n S hm hmn h9n
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hcardR : (((Finset.range L).filter (fun S : ℕ => S < 4 * n)).card : ℝ) ≤ 4 * (n : ℝ) := by
      exact_mod_cast hcard
    have hmul : (n : ℝ) * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) = (n : ℝ) ^ (-(A : ℝ)) := by
      rw [show (n : ℝ) * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) =
            (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hn_pos]
      congr 1; push_cast; ring
    calc
      ∑ S ∈ (Finset.range L).filter (fun S : ℕ => S < 4 * n), osc3 m n hmn (syrSumWeight n S)
          ≤ (((Finset.range L).filter (fun S : ℕ => S < 4 * n)).card : ℝ) *
              (CA1 * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) := hsum_le
      _ ≤ (4 * (n : ℝ)) * (CA1 * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = 4 * CA1 * ((n : ℝ) * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) := by ring
      _ = 4 * CA1 * (n : ℝ) ^ (-(A : ℝ)) := by rw [hmul]
  have hhi :
      ∑ S ∈ (Finset.range L).filter (fun S : ℕ => ¬ S < 4 * n), osc3 m n hmn (syrSumWeight n S) ≤
        2 * Cexp * (n : ℝ) ^ (-(A : ℝ)) := by
    have h1 :
        ∑ S ∈ (Finset.range L).filter (fun S : ℕ => ¬ S < 4 * n), osc3 m n hmn (syrSumWeight n S) ≤
          ∑ S ∈ (Finset.range L).filter (fun S : ℕ => ¬ S < 4 * n), 2 * syrSumProb n S := by
      apply Finset.sum_le_sum; intro S _
      refine le_trans (osc3_le_two_mul_l1 hmn (syrSumWeight n S)) ?_
      have habs : ∑ Y : ZMod (3 ^ n), |syrSumWeight n S Y| = syrSumProb n S := by
        rw [← sum_syrSumWeight_eq_syrSumProb n S]
        exact Finset.sum_congr rfl fun Y _ => abs_of_nonneg (syrSumWeight_nonneg n S Y)
      rw [habs]
    rw [← Finset.mul_sum] at h1
    have hsub : (Finset.range L).filter (fun S : ℕ => ¬ S < 4 * n) ⊆ Finset.Icc (4 * n) L := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hS ⊢
      omega
    have htail := syrSumProb_tail_four_mul hn1 L
    have hsum_tail :
        ∑ S ∈ (Finset.range L).filter (fun S : ℕ => ¬ S < 4 * n), syrSumProb n S ≤
          (16 / 27 : ℝ) ^ n :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => syrSumProb_nonneg n _) htail
    have hpow := hexp n hn1
    have h2 : 2 * ∑ S ∈ (Finset.range L).filter (fun S : ℕ => ¬ S < 4 * n), syrSumProb n S ≤
        2 * (Cexp * (n : ℝ) ^ (-(A : ℝ))) :=
      mul_le_mul_of_nonneg_left (le_trans hsum_tail hpow) (by norm_num)
    linarith
  have hn_le_m : (n : ℝ) ^ (-(A : ℝ)) ≤ (m : ℝ) ^ (-(A : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast hmn)
      (by linarith [Nat.cast_nonneg (α := ℝ) A])
  have hcomb : (4 * CA1 + 2 * Cexp) * (n : ℝ) ^ (-(A : ℝ)) ≤
      (4 * CA1 + 2 * Cexp) * (m : ℝ) ^ (-(A : ℝ)) :=
    mul_le_mul_of_nonneg_left hn_le_m (by positivity)
  linarith

/-- **Theorem 1.1 (`C`-Free Total Sum-Conditioned Mixing)**:
for every `A : ℕ`, there exists `C_tot(A) > 0` (independent of `C`, `L`, `m`, `n`) such that
for ALL `1 ≤ m ≤ n` and ALL `L : ℕ`,
`∑ S ∈ Finset.range L, osc3 m n h (syrSumWeight n S) ≤ C_tot(A) * m ^ (-A)`. -/
theorem sum_osc3_syrSumWeight_superpoly (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ m n L : ℕ, 1 ≤ m → (h : m ≤ n) →
        ∑ S ∈ Finset.range L, osc3 m n h (syrSumWeight n S) ≤ C * (m : ℝ) ^ (-(A : ℝ)) := by
  cases A with
  | zero =>
    refine ⟨2, by norm_num, fun m n L hm hmn => ?_⟩
    simpa using sum_osc3_syrSumWeight_le_two hmn L
  | succ A' =>
    set A := A' + 1
    have hA : 1 ≤ A := Nat.succ_pos A'
    obtain ⟨C₀, hC₀_pos, hclose⟩ := sum_osc3_syrSumWeight_close A hA
    let r : ℝ := (18 / 19 : ℝ) ^ A
    have hr_lt1 : r < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
    let C₁ : ℝ := C₀ / (1 - r)
    have hC₁_pos : 0 < C₁ := div_pos hC₀_pos h1r_pos
    have hC₀_le_C₁ : C₀ ≤ C₁ := by
      dsimp only [C₁]
      rw [le_div_iff₀ h1r_pos]
      have hr_pos : 0 < r := pow_pos (by norm_num) A
      nlinarith
    have hge18 : ∀ (d m n L : ℕ), n - m = d → 18 ≤ m → (h : m ≤ n) →
        ∑ S ∈ Finset.range L, osc3 m n h (syrSumWeight n S) ≤ C₁ * (m : ℝ) ^ (-(A : ℝ)) := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro m n L hd hm18 hmn
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        by_cases hcl : 9 * n ≤ 10 * m
        · exact le_trans (hclose m n L (by omega) hmn hcl)
            (mul_le_mul_of_nonneg_right hC₀_le_C₁ (by positivity))
        · let k : ℕ := 10 * m / 9
          have hmk : m ≤ k := by dsimp only [k]; omega
          have hkn : k ≤ n := by dsimp only [k]; omega
          have h9k : 9 * k ≤ 10 * m := by dsimp only [k]; omega
          have h19m : 19 * m ≤ 18 * k := by dsimp only [k]; omega
          have htele := sum_osc3_syrSumWeight_telescope (by omega : 1 ≤ m) hmk hkn L
          have hstep1 := hclose m k L (by omega) hmk h9k
          have hstep2 := ih (n - k) (by omega) k n L rfl (by omega) hkn
          have hk_pow : (k : ℝ) ^ (-(A : ℝ)) ≤ r * (m : ℝ) ^ (-(A : ℝ)) := by
            have hk_ge : (19 / 18 : ℝ) * (m : ℝ) ≤ (k : ℝ) := by
              have hR : (19 * m : ℝ) ≤ (18 * k : ℝ) := by exact_mod_cast h19m
              linarith
            have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hk_ge
              (by linarith [Nat.cast_nonneg (α := ℝ) A] : -(A : ℝ) ≤ 0)
            have hrew : ((19 / 18 : ℝ) * (m : ℝ)) ^ (-(A : ℝ)) = r * (m : ℝ) ^ (-(A : ℝ)) := by
              rw [Real.mul_rpow (by norm_num) (le_of_lt hm_pos), Real.rpow_neg (by norm_num),
                Real.rpow_natCast, ← inv_pow, inv_div]
            rwa [hrew] at h1
          have hcomb : C₀ + C₁ * r = C₁ := by
            dsimp only [C₁]; field_simp [ne_of_gt h1r_pos]; ring
          calc
            ∑ S ∈ Finset.range L, osc3 m n hmn (syrSumWeight n S)
                ≤ (∑ S ∈ Finset.range L, osc3 k n hkn (syrSumWeight n S)) +
                  (∑ S ∈ Finset.range L, osc3 m k hmk (syrSumWeight k S)) := htele
            _ ≤ C₁ * (k : ℝ) ^ (-(A : ℝ)) + C₀ * (m : ℝ) ^ (-(A : ℝ)) := add_le_add hstep2 hstep1
            _ ≤ C₁ * (r * (m : ℝ) ^ (-(A : ℝ))) + C₀ * (m : ℝ) ^ (-(A : ℝ)) :=
                  add_le_add (mul_le_mul_of_nonneg_left hk_pow (le_of_lt hC₁_pos)) le_rfl
            _ = (C₀ + C₁ * r) * (m : ℝ) ^ (-(A : ℝ)) := by ring
            _ = C₁ * (m : ℝ) ^ (-(A : ℝ)) := by rw [hcomb]
    let C_all : ℝ := 2 * ((18 : ℝ) ^ A) + C₁
    refine ⟨C_all, by positivity, fun m n L hm hmn => ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    by_cases hm18 : 18 ≤ m
    · exact le_trans (hge18 (n - m) m n L rfl hm18 hmn)
        (mul_le_mul_of_nonneg_right
          (by dsimp only [C_all]; linarith [show (0 : ℝ) ≤ 2 * ((18 : ℝ) ^ A) by positivity])
          (by positivity))
    · have hm_le18 : m ≤ 18 := by omega
      have h18_pow : (2 : ℝ) ≤ 2 * ((18 : ℝ) ^ A) * (m : ℝ) ^ (-(A : ℝ)) := by
        have hm_le : (m : ℝ) ≤ 18 := by exact_mod_cast hm_le18
        have hpow : (m : ℝ) ^ A ≤ (18 : ℝ) ^ A := pow_le_pow_left₀ (le_of_lt hm_pos) hm_le A
        have hmul : (m : ℝ) ^ (-(A : ℝ)) * (m : ℝ) ^ A = 1 := by
          rw [← Real.rpow_natCast (m : ℝ) A, ← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero]
        have h2' := mul_le_mul_of_nonneg_right (by linarith : 2 * (m : ℝ) ^ A ≤ 2 * (18 : ℝ) ^ A)
          (le_of_lt (Real.rpow_pos_of_pos hm_pos (-(A : ℝ))))
        calc
          (2 : ℝ) = 2 * ((m : ℝ) ^ (-(A : ℝ)) * (m : ℝ) ^ A) := by rw [hmul, mul_one]
          _ = 2 * (m : ℝ) ^ A * (m : ℝ) ^ (-(A : ℝ)) := by ring
          _ ≤ 2 * (18 : ℝ) ^ A * (m : ℝ) ^ (-(A : ℝ)) := h2'
      by_cases hn18 : n < 18
      · have h2 := sum_osc3_syrSumWeight_le_two hmn L
        have hle_all : 2 * ((18 : ℝ) ^ A) ≤ C_all := by dsimp only [C_all]; linarith
        exact le_trans h2 (le_trans h18_pow (mul_le_mul_of_nonneg_right hle_all (by positivity)))
      · have h18_le_n : 18 ≤ n := by omega
        have htele := sum_osc3_syrSumWeight_telescope hm hm_le18 h18_le_n L
        have hpart1 := sum_osc3_syrSumWeight_le_two hm_le18 L
        have hpart2 := hge18 (n - 18) 18 n L rfl le_rfl h18_le_n
        have h18_mono : (18 : ℝ) ^ (-(A : ℝ)) ≤ (m : ℝ) ^ (-(A : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast hm_le18)
            (by linarith [Nat.cast_nonneg (α := ℝ) A])
        have hpart2' : ∑ S ∈ Finset.range L, osc3 18 n h18_le_n (syrSumWeight n S) ≤
            C₁ * (m : ℝ) ^ (-(A : ℝ)) :=
          le_trans hpart2 (mul_le_mul_of_nonneg_left h18_mono (le_of_lt hC₁_pos))
        dsimp only [C_all]
        linarith

end TotalSumCondMixing

/-!
## 2. Elementary Weak-`L²` (`L^∞ + L¹`) Decomposition of `syrSumWeight` & `Q_m ≤ 528 m^4`
-/

/-- Normalized Syracuse offset ratio `Z_d(u) = ∑_{r < d} 3^r * 2^(-S_{r+1}(u))`.
Satisfies `syrIntOffset (u + 1) = 2^(|u|) * syrOffsetRatio u` and `𝔼[Z_d] ≤ d / 3`. -/
noncomputable def syrOffsetRatio {d P : ℕ} (u : Fin d → Fin P) : ℝ :=
  ∑ r : Fin d, ((3 ^ r.val : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 (r.val + 1))

section WeakL2Decomp

open scoped Classical

private theorem syrIntOffset_eq_pow_mul_syrOffsetRatio {d P : ℕ} (u : Fin d → Fin P) :
    ((syrIntOffset (fun i => (u i).val + 1) : ℕ) : ℝ) =
      (2 : ℝ) ^ (tupleSliceSum u 0 d) * syrOffsetRatio u := by
  unfold syrIntOffset syrOffsetRatio
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hs_eq :
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val ≤ r.val), ((u i).val + 1) =
        tupleSliceSum u 0 (r.val + 1) := by
    unfold tupleSliceSum
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have htot_eq : ∑ i : Fin d, ((u i).val + 1) = tupleSliceSum u 0 d :=
    (tupleSliceSum_zero_self u).symm
  have hs_le : tupleSliceSum u 0 (r.val + 1) ≤ tupleSliceSum u 0 d := by
    unfold tupleSliceSum
    apply Finset.sum_le_sum_of_subset
    intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, lt_of_lt_of_le hi.2 (Nat.succ_le_of_lt r.isLt)⟩
  rw [hs_eq, htot_eq, Nat.cast_mul]
  have h2cast : ((2 ^ (tupleSliceSum u 0 d - tupleSliceSum u 0 (r.val + 1)) : ℕ) : ℝ) =
      (2 : ℝ) ^ (tupleSliceSum u 0 d - tupleSliceSum u 0 (r.val + 1)) := by push_cast; rfl
  rw [h2cast]
  have hpow : (2 : ℝ) ^ (tupleSliceSum u 0 d) * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 (r.val + 1)) =
      (2 : ℝ) ^ (tupleSliceSum u 0 d - tupleSliceSum u 0 (r.val + 1)) := by
    have hadd : tupleSliceSum u 0 d =
        (tupleSliceSum u 0 d - tupleSliceSum u 0 (r.val + 1)) + tupleSliceSum u 0 (r.val + 1) :=
      (Nat.sub_add_cancel hs_le).symm
    conv_lhs => rw [hadd, pow_add, mul_assoc, ← mul_pow]
    norm_num
  calc
    ((3 ^ r.val : ℕ) : ℝ) * (2 : ℝ) ^ (tupleSliceSum u 0 d - tupleSliceSum u 0 (r.val + 1))
        = ((3 ^ r.val : ℕ) : ℝ) *
            ((2 : ℝ) ^ (tupleSliceSum u 0 d) * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 (r.val + 1))) := by
          rw [hpow]
    _ = (2 : ℝ) ^ (tupleSliceSum u 0 d) *
          (((3 ^ r.val : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 (r.val + 1))) := by ring

private theorem sum_geomTupleWeight_mul_two_pow_neg_slice_le {m P k : ℕ} (hk : k ≤ m) :
    ∑ u : Fin m → Fin P, geomTupleWeight u * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 k) ≤
      (1 / 3 : ℝ) ^ k := by
  let f : Fin m → Fin P → ℝ := fun i a =>
    if i.val < k then (1 / 4 : ℝ) ^ (a.val + 1) else (1 / 2 : ℝ) ^ (a.val + 1)
  have hterm : ∀ u : Fin m → Fin P,
      geomTupleWeight u * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 k) = ∏ i : Fin m, f i (u i) := by
    intro u
    unfold geomTupleWeight tupleSliceSum
    have hprod1 : (1 / 2 : ℝ) ^ (∑ i : Fin m, ((u i).val + 1)) =
        ∏ i : Fin m, (1 / 2 : ℝ) ^ ((u i).val + 1) := Finset.prod_pow_eq_pow_sum _ _ _ |>.symm
    have hprod2 : (1 / 2 : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin m => 0 ≤ i.val ∧ i.val < k),
        ((u i).val + 1)) =
        ∏ i : Fin m, (if i.val < k then (1 / 2 : ℝ) ^ ((u i).val + 1) else 1) := by
      rw [← Finset.prod_filter, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, true_and]
    rw [hprod1, hprod2, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [f]
    split_ifs with hi
    · rw [← mul_pow]; norm_num
    · rw [mul_one]
  simp_rw [hterm]
  rw [← Fintype.prod_sum f]
  have hsum_i : ∀ i : Fin m,
      ∑ a : Fin P, f i a ≤ if i.val < k then (1 / 3 : ℝ) else 1 := by
    intro i
    dsimp only [f]
    split_ifs with hi
    · have h := sum_geom_fin_le P (q := 1 / 4) (by norm_num) (by norm_num)
      have heq : (1 / 4 : ℝ) / (1 - 1 / 4 : ℝ) = 1 / 3 := by norm_num
      linarith
    · have h := sum_geom_fin_le P (q := 1 / 2) (by norm_num) (by norm_num)
      have heq : (1 / 2 : ℝ) / (1 - 1 / 2 : ℝ) = 1 := by norm_num
      linarith
  have hprod_le :
      ∏ i : Fin m, (∑ a : Fin P, f i a) ≤
        ∏ i : Fin m, (if i.val < k then (1 / 3 : ℝ) else 1) := by
    have haux : ∀ s : Finset (Fin m),
        ∏ i ∈ s, (∑ a : Fin P, f i a) ≤ ∏ i ∈ s, (if i.val < k then (1 / 3 : ℝ) else 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        have hnn1 : 0 ≤ ∑ a : Fin P, f i a :=
          Finset.sum_nonneg fun a _ => by dsimp only [f]; split_ifs <;> positivity
        have hnn2 : 0 ≤ ∏ j ∈ s, (∑ a : Fin P, f j a) :=
          Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun a _ => by dsimp only [f]; split_ifs <;> positivity
        have hnn3 : 0 ≤ (if i.val < k then (1 / 3 : ℝ) else 1) := by split_ifs <;> norm_num
        exact mul_le_mul (hsum_i i) ih hnn2 hnn3
    exact haux Finset.univ
  refine le_trans hprod_le (le_of_eq ?_)
  rw [← Finset.prod_filter, Finset.prod_const]
  congr 1
  have hcard : (Finset.univ.filter (fun i : Fin m => i.val < k)).card = k := by
    conv_rhs => rw [← Finset.card_range k]
    refine Finset.card_bij (fun (i : Fin m) _ => i.val) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ heq; exact Fin.ext heq
    · intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      exact ⟨⟨j, lt_of_lt_of_le hjk hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
  exact hcard

private theorem sum_geomTupleWeight_mul_syrOffsetRatio_le (m P : ℕ) :
    ∑ u : Fin m → Fin P, geomTupleWeight u * syrOffsetRatio u ≤ (m : ℝ) / 3 := by
  have hswap :
      ∑ u : Fin m → Fin P, geomTupleWeight u * syrOffsetRatio u =
        ∑ r : Fin m, ((3 ^ r.val : ℕ) : ℝ) *
          ∑ u : Fin m → Fin P, geomTupleWeight u * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 (r.val + 1)) := by
    unfold syrOffsetRatio
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro u _; ring
  rw [hswap]
  calc
    ∑ r : Fin m, ((3 ^ r.val : ℕ) : ℝ) *
        ∑ u : Fin m → Fin P, geomTupleWeight u * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 (r.val + 1))
        ≤ ∑ r : Fin m, ((3 ^ r.val : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (r.val + 1) := by
          apply Finset.sum_le_sum; intro r _
          exact mul_le_mul_of_nonneg_left
            (sum_geomTupleWeight_mul_two_pow_neg_slice_le (Nat.succ_le_of_lt r.isLt)) (by positivity)
    _ = ∑ _r : Fin m, (1 / 3 : ℝ) := by
          apply Finset.sum_congr rfl; intro r _
          rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, ← mul_assoc, ← mul_pow]
          norm_num
    _ = (m : ℝ) / 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

private theorem sum_geomTupleWeight_bad_le {m P : ℕ} (hm : 1 ≤ m) {Λ : ℝ}
    (hΛ1 : 1 ≤ Λ) :
    let T : ℝ := (m : ℝ) * (Real.log 3 / Real.log 2) - Real.log Λ / Real.log 2
    ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin P =>
        ¬ (syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))),
      geomTupleWeight u ≤ 2 * (m : ℝ) / Λ := by
  intro T
  have hΛ_pos : 0 < Λ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2T_eq : Real.exp (-(T * Real.log 2)) = Λ / ((3 ^ m : ℕ) : ℝ) := by
    have harg : -(T * Real.log 2) = Real.log Λ - (m : ℝ) * Real.log 3 := by
      dsimp only [T]
      field_simp [ne_of_gt hlog2_pos]
      ring
    rw [harg, Real.exp_sub, Real.exp_log hΛ_pos, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Nat.cast_pow, Nat.cast_ofNat]
  have hpt : ∀ u ∈ Finset.univ.filter (fun u : Fin m → Fin P =>
      ¬ (syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))),
      geomTupleWeight u ≤
        (2 / Λ) * (geomTupleWeight u * syrOffsetRatio u) +
        (1 / Λ) * (((3 ^ m : ℕ) : ℝ) * (geomTupleWeight u * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 m))) := by
    intro u hu
    have hbad := (Finset.mem_filter.mp hu).2
    have hw_nn : 0 ≤ geomTupleWeight u := geomTupleWeight_nonneg u
    have hZ_nn : 0 ≤ syrOffsetRatio u := by
      unfold syrOffsetRatio; exact Finset.sum_nonneg fun _ _ => by positivity
    have h1_nn : 0 ≤ (2 / Λ) * (geomTupleWeight u * syrOffsetRatio u) := by positivity
    have h2_nn : 0 ≤ (1 / Λ) * (((3 ^ m : ℕ) : ℝ) *
        (geomTupleWeight u * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 m))) := by positivity
    rw [not_and_or, not_lt, not_lt] at hbad
    rcases hbad with hZ | hS
    · have hmul : 1 ≤ (2 / Λ) * syrOffsetRatio u := by
        rw [div_mul_eq_mul_div, one_le_div hΛ_pos]; linarith
      have := mul_le_mul_of_nonneg_left hmul hw_nn
      linarith [show (2 / Λ) * (geomTupleWeight u * syrOffsetRatio u) =
        geomTupleWeight u * ((2 / Λ) * syrOffsetRatio u) by ring]
    · have hpow_ge : Λ / ((3 ^ m : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ (tupleSliceSum u 0 m) := by
        have hrew : (1 / 2 : ℝ) ^ (tupleSliceSum u 0 m) =
            Real.exp (-(((tupleSliceSum u 0 m : ℕ) : ℝ) * Real.log 2)) := by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
        rw [hrew, ← h2T_eq]
        exact Real.exp_le_exp.mpr (by nlinarith only [hS, hlog2_pos])
      have hmul : 1 ≤ (1 / Λ) * (((3 ^ m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 m)) := by
        have h3pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by positivity
        have h1 : Λ ≤ ((3 ^ m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 m) := by
          have := (div_le_iff₀ h3pos).mp hpow_ge
          linarith
        rw [one_div, inv_mul_eq_div, one_le_div hΛ_pos]
        exact h1
      have := mul_le_mul_of_nonneg_left hmul hw_nn
      linarith [show (1 / Λ) * (((3 ^ m : ℕ) : ℝ) *
          (geomTupleWeight u * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 m))) =
        geomTupleWeight u * ((1 / Λ) * (((3 ^ m : ℕ) : ℝ) *
          (1 / 2 : ℝ) ^ (tupleSliceSum u 0 m))) by ring]
  have hsum1 :
      ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin P =>
          ¬ (syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))),
        geomTupleWeight u ≤
      ∑ u : Fin m → Fin P,
        ((2 / Λ) * (geomTupleWeight u * syrOffsetRatio u) +
         (1 / Λ) * (((3 ^ m : ℕ) : ℝ) * (geomTupleWeight u * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 m)))) := by
    refine le_trans (Finset.sum_le_sum hpt) ?_
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro u _ _
    have hw_nn := geomTupleWeight_nonneg u
    have hZ_nn : 0 ≤ syrOffsetRatio u := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
  have hZ_bound := sum_geomTupleWeight_mul_syrOffsetRatio_le m P
  have hS_bound := sum_geomTupleWeight_mul_two_pow_neg_slice_le (m := m) (P := P) (k := m) le_rfl
  have h3S : ((3 ^ m : ℕ) : ℝ) *
      ∑ u : Fin m → Fin P, geomTupleWeight u * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 m) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hS_bound (by positivity : (0 : ℝ) ≤ ((3 ^ m : ℕ) : ℝ))
    have h2 : ((3 ^ m : ℕ) : ℝ) * (1 / 3 : ℝ) ^ m = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
    linarith
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m : (2 / Λ) * ((m : ℝ) / 3) + (1 / Λ) * 1 ≤ 2 * (m : ℝ) / Λ := by
    have h1 : (2 / Λ) * ((m : ℝ) / 3) + (1 / Λ) * 1 = (2 * (m : ℝ) / 3 + 1) / Λ := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hΛ_pos)
  have hstepA : (2 / Λ) * ∑ u : Fin m → Fin P, geomTupleWeight u * syrOffsetRatio u ≤
      (2 / Λ) * ((m : ℝ) / 3) :=
    mul_le_mul_of_nonneg_left hZ_bound (by positivity)
  have hstepB : (1 / Λ) * (((3 ^ m : ℕ) : ℝ) *
      ∑ u : Fin m → Fin P, geomTupleWeight u * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 m)) ≤
      (1 / Λ) * 1 :=
    mul_le_mul_of_nonneg_left h3S (by positivity)
  linarith

/-- Exact 3-way algebraic splitting of `syrPrefixMod m u` at pivot index `k < m` into
`(u_pre : Fin k → Fin P, a_k : Fin P, u_suf : Fin (m - k - 1) → Fin P)`. -/
private theorem syrPrefixMod_split_pivot {m P k : ℕ} (hk : k < m)
    (u : Fin m → Fin P) :
    let u_pre : Fin k → Fin P := fun i => u ⟨i.val, lt_trans i.isLt hk⟩
    let a_k : Fin P := u ⟨k, hk⟩
    let u_suf : Fin (m - k - 1) → Fin P := fun j => u ⟨k + 1 + j.val, by omega⟩
    syrPrefixMod m u =
      syrPrefixMod m u_pre +
        (3 : ZMod (3 ^ m)) ^ k * inv2ModThreePow m ^ (tupleSliceSum u_pre 0 k + (a_k.val + 1)) *
          (1 + 3 * syrPrefixMod m u_suf) := by
  intro u_pre a_k u_suf
  unfold syrPrefixMod
  have hpre_slice : ∀ j : ℕ, j ≤ k → tupleSliceSum u 0 j = tupleSliceSum u_pre 0 j := by
    intro j hj
    unfold tupleSliceSum
    symm
    refine Finset.sum_bij (fun (i : Fin k) _ => (⟨i.val, lt_trans i.isLt hk⟩ : Fin m)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro a _ b _ heq; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r.val, lt_of_lt_of_le hr.2 hj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext rfl⟩
  have hkp1_slice : tupleSliceSum u 0 (k + 1) = tupleSliceSum u_pre 0 k + (a_k.val + 1) := by
    rw [tupleSliceSum_succ_right u hk, hpre_slice k le_rfl]
  have hsuf_slice : ∀ j : ℕ, j ≤ m - k - 1 →
      tupleSliceSum u 0 (k + 1 + j) =
        tupleSliceSum u_pre 0 k + (a_k.val + 1) + tupleSliceSum u_suf 0 j := by
    intro j hj
    rw [← tupleSliceSum_add u (Nat.zero_le (k + 1)) (by omega : k + 1 ≤ k + 1 + j), hkp1_slice]
    congr 1
    unfold tupleSliceSum
    symm
    refine Finset.sum_bij (fun (i : Fin (m - k - 1)) _ => (⟨k + 1 + i.val, by omega⟩ : Fin m))
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    · intro a _ b _ heq
      have hv := congrArg (Fin.val : Fin m → ℕ) heq
      dsimp only at hv; exact Fin.ext (by omega)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r.val - (k + 1), by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
  -- Split `∑ r : Fin m` into `r < k`, `r = k`, and `k < r`.
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m)) (fun r => r.val < k)]
  have hleft :
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < k),
          (3 : ZMod (3 ^ m)) ^ r.val * inv2ModThreePow m ^ tupleSliceSum u 0 (r.val + 1) =
      ∑ r : Fin k, (3 : ZMod (3 ^ m)) ^ r.val * inv2ModThreePow m ^ tupleSliceSum u_pre 0 (r.val + 1) := by
    symm
    refine Finset.sum_bij (fun (i : Fin k) _ => (⟨i.val, lt_trans i.isLt hk⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
    · intro a _ b _ heq; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
    · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; dsimp only; rw [hpre_slice (i.val + 1) (Nat.succ_le_of_lt i.isLt)]
  rw [hleft]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun r : Fin m => ¬ r.val < k)) (fun r => r.val = k)]
  have hmid :
      ∑ r ∈ (Finset.univ.filter (fun r : Fin m => ¬ r.val < k)).filter (fun r => r.val = k),
          (3 : ZMod (3 ^ m)) ^ r.val * inv2ModThreePow m ^ tupleSliceSum u 0 (r.val + 1) =
      (3 : ZMod (3 ^ m)) ^ k * inv2ModThreePow m ^ (tupleSliceSum u_pre 0 k + (a_k.val + 1)) := by
    have hsing : (Finset.univ.filter (fun r : Fin m => ¬ r.val < k)).filter (fun r => r.val = k) =
        {⟨k, hk⟩} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hsing, Finset.sum_singleton, hkp1_slice]
  have hright :
      ∑ r ∈ (Finset.univ.filter (fun r : Fin m => ¬ r.val < k)).filter (fun r => ¬ r.val = k),
          (3 : ZMod (3 ^ m)) ^ r.val * inv2ModThreePow m ^ tupleSliceSum u 0 (r.val + 1) =
      (3 : ZMod (3 ^ m)) ^ k * inv2ModThreePow m ^ (tupleSliceSum u_pre 0 k + (a_k.val + 1)) *
        (3 * ∑ j : Fin (m - k - 1),
          (3 : ZMod (3 ^ m)) ^ j.val * inv2ModThreePow m ^ tupleSliceSum u_suf 0 (j.val + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun (j : Fin (m - k - 1)) _ => (⟨k + 1 + j.val, by omega⟩ : Fin m))
      ?_ ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro a _ b _ heq
      have hv := congrArg (Fin.val : Fin m → ℕ) heq
      dsimp only at hv; exact Fin.ext (by omega)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r.val - (k + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro j _
      dsimp only
      have hidx : k + 1 + j.val + 1 = k + 1 + (j.val + 1) := by omega
      rw [hidx, hsuf_slice (j.val + 1) (by omega), pow_add]
      have h3pow : (3 : ZMod (3 ^ m)) ^ (k + 1 + j.val) =
          (3 : ZMod (3 ^ m)) ^ k * 3 * (3 : ZMod (3 ^ m)) ^ j.val := by
        rw [pow_add, pow_add, pow_one]
      rw [h3pow]
      ring
  rw [hmid, hright]
  ring

private theorem sum_inv_two_pow_tail_le (P s : ℕ) :
    ∑ a ∈ (Finset.univ : Finset (Fin P)).filter (fun a : Fin P => s ≤ a.val),
      (1 / 2 : ℝ) ^ (a.val + 1) ≤ (1 / 2 : ℝ) ^ s := by
  have h1 :
      ∑ a ∈ (Finset.univ : Finset (Fin P)).filter (fun a : Fin P => s ≤ a.val),
        (1 / 2 : ℝ) ^ (a.val + 1) =
      (1 / 2 : ℝ) ^ s *
        ∑ a ∈ (Finset.univ : Finset (Fin P)).filter (fun a : Fin P => s ≤ a.val),
          (1 / 2 : ℝ) ^ (a.val - s + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a ha
    have hsa : s ≤ a.val := (Finset.mem_filter.mp ha).2
    rw [← pow_add]; congr 1; omega
  rw [h1]
  have h2 :
      ∑ a ∈ (Finset.univ : Finset (Fin P)).filter (fun a : Fin P => s ≤ a.val),
        (1 / 2 : ℝ) ^ (a.val - s + 1) ≤
      ∑ b : Fin P, (1 / 2 : ℝ) ^ (b.val + 1) := by
    have hinj :
        ∑ a ∈ (Finset.univ : Finset (Fin P)).filter (fun a : Fin P => s ≤ a.val),
          (1 / 2 : ℝ) ^ (a.val - s + 1) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin P => b.val + s < P),
          (1 / 2 : ℝ) ^ (b.val + 1) := by
      refine Finset.sum_bij (fun a ha => ⟨a.val - s, by omega⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        have hsa : s ≤ a.val := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1' : s ≤ a₁.val := (Finset.mem_filter.mp ha₁).2
        have h2' : s ≤ a₂.val := (Finset.mem_filter.mp ha₂).2
        have hv := congrArg Fin.val heq
        dsimp only at hv; exact Fin.ext (by omega)
      · intro b hb
        have hlt : b.val + s < P := (Finset.mem_filter.mp hb).2
        exact ⟨⟨b.val + s, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩
    rw [hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have hgeom := sum_geom_fin_le P (q := 1 / 2) (by norm_num) (by norm_num)
  have hle1 : ∑ b : Fin P, (1 / 2 : ℝ) ^ (b.val + 1) ≤ 1 := by
    have heq : (1 / 2 : ℝ) / (1 - 1 / 2 : ℝ) = 1 := by norm_num
    linarith
  calc
    (1 / 2 : ℝ) ^ s * ∑ a ∈ (Finset.univ : Finset (Fin P)).filter (fun a : Fin P => s ≤ a.val),
        (1 / 2 : ℝ) ^ (a.val - s + 1)
        ≤ (1 / 2 : ℝ) ^ s * 1 := mul_le_mul_of_nonneg_left (le_trans h2 hle1) (by positivity)
    _ = (1 / 2 : ℝ) ^ s := mul_one _

private theorem sum_geomTupleWeight_good_le {m P : ℕ} (hm : 1 ≤ m) {Λ : ℝ}
    (hΛ1 : 1 ≤ Λ) (hΛ_lt : Λ < ((3 ^ m : ℕ) : ℝ)) (Z : ZMod (3 ^ m)) :
    let T : ℝ := (m : ℝ) * (Real.log 3 / Real.log 2) - Real.log Λ / Real.log 2
    ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin P =>
        syrPrefixMod m u = Z ∧ syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ)),
      geomTupleWeight u ≤ 4 * (m : ℝ) ^ 2 * Λ / ((3 ^ m : ℕ) : ℝ) := by
  intro T
  have hΛ_pos : 0 < Λ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by positivity
  have hT_pos : 0 < T := by
    dsimp only [T]
    have hlog_lt : Real.log Λ < Real.log ((3 ^ m : ℕ) : ℝ) := Real.log_lt_log hΛ_pos hΛ_lt
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_lt
    have h1 : Real.log Λ / Real.log 2 < (m : ℝ) * (Real.log 3 / Real.log 2) := by
      rw [← mul_div_assoc]
      exact div_lt_div_of_pos_right hlog_lt hlog2_pos
    linarith
  have hT_lt_2m : T < 2 * (m : ℝ) := by
    have h32 := log_three_div_log_two_lt
    have hlog_nn : 0 ≤ Real.log Λ := Real.log_nonneg hΛ1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    dsimp only [T]
    have h1 : (m : ℝ) * (Real.log 3 / Real.log 2) < 2 * (m : ℝ) := by nlinarith only [h32, hm_pos]
    have h2 : 0 ≤ Real.log Λ / Real.log 2 := div_nonneg hlog_nn (le_of_lt hlog2_pos)
    linarith
  set KT : ℕ := ⌊T⌋₊
  have hKT_le_T : (KT : ℝ) ≤ T := Nat.floor_le (le_of_lt hT_pos)
  have hT_lt_KT1 : T < (KT : ℝ) + 1 := Nat.lt_floor_add_one T
  have hKT1_le_2m : ((KT + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have hnat : KT < 2 * m := by
      have hR : (KT : ℝ) < ((2 * m : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hR
    exact_mod_cast (by omega : KT + 1 ≤ 2 * m)
  have h2T_eq : Real.exp (T * Real.log 2) = ((3 ^ m : ℕ) : ℝ) / Λ := by
    have harg : T * Real.log 2 = (m : ℝ) * Real.log 3 - Real.log Λ := by
      dsimp only [T]; field_simp [ne_of_gt hlog2_pos]
    rw [harg, Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log hΛ_pos,
      Nat.cast_pow, Nat.cast_ofNat]
  have h2KT_inv : (1 / 2 : ℝ) ^ KT ≤ 2 * Λ / ((3 ^ m : ℕ) : ℝ) := by
    have hlhs : (1 / 2 : ℝ) ^ KT = Real.exp (-((KT : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
    have hrhs : 2 * Λ / ((3 ^ m : ℕ) : ℝ) = Real.exp (Real.log 2 - T * Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num), h2T_eq, div_div_eq_mul_div]
    rw [hlhs, hrhs]
    exact Real.exp_le_exp.mpr (by nlinarith only [hT_lt_KT1, hlog2_pos])
  -- Partition `Good_Z` by the unique first stopping index `k < m` with `S_k ≤ T < S_{k+1}`.
  let GoodZ : Finset (Fin m → Fin P) :=
    Finset.univ.filter (fun u : Fin m → Fin P =>
      syrPrefixMod m u = Z ∧ syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))
  let sliceK (k : ℕ) : Finset (Fin m → Fin P) :=
    GoodZ.filter (fun u =>
      ((tupleSliceSum u 0 k : ℕ) : ℝ) ≤ T ∧ T < ((tupleSliceSum u 0 (k + 1) : ℕ) : ℝ))
  have hpart_k :
      ∑ u ∈ GoodZ, geomTupleWeight u ≤ ∑ k ∈ Finset.range m, ∑ u ∈ sliceK k, geomTupleWeight u := by
    have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) sliceK := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u h1 h2
      have hb1 := (Finset.mem_filter.mp h1).2
      have hb2 := (Finset.mem_filter.mp h2).2
      have hmono : ∀ a b : ℕ, a ≤ b → tupleSliceSum u 0 a ≤ tupleSliceSum u 0 b := by
        intro a b hab
        unfold tupleSliceSum
        apply Finset.sum_le_sum_of_subset
        intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((tupleSliceSum u 0 (k₁ + 1) : ℕ) : ℝ) ≤ ((tupleSliceSum u 0 k₂ : ℕ) : ℝ) :=
          Nat.cast_le.mpr (hmono (k₁ + 1) k₂ (by omega))
        linarith [hb1.2, hb2.1]
      · have hle : ((tupleSliceSum u 0 (k₂ + 1) : ℕ) : ℝ) ≤ ((tupleSliceSum u 0 k₁ : ℕ) : ℝ) :=
          Nat.cast_le.mpr (hmono (k₂ + 1) k₁ (by omega))
        linarith [hb2.2, hb1.1]
    rw [← Finset.sum_biUnion hdisj]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun u _ _ => geomTupleWeight_nonneg u)
    intro u hu
    have hTm : T < ((tupleSliceSum u 0 m : ℕ) : ℝ) := (Finset.mem_filter.mp hu).2.2.2
    have hex : ∃ j : ℕ, T < ((tupleSliceSum u 0 j : ℕ) : ℝ) := ⟨m, hTm⟩
    set j₀ := Nat.find hex
    have hj₀_spec : T < ((tupleSliceSum u 0 j₀ : ℕ) : ℝ) := Nat.find_spec hex
    have hj₀_le : j₀ ≤ m := Nat.find_min' hex hTm
    have hj₀_pos : 1 ≤ j₀ := by
      by_contra h0
      have hj0 : j₀ = 0 := by omega
      rw [hj0, tupleSliceSum_zero_zero] at hj₀_spec
      simp only [Nat.cast_zero] at hj₀_spec
      linarith
    set k := j₀ - 1
    have hk_lt : k < m := by omega
    have hk_succ : k + 1 = j₀ := Nat.sub_add_cancel hj₀_pos
    have hk_leT : ((tupleSliceSum u 0 k : ℕ) : ℝ) ≤ T := by
      have hmin := Nat.find_min hex (show k < j₀ by omega)
      linarith
    rw [Finset.mem_biUnion]
    exact ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨hu, hk_leT, hk_succ.symm ▸ hj₀_spec⟩⟩
  -- Bound each fixed `k ∈ Finset.range m` by `(KT + 1) * (1/2)^KT`.
  have hk_bound : ∀ k ∈ Finset.range m,
      ∑ u ∈ sliceK k, geomTupleWeight u ≤ ((KT + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ KT := by
    intro k hk_mem
    have hk : k < m := Finset.mem_range.mp hk_mem
    let eSplit : (Fin m → Fin P) ≃
        (Fin k → Fin P) × Fin P × (Fin (m - k - 1) → Fin P) :=
      { toFun := fun u =>
          (fun i => u ⟨i.val, lt_trans i.isLt hk⟩,
           u ⟨k, hk⟩,
           fun j => u ⟨k + 1 + j.val, by omega⟩)
        invFun := fun p r =>
          if h1 : r.val < k then p.1 ⟨r.val, h1⟩
          else if h2 : r.val = k then p.2.1
          else p.2.2 ⟨r.val - (k + 1), by omega⟩
        left_inv := fun u => by
          funext r
          by_cases h1 : r.val < k
          · simp only [h1, ↓reduceDIte]
          · by_cases h2 : r.val = k
            · simp only [h1, ↓reduceDIte]
              simp only [h2, ↓reduceDIte]
              exact congrArg u (Fin.ext h2.symm)
            · simp only [h1, h2, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp only; omega)
        right_inv := fun ⟨u1, ak, u2⟩ => by
          apply Prod.ext
          · funext i; simp only [i.isLt, ↓reduceDIte]
          · apply Prod.ext
            · simp only [lt_irrefl, ↓reduceDIte]
            · funext j
              have h1 : ¬ (k + 1 + j.val < k) := by omega
              have h2 : ¬ (k + 1 + j.val = k) := by omega
              simp only [h1, h2, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp only; omega) }
    have hwt_split : ∀ u : Fin m → Fin P,
        geomTupleWeight u =
          (1 / 2 : ℝ) ^ (tupleSliceSum (eSplit u).1 0 k) *
          (1 / 2 : ℝ) ^ ((eSplit u).2.1.val + 1) *
          geomTupleWeight (eSplit u).2.2 := by
      intro u
      unfold geomTupleWeight
      rw [tupleSliceSum_zero_self (eSplit u).1, ← pow_add, ← pow_add]
      congr 1
      have hpart1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
        (fun r => r.val < k) (fun r => ((u r).val + 1))).symm
      rw [hpart1]
      have hleft :
          ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < k), ((u r).val + 1) =
            ∑ i : Fin k, (((eSplit u).1 i).val + 1) := by
        symm
        refine Finset.sum_bij (fun (i : Fin k) _ => (⟨i.val, lt_trans i.isLt hk⟩ : Fin m))
          ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
        · intro a _ b _ heq; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
        · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      rw [hleft, ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun r : Fin m => ¬ r.val < k)) (fun r => r.val = k)]
      have hmid :
          ∑ r ∈ (Finset.univ.filter (fun r : Fin m => ¬ r.val < k)).filter (fun r => r.val = k),
              ((u r).val + 1) = (eSplit u).2.1.val + 1 := by
        have hsing : (Finset.univ.filter (fun r : Fin m => ¬ r.val < k)).filter (fun r => r.val = k) =
            {⟨k, hk⟩} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hsing, Finset.sum_singleton]; rfl
      have hright :
          ∑ r ∈ (Finset.univ.filter (fun r : Fin m => ¬ r.val < k)).filter (fun r => ¬ r.val = k),
              ((u r).val + 1) = ∑ j : Fin (m - k - 1), (((eSplit u).2.2 j).val + 1) := by
        symm
        refine Finset.sum_bij (fun (j : Fin (m - k - 1)) _ => (⟨k + 1 + j.val, by omega⟩ : Fin m))
          ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro a _ b _ heq
          have hv := congrArg (Fin.val : Fin m → ℕ) heq
          dsimp only at hv; exact Fin.ext (by omega)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨⟨r.val - (k + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
      rw [hmid, hright]; ring
    have hpre_slice_eq : ∀ (u : Fin m → Fin P) (j : ℕ), j ≤ k →
        tupleSliceSum u 0 j = tupleSliceSum (eSplit u).1 0 j := by
      intro u j hj
      unfold tupleSliceSum
      symm
      refine Finset.sum_bij (fun (i : Fin k) _ => (⟨i.val, lt_trans i.isLt hk⟩ : Fin m))
        ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro a _ b _ heq; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨⟨r.val, lt_of_lt_of_le hr.2 hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
          Fin.ext rfl⟩
    have hZ_pre_le : ∀ u : Fin m → Fin P, syrOffsetRatio (eSplit u).1 ≤ syrOffsetRatio u := by
      intro u
      unfold syrOffsetRatio
      have hsub :
          ∑ r : Fin k, ((3 ^ r.val : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (tupleSliceSum (eSplit u).1 0 (r.val + 1)) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < k),
            ((3 ^ r.val : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (tupleSliceSum u 0 (r.val + 1)) := by
        refine Finset.sum_bij (fun (i : Fin k) _ => (⟨i.val, lt_trans i.isLt hk⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
        · intro a _ b _ heq; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
        · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _; dsimp only; rw [hpre_slice_eq u (i.val + 1) (Nat.succ_le_of_lt i.isLt)]
      rw [hsub]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    -- Map `sliceK k` via `eSplit` and sum over `(l, ak, u_suf, u_pre)`.
    let goodPre (l : ℕ) (ak : Fin P) (u_suf : Fin (m - k - 1) → Fin P) : Finset (Fin k → Fin P) :=
      Finset.univ.filter (fun u_pre : Fin k → Fin P =>
        tupleSliceSum u_pre 0 k = l ∧
        syrOffsetRatio u_pre < Λ / 2 ∧
        syrPrefixMod m u_pre +
          (3 : ZMod (3 ^ m)) ^ k * inv2ModThreePow m ^ (l + (ak.val + 1)) *
            (1 + 3 * syrPrefixMod m u_suf) = Z)
    have hcard_pre_le1 : ∀ l ∈ Finset.range (KT + 1), ∀ ak : Fin P,
        ∀ u_suf : Fin (m - k - 1) → Fin P, (goodPre l ak u_suf).card ≤ 1 := by
      intro l hl ak u_suf
      have hl_le_KT : l ≤ KT := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [Finset.card_le_one]
      intro u₁ hu₁ u₂ hu₂
      have h1 := (Finset.mem_filter.mp hu₁).2
      have h2 := (Finset.mem_filter.mp hu₂).2
      have hmod_eq : syrPrefixMod m u₁ = syrPrefixMod m u₂ :=
        add_right_cancel (h1.2.2.trans h2.2.2.symm)
      have hlt_3m : ∀ u_pre : Fin k → Fin P,
          tupleSliceSum u_pre 0 k = l → syrOffsetRatio u_pre < Λ / 2 →
          syrIntOffset (fun i => (u_pre i).val + 1) < 3 ^ m := by
        intro u_pre hsum hrat
        have hcast : ((syrIntOffset (fun i => (u_pre i).val + 1) : ℕ) : ℝ) < ((3 ^ m : ℕ) : ℝ) := by
          rw [syrIntOffset_eq_pow_mul_syrOffsetRatio, hsum]
          have h2l_le : (2 : ℝ) ^ l ≤ ((3 ^ m : ℕ) : ℝ) / Λ := by
            rw [← h2T_eq]
            have h2l_exp : (2 : ℝ) ^ l = Real.exp ((l : ℝ) * Real.log 2) := by
              rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
            rw [h2l_exp]
            apply Real.exp_le_exp.mpr
            have hlR : (l : ℝ) ≤ T := le_trans (Nat.cast_le.mpr hl_le_KT) hKT_le_T
            exact mul_le_mul_of_nonneg_right hlR (le_of_lt hlog2_pos)
          have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
          calc
            (2 : ℝ) ^ l * syrOffsetRatio u_pre
                < (2 : ℝ) ^ l * (Λ / 2) := mul_lt_mul_of_pos_left hrat h2l_pos
            _ ≤ (((3 ^ m : ℕ) : ℝ) / Λ) * (Λ / 2) :=
                  mul_le_mul_of_nonneg_right h2l_le (by positivity)
            _ = ((3 ^ m : ℕ) : ℝ) / 2 := by field_simp [ne_of_gt hΛ_pos]
            _ < ((3 ^ m : ℕ) : ℝ) := by linarith
        exact_mod_cast hcast
      have hlt₁ := hlt_3m u₁ h1.1 h1.2.1
      have hlt₂ := hlt_3m u₂ h2.1 h2.2.1
      have hcast_eq :
          ((syrIntOffset (fun i => (u₁ i).val + 1) : ℕ) : ZMod (3 ^ m)) =
            ((syrIntOffset (fun i => (u₂ i).val + 1) : ℕ) : ZMod (3 ^ m)) := by
        rw [syrIntOffset_cast_eq, syrIntOffset_cast_eq, h1.1, h2.1, hmod_eq]
      have hoff_eq : syrIntOffset (fun i => (u₁ i).val + 1) =
          syrIntOffset (fun i => (u₂ i).val + 1) := by
        have hmod_nat := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast_eq
        rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod_nat
      have hsum_eq : ∑ i : Fin k, ((u₁ i).val + 1) = ∑ i : Fin k, ((u₂ i).val + 1) := by
        rw [← tupleSliceSum_zero_self u₁, ← tupleSliceSum_zero_self u₂, h1.1, h2.1]
      have hfun := syrIntOffset_injective (fun _ => by omega) (fun _ => by omega) hsum_eq hoff_eq
      funext i
      have hi := congrFun hfun i
      exact Fin.ext (by omega)
    -- Bound `∑ u ∈ sliceK k` by summing over `l ∈ range (KT + 1)`, `ak ≥ KT - l`, `u_suf`, `u_pre`.
    let bigSum : ℝ :=
      ∑ l ∈ Finset.range (KT + 1),
        ∑ ak ∈ (Finset.univ : Finset (Fin P)).filter (fun a : Fin P => KT - l ≤ a.val),
          ∑ u_suf : Fin (m - k - 1) → Fin P,
            ∑ _u_pre ∈ goodPre l ak u_suf,
              (1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ (ak.val + 1) * geomTupleWeight u_suf
    have hle_big : ∑ u ∈ sliceK k, geomTupleWeight u ≤ bigSum := by
      let Sbig : Finset (ℕ × Fin P × (Fin (m - k - 1) → Fin P) × (Fin k → Fin P)) :=
        (Finset.range (KT + 1)).biUnion fun l =>
          ((Finset.univ : Finset (Fin P)).filter (fun a : Fin P => KT - l ≤ a.val)).biUnion fun ak =>
            (Finset.univ : Finset (Fin (m - k - 1) → Fin P)).biUnion fun u_suf =>
              (goodPre l ak u_suf).image fun u_pre => (l, ak, u_suf, u_pre)
      have hbig_eq : bigSum =
          ∑ x ∈ Sbig, (1 / 2 : ℝ) ^ x.1 * (1 / 2 : ℝ) ^ (x.2.1.val + 1) * geomTupleWeight x.2.2.1 := by
        dsimp only [Sbig, bigSum]
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl; intro l _
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro ak _
            rw [Finset.sum_biUnion]
            · apply Finset.sum_congr rfl; intro u_suf _
              rw [Finset.sum_image]
              intro a _ b _ heq
              exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2
            · intro s₁ _ s₂ _ hne
              rw [Function.onFun, Finset.disjoint_left]
              intro x hx1 hx2
              rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
              exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1.symm
          · intro a₁ _ a₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_biUnion.mp hx1 with ⟨_, _, hx1'⟩
            rcases Finset.mem_image.mp hx1' with ⟨_, _, rfl⟩
            rcases Finset.mem_biUnion.mp hx2 with ⟨_, _, hx2'⟩
            rcases Finset.mem_image.mp hx2' with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
        · intro l₁ _ l₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_biUnion.mp hx1 with ⟨_, _, hx1'⟩
          rcases Finset.mem_biUnion.mp hx1' with ⟨_, _, hx1''⟩
          rcases Finset.mem_image.mp hx1'' with ⟨_, _, rfl⟩
          rcases Finset.mem_biUnion.mp hx2 with ⟨_, _, hx2'⟩
          rcases Finset.mem_biUnion.mp hx2' with ⟨_, _, hx2''⟩
          rcases Finset.mem_image.mp hx2'' with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      rw [hbig_eq]
      let f_inj : (Fin m → Fin P) → ℕ × Fin P × (Fin (m - k - 1) → Fin P) × (Fin k → Fin P) :=
        fun u => (tupleSliceSum (eSplit u).1 0 k, (eSplit u).2.1, (eSplit u).2.2, (eSplit u).1)
      have himg_sub : (sliceK k).image f_inj ⊆ Sbig := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        have hslice := Finset.mem_filter.mp hu
        have hgood := (Finset.mem_filter.mp hslice.1).2
        have hSk_le : ((tupleSliceSum (eSplit u).1 0 k : ℕ) : ℝ) ≤ T := by
          rw [← hpre_slice_eq u k le_rfl]; exact hslice.2.1
        have hl_le : tupleSliceSum (eSplit u).1 0 k ≤ KT := Nat.le_floor hSk_le
        have hSk1_gt : T < ((tupleSliceSum (eSplit u).1 0 k + ((eSplit u).2.1.val + 1) : ℕ) : ℝ) := by
          have h1 := hslice.2.2
          rw [tupleSliceSum_succ_right u hk, hpre_slice_eq u k le_rfl] at h1
          exact h1
        have hak_ge : KT - tupleSliceSum (eSplit u).1 0 k ≤ (eSplit u).2.1.val := by
          have hlt : (KT : ℝ) < ((tupleSliceSum (eSplit u).1 0 k + ((eSplit u).2.1.val + 1) : ℕ) : ℝ) :=
            lt_of_le_of_lt hKT_le_T hSk1_gt
          have hnat : KT < tupleSliceSum (eSplit u).1 0 k + ((eSplit u).2.1.val + 1) := by
            exact_mod_cast hlt
          omega
        have hpre_mem : (eSplit u).1 ∈
            goodPre (tupleSliceSum (eSplit u).1 0 k) (eSplit u).2.1 (eSplit u).2.2 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
            lt_of_le_of_lt (hZ_pre_le u) hgood.2.1, ?_⟩
          have hsp := syrPrefixMod_split_pivot hk u
          change syrPrefixMod m u = syrPrefixMod m (eSplit u).1 +
            (3 : ZMod (3 ^ m)) ^ k * inv2ModThreePow m ^ (tupleSliceSum (eSplit u).1 0 k + ((eSplit u).2.1.val + 1)) *
              (1 + 3 * syrPrefixMod m (eSplit u).2.2) at hsp
          rw [← hsp]
          exact hgood.1
        simp only [Sbig, f_inj, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨tupleSliceSum (eSplit u).1 0 k, by omega, (eSplit u).2.1, hak_ge,
          (eSplit u).2.2, (eSplit u).1, hpre_mem, rfl⟩
      have hinj_f : Set.InjOn f_inj (sliceK k : Set (Fin m → Fin P)) := by
        intro u₁ _ u₂ _ heq
        dsimp only [f_inj] at heq
        have h1 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2
        have h2 := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have h3 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1
        apply eSplit.injective
        exact Prod.ext h1 (Prod.ext h2 h3)
      calc
        ∑ u ∈ sliceK k, geomTupleWeight u
            = ∑ u ∈ sliceK k,
                (1 / 2 : ℝ) ^ (f_inj u).1 * (1 / 2 : ℝ) ^ ((f_inj u).2.1.val + 1) *
                  geomTupleWeight (f_inj u).2.2.1 :=
              Finset.sum_congr rfl fun u _ => hwt_split u
        _ = ∑ x ∈ (sliceK k).image f_inj,
              (1 / 2 : ℝ) ^ x.1 * (1 / 2 : ℝ) ^ (x.2.1.val + 1) * geomTupleWeight x.2.2.1 :=
              (Finset.sum_image
                (f := fun (x : ℕ × Fin P × (Fin (m - k - 1) → Fin P) × (Fin k → Fin P)) =>
                  (1 / 2 : ℝ) ^ x.1 * (1 / 2 : ℝ) ^ (x.2.1.val + 1) * geomTupleWeight x.2.2.1)
                (by intro a ha b hb h; exact hinj_f ha hb h)).symm
        _ ≤ ∑ x ∈ Sbig,
              (1 / 2 : ℝ) ^ x.1 * (1 / 2 : ℝ) ^ (x.2.1.val + 1) * geomTupleWeight x.2.2.1 :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub
                fun x _ _ => mul_nonneg (by positivity) (geomTupleWeight_nonneg _)
    -- Evaluate `bigSum ≤ (KT + 1) * (1/2)^KT`.
    have hbig_le : bigSum ≤ ((KT + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ KT := by
      dsimp only [bigSum]
      have hl_term : ∀ l ∈ Finset.range (KT + 1),
          ∑ ak ∈ (Finset.univ : Finset (Fin P)).filter (fun a : Fin P => KT - l ≤ a.val),
            ∑ u_suf : Fin (m - k - 1) → Fin P,
              ∑ _u_pre ∈ goodPre l ak u_suf,
                (1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ (ak.val + 1) * geomTupleWeight u_suf ≤
          (1 / 2 : ℝ) ^ KT := by
        intro l hl
        have hl_le : l ≤ KT := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hstep1 :
            ∑ ak ∈ (Finset.univ : Finset (Fin P)).filter (fun a : Fin P => KT - l ≤ a.val),
              ∑ u_suf : Fin (m - k - 1) → Fin P,
                ∑ _u_pre ∈ goodPre l ak u_suf,
                  (1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ (ak.val + 1) * geomTupleWeight u_suf ≤
            ∑ ak ∈ (Finset.univ : Finset (Fin P)).filter (fun a : Fin P => KT - l ≤ a.val),
              ∑ u_suf : Fin (m - k - 1) → Fin P,
                (1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ (ak.val + 1) * geomTupleWeight u_suf := by
          apply Finset.sum_le_sum; intro ak _
          apply Finset.sum_le_sum; intro u_suf _
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcR : ((goodPre l ak u_suf).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard_pre_le1 l hl ak u_suf
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ (ak.val + 1) * geomTupleWeight u_suf :=
            mul_nonneg (by positivity) (geomTupleWeight_nonneg _)
          nlinarith only [hcR, hnn]
        have hsuf_le1 : ∑ u_suf : Fin (m - k - 1) → Fin P, geomTupleWeight u_suf ≤ 1 := by
          rw [sum_geomTupleWeight]
          exact pow_le_one₀
            (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := P)])
            (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ P by positivity])
        have hstep2 :
            ∑ ak ∈ (Finset.univ : Finset (Fin P)).filter (fun a : Fin P => KT - l ≤ a.val),
              ∑ u_suf : Fin (m - k - 1) → Fin P,
                (1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ (ak.val + 1) * geomTupleWeight u_suf ≤
            (1 / 2 : ℝ) ^ l *
              ∑ ak ∈ (Finset.univ : Finset (Fin P)).filter (fun a : Fin P => KT - l ≤ a.val),
                (1 / 2 : ℝ) ^ (ak.val + 1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro ak _
          rw [← Finset.mul_sum]
          calc
            (1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ (ak.val + 1) *
                ∑ u_suf : Fin (m - k - 1) → Fin P, geomTupleWeight u_suf
                ≤ (1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ (ak.val + 1) * 1 :=
                  mul_le_mul_of_nonneg_left hsuf_le1 (by positivity)
            _ = (1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ (ak.val + 1) := mul_one _
        have hstep3 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_tail_le P (KT - l))
          (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l)
        rw [← pow_add, Nat.add_sub_of_le hl_le] at hstep3
        exact le_trans hstep1 (le_trans hstep2 hstep3)
      refine le_trans (Finset.sum_le_sum hl_term) ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact le_trans hle_big hbig_le
  -- Combine `hpart_k` and `hk_bound`.
  have hsum_all := le_trans hpart_k (Finset.sum_le_sum hk_bound)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_all
  calc
    ∑ u ∈ GoodZ, geomTupleWeight u
        ≤ (m : ℝ) * (((KT + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ KT) := hsum_all
    _ ≤ (m : ℝ) * ((2 * (m : ℝ)) * (2 * Λ / ((3 ^ m : ℕ) : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
          exact mul_le_mul hKT1_le_2m h2KT_inv (by positivity) (by positivity)
    _ = 4 * (m : ℝ) ^ 2 * Λ / ((3 ^ m : ℕ) : ℝ) := by ring

/-- **Theorem 1.2 (Elementary Weak-`L²` Decomposition of `syrSumWeight`)**:
for every `m ≥ 1`, `L : ℕ`, and `Λ ≥ 1`, `syrSumWeight m` decomposes into nonnegative
`W_good, W_bad : ℕ → ZMod (3^m) → ℝ` satisfying:
- `W_good S₂ Z + W_bad S₂ Z = syrSumWeight m S₂ Z` for all `S₂, Z`;
- Pointwise `L^∞` bulk: `∑ S₂ ∈ Finset.range L, W_good S₂ Z ≤ 4 * m^2 * Λ / 3^m`;
- Total `L¹` spike tail: `∑ S₂ ∈ Finset.range L, ∑ Z, W_bad S₂ Z ≤ 2 * m / Λ`. -/
theorem syrSumWeight_weakL2_decomp {m : ℕ} (hm : 1 ≤ m) (L : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ W_good W_bad : ℕ → ZMod (3 ^ m) → ℝ,
      (∀ S2 Z, 0 ≤ W_good S2 Z) ∧
      (∀ S2 Z, 0 ≤ W_bad S2 Z) ∧
      (∀ S2 Z, syrSumWeight m S2 Z = W_good S2 Z + W_bad S2 Z) ∧
      (∀ Z : ZMod (3 ^ m),
        ∑ S2 ∈ Finset.range L, W_good S2 Z ≤ 4 * (m : ℝ) ^ 2 * Λ / ((3 ^ m : ℕ) : ℝ)) ∧
      (∑ S2 ∈ Finset.range L, ∑ Z : ZMod (3 ^ m), W_bad S2 Z ≤ 2 * (m : ℝ) / Λ) := by
  by_cases hbig : ((3 ^ m : ℕ) : ℝ) ≤ Λ
  · refine ⟨syrSumWeight m, fun _ _ => 0,
      fun S2 Z => syrSumWeight_nonneg m S2 Z, fun _ _ => le_rfl,
      fun _ _ => (add_zero _).symm, fun Z => ?_, by simp; positivity⟩
    have hsum_le1 : ∑ S2 ∈ Finset.range L, syrSumWeight m S2 Z ≤ 1 := by
      have hpt : ∀ S2 : ℕ, syrSumWeight m S2 Z ≤ syrSumProb m S2 := by
        intro S2
        rw [← sum_syrSumWeight_eq_syrSumProb m S2]
        exact Finset.single_le_sum (fun Y _ => syrSumWeight_nonneg m S2 Y) (Finset.mem_univ Z)
      exact le_trans (Finset.sum_le_sum fun S2 _ => hpt S2) (sum_syrSumProb_le_one m L)
    have h1_le : (1 : ℝ) ≤ 4 * (m : ℝ) ^ 2 * Λ / ((3 ^ m : ℕ) : ℝ) := by
      rw [one_le_div (by positivity)]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h4m2 : (1 : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by nlinarith only [hm1]
      nlinarith only [h4m2, hbig, hΛ]
    linarith
  · push Not at hbig
    set T : ℝ := (m : ℝ) * (Real.log 3 / Real.log 2) - Real.log Λ / Real.log 2
    let W_good : ℕ → ZMod (3 ^ m) → ℝ := fun S2 Z =>
      ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin S2 =>
          (∑ i : Fin m, ((u i).val + 1)) = S2 ∧ syrPrefixMod m u = Z ∧
          syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ)),
        ((1 / 2 : ℝ) ^ S2)
    let W_bad : ℕ → ZMod (3 ^ m) → ℝ := fun S2 Z =>
      ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin S2 =>
          (∑ i : Fin m, ((u i).val + 1)) = S2 ∧ syrPrefixMod m u = Z ∧
          ¬ (syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))),
        ((1 / 2 : ℝ) ^ S2)
    refine ⟨W_good, W_bad,
      fun _ _ => Finset.sum_nonneg fun _ _ => by positivity,
      fun _ _ => Finset.sum_nonneg fun _ _ => by positivity,
      fun S2 Z => ?_, fun Z => ?_, ?_⟩
    · unfold syrSumWeight
      simp only [show m ≠ 0 by omega, ↓reduceIte]
      dsimp only [W_good, W_bad]
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun u : Fin m → Fin S2 =>
          (∑ i : Fin m, ((u i).val + 1)) = S2 ∧ syrPrefixMod m u = Z))
        (fun u => syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))]
      congr 1 <;>
        (refine Finset.sum_congr ?_ (fun _ _ => rfl); ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto)
    · -- Embed `∑ S2 < L, W_good S2 Z` into `Fin m → Fin L` and apply `sum_geomTupleWeight_good_le`.
      have hcast : ∀ S2 ∈ Finset.range L,
          W_good S2 Z =
            ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin L =>
                tupleSliceSum u 0 m = S2 ∧ syrPrefixMod m u = Z ∧
                syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ)),
              geomTupleWeight u := by
        intro S2 hS2
        have hS2L : S2 < L := Finset.mem_range.mp hS2
        dsimp only [W_good]
        refine Finset.sum_bij
          (fun (u : Fin m → Fin S2) _ => fun i : Fin m => (⟨(u i).val, lt_trans (u i).isLt hS2L⟩ : Fin L))
          ?_ ?_ ?_ ?_
        · intro u hu
          have h := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
          · rw [tupleSliceSum_zero_self]; exact h.1
          · rw [← h.2.1]; rfl
          · exact h.2.2.1
          · exact h.2.2.2
        · intro u₁ _ u₂ _ heq
          funext i; exact Fin.ext (congrArg (Fin.val (n := L)) (congrFun heq i))
        · intro v hv
          have h := (Finset.mem_filter.mp hv).2
          have hv_sum : (∑ i : Fin m, ((v i).val + 1)) = S2 := by
            rw [← tupleSliceSum_zero_self]; exact h.1
          have hlt : ∀ i : Fin m, (v i).val < S2 := by
            intro i
            have hle : (v i).val + 1 ≤ ∑ j : Fin m, ((v j).val + 1) :=
              Finset.single_le_sum (f := fun j : Fin m => (v j).val + 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          refine ⟨fun i => ⟨(v i).val, hlt i⟩, ?_, by funext i; exact Fin.ext rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_sum, ?_, h.2.2.1, h.2.2.2⟩
          rw [← h.2.1]; rfl
        · intro u hu
          have hsum := (Finset.mem_filter.mp hu).2.1
          unfold geomTupleWeight; dsimp only; rw [hsum]
      rw [Finset.sum_congr rfl hcast]
      have hdisj : Set.PairwiseDisjoint (Finset.range L : Set ℕ)
          (fun S2 => Finset.univ.filter (fun u : Fin m → Fin L =>
            tupleSliceSum u 0 m = S2 ∧ syrPrefixMod m u = Z ∧
            syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))) := by
        intro s₁ _ s₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      rw [← Finset.sum_biUnion hdisj]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => geomTupleWeight_nonneg u))
        (sum_geomTupleWeight_good_le (P := L) hm hΛ hbig Z)
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨_, _, hu'⟩
      have h := (Finset.mem_filter.mp hu').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2.1, h.2.2.2⟩
    · -- Embed `∑ S2 < L, ∑ Z, W_bad S2 Z` into `Fin m → Fin L` and apply `sum_geomTupleWeight_bad_le`.
      have hinner : ∀ S2 ∈ Finset.range L,
          ∑ Z : ZMod (3 ^ m), W_bad S2 Z =
            ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin L =>
                tupleSliceSum u 0 m = S2 ∧
                ¬ (syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))),
              geomTupleWeight u := by
        intro S2 hS2
        have hS2L : S2 < L := Finset.mem_range.mp hS2
        dsimp only [W_bad]
        have hfib :
            ∑ Z : ZMod (3 ^ m),
              ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin S2 =>
                  (∑ i : Fin m, ((u i).val + 1)) = S2 ∧ syrPrefixMod m u = Z ∧
                  ¬ (syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))),
                ((1 / 2 : ℝ) ^ S2) =
            ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin S2 =>
                (∑ i : Fin m, ((u i).val + 1)) = S2 ∧
                ¬ (syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))),
              ((1 / 2 : ℝ) ^ S2) := by
          rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ m))))
            (g := syrPrefixMod m) (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro Z _
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hfib]
        refine Finset.sum_bij
          (fun (u : Fin m → Fin S2) _ => fun i : Fin m => (⟨(u i).val, lt_trans (u i).isLt hS2L⟩ : Fin L))
          ?_ ?_ ?_ ?_
        · intro u hu
          have h := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h.2⟩
          rw [tupleSliceSum_zero_self]; exact h.1
        · intro u₁ _ u₂ _ heq
          funext i; exact Fin.ext (congrArg (Fin.val (n := L)) (congrFun heq i))
        · intro v hv
          have h := (Finset.mem_filter.mp hv).2
          have hv_sum : (∑ i : Fin m, ((v i).val + 1)) = S2 := by
            rw [← tupleSliceSum_zero_self]; exact h.1
          have hlt : ∀ i : Fin m, (v i).val < S2 := by
            intro i
            have hle : (v i).val + 1 ≤ ∑ j : Fin m, ((v j).val + 1) :=
              Finset.single_le_sum (f := fun j : Fin m => (v j).val + 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          refine ⟨fun i => ⟨(v i).val, hlt i⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_sum, h.2⟩, by funext i; exact Fin.ext rfl⟩
        · intro u hu
          have hsum := (Finset.mem_filter.mp hu).2.1
          unfold geomTupleWeight; dsimp only; rw [hsum]
      rw [Finset.sum_congr rfl hinner]
      have hdisj : Set.PairwiseDisjoint (Finset.range L : Set ℕ)
          (fun S2 => Finset.univ.filter (fun u : Fin m → Fin L =>
            tupleSliceSum u 0 m = S2 ∧
            ¬ (syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ)))) := by
        intro s₁ _ s₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      rw [← Finset.sum_biUnion hdisj]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => geomTupleWeight_nonneg u))
        (sum_geomTupleWeight_bad_le (P := L) hm hΛ)
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨_, _, hu'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu').2.2⟩

private theorem one_sub_inv_two_pow_syrPeriod_ge_half_all {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ≤ (1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod m)) ^ m := by
  have h2m_le : 2 * m ≤ 2 ^ syrPeriod m := by
    have hP_ge : m + 1 ≤ syrPeriod m := by
      unfold syrPeriod
      have h3ge : m ≤ 3 ^ (m - 1) := by
        induction m with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => norm_num
          | succ k' =>
            have h1 := ih (by omega)
            have hsub1 : k' + 1 - 1 = k' := by omega
            have hsub2 : k' + 1 + 1 - 1 = k' + 1 := by omega
            rw [hsub1] at h1
            rw [hsub2, pow_succ]
            omega
      omega
    have h2_ge : ∀ k : ℕ, 2 * k ≤ 2 ^ (k + 1) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hpos : 2 ≤ 2 ^ (k + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [pow_succ]; omega
    exact le_trans (h2_ge m) (Nat.pow_le_pow_right (by decide) hP_ge)
  have hbern : ∀ k : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
    intro k x hx0 hx1
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      push_cast
      have h1 : 0 ≤ 1 - x := by linarith
      have h2 := mul_le_mul_of_nonneg_right ih h1
      have h3 : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
      nlinarith
  have hx0 : (0 : ℝ) ≤ (1 : ℝ) / ((2 : ℝ) ^ syrPeriod m) := by positivity
  have hx1 : (1 : ℝ) / ((2 : ℝ) ^ syrPeriod m) ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hb := hbern m ((1 : ℝ) / ((2 : ℝ) ^ syrPeriod m)) hx0 hx1
  have hmx : (m : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ syrPeriod m)) ≤ 1 / 2 := by
    have h2mR : 2 * (m : ℝ) ≤ (2 : ℝ) ^ syrPeriod m := by exact_mod_cast h2m_le
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **Corollary 1.3 (Unconditional Polynomial `L²` Bound on `syrMeasure`)**:
for every `m ≥ 1`, `Q_m = 3^m * ∑ Z : ZMod (3^m), (syrMeasure m Z)^2 ≤ 528 * m^4`. -/
theorem syrMeasure_L2_poly_bound {m : ℕ} (hm : 1 ≤ m) :
    ((3 ^ m : ℕ) : ℝ) * ∑ Z : ZMod (3 ^ m), (syrMeasure m Z) ^ 2 ≤ 528 * (m : ℝ) ^ 4 := by
  let P := syrPeriod m
  let α : ℝ := (1 - (1 : ℝ) / ((2 : ℝ) ^ P)) ^ m
  have hα_ge : (1 / 2 : ℝ) ≤ α := one_sub_inv_two_pow_syrPeriod_ge_half_all hm
  have hα_pos : 0 < α := by linarith
  have hdecomp_mu : ∀ Λ : ℝ, 1 ≤ Λ →
      ∃ f1 f2 : ZMod (3 ^ m) → ℝ,
        (∀ Z, 0 ≤ f1 Z) ∧ (∀ Z, 0 ≤ f2 Z) ∧
        (∀ Z, syrMeasure m Z = f1 Z + f2 Z) ∧
        (∀ Z, ((3 ^ m : ℕ) : ℝ) * f1 Z ≤ 8 * (m : ℝ) ^ 2 * Λ) ∧
        (∑ Z : ZMod (3 ^ m), f2 Z ≤ 4 * (m : ℝ) / Λ) := by
    intro Λ hΛ
    by_cases hbig : ((3 ^ m : ℕ) : ℝ) ≤ Λ
    · refine ⟨syrMeasure m, fun _ => 0, syrMeasure_nonneg m, fun _ => le_rfl,
        fun _ => (add_zero _).symm, fun Z => ?_, by simp; positivity⟩
      have hle1 : syrMeasure m Z ≤ 1 := by
        rw [← syrMeasure_sum_eq_one m]
        exact Finset.single_le_sum (fun Y _ => syrMeasure_nonneg m Y) (Finset.mem_univ Z)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h3m_nn : (0 : ℝ) ≤ ((3 ^ m : ℕ) : ℝ) := by positivity
      have h1 : ((3 ^ m : ℕ) : ℝ) * syrMeasure m Z ≤ ((3 ^ m : ℕ) : ℝ) := by nlinarith only [hle1, h3m_nn]
      have h8m2 : (1 : ℝ) ≤ 8 * (m : ℝ) ^ 2 := by nlinarith only [hm1]
      nlinarith only [h1, hbig, h8m2, hΛ]
    · push Not at hbig
      set T : ℝ := (m : ℝ) * (Real.log 3 / Real.log 2) - Real.log Λ / Real.log 2
      let f1 : ZMod (3 ^ m) → ℝ := fun Z =>
        α⁻¹ * ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin P =>
            syrPrefixMod m u = Z ∧ syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ)),
          geomTupleWeight u
      let f2 : ZMod (3 ^ m) → ℝ := fun Z =>
        α⁻¹ * ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin P =>
            syrPrefixMod m u = Z ∧ ¬ (syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))),
          geomTupleWeight u
      refine ⟨f1, f2,
        fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => geomTupleWeight_nonneg _),
        fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => geomTupleWeight_nonneg _),
        fun Z => ?_, fun Z => ?_, ?_⟩
      · dsimp only [f1, f2]
        rw [← mul_add]
        have hpart := (Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun u : Fin m → Fin P => syrPrefixMod m u = Z))
          (fun u => syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))
          geomTupleWeight).symm
        have hsplit :
            (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin P =>
                syrPrefixMod m u = Z ∧ syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ)),
              geomTupleWeight u) +
            (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin P =>
                syrPrefixMod m u = Z ∧ ¬ (syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))),
              geomTupleWeight u) =
            ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin P => syrPrefixMod m u = Z),
              geomTupleWeight u := by
          rw [hpart]
          congr 1 <;>
            (refine Finset.sum_congr ?_ (fun _ _ => rfl); ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        rw [hsplit, sum_geomTupleWeight_eq_syrMeasure hm le_rfl Z]
        change syrMeasure m Z = α⁻¹ * (α * syrMeasure m Z)
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hα_pos), one_mul]
      · dsimp only [f1]
        have hgood := sum_geomTupleWeight_good_le (P := P) hm hΛ hbig Z
        have hα_inv : α⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hα_pos (by norm_num)]; linarith
        have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by positivity
        calc
          ((3 ^ m : ℕ) : ℝ) * (α⁻¹ * _)
              ≤ ((3 ^ m : ℕ) : ℝ) * (2 * (4 * (m : ℝ) ^ 2 * Λ / ((3 ^ m : ℕ) : ℝ))) := by
                apply mul_le_mul_of_nonneg_left _ (le_of_lt h3m_pos)
                exact mul_le_mul hα_inv hgood (Finset.sum_nonneg fun _ _ => geomTupleWeight_nonneg _) (by norm_num)
          _ = 8 * (m : ℝ) ^ 2 * Λ := by field_simp [ne_of_gt h3m_pos]; ring
      · dsimp only [f2]
        rw [← Finset.mul_sum]
        have hfib :
            ∑ Z : ZMod (3 ^ m),
              ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin P =>
                  syrPrefixMod m u = Z ∧ ¬ (syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))),
                geomTupleWeight u =
            ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin P =>
                ¬ (syrOffsetRatio u < Λ / 2 ∧ T < ((tupleSliceSum u 0 m : ℕ) : ℝ))),
              geomTupleWeight u := by
          rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ m))))
            (g := syrPrefixMod m) (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro Z _
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hfib]
        have hbad := sum_geomTupleWeight_bad_le (P := P) hm hΛ
        have hα_inv : α⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hα_pos (by norm_num)]; linarith
        calc
          α⁻¹ * _ ≤ 2 * (2 * (m : ℝ) / Λ) :=
            mul_le_mul hα_inv hbad (Finset.sum_nonneg fun _ _ => geomTupleWeight_nonneg _) (by norm_num)
          _ = 4 * (m : ℝ) / Λ := by ring
  -- Dyadic shell sum over `g Z := 3^m * syrMeasure m Z ∈ [0, 3^m]`.
  let g : ZMod (3 ^ m) → ℝ := fun Z => ((3 ^ m : ℕ) : ℝ) * syrMeasure m Z
  let M₀ : ℝ := 16 * (m : ℝ) ^ 2
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  have hrew : ((3 ^ m : ℕ) : ℝ) * ∑ Z : ZMod (3 ^ m), (syrMeasure m Z) ^ 2 =
      ∑ Z : ZMod (3 ^ m), syrMeasure m Z * g Z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro Z _
    dsimp only [g]; ring
  rw [hrew]
  let A0 : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun Z => g Z ≤ M₀)
  let Aj (j : ℕ) : Finset (ZMod (3 ^ m)) :=
    Finset.univ.filter (fun Z => (2 : ℝ) ^ j * M₀ < g Z ∧ g Z ≤ (2 : ℝ) ^ (j + 1) * M₀)
  have hcov : (Finset.univ : Finset (ZMod (3 ^ m))) ⊆ A0 ∪ (Finset.range (2 * m)).biUnion Aj := by
    intro Z _
    rw [Finset.mem_union]
    by_cases hle : g Z ≤ M₀
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    · right
      push Not at hle
      have hle_3m : g Z ≤ ((3 ^ m : ℕ) : ℝ) := by
        dsimp only [g]
        have h1 : syrMeasure m Z ≤ 1 := by
          rw [← syrMeasure_sum_eq_one m]
          exact Finset.single_le_sum (fun Y _ => syrMeasure_nonneg m Y) (Finset.mem_univ Z)
        have h3nn : (0 : ℝ) ≤ ((3 ^ m : ℕ) : ℝ) := by positivity
        nlinarith only [h1, h3nn]
      have h3m_lt_2M0 : ((3 ^ m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m) * M₀ := by
        have h34 : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
        have h42 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
          rw [pow_mul]; norm_num
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hM0_ge1 : 1 ≤ M₀ := by dsimp only [M₀]; nlinarith only [hm1]
        have h3le : ((3 ^ m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
          rw [← h42]; exact_mod_cast h34
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by positivity
        nlinarith only [h3le, hM0_ge1, h2nn]
      have hex : ∃ k : ℕ, g Z ≤ (2 : ℝ) ^ k * M₀ := ⟨2 * m, le_trans hle_3m h3m_lt_2M0⟩
      set k := Nat.find hex
      have hk_spec : g Z ≤ (2 : ℝ) ^ k * M₀ := Nat.find_spec hex
      have hk_le : k ≤ 2 * m := Nat.find_min' hex (le_trans hle_3m h3m_lt_2M0)
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at hk_spec
        linarith
      have hprev : (2 : ℝ) ^ (k - 1) * M₀ < g Z := by
        have hmin := Nat.find_min hex (show k - 1 < k by omega)
        linarith
      rw [Finset.mem_biUnion]
      refine ⟨k - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev, ?_⟩⟩
      rwa [Nat.sub_add_cancel hk_pos]
  have hsum_A0 : ∑ Z ∈ A0, syrMeasure m Z * g Z ≤ M₀ := by
    calc
      ∑ Z ∈ A0, syrMeasure m Z * g Z
          ≤ ∑ Z ∈ A0, syrMeasure m Z * M₀ := by
            apply Finset.sum_le_sum; intro Z hZ
            exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hZ).2 (syrMeasure_nonneg m Z)
      _ = (∑ Z ∈ A0, syrMeasure m Z) * M₀ := by rw [← Finset.sum_mul]
      _ ≤ (∑ Z : ZMod (3 ^ m), syrMeasure m Z) * M₀ :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun Z _ _ => syrMeasure_nonneg m Z)) (le_of_lt hM₀_pos)
      _ = M₀ := by rw [syrMeasure_sum_eq_one m, one_mul]
  have hsum_Aj : ∀ j ∈ Finset.range (2 * m),
      ∑ Z ∈ Aj j, syrMeasure m Z * g Z ≤ 256 * (m : ℝ) ^ 3 := by
    intro j _
    set Λj : ℝ := (2 : ℝ) ^ j
    have hΛj : 1 ≤ Λj := one_le_pow₀ (by norm_num)
    obtain ⟨f1, f2, hf1_nn, hf2_nn, hsplit, hf1_le, hf2_sum⟩ := hdecomp_mu Λj hΛj
    have hZ_le : ∀ Z ∈ Aj j, syrMeasure m Z ≤ 2 * f2 Z := by
      intro Z hZ
      have hlo : (2 : ℝ) ^ j * M₀ < g Z := (Finset.mem_filter.mp hZ).2.1
      have h1 := hf1_le Z
      have h2 : 8 * (m : ℝ) ^ 2 * Λj = (1 / 2 : ℝ) * ((2 : ℝ) ^ j * M₀) := by
        dsimp only [Λj, M₀]; ring
      have h3 : ((3 ^ m : ℕ) : ℝ) * f1 Z < (1 / 2 : ℝ) * g Z := by linarith
      have h4 : g Z = ((3 ^ m : ℕ) : ℝ) * f1 Z + ((3 ^ m : ℕ) : ℝ) * f2 Z := by
        dsimp only [g]; rw [hsplit Z]; ring
      have h5 : ((3 ^ m : ℕ) : ℝ) * syrMeasure m Z ≤ ((3 ^ m : ℕ) : ℝ) * (2 * f2 Z) := by
        dsimp only [g] at h3 h4; linarith
      exact le_of_mul_le_mul_left h5 (by positivity)
    calc
      ∑ Z ∈ Aj j, syrMeasure m Z * g Z
          ≤ ∑ Z ∈ Aj j, (2 * f2 Z) * ((2 : ℝ) ^ (j + 1) * M₀) := by
            apply Finset.sum_le_sum; intro Z hZ
            have hhi := (Finset.mem_filter.mp hZ).2.2
            have hg_nn : 0 ≤ g Z := by dsimp only [g]; exact mul_nonneg (by positivity) (syrMeasure_nonneg m Z)
            exact mul_le_mul (hZ_le Z hZ) hhi hg_nn (mul_nonneg (by norm_num) (hf2_nn Z))
      _ = (2 * ((2 : ℝ) ^ (j + 1) * M₀)) * ∑ Z ∈ Aj j, f2 Z := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro Z _; ring
      _ ≤ (2 * ((2 : ℝ) ^ (j + 1) * M₀)) * ∑ Z : ZMod (3 ^ m), f2 Z :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun Z _ _ => hf2_nn Z)
              (by positivity)
      _ ≤ (2 * ((2 : ℝ) ^ (j + 1) * M₀)) * (4 * (m : ℝ) / Λj) :=
            mul_le_mul_of_nonneg_left hf2_sum (by positivity)
      _ = 256 * (m : ℝ) ^ 3 := by
            dsimp only [Λj, M₀]
            rw [pow_succ]
            have h2j_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
            field_simp [h2j_ne]
            ring
  have htot :
      ∑ Z : ZMod (3 ^ m), syrMeasure m Z * g Z ≤
        M₀ + ∑ j ∈ Finset.range (2 * m), ∑ Z ∈ Aj j, syrMeasure m Z * g Z := by
    have hnn : ∀ Z : ZMod (3 ^ m), 0 ≤ syrMeasure m Z * g Z := fun Z => by
      dsimp only [g]; exact mul_nonneg (syrMeasure_nonneg m Z) (mul_nonneg (by positivity) (syrMeasure_nonneg m Z))
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov fun Z _ _ => hnn Z
    have h2 :
        ∑ Z ∈ A0 ∪ (Finset.range (2 * m)).biUnion Aj, syrMeasure m Z * g Z ≤
          (∑ Z ∈ A0, syrMeasure m Z * g Z) +
          ∑ Z ∈ (Finset.range (2 * m)).biUnion Aj, syrMeasure m Z * g Z := by
      have hu := Finset.sum_union_inter (s₁ := A0) (s₂ := (Finset.range (2 * m)).biUnion Aj)
        (f := fun Z => syrMeasure m Z * g Z)
      have hinter : 0 ≤ ∑ Z ∈ A0 ∩ (Finset.range (2 * m)).biUnion Aj, syrMeasure m Z * g Z :=
        Finset.sum_nonneg fun Z _ => hnn Z
      linarith
    have h3 :
        ∑ Z ∈ (Finset.range (2 * m)).biUnion Aj, syrMeasure m Z * g Z ≤
          ∑ j ∈ Finset.range (2 * m), ∑ Z ∈ Aj j, syrMeasure m Z * g Z := by
      have hbi : ∀ s : Finset ℕ,
          ∑ Z ∈ s.biUnion Aj, syrMeasure m Z * g Z ≤ ∑ j ∈ s, ∑ Z ∈ Aj j, syrMeasure m Z * g Z := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hj]
          have hu := Finset.sum_union_inter (s₁ := Aj j) (s₂ := s.biUnion Aj)
            (f := fun Z => syrMeasure m Z * g Z)
          have hinter : 0 ≤ ∑ Z ∈ Aj j ∩ s.biUnion Aj, syrMeasure m Z * g Z :=
            Finset.sum_nonneg fun Z _ => hnn Z
          linarith
      exact hbi (Finset.range (2 * m))
    linarith
  have hsum_shells : ∑ j ∈ Finset.range (2 * m), ∑ Z ∈ Aj j, syrMeasure m Z * g Z ≤
      512 * (m : ℝ) ^ 4 := by
    refine le_trans (Finset.sum_le_sum hsum_Aj) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hM0_le : M₀ ≤ 16 * (m : ℝ) ^ 4 := by
    dsimp only [M₀]
    have hsq1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm1]
    have hsq : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := by nlinarith only [hsq1]
    linarith
  linarith

end WeakL2Decomp

/-!
## 3. Master Two-Predicate Weak-`L²` Pushforward & `1 / √n`-Weighted Scale Overlap
-/

section WeakL2Pushforward

open scoped Classical

private theorem card_Ioc_mod_le_real_w {a b d : ℕ} (hd : 0 < d) (hab : a ≤ b) (r : ℕ) :
    (((Finset.Ioc a b).filter (fun n : ℕ => n % d = r)).card : ℝ) ≤
      ((b - a : ℕ) : ℝ) / (d : ℝ) + 1 := by
  have hcard : ((Finset.Ioc a b).filter (fun n : ℕ => n % d = r)).card ≤ (b - a) / d + 1 := by
    rw [← Finset.card_range ((b - a) / d + 1)]
    refine Finset.card_le_card_of_injOn (fun n => (n - (a + 1)) / d) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hn ⊢
      have hle : n - (a + 1) ≤ b - a := by omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn₁ hn₂
      dsimp only at heq
      have h1_lo : d * ((n₁ - (a + 1)) / d) ≤ n₁ - (a + 1) := Nat.mul_div_le _ _
      have h1_hi : n₁ - (a + 1) < d * ((n₁ - (a + 1)) / d) + d := by
        have hdm := Nat.div_add_mod (n₁ - (a + 1)) d
        have hml := Nat.mod_lt (n₁ - (a + 1)) hd
        omega
      have h2_lo : d * ((n₂ - (a + 1)) / d) ≤ n₂ - (a + 1) := Nat.mul_div_le _ _
      have h2_hi : n₂ - (a + 1) < d * ((n₂ - (a + 1)) / d) + d := by
        have hdm := Nat.div_add_mod (n₂ - (a + 1)) d
        have hml := Nat.mod_lt (n₂ - (a + 1)) hd
        omega
      rw [← heq] at h2_lo h2_hi
      have h1_mod := Nat.div_add_mod n₁ d
      have h2_mod := Nat.div_add_mod n₂ d
      rw [hn₁.2] at h1_mod
      rw [hn₂.2] at h2_mod
      have hq_eq : n₁ / d = n₂ / d := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have : d * (n₁ / d) + d ≤ d * (n₂ / d) := by nlinarith
          omega
        · have : d * (n₂ / d) + d ≤ d * (n₁ / d) := by nlinarith
          omega
      rw [hq_eq] at h1_mod
      omega
  have hcast : (((Finset.Ioc a b).filter (fun n : ℕ => n % d = r)).card : ℝ) ≤
      (((b - a) / d : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have hdiv : (((b - a) / d : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]
    exact_mod_cast Nat.div_mul_le_self (b - a) d
  linarith

private theorem three_pow_mod_two_w (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem syracuseIter_odd_of_pos_w {n N : ℕ} (hn : 1 ≤ n) : Odd (syracuseIter n N) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [syracuseIter_succ', Nat.odd_iff]
  exact syracuseStep_mod_two _

private theorem mod_two_mul_three_pow_crt_w {n M : ℕ} {Y : ZMod (3 ^ n)}
    (hodd : Odd M) (hmod : (M : ZMod (3 ^ n)) = Y) :
    M % (2 * 3 ^ n) = if Y.val % 2 = 1 then Y.val else Y.val + 3 ^ n := by
  have h3pos : 0 < 3 ^ n := Nat.pow_pos (by decide)
  have h3odd : 3 ^ n % 2 = 1 := three_pow_mod_two_w n
  have hMmod3 : M % 3 ^ n = Y.val := by
    have h1 := congrArg ZMod.val hmod
    rwa [ZMod.val_natCast] at h1
  have hModd : M % 2 = 1 := Nat.odd_iff.mp hodd
  set x := M % (2 * 3 ^ n)
  have hx_lt : x < 2 * 3 ^ n := Nat.mod_lt M (by positivity)
  have hx_mod3 : x % 3 ^ n = Y.val := by
    have hdvd : 3 ^ n ∣ 2 * 3 ^ n := dvd_mul_left _ _
    rw [Nat.mod_mod_of_dvd M hdvd, hMmod3]
  have hx_mod2 : x % 2 = 1 := by
    have hdvd : 2 ∣ 2 * 3 ^ n := dvd_mul_right _ _
    rw [Nat.mod_mod_of_dvd M hdvd, hModd]
  obtain ⟨q, hq_eq⟩ : ∃ q : ℕ, q = x / 3 ^ n := ⟨x / 3 ^ n, rfl⟩
  have hdiv : x = 3 ^ n * q + Y.val := by
    rw [hq_eq, ← hx_mod3]
    exact (Nat.div_add_mod x (3 ^ n)).symm
  have hq_lt : q < 2 := by
    rw [hq_eq, Nat.div_lt_iff_lt_mul h3pos]
    omega
  split_ifs with hYv
  · have hq0 : q = 0 := by
      by_contra hne
      have hq1 : q = 1 := by omega
      rw [hq1, mul_one] at hdiv
      have hm := Nat.add_mod (3 ^ n) Y.val 2
      rw [← hdiv, hx_mod2, h3odd, hYv] at hm
      omega
    rw [hq0, mul_zero, zero_add] at hdiv
    exact hdiv
  · have hq1 : q = 1 := by
      by_contra hne
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero, zero_add] at hdiv
      omega
    rw [hq1, mul_one] at hdiv
    omega

private theorem list_sum_ofFn_eq_sum_w {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private theorem list_getElem_le_sum_w {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l[i]'hi ≤ l.sum := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [List.getElem_cons_succ, List.sum_cons]
      have := ih hi
      omega

/-- **Theorem 1.4 (Master Two-Predicate Weak-`L²` Dyadic Pushforward Bound)**:
replaces both `3^m` (coarse `L^∞`) and `e^(2 C^2)` (`1 / p_{n, S}`) simultaneously using
`sum_osc3_syrSumWeight_superpoly` and `syrSumWeight_weakL2_decomp`.
Requires only `1 ≤ m`, `2 * m ≤ n`, `16 ≤ X`, `8 * 2^Smax ≤ X`, `1 ≤ Λ`, and the single
pushforward implication `E_in N → |S - 2n| ≤ C√n → E_out (syracuseIter n N)`. -/
theorem syr_pushforward_dyadic_weakL2_bound {E_in E_out : ℕ → Prop}
    {m n X : ℕ} {C Λ η_osc : ℝ}
    (hm1 : 1 ≤ m) (h2mn : 2 * m ≤ n) (hC : 0 ≤ C) (hX16 : 16 ≤ X)
    (hΛ : 1 ≤ Λ)
    (hX_pow : 8 * 2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ X)
    (hstep : ∀ N ∈ dyadicOdd X, E_in N →
      |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
      E_out (syracuseIter n N))
    (hosc_sum : ∑ S ∈ Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1),
      osc3 m n (by omega) (syrSumWeight n S) ≤ η_osc) :
    (((dyadicOdd X).filter E_in).card : ℝ) / ((X : ℝ) / 4) ≤
      2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) +
      (4 * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 4) / (X : ℝ) +
      2 * η_osc +
      4 * (m : ℝ) / Λ +
      (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
        ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
            (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
          ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
              (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
  have hmn : m ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnm_pos : 1 ≤ n - m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX4_pos : (0 : ℝ) < (X : ℝ) / 4 := by positivity
  set lam : ℝ := C * Real.sqrt (n : ℝ)
  set Smax : ℕ := ⌊2 * (n : ℝ) + lam⌋₊
  set goodS : Finset ℕ :=
    (Finset.range (Smax + 1)).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam)
  -- Apply Theorem 1.2 (`syrSumWeight_weakL2_decomp`) once at `L = Smax + 1`.
  obtain ⟨W_good, W_bad, hWg_nn, hWb_nn, hW_split, hWg_le, hWb_le⟩ :=
    syrSumWeight_weakL2_decomp hm1 (Smax + 1) hΛ
  -- Split `(dyadicOdd X).filter E_in` into atypical `|S - 2n| > lam` and typical `S ∈ goodS`.
  have hsplit_card :
      (((dyadicOdd X).filter E_in).card : ℝ) ≤
        (((dyadicOdd X).filter (fun N =>
            lam < |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)|)).card : ℝ) +
        ∑ S ∈ goodS,
          (((dyadicOdd X).filter (fun N => E_in N ∧ (syracuseVals n N).sum = S)).card : ℝ) := by
    have hnat :
        ((dyadicOdd X).filter E_in).card ≤
          ((dyadicOdd X).filter (fun N =>
              lam < |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)|)).card +
          ∑ S ∈ goodS,
            ((dyadicOdd X).filter (fun N => E_in N ∧ (syracuseVals n N).sum = S)).card := by
      have hdisj : Set.PairwiseDisjoint (goodS : Set ℕ)
          (fun S => (dyadicOdd X).filter (fun N => E_in N ∧ (syracuseVals n N).sum = S)) := by
        intro S₁ _ S₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro N h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
      rw [← Finset.card_biUnion hdisj]
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro N hN
      simp only [Finset.mem_filter] at hN
      rw [Finset.mem_union]
      by_cases htyp : |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ lam
      · right
        rw [Finset.mem_biUnion]
        have hle_Smax : (syracuseVals n N).sum ≤ Smax := Nat.le_floor (by linarith [(abs_le.mp htyp).2])
        exact ⟨(syracuseVals n N).sum,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htyp⟩,
          Finset.mem_filter.mpr ⟨hN.1, hN.2, rfl⟩⟩
      · left
        exact Finset.mem_filter.mpr ⟨hN.1, lt_of_not_ge htyp⟩
    exact_mod_cast hnat
  -- Fixed-`S` bound for each `S ∈ goodS` (WITHOUT dividing by `syrSumProb n S`).
  have hS_bound : ∀ S ∈ goodS,
      (((dyadicOdd X).filter (fun N => E_in N ∧ (syracuseVals n N).sum = S)).card : ℝ) /
        ((X : ℝ) / 4) ≤
      2 * osc3 m n hmn (syrSumWeight n S) +
      2 * (∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) *
            ∑ Z : ZMod (3 ^ m), W_bad S2 Z) +
      (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
        ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
            (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧
              (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
    intro S hS
    have hS_cond : |(S : ℝ) - 2 * (n : ℝ)| ≤ lam := (Finset.mem_filter.mp hS).2
    have hS_le_Smax : S ≤ Smax := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hS).1; omega
    set YS : ℝ := targetScale n S X
    have hYS_pos : 0 < YS := by unfold YS targetScale; positivity
    by_cases hSlt : S < n
    · have hempty : (dyadicOdd X).filter (fun N => E_in N ∧ (syracuseVals n N).sum = S) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro N hN ⟨_, hsum⟩
        have hpos := syracuseVals_pos_of_odd (k := n) (Finset.mem_filter.mp hN).2
        have hge : (syracuseVals n N).length ≤ (syracuseVals n N).sum := by
          have : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → l.length ≤ l.sum := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a rest ih =>
              intro hp; simp only [List.length_cons, List.sum_cons]
              have := hp a (by simp); have := ih (fun b hb => hp b (by simp [hb])); omega
          exact this _ hpos
        rw [syracuseVals_length] at hge; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      have h1 : 0 ≤ 2 * osc3 m n hmn (syrSumWeight n S) :=
        mul_nonneg (by norm_num) (osc3_nonneg hmn _)
      have h2 : 0 ≤ 2 * (∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) *
          ∑ Z : ZMod (3 ^ m), W_bad S2 Z) :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun S2 _ =>
          mul_nonneg (syrSumProb_nonneg _ _) (Finset.sum_nonneg fun Z _ => hWb_nn S2 Z))
      have h3 : 0 ≤ (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
          ((((Finset.range (⌊2 * YS⌋₊ + 1)).filter
            (fun M : ℕ => E_out M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) / YS) := by
        positivity
      linarith
    · have hSn : n ≤ S := by omega
      have h8_2S : 8 * 2 ^ S ≤ X :=
        le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hS_le_Smax)) hX_pow
      have h8_2SR : 8 * ((2 ^ S : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h8_2S
      have h3n_le_YS : 8 * ((3 ^ n : ℕ) : ℝ) ≤ YS := by
        unfold YS targetScale
        have h2pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
        have h3nn : (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) := by positivity
        nlinarith
      let Mset : Finset ℕ :=
        (Finset.range (⌊YS + ((3 ^ n : ℕ) : ℝ)⌋₊ + 1)).filter
          (fun M : ℕ => YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ YS + ((3 ^ n : ℕ) : ℝ) ∧ Odd M)
      let fiberU : ℕ → Finset (Fin n → Fin S) := fun M =>
        Finset.univ.filter (fun u : Fin n → Fin S =>
          (∑ i : Fin n, ((u i).val + 1)) = S ∧ syrPrefixMod n u = (M : ZMod (3 ^ n)))
      let mapN : ℕ → Σ _M : ℕ, (Fin n → Fin S) := fun N =>
        ⟨syracuseIter n N, fun i : Fin n =>
          if h : (syracuseVals n N)[i.rev.val]?.getD 1 - 1 < S then
            ⟨(syracuseVals n N)[i.rev.val]?.getD 1 - 1, h⟩
          else ⟨0, by omega⟩⟩
      have hcard_sigma :
          ((dyadicOdd X).filter (fun N => E_in N ∧ (syracuseVals n N).sum = S)).card ≤
            ((Mset.filter E_out).sigma fiberU).card := by
        refine Finset.card_le_card_of_injOn mapN ?_ ?_
        · intro N hN
          simp only [Finset.mem_coe, Finset.mem_filter] at hN ⊢
          rcases hN with ⟨hN_dyad, hEN, hsumN⟩
          have hN_Ioc := (Finset.mem_filter.mp hN_dyad).1
          have hN_odd : Odd N := (Finset.mem_filter.mp hN_dyad).2
          have hN_lo : X / 2 < N := (Finset.mem_Ioc.mp hN_Ioc).1
          have hN_hi : N ≤ X := (Finset.mem_Ioc.mp hN_Ioc).2
          set M := syracuseIter n N
          set as := syracuseVals n N
          have hEM : E_out M := hstep N hN_dyad hEN (by rwa [hsumN])
          have hModd : Odd M := syracuseIter_odd_of_pos_w hn1
          have haff := syracuseIter_affine_eq n N
          rw [hsumN] at haff
          have haffR : ((2 ^ S : ℕ) : ℝ) * (M : ℝ) =
              ((3 ^ n : ℕ) : ℝ) * (N : ℝ) + (syrAffineConst as : ℝ) := by exact_mod_cast haff
          have hN_gt_half : (X : ℝ) / 2 < (N : ℝ) := by
            have hcast : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : X < 2 * N)
            linarith
          have hM_lo : YS / 2 < (M : ℝ) := by
            have h2pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
            have h3pos : (0 : ℝ) < ((3 ^ n : ℕ) : ℝ) := by positivity
            have hc_nn : (0 : ℝ) ≤ (syrAffineConst as : ℝ) := Nat.cast_nonneg _
            unfold YS targetScale
            have hmul : ((2 ^ S : ℕ) : ℝ) * ((((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ) * (X : ℝ)) / 2) =
                ((3 ^ n : ℕ) : ℝ) * ((X : ℝ) / 2) := by field_simp [ne_of_gt h2pos]
            nlinarith
          have hM_hi : (M : ℝ) ≤ YS + ((3 ^ n : ℕ) : ℝ) := by
            have hc_lt : syrAffineConst as < 3 ^ n * 2 ^ S := by
              have h := syrAffineConst_lt as; rwa [syracuseVals_length, hsumN] at h
            have hc_ltR : (syrAffineConst as : ℝ) < ((3 ^ n : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) := by
              exact_mod_cast hc_lt
            have h2pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
            have hNR : (N : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hN_hi
            have h3nn : (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) := by positivity
            unfold YS targetScale
            have hmul : ((2 ^ S : ℕ) : ℝ) *
                (((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ) * (X : ℝ) + ((3 ^ n : ℕ) : ℝ)) =
                ((3 ^ n : ℕ) : ℝ) * (X : ℝ) + ((3 ^ n : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) := by
              field_simp [ne_of_gt h2pos]
            nlinarith
          have hM_mem : M ∈ Mset.filter E_out := by
            simp only [Mset, Finset.mem_filter, Finset.mem_range]
            exact ⟨⟨by have := Nat.le_floor hM_hi; omega, hM_lo, hM_hi, hModd⟩, hEM⟩
          set u := (mapN N).2
          have hlen_as : as.length = n := syracuseVals_length n N
          have hpos_as : ∀ a ∈ as, 1 ≤ a := syracuseVals_pos_of_odd hN_odd
          have hu_val : ∀ i : Fin n, (u i).val + 1 = as[i.rev.val]'(by rw [hlen_as]; exact i.rev.isLt) := by
            intro i
            have hi : i.rev.val < as.length := by rw [hlen_as]; exact i.rev.isLt
            have hgetD : (as[i.rev.val]?).getD 1 = as[i.rev.val]'hi := by
              rw [List.getElem?_eq_getElem hi]; rfl
            have ha_ge1 : 1 ≤ as[i.rev.val]'hi := hpos_as _ (List.getElem_mem hi)
            have ha_leS : as[i.rev.val]'hi ≤ S := by rw [← hsumN]; exact list_getElem_le_sum_w hi
            have hltS : (as[i.rev.val]?).getD 1 - 1 < S := by rw [hgetD]; omega
            dsimp only [u, mapN]
            change (if h : (as[i.rev.val]?).getD 1 - 1 < S then
              (⟨(as[i.rev.val]?).getD 1 - 1, h⟩ : Fin S) else ⟨0, by omega⟩).val + 1 = as[i.rev.val]'hi
            simp only [hltS, ↓reduceDIte]
            rw [hgetD]; omega
          have hlist_rev : List.ofFn (fun i : Fin n => (u i.rev).val + 1) = as := by
            refine List.ext_getElem ?_ ?_
            · rw [List.length_ofFn, hlen_as]
            · intro i hi1 hi2
              rw [List.getElem_ofFn]
              have h := hu_val (⟨i, by rw [List.length_ofFn] at hi1; exact hi1⟩ : Fin n).rev
              simp only [Fin.rev_rev] at h; exact h
          have hu_sum : (∑ i : Fin n, ((u i).val + 1)) = S := by
            have hrev_sum : (∑ i : Fin n, ((u i).val + 1)) = ∑ i : Fin n, ((u i.rev).val + 1) :=
              (Equiv.sum_comp Fin.revPerm (fun i : Fin n => (u i).val + 1)).symm
            rw [hrev_sum, ← list_sum_ofFn_eq_sum_w, hlist_rev, hsumN]
          have hu_mod : syrPrefixMod n u = (M : ZMod (3 ^ n)) := by
            rw [syrPrefixMod_eq_syrWalkMod_rev, hlist_rev]
            have hcast : (((2 ^ S * M : ℕ) : ZMod (3 ^ n))) =
                (((3 ^ n * N + syrAffineConst as : ℕ) : ZMod (3 ^ n))) := by rw [haff]
            push_cast at hcast
            have h3zero : ((3 : ZMod (3 ^ n)) ^ n) = 0 := by
              have h0 : ((3 ^ n : ℕ) : ZMod (3 ^ n)) = 0 := ZMod.natCast_self (3 ^ n)
              rw [Nat.cast_pow, Nat.cast_ofNat] at h0; exact h0
            rw [h3zero, zero_mul, zero_add, syrAffineConst_mod_three_pow, hsumN] at hcast
            have hmul := congrArg (fun z : ZMod (3 ^ n) => inv2ModThreePow n ^ S * z) hcast
            have hcancel : inv2ModThreePow n ^ S * (2 : ZMod (3 ^ n)) ^ S = 1 := by
              rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
            calc
              syrWalkMod n as 0
                  = (inv2ModThreePow n ^ S * (2 : ZMod (3 ^ n)) ^ S) * syrWalkMod n as 0 := by
                    rw [hcancel, one_mul]
              _ = inv2ModThreePow n ^ S * ((2 : ZMod (3 ^ n)) ^ S * syrWalkMod n as 0) := by ring
              _ = inv2ModThreePow n ^ S * ((2 : ZMod (3 ^ n)) ^ S * (M : ZMod (3 ^ n))) := hmul.symm
              _ = (inv2ModThreePow n ^ S * (2 : ZMod (3 ^ n)) ^ S) * (M : ZMod (3 ^ n)) := by ring
              _ = (M : ZMod (3 ^ n)) := by rw [hcancel, one_mul]
          rw [Finset.mem_sigma]
          exact ⟨hM_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_sum, hu_mod⟩⟩
        · intro N₁ hN₁ N₂ hN₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hN₁ hN₂
          have hM_eq : syracuseIter n N₁ = syracuseIter n N₂ := congrArg Sigma.fst heq
          have hu_eq : (mapN N₁).2 = (mapN N₂).2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          have hvals_eq : syracuseVals n N₁ = syracuseVals n N₂ := by
            have hlen₁ : (syracuseVals n N₁).length = n := syracuseVals_length n N₁
            have hlen₂ : (syracuseVals n N₂).length = n := syracuseVals_length n N₂
            have hpos₁ := syracuseVals_pos_of_odd (k := n) (Finset.mem_filter.mp hN₁.1).2
            have hpos₂ := syracuseVals_pos_of_odd (k := n) (Finset.mem_filter.mp hN₂.1).2
            refine List.ext_getElem (by omega) fun i hi₁ hi₂ => ?_
            let j : Fin n := (⟨i, by omega⟩ : Fin n).rev
            have hj := congrArg Fin.val (congrFun hu_eq j)
            have hrev : j.rev.val = i := by simp [j]
            have hget₁ : ((syracuseVals n N₁)[j.rev.val]?).getD 1 = (syracuseVals n N₁)[i]'hi₁ := by
              rw [hrev, List.getElem?_eq_getElem hi₁]; rfl
            have hget₂ : ((syracuseVals n N₂)[j.rev.val]?).getD 1 = (syracuseVals n N₂)[i]'hi₂ := by
              rw [hrev, List.getElem?_eq_getElem hi₂]; rfl
            have ha₁ : 1 ≤ (syracuseVals n N₁)[i]'hi₁ := hpos₁ _ (List.getElem_mem hi₁)
            have ha₂ : 1 ≤ (syracuseVals n N₂)[i]'hi₂ := hpos₂ _ (List.getElem_mem hi₂)
            have hle₁ : (syracuseVals n N₁)[i]'hi₁ ≤ S := by rw [← hN₁.2.2]; exact list_getElem_le_sum_w hi₁
            have hle₂ : (syracuseVals n N₂)[i]'hi₂ ≤ S := by rw [← hN₂.2.2]; exact list_getElem_le_sum_w hi₂
            have hlt₁ : ((syracuseVals n N₁)[j.rev.val]?).getD 1 - 1 < S := by rw [hget₁]; omega
            have hlt₂ : ((syracuseVals n N₂)[j.rev.val]?).getD 1 - 1 < S := by rw [hget₂]; omega
            dsimp only [mapN] at hj
            simp only [hlt₁, hlt₂, ↓reduceDIte] at hj
            rw [hget₁, hget₂] at hj; omega
          have haff₁ := syracuseIter_affine_eq n N₁
          have haff₂ := syracuseIter_affine_eq n N₂
          rw [hvals_eq, hM_eq] at haff₁
          exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (by omega : 3 ^ n * N₁ = 3 ^ n * N₂)
      -- Translate `card_sigma` directly to `4 * 3^n / YS * ∑ M ∈ Mset.filter E_out, syrSumWeight n S M`.
      have hcard_W :
          (((dyadicOdd X).filter (fun N => E_in N ∧ (syracuseVals n N).sum = S)).card : ℝ) /
            ((X : ℝ) / 4) ≤
          (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
            ∑ M ∈ Mset.filter E_out, syrSumWeight n S (M : ZMod (3 ^ n)) := by
        rw [Finset.card_sigma] at hcard_sigma
        have hcast : (((dyadicOdd X).filter (fun N => E_in N ∧ (syracuseVals n N).sum = S)).card : ℝ) ≤
            ∑ M ∈ Mset.filter E_out, ((fiberU M).card : ℝ) := by exact_mod_cast hcard_sigma
        have hfib_eq : ∀ M : ℕ,
            ((fiberU M).card : ℝ) = (2 : ℝ) ^ S * syrSumWeight n S (M : ZMod (3 ^ n)) := by
          intro M
          unfold syrSumWeight
          simp only [show n ≠ 0 by omega, ↓reduceIte]
          change ((fiberU M).card : ℝ) = (2 : ℝ) ^ S * ∑ _u ∈ fiberU M, (1 / 2 : ℝ) ^ S
          rw [Finset.sum_const, nsmul_eq_mul]
          have h2S : (2 : ℝ) ^ S ≠ 0 := by positivity
          rw [one_div, inv_pow]
          field_simp [h2S]
        simp_rw [hfib_eq, ← Finset.mul_sum] at hcast
        have hdiv := div_le_div_of_nonneg_right hcast (le_of_lt hX4_pos)
        have hratio : (2 : ℝ) ^ S / ((X : ℝ) / 4) = 4 * ((3 ^ n : ℕ) : ℝ) / YS := by
          unfold YS targetScale
          have h2S : ((2 ^ S : ℕ) : ℝ) = (2 : ℝ) ^ S := by push_cast; rfl
          rw [h2S]
          field_simp [show (2 : ℝ) ^ S ≠ 0 by positivity, show ((3 ^ n : ℕ) : ℝ) ≠ 0 by positivity,
            ne_of_gt hX_pos]
        rwa [mul_div_right_comm, hratio] at hdiv
      -- CRT fiber bound for `Mset` (used for both fine oscillation and bad spike tail).
      have hfiber_card : ∀ Y : ZMod (3 ^ n),
          ((Mset.filter (fun M : ℕ => (M : ZMod (3 ^ n)) = Y)).card : ℝ) ≤
            YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 2 := by
        intro Y
        let a : ℕ := ⌊YS / 2⌋₊
        let b : ℕ := ⌊YS + ((3 ^ n : ℕ) : ℝ)⌋₊
        have hab : a ≤ b := Nat.floor_mono (by linarith [show (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) by positivity])
        let r : ℕ := if Y.val % 2 = 1 then Y.val else Y.val + 3 ^ n
        have hsub : Mset.filter (fun M : ℕ => (M : ZMod (3 ^ n)) = Y) ⊆
            (Finset.Ioc a b).filter (fun M : ℕ => M % (2 * 3 ^ n) = r) := by
          intro M hM
          simp only [Mset, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hM ⊢
          exact ⟨⟨(Nat.floor_lt (by positivity)).mpr hM.1.2.1, Nat.le_floor hM.1.2.2.1⟩,
            mod_two_mul_three_pow_crt_w hM.1.2.2.2 hM.2⟩
        have hle1 : ((Mset.filter (fun M : ℕ => (M : ZMod (3 ^ n)) = Y)).card : ℝ) ≤
            (((Finset.Ioc a b).filter (fun M : ℕ => M % (2 * 3 ^ n) = r)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hle2 := card_Ioc_mod_le_real_w (a := a) (b := b) (d := 2 * 3 ^ n) (r := r) (by positivity) hab
        have hba : ((b - a : ℕ) : ℝ) ≤ YS / 2 + 2 * ((3 ^ n : ℕ) : ℝ) := by
          rw [Nat.cast_sub hab]
          have hb_le : (b : ℝ) ≤ YS + ((3 ^ n : ℕ) : ℝ) := Nat.floor_le (by positivity)
          have ha_gt : YS / 2 < (a : ℝ) + 1 := Nat.lt_floor_add_one (YS / 2)
          have h3ge1 : (1 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow n 3 (by decide)
          linarith
        have hfrac : ((b - a : ℕ) : ℝ) / ((2 * 3 ^ n : ℕ) : ℝ) + 1 ≤
            YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 2 := by
          have h1 : ((b - a : ℕ) : ℝ) / ((2 * 3 ^ n : ℕ) : ℝ) ≤
              (YS / 2 + 2 * ((3 ^ n : ℕ) : ℝ)) / (2 * ((3 ^ n : ℕ) : ℝ)) := by
            rw [Nat.cast_mul, Nat.cast_ofNat]
            exact div_le_div_of_nonneg_right hba (by positivity)
          have h2 : (YS / 2 + 2 * ((3 ^ n : ℕ) : ℝ)) / (2 * ((3 ^ n : ℕ) : ℝ)) =
              YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 1 := by
            field_simp [show ((3 ^ n : ℕ) : ℝ) ≠ 0 by positivity]; ring
          linarith
        linarith
      have hmult_le :
          (4 * ((3 ^ n : ℕ) : ℝ) / YS) * (YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 2) ≤ 2 := by
        have hrew : (4 * ((3 ^ n : ℕ) : ℝ) / YS) * (YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 2) =
            1 + 8 * ((3 ^ n : ℕ) : ℝ) / YS := by
          field_simp [show ((3 ^ n : ℕ) : ℝ) ≠ 0 by positivity, ne_of_gt hYS_pos]; ring
        rw [hrew]
        have hdiv1 : 8 * ((3 ^ n : ℕ) : ℝ) / YS ≤ 1 := (div_le_one hYS_pos).mpr h3n_le_YS
        linarith
      have hMset_sum_le : ∀ f : ZMod (3 ^ n) → ℝ, (∀ Y, 0 ≤ f Y) →
          (4 * ((3 ^ n : ℕ) : ℝ) / YS) * ∑ M ∈ Mset.filter E_out, f (M : ZMod (3 ^ n)) ≤
            2 * ∑ Y : ZMod (3 ^ n), f Y := by
        intro f hf
        have hdrop : ∑ M ∈ Mset.filter E_out, f (M : ZMod (3 ^ n)) ≤
            ∑ Y : ZMod (3 ^ n),
              ((Mset.filter (fun M : ℕ => (M : ZMod (3 ^ n)) = Y)).card : ℝ) * f Y := by
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset E_out Mset) (fun M _ _ => hf (M : ZMod (3 ^ n)))
          rw [← Finset.sum_fiberwise_of_maps_to (s := Mset)
            (t := (Finset.univ : Finset (ZMod (3 ^ n))))
            (g := fun M : ℕ => (M : ZMod (3 ^ n))) (fun _ _ => Finset.mem_univ _)] at h1
          refine le_trans h1 (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro Y _
          have hc : ∑ M ∈ Mset.filter (fun M : ℕ => (M : ZMod (3 ^ n)) = Y), f (M : ZMod (3 ^ n)) =
              ∑ _M ∈ Mset.filter (fun M : ℕ => (M : ZMod (3 ^ n)) = Y), f Y :=
            Finset.sum_congr rfl fun M hM => by rw [(Finset.mem_filter.mp hM).2]
          rw [hc, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ Y : ZMod (3 ^ n),
            ((Mset.filter (fun M : ℕ => (M : ZMod (3 ^ n)) = Y)).card : ℝ) * f Y ≤
            (YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 2) * ∑ Y : ZMod (3 ^ n), f Y := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right (hfiber_card Y) (hf Y)
        calc
          (4 * ((3 ^ n : ℕ) : ℝ) / YS) * ∑ M ∈ Mset.filter E_out, f (M : ZMod (3 ^ n))
              ≤ (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
                  ((YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 2) * ∑ Y : ZMod (3 ^ n), f Y) :=
                mul_le_mul_of_nonneg_left (le_trans hdrop h2) (by positivity)
          _ = ((4 * ((3 ^ n : ℕ) : ℝ) / YS) * (YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 2)) *
                ∑ Y : ZMod (3 ^ n), f Y := by ring
          _ ≤ 2 * ∑ Y : ZMod (3 ^ n), f Y :=
                mul_le_mul_of_nonneg_right hmult_le (Finset.sum_nonneg fun Y _ => hf Y)
      -- Split `syrSumWeight n S Y ≤ avg3_good Y + avg3_bad Y + |W - avg3|`.
      let avgGood : ZMod (3 ^ n) → ℝ := fun Y =>
        (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ *
          ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) *
            W_good S2 (projThreePow m n hmn Y)
      let avgBad : ZMod (3 ^ n) → ℝ := fun Y =>
        (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ *
          ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) *
            W_bad S2 (projThreePow m n hmn Y)
      have havg_eq : ∀ Y : ZMod (3 ^ n),
          avg3 m n hmn (syrSumWeight n S) Y = avgGood Y + avgBad Y := by
        intro Y
        have h1 : avg3 m n hmn (syrSumWeight n S) Y =
            (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ *
              projPush3 m n hmn (syrSumWeight n S) (projThreePow m n hmn Y) := rfl
        rw [h1, projThreePow_syrSumWeight hm1 hmn S]
        dsimp only [avgGood, avgBad]
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; apply Finset.sum_congr rfl; intro S2 _
        rw [hW_split S2 (projThreePow m n hmn Y)]; ring
      have htri :
          ∑ M ∈ Mset.filter E_out, syrSumWeight n S (M : ZMod (3 ^ n)) ≤
            (∑ M ∈ Mset.filter E_out, avgGood (M : ZMod (3 ^ n))) +
            (∑ M ∈ Mset.filter E_out, avgBad (M : ZMod (3 ^ n))) +
            (∑ M ∈ Mset.filter E_out,
              |syrSumWeight n S (M : ZMod (3 ^ n)) - avg3 m n hmn (syrSumWeight n S) (M : ZMod (3 ^ n))|) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro M _
        have heq := havg_eq (M : ZMod (3 ^ n))
        have habs := le_abs_self
          (syrSumWeight n S (M : ZMod (3 ^ n)) - avg3 m n hmn (syrSumWeight n S) (M : ZMod (3 ^ n)))
        linarith
      -- Bound (a): fine oscillation term `≤ 2 * osc3 m n hmn (syrSumWeight n S)`.
      have hfine :
          (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
            ∑ M ∈ Mset.filter E_out,
              |syrSumWeight n S (M : ZMod (3 ^ n)) - avg3 m n hmn (syrSumWeight n S) (M : ZMod (3 ^ n))| ≤
          2 * osc3 m n hmn (syrSumWeight n S) :=
        hMset_sum_le (fun Y => |syrSumWeight n S Y - avg3 m n hmn (syrSumWeight n S) Y|)
          (fun _ => abs_nonneg _)
      -- Bound (b): bad spike term `≤ 2 * ∑ S2 ≤ S, p_{n-m, S-S2} * ∑ Z, W_bad S2 Z`.
      have hbad :
          (4 * ((3 ^ n : ℕ) : ℝ) / YS) * ∑ M ∈ Mset.filter E_out, avgBad (M : ZMod (3 ^ n)) ≤
          2 * (∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) *
                ∑ Z : ZMod (3 ^ m), W_bad S2 Z) := by
        have h1 := hMset_sum_le avgBad (fun Y => by
          dsimp only [avgBad]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun S2 _ =>
            mul_nonneg (syrSumProb_nonneg _ _) (hWb_nn S2 _)))
        refine le_trans h1 (le_of_eq ?_)
        congr 1
        dsimp only [avgBad]
        rw [← Finset.mul_sum,
          ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ m))))
            (g := projThreePow m n hmn) (fun _ _ => Finset.mem_univ _)]
        have hfib_const : ∀ Z : ZMod (3 ^ m),
            ∑ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow m n hmn Y = Z),
              ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) * W_bad S2 (projThreePow m n hmn Y) =
            ((3 ^ (n - m) : ℕ) : ℝ) *
              ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) * W_bad S2 Z := by
          intro Z
          have hc :
              ∑ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow m n hmn Y = Z),
                ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) * W_bad S2 (projThreePow m n hmn Y) =
              ∑ _Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow m n hmn Y = Z),
                ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) * W_bad S2 Z :=
            Finset.sum_congr rfl fun Y hY => by rw [(Finset.mem_filter.mp hY).2]
          rw [hc, Finset.sum_const, card_projThreePow_fiber hmn Z, nsmul_eq_mul]
        simp_rw [hfib_const]
        rw [← Finset.mul_sum, ← mul_assoc,
          inv_mul_cancel₀ (show ((3 ^ (n - m) : ℕ) : ℝ) ≠ 0 by positivity), one_mul,
          Finset.sum_comm]
        apply Finset.sum_congr rfl; intro S2 _; rw [← Finset.mul_sum]
      -- Bound (c): good `L^∞` bulk term `≤ 16√2 * m^2 * Λ / √n * |E_out ∩ (YS/2, 2 YS]| / YS`.
      have hgood :
          (4 * ((3 ^ n : ℕ) : ℝ) / YS) * ∑ M ∈ Mset.filter E_out, avgGood (M : ZMod (3 ^ n)) ≤
          (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
            ((((Finset.range (⌊2 * YS⌋₊ + 1)).filter
                (fun M : ℕ => E_out M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) / YS) := by
        have hp_le : ∀ t : ℕ, syrSumProb (n - m) t ≤ Real.sqrt 2 / Real.sqrt (n : ℝ) := by
          intro t
          refine le_trans (syrSumProb_le_inv_sqrt hnm_pos t) ?_
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hn_pos), one_mul]
          have h2nm : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - m))
          have hsq := Real.sqrt_le_sqrt h2nm
          rwa [Real.sqrt_mul (by norm_num)] at hsq
        have havgG_le : ∀ Y : ZMod (3 ^ n),
            avgGood Y ≤ 4 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / (((3 ^ n : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by
          intro Y
          dsimp only [avgGood]
          set Z := projThreePow m n hmn Y
          have hsum_le :
              ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) * W_good S2 Z ≤
                (Real.sqrt 2 / Real.sqrt (n : ℝ)) * (4 * (m : ℝ) ^ 2 * Λ / ((3 ^ m : ℕ) : ℝ)) := by
            calc
              ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) * W_good S2 Z
                  ≤ ∑ S2 ∈ Finset.range (S + 1), (Real.sqrt 2 / Real.sqrt (n : ℝ)) * W_good S2 Z :=
                    Finset.sum_le_sum fun S2 _ => mul_le_mul_of_nonneg_right (hp_le _) (hWg_nn S2 Z)
              _ = (Real.sqrt 2 / Real.sqrt (n : ℝ)) * ∑ S2 ∈ Finset.range (S + 1), W_good S2 Z := by
                    rw [← Finset.mul_sum]
              _ ≤ (Real.sqrt 2 / Real.sqrt (n : ℝ)) * ∑ S2 ∈ Finset.range (Smax + 1), W_good S2 Z :=
                    mul_le_mul_of_nonneg_left
                      (Finset.sum_le_sum_of_subset_of_nonneg
                        (Finset.range_mono (by omega : S + 1 ≤ Smax + 1)) (fun S2 _ _ => hWg_nn S2 Z))
                      (by positivity)
              _ ≤ (Real.sqrt 2 / Real.sqrt (n : ℝ)) * (4 * (m : ℝ) ^ 2 * Λ / ((3 ^ m : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_left (hWg_le Z) (by positivity)
          have h3pow : ((3 ^ (n - m) : ℕ) : ℝ) * ((3 ^ m : ℕ) : ℝ) = ((3 ^ n : ℕ) : ℝ) := by
            have : 3 ^ (n - m) * 3 ^ m = 3 ^ n := by rw [← pow_add, Nat.sub_add_cancel hmn]
            exact_mod_cast this
          calc
            (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ * _
                ≤ (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ *
                    ((Real.sqrt 2 / Real.sqrt (n : ℝ)) * (4 * (m : ℝ) ^ 2 * Λ / ((3 ^ m : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = 4 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / (((3 ^ n : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by
                  rw [← h3pow]
                  field_simp [show ((3 ^ (n - m) : ℕ) : ℝ) ≠ 0 by positivity,
                    show ((3 ^ m : ℕ) : ℝ) ≠ 0 by positivity,
                    ne_of_gt (Real.sqrt_pos.mpr hn_pos)]
        have hMsub : Mset.filter E_out ⊆
            (Finset.range (⌊2 * YS⌋₊ + 1)).filter
              (fun M : ℕ => E_out M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS) := by
          intro M hM
          simp only [Mset, Finset.mem_filter, Finset.mem_range] at hM ⊢
          have hM_2YS : (M : ℝ) ≤ 2 * YS := by linarith
          exact ⟨by have := Nat.le_floor hM_2YS; omega, hM.2, hM.1.2.1, hM_2YS⟩
        have hcard_le : ((Mset.filter E_out).card : ℝ) ≤
            (((Finset.range (⌊2 * YS⌋₊ + 1)).filter
              (fun M : ℕ => E_out M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hMsub
        have hsum_G :
            ∑ M ∈ Mset.filter E_out, avgGood (M : ZMod (3 ^ n)) ≤
              ((Mset.filter E_out).card : ℝ) *
                (4 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / (((3 ^ n : ℕ) : ℝ) * Real.sqrt (n : ℝ))) := by
          refine le_trans (Finset.sum_le_sum fun M _ => havgG_le _) ?_
          rw [Finset.sum_const, nsmul_eq_mul]
        calc
          (4 * ((3 ^ n : ℕ) : ℝ) / YS) * ∑ M ∈ Mset.filter E_out, avgGood (M : ZMod (3 ^ n))
              ≤ (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
                  (((Mset.filter E_out).card : ℝ) *
                    (4 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / (((3 ^ n : ℕ) : ℝ) * Real.sqrt (n : ℝ)))) :=
                mul_le_mul_of_nonneg_left hsum_G (by positivity)
          _ = (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
                (((Mset.filter E_out).card : ℝ) / YS) := by
                field_simp [show ((3 ^ n : ℕ) : ℝ) ≠ 0 by positivity, ne_of_gt hYS_pos,
                  ne_of_gt (Real.sqrt_pos.mpr hn_pos)]
                ring
          _ ≤ (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
                ((((Finset.range (⌊2 * YS⌋₊ + 1)).filter
                  (fun M : ℕ => E_out M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) / YS) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcard_le (le_of_lt hYS_pos)) (by positivity)
      have hcomb := le_trans hcard_W (mul_le_mul_of_nonneg_left htri (by positivity))
      rw [mul_add, mul_add] at hcomb
      linarith
  -- Assemble all four terms over `S ∈ goodS`.
  have hdiv_all := div_le_div_of_nonneg_right hsplit_card (le_of_lt hX4_pos)
  rw [add_div, Finset.sum_div] at hdiv_all
  have htermA := div_le_div_of_nonneg_right (syr_atypical_sum_count_le (X := X) hn1 hC) (le_of_lt hX4_pos)
  have htermA_simp :
      (((X : ℝ) / 4) *
          (2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6)))) +
        (2 : ℝ) ^ Smax + 1) / ((X : ℝ) / 4) =
      2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) +
        (4 * (2 : ℝ) ^ Smax + 4) / (X : ℝ) := by
    field_simp [ne_of_gt hX_pos]; ring
  rw [htermA_simp] at htermA
  have hsumB := Finset.sum_le_sum hS_bound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsumB
  have hosc_tot : ∑ S ∈ goodS, osc3 m n hmn (syrSumWeight n S) ≤ η_osc :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun S _ _ => osc3_nonneg hmn _)) hosc_sum
  have hbad_tot :
      ∑ S ∈ goodS, ∑ S2 ∈ Finset.range (S + 1),
          syrSumProb (n - m) (S - S2) * ∑ Z : ZMod (3 ^ m), W_bad S2 Z ≤
        2 * (m : ℝ) / Λ := by
    have h1 :
        ∑ S ∈ goodS, ∑ S2 ∈ Finset.range (S + 1),
            syrSumProb (n - m) (S - S2) * ∑ Z : ZMod (3 ^ m), W_bad S2 Z ≤
          ∑ S ∈ Finset.range (Smax + 1), ∑ S2 ∈ Finset.range (S + 1),
            syrSumProb (n - m) (S - S2) * ∑ Z : ZMod (3 ^ m), W_bad S2 Z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun S _ _ =>
        Finset.sum_nonneg fun S2 _ => mul_nonneg (syrSumProb_nonneg _ _)
          (Finset.sum_nonneg fun Z _ => hWb_nn S2 Z))
    have hpad : ∀ S ∈ Finset.range (Smax + 1),
        ∑ S2 ∈ Finset.range (S + 1), syrSumProb (n - m) (S - S2) * ∑ Z : ZMod (3 ^ m), W_bad S2 Z =
        ∑ S2 ∈ Finset.range (Smax + 1),
          if S2 ≤ S then syrSumProb (n - m) (S - S2) * ∑ Z : ZMod (3 ^ m), W_bad S2 Z else 0 := by
      intro S hS
      have hSL : S < Smax + 1 := Finset.mem_range.mp hS
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext S2; simp only [Finset.mem_filter, Finset.mem_range]; omega
    refine le_trans h1 ?_
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    refine le_trans ?_ hWb_le
    apply Finset.sum_le_sum; intro S2 hS2
    have hS2L : S2 < Smax + 1 := Finset.mem_range.mp hS2
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hprob_sum :
        ∑ S ∈ (Finset.range (Smax + 1)).filter (fun S : ℕ => S2 ≤ S), syrSumProb (n - m) (S - S2) ≤ 1 := by
      have hbij :
          ∑ S ∈ (Finset.range (Smax + 1)).filter (fun S : ℕ => S2 ≤ S), syrSumProb (n - m) (S - S2) =
          ∑ t ∈ Finset.range (Smax + 1 - S2), syrSumProb (n - m) t := by
        refine Finset.sum_bij (fun S _ => S - S2) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro S hS; simp only [Finset.mem_filter, Finset.mem_range] at hS ⊢; omega
        · intro S₁ hS₁ S₂' hS₂' heq
          simp only [Finset.mem_filter, Finset.mem_range] at hS₁ hS₂'; omega
        · intro t ht
          have htL : t < Smax + 1 - S2 := Finset.mem_range.mp ht
          exact ⟨t + S2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      rw [hbij]
      exact sum_syrSumProb_le_one (n - m) (Smax + 1 - S2)
    have hnn : 0 ≤ ∑ Z : ZMod (3 ^ m), W_bad S2 Z := Finset.sum_nonneg fun Z _ => hWb_nn S2 Z
    calc
      (∑ S ∈ (Finset.range (Smax + 1)).filter (fun S : ℕ => S2 ≤ S), syrSumProb (n - m) (S - S2)) *
          ∑ Z : ZMod (3 ^ m), W_bad S2 Z
          ≤ 1 * ∑ Z : ZMod (3 ^ m), W_bad S2 Z := mul_le_mul_of_nonneg_right hprob_sum hnn
      _ = ∑ Z : ZMod (3 ^ m), W_bad S2 Z := one_mul _
  have h4m : 2 * (2 * (m : ℝ) / Λ) = 4 * (m : ℝ) / Λ := by ring
  dsimp only [lam] at hdiv_all ⊢
  linarith only [hdiv_all, htermA, hsumB, hosc_tot, hbad_tot, h4m]

private theorem card_filter_abs_sub_le_w (F : Finset ℕ) (c R : ℝ) (hR : 0 ≤ R) :
    ((F.filter (fun k : ℕ => |(k : ℝ) - c| ≤ R)).card : ℝ) ≤ 2 * R + 1 := by
  set s := F.filter (fun k : ℕ => |(k : ℝ) - c| ≤ R)
  by_cases hne : s.Nonempty
  · set kmin := s.min' hne
    set kmax := s.max' hne
    have hmin_le : kmin ≤ kmax := Finset.min'_le s kmax (Finset.max'_mem s hne)
    have hsub : s ⊆ Finset.Icc kmin kmax := fun k hk =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le s k hk, Finset.le_max' s k hk⟩
    have hcard : s.card ≤ kmax - kmin + 1 := by
      have h := Finset.card_le_card hsub; rw [Nat.card_Icc] at h; omega
    have hlo := (abs_le.mp (Finset.mem_filter.mp (Finset.min'_mem s hne)).2).1
    have hhi := (abs_le.mp (Finset.mem_filter.mp (Finset.max'_mem s hne)).2).2
    have hcast : (s.card : ℝ) ≤ ((kmax - kmin + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hmin_le] at hcast
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; linarith

private theorem overlap_weight_inv_sqrt_le {C : ℝ} (hC : 0 ≤ C) {X M n₁ n₂ : ℕ}
    (hX : 1 ≤ X) (hM : 1 ≤ M) (hn1 : 1 ≤ n₁) (hn2_9 : n₂ ≤ 9 * n₁) :
    ∑ n ∈ Finset.Icc n₁ n₂,
      ∑ _S ∈ ((Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
          (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ))).filter
          (fun S : ℕ => targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X),
        (1 / Real.sqrt (n : ℝ)) ≤
      45 * C + 18 := by
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set u : ℝ := Real.log ((X : ℝ) / (M : ℝ)) / Real.log 2
  set α : ℝ := 2 - Real.log 3 / Real.log 2
  have hα_gt : (2 / 5 : ℝ) < α := by dsimp only [α]; linarith [log_three_div_log_two_lt]
  have hα_pos : 0 < α := by linarith
  have hS_loc : ∀ n S : ℕ,
      targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X →
      |(S : ℝ) - (u + (n : ℝ) * (Real.log 3 / Real.log 2))| ≤ 1 := by
    intro n S ⟨hlo, hhi⟩
    have hYS_pos : 0 < targetScale n S X := by unfold targetScale; positivity
    have hlog_eq : Real.log (targetScale n S X / (M : ℝ)) =
        (u + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ)) * Real.log 2 := by
      unfold targetScale
      have hrew : ((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ) * (X : ℝ) / (M : ℝ) =
          ((X : ℝ) / (M : ℝ)) * (((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ)) := by ring
      rw [hrew, Real.log_mul (by positivity) (by positivity)]
      have hlog32 : Real.log (((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ)) =
          (n : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
        rw [Real.log_div (by positivity) (by positivity),
          Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Real.log_pow, Real.log_pow]
      rw [hlog32]
      dsimp only [u]; field_simp [ne_of_gt hlog2_pos]; ring
    have h1 : Real.log (targetScale n S X / (M : ℝ)) < Real.log 2 :=
      Real.log_lt_log (by positivity) ((div_lt_iff₀ hM_pos).mpr (by linarith))
    have h2 : -Real.log 2 ≤ Real.log (targetScale n S X / (M : ℝ)) := by
      rw [← Real.log_inv]
      apply Real.log_le_log (by positivity)
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) hM_pos]; linarith
    rw [hlog_eq] at h1 h2
    exact abs_le.mpr ⟨by nlinarith only [h1, hlog2_pos], by nlinarith only [h2, hlog2_pos]⟩
  set Rn : ℝ := (15 / 2 : ℝ) * C * Real.sqrt (n₁ : ℝ) + 5 / 2
  have hRn_nn : 0 ≤ Rn := by positivity
  have hsqrt_n2 : Real.sqrt (n₂ : ℝ) ≤ 3 * Real.sqrt (n₁ : ℝ) := by
    calc
      Real.sqrt (n₂ : ℝ) ≤ Real.sqrt (9 * (n₁ : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hn2_9)
      _ = Real.sqrt 9 * Real.sqrt (n₁ : ℝ) := Real.sqrt_mul (by norm_num) _
      _ = 3 * Real.sqrt (n₁ : ℝ) := by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let goodSOf : ℕ → Finset ℕ := fun n =>
    (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
      (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ))
  have hterm_n : ∀ n ∈ Finset.Icc n₁ n₂,
      (∑ _S ∈ (goodSOf n).filter (fun S : ℕ =>
          targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X),
        (1 / Real.sqrt (n : ℝ))) ≤
      if |(n : ℝ) - u / α| ≤ Rn then 3 / Real.sqrt (n₁ : ℝ) else 0 := by
    intro n hn
    have hn_lo : n₁ ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_hi : n ≤ n₂ := (Finset.mem_Icc.mp hn).2
    set Sn := (goodSOf n).filter (fun S : ℕ =>
      targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X)
    by_cases hne : Sn.Nonempty
    · rcases hne with ⟨S₀, hS₀⟩
      have hS₀_g : |(S₀ : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hS₀).1).2
      have hS₀_l := hS_loc n S₀ (Finset.mem_filter.mp hS₀).2
      have hC_n1 : C * Real.sqrt (n : ℝ) ≤ 3 * C * Real.sqrt (n₁ : ℝ) := by
        have hs : Real.sqrt (n : ℝ) ≤ 3 * Real.sqrt (n₁ : ℝ) :=
          le_trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hn_hi)) hsqrt_n2
        nlinarith only [hC, hs]
      have htri : |u - α * (n : ℝ)| ≤ 3 * C * Real.sqrt (n₁ : ℝ) + 1 := by
        have heq : u - α * (n : ℝ) =
            ((S₀ : ℝ) - 2 * (n : ℝ)) - ((S₀ : ℝ) - (u + (n : ℝ) * (Real.log 3 / Real.log 2))) := by
          dsimp only [α]; ring
        rw [heq]
        have h := abs_sub ((S₀ : ℝ) - 2 * (n : ℝ))
          ((S₀ : ℝ) - (u + (n : ℝ) * (Real.log 3 / Real.log 2)))
        linarith only [h, hS₀_g, hS₀_l, hC_n1]
      have hn_in : |(n : ℝ) - u / α| ≤ Rn := by
        have hrew : |(n : ℝ) - u / α| = |u - α * (n : ℝ)| / α := by
          rw [show (n : ℝ) - u / α = -((u - α * (n : ℝ)) / α) by field_simp [ne_of_gt hα_pos]; ring,
            abs_neg, abs_div, abs_of_pos hα_pos]
        rw [hrew, div_le_iff₀ hα_pos]
        have h1 : (2 / 5 : ℝ) * Rn ≤ α * Rn := by nlinarith only [hα_gt, hRn_nn]
        have h2 : 3 * C * Real.sqrt (n₁ : ℝ) + 1 = (2 / 5 : ℝ) * Rn := by dsimp only [Rn]; ring
        linarith only [htri, h1, h2]
      simp only [hn_in, ↓reduceIte]
      have hSn_sub : Sn ⊆ (goodSOf n).filter
          (fun S : ℕ => |(S : ℝ) - (u + (n : ℝ) * (Real.log 3 / Real.log 2))| ≤ 1) := by
        intro S hS; simp only [Sn, Finset.mem_filter] at hS ⊢; exact ⟨hS.1, hS_loc n S hS.2⟩
      have hSn_card : (Sn.card : ℝ) ≤ 3 := by
        have h1 : (Sn.card : ℝ) ≤
            (((goodSOf n).filter
              (fun S : ℕ => |(S : ℝ) - (u + (n : ℝ) * (Real.log 3 / Real.log 2))| ≤ 1)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hSn_sub
        have h2 := card_filter_abs_sub_le_w (goodSOf n)
          (u + (n : ℝ) * (Real.log 3 / Real.log 2)) 1 (by norm_num)
        linarith only [h1, h2]
      have hn1_pos : (0 : ℝ) < Real.sqrt (n₁ : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [Finset.sum_const, nsmul_eq_mul]
      have hinv : 1 / Real.sqrt (n : ℝ) ≤ 1 / Real.sqrt (n₁ : ℝ) :=
        one_div_le_one_div_of_le hn1_pos (Real.sqrt_le_sqrt (Nat.cast_le.mpr hn_lo))
      calc
        (Sn.card : ℝ) * (1 / Real.sqrt (n : ℝ))
            ≤ 3 * (1 / Real.sqrt (n₁ : ℝ)) :=
              mul_le_mul hSn_card hinv (by positivity) (by norm_num)
        _ = 3 / Real.sqrt (n₁ : ℝ) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      split_ifs <;> positivity
  calc
    ∑ n ∈ Finset.Icc n₁ n₂,
        ∑ _S ∈ (goodSOf n).filter (fun S : ℕ =>
            targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X),
          (1 / Real.sqrt (n : ℝ))
        ≤ ∑ n ∈ Finset.Icc n₁ n₂,
            if |(n : ℝ) - u / α| ≤ Rn then 3 / Real.sqrt (n₁ : ℝ) else 0 :=
          Finset.sum_le_sum hterm_n
    _ = (((Finset.Icc n₁ n₂).filter (fun n : ℕ => |(n : ℝ) - u / α| ≤ Rn)).card : ℝ) *
          (3 / Real.sqrt (n₁ : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Rn + 1) * (3 / Real.sqrt (n₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right (card_filter_abs_sub_le_w _ (u / α) Rn hRn_nn) (by positivity)
    _ = 45 * C + 18 / Real.sqrt (n₁ : ℝ) := by
          dsimp only [Rn]
          field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (n₁ : ℝ)))]
          ring
    _ ≤ 45 * C + 18 := by
          have hsq1 : (1 : ℝ) ≤ Real.sqrt (n₁ : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
          have hdiv : 18 / Real.sqrt (n₁ : ℝ) ≤ 18 := div_le_self (by norm_num) hsq1
          linarith only [hdiv]

/-- **Lemma 3.1 (`1 / √n`-Weighted Scale-Overlap Lemma)**:
exact `n`-averaged scale-overlap bound over `n ∈ [⌊(log_2 X)/20⌋, ⌊(log_2 X)/5⌋]` with
weight `1 / √n`, matching the bulk factor of `syr_pushforward_dyadic_weakL2_bound`. -/
theorem syr_scale_average_inv_sqrt_le_logRatio {C : ℝ} (hC : 0 ≤ C) (N₀ B : ℕ) (hB : 1 ≤ B) :
    ∃ X₁ : ℕ, 16 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      let L : ℝ := Real.log (X : ℝ) / Real.log 2
      let n₁ : ℕ := ⌊L / 20⌋₊
      let n₂ : ℕ := ⌊L / 5⌋₊
      N₀ ≤ n₁ ∧ 20 ≤ n₁ ∧ n₁ ≤ n₂ ∧ n₂ ≤ 9 * n₁ ∧
      (∀ n ∈ Finset.Icc n₁ n₂,
        8 * 2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ X ∧
        2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ * B < X / 2 ∧
        ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ ⌊(9 / 20 : ℝ) * L⌋₊) ∧
      (1 / 10 : ℝ) * harmonicSum X ≤ ((n₂ - n₁ + 1 : ℕ) : ℝ) ∧
      ∀ E : ℕ → Prop,
        (∑ n ∈ Finset.Icc n₁ n₂,
          ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
              (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
            (1 / Real.sqrt (n : ℝ)) *
              ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                  (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                    (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X)) /
          ((n₂ - n₁ + 1 : ℕ) : ℝ) ≤
        20 * (45 * C + 18) * logRatio E X := by
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  rcases syr_scale_average_le_logRatio hC N₀ B hB with ⟨X₁_base, hX₁_base16, hbase⟩
  let Lmin : ℝ := max 1000 (10000 * (C + 2) ^ 2)
  let X₁ : ℕ := max X₁_base (⌈Real.exp (Lmin * Real.log 2)⌉₊ + 1)
  refine ⟨X₁, le_trans hX₁_base16 (le_max_left _ _), fun X hX => ?_⟩
  intro L n₁ n₂
  have hX_base : X₁_base ≤ X := le_trans (le_max_left _ _) hX
  have hX16 : 16 ≤ X := le_trans hX₁_base16 hX_base
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hbase X hX_base with ⟨hn1_N0, hn1_20, hn1_le_n2, hn2_le_9n1, hpow_bounds, hharm_le, _⟩
  refine ⟨hn1_N0, hn1_20, hn1_le_n2, hn2_le_9n1, hpow_bounds, hharm_le, fun E => ?_⟩
  have hL_ge : Lmin ≤ L := by
    have hXexp : Real.exp (Lmin * Real.log 2) ≤ (X : ℝ) := by
      have h1 : ⌈Real.exp (Lmin * Real.log 2)⌉₊ ≤ X :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hX)
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
    have hlog := Real.log_le_log (Real.exp_pos _) hXexp
    rw [Real.log_exp] at hlog
    dsimp only [L]
    exact (le_div_iff₀ hlog2_pos).mpr hlog
  have hL_1000 : 1000 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_C : 10000 * (C + 2) ^ 2 ≤ L := le_trans (le_max_right _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hn1_lo : L / 25 ≤ (n₁ : ℝ) := by have := Nat.lt_floor_add_one (L / 20); linarith
  have hn2_hi : (n₂ : ℝ) ≤ L / 5 := Nat.floor_le (by positivity)
  have hCsqrt_le : ∀ n : ℕ, n ≤ n₂ → C * Real.sqrt (n : ℝ) ≤ L / 100 := by
    intro n hn
    have hsq_n : Real.sqrt (n : ℝ) ≤ Real.sqrt L :=
      Real.sqrt_le_sqrt (by linarith [show (n : ℝ) ≤ (n₂ : ℝ) from Nat.cast_le.mpr hn])
    have hC2_le : C + 2 ≤ Real.sqrt L / 100 := by
      have hsq : (C + 2) ^ 2 ≤ (Real.sqrt L / 100) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (le_of_lt hL_pos)]; linarith
      have hnn : 0 ≤ Real.sqrt L / 100 := by positivity
      nlinarith only [hsq, hnn, hC]
    have hmul : C * Real.sqrt (n : ℝ) ≤ (Real.sqrt L / 100) * Real.sqrt L :=
      mul_le_mul (by linarith) hsq_n (Real.sqrt_nonneg _) (by positivity)
    rwa [div_mul_eq_mul_div, Real.mul_self_sqrt (le_of_lt hL_pos)] at hmul
  have hYS_window : ∀ n ∈ Finset.Icc n₁ n₂,
      ∀ S : ℕ, |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
        1 ≤ targetScale n S X / 2 ∧ 2 * targetScale n S X ≤ (X : ℝ) := by
    intro n hn S hS
    have hn_lo : n₁ ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_hi : n ≤ n₂ := (Finset.mem_Icc.mp hn).2
    have hCs := hCsqrt_le n hn_hi
    have hS_lo : 2 * (n : ℝ) - C * Real.sqrt (n : ℝ) ≤ (S : ℝ) := by linarith [(abs_le.mp hS).1]
    have hS_hi : (S : ℝ) ≤ 2 * (n : ℝ) + C * Real.sqrt (n : ℝ) := by linarith [(abs_le.mp hS).2]
    have hn_ge : L / 25 ≤ (n : ℝ) := le_trans hn1_lo (Nat.cast_le.mpr hn_lo)
    have hn_le : (n : ℝ) ≤ L / 5 := le_trans (Nat.cast_le.mpr hn_hi) hn2_hi
    have hYS_pos : 0 < targetScale n S X := by unfold targetScale; positivity
    have hlogYS : Real.log (targetScale n S X) =
        (L + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ)) * Real.log 2 := by
      unfold targetScale
      rw [Real.log_mul (by positivity) (ne_of_gt hX_pos),
        Real.log_div (by positivity) (by positivity),
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Real.log_pow, Real.log_pow]
      dsimp only [L]; field_simp [ne_of_gt hlog2_pos]; ring
    constructor
    · have hlog_ge : Real.log 2 ≤ Real.log (targetScale n S X) := by
        rw [hlogYS]
        have h3_nn : 0 ≤ (n : ℝ) * (Real.log 3 / Real.log 2) :=
          mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt hlog2_pos))
        have hcoef : 1 ≤ L + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ) := by
          linarith only [hL_1000, h3_nn, hS_hi, hn_le, hCs]
        nlinarith only [hcoef, hlog2_pos]
      have h2le := (Real.log_le_log_iff (by norm_num) hYS_pos).mp hlog_ge
      linarith
    · have hlog_le : Real.log (2 * targetScale n S X) ≤ Real.log (X : ℝ) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hYS_pos), hlogYS]
        have hlogX_eq : Real.log (X : ℝ) = L * Real.log 2 := by
          dsimp only [L]; rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]
        rw [hlogX_eq]
        have h1 : (n : ℝ) * (Real.log 3 / Real.log 2) ≤ (8 / 5 : ℝ) * (n : ℝ) := by
          nlinarith only [log_three_div_log_two_lt, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
        have hcoef : 1 + (L + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ)) ≤ L := by
          linarith only [h1, hS_lo, hn_ge, hCs, hL_1000]
        nlinarith only [hcoef, hlog2_pos]
      exact (Real.log_le_log_iff (by positivity) hX_pos).mp hlog_le
  let goodSOf : ℕ → Finset ℕ := fun n =>
    (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
      (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ))
  let W : ℕ → ℝ := fun M =>
    ∑ n ∈ Finset.Icc n₁ n₂,
      ∑ _S ∈ (goodSOf n).filter (fun S : ℕ =>
          targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X),
        (1 / Real.sqrt (n : ℝ))
  have hswap :
      ∑ n ∈ Finset.Icc n₁ n₂,
        ∑ S ∈ goodSOf n,
          (1 / Real.sqrt (n : ℝ)) *
            ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                  (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
      2 * ∑ M ∈ (Finset.Icc 1 X).filter E, ((1 : ℝ) / (M : ℝ)) * W M := by
    have hstep1 :
        ∑ n ∈ Finset.Icc n₁ n₂,
          ∑ S ∈ goodSOf n,
            (1 / Real.sqrt (n : ℝ)) *
              ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                  (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                    (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
        ∑ n ∈ Finset.Icc n₁ n₂,
          ∑ S ∈ goodSOf n,
            ∑ M ∈ (Finset.Icc 1 X).filter E,
              if targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X then
                2 * ((1 : ℝ) / (M : ℝ)) * (1 / Real.sqrt (n : ℝ))
              else 0 := by
      apply Finset.sum_le_sum; intro n hn
      apply Finset.sum_le_sum; intro S hS
      rcases hYS_window n hn S (Finset.mem_filter.mp hS).2 with ⟨hlo1, hhiX⟩
      have hYS_pos : 0 < targetScale n S X := by unfold targetScale; positivity
      have hflt_eq :
          (Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
            (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
              (M : ℝ) ≤ 2 * targetScale n S X) =
          ((Finset.Icc 1 X).filter E).filter
            (fun M : ℕ => targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X) := by
        ext M; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨_, hEM, hMlo, hMhi⟩
          have hM1 : 1 ≤ M := by exact_mod_cast le_of_lt (by linarith : (1 : ℝ) < (M : ℝ))
          have hMX : M ≤ X := by exact_mod_cast (by linarith : (M : ℝ) ≤ (X : ℝ))
          exact ⟨⟨⟨hM1, hMX⟩, hEM⟩, hMlo, hMhi⟩
        · rintro ⟨⟨_, hEM⟩, hMlo, hMhi⟩
          exact ⟨by have := Nat.le_floor hMhi; omega, hEM, hMlo, hMhi⟩
      rw [hflt_eq, ← Finset.sum_filter]
      have hlhs_sum :
          (1 / Real.sqrt (n : ℝ)) *
            (((((Finset.Icc 1 X).filter E).filter
                (fun M : ℕ => targetScale n S X / 2 < (M : ℝ) ∧
                  (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) =
          ∑ _M ∈ ((Finset.Icc 1 X).filter E).filter
              (fun M : ℕ => targetScale n S X / 2 < (M : ℝ) ∧
                (M : ℝ) ≤ 2 * targetScale n S X),
            (1 / Real.sqrt (n : ℝ)) / targetScale n S X := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hlhs_sum]
      apply Finset.sum_le_sum; intro M hM
      simp only [Finset.mem_filter, Finset.mem_Icc] at hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM.1.1.1
      have hinv : 1 / targetScale n S X ≤ 2 * (1 / (M : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ hYS_pos hM_pos]; linarith [hM.2.2]
      have hmul := mul_le_mul_of_nonneg_right hinv (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (n : ℝ))
      linarith [show (1 / Real.sqrt (n : ℝ)) / targetScale n S X =
          (1 / targetScale n S X) * (1 / Real.sqrt (n : ℝ)) by ring,
        show 2 * ((1 : ℝ) / (M : ℝ)) * (1 / Real.sqrt (n : ℝ)) =
          (2 * (1 / (M : ℝ))) * (1 / Real.sqrt (n : ℝ)) by ring]
    refine le_trans hstep1 (le_of_eq ?_)
    have hinner : ∀ n : ℕ,
        ∑ S ∈ goodSOf n,
          ∑ M ∈ (Finset.Icc 1 X).filter E,
            (if targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X then
              2 * ((1 : ℝ) / (M : ℝ)) * (1 / Real.sqrt (n : ℝ))
            else 0) =
        ∑ M ∈ (Finset.Icc 1 X).filter E,
          ∑ S ∈ goodSOf n,
            (if targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X then
              2 * ((1 : ℝ) / (M : ℝ)) * (1 / Real.sqrt (n : ℝ))
            else 0) := fun _ => Finset.sum_comm
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro M _
    dsimp only [W]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _
    rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S _; ring
  have hsum_le :
      2 * ∑ M ∈ (Finset.Icc 1 X).filter E, ((1 : ℝ) / (M : ℝ)) * W M ≤
        2 * (45 * C + 18) * logWeight E X := by
    have hmul :
        ∑ M ∈ (Finset.Icc 1 X).filter E, ((1 : ℝ) / (M : ℝ)) * W M ≤
          ∑ M ∈ (Finset.Icc 1 X).filter E, (45 * C + 18) * ((1 : ℝ) / (M : ℝ)) := by
      apply Finset.sum_le_sum; intro M hM
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
      have hW : W M ≤ 45 * C + 18 :=
        overlap_weight_inv_sqrt_le hC (by omega) hM1 (le_trans (by decide : 1 ≤ 20) hn1_20) hn2_le_9n1
      have hinv : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
      nlinarith only [hW, hinv]
    calc
      2 * ∑ M ∈ (Finset.Icc 1 X).filter E, ((1 : ℝ) / (M : ℝ)) * W M
          ≤ 2 * ∑ M ∈ (Finset.Icc 1 X).filter E, (45 * C + 18) * ((1 : ℝ) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = 2 * (45 * C + 18) * logWeight E X := by
            unfold logWeight; rw [← Finset.mul_sum]; ring
  have htot := le_trans hswap hsum_le
  have hspan_pos : (0 : ℝ) < ((n₂ - n₁ + 1 : ℕ) : ℝ) := by positivity
  have hHX_pos : 0 < harmonicSum X := harmonicSum_pos (by omega)
  calc
    (∑ n ∈ Finset.Icc n₁ n₂,
        ∑ S ∈ goodSOf n,
          (1 / Real.sqrt (n : ℝ)) *
            ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                  (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X)) /
        ((n₂ - n₁ + 1 : ℕ) : ℝ)
        ≤ (2 * (45 * C + 18) * logWeight E X) / ((n₂ - n₁ + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right htot (le_of_lt hspan_pos)
    _ ≤ (2 * (45 * C + 18) * logWeight E X) / ((1 / 10 : ℝ) * harmonicSum X) :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity) (logWeight_nonneg E X))
            (by positivity) hharm_le
    _ = 20 * (45 * C + 18) * logRatio E X := by
          unfold logRatio; field_simp [ne_of_gt hHX_pos]; ring

end WeakL2Pushforward

end
