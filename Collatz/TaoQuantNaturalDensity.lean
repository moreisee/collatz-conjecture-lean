module

public import Collatz.TaoWeakL2Pushforward
public import Collatz.TaoNaturalDensity
public import Collatz.Density
public import Collatz.LogDensity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Natural-Density Strengthenings of Tao's Collatz Theorem (Upgrades A & B)

Built unconditionally on `Collatz.TaoWeakL2Pushforward` and `Collatz.TaoNaturalDensity`
using purely finite `Finset` sums and strictly standard Lean foundations
`{propext, Classical.choice, Quot.sound}`:

1. **Upgrade A — Superpolynomial Natural-Density Savings for Every `n^ε`**:
   - `korec_power_saving_49_50`: `#{n ∈ [1, X] | n^(49/50) ≤ collatzMin n} ≤ C₀ * X^(49/50)`,
     via `LogDensity.compOddCount_Lhalf_moment` and `Density.comp_telescoping_bound`.
   - `superpoly_odd_induction_step`: `θ ↦ (94/100) * θ` single-`n` weak-`L²` pushforward step
     with linear exponent shift `A ↦ 2 * A + 6` and zero-loss `√X`-split dyadic-to-prefix lift.
   - `tao_natural_density_superpoly_rpow`:
     `∀ ε > 0, ∀ A : ℕ, ∃ C > 0, ∀ X ≥ 2, #{n ∈ [1, X] | (n : ℝ)^ε ≤ collatzMin n} ≤ C * X / (Real.log X)^A`.
   - `tao_natural_density_superpoly_rpow_ap`: identical superpolynomial savings in every
     arithmetic progression `a * n + b` (`a ≥ 1`).

2. **Upgrade B — Sharp Polynomial Quantitative Log-to-Natural Coupling**:
   - `upperNatDensity_le_rpow_upperLogDensity_of_bounded_syr_inv`:
     `∀ ε > 0, ∃ C > 0, ∀ B ≥ 1, ∀ E (odd, B-bounded Syracuse-forward-invariant),`
     `upperNatDensity E ≤ C * (upperLogDensity E)^(1/2 - ε)` (uniform in `B`).
   - `upperNatDensity_le_rpow_upperLogDensity` (Syracuse-inv odd),
     `upperNatDensity_le_rpow_upperLogDensity_of_collatz_inv` (Collatz-inv on all `ℕ`),
     and `upperNatDensity_backwardTree_le_rpow_upperLogDensity` (uniform on `BackwardTree m`).
   - `tao_cutoff_natural_density_poly_log`:
     `∀ ε > 0, ∃ C > 0, ∀ N₀ ≥ 2, upperNatDensity {n | ∀ k, N₀ < collatzIter k n} ≤ C * (Real.log N₀)^(-1/10 + ε)`.
   - `tao_delayed_cutoff_natural_density_poly_log`: delayed-cutoff version with factor `(9/2)^(K/2)`.
-/

@[expose] public section

/-!
## 1. Shared Elementary `log`/Power Bounds & `collatzMin` Orbit Monotonicity
-/

section Helpers

open scoped Classical

private theorem log_le_rpow_div {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ x ^ δ / δ := by
  have hx_pos : 0 < x := by linarith
  have h1 : δ * Real.log x ≤ Real.exp (δ * Real.log x) := by
    have := Real.add_one_le_exp (δ * Real.log x); linarith
  have h2 : Real.exp (δ * Real.log x) = x ^ δ := by
    rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  rw [h2] at h1
  exact (le_div_iff₀ hδ).mpr (by linarith)

private theorem log_pow_le_const_mul_rpow (A : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ A ≤ K * x ^ β := by
  cases A with
  | zero =>
    refine ⟨1, by norm_num, fun x hx => ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow hx (le_of_lt hβ)
  | succ A' =>
    set A := A' + 1
    have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos A')
    set δ : ℝ := β / (A : ℝ)
    have hδ_pos : 0 < δ := div_pos hβ hA_pos
    refine ⟨(1 / δ) ^ A, by positivity, fun x hx => ?_⟩
    have hx_pos : 0 < x := by linarith
    have hlog := log_le_rpow_div hδ_pos hx
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hpow := pow_le_pow_left₀ hlog_nn hlog A
    have hrhs : (x ^ δ / δ) ^ A = (1 / δ) ^ A * x ^ β := by
      rw [div_pow, ← Real.rpow_natCast (x ^ δ) A, ← Real.rpow_mul (le_of_lt hx_pos)]
      have harg : δ * (A : ℝ) = β := div_mul_cancel₀ β (ne_of_gt hA_pos)
      rw [harg, one_div_pow, div_eq_mul_inv, mul_comm, one_div]
    rwa [hrhs] at hpow

private theorem compIter_exists_collatzIter (k n : ℕ) :
    ∃ t : ℕ, compIter k n = collatzIter t n := by
  induction k generalizing n with
  | zero => exact ⟨0, by simp [compIter_zero, collatzIter_zero]⟩
  | succ k ih =>
    rw [compIter_succ]
    rcases ih (compStep n) with ⟨t, ht⟩
    by_cases heven : n % 2 = 0
    · refine ⟨t + 1, ?_⟩
      rw [ht, collatzIter_add, collatzIter_succ, collatzIter_zero,
        ← compStep_eq_collatzStep_of_even heven]
    · have hodd : n % 2 = 1 := by omega
      refine ⟨t + 2, ?_⟩
      rw [ht, collatzIter_add, ← compStep_eq_collatzIter_two_of_odd hodd]

private theorem collatzMin_le_compIter (k n : ℕ) : collatzMin n ≤ compIter k n := by
  rcases compIter_exists_collatzIter k n with ⟨t, ht⟩
  rw [ht]
  exact Nat.sInf_le ⟨t, rfl⟩

private theorem collatzMin_le_collatzMin_collatzIter (k n : ℕ) :
    collatzMin n ≤ collatzMin (collatzIter k n) := by
  rw [le_collatzMin_iff]
  intro j
  rw [← collatzIter_add]
  exact Nat.sInf_le ⟨j + k, rfl⟩

private theorem collatzMin_le_collatzMin_syracuseIter {n N : ℕ} (hodd : Odd N) :
    collatzMin N ≤ collatzMin (syracuseIter n N) := by
  rw [← collatzIter_syracuseCollatzSteps (Nat.odd_iff.mp hodd) n]
  exact collatzMin_le_collatzMin_collatzIter _ _

private theorem syracuseIter_odd_of_pos_q {n N : ℕ} (hn : 1 ≤ n) : Odd (syracuseIter n N) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [syracuseIter_succ', Nat.odd_iff]
  exact syracuseStep_mod_two _

private theorem rpow_log_small_le {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → Real.log x ≤ K * x ^ β := by
  refine ⟨1 / β, by positivity, fun x hx => ?_⟩
  have h := log_le_rpow_div hβ hx
  rwa [div_eq_mul_inv, mul_comm, ← one_div] at h

private theorem exists_pow_le_of_lt_one_q {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hε : 0 < ε) :
    ∃ r : ℕ, q ^ r ≤ ε := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · exact ⟨1, by simp; linarith⟩
  · have hinv : 1 < q⁻¹ := one_lt_inv₀ hq_pos |>.mpr hq1
    have hlog_pos : 0 < Real.log q⁻¹ := Real.log_pos hinv
    set r : ℕ := ⌈max 0 (Real.log (1 / ε)) / Real.log q⁻¹⌉₊
    refine ⟨r, ?_⟩
    have hr_ge : Real.log (1 / ε) ≤ (r : ℝ) * Real.log q⁻¹ := by
      have h1 : max 0 (Real.log (1 / ε)) / Real.log q⁻¹ ≤ (r : ℝ) := Nat.le_ceil _
      have h2 := (div_le_iff₀ hlog_pos).mp h1
      linarith [le_max_right (0 : ℝ) (Real.log (1 / ε))]
    have hexp := Real.exp_le_exp.mpr hr_ge
    rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by positivity), inv_pow] at hexp
    rw [one_div] at hexp
    exact (inv_le_inv₀ hε (pow_pos hq_pos r)).mp hexp

end Helpers

/-!
## 2. Upgrade A: Superpolynomial Natural-Density Savings for Every `n^ε`
-/

section UpgradeA

open scoped Classical

private theorem rhoHalf_lt_966 : rhoHalf < (966 / 1000 : ℝ) := by
  unfold rhoHalf
  rw [div_lt_iff₀ (by positivity)]
  have hsqrt3 : Real.sqrt 3 < (17321 / 10000 : ℝ) := by
    have hsq : (3 : ℝ) < (17321 / 10000 : ℝ) ^ 2 := by norm_num
    have h := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hsqrt2 : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    have hsq : (14142 / 10000 : ℝ) ^ 2 < 2 := by norm_num
    have h := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by norm_num)] at h
  nlinarith only [hsqrt3, hsqrt2]

private theorem two_rpow_inv75_mul_rhoHalf_lt :
    (2 : ℝ) ^ (1 / 75 : ℝ) * rhoHalf < (98 / 100 : ℝ) := by
  have hrho_pos : 0 < rhoHalf := rhoHalf_pos
  have hpow75 : ((2 : ℝ) ^ (1 / 75 : ℝ) * rhoHalf) ^ (75 : ℕ) < ((98 / 100 : ℝ)) ^ (75 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 75 : ℝ)) 75, ← Real.rpow_mul (by norm_num)]
    have h1 : (1 / 75 : ℝ) * (75 : ℕ) = 1 := by norm_num
    rw [h1, Real.rpow_one]
    have h2 : rhoHalf ^ (75 : ℕ) < (966 / 1000 : ℝ) ^ (75 : ℕ) :=
      pow_lt_pow_left₀ rhoHalf_lt_966 (le_of_lt hrho_pos) (by decide)
    have h3 : (2 : ℝ) * (966 / 1000 : ℝ) ^ (75 : ℕ) < (98 / 100 : ℝ) ^ (75 : ℕ) := by norm_num
    linarith
  by_contra hge
  push Not at hge
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 98 / 100) hge 75
  linarith

/-- **Proposition 2.1 (Power-Saving Korec Base Case at `θ₀ = 49/50`)**:
there exists `C₀ > 0` such that for all `X ≥ 1`,
`#{n ∈ [1, X] | (n : ℝ)^(49/50) ≤ collatzMin n} ≤ C₀ * X^(49/50)`. -/
theorem korec_power_saving_49_50 :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (collatzMin n : ℝ))).card : ℝ) ≤
        C₀ * (X : ℝ) ^ ((49 : ℝ) / 50) := by
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  set Xmin : ℕ := 2 ^ 100
  have hbig : ∀ X : ℕ, Xmin ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (collatzMin n : ℝ))).card : ℝ) ≤
        7 * (X : ℝ) ^ ((49 : ℝ) / 50) := by
    intro X hX
    have hX1 : 1 ≤ X := le_trans (Nat.one_le_pow 100 2 (by decide)) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    set L : ℝ := Real.log (X : ℝ) / Real.log 2
    have hL_ge100 : (100 : ℝ) ≤ L := by
      have h1 : ((2 ^ 100 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      have hlog := Real.log_le_log (by positivity) h1
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      dsimp only [L]
      exact (le_div_iff₀ hlog2_pos).mpr (by push_cast at hlog; linarith)
    set k : ℕ := ⌊(3 / 4 : ℝ) * L⌋₊
    have hk_le : (k : ℝ) ≤ (3 / 4 : ℝ) * L := Nat.floor_le (by linarith)
    have hk_gt : (3 / 4 : ℝ) * L - 1 < (k : ℝ) := by
      have := Nat.lt_floor_add_one ((3 / 4 : ℝ) * L); linarith
    have hk_ge74 : 74 ≤ k := by
      have hR : (74 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast hR
    have h2k_le_X34 : ((2 ^ k : ℕ) : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
      have hlhs : ((2 ^ k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hrhs : (X : ℝ) ^ ((3 : ℝ) / 4) = Real.exp (((3 / 4 : ℝ) * L) * Real.log 2) := by
        rw [Real.rpow_def_of_pos hX_pos]
        congr 1; dsimp only [L]; field_simp [ne_of_gt hlog2_pos]
      rw [hlhs, hrhs]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk_le (le_of_lt hlog2_pos))
    have hX_le_2k : (X : ℝ) ≤ (2 : ℝ) ^ ((4 / 3 : ℝ) * ((k : ℝ) + 1)) := by
      have hlhs : (X : ℝ) = Real.exp (L * Real.log 2) := by
        dsimp only [L]; rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos), Real.exp_log hX_pos]
      have hrhs : (2 : ℝ) ^ ((4 / 3 : ℝ) * ((k : ℝ) + 1)) =
          Real.exp (((4 / 3 : ℝ) * ((k : ℝ) + 1)) * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      rw [hlhs, hrhs]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlog2_pos))
    have hX150_le : (X : ℝ) ^ ((1 : ℝ) / 50) ≤ 2 * (2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)) := by
      have h1 : (X : ℝ) ^ ((1 : ℝ) / 50) ≤ ((2 : ℝ) ^ ((4 / 3 : ℝ) * ((k : ℝ) + 1))) ^ ((1 : ℝ) / 50) :=
        Real.rpow_le_rpow (le_of_lt hX_pos) hX_le_2k (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have harg : (4 / 3 : ℝ) * ((k : ℝ) + 1) * (1 / 50 : ℝ) = (2 / 75 : ℝ) + (2 / 75 : ℝ) * (k : ℝ) := by ring
      rw [harg, Real.rpow_add (by norm_num)] at h1
      have h2_75 : (2 : ℝ) ^ (2 / 75 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h2_75
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)) := by positivity
      nlinarith only [h1, h2_75, hnn]
    let Bbad : Finset (Fin (2 ^ k)) :=
      (Finset.univ : Finset (Fin (2 ^ k))).filter
        (fun r => (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ)) ≤
          Real.sqrt ((3 : ℝ) ^ compOddCount k r.1 / (2 : ℝ) ^ k))
    set Xcut : ℕ := ⌊(X : ℝ) ^ ((49 : ℝ) / 50)⌋₊
    have hsub :
        (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (collatzMin n : ℝ)) ⊆
          Finset.Icc 1 Xcut ∪
          (Finset.Icc 1 X).filter (fun n : ℕ => ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ ∈ Bbad) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_union]
      by_cases hsm : n ≤ Xcut
      · left; exact Finset.mem_Icc.mpr ⟨hn.1.1, hsm⟩
      · right
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, ?_⟩
        simp only [Bbad, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [compOddCount_mod]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1.1
        have hn_gt_cut : (X : ℝ) ^ ((49 : ℝ) / 50) < (n : ℝ) := by
          have h1 : Xcut + 1 ≤ n := by omega
          have h2 : (X : ℝ) ^ ((49 : ℝ) / 50) < (Xcut : ℝ) + 1 := Nat.lt_floor_add_one _
          have h3 : ((Xcut : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h1
          linarith
        -- Set `L0 := ⌊n^(49/50)⌋₊`; check `k ≤ L0` and `L0 ≤ compIter i n`.
        set L0 : ℕ := ⌊(n : ℝ) ^ ((49 : ℝ) / 50)⌋₊
        have hL0_le : ∀ i < k, L0 ≤ compIter i n := by
          intro i _
          have h1 : L0 ≤ collatzMin n := Nat.floor_le_of_le hn.2
          exact le_trans h1 (collatzMin_le_compIter i n)
        have hk_le_L0 : k ≤ L0 := by
          have hn49 : (X : ℝ) ^ ((2401 : ℝ) / 2500) < (n : ℝ) ^ ((49 : ℝ) / 50) := by
            have h1 := Real.rpow_lt_rpow (by positivity) hn_gt_cut (by norm_num : (0 : ℝ) < 49 / 50)
            rw [← Real.rpow_mul (le_of_lt hX_pos)] at h1
            have harg : (49 / 50 : ℝ) * (49 / 50 : ℝ) = 2401 / 2500 := by norm_num
            rwa [harg] at h1
          have hL_le_X12 : (k : ℝ) + 1 ≤ (X : ℝ) ^ ((2401 : ℝ) / 2500) := by
            have hlogX := log_le_rpow_div (δ := 1 / 2) (by norm_num) (by exact_mod_cast hX1 : (1 : ℝ) ≤ (X : ℝ))
            have hL_le : L ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
              dsimp only [L]
              have h1 : Real.log (X : ℝ) / Real.log 2 ≤ Real.log (X : ℝ) / (69 / 100 : ℝ) :=
                div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hX1)) (by norm_num)
                  (le_of_lt log_two_gt_069)
              have h2 : Real.log (X : ℝ) / (69 / 100 : ℝ) ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) / (69 / 100 : ℝ) :=
                div_le_div_of_nonneg_right (by linarith only [hlogX]) (by norm_num)
              have hnn : (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by positivity
              linarith only [h1, h2, hnn]
            have hX12_ge4 : (4 : ℝ) ≤ (X : ℝ) ^ ((1151 : ℝ) / 2500) := by
              have h1 : ((2 ^ 100 : ℕ) : ℝ) ^ ((1151 : ℝ) / 2500) ≤ (X : ℝ) ^ ((1151 : ℝ) / 2500) :=
                Real.rpow_le_rpow (by positivity) (by exact_mod_cast hX) (by norm_num)
              have h2 : (4 : ℝ) ≤ ((2 ^ 100 : ℕ) : ℝ) ^ ((1151 : ℝ) / 2500) := by
                rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 100,
                  ← Real.rpow_mul (by norm_num)]
                rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; norm_num)
              exact le_trans h2 h1
            have hprod : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1151 : ℝ) / 2500) =
                (X : ℝ) ^ ((2401 : ℝ) / 2500) := by
              rw [← Real.rpow_add hX_pos]; congr 1; norm_num
            have hX12_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
              Real.one_le_rpow (by exact_mod_cast hX1) (by norm_num)
            have h4X12 : 4 * (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((2401 : ℝ) / 2500) := by
              rw [← hprod]; nlinarith only [hX12_ge4, hX12_ge1]
            linarith only [hk_le, hL_ge100, hL_le, h4X12]
          have hlt : (k : ℝ) < (L0 : ℝ) + 1 := by
            have hfl := Nat.lt_floor_add_one ((n : ℝ) ^ ((49 : ℝ) / 50))
            linarith only [hL_le_X12, hn49, hfl]
          have hnat : k < L0 + 1 := by exact_mod_cast hlt
          omega
        set m := compOddCount k n
        have hm_le_L0 : m ≤ L0 := le_trans (compOddCount_le k n) hk_le_L0
        have hL0_pos : 0 < L0 := by omega
        have htele := comp_telescoping_bound k n L0 hL0_le
        have hbern := three_mul_add_one_pow_le hm_le_L0
        have hlin : 2 ^ k * compIter k n ≤ 2 * 3 ^ m * n := by
          have h1 : (2 ^ k * compIter k n) * L0 ^ m ≤ (2 * 3 ^ m * n) * L0 ^ m := by
            calc
              (2 ^ k * compIter k n) * L0 ^ m = 2 ^ k * L0 ^ m * compIter k n := by ring
              _ ≤ (3 * L0 + 1) ^ m * n := htele
              _ ≤ (2 * (3 * L0) ^ m) * n := Nat.mul_le_mul_right n hbern
              _ = (2 * 3 ^ m * n) * L0 ^ m := by rw [mul_pow]; ring
          exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hL0_pos)
        have hlinR : (2 : ℝ) ^ k * (compIter k n : ℝ) ≤ 2 * (3 : ℝ) ^ m * (n : ℝ) := by
          exact_mod_cast hlin
        have hcomp_ge : (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (compIter k n : ℝ) :=
          le_trans hn.2 (Nat.cast_le.mpr (collatzMin_le_compIter k n))
        have h2k_le : (2 : ℝ) ^ k * (n : ℝ) ^ ((49 : ℝ) / 50) ≤ 2 * (3 : ℝ) ^ m * (n : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hcomp_ge (by positivity)) hlinR
        have hn_split : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 50) * (n : ℝ) ^ ((49 : ℝ) / 50) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h2k_le2 : (2 : ℝ) ^ k ≤ 2 * (3 : ℝ) ^ m * (n : ℝ) ^ ((1 : ℝ) / 50) := by
          have hpos : (0 : ℝ) < (n : ℝ) ^ ((49 : ℝ) / 50) := by positivity
          have h2k_le' : (2 : ℝ) ^ k * (n : ℝ) ^ ((49 : ℝ) / 50) ≤
              (2 * (3 : ℝ) ^ m * (n : ℝ) ^ ((1 : ℝ) / 50)) * (n : ℝ) ^ ((49 : ℝ) / 50) := by
            calc
              (2 : ℝ) ^ k * (n : ℝ) ^ ((49 : ℝ) / 50) ≤ 2 * (3 : ℝ) ^ m * (n : ℝ) := h2k_le
              _ = 2 * (3 : ℝ) ^ m * ((n : ℝ) ^ ((1 : ℝ) / 50) * (n : ℝ) ^ ((49 : ℝ) / 50)) := by rw [← hn_split]
              _ = (2 * (3 : ℝ) ^ m * (n : ℝ) ^ ((1 : ℝ) / 50)) * (n : ℝ) ^ ((49 : ℝ) / 50) := by ring
          exact le_of_mul_le_mul_right h2k_le' hpos
        have hn150_le : (n : ℝ) ^ ((1 : ℝ) / 50) ≤ (X : ℝ) ^ ((1 : ℝ) / 50) :=
          Real.rpow_le_rpow (le_of_lt hn_pos) (Nat.cast_le.mpr hn.1.2) (by norm_num)
        have h2k_le3 : (2 : ℝ) ^ k ≤ 4 * (3 : ℝ) ^ m * (2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)) := by
          have h1 := le_trans hn150_le hX150_le
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (3 : ℝ) ^ m)
          linarith only [h2k_le2, h2]
        have hdiv_ge : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(2 / 75 : ℝ) * (k : ℝ)) ≤
            (3 : ℝ) ^ m / (2 : ℝ) ^ k := by
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)) := by positivity
          rw [le_div_iff₀ h2k_pos]
          have hneg : (2 : ℝ) ^ (-(2 / 75 : ℝ) * (k : ℝ)) = ((2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)))⁻¹ := by
            rw [show -(2 / 75 : ℝ) * (k : ℝ) = -((2 / 75 : ℝ) * (k : ℝ)) by ring, Real.rpow_neg (by norm_num)]
          rw [hneg]
          have hmul := mul_le_mul_of_nonneg_right h2k_le3 (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)))⁻¹)
          have hrhs_simp :
              4 * (3 : ℝ) ^ m * (2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)) *
                ((1 / 4 : ℝ) * ((2 : ℝ) ^ ((2 / 75 : ℝ) * (k : ℝ)))⁻¹) = (3 : ℝ) ^ m := by
            field_simp [ne_of_gt h2e_pos]
          linarith only [hmul, hrhs_simp]
        have hsq := Real.sqrt_le_sqrt hdiv_ge
        have hlhs_sq : Real.sqrt ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(2 / 75 : ℝ) * (k : ℝ))) =
            (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ)) := by
          have hsq_eq : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(2 / 75 : ℝ) * (k : ℝ)) =
              ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ))) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ))) 2,
              ← Real.rpow_mul (by norm_num)]
            congr 1; norm_num
            congr 1; push_cast; ring
          rw [hsq_eq, Real.sqrt_sq (by positivity)]
        rwa [hlhs_sq] at hsq
    -- Bound `Bbad.card / 2^k` via `LogDensity.compOddCount_Lhalf_moment`.
    have hBbad_ratio : (Bbad.card : ℝ) / (2 : ℝ) ^ k ≤ 2 * (98 / 100 : ℝ) ^ k := by
      have hmom := compOddCount_Lhalf_moment k
      have hmarkov : (Bbad.card : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ))) ≤
          ∑ r : Fin (2 ^ k), Real.sqrt ((3 : ℝ) ^ compOddCount k r.1 / (2 : ℝ) ^ k) := by
        calc
          (Bbad.card : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ)))
              = ∑ _r ∈ Bbad, ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r ∈ Bbad, Real.sqrt ((3 : ℝ) ^ compOddCount k r.1 / (2 : ℝ) ^ k) :=
                Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
          _ ≤ ∑ r : Fin (2 ^ k), Real.sqrt ((3 : ℝ) ^ compOddCount k r.1 / (2 : ℝ) ^ k) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => Real.sqrt_nonneg _)
      have hdiv := div_le_div_of_nonneg_right hmarkov (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
      rw [mul_div_right_comm, hmom] at hdiv
      have hinv : (Bbad.card : ℝ) / (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ ((1 / 75 : ℝ) * (k : ℝ)) * rhoHalf ^ k := by
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ)) := by positivity
        have h1 := (le_div_iff₀ hpos).mpr hdiv
        have hrhs : rhoHalf ^ k / ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 75 : ℝ) * (k : ℝ))) =
            2 * (2 : ℝ) ^ ((1 / 75 : ℝ) * (k : ℝ)) * rhoHalf ^ k := by
          rw [show -(1 / 75 : ℝ) * (k : ℝ) = -((1 / 75 : ℝ) * (k : ℝ)) by ring,
            Real.rpow_neg (by norm_num)]
          field_simp [show (2 : ℝ) ^ ((1 / 75 : ℝ) * (k : ℝ)) ≠ 0 by positivity]
        rwa [hrhs] at h1
      have hpow_rew : (2 : ℝ) ^ ((1 / 75 : ℝ) * (k : ℝ)) * rhoHalf ^ k =
          ((2 : ℝ) ^ (1 / 75 : ℝ) * rhoHalf) ^ k := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 75 : ℝ)) k, ← Real.rpow_mul (by norm_num)]
      rw [mul_assoc, hpow_rew] at hinv
      have hbase := pow_le_pow_left₀ (mul_nonneg (by positivity) (le_of_lt rhoHalf_pos))
        (le_of_lt two_rpow_inv75_mul_rhoHalf_lt) k
      linarith only [hinv, hbase]
    -- Show `(98/100)^k ≤ 2 * X^(-1/50)`.
    have h98_le : (98 / 100 : ℝ) ^ k ≤ 2 * (X : ℝ) ^ (-(1 : ℝ) / 50) := by
      have hstep : (98 / 100 : ℝ) ^ (75 : ℕ) < (1 / 4 : ℝ) := by norm_num
      have hlog_step : 75 * Real.log (98 / 100 : ℝ) ≤ -2 * Real.log 2 := by
        have h1 := Real.log_le_log (by positivity) (le_of_lt hstep)
        rw [Real.log_pow, one_div, Real.log_inv,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h1
        push_cast at h1; linarith only [h1]
      have hk_log : (k : ℝ) * Real.log (98 / 100 : ℝ) ≤ Real.log 2 - (1 / 50 : ℝ) * Real.log (X : ℝ) := by
        have h98_neg : Real.log (98 / 100 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
        have h1 : (k : ℝ) * Real.log (98 / 100 : ℝ) ≤ ((3 / 4 : ℝ) * L - 1) * Real.log (98 / 100 : ℝ) :=
          mul_le_mul_of_nonpos_right (le_of_lt hk_gt) (le_of_lt h98_neg)
        have h2 : (3 / 4 : ℝ) * L * Real.log (98 / 100 : ℝ) ≤ -(1 / 50 : ℝ) * Real.log (X : ℝ) := by
          have hL_pos : 0 < L := by linarith only [hL_ge100]
          have hdiv : Real.log (98 / 100 : ℝ) ≤ -(2 / 75 : ℝ) * Real.log 2 := by linarith only [hlog_step]
          have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) * L)
          have hrew : (3 / 4 : ℝ) * L * (-(2 / 75 : ℝ) * Real.log 2) = -(1 / 50 : ℝ) * Real.log (X : ℝ) := by
            dsimp only [L]; field_simp [ne_of_gt hlog2_pos]; ring
          linarith only [hmul, hrew]
        have h3 : -Real.log (98 / 100 : ℝ) ≤ Real.log 2 := by
          have h98_gt : (1 / 2 : ℝ) ≤ 98 / 100 := by norm_num
          have h := Real.log_le_log (by norm_num) h98_gt
          rw [one_div, Real.log_inv] at h; linarith only [h]
        linarith only [h1, h2, h3]
      have hlhs : (98 / 100 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (98 / 100 : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hrhs : 2 * (X : ℝ) ^ (-(1 : ℝ) / 50) = Real.exp (Real.log 2 - (1 / 50 : ℝ) * Real.log (X : ℝ)) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num), Real.rpow_def_of_pos hX_pos]
        have harg : Real.log (X : ℝ) * (-(1 : ℝ) / 50) = -((1 / 50 : ℝ) * Real.log (X : ℝ)) := by ring
        rw [harg, Real.exp_neg, ← div_eq_mul_inv]
      rw [hlhs, hrhs]
      exact Real.exp_le_exp.mpr hk_log
    -- Combine cardinality bounds.
    have hcard_nat :
        ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (collatzMin n : ℝ))).card ≤
          Xcut + Bbad.card * (X / 2 ^ k + 1) := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (Finset.Icc 1 Xcut)
        ((Finset.Icc 1 X).filter (fun n : ℕ => ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ ∈ Bbad))
      have h3 : (Finset.Icc 1 Xcut).card ≤ Xcut := by rw [Nat.card_Icc]; omega
      have h4 := card_filter_mod_le X (2 ^ k) (Nat.two_pow_pos k) Bbad
      omega
    have hcardR :
        (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (collatzMin n : ℝ))).card : ℝ) ≤
          (Xcut : ℝ) + (Bbad.card : ℝ) * (((X / 2 ^ k : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_nat
    have hXcut_le : (Xcut : ℝ) ≤ (X : ℝ) ^ ((49 : ℝ) / 50) := Nat.floor_le (by positivity)
    have hdiv_le : ((X / 2 ^ k : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ k := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X (2 ^ k)
    have hterm2 : (Bbad.card : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ ((49 : ℝ) / 50) := by
      have h1 : (Bbad.card : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) ≤ ((Bbad.card : ℝ) / (2 : ℝ) ^ k) * (X : ℝ) := by
        calc
          (Bbad.card : ℝ) * ((X / 2 ^ k : ℕ) : ℝ)
              ≤ (Bbad.card : ℝ) * ((X : ℝ) / (2 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
          _ = ((Bbad.card : ℝ) / (2 : ℝ) ^ k) * (X : ℝ) := by ring
      have h2 : ((Bbad.card : ℝ) / (2 : ℝ) ^ k) * (X : ℝ) ≤
          (2 * (2 * (X : ℝ) ^ (-(1 : ℝ) / 50))) * (X : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hX_pos)
        linarith only [hBbad_ratio, h98_le]
      have h3 : (2 * (2 * (X : ℝ) ^ (-(1 : ℝ) / 50))) * (X : ℝ) = 4 * (X : ℝ) ^ ((49 : ℝ) / 50) := by
        have hX1' : (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        calc
          (2 * (2 * (X : ℝ) ^ (-(1 : ℝ) / 50))) * (X : ℝ)
              = 4 * ((X : ℝ) ^ (-(1 : ℝ) / 50) * (X : ℝ) ^ (1 : ℝ)) := by rw [← hX1']; ring
          _ = 4 * (X : ℝ) ^ (-(1 : ℝ) / 50 + 1) := by rw [← Real.rpow_add hX_pos]
          _ = 4 * (X : ℝ) ^ ((49 : ℝ) / 50) := by norm_num
      linarith only [h1, h2, h3]
    have hterm3 : (Bbad.card : ℝ) ≤ (X : ℝ) ^ ((49 : ℝ) / 50) := by
      have hB_le : (Bbad.card : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        have h : Bbad.card ≤ 2 ^ k := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (2 ^ k))) _
        exact_mod_cast h
      have h34_49 : (X : ℝ) ^ ((3 : ℝ) / 4) ≤ (X : ℝ) ^ ((49 : ℝ) / 50) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num)
      linarith only [hB_le, h2k_le_X34, h34_49]
    have hcardR' :
        (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (collatzMin n : ℝ))).card : ℝ) ≤
          (Xcut : ℝ) + (Bbad.card : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) + (Bbad.card : ℝ) := by
      rw [mul_add, mul_one, ← add_assoc] at hcardR; exact hcardR
    have hnn49 : (0 : ℝ) ≤ (X : ℝ) ^ ((49 : ℝ) / 50) := by positivity
    linarith only [hcardR', hXcut_le, hterm2, hterm3, hnn49]
  -- Absorb small `1 ≤ X < Xmin` into `C₀`.
  refine ⟨max 7 (Xmin : ℝ), by positivity, fun X hX => ?_⟩
  by_cases hXbig : Xmin ≤ X
  · have h1 := hbig X hXbig
    have hle : (7 : ℝ) ≤ max 7 (Xmin : ℝ) := le_max_left _ _
    have hnn : (0 : ℝ) ≤ (X : ℝ) ^ ((49 : ℝ) / 50) := by positivity
    exact le_trans h1 (mul_le_mul_of_nonneg_right hle hnn)
  · have hcard : (((Finset.Icc 1 X).filter
        (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (collatzMin n : ℝ))).card : ℝ) ≤ (Xmin : ℝ) := by
      have h : ((Finset.Icc 1 X).filter
          (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (collatzMin n : ℝ))).card ≤ Xmin := by
        have := Finset.card_filter_le (Finset.Icc 1 X)
          (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (collatzMin n : ℝ))
        rw [Nat.card_Icc] at this; omega
      exact_mod_cast h
    have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((49 : ℝ) / 50) :=
      Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
    have hle : (Xmin : ℝ) ≤ max 7 (Xmin : ℝ) := le_max_right _ _
    have hnn : (0 : ℝ) ≤ max 7 (Xmin : ℝ) := by positivity
    calc
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => (n : ℝ) ^ ((49 : ℝ) / 50) ≤ (collatzMin n : ℝ))).card : ℝ)
          ≤ (Xmin : ℝ) := hcard
      _ ≤ max 7 (Xmin : ℝ) := hle
      _ = max 7 (Xmin : ℝ) * 1 := (mul_one _).symm
      _ ≤ max 7 (Xmin : ℝ) * (X : ℝ) ^ ((49 : ℝ) / 50) := mul_le_mul_of_nonneg_left hge1 hnn

/-- Zero-loss dyadic-to-prefix lift for `O(X / (log X)^A)` (splits at `√X`). -/
private theorem dyadic_to_prefix_superpoly {E : ℕ → Prop} [DecidablePred E] {A : ℕ} {K : ℝ} {X₀ : ℕ}
    (hK : 0 ≤ K) (hX₀ : 4 ≤ X₀)
    (hdyad : ∀ X : ℕ, X₀ ≤ X →
      (((Finset.Ioc (X / 2) X).filter E).card : ℝ) ≤ K * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter E).card : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨Ksqrt, hKsqrt_pos, hsqrt_log⟩ := log_pow_le_const_mul_rpow A (β := 1 / 2) (by norm_num)
  -- For `X ≥ X₀^2`, split `[1, X]` at `⌊√X⌋₊` and cover `(⌊√X⌋₊, X]` by dyadic intervals `(Y/2, Y]`.
  have hlarge : ∀ X : ℕ, X₀ ^ 2 ≤ X →
      (((Finset.Icc 1 X).filter E).card : ℝ) ≤
        (2 ^ (A + 1) * K + Ksqrt) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    intro X hX
    have hX4 : 4 ≤ X := by nlinarith only [hX₀, hX]
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    -- Strong induction on `Y ≤ X`: `|(Icc 1 Y).filter E| ≤ √X + 2^(A+1) * K * Y / (log X)^A`.
    have hind : ∀ Y : ℕ, Y ≤ X →
        (((Finset.Icc 1 Y).filter E).card : ℝ) ≤
          Real.sqrt (X : ℝ) + 2 * ((2 : ℝ) ^ A * K / (Real.log (X : ℝ)) ^ A) * (Y : ℝ) := by
      intro Y
      induction Y using Nat.strongRecOn with
      | ind Y ih =>
        intro hYX
        by_cases hsm : (Y : ℝ) ≤ Real.sqrt (X : ℝ)
        · have hcard : (((Finset.Icc 1 Y).filter E).card : ℝ) ≤ (Y : ℝ) := by
            have := Finset.card_filter_le (Finset.Icc 1 Y) E
            rw [Nat.card_Icc] at this; exact_mod_cast (by omega : ((Finset.Icc 1 Y).filter E).card ≤ Y)
          have hnn : 0 ≤ 2 * ((2 : ℝ) ^ A * K / (Real.log (X : ℝ)) ^ A) * (Y : ℝ) := by positivity
          linarith
        · push Not at hsm
          have hY_ge_X0 : X₀ ≤ Y := by
            have hsq : ((X₀ : ℝ)) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hX
            have hrt : (X₀ : ℝ) ≤ Real.sqrt (X : ℝ) := by
              rw [← Real.sqrt_sq (Nat.cast_nonneg X₀)]; exact Real.sqrt_le_sqrt hsq
            have hlt : (X₀ : ℝ) < (Y : ℝ) := lt_of_le_of_lt hrt hsm
            exact_mod_cast le_of_lt hlt
          have hY_pos : 0 < Y := by omega
          have hhalf_lt : Y / 2 < Y := by omega
          have hih := ih (Y / 2) hhalf_lt (by omega)
          have hpart : Finset.Icc 1 Y = Finset.Icc 1 (Y / 2) ∪ Finset.Ioc (Y / 2) Y := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
          have hdisj : Disjoint (Finset.Icc 1 (Y / 2)) (Finset.Ioc (Y / 2) Y) := by
            rw [Finset.disjoint_left]
            intro k h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
          have hcard_add :
              (((Finset.Icc 1 Y).filter E).card : ℝ) =
                (((Finset.Icc 1 (Y / 2)).filter E).card : ℝ) +
                (((Finset.Ioc (Y / 2) Y).filter E).card : ℝ) := by
            rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
              (Finset.disjoint_filter_filter hdisj), Nat.cast_add]
          have hlogY : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
            have h1 := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) (le_of_lt hsm)
            rw [Real.log_sqrt (le_of_lt hX_pos)] at h1; linarith
          have hdy := hdyad Y hY_ge_X0
          have hdy' : (((Finset.Ioc (Y / 2) Y).filter E).card : ℝ) ≤
              ((2 : ℝ) ^ A * K / (Real.log (X : ℝ)) ^ A) * (Y : ℝ) := by
            have hpow : ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A ≤ (Real.log (Y : ℝ)) ^ A :=
              pow_le_pow_left₀ (by positivity) hlogY A
            have hdiv : K * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A ≤
                K * (Y : ℝ) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
            have hrew : K * (Y : ℝ) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A =
                ((2 : ℝ) ^ A * K / (Real.log (X : ℝ)) ^ A) * (Y : ℝ) := by
              rw [mul_pow, one_div_pow]
              field_simp [ne_of_gt (pow_pos hlogX_pos A)]
            linarith
          have hY2_le : ((Y / 2 : ℕ) : ℝ) ≤ (Y : ℝ) / 2 := by
            have : (Y / 2) * 2 ≤ Y := Nat.div_mul_le_self Y 2
            have hR : ((Y / 2 : ℕ) : ℝ) * 2 ≤ (Y : ℝ) := by exact_mod_cast this
            linarith
          have hcoef_nn : 0 ≤ (2 : ℝ) ^ A * K / (Real.log (X : ℝ)) ^ A := by positivity
          have hmul : 2 * ((2 : ℝ) ^ A * K / (Real.log (X : ℝ)) ^ A) * ((Y / 2 : ℕ) : ℝ) ≤
              ((2 : ℝ) ^ A * K / (Real.log (X : ℝ)) ^ A) * (Y : ℝ) := by
            nlinarith only [hY2_le, hcoef_nn]
          linarith
    have hX_bound := hind X le_rfl
    have hrt_bound : Real.sqrt (X : ℝ) ≤ Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have h1 := hsqrt_log (X : ℝ) (by exact_mod_cast (by omega : 1 ≤ X))
      rw [← Real.sqrt_eq_rpow] at h1
      rw [le_div_iff₀ (pow_pos hlogX_pos A)]
      have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt (le_of_lt hX_pos)
      calc
        Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ A
            ≤ Real.sqrt (X : ℝ) * (Ksqrt * Real.sqrt (X : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = Ksqrt * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
        _ = Ksqrt * (X : ℝ) := by rw [hsq]
    have hrew : 2 * ((2 : ℝ) ^ A * K / (Real.log (X : ℝ)) ^ A) * (X : ℝ) +
        Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
        (2 ^ (A + 1) * K + Ksqrt) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      rw [pow_succ]; ring
    linarith
  -- Absorb small `2 ≤ X < X₀^2`.
  set Cbig : ℝ := 2 ^ (A + 1) * K + Ksqrt
  set Csmall : ℝ := (Real.log ((X₀ ^ 2 : ℕ) : ℝ)) ^ A + 1
  refine ⟨max Cbig Csmall + 1, by positivity, fun X hX2 => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hXbig : X₀ ^ 2 ≤ X
  · have h1 := hlarge X hXbig
    have hle : Cbig ≤ max Cbig Csmall + 1 := by linarith [le_max_left Cbig Csmall]
    have hnn : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
    calc
      (((Finset.Icc 1 X).filter E).card : ℝ)
          ≤ Cbig * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by linarith [show Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A = Cbig * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) by ring]
      _ ≤ (max Cbig Csmall + 1) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := mul_le_mul_of_nonneg_right hle hnn
      _ = (max Cbig Csmall + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
  · have hXlt : X ≤ X₀ ^ 2 := by omega
    have hcard : (((Finset.Icc 1 X).filter E).card : ℝ) ≤ (X : ℝ) := by
      have := Finset.card_filter_le (Finset.Icc 1 X) E
      rw [Nat.card_Icc] at this; exact_mod_cast (by omega : ((Finset.Icc 1 X).filter E).card ≤ X)
    have hlog_le : (Real.log (X : ℝ)) ^ A ≤ Csmall := by
      have h1 : Real.log (X : ℝ) ≤ Real.log ((X₀ ^ 2 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hXlt)
      have h2 := pow_le_pow_left₀ (le_of_lt hlogX_pos) h1 A
      dsimp only [Csmall]; linarith
    have h1_le : (1 : ℝ) ≤ (max Cbig Csmall + 1) / (Real.log (X : ℝ)) ^ A := by
      rw [one_le_div (pow_pos hlogX_pos A)]
      linarith [le_max_right Cbig Csmall]
    have hmul := mul_le_mul_of_nonneg_right h1_le (Nat.cast_nonneg X)
    linarith [show (max Cbig Csmall + 1) / (Real.log (X : ℝ)) ^ A * (X : ℝ) =
      (max Cbig Csmall + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ A by ring]

/-- Scale bounds and two-predicate pushforward implication for `superpoly_odd_induction_step`. -/
private theorem superpoly_odd_scale_and_step
    {θ C : ℝ} {X n : ℕ}
    (hθ0 : 0 < θ)
    (hX_2_100 : 2 ^ 100 ≤ X)
    (hL_1000 : 1000 ≤ Real.log (X : ℝ) / Real.log 2)
    (hn_le : (n : ℝ) ≤ (Real.log (X : ℝ) / Real.log 2) / 5)
    (hn_ge : (Real.log (X : ℝ) / Real.log 2) / 5 - 1 < (n : ℝ))
    (hn_ge100 : 100 ≤ n)
    (hCsqrt_le_L200 : C * Real.sqrt (n : ℝ) ≤ (Real.log (X : ℝ) / Real.log 2) / 200)
    (h8pow : 8 * 2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ X) :
    (∀ S : ℕ, |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
        2 * targetScale n S X ≤ (X : ℝ) ^ ((93 : ℝ) / 100) ∧
        (X : ℝ) ^ ((1 : ℝ) / 2) ≤ targetScale n S X) ∧
    (∀ N ∈ dyadicOdd X,
        (Odd N ∧ (N : ℝ) ^ ((94 / 100 : ℝ) * θ) ≤ (collatzMin N : ℝ)) →
        |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
        Odd (syracuseIter n N) ∧ (syracuseIter n N : ℝ) ^ θ ≤ (collatzMin (syracuseIter n N) : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.two_pow_pos 100) hX_2_100)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.log (X : ℝ) / Real.log 2
  have hYS_bounds : ∀ S : ℕ, |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
      2 * targetScale n S X ≤ (X : ℝ) ^ ((93 : ℝ) / 100) ∧
      (X : ℝ) ^ ((1 : ℝ) / 2) ≤ targetScale n S X := by
    intro S hS
    have hS_lo : 2 * (n : ℝ) - C * Real.sqrt (n : ℝ) ≤ (S : ℝ) := by linarith [(abs_le.mp hS).1]
    have hS_hi : (S : ℝ) ≤ 2 * (n : ℝ) + C * Real.sqrt (n : ℝ) := by linarith [(abs_le.mp hS).2]
    have hYS_pos : 0 < targetScale n S X := by unfold targetScale; positivity
    have hlogYS : Real.log (targetScale n S X) =
        (L + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ)) * Real.log 2 := by
      unfold targetScale
      rw [Real.log_mul (by positivity) (ne_of_gt hX_pos),
        Real.log_div (by positivity) (by positivity),
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Real.log_pow, Real.log_pow]
      dsimp only [L]; field_simp [ne_of_gt hlog2_pos]; ring
    constructor
    · have hlog_le : Real.log (2 * targetScale n S X) ≤ Real.log ((X : ℝ) ^ ((93 : ℝ) / 100)) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hYS_pos), hlogYS, Real.log_rpow hX_pos]
        have hlogX_eq : Real.log (X : ℝ) = L * Real.log 2 := by
          dsimp only [L]; rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]
        rw [hlogX_eq]
        have h32 := log_three_div_log_two_lt
        have h1 : (n : ℝ) * (Real.log 3 / Real.log 2) ≤ (8 / 5 : ℝ) * (n : ℝ) := by
          nlinarith only [h32, hn_pos]
        have hcoef : 1 + (L + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ)) ≤ (93 / 100 : ℝ) * L := by
          linarith only [h1, hS_lo, hn_ge, hCsqrt_le_L200, hL_1000]
        nlinarith only [hcoef, hlog2_pos]
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
    · have hlog_ge : Real.log ((X : ℝ) ^ ((1 : ℝ) / 2)) ≤ Real.log (targetScale n S X) := by
        rw [hlogYS, Real.log_rpow hX_pos]
        have hlogX_eq : Real.log (X : ℝ) = L * Real.log 2 := by
          dsimp only [L]; rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]
        rw [hlogX_eq]
        have h32 := log_three_div_log_two_gt
        have h1 : (3 / 2 : ℝ) * (n : ℝ) ≤ (n : ℝ) * (Real.log 3 / Real.log 2) := by
          nlinarith only [h32, hn_pos]
        have hcoef : (1 / 2 : ℝ) * L ≤ L + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ) := by
          linarith only [h1, hS_hi, hn_le, hCsqrt_le_L200, hL_1000]
        nlinarith only [hcoef, hlog2_pos]
      exact (Real.log_le_log_iff (by positivity) hYS_pos).mp hlog_ge
  refine ⟨hYS_bounds, fun N hN_dyad hEN hS_cond => ?_⟩
  refine ⟨syracuseIter_odd_of_pos_q (by omega), ?_⟩
  set S := (syracuseVals n N).sum
  set M := syracuseIter n N
  have hS_le_Smax : S ≤ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ :=
    Nat.le_floor (by linarith [(abs_le.mp hS_cond).2])
  have h8_2S : 8 * 2 ^ S ≤ X :=
    le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hS_le_Smax)) h8pow
  have h3n_le_YS : 8 * ((3 ^ n : ℕ) : ℝ) ≤ targetScale n S X := by
    unfold targetScale
    have h2pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
    have h8R : 8 * ((2 ^ S : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h8_2S
    nlinarith only [h8R, show (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) by positivity]
  have hN_Ioc := (Finset.mem_filter.mp hN_dyad).1
  have hN_lo : X / 2 < N := (Finset.mem_Ioc.mp hN_Ioc).1
  have hN_hi : N ≤ X := (Finset.mem_Ioc.mp hN_Ioc).2
  have hM_le_2YS : (M : ℝ) ≤ 2 * targetScale n S X := by
    have haff := syracuseIter_affine_eq n N
    have hc_lt : syrAffineConst (syracuseVals n N) < 3 ^ n * 2 ^ S := by
      have h := syrAffineConst_lt (syracuseVals n N); rwa [syracuseVals_length] at h
    have haffR : ((2 ^ S : ℕ) : ℝ) * (M : ℝ) =
        ((3 ^ n : ℕ) : ℝ) * (N : ℝ) + (syrAffineConst (syracuseVals n N) : ℝ) := by
      exact_mod_cast haff
    have hcR : (syrAffineConst (syracuseVals n N) : ℝ) < ((3 ^ n : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) := by
      exact_mod_cast hc_lt
    have h2pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
    have hNR : (N : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hN_hi
    have hM_YS : (M : ℝ) ≤ targetScale n S X + ((3 ^ n : ℕ) : ℝ) := by
      unfold targetScale
      have hmul : ((2 ^ S : ℕ) : ℝ) *
          (((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ) * (X : ℝ) + ((3 ^ n : ℕ) : ℝ)) =
          ((3 ^ n : ℕ) : ℝ) * (X : ℝ) + ((3 ^ n : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) := by
        field_simp [ne_of_gt h2pos]
      nlinarith only [haffR, hcR, hNR, hmul, h2pos, show (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) by positivity]
    linarith only [hM_YS, h3n_le_YS, show (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) by positivity]
  have hM_le_X93 : (M : ℝ) ≤ (X : ℝ) ^ ((93 : ℝ) / 100) :=
    le_trans hM_le_2YS (hYS_bounds S hS_cond).1
  have hM_rpow : (M : ℝ) ^ θ ≤ (X : ℝ) ^ ((93 / 100 : ℝ) * θ) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_X93 (le_of_lt hθ0)
    rwa [← Real.rpow_mul (le_of_lt hX_pos)] at h1
  have hN_gt_half : (X : ℝ) / 2 ≤ (N : ℝ) := by
    have : X ≤ 2 * N := by omega
    have hR : (X : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast this
    linarith
  have hX_margin : (X : ℝ) ^ ((93 / 100 : ℝ) * θ) ≤ ((X : ℝ) / 2) ^ ((94 / 100 : ℝ) * θ) := by
    rw [Real.div_rpow (le_of_lt hX_pos) (by norm_num),
      le_div_iff₀ (by positivity)]
    have h2_le : (2 : ℝ) ^ ((94 / 100 : ℝ) * θ) ≤ (X : ℝ) ^ ((1 / 100 : ℝ) * θ) := by
      have h2_100 : (2 : ℝ) ^ (100 : ℝ) ≤ (X : ℝ) := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact_mod_cast hX_2_100
      have h1 := Real.rpow_le_rpow (by positivity) h2_100 (by positivity : (0 : ℝ) ≤ (1 / 100 : ℝ) * θ)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have harg : (100 : ℝ) * ((1 / 100 : ℝ) * θ) = θ := by ring
      rw [harg] at h1
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) h1
    have hadd : (X : ℝ) ^ ((93 / 100 : ℝ) * θ) * (X : ℝ) ^ ((1 / 100 : ℝ) * θ) =
        (X : ℝ) ^ ((94 / 100 : ℝ) * θ) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    rw [← hadd]
    exact mul_le_mul_of_nonneg_left h2_le (by positivity)
  have hN_rpow : ((X : ℝ) / 2) ^ ((94 / 100 : ℝ) * θ) ≤ (N : ℝ) ^ ((94 / 100 : ℝ) * θ) :=
    Real.rpow_le_rpow (by positivity) hN_gt_half (by positivity)
  have hmin_le : (collatzMin N : ℝ) ≤ (collatzMin M : ℝ) :=
    Nat.cast_le.mpr (collatzMin_le_collatzMin_syracuseIter hEN.1)
  linarith only [hM_rpow, hX_margin, hN_rpow, hEN.2, hmin_le]

/-- Bulk-term bound (`Term 5`) for `superpoly_odd_induction_step`. -/
private theorem superpoly_odd_bulk_bound
    (E_out : ℕ → Prop) [DecidablePred E_out] {A X n m : ℕ} {C K_ih : ℝ}
    (hKih_pos : 0 < K_ih) (hC_nn : 0 ≤ C)
    (hIH_bound : ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 1 Y).filter E_out).card : ℝ) ≤ K_ih * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (2 * A + 6))
    (hX_2_100 : 2 ^ 100 ≤ X)
    (hn_ge100 : 100 ≤ n) (hm1 : 1 ≤ m)
    (hm_le_logX : (m : ℝ) ≤ Real.log (X : ℝ))
    (hC_le_m : C ≤ (m : ℝ))
    (hYS_lo : ∀ S : ℕ, |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
      (X : ℝ) ^ ((1 : ℝ) / 2) ≤ targetScale n S X) :
    (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * (m : ℝ) ^ (A + 2) / Real.sqrt (n : ℝ)) *
      ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
          (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
        ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
            (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧
              (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
    (96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6)) / (Real.log (X : ℝ)) ^ A := by
  have hX4 : 4 ≤ X := le_trans (show 2 ^ 2 ≤ 2 ^ 100 from Nat.pow_le_pow_right (by decide) (by decide)) hX_2_100
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrt_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    have h4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
    have h := Real.sqrt_le_sqrt h4
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  set Λ : ℝ := (m : ℝ) ^ (A + 2)
  set gS := (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
    (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ))
  have htermS : ∀ S ∈ gS,
      ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
          (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧
            (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
      2 * K_ih * (2 : ℝ) ^ (2 * A + 6) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by
    intro S hS
    have hS_cond := (Finset.mem_filter.mp hS).2
    have hYS_ge_rt : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ targetScale n S X := hYS_lo S hS_cond
    have hYS_pos : 0 < targetScale n S X := by unfold targetScale; positivity
    set Y := ⌊2 * targetScale n S X⌋₊
    have hY_ge_rt : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (Y : ℝ) := by
      have h1 : 2 * targetScale n S X - 1 < (Y : ℝ) := by
        have := Nat.lt_floor_add_one (2 * targetScale n S X); linarith
      linarith only [h1, hYS_ge_rt, hrt_ge2]
    have hY2 : 2 ≤ Y := by exact_mod_cast (le_trans hrt_ge2 hY_ge_rt)
    have hsub :
        (Finset.range (Y + 1)).filter
          (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧
            (M : ℝ) ≤ 2 * targetScale n S X) ⊆
        (Finset.Icc 1 Y).filter E_out := by
      intro M hM
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hM ⊢
      have hM1 : 1 ≤ M := by
        have hgt : (1 : ℝ) < (M : ℝ) := by linarith only [hM.2.2.1, hYS_ge_rt, hrt_ge2]
        exact_mod_cast le_of_lt hgt
      exact ⟨⟨hM1, by omega⟩, hM.2.1⟩
    have hcard_Y :
        (((Finset.range (Y + 1)).filter
          (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧
            (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) ≤
        K_ih * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (2 * A + 6) :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hIH_bound Y hY2)
    have hY_le : (Y : ℝ) ≤ 2 * targetScale n S X := Nat.floor_le (by positivity)
    have hlogY : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hY_ge_rt
      rwa [Real.log_rpow hX_pos] at h1
    have hpow_log : ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (2 * A + 6) ≤ (Real.log (Y : ℝ)) ^ (2 * A + 6) :=
      pow_le_pow_left₀ (by positivity) hlogY (2 * A + 6)
    have hdiv :
        K_ih * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (2 * A + 6) / targetScale n S X ≤
          2 * K_ih * (2 : ℝ) ^ (2 * A + 6) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by
      have h1 : K_ih * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (2 * A + 6) ≤
          K_ih * (2 * targetScale n S X) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (2 * A + 6) := by
        calc
          K_ih * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (2 * A + 6)
              ≤ K_ih * (2 * targetScale n S X) / (Real.log (Y : ℝ)) ^ (2 * A + 6) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY_le (le_of_lt hKih_pos)) (by positivity)
          _ ≤ K_ih * (2 * targetScale n S X) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (2 * A + 6) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_log
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hYS_pos)
      have hrew : K_ih * (2 * targetScale n S X) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (2 * A + 6) /
          targetScale n S X =
          2 * K_ih * (2 : ℝ) ^ (2 * A + 6) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by
        rw [mul_pow, one_div_pow]
        field_simp [ne_of_gt hYS_pos, ne_of_gt (pow_pos hlogX_pos (2 * A + 6))]
      linarith only [h2, hrew]
    exact le_trans (div_le_div_of_nonneg_right hcard_Y (le_of_lt hYS_pos)) hdiv
  have hgS_card : (gS.card : ℝ) ≤ 3 * (m : ℝ) * Real.sqrt (n : ℝ) := by
    have h1 : (gS.card : ℝ) ≤ 2 * (C * Real.sqrt (n : ℝ)) + 1 := by
      by_cases hne : gS.Nonempty
      · set kmin := gS.min' hne
        set kmax := gS.max' hne
        have hmin_le : kmin ≤ kmax := Finset.min'_le gS kmax (Finset.max'_mem gS hne)
        have hsub : gS ⊆ Finset.Icc kmin kmax := fun S hS =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le gS S hS, Finset.le_max' gS S hS⟩
        have hc : gS.card ≤ kmax - kmin + 1 := by
          have h := Finset.card_le_card hsub; rw [Nat.card_Icc] at h; omega
        have hlo := (abs_le.mp (Finset.mem_filter.mp (Finset.min'_mem gS hne)).2).1
        have hhi := (abs_le.mp (Finset.mem_filter.mp (Finset.max'_mem gS hne)).2).2
        have hcR : (gS.card : ℝ) ≤ ((kmax - kmin + 1 : ℕ) : ℝ) := by exact_mod_cast hc
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hmin_le] at hcR
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith only [h1, hC_le_m, hrt_ge1, hm1R]
  have hsum_le :
      ∑ S ∈ gS,
        ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
            (fun M : ℕ => E_out M ∧ targetScale n S X / 2 < (M : ℝ) ∧
              (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
      (3 * (m : ℝ) * Real.sqrt (n : ℝ)) *
        (2 * K_ih * (2 : ℝ) ^ (2 * A + 6) / (Real.log (X : ℝ)) ^ (2 * A + 6)) := by
    refine le_trans (Finset.sum_le_sum htermS) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hgS_card (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hsum_le
    (by positivity : (0 : ℝ) ≤ 16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ))
  have hpow_m : (m : ℝ) ^ 2 * Λ * (m : ℝ) ≤ (Real.log (X : ℝ)) ^ (A + 6) := by
    have h1 : (m : ℝ) ^ 2 * Λ * (m : ℝ) = (m : ℝ) ^ (A + 5) := by
      dsimp only [Λ]; rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [h1]
    have hlog_ge1 : 1 ≤ Real.log (X : ℝ) := by
      have h := Real.log_le_log (by positivity) (by exact_mod_cast hX_2_100 : ((2 ^ 100 : ℕ) : ℝ) ≤ (X : ℝ))
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h; push_cast at h
      nlinarith only [h, log_two_gt_069]
    calc
      (m : ℝ) ^ (A + 5) ≤ (Real.log (X : ℝ)) ^ (A + 5) :=
        pow_le_pow_left₀ (le_of_lt hm_pos) hm_le_logX (A + 5)
      _ ≤ (Real.log (X : ℝ)) ^ (A + 6) := by
        conv_rhs => rw [pow_succ]
        nlinarith only [hlog_ge1, pow_nonneg (le_of_lt hlogX_pos) (A + 5)]
  have hfinal :
      (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
        ((3 * (m : ℝ) * Real.sqrt (n : ℝ)) *
          (2 * K_ih * (2 : ℝ) ^ (2 * A + 6) / (Real.log (X : ℝ)) ^ (2 * A + 6))) ≤
      (96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6)) / (Real.log (X : ℝ)) ^ A := by
    have hcancel :
        (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
          ((3 * (m : ℝ) * Real.sqrt (n : ℝ)) *
            (2 * K_ih * (2 : ℝ) ^ (2 * A + 6) / (Real.log (X : ℝ)) ^ (2 * A + 6))) =
        (96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6)) *
          (((m : ℝ) ^ 2 * Λ * (m : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A + 6)) := by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hn_pos), ne_of_gt (pow_pos hlogX_pos (2 * A + 6))]
      ring
    rw [hcancel]
    have hdiv : ((m : ℝ) ^ 2 * Λ * (m : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A + 6) ≤
        1 / (Real.log (X : ℝ)) ^ A := by
      have hpow_split : (Real.log (X : ℝ)) ^ (2 * A + 6) =
          (Real.log (X : ℝ)) ^ (A + 6) * (Real.log (X : ℝ)) ^ A := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_split, div_le_div_iff₀ (by positivity) (pow_pos hlogX_pos A), one_mul]
      exact mul_le_mul_of_nonneg_right hpow_m (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hdiv
      (by positivity : (0 : ℝ) ≤ 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6))
    rwa [mul_one_div] at hmul2
  exact le_trans hmul hfinal

/-- **Proposition 2.2 (Single-`n` Weak-`L²` Induction Step `θ ↦ (94/100) * θ`)**:
if `E_odd(θ)` satisfies superpolynomial natural-density savings for all `A' : ℕ`, then so does
`E_odd((94/100) * θ)` for all `A : ℕ`. -/
theorem superpoly_odd_induction_step {θ : ℝ} (hθ0 : 0 < θ) (_hθ1 : θ ≤ 1)
    (hIH : ∀ A' : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 1 Y).filter (fun M : ℕ => Odd M ∧ (M : ℝ) ^ θ ≤ (collatzMin M : ℝ))).card : ℝ) ≤
        K * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A') :
    ∀ A : ℕ, ∃ K' : ℝ, 0 < K' ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun N : ℕ => Odd N ∧ (N : ℝ) ^ ((94 / 100 : ℝ) * θ) ≤ (collatzMin N : ℝ))).card : ℝ) ≤
        K' * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  intro A
  let E_in : ℕ → Prop := fun N => Odd N ∧ (N : ℝ) ^ ((94 / 100 : ℝ) * θ) ≤ (collatzMin N : ℝ)
  let E_out : ℕ → Prop := fun M => Odd M ∧ (M : ℝ) ^ θ ≤ (collatzMin M : ℝ)
  obtain ⟨Ctot, hCtot_pos, hosc_tot⟩ := sum_osc3_syrSumWeight_superpoly (A + 1)
  obtain ⟨K_ih, hKih_pos, hIH_bound⟩ := hIH (2 * A + 6)
  obtain ⟨Ksqrt, hKsqrt_pos, hsqrt_log⟩ := log_pow_le_const_mul_rpow (A + 1) (β := 1 / 2) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  set A1 : ℝ := ((A + 1 : ℕ) : ℝ)
  have hA1_pos : 0 < A1 := by positivity
  set Lmin : ℝ := max 1000 (max (1000000000000 * A1 ^ 2) ((24 * A1 + 1) * 1000))
  set X₀ : ℕ := max (2 ^ 100) (⌈Real.exp (Lmin * Real.log 2)⌉₊ + 1)
  have hdyad : ∀ X : ℕ, X₀ ≤ X →
      (((Finset.Ioc (X / 2) X).filter E_in).card : ℝ) ≤
        ((4 + 2 * Ctot + 4 + 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) + 8 * Ksqrt) *
          (25 : ℝ) ^ (A + 1)) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    intro X hX
    have hX_2_100 : 2 ^ 100 ≤ X := le_trans (le_max_left _ _) hX
    have hX16 : 16 ≤ X := le_trans (show 2 ^ 4 ≤ 2 ^ 100 from Nat.pow_le_pow_right (by decide) (by decide)) hX_2_100
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    set L : ℝ := Real.log (X : ℝ) / Real.log 2
    have hL_ge : Lmin ≤ L := by
      have h1 : ⌈Real.exp (Lmin * Real.log 2)⌉₊ ≤ X :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hX)
      have h2 : Real.exp (Lmin * Real.log 2) ≤ (X : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rw [Real.log_exp] at h3
      exact (le_div_iff₀ hlog2_pos).mpr h3
    have hL_1000 : 1000 ≤ L := le_trans (le_max_left _ _) hL_ge
    have hL_A1 : 1000000000000 * A1 ^ 2 ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge)
    have hL_pos : 0 < L := by linarith only [hL_1000]
    set n : ℕ := ⌊L / 5⌋₊
    set m : ℕ := n / 4
    have hn_le : (n : ℝ) ≤ L / 5 := Nat.floor_le (by positivity)
    have hn_ge : L / 5 - 1 < (n : ℝ) := by have h := Nat.lt_floor_add_one (L / 5); linarith only [h]
    have hn_ge100 : 100 ≤ n := by
      have hR : (100 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge, hL_1000]
      exact_mod_cast hR
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1 : 1 ≤ m := by dsimp only [m]; omega
    have h2mn : 2 * m ≤ n := by dsimp only [m]; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hm_ge_L25 : L / 25 ≤ (m : ℝ) := by
      have h4m : n - 3 ≤ 4 * m := by dsimp only [m]; omega
      have h4mR : (n : ℝ) - 3 ≤ 4 * (m : ℝ) := by
        have hcast : ((n - 3 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast h4m
        rw [Nat.cast_sub (by omega : 3 ≤ n)] at hcast; push_cast at hcast; linarith only [hcast]
      linarith only [h4mR, hn_ge, hL_1000]
    have hm_ge_logX25 : Real.log (X : ℝ) / 25 ≤ (m : ℝ) := by
      have hL_ge_log : Real.log (X : ℝ) ≤ L := by
        dsimp only [L]
        rw [le_div_iff₀ hlog2_pos]
        nlinarith only [log_two_lt_070, hlogX_pos]
      linarith only [hL_ge_log, hm_ge_L25]
    have hm_le_logX : (m : ℝ) ≤ Real.log (X : ℝ) := by
      have hm_le_n4 : (m : ℝ) ≤ (n : ℝ) / 4 := by
        have : 4 * m ≤ n := by dsimp only [m]; omega
        have hR : 4 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith only [hR]
      have hL_le : L ≤ 2 * Real.log (X : ℝ) := by
        dsimp only [L]
        rw [div_le_iff₀ hlog2_pos]
        nlinarith only [log_two_gt_069, hlogX_pos]
      linarith only [hm_le_n4, hn_le, hL_le]
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogn_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h := log_le_rpow_div (δ := 1 / 2) (by norm_num)
        (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ))
      rw [← Real.sqrt_eq_rpow] at h; linarith only [h]
    set C : ℝ := Real.sqrt (12 * A1 * Real.log (n : ℝ))
    have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
    have hC_sq : C ^ 2 = 12 * A1 * Real.log (n : ℝ) := Real.sq_sqrt (by positivity)
    have hCsqrt_le_L200 : C * Real.sqrt (n : ℝ) ≤ L / 200 := by
      have hsq_le : (C * Real.sqrt (n : ℝ)) ^ 2 ≤ (L / 200) ^ 2 := by
        rw [mul_pow, hC_sq, Real.sq_sqrt (le_of_lt hn_pos)]
        have hn_le_L : (n : ℝ) ≤ L := by linarith only [hn_le, hL_pos]
        have hrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt L := Real.sqrt_le_sqrt hn_le_L
        have h1 : 12 * A1 * Real.log (n : ℝ) * (n : ℝ) ≤ 24 * A1 * Real.sqrt L * L := by
          have ha : 12 * A1 * Real.log (n : ℝ) ≤ 24 * A1 * Real.sqrt L := by nlinarith only [hA1_pos, hlogn_le, hrt_le]
          have hnn : 0 ≤ 24 * A1 * Real.sqrt L := by positivity
          nlinarith only [ha, hn_le_L, hn_pos, hnn]
        have hrtL_ge : 1000000 * A1 ≤ Real.sqrt L := by
          have hsq : (1000000 * A1) ^ 2 ≤ (Real.sqrt L) ^ 2 := by
            rw [Real.sq_sqrt (le_of_lt hL_pos)]; nlinarith only [hL_A1]
          nlinarith only [hsq, hA1_pos, Real.sqrt_nonneg L]
        have h2 : 24 * A1 * Real.sqrt L ≤ L / 40000 := by
          have hLsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (le_of_lt hL_pos)
          have hrt_nn : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
          nlinarith only [hrtL_ge, hLsq, hrt_nn]
        nlinarith only [h1, h2, hL_pos]
      nlinarith only [hsq_le, hC_nn, Real.sqrt_nonneg (n : ℝ), hL_pos]
    have hC_le_m : C ≤ (m : ℝ) := by
      have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
      have hC_le : C ≤ L / 200 := by nlinarith only [hCsqrt_le_L200, hrt_ge1, hC_nn]
      linarith only [hC_le, hm_ge_L25, hL_pos]
    have hC_le_2sqrt : C ≤ 2 * Real.sqrt (n : ℝ) := by
      have hsq : C ^ 2 ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [hC_sq, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
        have h1 : 12 * A1 * Real.log (n : ℝ) ≤ 24 * A1 * Real.sqrt (n : ℝ) := by nlinarith only [hA1_pos, hlogn_le]
        have hrt_big : 24 * A1 ≤ 4 * Real.sqrt (n : ℝ) := by
          have hsq' : (6 * A1) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt (le_of_lt hn_pos)]
            have hA1_sq : (6 * A1) ^ 2 ≤ L / 6 := by
              have hA1_ge1 : (1 : ℝ) ≤ A1 := by
                dsimp only [A1]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) A]
              nlinarith only [hL_A1, hA1_ge1]
            linarith only [hA1_sq, hn_ge, hL_1000]
          nlinarith only [hsq', hA1_pos, Real.sqrt_nonneg (n : ℝ)]
        nlinarith only [h1, hrt_big, Real.sqrt_nonneg (n : ℝ), Real.mul_self_sqrt (le_of_lt hn_pos)]
      nlinarith only [hsq, hC_nn, Real.sqrt_nonneg (n : ℝ)]
    set Smax : ℕ := ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊
    have hSmax_le : (Smax : ℝ) ≤ (41 / 100 : ℝ) * L := by
      have h1 : (Smax : ℝ) ≤ 2 * (n : ℝ) + C * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
      linarith only [h1, hn_le, hCsqrt_le_L200, hL_pos]
    have h2Smax_le_sqrtX : ((2 ^ Smax : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
      have hlhs : ((2 ^ Smax : ℕ) : ℝ) = Real.exp ((Smax : ℝ) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hrhs : Real.sqrt (X : ℝ) = Real.exp ((L / 2) * Real.log 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]; congr 1
        dsimp only [L]; field_simp [ne_of_gt hlog2_pos]
      rw [hlhs, hrhs]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hSmax_le, hL_pos]) (le_of_lt hlog2_pos))
    have h8pow : 8 * 2 ^ Smax ≤ X := by
      have hR : (8 : ℝ) * ((2 ^ Smax : ℕ) : ℝ) ≤ (X : ℝ) := by
        have hrt_ge8 : (8 : ℝ) ≤ Real.sqrt (X : ℝ) := by
          have h64 : (64 : ℝ) ≤ (X : ℝ) := by
            exact_mod_cast (le_trans (show 2 ^ 6 ≤ 2 ^ 100 from Nat.pow_le_pow_right (by decide) (by decide)) hX_2_100)
          have h := Real.sqrt_le_sqrt h64
          rwa [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
        have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt (le_of_lt hX_pos)
        nlinarith only [h2Smax_le_sqrtX, hrt_ge8, hsq]
      exact_mod_cast hR
    rcases superpoly_odd_scale_and_step hθ0 hX_2_100 hL_1000 hn_le hn_ge hn_ge100 hCsqrt_le_L200 h8pow with
      ⟨hYS_bounds, hstep⟩
    set Λ : ℝ := (m : ℝ) ^ (A + 2)
    have hΛ1 : 1 ≤ Λ := one_le_pow₀ (by exact_mod_cast hm1)
    have hpush := syr_pushforward_dyadic_weakL2_bound (E_in := E_in) (E_out := E_out)
      hm1 h2mn hC_nn hX16 hΛ1 h8pow hstep (hosc_tot m n (Smax + 1) hm1 (by omega))
    have hm_rpow : (m : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) ≤ (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [Real.rpow_neg (le_of_lt hm_pos), Real.rpow_natCast, ← one_div]
      have hpow : (Real.log (X : ℝ) / 25) ^ (A + 1) ≤ (m : ℝ) ^ (A + 1) :=
        pow_le_pow_left₀ (by positivity) hm_ge_logX25 (A + 1)
      have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
        (pow_pos (div_pos hlogX_pos (by norm_num)) (A + 1)) hpow
      rw [div_pow, one_div_div] at h1
      exact h1
    have hlog_ge1 : 1 ≤ Real.log (X : ℝ) := by
      have h1 : (100 : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
        have h := Real.log_le_log (by positivity) (by exact_mod_cast hX_2_100 : ((2 ^ 100 : ℕ) : ℝ) ≤ (X : ℝ))
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h; push_cast at h; linarith only [h]
      nlinarith only [h1, log_two_gt_069]
    have hpow_le_A : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 1) := by
      conv_rhs => rw [pow_succ]
      nlinarith only [hlog_ge1, pow_nonneg (le_of_lt hlogX_pos) A]
    have hm_rpow_A : (m : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) ≤ (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A :=
      le_trans hm_rpow (div_le_div_of_nonneg_left (by positivity) (pow_pos hlogX_pos A) hpow_le_A)
    have hT1 : 2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) ≤
        4 * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by
      have hexp1 : Real.exp (-(C ^ 2 / 12)) = (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) := by
        rw [hC_sq, Real.rpow_def_of_pos hn_pos]; congr 1; dsimp only [A1]; ring
      have hexp2 : Real.exp (-(C * Real.sqrt (n : ℝ) / 6)) ≤ Real.exp (-(C ^ 2 / 12)) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [hC_le_2sqrt, hC_nn]
      have hn_le_m : (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) ≤ (m : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast (by omega : m ≤ n))
          (by linarith [Nat.cast_nonneg (α := ℝ) (A + 1)])
      have hrew : 4 * ((25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A) =
          4 * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by ring
      linarith only [hexp1, hexp2, hn_le_m, hm_rpow_A, hrew]
    have hT2 : (4 * (2 : ℝ) ^ Smax + 4) / (X : ℝ) ≤ 8 * Ksqrt / (Real.log (X : ℝ)) ^ A := by
      have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ X))
      have hnum : 4 * (2 : ℝ) ^ Smax + 4 ≤ 8 * Real.sqrt (X : ℝ) := by
        have h2cast : (2 : ℝ) ^ Smax = ((2 ^ Smax : ℕ) : ℝ) := by push_cast; rfl
        rw [h2cast]; linarith only [h2Smax_le_sqrtX, hrt_ge1]
      have hdiv1 : (4 * (2 : ℝ) ^ Smax + 4) / (X : ℝ) ≤ 8 / Real.sqrt (X : ℝ) := by
        calc
          (4 * (2 : ℝ) ^ Smax + 4) / (X : ℝ) ≤ (8 * Real.sqrt (X : ℝ)) / (X : ℝ) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hX_pos)
          _ = 8 / Real.sqrt (X : ℝ) := by
            have hXsq : (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := (Real.mul_self_sqrt (le_of_lt hX_pos)).symm
            rw [show (8 * Real.sqrt (X : ℝ)) / (X : ℝ) =
              (8 * Real.sqrt (X : ℝ)) / (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) by rw [← hXsq]]
            field_simp [ne_of_gt (Real.sqrt_pos.mpr hX_pos)]
      have hlog_rt := hsqrt_log (X : ℝ) (by exact_mod_cast (by omega : 1 ≤ X))
      rw [← Real.sqrt_eq_rpow] at hlog_rt
      have hdiv2 : 8 / Real.sqrt (X : ℝ) ≤ 8 * Ksqrt / (Real.log (X : ℝ)) ^ A := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hX_pos) (pow_pos hlogX_pos A)]
        nlinarith only [hlog_rt, hpow_le_A]
      linarith only [hdiv1, hdiv2]
    have hT3 : 2 * (Ctot * (m : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) ≤
        2 * Ctot * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by
      have h1 := mul_le_mul_of_nonneg_left hm_rpow_A (by positivity : (0 : ℝ) ≤ 2 * Ctot)
      have hrew : 2 * Ctot * ((25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A) =
          2 * Ctot * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by ring
      linarith only [h1, hrew]
    have hT4 : 4 * (m : ℝ) / Λ ≤ 4 * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by
      have hrew : 4 * (m : ℝ) / Λ = 4 * (m : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) := by
        dsimp only [Λ]
        rw [Real.rpow_neg (le_of_lt hm_pos), Real.rpow_natCast, pow_succ (m : ℝ) (A + 1)]
        field_simp [ne_of_gt hm_pos]
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left hm_rpow_A (by norm_num : (0 : ℝ) ≤ 4)
      have hrew2 : 4 * ((25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A) =
          4 * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by ring
      linarith only [h1, hrew2]
    have hT5 := superpoly_odd_bulk_bound E_out hKih_pos hC_nn hIH_bound hX_2_100 hn_ge100 hm1 hm_le_logX hC_le_m
      (fun S hS => (hYS_bounds S hS).2)
    have hflt_eq : (dyadicOdd X).filter E_in = (Finset.Ioc (X / 2) X).filter E_in := by
      ext N; simp only [dyadicOdd, Finset.mem_filter]
      exact ⟨fun ⟨⟨hI, _⟩, hE⟩ => ⟨hI, hE⟩, fun ⟨hI, hE⟩ => ⟨⟨hI, hE.1⟩, hE⟩⟩
    have h25_ge1 : (1 : ℝ) ≤ (25 : ℝ) ^ (A + 1) := one_le_pow₀ (by norm_num)
    have hsum_rhs :
        (((Finset.Ioc (X / 2) X).filter E_in).card : ℝ) / ((X : ℝ) / 4) ≤
          ((4 + 2 * Ctot + 4 + 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) + 8 * Ksqrt) *
            (25 : ℝ) ^ (A + 1)) / (Real.log (X : ℝ)) ^ A := by
      rw [← hflt_eq]
      dsimp only [A1, Λ] at hpush hT4
      dsimp only [Smax] at hT2
      have h1 : (((dyadicOdd X).filter E_in).card : ℝ) / ((X : ℝ) / 4) ≤
          4 * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A +
          8 * Ksqrt / (Real.log (X : ℝ)) ^ A +
          2 * Ctot * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A +
          4 * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A +
          (96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6)) / (Real.log (X : ℝ)) ^ A := by
        refine le_trans (le_of_eq ?_) (le_trans hpush ?_)
        · congr 3; ext x; simp only [Finset.mem_filter]
        · refine add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4) ?_
          refine le_trans (le_of_eq ?_) hT5
          congr 1; apply Finset.sum_congr rfl; intro S _
          congr 3; ext x; simp only [Finset.mem_filter]
      have h2 : 8 * Ksqrt / (Real.log (X : ℝ)) ^ A ≤
          8 * Ksqrt * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith only [h25_ge1, hKsqrt_pos]
      have h3 : (96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6)) / (Real.log (X : ℝ)) ^ A ≤
          (96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6)) * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hnn : 0 ≤ 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) := by positivity
        nlinarith only [h25_ge1, hnn]
      have hrew :
          4 * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A +
          8 * Ksqrt * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A +
          2 * Ctot * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A +
          4 * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A +
          (96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6)) * (25 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ A =
          ((4 + 2 * Ctot + 4 + 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) + 8 * Ksqrt) *
            (25 : ℝ) ^ (A + 1)) / (Real.log (X : ℝ)) ^ A := by ring
      linarith only [h1, h2, h3, hrew]
    have hmul4 := (div_le_iff₀ (by positivity : (0 : ℝ) < (X : ℝ) / 4)).mp hsum_rhs
    have hle1 : ((4 + 2 * Ctot + 4 + 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) + 8 * Ksqrt) *
          (25 : ℝ) ^ (A + 1)) / (Real.log (X : ℝ)) ^ A * ((X : ℝ) / 4) ≤
        ((4 + 2 * Ctot + 4 + 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) + 8 * Ksqrt) *
          (25 : ℝ) ^ (A + 1)) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hnn : 0 ≤ ((4 + 2 * Ctot + 4 + 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) + 8 * Ksqrt) *
          (25 : ℝ) ^ (A + 1)) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
      have hrew : ((4 + 2 * Ctot + 4 + 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) + 8 * Ksqrt) *
            (25 : ℝ) ^ (A + 1)) / (Real.log (X : ℝ)) ^ A * ((X : ℝ) / 4) =
          (1 / 4 : ℝ) * (((4 + 2 * Ctot + 4 + 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) + 8 * Ksqrt) *
            (25 : ℝ) ^ (A + 1)) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by ring
      linarith only [hnn, hrew]
    linarith only [hmul4, hle1]
  exact dyadic_to_prefix_superpoly (E := E_in)
    (K := (4 + 2 * Ctot + 4 + 96 * Real.sqrt 2 * K_ih * (2 : ℝ) ^ (2 * A + 6) + 8 * Ksqrt) * (25 : ℝ) ^ (A + 1))
    (by positivity)
    (le_trans (show 2 ^ 2 ≤ 2 ^ 100 from Nat.pow_le_pow_right (by decide) (by decide)) (le_max_left _ _)) hdyad

/-- Zero-loss odd-to-all-`ℕ` lift for `O(X / (log X)^A)` (splits `2^a ≤ √X` vs `2^a > √X`). -/
private theorem odd_to_all_superpoly {E_all E_odd : ℕ → Prop} [DecidablePred E_all] [DecidablePred E_odd]
    {A : ℕ} {K : ℝ}
    (hK : 0 < K)
    (hmap : ∀ n : ℕ, 1 ≤ n → E_all n → E_odd (stripTwos n))
    (hodd_bound : ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 1 Y).filter E_odd).card : ℝ) ≤ K * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter E_all).card : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨Ksqrt, hKsqrt_pos, hsqrt_log⟩ := log_pow_le_const_mul_rpow A (β := 1 / 2) (by norm_num)
  have hsum_geom : ∀ M : ℕ, ∑ a ∈ Finset.range M, (1 / 2 : ℝ) ^ a ≤ 2 := by
    intro M
    have heq : ∑ a ∈ Finset.range M, (1 / 2 : ℝ) ^ a = 2 - 2 * (1 / 2 : ℝ) ^ M := by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [heq]; linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ M by positivity]
  have hlarge : ∀ X : ℕ, 16 ≤ X →
      (((Finset.Icc 1 X).filter E_all).card : ℝ) ≤
        (2 * (4 : ℝ) ^ A * K + 4 * Ksqrt) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    intro X hX16
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    set M : ℕ := Nat.log 2 X + 1
    have hcard_sigma :
        ((Finset.Icc 1 X).filter E_all).card ≤
          ((Finset.range M).sigma (fun a => (Finset.Icc 1 (X / 2 ^ a)).filter E_odd)).card := by
      refine Finset.card_le_card_of_injOn (fun n => (⟨twoVal n, stripTwos n⟩ : Σ _a : ℕ, ℕ)) ?_ ?_
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_sigma,
          Finset.mem_range] at hn ⊢
        have hmul := twoVal_mul_stripTwos n
        have hst_pos : 1 ≤ stripTwos n := stripTwos_pos (by omega)
        have hpow_le : 2 ^ twoVal n ≤ X :=
          le_trans (Nat.le_mul_of_pos_right _ hst_pos) (hmul.symm ▸ hn.1.2)
        have hlt_M : twoVal n < M := by
          have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
          by_contra hge
          have h1 : 2 ^ M ≤ 2 ^ twoVal n := Nat.pow_le_pow_right (by decide) (by omega)
          dsimp only [M] at h1
          omega
        have hst_le : stripTwos n ≤ X / 2 ^ twoVal n := by
          rw [stripTwos_eq_div]; exact Nat.div_le_div_right hn.1.2
        exact ⟨hlt_M, ⟨hst_pos, hst_le⟩, hmap n hn.1.1 hn.2⟩
      · intro n₁ _ n₂ _ heq
        have ha : twoVal n₁ = twoVal n₂ := congrArg Sigma.fst heq
        have hs : stripTwos n₁ = stripTwos n₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        rw [← twoVal_mul_stripTwos n₁, ← twoVal_mul_stripTwos n₂, ha, hs]
    rw [Finset.card_sigma] at hcard_sigma
    have hcast : (((Finset.Icc 1 X).filter E_all).card : ℝ) ≤
        ∑ a ∈ Finset.range M, (((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card : ℝ) := by
      exact_mod_cast hcard_sigma
    -- Split `a ∈ range M` into `((2^a : ℕ) : ℝ) ≤ Real.sqrt X` vs `Real.sqrt X < (2^a : ℝ)`.
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M)
      (fun a : ℕ => ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ))] at hcast
    have hlo :
        ∑ a ∈ (Finset.range M).filter (fun a : ℕ => ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ)),
          (((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card : ℝ) ≤
        2 * (4 : ℝ) ^ A * K * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hterm : ∀ a ∈ (Finset.range M).filter (fun a : ℕ => ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ)),
          (((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card : ℝ) ≤
            ((4 : ℝ) ^ A * K * (X : ℝ) / (Real.log (X : ℝ)) ^ A) * (1 / 2 : ℝ) ^ a := by
        intro a ha
        have h2a_le : ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := (Finset.mem_filter.mp ha).2
        have h2a_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by positivity
        set Y := X / 2 ^ a
        have hY_ge_half_rt : Real.sqrt (X : ℝ) / 2 ≤ (Y : ℝ) := by
          have h1 : (X : ℝ) / ((2 ^ a : ℕ) : ℝ) - 1 < (Y : ℝ) := by
            have hdm := Nat.div_add_mod X (2 ^ a)
            have hml := Nat.mod_lt X (Nat.two_pow_pos a)
            have hR1 : ((2 ^ a : ℕ) : ℝ) * (Y : ℝ) + ((X % 2 ^ a : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast hdm
            have hR2 : ((X % 2 ^ a : ℕ) : ℝ) < ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast hml
            rw [sub_lt_iff_lt_add, div_lt_iff₀ h2a_pos]; nlinarith only [hR1, hR2]
          have h2 : Real.sqrt (X : ℝ) ≤ (X : ℝ) / ((2 ^ a : ℕ) : ℝ) := by
            rw [le_div_iff₀ h2a_pos]
            have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt (le_of_lt hX_pos)
            nlinarith only [h2a_le, hsq, Real.sqrt_nonneg (X : ℝ)]
          have hrt_ge4 : (4 : ℝ) ≤ Real.sqrt (X : ℝ) := by
            have := Real.sqrt_le_sqrt (by exact_mod_cast hX16 : (16 : ℝ) ≤ (X : ℝ))
            rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
          linarith only [h1, h2, hrt_ge4]
        have hY2 : 2 ≤ Y := by
          have hrt_ge4 : (4 : ℝ) ≤ Real.sqrt (X : ℝ) := by
            have := Real.sqrt_le_sqrt (by exact_mod_cast hX16 : (16 : ℝ) ≤ (X : ℝ))
            rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
          exact_mod_cast (by linarith only [hY_ge_half_rt, hrt_ge4] : (2 : ℝ) ≤ (Y : ℝ))
        have hY_ge_X14 : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (Y : ℝ) := by
          have h1 : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (X : ℝ) / 2 := by
            have hrt_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
              have h16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
              have h := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
              have h16_eq : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
                rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
                  ← Real.rpow_mul (by norm_num)]; norm_num
              linarith
            have hsq : (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (X : ℝ) := by
              rw [← Real.rpow_add hX_pos, Real.sqrt_eq_rpow]; congr 1; norm_num
            nlinarith only [hrt_ge2, hsq]
          linarith only [h1, hY_ge_half_rt]
        have hlogY : (1 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hY_ge_X14
          rwa [Real.log_rpow hX_pos] at h1
        have hY_le : (Y : ℝ) ≤ (X : ℝ) * (1 / 2 : ℝ) ^ a := by
          have hnat : Y * 2 ^ a ≤ X := Nat.div_mul_le_self X (2 ^ a)
          have hR : (Y : ℝ) * (2 : ℝ) ^ a ≤ (X : ℝ) := by exact_mod_cast hnat
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          exact hR
        have hpow_log : ((1 / 4 : ℝ) * Real.log (X : ℝ)) ^ A ≤ (Real.log (Y : ℝ)) ^ A :=
          pow_le_pow_left₀ (by positivity) hlogY A
        have hb := hodd_bound Y hY2
        calc
          (((Finset.Icc 1 Y).filter E_odd).card : ℝ)
              ≤ K * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A := hb
          _ ≤ K * ((X : ℝ) * (1 / 2 : ℝ) ^ a) / (Real.log (Y : ℝ)) ^ A :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY_le (le_of_lt hK)) (by positivity)
          _ ≤ K * ((X : ℝ) * (1 / 2 : ℝ) ^ a) / ((1 / 4 : ℝ) * Real.log (X : ℝ)) ^ A :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_log
          _ = ((4 : ℝ) ^ A * K * (X : ℝ) / (Real.log (X : ℝ)) ^ A) * (1 / 2 : ℝ) ^ a := by
                have hinv4 : ((1 / 4 : ℝ) * Real.log (X : ℝ)) ^ A =
                    (Real.log (X : ℝ)) ^ A / (4 : ℝ) ^ A := by
                  rw [mul_pow, one_div, inv_pow, inv_mul_eq_div]
                rw [hinv4, div_div_eq_mul_div]; ring
      calc
        ∑ a ∈ (Finset.range M).filter (fun a : ℕ => ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ)),
            (((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card : ℝ)
            ≤ ∑ a ∈ (Finset.range M).filter (fun a : ℕ => ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ)),
                ((4 : ℝ) ^ A * K * (X : ℝ) / (Real.log (X : ℝ)) ^ A) * (1 / 2 : ℝ) ^ a :=
              Finset.sum_le_sum hterm
        _ ≤ ∑ a ∈ Finset.range M,
              ((4 : ℝ) ^ A * K * (X : ℝ) / (Real.log (X : ℝ)) ^ A) * (1 / 2 : ℝ) ^ a :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = ((4 : ℝ) ^ A * K * (X : ℝ) / (Real.log (X : ℝ)) ^ A) * ∑ a ∈ Finset.range M, (1 / 2 : ℝ) ^ a := by
              rw [← Finset.mul_sum]
        _ ≤ ((4 : ℝ) ^ A * K * (X : ℝ) / (Real.log (X : ℝ)) ^ A) * 2 :=
              mul_le_mul_of_nonneg_left (hsum_geom M) (by positivity)
        _ = 2 * (4 : ℝ) ^ A * K * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
    have hhi :
        ∑ a ∈ (Finset.range M).filter (fun a : ℕ => ¬ ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ)),
          (((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card : ℝ) ≤
        4 * Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      set sHi := (Finset.range M).filter (fun a : ℕ => ¬ ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ))
      by_cases hne : sHi.Nonempty
      · set a0 := sHi.min' hne
        have ha0_gt : Real.sqrt (X : ℝ) < ((2 ^ a0 : ℕ) : ℝ) :=
          lt_of_not_ge (Finset.mem_filter.mp (Finset.min'_mem sHi hne)).2
        have hstep : ∑ a ∈ sHi, (((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card : ℝ) ≤
            2 * Real.sqrt (X : ℝ) := by
          have h1 : ∀ a ∈ sHi, (((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card : ℝ) ≤
              Real.sqrt (X : ℝ) * (1 / 2 : ℝ) ^ (a - a0) := by
            intro a ha
            have ha_ge : a0 ≤ a := Finset.min'_le sHi a ha
            have hc : ((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card ≤ X / 2 ^ a := by
              have h := Finset.card_filter_le (Finset.Icc 1 (X / 2 ^ a)) E_odd
              rw [Nat.card_Icc, Nat.add_sub_cancel] at h; exact h
            have hY_le : ((X / 2 ^ a : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ a : ℕ) : ℝ) := by
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self X (2 ^ a)
            have h2a_split : ((2 ^ a : ℕ) : ℝ) = ((2 ^ a0 : ℕ) : ℝ) * (2 : ℝ) ^ (a - a0) := by
              have : 2 ^ a = 2 ^ a0 * 2 ^ (a - a0) := by rw [← pow_add, Nat.add_sub_of_le ha_ge]
              exact_mod_cast this
            have hX_div : (X : ℝ) / ((2 ^ a0 : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
              rw [div_le_iff₀ (by positivity)]
              have hsq := Real.mul_self_sqrt (le_of_lt hX_pos)
              nlinarith only [ha0_gt, hsq, Real.sqrt_nonneg (X : ℝ)]
            calc
              (((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card : ℝ)
                  ≤ ((X / 2 ^ a : ℕ) : ℝ) := by exact_mod_cast hc
              _ ≤ (X : ℝ) / ((2 ^ a : ℕ) : ℝ) := hY_le
              _ = ((X : ℝ) / ((2 ^ a0 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ (a - a0) := by
                    rw [h2a_split, one_div, inv_pow, ← div_eq_mul_inv, div_div]
              _ ≤ Real.sqrt (X : ℝ) * (1 / 2 : ℝ) ^ (a - a0) :=
                    mul_le_mul_of_nonneg_right hX_div (by positivity)
          have hbij : ∑ a ∈ sHi, (1 / 2 : ℝ) ^ (a - a0) ≤ ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j := by
            have hinj : ∑ a ∈ sHi, (1 / 2 : ℝ) ^ (a - a0) =
                ∑ j ∈ sHi.image (fun a => a - a0), (1 / 2 : ℝ) ^ j := by
              symm
              refine Finset.sum_image fun a₁ ha₁ a₂ ha₂ heq => ?_
              have h1' : a0 ≤ a₁ := Finset.min'_le sHi a₁ ha₁
              have h2' : a0 ≤ a₂ := Finset.min'_le sHi a₂ ha₂
              omega
            rw [hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
            have haM : a < M := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
            exact Finset.mem_range.mpr (by omega)
          calc
            ∑ a ∈ sHi, (((Finset.Icc 1 (X / 2 ^ a)).filter E_odd).card : ℝ)
                ≤ ∑ a ∈ sHi, Real.sqrt (X : ℝ) * (1 / 2 : ℝ) ^ (a - a0) := Finset.sum_le_sum h1
            _ = Real.sqrt (X : ℝ) * ∑ a ∈ sHi, (1 / 2 : ℝ) ^ (a - a0) := by rw [← Finset.mul_sum]
            _ ≤ Real.sqrt (X : ℝ) * 2 :=
                  mul_le_mul_of_nonneg_left (le_trans hbij (hsum_geom M)) (Real.sqrt_nonneg _)
            _ = 2 * Real.sqrt (X : ℝ) := by ring
        have hrt_bound : Real.sqrt (X : ℝ) ≤ Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          have h1 := hsqrt_log (X : ℝ) (by exact_mod_cast (by omega : 1 ≤ X))
          rw [← Real.sqrt_eq_rpow] at h1
          rw [le_div_iff₀ (pow_pos hlogX_pos A)]
          have hsq := Real.mul_self_sqrt (le_of_lt hX_pos)
          calc
            Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ A
                ≤ Real.sqrt (X : ℝ) * (Ksqrt * Real.sqrt (X : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
            _ = Ksqrt * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
            _ = Ksqrt * (X : ℝ) := by rw [hsq]
        have h2rt : 2 * Real.sqrt (X : ℝ) ≤ 4 * Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          have hnn : 0 ≤ Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
          linarith [show 4 * Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
            4 * (Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A) by ring]
        linarith only [hstep, h2rt]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
    have hrew : 2 * (4 : ℝ) ^ A * K * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        4 * Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
        (2 * (4 : ℝ) ^ A * K + 4 * Ksqrt) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
    linarith only [hcast, hlo, hhi, hrew]
  -- Absorb small `2 ≤ X < 16`.
  set Cbig : ℝ := 2 * (4 : ℝ) ^ A * K + 4 * Ksqrt
  set Csmall : ℝ := (Real.log (16 : ℝ)) ^ A + 1
  refine ⟨max Cbig Csmall + 1, by positivity, fun X hX2 => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hX16 : 16 ≤ X
  · have h1 := hlarge X hX16
    have hle : Cbig ≤ max Cbig Csmall + 1 := by linarith [le_max_left Cbig Csmall]
    have hnn : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
    calc
      (((Finset.Icc 1 X).filter E_all).card : ℝ)
          ≤ Cbig * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
            linarith [show Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A = Cbig * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) by ring]
      _ ≤ (max Cbig Csmall + 1) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := mul_le_mul_of_nonneg_right hle hnn
      _ = (max Cbig Csmall + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
  · have hcard : (((Finset.Icc 1 X).filter E_all).card : ℝ) ≤ (X : ℝ) := by
      have := Finset.card_filter_le (Finset.Icc 1 X) E_all
      rw [Nat.card_Icc] at this; exact_mod_cast (by omega : ((Finset.Icc 1 X).filter E_all).card ≤ X)
    have hlog_le : (Real.log (X : ℝ)) ^ A ≤ Csmall := by
      have h1 : Real.log (X : ℝ) ≤ Real.log (16 : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : X ≤ 16))
      have h2 := pow_le_pow_left₀ (le_of_lt hlogX_pos) h1 A
      dsimp only [Csmall]; linarith
    have h1_le : (1 : ℝ) ≤ (max Cbig Csmall + 1) / (Real.log (X : ℝ)) ^ A := by
      rw [one_le_div (pow_pos hlogX_pos A)]
      linarith [le_max_right Cbig Csmall]
    have hmul := mul_le_mul_of_nonneg_right h1_le (Nat.cast_nonneg X)
    linarith [show (max Cbig Csmall + 1) / (Real.log (X : ℝ)) ^ A * (X : ℝ) =
      (max Cbig Csmall + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ A by ring]

/-- **Upgrade A (Master Theorem — Unconditional Superpolynomial Natural-Density Savings for Every `n^ε`)**:
for EVERY `ε > 0` and EVERY `A : ℕ`, there exists `C > 0` such that for all `X ≥ 2`,
`#{n ∈ [1, X] | (n : ℝ)^ε ≤ collatzMin n} ≤ C * X / (Real.log X)^A`. -/
theorem tao_natural_density_superpoly_rpow {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) ^ ε ≤ (collatzMin n : ℝ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  -- Step 1: Induction on `r : ℕ` for `θ_r = (49/50) * (94/100)^r`.
  have hind : ∀ r : ℕ, ∀ B : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 1 Y).filter
          (fun m : ℕ => Odd m ∧ (m : ℝ) ^ ((49 / 50 : ℝ) * (94 / 100 : ℝ) ^ r) ≤ (collatzMin m : ℝ))).card : ℝ) ≤
        K * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by
    intro r
    induction r with
    | zero =>
      intro B
      obtain ⟨C₀, hC₀_pos, hkorec⟩ := korec_power_saving_49_50
      obtain ⟨Kl, hKl_pos, hlog_rpow⟩ := log_pow_le_const_mul_rpow B (β := 1 / 50) (by norm_num)
      refine ⟨C₀ * Kl, by positivity, fun Y hY2 => ?_⟩
      have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
      have hsub :
          (Finset.Icc 1 Y).filter
            (fun m : ℕ => Odd m ∧ (m : ℝ) ^ ((49 / 50 : ℝ) * (94 / 100 : ℝ) ^ 0) ≤ (collatzMin m : ℝ)) ⊆
          (Finset.Icc 1 Y).filter (fun m : ℕ => (m : ℝ) ^ ((49 : ℝ) / 50) ≤ (collatzMin m : ℝ)) := by
        intro m hm
        simp only [Finset.mem_filter, pow_zero, mul_one] at hm ⊢
        exact ⟨hm.1, hm.2.2⟩
      have h1 : (((Finset.Icc 1 Y).filter
          (fun m : ℕ => Odd m ∧ (m : ℝ) ^ ((49 / 50 : ℝ) * (94 / 100 : ℝ) ^ 0) ≤ (collatzMin m : ℝ))).card : ℝ) ≤
          C₀ * (Y : ℝ) ^ ((49 : ℝ) / 50) :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hkorec Y (by omega))
      have h2 := hlog_rpow (Y : ℝ) (by exact_mod_cast (by omega : 1 ≤ Y))
      have h3 : C₀ * (Y : ℝ) ^ ((49 : ℝ) / 50) ≤ C₀ * Kl * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by
        rw [le_div_iff₀ (pow_pos hlogY_pos B)]
        have hY_eq : (Y : ℝ) ^ ((49 : ℝ) / 50) * (Y : ℝ) ^ ((1 : ℝ) / 50) = (Y : ℝ) := by
          rw [← Real.rpow_add hY_pos]; norm_num
        calc
          C₀ * (Y : ℝ) ^ ((49 : ℝ) / 50) * (Real.log (Y : ℝ)) ^ B
              ≤ C₀ * (Y : ℝ) ^ ((49 : ℝ) / 50) * (Kl * (Y : ℝ) ^ ((1 : ℝ) / 50)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = C₀ * Kl * ((Y : ℝ) ^ ((49 : ℝ) / 50) * (Y : ℝ) ^ ((1 : ℝ) / 50)) := by ring
          _ = C₀ * Kl * (Y : ℝ) := by rw [hY_eq]
      linarith only [h1, h3]
    | succ r ih =>
      have hθ0 : 0 < (49 / 50 : ℝ) * (94 / 100 : ℝ) ^ r := by positivity
      have hθ1 : (49 / 50 : ℝ) * (94 / 100 : ℝ) ^ r ≤ 1 := by
        have h1 : (94 / 100 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hstep := superpoly_odd_induction_step hθ0 hθ1 ih
      intro B
      obtain ⟨K', hK', hbd⟩ := hstep B
      refine ⟨K', hK', fun Y hY2 => ?_⟩
      have hfeq :
          (Finset.Icc 1 Y).filter
            (fun m : ℕ => Odd m ∧ (m : ℝ) ^ ((49 / 50 : ℝ) * (94 / 100 : ℝ) ^ (r + 1)) ≤ (collatzMin m : ℝ)) =
          (Finset.Icc 1 Y).filter
            (fun N : ℕ => Odd N ∧ (N : ℝ) ^ ((94 / 100 : ℝ) * ((49 / 50 : ℝ) * (94 / 100 : ℝ) ^ r)) ≤ (collatzMin N : ℝ)) := by
        refine Finset.filter_congr fun m _ => ?_
        have hexp : (49 / 50 : ℝ) * (94 / 100 : ℝ) ^ (r + 1) =
            (94 / 100 : ℝ) * ((49 / 50 : ℝ) * (94 / 100 : ℝ) ^ r) := by
          rw [pow_succ]; ring
        rw [hexp]
      rw [hfeq]
      exact hbd Y hY2
  -- Step 2: Choose `r` with `(49/50) * (94/100)^r ≤ ε`, then lift odd-to-all via `odd_to_all_superpoly`.
  obtain ⟨r, hr⟩ := exists_pow_le_of_lt_one_q (q := 94 / 100) (by norm_num) (by norm_num) hε
  set θr : ℝ := (49 / 50 : ℝ) * (94 / 100 : ℝ) ^ r
  have hθr_le : θr ≤ ε := by
    have hnn : (0 : ℝ) ≤ (94 / 100 : ℝ) ^ r := by positivity
    dsimp only [θr]; linarith
  obtain ⟨K_odd, hKodd_pos, hodd_bd⟩ := hind r A
  let E_all : ℕ → Prop := fun n => (n : ℝ) ^ ε ≤ (collatzMin n : ℝ)
  let E_odd : ℕ → Prop := fun m => Odd m ∧ (m : ℝ) ^ θr ≤ (collatzMin m : ℝ)
  have hmap : ∀ n : ℕ, 1 ≤ n → E_all n → E_odd (stripTwos n) := by
    intro n hn hEn
    refine ⟨Nat.odd_iff.mpr (stripTwos_mod_two (by omega)), ?_⟩
    have hst_pos : 1 ≤ stripTwos n := stripTwos_pos (by omega)
    have hst_le_n : (stripTwos n : ℝ) ≤ (n : ℝ) := by
      have hmul := twoVal_mul_stripTwos n
      have hle : stripTwos n ≤ n := by
        calc
          stripTwos n = 1 * stripTwos n := (one_mul _).symm
          _ ≤ 2 ^ twoVal n * stripTwos n := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by decide))
          _ = n := hmul
      exact_mod_cast hle
    have h1 : (stripTwos n : ℝ) ^ θr ≤ (stripTwos n : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hst_pos) hθr_le
    have h2 : (stripTwos n : ℝ) ^ ε ≤ (n : ℝ) ^ ε :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hst_le_n (le_of_lt hε)
    have h3 : (collatzMin n : ℝ) ≤ (collatzMin (stripTwos n) : ℝ) := by
      rw [← collatzIter_twoVal n]
      exact Nat.cast_le.mpr (collatzMin_le_collatzMin_collatzIter (twoVal n) n)
    linarith only [h1, h2, hEn, h3]
  exact odd_to_all_superpoly (E_all := E_all) (E_odd := E_odd) hKodd_pos hmap hodd_bd

/-- **Upgrade A (Arithmetic Progressions)**:
for every `a ≥ 1`, `b : ℕ`, `ε > 0`, and `A : ℕ`, there exists `C > 0` such that for all `X ≥ 2`,
`#{n ∈ [1, X] | (n : ℝ)^ε ≤ collatzMin (a * n + b)} ≤ C * X / (Real.log X)^A`. -/
theorem tao_natural_density_superpoly_rpow_ap {a : ℕ} (ha : 1 ≤ a) (b : ℕ)
    {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) ^ ε ≤ (collatzMin (a * n + b) : ℝ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C₁, hC₁_pos, hmain⟩ := tao_natural_density_superpoly_rpow (ε := ε / 2) (by linarith) A
  -- For `n ≥ n0 := max 1 (a + b)`, `a * n + b ≤ (a + b) * n ≤ n * n = n^2`, hence `(a * n + b)^(ε/2) ≤ n^ε`.
  set n0 : ℕ := max 1 (a + b)
  have hpow_imp : ∀ n : ℕ, n0 ≤ n →
      ((a * n + b : ℕ) : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ ε := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hab_le_n : a + b ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsq_le : a * n + b ≤ n * n := by
      calc
        a * n + b ≤ a * n + b * n := Nat.add_le_add_left (Nat.le_mul_of_pos_right b hn1) _
        _ = (a + b) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hab_le_n
    have hsq_leR : ((a * n + b : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hsq_le
    calc
      ((a * n + b : ℕ) : ℝ) ^ (ε / 2)
          ≤ ((n : ℝ) * (n : ℝ)) ^ (ε / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hsq_leR (by positivity)
      _ = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
            Real.mul_rpow (le_of_lt hn_pos) (le_of_lt hn_pos)
      _ = (n : ℝ) ^ ε := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  obtain ⟨Ksqrt, hKsqrt_pos, hsqrt_log⟩ := log_pow_le_const_mul_rpow A (β := 1) (by norm_num)
  refine ⟨C₁ * ((a : ℝ) + (b : ℝ) + 1) + (n0 : ℝ) * Ksqrt, by positivity, fun X hX2 => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsplit :
      ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) ^ ε ≤ (collatzMin (a * n + b) : ℝ))).card ≤
        n0 + ((Finset.Icc 1 (a * X + b)).filter
          (fun m : ℕ => (m : ℝ) ^ (ε / 2) ≤ (collatzMin m : ℝ))).card := by
    have hsub :
        (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) ^ ε ≤ (collatzMin (a * n + b) : ℝ)) ⊆
          Finset.Icc 1 n0 ∪
          (Finset.Icc 1 X).filter (fun n : ℕ => n0 ≤ n ∧ (n : ℝ) ^ ε ≤ (collatzMin (a * n + b) : ℝ)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hn ⊢
      by_cases hle : n ≤ n0
      · left; exact ⟨hn.1.1, hle⟩
      · right; exact ⟨hn.1, by omega, hn.2⟩
    have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 : (Finset.Icc 1 n0).card ≤ n0 := by rw [Nat.card_Icc]; omega
    have h3 :
        ((Finset.Icc 1 X).filter (fun n : ℕ => n0 ≤ n ∧ (n : ℝ) ^ ε ≤ (collatzMin (a * n + b) : ℝ))).card ≤
        ((Finset.Icc 1 (a * X + b)).filter (fun m : ℕ => (m : ℝ) ^ (ε / 2) ≤ (collatzMin m : ℝ))).card := by
      refine Finset.card_le_card_of_injOn (fun n => a * n + b) ?_ ?_
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        refine ⟨⟨by nlinarith, by nlinarith⟩, le_trans (hpow_imp n hn.2.1) hn.2.2⟩
      · intro n₁ _ n₂ _ heq
        dsimp only at heq
        exact Nat.eq_of_mul_eq_mul_left (by omega) (by omega : a * n₁ = a * n₂)
    omega
  have hcast :
      (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) ^ ε ≤ (collatzMin (a * n + b) : ℝ))).card : ℝ) ≤
        (n0 : ℝ) + C₁ * ((a * X + b : ℕ) : ℝ) / (Real.log ((a * X + b : ℕ) : ℝ)) ^ A := by
    have h1 : (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) ^ ε ≤ (collatzMin (a * n + b) : ℝ))).card : ℝ) ≤
        (n0 : ℝ) + (((Finset.Icc 1 (a * X + b)).filter
          (fun m : ℕ => (m : ℝ) ^ (ε / 2) ≤ (collatzMin m : ℝ))).card : ℝ) := by exact_mod_cast hsplit
    have h2 := hmain (a * X + b) (by nlinarith)
    linarith
  have hlog_mono : (Real.log (X : ℝ)) ^ A ≤ (Real.log ((a * X + b : ℕ) : ℝ)) ^ A :=
    pow_le_pow_left₀ (le_of_lt hlogX_pos)
      (Real.log_le_log hX_pos (by exact_mod_cast (by nlinarith : X ≤ a * X + b))) A
  have haXb_le : ((a * X + b : ℕ) : ℝ) ≤ ((a : ℝ) + (b : ℝ) + 1) * (X : ℝ) := by
    push_cast; nlinarith [show (1 : ℝ) ≤ (X : ℝ) from by exact_mod_cast (by omega : 1 ≤ X)]
  have hterm1 : (n0 : ℝ) ≤ (n0 : ℝ) * Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    rw [le_div_iff₀ (pow_pos hlogX_pos A)]
    have h1 := hsqrt_log (X : ℝ) (by exact_mod_cast (by omega : 1 ≤ X))
    rw [Real.rpow_one] at h1
    nlinarith only [h1, show (0 : ℝ) ≤ (n0 : ℝ) by positivity]
  have hterm2 :
      C₁ * ((a * X + b : ℕ) : ℝ) / (Real.log ((a * X + b : ℕ) : ℝ)) ^ A ≤
        C₁ * ((a : ℝ) + (b : ℝ) + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    calc
      C₁ * ((a * X + b : ℕ) : ℝ) / (Real.log ((a * X + b : ℕ) : ℝ)) ^ A
          ≤ C₁ * (((a : ℝ) + (b : ℝ) + 1) * (X : ℝ)) / (Real.log ((a * X + b : ℕ) : ℝ)) ^ A :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left haXb_le (le_of_lt hC₁_pos)) (by positivity)
      _ ≤ C₁ * (((a : ℝ) + (b : ℝ) + 1) * (X : ℝ)) / (Real.log (X : ℝ)) ^ A :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hlogX_pos A) hlog_mono
      _ = C₁ * ((a : ℝ) + (b : ℝ) + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
  have hrew :
      (n0 : ℝ) * Ksqrt * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
      C₁ * ((a : ℝ) + (b : ℝ) + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
      (C₁ * ((a : ℝ) + (b : ℝ) + 1) + (n0 : ℝ) * Ksqrt) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
  linarith only [hcast, hterm1, hterm2, hrew]

end UpgradeA

/-!
## 3. Upgrade B: Sharp Polynomial Quantitative Log-to-Natural Coupling
-/

section UpgradeB

open scoped Classical

/-- **Upgrade B (Master Bounded-No-Early-Exit Coupling Theorem)**:
for every `ε > 0`, there exists `C > 0` (independent of `B` and `E`) such that EVERY `B ≥ 1`
and EVERY odd predicate `E` satisfying `E N ∧ 2^(syracuseVals n N).sum * B < N → E (syracuseIter n N)`
obeys `upperNatDensity E ≤ C * (upperLogDensity E) ^ (1/2 - ε)`. -/
theorem upperNatDensity_le_rpow_upperLogDensity_of_bounded_syr_inv {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℕ), 1 ≤ B → ∀ E : ℕ → Prop,
      (∀ N : ℕ, E N → Odd N) →
      (∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, E N → 2 ^ (syracuseVals n N).sum * B < N →
        E (syracuseIter n N)) →
      upperNatDensity E ≤ C * (upperLogDensity E) ^ ((1 / 2 : ℝ) - ε) := by
  by_cases hε_half : (1 / 2 : ℝ) ≤ ε
  · refine ⟨1, by norm_num, fun B hB E hE_odd hE_step => ?_⟩
    set δ := upperLogDensity E
    have hδ_nn : 0 ≤ δ := upperLogDensity_nonneg E
    have hδ_le1 : δ ≤ 1 := upperLogDensity_le_one E
    rcases eq_or_lt_of_le hδ_nn with hδ0 | hδ_pos
    · have hnat0 : upperNatDensity E = 0 := by
        apply le_antisymm _ (upperNatDensity_nonneg E)
        apply le_of_forall_pos_le_add; intro η hη
        rcases upperNatDensity_lt_of_upperLogDensity_lt_of_bounded_syr_inv B hB hη with ⟨d, hd, hup⟩
        have := hup E hE_odd hE_step (by dsimp only [δ] at hδ0; linarith)
        linarith
      rw [hnat0, ← hδ0]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _)
    · have hge1 : (1 : ℝ) ≤ δ ^ ((1 / 2 : ℝ) - ε) := by
        have h := Real.rpow_le_rpow_of_nonpos hδ_pos hδ_le1 (by linarith : (1 / 2 : ℝ) - ε ≤ 0)
        rwa [Real.one_rpow] at h
      have hle1 : upperNatDensity E ≤ 1 := upperNatDensity_le_one E
      linarith
  · push Not at hε_half
    -- Main regime `0 < ε < 1/2`.
    set A : ℕ := ⌈1 / ε⌉₊ + 1
    have hA_ge : 1 / ε ≤ (A : ℝ) := by
      have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [A]; push_cast; linarith
    obtain ⟨Ctot, hCtot_pos, hosc_tot⟩ := sum_osc3_syrSumWeight_superpoly A
    obtain ⟨Klog, hKlog_pos, hlog_rpow⟩ := rpow_log_small_le (β := ε / 4) (by positivity)
    set C0 : ℝ := 4 + 2 * Ctot + (4 + 32640 * Real.sqrt 2) * (2 * Real.sqrt 2) * (12 * Klog)
    set Cfin : ℝ := max (Real.exp 8) (C0 + 1)
    refine ⟨Cfin, by positivity, fun B hB E hE_odd hE_step => ?_⟩
    set δ : ℝ := upperLogDensity E
    have hδ_nn : 0 ≤ δ := upperLogDensity_nonneg E
    have hδ_le1 : δ ≤ 1 := upperLogDensity_le_one E
    rcases eq_or_lt_of_le hδ_nn with hδ0 | hδ_pos
    · have hnat0 : upperNatDensity E = 0 := by
        apply le_antisymm _ (upperNatDensity_nonneg E)
        apply le_of_forall_pos_le_add; intro η hη
        rcases upperNatDensity_lt_of_upperLogDensity_lt_of_bounded_syr_inv B hB hη with ⟨d, hd, hup⟩
        have := hup E hE_odd hE_step (by dsimp only [δ] at hδ0; linarith)
        linarith
      rw [hnat0, ← hδ0]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
    · by_cases hδ_big : Real.exp (-16) ≤ δ
      · have hpow_ge : Real.exp (-8) ≤ δ ^ ((1 / 2 : ℝ) - ε) := by
          have h1 : (Real.exp (-16)) ^ ((1 / 2 : ℝ) - ε) ≤ δ ^ ((1 / 2 : ℝ) - ε) :=
            Real.rpow_le_rpow (by positivity) hδ_big (by linarith)
          have h2 : Real.exp (-8) ≤ (Real.exp (-16)) ^ ((1 / 2 : ℝ) - ε) := by
            rw [← Real.exp_mul]
            exact Real.exp_le_exp.mpr (by linarith)
          linarith
        have hprod : 1 ≤ Real.exp 8 * Real.exp (-8) := by
          rw [← Real.exp_add]; norm_num
        have hC_ge : Real.exp 8 ≤ Cfin := le_max_left _ _
        have hle1 : upperNatDensity E ≤ 1 := upperNatDensity_le_one E
        have hmul : Real.exp 8 * Real.exp (-8) ≤ Cfin * δ ^ ((1 / 2 : ℝ) - ε) :=
          mul_le_mul hC_ge hpow_ge (by positivity) (by positivity)
        linarith
      · push Not at hδ_big
        -- Small `0 < δ < exp(-16)`, so `log(1/δ) > 16`.
        have hinv_gt : Real.exp 16 < 1 / δ := by
          rw [lt_div_iff₀ hδ_pos]
          have h := mul_lt_mul_of_pos_left hδ_big (Real.exp_pos 16)
          rwa [← Real.exp_add, show (16 : ℝ) + -16 = 0 by norm_num, Real.exp_zero] at h
        have hlog_gt16 : (16 : ℝ) < Real.log (1 / δ) := by
          have h := Real.log_lt_log (Real.exp_pos 16) hinv_gt
          rwa [Real.log_exp] at h
        have hinv_ge1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ_pos).mpr hδ_le1
        -- Define `C`, `m`, `Λ` depending ONLY on `ε` and `δ`.
        set C : ℝ := Real.sqrt (12 * Real.log (1 / δ))
        have hC_sq : C ^ 2 = 12 * Real.log (1 / δ) := Real.sq_sqrt (by positivity)
        have hC_ge3 : 3 ≤ C := by
          have h9 : (9 : ℝ) ≤ 12 * Real.log (1 / δ) := by linarith
          have h := Real.sqrt_le_sqrt h9
          rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
        have hC_nn : 0 ≤ C := by linarith
        have hterm1 : 2 * Real.exp (-(C ^ 2 / 12)) = 2 * δ := by
          rw [hC_sq, show 12 * Real.log (1 / δ) / 12 = Real.log (1 / δ) by ring,
            Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
        set m : ℕ := ⌈δ ^ (-(ε / 2))⌉₊
        have hm_ge_rpow : δ ^ (-(ε / 2)) ≤ (m : ℝ) := Nat.le_ceil _
        have hm_ge1_rpow : (1 : ℝ) ≤ δ ^ (-(ε / 2)) := by
          have := Real.rpow_le_rpow_of_nonpos hδ_pos hδ_le1 (by linarith : -(ε / 2) ≤ 0)
          rwa [Real.one_rpow] at this
        have hm1 : 1 ≤ m := by exact_mod_cast (le_trans hm_ge1_rpow hm_ge_rpow)
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hm_le_2rpow : (m : ℝ) ≤ 2 * δ ^ (-(ε / 2)) := by
          have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ δ ^ (-(ε / 2)))
          linarith only [hlt, hm_ge1_rpow]
        have hm_negA : (m : ℝ) ^ (-(A : ℝ)) ≤ δ ^ ((1 / 2 : ℝ)) := by
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hm_ge_rpow
            (by linarith [Nat.cast_nonneg (α := ℝ) A] : -(A : ℝ) ≤ 0)
          rw [← Real.rpow_mul (le_of_lt hδ_pos)] at h1
          have hexp : (1 / 2 : ℝ) ≤ -(ε / 2) * -(A : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hA_ge (le_of_lt hε)
            rw [mul_one_div_cancel (ne_of_gt hε)] at hmul
            linarith
          have h2 : δ ^ (-(ε / 2) * -(A : ℝ)) ≤ δ ^ ((1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 hexp
          linarith only [h1, h2]
        -- Check `m * C * δ < 1`, so `Λ := (m * C * δ)^(-1/2) > 1`!
        have hmCδ_lt1 : (m : ℝ) * C * δ < 1 := by
          have hC_le2 : C ≤ 10 * δ ^ (-(1 / 8 : ℝ)) := by
            have hlog := log_le_rpow_div (δ := 1 / 4) (by norm_num) hinv_ge1
            have h1 : 12 * Real.log (1 / δ) ≤ 100 * (δ ^ (-(1 / 8 : ℝ))) ^ 2 := by
              have hpow2 : (δ ^ (-(1 / 8 : ℝ))) ^ 2 = (1 / δ) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_natCast (δ ^ (-(1 / 8 : ℝ))) 2, ← Real.rpow_mul (le_of_lt hδ_pos),
                  one_div δ, Real.inv_rpow (le_of_lt hδ_pos), ← Real.rpow_neg (le_of_lt hδ_pos)]
                congr 1; norm_num
              rw [hpow2]
              have h4 : (1 / δ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * (1 / δ) ^ (1 / 4 : ℝ) := by ring
              have hnn : (0 : ℝ) ≤ (1 / δ) ^ (1 / 4 : ℝ) := by positivity
              linarith only [hlog, h4, hnn]
            have hsq := Real.sqrt_le_sqrt h1
            dsimp only [C]
            calc
              Real.sqrt (12 * Real.log (1 / δ))
                  ≤ Real.sqrt (100 * (δ ^ (-(1 / 8 : ℝ))) ^ 2) := hsq
              _ = Real.sqrt (10 ^ 2) * Real.sqrt ((δ ^ (-(1 / 8 : ℝ))) ^ 2) := by
                    rw [Real.sqrt_mul (by norm_num)]; norm_num
              _ = 10 * δ ^ (-(1 / 8 : ℝ)) := by
                    rw [Real.sqrt_sq (by norm_num), Real.sqrt_sq (by positivity)]
          have hprod_le : (m : ℝ) * C * δ ≤ 20 * δ ^ ((5 / 8 : ℝ)) := by
            have h1 : (m : ℝ) * C * δ ≤ (2 * δ ^ (-(ε / 2))) * (10 * δ ^ (-(1 / 8 : ℝ))) * δ := by
              have h1' := mul_le_mul hm_le_2rpow hC_le2 hC_nn (by positivity)
              exact mul_le_mul_of_nonneg_right h1' (le_of_lt hδ_pos)
            have h2 : (2 * δ ^ (-(ε / 2))) * (10 * δ ^ (-(1 / 8 : ℝ))) * δ =
                20 * δ ^ (1 - ε / 2 - 1 / 8) := by
              have hδ1 : δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
              calc
                (2 * δ ^ (-(ε / 2))) * (10 * δ ^ (-(1 / 8 : ℝ))) * δ
                    = 20 * (δ ^ (-(ε / 2)) * δ ^ (-(1 / 8 : ℝ)) * δ ^ (1 : ℝ)) := by rw [← hδ1]; ring
                _ = 20 * δ ^ (-(ε / 2) + -(1 / 8 : ℝ) + 1) := by
                      rw [← Real.rpow_add hδ_pos, ← Real.rpow_add hδ_pos]
                _ = 20 * δ ^ (1 - ε / 2 - 1 / 8) := by congr 2; ring
            have h3 : δ ^ (1 - ε / 2 - 1 / 8) ≤ δ ^ ((5 / 8 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (by linarith)
            linarith only [h1, h2, h3]
          have h20_lt : 20 * δ ^ ((5 / 8 : ℝ)) < 1 := by
            have h1 : δ ^ ((5 / 8 : ℝ)) < (Real.exp (-16)) ^ ((5 / 8 : ℝ)) :=
              Real.rpow_lt_rpow (le_of_lt hδ_pos) hδ_big (by norm_num)
            rw [← Real.exp_mul, show (-16 : ℝ) * (5 / 8 : ℝ) = -10 by norm_num] at h1
            have hexp10 : Real.exp (-10 : ℝ) < 1 / 20 := by
              rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 10) (by norm_num), one_div, inv_inv]
              have h2 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
              have h2p : (2 : ℝ) ^ (10 : ℕ) < (Real.exp 1) ^ (10 : ℕ) :=
                pow_lt_pow_left₀ h2 (by norm_num) (by decide)
              rw [← Real.exp_nat_mul] at h2p
              norm_num at h2p; linarith
            linarith
          linarith only [hprod_le, h20_lt]
        set Λ : ℝ := (Real.sqrt ((m : ℝ) * C * δ))⁻¹
        have hΛ_ge1 : 1 ≤ Λ := by
          dsimp only [Λ]
          rw [one_le_inv₀ (Real.sqrt_pos.mpr (by positivity))]
          have h := Real.sqrt_le_sqrt (le_of_lt hmCδ_lt1)
          rwa [Real.sqrt_one] at h
        -- Eventually `logRatio E X < 2 * δ`.
        obtain ⟨X₂, hX₂⟩ := eventually_logRatio_lt_of_upperLogDensity_lt (A := E) (c := 2 * δ) (by linarith)
        -- Apply Lemma 3.1 (`syr_scale_average_inv_sqrt_le_logRatio`) with `N₀ = 2 * m` and `B`.
        rcases syr_scale_average_inv_sqrt_le_logRatio hC_nn (2 * m) B hB with ⟨X₁, hX₁16, hL31⟩
        have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
        set Ltail : ℝ := 100 * (max 0 (Real.log (2 / δ)) + 1) ^ 2
        set X₃ : ℕ := max (⌈Real.exp (Ltail * Real.log 2)⌉₊ + 1) (⌈(8 / δ) ^ 2⌉₊ + 1)
        set X₀ : ℕ := max (max X₁ X₂) X₃
        -- Bound `|Ioc (X/2) X ∩ E| ≤ (C0 / 4) * δ^(1/2 - ε) * X` for all `X ≥ X₀`.
        have hdyad_bound : ∀ X : ℕ, X₀ ≤ X →
            (((Finset.Ioc (X / 2) X).filter E).card : ℝ) ≤
              (C0 / 4) * δ ^ ((1 / 2 : ℝ) - ε) * (X : ℝ) := by
          intro X hX
          have hX_X1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
          have hX_X2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
          have hX_X3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
          have hX16 : 16 ≤ X := le_trans hX₁16 hX_X1
          have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
          have hX4_pos : (0 : ℝ) < (X : ℝ) / 4 := by positivity
          set L : ℝ := Real.log (X : ℝ) / Real.log 2
          set n₁ : ℕ := ⌊L / 20⌋₊
          set n₂ : ℕ := ⌊L / 5⌋₊
          rcases hL31 X hX_X1 with ⟨hn1_2m, hn1_20, hn1_le_n2, _, hpow_b, _, havg_le⟩
          change 2 * m ≤ n₁ at hn1_2m
          change n₁ ≤ n₂ at hn1_le_n2
          -- Vanishing tails `2 * exp(-C √n₁ / 6) < δ` and `(4 * 2^⌊(9/20) L⌋ + 4) / X < δ`.
          have hL_ge_tail : Ltail ≤ L := by
            have h1 : ⌈Real.exp (Ltail * Real.log 2)⌉₊ ≤ X :=
              le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hX_X3)
            have h2 : Real.exp (Ltail * Real.log 2) ≤ (X : ℝ) :=
              le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
            have h3 := Real.log_le_log (Real.exp_pos _) h2
            rw [Real.log_exp] at h3
            exact (le_div_iff₀ hlog2_pos).mpr h3
          have hL_ge_100 : 100 ≤ L := by
            have h0 : (0 : ℝ) ≤ max 0 (Real.log (2 / δ)) := le_max_left _ _
            have h1 : (100 : ℝ) ≤ Ltail := by dsimp only [Ltail]; nlinarith only [h0]
            linarith only [h1, hL_ge_tail]
          have hn1_ge_L25 : L / 25 ≤ (n₁ : ℝ) := by
            have := Nat.lt_floor_add_one (L / 20); linarith only [this, hL_ge_100]
          have htail2 : 2 * Real.exp (-(C * Real.sqrt (n₁ : ℝ) / 6)) < δ := by
            have hsqrt_L : 10 * (max 0 (Real.log (2 / δ)) + 1) ≤ Real.sqrt L := by
              have hsq : (10 * (max 0 (Real.log (2 / δ)) + 1)) ^ 2 ≤ (Real.sqrt L) ^ 2 := by
                rw [Real.sq_sqrt (by linarith only [hL_ge_100])]
                dsimp only [Ltail] at hL_ge_tail; nlinarith only [hL_ge_tail]
              nlinarith only [hsq, show (0 : ℝ) ≤ 10 * (max 0 (Real.log (2 / δ)) + 1) by positivity, Real.sqrt_nonneg L]
            have hsqrt_n1 : Real.sqrt L / 5 ≤ Real.sqrt (n₁ : ℝ) := by
              have h := Real.sqrt_le_sqrt hn1_ge_L25
              rwa [Real.sqrt_div (by linarith only [hL_ge_100]), show (25 : ℝ) = 5 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)] at h
            have hgt : Real.log (2 / δ) < C * Real.sqrt (n₁ : ℝ) / 6 := by
              have h1 : Real.log (2 / δ) ≤ max 0 (Real.log (2 / δ)) := le_max_right _ _
              have h3mul : 3 * Real.sqrt (n₁ : ℝ) ≤ C * Real.sqrt (n₁ : ℝ) :=
                mul_le_mul_of_nonneg_right hC_ge3 (Real.sqrt_nonneg _)
              linarith only [h1, hsqrt_L, hsqrt_n1, h3mul]
            have hexp : Real.exp (-(C * Real.sqrt (n₁ : ℝ) / 6)) < Real.exp (-Real.log (2 / δ)) :=
              Real.exp_lt_exp.mpr (by linarith only [hgt])
            rw [Real.exp_neg (Real.log (2 / δ)), Real.exp_log (by positivity), inv_div] at hexp
            linarith only [hexp]
          have htail3 : (4 * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4) / (X : ℝ) < δ := by
            have h2le : (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ ≤ Real.sqrt (X : ℝ) := by
              have hfl : (⌊(9 / 20 : ℝ) * L⌋₊ : ℝ) ≤ (9 / 20 : ℝ) * L :=
                Nat.floor_le (by linarith only [hL_ge_100])
              have hpow_exp : (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ =
                  Real.exp ((⌊(9 / 20 : ℝ) * L⌋₊ : ℝ) * Real.log 2) := by
                rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
              have hsqrt_exp : Real.sqrt (X : ℝ) = Real.exp ((L / 2) * Real.log 2) := by
                rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]; congr 1
                dsimp only [L]; field_simp [ne_of_gt hlog2_pos]
              rw [hpow_exp, hsqrt_exp]
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hfl, hL_ge_100]) (le_of_lt hlog2_pos))
            have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ X))
            have hnum : 4 * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4 ≤ 8 * Real.sqrt (X : ℝ) := by
              linarith only [h2le, hsqrt_ge1]
            have hsqrt_big : 8 / δ < Real.sqrt (X : ℝ) := by
              have h1 : ⌈(8 / δ) ^ 2⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX_X3
              have h2 : (8 / δ) ^ 2 < (X : ℝ) := by
                have hceil := Nat.le_ceil ((8 / δ) ^ 2)
                have hcast : ((⌈(8 / δ) ^ 2⌉₊ : ℝ) + 1) ≤ (X : ℝ) := by exact_mod_cast h1
                linarith only [hceil, hcast]
              rw [← Real.sq_sqrt (le_of_lt hX_pos)] at h2
              nlinarith only [h2, show (0 : ℝ) ≤ 8 / δ by positivity, Real.sqrt_nonneg (X : ℝ)]
            have hdiv_le : (4 * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4) / (X : ℝ) ≤ 8 / Real.sqrt (X : ℝ) := by
              calc
                (4 * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4) / (X : ℝ)
                    ≤ (8 * Real.sqrt (X : ℝ)) / (X : ℝ) := div_le_div_of_nonneg_right hnum (le_of_lt hX_pos)
                _ = 8 / Real.sqrt (X : ℝ) := by
                    have hXsq := (Real.mul_self_sqrt (le_of_lt hX_pos)).symm
                    rw [show (8 * Real.sqrt (X : ℝ)) / (X : ℝ) =
                      (8 * Real.sqrt (X : ℝ)) / (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) by rw [← hXsq]]
                    field_simp [ne_of_gt (Real.sqrt_pos.mpr hX_pos)]
            have hlt_δ : 8 / Real.sqrt (X : ℝ) < δ := by
              rw [div_lt_iff₀ (Real.sqrt_pos.mpr hX_pos)]
              have := (div_lt_iff₀ hδ_pos).mp hsqrt_big
              linarith only [this]
            linarith only [hdiv_le, hlt_δ]
          -- Apply Theorem 1.4 (`syr_pushforward_dyadic_weakL2_bound`) to each `n ∈ Icc n₁ n₂`.
          have hper_n : ∀ n ∈ Finset.Icc n₁ n₂,
              (((dyadicOdd X).filter E).card : ℝ) / ((X : ℝ) / 4) ≤
                (4 * δ + 2 * Ctot * δ ^ ((1 / 2 : ℝ)) + 4 * (m : ℝ) / Λ) +
                (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ) *
                  ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
                      (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
                    (1 / Real.sqrt (n : ℝ)) *
                      ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                          (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                            (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
            intro n hn
            have hn_lo : n₁ ≤ n := (Finset.mem_Icc.mp hn).1
            have h2mn : 2 * m ≤ n := le_trans hn1_2m hn_lo
            rcases hpow_b n hn with ⟨h8pow, hBpow, hSm_le⟩
            have hpush := syr_pushforward_dyadic_weakL2_bound (E_in := E) (E_out := E)
              hm1 h2mn hC_nn hX16 hΛ_ge1 h8pow
              (fun N hN_dyad hEN hS_cond => by
                have hN_gt : X / 2 < N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN_dyad).1).1
                have hS_le : (syracuseVals n N).sum ≤ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ :=
                  Nat.le_floor (by linarith [(abs_le.mp hS_cond).2])
                have h2B_lt : 2 ^ (syracuseVals n N).sum * B < N := by
                  have h1 : 2 ^ (syracuseVals n N).sum * B ≤
                      2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ * B :=
                    Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) hS_le)
                  omega
                exact hE_step n (by omega) N hEN h2B_lt)
              (hosc_tot m n (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1) hm1 (by omega))
            have h2_le : 2 * Real.exp (-(C * Real.sqrt (n : ℝ) / 6)) ≤
                2 * Real.exp (-(C * Real.sqrt (n₁ : ℝ) / 6)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply Real.exp_le_exp.mpr
              have hs := Real.sqrt_le_sqrt (Nat.cast_le.mpr hn_lo)
              nlinarith only [hC_nn, hs]
            have h3_le : (4 * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 4) / (X : ℝ) ≤
                (4 * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4) / (X : ℝ) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt hX_pos)
              have hp : (2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤
                  (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ := pow_le_pow_right₀ (by norm_num) hSm_le
              linarith only [hp]
            have hosc_le : 2 * (Ctot * (m : ℝ) ^ (-(A : ℝ))) ≤ 2 * Ctot * δ ^ ((1 / 2 : ℝ)) := by
              have := mul_le_mul_of_nonneg_left hm_negA (by positivity : (0 : ℝ) ≤ 2 * Ctot)
              linarith only [this]
            have hfactor :
                (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
                  ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
                      (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
                    ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                        (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                          (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) =
                (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ) *
                  ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
                      (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
                    (1 / Real.sqrt (n : ℝ)) *
                      ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                          (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                            (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
              rw [← Finset.mul_sum]; ring
            linarith only [hpush, hterm1, h2_le, htail2, h3_le, htail3, hosc_le, hfactor]
          have hsum_n := Finset.sum_le_sum hper_n
          rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
            Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul] at hsum_n
          have hspan_pos : (0 : ℝ) < ((n₂ + 1 - n₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n₂ + 1 - n₁)
          have hspan_eq : n₂ + 1 - n₁ = n₂ - n₁ + 1 := by omega
          have hdiv_n := div_le_div_of_nonneg_right hsum_n (le_of_lt hspan_pos)
          rw [mul_div_cancel_left₀ _ (ne_of_gt hspan_pos), add_div,
            mul_div_cancel_left₀ _ (ne_of_gt hspan_pos), mul_div_assoc, hspan_eq] at hdiv_n
          have havgE := havg_le E
          have hlogE : logRatio E X < 2 * δ := hX₂ X hX_X2
          have havg_mul :
              (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ) *
                ((∑ n ∈ Finset.Icc n₁ n₂,
                  ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
                      (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
                    (1 / Real.sqrt (n : ℝ)) *
                      ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                          (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                            (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X)) /
                  ((n₂ - n₁ + 1 : ℕ) : ℝ)) ≤
              32640 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ * C * δ := by
            have h1 := mul_le_mul_of_nonneg_left havgE
              (by positivity : (0 : ℝ) ≤ 16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ)
            have h2 : 20 * (45 * C + 18) * logRatio E X ≤ 20 * (51 * C) * (2 * δ) := by
              have h51 : 45 * C + 18 ≤ 51 * C := by linarith only [hC_ge3]
              have hlog_nn : 0 ≤ logRatio E X :=
                div_nonneg (logWeight_nonneg E X) (le_of_lt (harmonicSum_pos (by omega : 1 ≤ X)))
              nlinarith only [h51, hlogE, hlog_nn, hC_nn]
            have h3 := mul_le_mul_of_nonneg_left h2
              (by positivity : (0 : ℝ) ≤ 16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ)
            linarith only [h1, h3]
          -- Balance `4 * m / Λ` and `32640 √2 * m^2 * Λ * C * δ` via `Λ = (√(m C δ))⁻¹`.
          have hbal1 : 4 * (m : ℝ) / Λ = 4 * ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ := by
            dsimp only [Λ]
            rw [div_inv_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
            ring
          have hbal2 : 32640 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ * C * δ =
              32640 * Real.sqrt 2 * ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ := by
            dsimp only [Λ]
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
            have hprod : Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ ≠ 0 := by positivity
            apply mul_right_cancel₀ hprod
            have hinv : (Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ)⁻¹ *
                (Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ) = 1 := inv_mul_cancel₀ hprod
            calc
              32640 * Real.sqrt 2 * (m : ℝ) ^ 2 * (Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ)⁻¹ * C * δ *
                  (Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ)
                  = 32640 * Real.sqrt 2 * (m : ℝ) ^ 2 * C * δ *
                      ((Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ)⁻¹ *
                        (Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ)) := by ring
              _ = 32640 * Real.sqrt 2 * (m : ℝ) ^ 2 * C * δ := by rw [hinv, mul_one]
              _ = 32640 * Real.sqrt 2 * (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) *
                    (Real.sqrt C * Real.sqrt C) * (Real.sqrt δ * Real.sqrt δ) := by
                    rw [Real.mul_self_sqrt (le_of_lt hm_pos), Real.mul_self_sqrt hC_nn,
                      Real.mul_self_sqrt (le_of_lt hδ_pos)]; ring
              _ = 32640 * Real.sqrt 2 * ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ *
                    (Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ) := by ring
          have hm32_le : (m : ℝ) * Real.sqrt (m : ℝ) ≤ (2 * Real.sqrt 2) * δ ^ (-(3 * ε / 4)) := by
            have hrt_m : Real.sqrt (m : ℝ) ≤ Real.sqrt 2 * δ ^ (-(ε / 4)) := by
              have h1 := Real.sqrt_le_sqrt hm_le_2rpow
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (δ ^ (-(ε / 2))),
                ← Real.rpow_mul (le_of_lt hδ_pos)] at h1
              have harg : -(ε / 2) * (1 / 2 : ℝ) = -(ε / 4) := by ring
              rwa [harg] at h1
            calc
              (m : ℝ) * Real.sqrt (m : ℝ)
                  ≤ (2 * δ ^ (-(ε / 2))) * (Real.sqrt 2 * δ ^ (-(ε / 4))) :=
                    mul_le_mul hm_le_2rpow hrt_m (Real.sqrt_nonneg _) (by positivity)
              _ = (2 * Real.sqrt 2) * (δ ^ (-(ε / 2)) * δ ^ (-(ε / 4))) := by ring
              _ = (2 * Real.sqrt 2) * δ ^ (-(3 * ε / 4)) := by
                    rw [← Real.rpow_add hδ_pos]; congr 2; ring
          have hrtC_le : Real.sqrt C ≤ (12 * Klog) * δ ^ (-(ε / 4)) := by
            have hC_ge1 : (1 : ℝ) ≤ C := by linarith
            have hrtC_le_C : Real.sqrt C ≤ C := by
              have hsq : (Real.sqrt C) ^ 2 ≤ C ^ 2 := by rw [Real.sq_sqrt hC_nn]; nlinarith only [hC_ge1]
              nlinarith only [hsq, Real.sqrt_nonneg C, hC_nn]
            have hC_le_sq : C ≤ C ^ 2 := by nlinarith only [hC_ge1]
            have hlog_le := hlog_rpow (1 / δ) hinv_ge1
            rw [show (1 / δ) ^ (ε / 4) = δ ^ (-(ε / 4)) by
              rw [one_div, Real.inv_rpow (le_of_lt hδ_pos), ← Real.rpow_neg (le_of_lt hδ_pos)]] at hlog_le
            rw [hC_sq] at hC_le_sq
            nlinarith only [hrtC_le_C, hC_le_sq, hlog_le]
          have hbal_prod : ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ ≤
              (2 * Real.sqrt 2) * (12 * Klog) * δ ^ ((1 / 2 : ℝ) - ε) := by
            have h1 := mul_le_mul hm32_le hrtC_le (Real.sqrt_nonneg C) (by positivity)
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg δ)
            have hrew : ((2 * Real.sqrt 2) * δ ^ (-(3 * ε / 4))) * ((12 * Klog) * δ ^ (-(ε / 4))) * Real.sqrt δ =
                (2 * Real.sqrt 2) * (12 * Klog) * δ ^ ((1 / 2 : ℝ) - ε) := by
              rw [Real.sqrt_eq_rpow δ]
              calc
                ((2 * Real.sqrt 2) * δ ^ (-(3 * ε / 4))) * ((12 * Klog) * δ ^ (-(ε / 4))) * δ ^ ((1 / 2 : ℝ))
                    = (2 * Real.sqrt 2) * (12 * Klog) * (δ ^ (-(3 * ε / 4)) * δ ^ (-(ε / 4)) * δ ^ ((1 / 2 : ℝ))) := by ring
                _ = (2 * Real.sqrt 2) * (12 * Klog) * δ ^ (-(3 * ε / 4) + -(ε / 4) + (1 / 2 : ℝ)) := by
                      rw [← Real.rpow_add hδ_pos, ← Real.rpow_add hδ_pos]
                _ = (2 * Real.sqrt 2) * (12 * Klog) * δ ^ ((1 / 2 : ℝ) - ε) := by congr 2; ring
            linarith only [h2, hrew]
          have hδ_le_rpow : δ ≤ δ ^ ((1 / 2 : ℝ) - ε) := by
            conv_lhs => rw [← Real.rpow_one δ]
            exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (by linarith)
          have hδ12_le_rpow : δ ^ ((1 / 2 : ℝ)) ≤ δ ^ ((1 / 2 : ℝ) - ε) :=
            Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (by linarith)
          have hdyad_ratio : (((dyadicOdd X).filter E).card : ℝ) / ((X : ℝ) / 4) ≤
              C0 * δ ^ ((1 / 2 : ℝ) - ε) := by
            have h1 : (((dyadicOdd X).filter E).card : ℝ) / ((X : ℝ) / 4) ≤
                4 * δ + 2 * Ctot * δ ^ ((1 / 2 : ℝ)) +
                (4 + 32640 * Real.sqrt 2) * (((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ) := by
              rw [← mul_div_assoc (4 : ℝ), mul_div_assoc (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ)] at hdiv_n
              have hdist :
                  4 * ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ +
                  32640 * Real.sqrt 2 * ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ =
                  (4 + 32640 * Real.sqrt 2) * (((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ) := by ring
              linarith only [hdiv_n, havg_mul, hbal1, hbal2, hdist]
            have h2 : (4 + 32640 * Real.sqrt 2) * (((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ) ≤
                (4 + 32640 * Real.sqrt 2) * ((2 * Real.sqrt 2) * (12 * Klog) * δ ^ ((1 / 2 : ℝ) - ε)) :=
              mul_le_mul_of_nonneg_left hbal_prod (by positivity)
            dsimp only [C0]
            nlinarith only [h1, h2, hδ_le_rpow, hδ12_le_rpow, hCtot_pos]
          have hflt_eq : (dyadicOdd X).filter E = (Finset.Ioc (X / 2) X).filter E := by
            ext N; simp only [dyadicOdd, Finset.mem_filter]
            exact ⟨fun ⟨⟨hI, _⟩, hE⟩ => ⟨hI, hE⟩, fun ⟨hI, hE⟩ => ⟨⟨hI, hE_odd N hE⟩, hE⟩⟩
          rw [hflt_eq, div_le_iff₀ hX4_pos] at hdyad_ratio
          linarith only [hdyad_ratio]
        have hup := upperNatDensity_le_of_dyadic_Ioc (A := E) (η := (C0 / 4) * δ ^ ((1 / 2 : ℝ) - ε))
          (by positivity) ⟨X₀, hdyad_bound⟩
        have hC_ge : C0 / 2 ≤ Cfin := by
          have h1 : C0 + 1 ≤ Cfin := le_max_right _ _
          have hC0_nn : 0 ≤ C0 := by positivity
          linarith only [h1, hC0_nn]
        have hmul : (C0 / 2) * δ ^ ((1 / 2 : ℝ) - ε) ≤ Cfin * δ ^ ((1 / 2 : ℝ) - ε) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
        linarith only [hup, hmul]

/-- **Upgrade B (Syracuse-Forward-Invariant Odd Sets)**:
`∀ ε > 0, ∃ C > 0, ∀ E (Syracuse-inv odd), upperNatDensity E ≤ C * (upperLogDensity E)^(1/2 - ε)`. -/
theorem upperNatDensity_le_rpow_upperLogDensity {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : ℕ → Prop,
      (∀ N : ℕ, E N → Odd N ∧ E (syracuseStep N)) →
      upperNatDensity E ≤ C * (upperLogDensity E) ^ ((1 / 2 : ℝ) - ε) := by
  obtain ⟨C, hC_pos, hmain⟩ := upperNatDensity_le_rpow_upperLogDensity_of_bounded_syr_inv hε
  refine ⟨C, hC_pos, fun E hE => hmain 1 le_rfl E (fun N h => (hE N h).1) ?_⟩
  have hiter : ∀ k N : ℕ, E N → E (syracuseIter k N) := by
    intro k; induction k with
    | zero => intro N h; exact h
    | succ k ih => intro N h; rw [syracuseIter_succ]; exact ih (syracuseStep N) (hE N h).2
  intro n _ N h _; exact hiter n N h

/-- **Upgrade B (Collatz-Forward-Invariant Sets on All `ℕ`)**:
`∀ ε > 0, ∃ C > 0, ∀ A (Collatz-inv), upperNatDensity A ≤ C * (upperLogDensity A)^(1/2 - ε)`. -/
theorem upperNatDensity_le_rpow_upperLogDensity_of_collatz_inv {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ → Prop,
      (∀ N : ℕ, 1 ≤ N → A N → A (collatzStep N)) →
      upperNatDensity A ≤ C * (upperLogDensity A) ^ ((1 / 2 : ℝ) - ε) := by
  by_cases hε_half : (1 / 2 : ℝ) ≤ ε
  · refine ⟨1, by norm_num, fun A hinv => ?_⟩
    rcases eq_or_lt_of_le (upperLogDensity_nonneg A) with h0 | hpos
    · have hnat0 : upperNatDensity A = 0 := by
        rw [upperNatDensity_eq_zero_iff]
        exact (hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant hinv).mpr
          ((upperLogDensity_eq_zero_iff A).mp h0.symm)
      rw [hnat0, ← h0]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _)
    · have hge1 : (1 : ℝ) ≤ (upperLogDensity A) ^ ((1 / 2 : ℝ) - ε) := by
        have h := Real.rpow_le_rpow_of_nonpos hpos (upperLogDensity_le_one A)
          (by linarith : (1 / 2 : ℝ) - ε ≤ 0)
        rwa [Real.one_rpow] at h
      linarith [upperNatDensity_le_one A]
  · push Not at hε_half
    obtain ⟨C, hC_pos, hmain⟩ := upperNatDensity_le_rpow_upperLogDensity hε
    refine ⟨2 * C, by positivity, fun A hinv => ?_⟩
    have hiter : ∀ k N : ℕ, 1 ≤ N → A N → A (collatzIter k N) := by
      intro k; induction k with
      | zero => intro N _ h; exact h
      | succ k ih =>
        intro N hN hA; rw [collatzIter_succ]
        exact ih (collatzStep N) (collatzIter_pos_of_pos (by omega) 1) (hinv N hN hA)
    let E : ℕ → Prop := fun N => Odd N ∧ A N
    have hE_inv : ∀ N : ℕ, E N → Odd N ∧ E (syracuseStep N) := by
      intro N ⟨hodd, hAN⟩
      have hN1 : 1 ≤ N := by rcases hodd with ⟨k, rfl⟩; omega
      refine ⟨hodd, Nat.odd_iff.mpr (syracuseStep_mod_two N), ?_⟩
      rw [← collatzIter_syracuseStep (Nat.odd_iff.mp hodd)]
      exact hiter (syracuseVal N + 1) N hN1 hAN
    have hE_log : upperLogDensity E ≤ upperLogDensity A :=
      upperLogDensity_mono fun _ _ h => h.2
    have hlift : upperNatDensity A ≤ 2 * upperNatDensity E := by
      apply upperNatDensity_le_two_mul_of_stripTwos
      intro N hN hAN
      refine ⟨Nat.odd_iff.mpr (stripTwos_mod_two (by omega)), ?_⟩
      rw [← collatzIter_twoVal N]
      exact hiter (twoVal N) N hN hAN
    have h1 := hmain E hE_inv
    have h2 : (upperLogDensity E) ^ ((1 / 2 : ℝ) - ε) ≤ (upperLogDensity A) ^ ((1 / 2 : ℝ) - ε) :=
      Real.rpow_le_rpow (upperLogDensity_nonneg E) hE_log (by linarith)
    calc
      upperNatDensity A ≤ 2 * upperNatDensity E := hlift
      _ ≤ 2 * (C * (upperLogDensity E) ^ ((1 / 2 : ℝ) - ε)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2 * (C * (upperLogDensity A) ^ ((1 / 2 : ℝ) - ε)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (le_of_lt hC_pos)) (by norm_num)
      _ = 2 * C * (upperLogDensity A) ^ ((1 / 2 : ℝ) - ε) := by ring

private theorem le_two_pow_mul_collatzIter_q (j x : ℕ) : x ≤ 2 ^ j * collatzIter j x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [collatzIter_succ, pow_succ]
    have hstep : x ≤ 2 * collatzStep x := by unfold collatzStep; split_ifs <;> omega
    have hih := ih (collatzStep x)
    calc
      x ≤ 2 * collatzStep x := hstep
      _ ≤ 2 * (2 ^ j * collatzIter j (collatzStep x)) := Nat.mul_le_mul_left 2 hih
      _ = 2 ^ j * 2 * collatzIter j (collatzStep x) := by ring

private theorem le_two_pow_sum_mul_collatzIter_of_le_syrSteps_q :
    ∀ (n N : ℕ), N % 2 = 1 → ∀ t : ℕ, t ≤ syracuseCollatzSteps n N →
      N ≤ 2 ^ (syracuseVals n N).sum * collatzIter t N := by
  intro n; induction n with
  | zero =>
    intro N _ t ht; have ht0 : t = 0 := by simp [syracuseCollatzSteps] at ht; omega
    subst ht0; simp [syracuseVals]
  | succ n ih =>
    intro N hodd t ht
    simp only [syracuseCollatzSteps, syracuseVals, List.sum_cons, pow_add] at ht ⊢
    by_cases htle : t ≤ syracuseVal N + 1
    · cases t with
      | zero =>
        simp only [collatzIter_zero]
        exact Nat.le_mul_of_pos_left N (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
      | succ j =>
        rw [collatzIter_succ, collatzStep_odd hodd]
        have h1 := le_two_pow_mul_collatzIter_q j (3 * N + 1)
        have h2 : 2 ^ j ≤ 2 ^ syracuseVal N := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2 ^ syracuseVal N ≤ 2 ^ syracuseVal N * 2 ^ (syracuseVals n (syracuseStep N)).sum :=
          Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
        have h4 : 2 ^ j * collatzIter j (3 * N + 1) ≤
            2 ^ syracuseVal N * 2 ^ (syracuseVals n (syracuseStep N)).sum * collatzIter j (3 * N + 1) :=
          Nat.mul_le_mul_right _ (le_trans h2 h3)
        omega
    · set t' := t - (syracuseVal N + 1)
      have hiter_eq : collatzIter t N = collatzIter t' (syracuseStep N) := by
        rw [show t = t' + (syracuseVal N + 1) by omega, collatzIter_add, collatzIter_syracuseStep hodd]
      rw [hiter_eq]
      have hih := ih (syracuseStep N) (syracuseStep_mod_two N) t' (by omega)
      have hmul := syracuseVal_mul_syracuseStep N
      calc
        N ≤ 3 * N + 1 := by omega
        _ = 2 ^ syracuseVal N * syracuseStep N := hmul.symm
        _ ≤ 2 ^ syracuseVal N * (2 ^ (syracuseVals n (syracuseStep N)).sum * collatzIter t' (syracuseStep N)) :=
            Nat.mul_le_mul_left _ hih
        _ = 2 ^ syracuseVal N * 2 ^ (syracuseVals n (syracuseStep N)).sum * collatzIter t' (syracuseStep N) := by ring

private theorem collatzIter_mul_pow_two_of_le_twoVal_q {t N : ℕ} (ht : t ≤ twoVal N) :
    2 ^ t * collatzIter t N = N := by
  induction t generalizing N with
  | zero => simp
  | succ t ih =>
    have hN0 : N ≠ 0 := by intro h; subst h; rw [twoVal_zero] at ht; omega
    have hNeven : N % 2 = 0 := by
      by_contra h; rw [twoVal_odd (by omega)] at ht; omega
    rw [twoVal_even hN0 hNeven] at ht
    rw [collatzIter_succ, collatzStep_even hNeven, pow_succ]
    have hih := ih (by omega : t ≤ twoVal (N / 2))
    have hrew : 2 ^ t * 2 * collatzIter t (N / 2) = 2 * (2 ^ t * collatzIter t (N / 2)) := by ring
    rw [hrew, hih]; omega

private theorem twoVal_two_pow_q (t : ℕ) : twoVal (2 ^ t) = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [twoVal_even (by positivity) (by rw [pow_succ]; omega)]
    have hq : 2 ^ (t + 1) / 2 = 2 ^ t := by rw [pow_succ]; exact Nat.mul_div_left _ (by decide)
    rw [hq, ih]

private theorem hasNatDensityZero_pow_two_mul_q {m : ℕ} (hm : 1 ≤ m) :
    upperNatDensity (fun N : ℕ => ∃ t : ℕ, N = 2 ^ t * m) = 0 := by
  apply le_antisymm _ (upperNatDensity_nonneg _)
  apply le_of_forall_pos_le_add; intro ε hε
  obtain ⟨K, hK_pos, hlog_bd⟩ := rpow_log_small_le (β := 1 / 2) (by norm_num)
  set X₀ : ℕ := max 4 (⌈((4 * (K / Real.log 2 + 1)) / ε) ^ 2⌉₊ + 1)
  apply upperNatDensity_le_of_eventually
  refine ⟨X₀, fun X hX => ?_⟩
  have hX4 : 4 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard :
      ((Finset.Icc 1 X).filter (fun N : ℕ => ∃ t : ℕ, N = 2 ^ t * m)).card ≤ Nat.log 2 X + 1 := by
    rw [← Finset.card_range (Nat.log 2 X + 1)]
    refine Finset.card_le_card_of_injOn (fun N => twoVal (N / m)) ?_ ?_
    · intro N hN
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hN
      rcases hN.2 with ⟨t, rfl⟩
      have hdiv : (2 ^ t * m) / m = 2 ^ t := Nat.mul_div_left (2 ^ t) hm
      rw [Finset.mem_coe, Finset.mem_range]; dsimp only; rw [hdiv, twoVal_two_pow_q]
      have h2t_le : 2 ^ t ≤ X := le_trans (Nat.le_mul_of_pos_right _ hm) hN.1.2
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
      by_contra hge
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : Nat.log 2 X + 1 ≤ t)
      omega
    · intro N₁ hN₁ N₂ hN₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hN₁ hN₂
      rcases hN₁.2 with ⟨t₁, rfl⟩
      rcases hN₂.2 with ⟨t₂, rfl⟩
      dsimp only at heq
      rw [Nat.mul_div_left _ hm, Nat.mul_div_left _ hm, twoVal_two_pow_q, twoVal_two_pow_q] at heq
      rw [heq]
  have hlog_nat_le : ((Nat.log 2 X : ℕ) : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
    have h1 : ((2 ^ Nat.log 2 X : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
    exact (le_div_iff₀ hlog2_pos).mpr h2
  have hlogX_rt := hlog_bd (X : ℝ) (by exact_mod_cast (by omega : 1 ≤ X))
  rw [← Real.sqrt_eq_rpow] at hlogX_rt
  have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ X))
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  have hnum_le : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ (K / Real.log 2 + 1) * Real.sqrt (X : ℝ) := by
    push_cast
    have h1 : Real.log (X : ℝ) / Real.log 2 ≤ (K / Real.log 2) * Real.sqrt (X : ℝ) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hlogX_rt (le_of_lt hlog2_pos)
    linarith only [hlog_nat_le, h1, hrt_ge1]
  have hrt_big : 4 * (K / Real.log 2 + 1) / ε ≤ Real.sqrt (X : ℝ) := by
    have h1 : ⌈((4 * (K / Real.log 2 + 1)) / ε) ^ 2⌉₊ ≤ X :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hX)
    have h2 : ((4 * (K / Real.log 2 + 1)) / ε) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hX_pos)]
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
    nlinarith only [h2, show (0 : ℝ) ≤ 4 * (K / Real.log 2 + 1) / ε by positivity, Real.sqrt_nonneg (X : ℝ)]
  unfold natRatio
  rw [div_le_iff₀ hX_pos]
  have hcast : (((Finset.Icc 1 X).filter (fun N : ℕ => ∃ t : ℕ, N = 2 ^ t * m)).card : ℝ) ≤
      (K / Real.log 2 + 1) * Real.sqrt (X : ℝ) := le_trans (Nat.cast_le.mpr hcard) hnum_le
  have hXsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt (le_of_lt hX_pos)
  have hmul := (div_le_iff₀ hε).mp hrt_big
  have hKnn : (0 : ℝ) ≤ K / Real.log 2 + 1 := by positivity
  calc
    (((Finset.Icc 1 X).filter (fun N : ℕ => ∃ t : ℕ, N = 2 ^ t * m)).card : ℝ)
        ≤ (K / Real.log 2 + 1) * Real.sqrt (X : ℝ) := hcast
    _ ≤ (4 * (K / Real.log 2 + 1)) * Real.sqrt (X : ℝ) := by
          nlinarith only [hKnn, Real.sqrt_nonneg (X : ℝ)]
    _ ≤ (Real.sqrt (X : ℝ) * ε) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)
    _ = (0 + ε) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
    _ = (0 + ε) * (X : ℝ) := by rw [hXsq]

/-- **Upgrade B (Uniform Quantitative Coupling on `BackwardTree m`, All `m ≥ 1`)**:
for every `ε > 0`, there exists `C > 0` (INDEPENDENT of `m`) such that for every `m ≥ 1`,
`upperNatDensity (BackwardTree m) ≤ C * (upperLogDensity (BackwardTree m))^(1/2 - ε)`. -/
theorem upperNatDensity_backwardTree_le_rpow_upperLogDensity {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      upperNatDensity (BackwardTree m) ≤ C * (upperLogDensity (BackwardTree m)) ^ ((1 / 2 : ℝ) - ε) := by
  by_cases hε_half : (1 / 2 : ℝ) ≤ ε
  · refine ⟨1, by norm_num, fun m hm => ?_⟩
    rcases eq_or_lt_of_le (upperLogDensity_nonneg (BackwardTree m)) with h0 | hpos
    · have hnat0 : upperNatDensity (BackwardTree m) = 0 := by
        rw [upperNatDensity_eq_zero_iff]
        exact (hasNatDensityZero_backwardTree_iff_log hm).mpr
          ((upperLogDensity_eq_zero_iff _).mp h0.symm)
      rw [hnat0, ← h0]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _)
    · have hge1 : (1 : ℝ) ≤ (upperLogDensity (BackwardTree m)) ^ ((1 / 2 : ℝ) - ε) := by
        have h := Real.rpow_le_rpow_of_nonpos hpos (upperLogDensity_le_one _)
          (by linarith : (1 / 2 : ℝ) - ε ≤ 0)
        rwa [Real.one_rpow] at h
      linarith [upperNatDensity_le_one (BackwardTree m)]
  · push Not at hε_half
    obtain ⟨C, hC_pos, hmain⟩ := upperNatDensity_le_rpow_upperLogDensity_of_bounded_syr_inv hε
    refine ⟨2 * C, by positivity, fun m hm => ?_⟩
    let E : ℕ → Prop := fun N => Odd N ∧ BackwardTree m N
    have hE_step : ∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, E N → 2 ^ (syracuseVals n N).sum * m < N →
        E (syracuseIter n N) := by
      intro n hn N ⟨hodd, ⟨t, ht⟩⟩ hbig
      refine ⟨syracuseIter_odd_of_pos_q hn, ?_⟩
      have hodd_mod : N % 2 = 1 := Nat.odd_iff.mp hodd
      have ht_gt : syracuseCollatzSteps n N < t := by
        by_contra hle
        have hbound := le_two_pow_sum_mul_collatzIter_of_le_syrSteps_q n N hodd_mod t (by omega)
        rw [ht] at hbound; omega
      refine ⟨t - syracuseCollatzSteps n N, ?_⟩
      rw [← collatzIter_syracuseCollatzSteps hodd_mod n, ← collatzIter_add,
        Nat.sub_add_cancel (le_of_lt ht_gt), ht]
    have hE_log : upperLogDensity E ≤ upperLogDensity (BackwardTree m) :=
      upperLogDensity_mono fun _ _ h => h.2
    let A1 : ℕ → Prop := fun N => E (stripTwos N)
    let A2 : ℕ → Prop := fun N => ∃ t : ℕ, N = 2 ^ t * m
    have hcov : upperNatDensity (BackwardTree m) ≤ upperNatDensity (fun N => A1 N ∨ A2 N) := by
      apply upperNatDensity_mono; intro N hN ⟨t, ht⟩
      by_cases hle : twoVal N ≤ t
      · left
        refine ⟨Nat.odd_iff.mpr (stripTwos_mod_two (by omega)), t - twoVal N, ?_⟩
        rw [← collatzIter_twoVal N, ← collatzIter_add, Nat.sub_add_cancel hle, ht]
      · right
        refine ⟨t, ?_⟩
        have heq := collatzIter_mul_pow_two_of_le_twoVal_q (by omega : t ≤ twoVal N)
        rw [ht] at heq; exact heq.symm
    have hor := upperNatDensity_or_le A1 A2
    have hA2 := hasNatDensityZero_pow_two_mul_q hm
    have hA1 : upperNatDensity A1 ≤ 2 * upperNatDensity E :=
      upperNatDensity_le_two_mul_of_stripTwos fun _ _ h => h
    have h1 := hmain m hm E (fun _ h => h.1) hE_step
    have h2 : (upperLogDensity E) ^ ((1 / 2 : ℝ) - ε) ≤
        (upperLogDensity (BackwardTree m)) ^ ((1 / 2 : ℝ) - ε) :=
      Real.rpow_le_rpow (upperLogDensity_nonneg E) hE_log (by linarith)
    calc
      upperNatDensity (BackwardTree m) ≤ upperNatDensity A1 + upperNatDensity A2 := le_trans hcov hor
      _ = upperNatDensity A1 := by rw [hA2, add_zero]
      _ ≤ 2 * upperNatDensity E := hA1
      _ ≤ 2 * (C * (upperLogDensity E) ^ ((1 / 2 : ℝ) - ε)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2 * (C * (upperLogDensity (BackwardTree m)) ^ ((1 / 2 : ℝ) - ε)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (le_of_lt hC_pos)) (by norm_num)
      _ = 2 * C * (upperLogDensity (BackwardTree m)) ^ ((1 / 2 : ℝ) - ε) := by ring

/-- **Upgrade B (Quantitative Constant-Cutoff Natural Density — Beating `(log log N₀)^(-A)` Exponentially)**:
for every `ε > 0`, there exists `C > 0` such that for all `N₀ ≥ 2`,
`upperNatDensity {n | ∀ k, N₀ < collatzIter k n} ≤ C * (Real.log N₀)^(-1/10 + ε)`. -/
theorem tao_cutoff_natural_density_poly_log {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N₀ : ℕ, 2 ≤ N₀ →
      upperNatDensity (fun n => ∀ k : ℕ, N₀ < collatzIter k n) ≤
        C * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) := by
  by_cases hε_big : (1 / 10 : ℝ) ≤ ε
  · refine ⟨(Real.log 2) ^ (-( -(1 / 10 : ℝ) + ε)), by positivity, fun N₀ hN₀ => ?_⟩
    have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
    have hlog_ge : Real.log 2 ≤ Real.log (N₀ : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN₀)
    have hrpow : (Real.log 2) ^ (-(1 / 10 : ℝ) + ε) ≤ (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) :=
      Real.rpow_le_rpow (le_of_lt hlog2_pos) hlog_ge (by linarith)
    have hprod : (Real.log 2) ^ (-(-(1 / 10 : ℝ) + ε)) * (Real.log 2) ^ (-(1 / 10 : ℝ) + ε) = 1 := by
      rw [← Real.rpow_add hlog2_pos, neg_add_cancel, Real.rpow_zero]
    have h1 := mul_le_mul_of_nonneg_left hrpow (by positivity : (0 : ℝ) ≤ (Real.log 2) ^ (-(-(1 / 10 : ℝ) + ε)))
    linarith [upperNatDensity_le_one (fun n => ∀ k : ℕ, N₀ < collatzIter k n), hprod, h1]
  · push Not at hε_big
    obtain ⟨C_coup, hCc_pos, hcoup⟩ := upperNatDensity_le_rpow_upperLogDensity (ε := 5 * ε) (by linarith)
    obtain ⟨C17, hC17_pos, N₁, h17⟩ := tao_theorem_1_7_unconditional
    set Ncut : ℕ := max 3 N₁
    set Cmain : ℝ := 2 * C_coup * C17 ^ ((1 / 2 : ℝ) - 5 * ε)
    set Csmall : ℝ := (Real.log (Ncut : ℝ)) ^ ((1 / 10 : ℝ) - ε)
    refine ⟨max Cmain Csmall + 1, by positivity, fun N₀ hN₀ => ?_⟩
    have hlogN_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
    by_cases hbig : Ncut ≤ N₀
    · have hN₀_N1 : N₁ ≤ N₀ := le_trans (le_max_right _ _) hbig
      let Eodd : ℕ → Prop := fun n => Odd n ∧ ∀ k : ℕ, N₀ < syracuseIter k n
      have hEodd_inv : ∀ n : ℕ, Eodd n → Odd n ∧ Eodd (syracuseStep n) := by
        intro n ⟨hodd, hall⟩
        refine ⟨hodd, Nat.odd_iff.mpr (syracuseStep_mod_two n), fun k => ?_⟩
        rw [← syracuseIter_succ]; exact hall (k + 1)
      have hlog_le : upperLogDensity Eodd ≤ C17 * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) :=
        h17 N₀ hN₀_N1
      have hlift : upperNatDensity (fun n => ∀ k : ℕ, N₀ < collatzIter k n) ≤ 2 * upperNatDensity Eodd := by
        apply upperNatDensity_le_two_mul_of_stripTwos
        intro n hn hall
        refine ⟨Nat.odd_iff.mpr (stripTwos_mod_two (by omega)), ?_⟩
        have hiff := (forall_collatzIter_ge_iff_syracuseIter (M := N₀ + 1) hn).mp
          (fun k => Nat.succ_le_of_lt (hall k))
        intro k; exact Nat.lt_of_succ_le (hiff k)
      have hnat_odd := hcoup Eodd hEodd_inv
      have hrpow_log :
          (upperLogDensity Eodd) ^ ((1 / 2 : ℝ) - 5 * ε) ≤
            (C17 * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) ^ ((1 / 2 : ℝ) - 5 * ε) :=
        Real.rpow_le_rpow (upperLogDensity_nonneg Eodd) hlog_le (by linarith)
      rw [Real.mul_rpow (le_of_lt hC17_pos) (by positivity),
        ← Real.rpow_mul (le_of_lt hlogN_pos)] at hrpow_log
      have hexp : -(1 / 5 : ℝ) * ((1 / 2 : ℝ) - 5 * ε) = -(1 / 10 : ℝ) + ε := by ring
      rw [hexp] at hrpow_log
      have hC_le : Cmain ≤ max Cmain Csmall + 1 := by linarith [le_max_left Cmain Csmall]
      calc
        upperNatDensity (fun n => ∀ k : ℕ, N₀ < collatzIter k n)
            ≤ 2 * (C_coup * (upperLogDensity Eodd) ^ ((1 / 2 : ℝ) - 5 * ε)) :=
              le_trans hlift (mul_le_mul_of_nonneg_left hnat_odd (by norm_num))
        _ ≤ 2 * (C_coup * (C17 ^ ((1 / 2 : ℝ) - 5 * ε) * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_log (le_of_lt hCc_pos)) (by norm_num)
        _ = Cmain * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) := by dsimp only [Cmain]; ring
        _ ≤ (max Cmain Csmall + 1) * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) :=
              mul_le_mul_of_nonneg_right hC_le (by positivity)
    · have hle_cut : N₀ ≤ Ncut := by omega
      have hlog_le : Real.log (N₀ : ℝ) ≤ Real.log (Ncut : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hle_cut)
      have hpow_le : (Real.log (N₀ : ℝ)) ^ ((1 / 10 : ℝ) - ε) ≤ Csmall :=
        Real.rpow_le_rpow (le_of_lt hlogN_pos) hlog_le (by linarith)
      have hprod : Csmall * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) ≥ 1 := by
        have h1 := mul_le_mul_of_nonneg_right hpow_le
          (by positivity : (0 : ℝ) ≤ (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε))
        rw [← Real.rpow_add hlogN_pos, show (1 / 10 : ℝ) - ε + (-(1 / 10 : ℝ) + ε) = 0 by ring,
          Real.rpow_zero] at h1
        exact h1
      have hC_ge : Csmall ≤ max Cmain Csmall + 1 := by linarith [le_max_right Cmain Csmall]
      have hmul := mul_le_mul_of_nonneg_right hC_ge
        (by positivity : (0 : ℝ) ≤ (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε))
      linarith [upperNatDensity_le_one (fun n => ∀ k : ℕ, N₀ < collatzIter k n), hprod, hmul]

/-- **Upgrade B (Quantitative Delayed-Cutoff Natural Density)**:
for every `ε > 0`, there exists `C > 0` such that for all `K : ℕ` and `N₀ ≥ 2`,
`upperNatDensity {n | ∀ k ≥ K, N₀ < collatzIter k n} ≤ C * (9/2)^(K/2) * (Real.log N₀)^(-1/10 + ε)`. -/
theorem tao_delayed_cutoff_natural_density_poly_log {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ K N₀ : ℕ, 2 ≤ N₀ →
      upperNatDensity (fun n => ∀ k : ℕ, K ≤ k → N₀ < collatzIter k n) ≤
        C * ((9 / 2 : ℝ) ^ ((K : ℝ) / 2)) * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) := by
  by_cases hε_big : (1 / 10 : ℝ) ≤ ε
  · refine ⟨(Real.log 2) ^ (-(-(1 / 10 : ℝ) + ε)), by positivity, fun K N₀ hN₀ => ?_⟩
    have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
    have hlog_ge : Real.log 2 ≤ Real.log (N₀ : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN₀)
    have hrpow : (Real.log 2) ^ (-(1 / 10 : ℝ) + ε) ≤ (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) :=
      Real.rpow_le_rpow (le_of_lt hlog2_pos) hlog_ge (by linarith)
    have h92_ge1 : (1 : ℝ) ≤ (9 / 2 : ℝ) ^ ((K : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hprod : (Real.log 2) ^ (-(-(1 / 10 : ℝ) + ε)) * (Real.log 2) ^ (-(1 / 10 : ℝ) + ε) = 1 := by
      rw [← Real.rpow_add hlog2_pos, neg_add_cancel, Real.rpow_zero]
    have h1 : 1 ≤ (Real.log 2) ^ (-(-(1 / 10 : ℝ) + ε)) * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) := by
      have := mul_le_mul_of_nonneg_left hrpow (by positivity : (0 : ℝ) ≤ (Real.log 2) ^ (-(-(1 / 10 : ℝ) + ε)))
      linarith
    have h2 : (Real.log 2) ^ (-(-(1 / 10 : ℝ) + ε)) * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) ≤
        (Real.log 2) ^ (-(-(1 / 10 : ℝ) + ε)) * ((9 / 2 : ℝ) ^ ((K : ℝ) / 2)) *
          (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) := by
      have hnn : 0 ≤ (Real.log 2) ^ (-(-(1 / 10 : ℝ) + ε)) * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) := by positivity
      have := mul_le_mul_of_nonneg_left h92_ge1 hnn
      linarith [show (Real.log 2) ^ (-(-(1 / 10 : ℝ) + ε)) * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) *
          (9 / 2 : ℝ) ^ ((K : ℝ) / 2) =
        (Real.log 2) ^ (-(-(1 / 10 : ℝ) + ε)) * ((9 / 2 : ℝ) ^ ((K : ℝ) / 2)) *
          (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) by ring]
    linarith [upperNatDensity_le_one (fun n => ∀ k : ℕ, K ≤ k → N₀ < collatzIter k n), h1, h2]
  · push Not at hε_big
    obtain ⟨C_coup, hCc_pos, hcoup⟩ :=
      upperNatDensity_le_rpow_upperLogDensity_of_collatz_inv (ε := 5 * ε) (by linarith)
    obtain ⟨Cdel, hCdel_pos, N₁, hdel⟩ := tao_theorem_1_7_delayed
    set Ncut : ℕ := max 3 N₁
    set Cmain : ℝ := C_coup * Cdel ^ ((1 / 2 : ℝ) - 5 * ε)
    set Csmall : ℝ := (Real.log (Ncut : ℝ)) ^ ((1 / 10 : ℝ) - ε)
    refine ⟨max Cmain Csmall + 1, by positivity, fun K N₀ hN₀ => ?_⟩
    have hlogN_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
    have h92_ge1 : (1 : ℝ) ≤ (9 / 2 : ℝ) ^ ((K : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    by_cases hbig : Ncut ≤ N₀
    · have hN₀_N1 : N₁ ≤ N₀ := le_trans (le_max_right _ _) hbig
      let A : ℕ → Prop := fun n => ∀ k : ℕ, K ≤ k → N₀ < collatzIter k n
      have hA_inv : ∀ N : ℕ, 1 ≤ N → A N → A (collatzStep N) := by
        intro N _ hAN k hk
        rw [← collatzIter_succ]
        exact hAN (k + 1) (by omega)
      have hlog_le : upperLogDensity A ≤ (9 / 2 : ℝ) ^ K * Cdel * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) :=
        hdel K N₀ hN₀_N1
      have hnat := hcoup A hA_inv
      have hrpow_log := Real.rpow_le_rpow (upperLogDensity_nonneg A) hlog_le (by linarith : 0 ≤ (1 / 2 : ℝ) - 5 * ε)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (le_of_lt hCdel_pos),
        ← Real.rpow_natCast (9 / 2 : ℝ) K, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (le_of_lt hlogN_pos)] at hrpow_log
      have hexp : -(1 / 5 : ℝ) * ((1 / 2 : ℝ) - 5 * ε) = -(1 / 10 : ℝ) + ε := by ring
      rw [hexp] at hrpow_log
      have h92_le : (9 / 2 : ℝ) ^ ((K : ℝ) * ((1 / 2 : ℝ) - 5 * ε)) ≤ (9 / 2 : ℝ) ^ ((K : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) K, hε])
      have hC_le : Cmain ≤ max Cmain Csmall + 1 := by linarith [le_max_left Cmain Csmall]
      calc
        upperNatDensity A ≤ C_coup * (upperLogDensity A) ^ ((1 / 2 : ℝ) - 5 * ε) := hnat
        _ ≤ C_coup * (((9 / 2 : ℝ) ^ ((K : ℝ) * ((1 / 2 : ℝ) - 5 * ε)) * Cdel ^ ((1 / 2 : ℝ) - 5 * ε)) *
              (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε)) :=
            mul_le_mul_of_nonneg_left hrpow_log (le_of_lt hCc_pos)
        _ ≤ C_coup * (((9 / 2 : ℝ) ^ ((K : ℝ) / 2) * Cdel ^ ((1 / 2 : ℝ) - 5 * ε)) *
              (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hCc_pos)
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right h92_le (by positivity)
        _ = Cmain * ((9 / 2 : ℝ) ^ ((K : ℝ) / 2)) * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) := by
            dsimp only [Cmain]; ring
        _ ≤ (max Cmain Csmall + 1) * ((9 / 2 : ℝ) ^ ((K : ℝ) / 2)) *
              (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hC_le (by positivity)
    · have hle_cut : N₀ ≤ Ncut := by omega
      have hlog_le : Real.log (N₀ : ℝ) ≤ Real.log (Ncut : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hle_cut)
      have hpow_le : (Real.log (N₀ : ℝ)) ^ ((1 / 10 : ℝ) - ε) ≤ Csmall :=
        Real.rpow_le_rpow (le_of_lt hlogN_pos) hlog_le (by linarith)
      have hprod : 1 ≤ Csmall * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) := by
        have h1 := mul_le_mul_of_nonneg_right hpow_le
          (by positivity : (0 : ℝ) ≤ (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε))
        rw [← Real.rpow_add hlogN_pos, show (1 / 10 : ℝ) - ε + (-(1 / 10 : ℝ) + ε) = 0 by ring,
          Real.rpow_zero] at h1
        exact h1
      have hC_ge : Csmall ≤ max Cmain Csmall + 1 := by linarith [le_max_right Cmain Csmall]
      have h1 : Csmall * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) ≤
          (max Cmain Csmall + 1) * ((9 / 2 : ℝ) ^ ((K : ℝ) / 2)) *
            (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) := by
        have hstep1 : Csmall ≤ (max Cmain Csmall + 1) * ((9 / 2 : ℝ) ^ ((K : ℝ) / 2)) := by
          have hnn : 0 ≤ max Cmain Csmall + 1 := by positivity
          nlinarith only [hC_ge, h92_ge1, hnn]
        exact mul_le_mul_of_nonneg_right hstep1 (by positivity)
      linarith [upperNatDensity_le_one (fun n => ∀ k : ℕ, K ≤ k → N₀ < collatzIter k n), hprod, h1]

end UpgradeB

end
